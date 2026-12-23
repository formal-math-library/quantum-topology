/-
Duals of corepresentable functors for Day convolution over a thin monoidal category.
-/
import Canon.Lemmas.PrTensor.DayElements
import Canon.Lemmas.PrTensor.GeneratorDuals

/-!
# Duals of corepresentable functors for Day convolution

Let `C` be a small monoidal category and `k` a field; the category `C ⊛⥤ ModuleCat k` carries
Day convolution.

* Maps out of a Day convolution with a corepresentable functor, on either side, are
  determined by their values on the pure tensors with the basis vector of the identity; so
  are maps out of the convolution of a corepresentable functor with the monoidal unit.
* If `C` is thin, maps `x ⊗ x' ⟶ 𝟙` and `𝟙 ⟶ x' ⊗ x` in `C` make the corepresentable functor
  of `x'` a right dual of the corepresentable functor of `x`
  (`PrTensorLemmas.nonempty_exactPairing_dayCorep`).
* The monoidal unit is the corepresentable functor of the unit object. If no object `s ⊗ b`
  receives a map from the unit object, every map from a convolution of the corepresentable
  functor of `s` with any functor to the monoidal unit is zero, and the corepresentable
  functor of `s` has no left dual (`PrTensorLemmas.isEmpty_hasLeftDual_dayCorep`); if no
  object `b ⊗ s` does, it has no right dual (`PrTensorLemmas.isEmpty_hasRightDual_dayCorep`).
* The category is locally presentable with enough compact projectives, and over a thin `C`
  in which every object has a one-sided adjoint every compact projective functor has a dual
  on that side.
-/

universe u

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits MonoidalCategory DayFunctor TensorProduct

attribute [local instance] preservesColimitsOfSize_tensorRight_moduleCat dayPreadditive dayLinear
  day_monoidalPreadditive

variable {k : Type u} [Field k] {C : Type} [Category.{0} C] [MonoidalCategory C]

/-! ### Maps out of Day convolutions with corepresentable functors -/

/-- A map out of the Day convolution of a corepresentable functor with `G` is determined by
its values on the vectors `e ⊗ b`, where `e` is the basis vector of the identity. -/
theorem corep_tensor_hom_ext {x : C} {G H : C ⊛⥤ ModuleCat.{u} k} {φ ψ : dayCorep k x ⊗ G ⟶ H}
    (h : ∀ (y : C) (b : G.functor.obj y),
      (φ.natTrans.app (x ⊗ y)).hom (dayTmul (corepElt k x) b) =
        (ψ.natTrans.app (x ⊗ y)).hom (dayTmul (corepElt k x) b)) : φ = ψ := by
  apply tensor_hom_ext
  intro x' y
  refine ModuleCat.hom_ext (TensorProduct.ext (Finsupp.lhom_ext' fun f => LinearMap.ext_ring
    (LinearMap.ext fun b => ?_)))
  change (φ.natTrans.app (x' ⊗ y)).hom (dayTmul (Finsupp.single f (1 : k)) b) =
    (ψ.natTrans.app (x' ⊗ y)).hom (dayTmul (Finsupp.single f (1 : k)) b)
  rw [← dayCorep_map_corepElt, dayTmul_map_left, day_naturality_apply, day_naturality_apply, h]

/-- A map out of the Day convolution of `G` with a corepresentable functor is determined by
its values on the vectors `a ⊗ e`, where `e` is the basis vector of the identity. -/
theorem tensor_corep_hom_ext {y : C} {G H : C ⊛⥤ ModuleCat.{u} k} {φ ψ : G ⊗ dayCorep k y ⟶ H}
    (h : ∀ (x : C) (a : G.functor.obj x),
      (φ.natTrans.app (x ⊗ y)).hom (dayTmul a (corepElt k y)) =
        (ψ.natTrans.app (x ⊗ y)).hom (dayTmul a (corepElt k y))) : φ = ψ := by
  apply tensor_hom_ext
  intro x y'
  refine ModuleCat.hom_ext (TensorProduct.ext (LinearMap.ext fun a => Finsupp.lhom_ext' fun f =>
    LinearMap.ext_ring ?_))
  change (φ.natTrans.app (x ⊗ y')).hom (dayTmul a (Finsupp.single f (1 : k))) =
    (ψ.natTrans.app (x ⊗ y')).hom (dayTmul a (Finsupp.single f (1 : k)))
  rw [← dayCorep_map_corepElt, dayTmul_map_right, day_naturality_apply, day_naturality_apply, h]

/-- A map out of the Day convolution of the unit with a corepresentable functor is
determined by its value on the vector `1 ⊗ e`. -/
theorem unit_tensor_corep_hom_ext {x : C} {H : C ⊛⥤ ModuleCat.{u} k}
    {φ ψ : 𝟙_ (C ⊛⥤ ModuleCat.{u} k) ⊗ dayCorep k x ⟶ H}
    (h : (φ.natTrans.app (𝟙_ C ⊗ x)).hom (dayTmul (dayUnitElt k C) (corepElt k x)) =
      (ψ.natTrans.app (𝟙_ C ⊗ x)).hom (dayTmul (dayUnitElt k C) (corepElt k x))) : φ = ψ := by
  rw [← cancel_epi (λ_ (dayCorep k x)).inv]
  apply dayCorep_hom_ext
  change (φ.natTrans.app x).hom (((λ_ (dayCorep k x)).inv.natTrans.app x).hom (corepElt k x)) =
    (ψ.natTrans.app x).hom (((λ_ (dayCorep k x)).inv.natTrans.app x).hom (corepElt k x))
  rw [leftUnitor_inv_apply, day_naturality_apply, day_naturality_apply, h]

/-- A map out of the Day convolution of a corepresentable functor with the unit is
determined by its value on the vector `e ⊗ 1`. -/
theorem corep_tensor_unit_hom_ext {x : C} {H : C ⊛⥤ ModuleCat.{u} k}
    {φ ψ : dayCorep k x ⊗ 𝟙_ (C ⊛⥤ ModuleCat.{u} k) ⟶ H}
    (h : (φ.natTrans.app (x ⊗ 𝟙_ C)).hom (dayTmul (corepElt k x) (dayUnitElt k C)) =
      (ψ.natTrans.app (x ⊗ 𝟙_ C)).hom (dayTmul (corepElt k x) (dayUnitElt k C))) : φ = ψ := by
  rw [← cancel_epi (ρ_ (dayCorep k x)).inv]
  apply dayCorep_hom_ext
  change (φ.natTrans.app x).hom (((ρ_ (dayCorep k x)).inv.natTrans.app x).hom (corepElt k x)) =
    (ψ.natTrans.app x).hom (((ρ_ (dayCorep k x)).inv.natTrans.app x).hom (corepElt k x))
  rw [rightUnitor_inv_apply, day_naturality_apply, day_naturality_apply, h]

/-- The component at `(a, b)` of the map out of the Day convolution of two corepresentable
functors that sends `e ⊗ e` to `w`. -/
noncomputable def corepTensorDescApp {x y : C} {H : C ⊛⥤ ModuleCat.{u} k}
    (w : H.functor.obj (x ⊗ y)) (a b : C) :
    (dayCorep k x).functor.obj a ⊗ (dayCorep k y).functor.obj b ⟶ H.functor.obj (a ⊗ b) :=
  ModuleCat.ofHom
    ((Finsupp.linearCombination k
        (fun fg : (x ⟶ a) × (y ⟶ b) => (H.functor.map (fg.1 ⊗ₘ fg.2)).hom w)) ∘ₗ
      (finsuppTensorFinsupp' k (x ⟶ a) (y ⟶ b)).toLinearMap)

/-- The component of the map out of the convolution of two corepresentable functors, on a
pure tensor of basis vectors. -/
theorem corepTensorDescApp_single_tmul_single {x y : C} {H : C ⊛⥤ ModuleCat.{u} k}
    (w : H.functor.obj (x ⊗ y)) {a b : C} (f : x ⟶ a) (g : y ⟶ b) (r s : k) :
    (corepTensorDescApp w a b).hom (Finsupp.single f r ⊗ₜ[k] Finsupp.single g s) =
      (r * s) • (H.functor.map (f ⊗ₘ g)).hom w := by
  change (Finsupp.linearCombination k
      (fun fg : (x ⟶ a) × (y ⟶ b) => (H.functor.map (fg.1 ⊗ₘ fg.2)).hom w))
    (finsuppTensorFinsupp' k (x ⟶ a) (y ⟶ b) (Finsupp.single f r ⊗ₜ[k] Finsupp.single g s)) = _
  rw [finsuppTensorFinsupp'_single_tmul_single, Finsupp.linearCombination_single]

/-- The map out of the Day convolution of two corepresentable functors that sends `e ⊗ e`
to `w`. -/
noncomputable def corepTensorDesc {x y : C} {H : C ⊛⥤ ModuleCat.{u} k}
    (w : H.functor.obj (x ⊗ y)) : dayCorep k x ⊗ dayCorep k y ⟶ H :=
  tensorDesc
    { app := fun p => corepTensorDescApp w p.1 p.2
      naturality := by
        rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨f, g⟩
        refine ModuleCat.hom_ext (TensorProduct.ext (Finsupp.lhom_ext' fun f' =>
          LinearMap.ext_ring (Finsupp.lhom_ext' fun g' => LinearMap.ext_ring ?_)))
        change (corepTensorDescApp w a' b').hom
            (((dayCorep k x).functor.map f).hom (Finsupp.single f' (1 : k)) ⊗ₜ[k]
              ((dayCorep k y).functor.map g).hom (Finsupp.single g' (1 : k))) =
          (H.functor.map (f ⊗ₘ g)).hom ((corepTensorDescApp w a b).hom
            (Finsupp.single f' (1 : k) ⊗ₜ[k] Finsupp.single g' (1 : k)))
        rw [dayCorep_map_single, dayCorep_map_single, corepTensorDescApp_single_tmul_single,
          corepTensorDescApp_single_tmul_single, map_smul, day_map_map_apply,
          MonoidalCategory.tensorHom_comp_tensorHom] }

/-- The map out of the convolution of two corepresentable functors that sends `e ⊗ e` to `w`
does so. -/
theorem corepTensorDesc_apply {x y : C} {H : C ⊛⥤ ModuleCat.{u} k} (w : H.functor.obj (x ⊗ y)) :
    ((corepTensorDesc w).natTrans.app (x ⊗ y)).hom (dayTmul (corepElt k x) (corepElt k y)) = w := by
  rw [corepTensorDesc, tensorDesc_dayTmul]
  change (corepTensorDescApp w x y).hom
    (Finsupp.single (𝟙 x) (1 : k) ⊗ₜ[k] Finsupp.single (𝟙 y) (1 : k)) = w
  rw [corepTensorDescApp_single_tmul_single, mul_one, one_smul, tensorHom_id, id_whiskerRight,
    day_map_id_apply]

/-! ### Duals of corepresentable functors -/

/-- Composition of maps of Day functors, on vectors. -/
theorem day_comp_apply {F G H : C ⊛⥤ ModuleCat.{u} k} (φ : F ⟶ G) (ψ : G ⟶ H) {x : C}
    (a : F.functor.obj x) :
    ((φ ≫ ψ).natTrans.app x).hom a = (ψ.natTrans.app x).hom ((φ.natTrans.app x).hom a) :=
  rfl

section Pairing

variable {x x' : C}

/-- The coevaluation of the corepresentable functors of `x` and `x'` that a map
`x ⊗ x' ⟶ 𝟙` induces. -/
noncomputable def corepCoev (p : x ⊗ x' ⟶ 𝟙_ C) :
    𝟙_ (C ⊛⥤ ModuleCat.{u} k) ⟶ dayCorep k x ⊗ dayCorep k x' :=
  dayUnitDesc (((dayCorep k x ⊗ dayCorep k x').functor.map p).hom
    (dayTmul (corepElt k x) (corepElt k x')))

/-- The coevaluation sends the canonical vector to the image of `e ⊗ e` along `p`. -/
theorem corepCoev_apply (p : x ⊗ x' ⟶ 𝟙_ C) :
    ((corepCoev (k := k) p).natTrans.app (𝟙_ C)).hom (dayUnitElt k C) =
      ((dayCorep k x ⊗ dayCorep k x').functor.map p).hom
        (dayTmul (corepElt k x) (corepElt k x')) :=
  dayUnitDesc_apply _

/-- The evaluation of the corepresentable functors of `x'` and `x` that a map
`𝟙 ⟶ x' ⊗ x` induces. -/
noncomputable def corepEv (q : 𝟙_ C ⟶ x' ⊗ x) :
    dayCorep k x' ⊗ dayCorep k x ⟶ 𝟙_ (C ⊛⥤ ModuleCat.{u} k) :=
  corepTensorDesc (((𝟙_ (C ⊛⥤ ModuleCat.{u} k)).functor.map q).hom (dayUnitElt k C))

/-- The evaluation sends `e ⊗ e` to the image of the canonical vector along `q`. -/
theorem corepEv_apply (q : 𝟙_ C ⟶ x' ⊗ x) :
    ((corepEv (k := k) q).natTrans.app (x' ⊗ x)).hom (dayTmul (corepElt k x') (corepElt k x)) =
      ((𝟙_ (C ⊛⥤ ModuleCat.{u} k)).functor.map q).hom (dayUnitElt k C) :=
  corepTensorDesc_apply _

variable [Quiver.IsThin C]

/-- The first zigzag identity for the coevaluation and evaluation of corepresentable
functors over a thin monoidal category. -/
theorem corep_evaluation_coevaluation (p : x ⊗ x' ⟶ 𝟙_ C) (q : 𝟙_ C ⟶ x' ⊗ x) :
    corepCoev (k := k) p ▷ dayCorep k x ≫
        (α_ (dayCorep k x) (dayCorep k x') (dayCorep k x)).hom ≫ dayCorep k x ◁ corepEv q =
      (λ_ (dayCorep k x)).hom ≫ (ρ_ (dayCorep k x)).inv := by
  apply unit_tensor_corep_hom_ext
  rw [day_comp_apply, day_comp_apply, day_comp_apply]
  rw [whiskerRight_dayTmul, corepCoev_apply, dayTmul_map_left, day_naturality_apply,
    associator_hom_dayTmul, day_naturality_apply, day_naturality_apply, whiskerLeft_dayTmul,
    corepEv_apply, dayTmul_map_right, leftUnitor_hom_dayTmul, rightUnitor_inv_apply,
    dayTmul_map_left]
  simp only [day_map_map_apply]
  exact congrArg (fun g => ((dayCorep k x ⊗ 𝟙_ (C ⊛⥤ ModuleCat.{u} k)).functor.map g).hom
    (dayTmul (corepElt k x) (dayUnitElt k C))) (Subsingleton.elim _ _)

/-- The second zigzag identity for the coevaluation and evaluation of corepresentable
functors over a thin monoidal category. -/
theorem corep_coevaluation_evaluation (p : x ⊗ x' ⟶ 𝟙_ C) (q : 𝟙_ C ⟶ x' ⊗ x) :
    dayCorep k x' ◁ corepCoev (k := k) p ≫
        (α_ (dayCorep k x') (dayCorep k x) (dayCorep k x')).inv ≫ corepEv q ▷ dayCorep k x' =
      (ρ_ (dayCorep k x')).hom ≫ (λ_ (dayCorep k x')).inv := by
  apply corep_tensor_unit_hom_ext
  rw [day_comp_apply, day_comp_apply, day_comp_apply]
  rw [whiskerLeft_dayTmul, corepCoev_apply, dayTmul_map_right, day_naturality_apply,
    associator_inv_dayTmul, day_naturality_apply, day_naturality_apply, whiskerRight_dayTmul,
    corepEv_apply, dayTmul_map_left, rightUnitor_hom_dayTmul, leftUnitor_inv_apply,
    dayTmul_map_right]
  simp only [day_map_map_apply]
  exact congrArg (fun g => ((𝟙_ (C ⊛⥤ ModuleCat.{u} k) ⊗ dayCorep k x').functor.map g).hom
    (dayTmul (dayUnitElt k C) (corepElt k x'))) (Subsingleton.elim _ _)

/-- In a thin monoidal category, maps `x ⊗ x' ⟶ 𝟙` and `𝟙 ⟶ x' ⊗ x` make the corepresentable
functor of `x'` a right dual of the corepresentable functor of `x` for Day convolution. -/
theorem nonempty_exactPairing_dayCorep (p : x ⊗ x' ⟶ 𝟙_ C) (q : 𝟙_ C ⟶ x' ⊗ x) :
    Nonempty (ExactPairing (dayCorep k x) (dayCorep k x')) :=
  ⟨{  coevaluation' := corepCoev p
      evaluation' := corepEv q
      coevaluation_evaluation' := corep_coevaluation_evaluation p q
      evaluation_coevaluation' := corep_evaluation_coevaluation p q }⟩

end Pairing

/-! ### The unit of Day convolution -/

variable (k C) in
/-- The unit of Day convolution is the corepresentable functor of the unit object. -/
noncomputable def dayUnitIso : 𝟙_ (C ⊛⥤ ModuleCat.{u} k) ≅ dayCorep k (𝟙_ C) where
  hom := dayUnitDesc (corepElt k (𝟙_ C))
  inv := dayCorepDesc (dayUnitElt k C)
  hom_inv_id := by
    apply dayUnit_hom_ext
    rw [day_comp_apply, dayUnitDesc_apply, dayCorepDesc_app_corepElt]
    rfl
  inv_hom_id := by
    apply dayCorep_hom_ext
    rw [day_comp_apply, dayCorepDesc_app_corepElt, dayUnitDesc_apply]
    rfl

/-- The unit of Day convolution vanishes at the objects that receive no map from the unit
object. -/
theorem subsingleton_dayUnit_obj (c : C) (h : IsEmpty (𝟙_ C ⟶ c)) :
    Subsingleton ((𝟙_ (C ⊛⥤ ModuleCat.{u} k)).functor.obj c) :=
  have : Subsingleton ((dayCorep k (𝟙_ C)).functor.obj c) :=
    inferInstanceAs (Subsingleton ((𝟙_ C ⟶ c) →₀ k))
  (Function.LeftInverse.injective (g := ((dayUnitIso k C).inv.natTrans.app c).hom)
    (f := ((dayUnitIso k C).hom.natTrans.app c).hom)
    (fun a => day_inv_hom_apply (dayUnitIso k C) a)).subsingleton

/-- For Day convolution, the corepresentable functor of an object `s` such that no object
`s ⊗ b` receives a map from the unit object has no left dual: every map from a convolution
`s ⊗ W` to the unit is zero. -/
theorem isEmpty_hasLeftDual_dayCorep (s : C) (h : ∀ b : C, IsEmpty (𝟙_ C ⟶ s ⊗ b)) :
    IsEmpty (HasLeftDual (dayCorep k s)) := by
  refine ⟨fun hd => ?_⟩
  have hε : ε_ (ᘁ(dayCorep k s)) (dayCorep k s) = 0 := by
    apply corep_tensor_hom_ext
    intro y b
    have := subsingleton_dayUnit_obj (k := k) (s ⊗ y) (h y)
    exact Subsingleton.elim _ _
  have hz := ExactPairing.coevaluation_evaluation (ᘁ(dayCorep k s)) (dayCorep k s)
  rw [hε, MonoidalPreadditive.zero_whiskerRight, comp_zero, comp_zero] at hz
  have h1 : (ρ_ (dayCorep k s)).hom = 0 := by
    have h := congrArg (fun φ => φ ≫ (λ_ (dayCorep k s)).hom) hz
    simpa using h.symm
  have h2 : 𝟙 (dayCorep k s) = 0 := by
    rw [← cancel_epi (ρ_ (dayCorep k s)).hom, h1, zero_comp, zero_comp]
  have h3 : corepElt k s = 0 :=
    congrArg (fun φ => (φ.natTrans.app s).hom (corepElt k s)) h2
  exact one_ne_zero (Finsupp.single_eq_zero.1 h3)

/-- For Day convolution, the corepresentable functor of an object `s` such that no object
`b ⊗ s` receives a map from the unit object has no right dual: every map from a convolution
`W ⊗ s` to the unit is zero. -/
theorem isEmpty_hasRightDual_dayCorep (s : C) (h : ∀ b : C, IsEmpty (𝟙_ C ⟶ b ⊗ s)) :
    IsEmpty (HasRightDual (dayCorep k s)) := by
  refine ⟨fun hd => ?_⟩
  have hε : ε_ (dayCorep k s) ((dayCorep k s)ᘁ) = 0 := by
    apply tensor_corep_hom_ext
    intro y b
    have := subsingleton_dayUnit_obj (k := k) (y ⊗ s) (h y)
    exact Subsingleton.elim _ _
  have hz := ExactPairing.evaluation_coevaluation (dayCorep k s) ((dayCorep k s)ᘁ)
  rw [hε, MonoidalPreadditive.whiskerLeft_zero, comp_zero, comp_zero] at hz
  have h1 : (λ_ (dayCorep k s)).hom = 0 := by
    have h := congrArg (fun φ => φ ≫ (ρ_ (dayCorep k s)).hom) hz
    simpa using h.symm
  have h2 : 𝟙 (dayCorep k s) = 0 := by
    rw [← cancel_epi (λ_ (dayCorep k s)).hom, h1, zero_comp, zero_comp]
  have h3 : corepElt k s = 0 :=
    congrArg (fun φ => (φ.natTrans.app s).hom (corepElt k s)) h2
  exact one_ne_zero (Finsupp.single_eq_zero.1 h3)

/-! ### Compact projective objects and their duals -/

section Assembly

variable (k C)

/-- The corepresentable functors, indexed by a small type. -/
noncomputable def dayGenerator (x : ULift.{u} C) : C ⊛⥤ ModuleCat.{u} k := dayCorep k x.down

/-- The category of Day functors with values in vector spaces has enough compact
projectives: the corepresentable functors. -/
theorem hasEnoughCompactProjectives_day :
    PrTensor.HasEnoughCompactProjectives k (C ⊛⥤ ModuleCat.{u} k) :=
  ⟨day_hasColimitsOfSize k C, ULift.{u} C, dayGenerator k C,
    fun x => isCompactProjective_dayCorep k x.down, colimitsClosure_ofObj_dayCorep_eq_top k C⟩

/-- The category of Day functors with values in vector spaces is locally presentable. -/
theorem isLocallyPresentable_day : IsLocallyPresentable.{u} (C ⊛⥤ ModuleCat.{u} k) := by
  have := day_hasColimitsOfSize k C
  have := isLocallyFinitelyPresentable_of_colimitsClosure_eq_top k (dayGenerator k C)
    (fun x => isCompactProjective_dayCorep k x.down) (colimitsClosure_ofObj_dayCorep_eq_top k C)
  exact ⟨Cardinal.aleph0, Cardinal.fact_isRegular_aleph0, this⟩

variable {C}

/-- Over a thin monoidal category in which every object `x` has an object `x'` with maps
`x ⊗ x' ⟶ 𝟙` and `𝟙 ⟶ x' ⊗ x`, every compact projective Day functor has a right dual. -/
theorem nonempty_hasRightDual_of_isCompactProjective_day [Quiver.IsThin C]
    (h : ∀ x : C, ∃ x' : C, Nonempty (x ⊗ x' ⟶ 𝟙_ C) ∧ Nonempty (𝟙_ C ⟶ x' ⊗ x))
    (X : C ⊛⥤ ModuleCat.{u} k) (hX : PrTensor.IsCompactProjective k X) :
    Nonempty (HasRightDual X) := by
  have := day_hasColimitsOfSize k C
  refine nonempty_hasRightDual_of_colimitsClosure_eq_top k (dayGenerator k C)
    (colimitsClosure_ofObj_dayCorep_eq_top k C) (fun x => ?_) X hX
  obtain ⟨x', ⟨p⟩, ⟨q⟩⟩ := h x.down
  obtain ⟨e⟩ := nonempty_exactPairing_dayCorep (k := k) p q
  exact ⟨@HasRightDual.mk _ _ _ _ (dayCorep k x') e⟩

/-- Over a thin monoidal category in which every object `x'` has an object `x` with maps
`x ⊗ x' ⟶ 𝟙` and `𝟙 ⟶ x' ⊗ x`, every compact projective Day functor has a left dual. -/
theorem nonempty_hasLeftDual_of_isCompactProjective_day [Quiver.IsThin C]
    (h : ∀ x' : C, ∃ x : C, Nonempty (x ⊗ x' ⟶ 𝟙_ C) ∧ Nonempty (𝟙_ C ⟶ x' ⊗ x))
    (X : C ⊛⥤ ModuleCat.{u} k) (hX : PrTensor.IsCompactProjective k X) :
    Nonempty (HasLeftDual X) := by
  have := day_hasColimitsOfSize k C
  refine nonempty_hasLeftDual_of_colimitsClosure_eq_top k (dayGenerator k C)
    (colimitsClosure_ofObj_dayCorep_eq_top k C) (fun x' => ?_) X hX
  obtain ⟨x, ⟨p⟩, ⟨q⟩⟩ := h x'.down
  obtain ⟨e⟩ := nonempty_exactPairing_dayCorep (k := k) p q
  exact ⟨@HasLeftDual.mk _ _ _ _ (dayCorep k x) e⟩

end Assembly

end PrTensorLemmas
