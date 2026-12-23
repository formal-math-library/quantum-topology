/-
Alpha-induction by the reversed braiding on products of module categories.
-/
import Canon.Lemmas.TensorCat.CentreFunctor.BimoduleEnd
import Canon.Lemmas.TensorCat.Dual.BilinearLifting
import Canon.Lemmas.TensorCat.Dual.RelativeComparison
import Canon.Lemmas.TensorCat.InducedTransformationExistence
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.EndCentralFactors
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.TransformBijective
import Canon.Lemmas.TensorCat.Picard.AlphaFunctors

/-!
# Fullness of alpha-induction on products of module categories

The alpha-induction `α₋` of a module category `M` over a braided fusion category sends `x` to
`x ⊙ₗ -`; with the same lineator on both sides this is the bimodule functor of `x` with its
braiding as half-braiding. For a product `P = M ⊠_C N` the transformations `α₋ x ⟶ α₋ y` of
`M` therefore induce those of `P`, injectively when `N` is not zero. Conversely, when `α₋` of
`N` is fully faithful the unit is the universal translate of the identity of `N`, so every
transformation on `P` comes from one on `M`.

* `TensorCat.SemisimpleModuleCat.eq_of_map_app_eq`: multiplication by a nonzero object is
  injective on morphisms.
* `TensorCat.SemisimpleModuleCat.full_alphaMinus_of_product`: `α₋` is full on a factor when it
  is full on the product.
* `TensorCat.SemisimpleModuleCat.full_alphaMinus_product`: `α₋` is full on the product when it
  is full on the first factor and fully faithful on the second.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w

/-- A nonzero morphism out of a simple object of a semisimple category splits. -/
theorem isSplitMono_of_ne_zero (k : Type*) [Field k] {D : Type*} [Category D] [Preadditive D]
    [Linear k D] [IsLocallyFinite k D] [IsSemisimple D] {X Y : D} [Simple X] {u : X ⟶ Y}
    (hu : u ≠ 0) : IsSplitMono u := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := D)
  subst ha
  have := mono_of_nonzero_from_simple hu
  exact IsSemisimple.isSplitMono_of_mono u

/-- A morphism to the unit that acts as a transformation commuting with the action through an
isomorphism `b` commutes with `b` on the object acted on. -/
theorem actionHomLeft_unit_comm {A : Type*} [Category A] [MonoidalCategory A] {X : Type*}
    [Category X] [MonoidalLeftAction A X] {y U : A} (b : y ⊗ U ⟶ U ⊗ y) (φ : y ⟶ 𝟙_ A) {n : X}
    {f : y ⊙ₗ U ⊙ₗ n ⟶ U ⊙ₗ n} {g : y ⊙ₗ n ⟶ n}
    (hU : φ ⊵ₗ (U ⊙ₗ n) = f ≫ (λₗ (U ⊙ₗ n)).inv) (hn : φ ⊵ₗ n = g ≫ (λₗ n).inv)
    (h : ((αₗ y U n).inv ≫ b ⊵ₗ n ≫ (αₗ U y n).hom) ≫ U ⊴ₗ g = f) :
    (φ ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv) ⊵ₗ n = (b ≫ U ◁ φ) ⊵ₗ n := by
  simp only [MonoidalLeftAction.comp_actionHomLeft,
    MonoidalLeftAction.whiskerRight_actionHomLeft, MonoidalLeftAction.whiskerLeft_actionHomLeft,
    hU, hn, Category.assoc, MonoidalLeftAction.leftUnitor_actionHom,
    rightUnitor_inv_actionHomLeft]
  rw [← h]
  simp

namespace SemisimpleModuleCat

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  (M : SemisimpleModuleCat k C)

/-- The bimodule functor `x ⊙ₗ -`, with both lineators from the braiding of `x`. -/
abbrev actBraided (x : C.carrier) : M.toBimod ⟶ M.toBimod :=
  M.toBimod.actCenterObj (Center.ofBraidedObj x)

variable {M}

/-- A transformation of alpha-inductions by the reversed braiding is one of bimodule functors. -/
def toBimodHom {x y : C.carrier} (ζ : M.alphaMinus.obj x ⟶ M.alphaMinus.obj y) :
    M.actBraided x ⟶ M.actBraided y :=
  ⟨ModuleEnd.natTrans ζ, fun c m => ζ.2 c m, fun m d => by
    change (((αₗ x d m).inv ≫ (β_ x d).hom ⊵ₗ m) ≫ (αₗ d x m).hom) ≫
        d ⊴ₗ (ModuleEnd.natTrans ζ).app m =
      (ModuleEnd.natTrans ζ).app (d ⊙ₗ m) ≫
        ((αₗ y d m).inv ≫ (β_ y d).hom ⊵ₗ m) ≫ (αₗ d y m).hom
    erw [Category.assoc, Category.assoc, Category.assoc]
    have h := ζ.2 d m
    change ((αₗ x d m).inv ≫ (β_ x d).hom ⊵ₗ m ≫ (αₗ d x m).hom) ≫
        d ⊴ₗ (ModuleEnd.natTrans ζ).app m =
      (ModuleEnd.natTrans ζ).app (d ⊙ₗ m) ≫
        (αₗ y d m).inv ≫ (β_ y d).hom ⊵ₗ m ≫ (αₗ d y m).hom at h
    simpa only [Category.assoc] using h⟩

/-- A transformation of the bimodule functors `x ⊙ₗ -` is one of alpha-inductions. -/
def ofBimodHom {x y : C.carrier} (η : M.actBraided x ⟶ M.actBraided y) :
    M.alphaMinus.obj x ⟶ M.alphaMinus.obj y :=
  ⟨η.1, fun c m => η.2.1 c m⟩

theorem t1 {x y : C.carrier} (g : x ⟶ y) (m : M.carrier) :
  (ModuleEnd.natTrans (M.alphaMinus.map g)).app m = g ⊵ₗ m := rfl

variable [IsFusion k C.carrier] {N P : SemisimpleModuleCat k C}

/-- Multiplication by a nonzero object is injective on morphisms. -/
theorem eq_of_map_app_eq (c : Product M N P) {n : N.toBimod.carrier} (hn : ¬ Limits.IsZero n)
    {m m' : M.toBimod.carrier} {f g : m ⟶ m'}
    (h : (c.1.functor.functor.map f).app n = (c.1.functor.functor.map g).app n) : f = g := by
  have : IsFiniteAbelian k C.carrier := C.isFiniteAbelian
  have : IsFiniteAbelian k M.toBimod.carrier := M.toBimod.isFiniteAbelian
  have : IsFiniteAbelian k N.toBimod.carrier := N.toBimod.isFiniteAbelian
  have : IsSemisimple N.toBimod.carrier := N.isSemisimple
  have : ActionLinear k C.carrier N.toBimod.carrier :=
    actionLinear_of_isRightExactBilinear N.toBimod.leftAction_bilinear
  have hfin : ∀ X Y : N.toBimod.carrier, Module.Finite k (X ⟶ Y) :=
    IsLocallyFinite.finite_hom (k := k)
  have : Limits.HasFiniteColimits N.toBimod.carrier := by
    obtain ⟨a, -⟩ := IsLocallyFinite.abelian (k := k) (C := N.toBimod.carrier)
    infer_instance
  obtain ⟨hI⟩ := nonempty_internalHom_of_isFiniteAbelian hfin N.toBimod.leftAction_bilinear n n
  let u : 𝟙_ C.carrier ⟶ hI.obj := hI.homEquiv _ (λₗ[C.carrier] n).hom
  have hu : u ≠ 0 := fun h0 => hn (by
    have h1 := hI.homEquiv_actionHomLeft_comp_ev (λₗ[C.carrier] n).hom
    rw [show hI.homEquiv _ _ = u from rfl, h0, ActionLinear.zero_actionHomLeft k,
      Limits.zero_comp] at h1
    rw [Limits.IsZero.iff_id_eq_zero, ← (λₗ[C.carrier] n).inv_hom_id, ← h1, Limits.comp_zero])
  have : Simple (𝟙_ C.carrier) := simple_unit_of_isSemisimple k
  have := isSplitMono_of_ne_zero k hu
  let j : m' ⟶ m' ⊙ᵣ hI.obj := (ρᵣ[C.carrier] m').inv ≫ m' ⊴ᵣ u
  have hj : IsSplitMono j :=
    IsSplitMono.mk' ⟨m' ⊴ᵣ retraction u ≫ (ρᵣ[C.carrier] m').hom, by
      simp only [j, Category.assoc]
      rw [← MonoidalRightAction.actionHomRight_comp_assoc, IsSplitMono.id,
        MonoidalRightAction.actionHomRight_id, Category.id_comp, Iso.inv_hom_id]⟩
  have hb := IsRelativeDeligneProduct.bijective_homMap.{w, w, w + 1}
    (IsMultitensor.rigid (k := k)) M.toBimod.rightAction_bilinear
    N.toBimod.leftAction_bilinear c.1.isRelativeDeligneProduct m m' hI
  refine (cancel_mono j).1 (hb.1 ?_)
  exact (c.1.functor.app_comp_homMap hI f j).symm.trans
    ((congrArg (· ≫ _) h).trans (c.1.functor.app_comp_homMap hI g j))

omit [IsFusion k C.carrier] in
/-- On a box, acting by a morphism is the box of acting by it. -/
theorem actionHomLeft_box (c : Product M N P) {x y : C.carrier} (g : x ⟶ y)
    (m : M.toBimod.carrier) (n : N.toBimod.carrier) :
    g ⊵ₗ (c.1.functor.functor.obj m).obj n ≫
        (c.1.actCenterComparison (Center.ofBraidedObj y) m n).hom =
      (c.1.actCenterComparison (Center.ofBraidedObj x) m n).hom ≫
        (c.1.functor.functor.map (g ⊵ₗ m)).app n :=
  Functor.LaxLeftLinear.μₗ_naturality_left (c.1.functor.functor.flip.obj n) g m

/-- Alpha-induction by the reversed braiding is full on a factor of a product on which it is. -/
theorem full_alphaMinus_of_product (c : Product M N P) [P.alphaMinus.Full]
    {n : N.toBimod.carrier} (hn : ¬ Limits.IsZero n) : M.alphaMinus.Full := ⟨fun {x y} ζ => by
  obtain ⟨γ, hγ⟩ := (c.1.isInducedIso_actCenter (Center.ofBraidedObj x)).exists_hom
    (c.1.isInducedIso_actCenter (Center.ofBraidedObj y)) (toBimodHom ζ) (𝟙 (𝟙 N.toBimod))
  obtain ⟨g, hg⟩ := P.alphaMinus.map_surjective (ofBimodHom γ)
  refine ⟨g, ModuleEnd.hom_ext fun (m : M.toBimod.carrier) => eq_of_map_app_eq c hn ?_⟩
  have h1 := hγ m n
  have h2 : γ.1.app ((c.1.functor.functor.obj m).obj n) =
      g ⊵ₗ (c.1.functor.functor.obj m).obj n :=
    (congrArg (fun t => (ModuleEnd.natTrans t).app _) hg).symm
  refine ((cancel_epi (c.1.actCenterComparison (Center.ofBraidedObj x) m n).hom).1 ?_).symm
  refine Eq.trans ?_ (actionHomLeft_box c g m n)
  refine Eq.trans ?_ ((congrArg (· ≫ _) h2).symm.trans h1).symm
  exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
    (Category.comp_id _)).symm⟩

omit [IsFusion k C.carrier] in
/-- Where alpha-induction by the reversed braiding is fully faithful, the unit is the universal
translate of the identity. -/
theorem isUniversalTranslate_unit [N.alphaMinus.Full] [N.alphaMinus.Faithful] :
    FinBimodCat.IsUniversalTranslate.{w, w, w + 1} (G := 𝟙 N.toBimod) (G' := 𝟙 N.toBimod)
      ((Bicategory.leftUnitor _).hom ≫ N.toBimod.actCenterUnitIso.inv) := by
  intro Y t
  have hl : ∀ (c : C.carrier) (n : N.carrier),
      (centerAction Y c n).inv ≫ c ⊴ₗ t.1.app n = t.1.app (c ⊙ₗ n) := fun c n => by
    have h := t.2.1 c n
    change (Y.1 ⊴ₗ 𝟙 (c ⊙ₗ n) ≫ (centerAction Y c n).inv) ≫ c ⊴ₗ t.1.app n =
      t.1.app (c ⊙ₗ n) ≫ 𝟙 (c ⊙ₗ n) at h
    simpa using h.trans (Category.comp_id _)
  let ζ : N.alphaMinus.obj Y.1 ⟶ 𝟙_ (ModuleEnd k C.carrier N.carrier) :=
    ⟨t.1, fun c n => by
      have h := t.2.2 n c
      change (Y.1 ⊴ₗ 𝟙 (c ⊙ₗ n) ≫ ((αₗ Y.1 c n).inv ≫ (β_ Y.1 c).hom ⊵ₗ n) ≫
          (αₗ c Y.1 n).hom) ≫ c ⊴ₗ t.1.app n = t.1.app (c ⊙ₗ n) ≫ 𝟙 (c ⊙ₗ n) at h
      change ((αₗ Y.1 c n).inv ≫ (β_ Y.1 c).hom ⊵ₗ n ≫ (αₗ c Y.1 n).hom) ≫
          c ⊴ₗ t.1.app n = t.1.app (c ⊙ₗ n) ≫ 𝟙 (c ⊙ₗ n)
      simpa [Category.assoc] using h⟩
  obtain ⟨φ, hφ⟩ := N.alphaMinus.map_surjective (ζ ≫ Functor.LaxMonoidal.ε N.alphaMinus)
  have happ : ∀ n : N.carrier, φ ⊵ₗ n = t.1.app n ≫ (λₗ[C.carrier] n).inv := fun n =>
    (congrArg (fun f => (ModuleEnd.natTrans f).app n) hφ).trans
      (congrArg (t.1.app n ≫ ·) (Category.id_comp _))
  refine ⟨⟨φ, fun U => ?_⟩, fun n => ?_, fun ψ hψ => Center.ext _ _ ?_⟩
  · refine eq_of_actionHomLeft_eq (M := N) fun n => ?_
    exact actionHomLeft_unit_comm (Y.2.β U).hom φ (happ _) (happ n)
      ((congrArg (· ≫ _) (centerAction_inv Y U n)).symm.trans (hl U n))
  · change φ ⊵ₗ n ≫ 𝟙 _ ≫ (λₗ[C.carrier] n).hom = t.1.app n
    exact ((congrArg (φ ⊵ₗ n ≫ ·) (Category.id_comp _)).trans
      ((congrArg (· ≫ (λₗ[C.carrier] n).hom) (happ n)).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans
          (Category.comp_id _)))))
  · refine eq_of_actionHomLeft_eq (M := N) fun n => ?_
    have h := hψ n
    change ψ.f ⊵ₗ n ≫ 𝟙 _ ≫ (λₗ[C.carrier] n).hom = t.1.app n at h
    have h' : ψ.f ⊵ₗ n ≫ (λₗ[C.carrier] n).hom = t.1.app n :=
      (congrArg (ψ.f ⊵ₗ n ≫ ·) (Category.id_comp _)).symm.trans h
    exact ((congrArg (· ≫ (λₗ[C.carrier] n).inv) h').symm.trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans (Category.comp_id _)))).symm.trans
        (happ n).symm

/-- **Alpha-induction by the reversed braiding is full on a product of module categories on
which it is full and, on the second, faithful.** -/
theorem full_alphaMinus_product [IsAlgClosed k] (c : Product M N P) [M.alphaMinus.Full]
    [N.alphaMinus.Full] [N.alphaMinus.Faithful] : P.alphaMinus.Full := ⟨fun {x y} ζ => by
  have : IsSemisimple N.toBimod.carrier := N.isSemisimple
  let he := c.1.isInducedIso_actCenter (Center.ofBraidedObj x)
  let he' := c.1.isInducedIso_actCenter (Center.ofBraidedObj y)
  obtain ⟨α, hα, -⟩ := he.existsUnique_transform.{w, w, w + 1} he'
    (isUniversalTranslate_unit (N := N)) (toBimodHom ζ)
  let β : M.actBraided x ⟶ M.actBraided y :=
    α ≫ Bicategory.whiskerLeft _ M.toBimod.actCenterRightUnitIso.inv ≫
      (Bicategory.rightUnitor _).hom
  obtain ⟨g, hg⟩ := M.alphaMinus.map_surjective (ofBimodHom β)
  have hg' : ∀ m : M.toBimod.carrier,
      g ⊵ₗ m = α.1.app m ≫ (ρᵣ[C.carrier] (y ⊙ₗ m)).hom := fun m =>
    (congrArg (fun f : M.alphaMinus.obj x ⟶ M.alphaMinus.obj y =>
        (ModuleEnd.natTrans f).app (m : M.carrier)) hg).trans
      (congrArg (α.1.app m ≫ ·) (Category.comp_id _))
  refine ⟨g, ModuleEnd.hom_ext fun (p : P.toBimod.carrier) => ?_⟩
  refine c.1.isRelativeDeligneProduct.eq_of_naturality P.toBimod.isFiniteAbelian.abelian
    (P.actBraided x).isRightExactLinear (P.actBraided y).isRightExactLinear
    (a := fun q => g ⊵ₗ q) (b := fun q => (toBimodHom ζ).1.app q)
    (fun f => MonoidalLeftAction.action_exchange g f)
    (fun f => (toBimodHom ζ).1.naturality f) (fun m n => ?_) p
  refine ((cancel_mono (c.1.actCenterComparison (Center.ofBraidedObj y) m n).hom).1 ?_)
  refine (actionHomLeft_box c g m n).trans ?_
  refine ((congrArg (_ ≫ ·) ?_).trans (Iso.hom_inv_id_assoc _ _))
  refine Eq.trans ?_ (hα m n)
  refine (congrArg (fun f => (c.1.functor.functor.map f).app n) (hg' m)).trans ?_
  refine Eq.trans ?_ (congrArg (fun f => (c.1.functor.functor.map (α.1.app m)).app n ≫
    (c.1.functor.balancing (y ⊙ₗ m) (𝟙_ C.carrier) n).hom ≫
      (c.1.functor.functor.obj (y ⊙ₗ m)).map f) (Category.id_comp _).symm)
  exact (congrArg (fun f => NatTrans.app f n) (c.1.functor.functor.map_comp _ _)).trans
    (congrArg (_ ≫ ·) (c.1.functor.triangle (y ⊙ₗ m) n).symm)⟩

end SemisimpleModuleCat
end TensorCat
