/-
The glued category of gluing data over a fusion category is semisimple.
-/
import Canon.Lemmas.SemisimpleAbelian.Fusion
import Canon.Lemmas.TensorCat.GradedExtension.GlueMonoidal
import Canon.Lemmas.TensorCat.GradedExtension.GlueSingle
import Canon.Lemmas.TensorCat.GradedExtension.PentagonCocycle
import Canon.Lemmas.TensorCat.KongZheng.Composites.Semisimple
import Canon.Lemmas.TensorCat.ModuleAdjoint.AdjointChain
import Canon.Lemmas.TensorCat.SplitSimple

/-!
# Semisimplicity of glued bimodule categories

For gluing data over a fusion category each object of the category of degree one is a retract of
a product from degrees `g` and `g⁻¹`, so every category of the data is semisimple and so is their
sum.

* `TensorCat.GluingData.isSemisimple_comp`: the categories of the data are semisimple.
* `TensorCat.GluingData.fromSingle`, `TensorCat.GluingData.toSingle`: maps out of and into families
  concentrated in one degree.
* `TensorCat.GluingData.exists_simple_family`: finitely many simple families whose biproducts
  exhaust the glued category.
* `TensorCat.GluingData.isSemisimple_total`, `TensorCat.GluingData.isFiniteAbelian_total`.
* `TensorCat.GluingData.nonempty_retract_box`: universality as retractions.
* `TensorCat.GluingData.bijective_algebraMap_end`: the endomorphisms of a generator of degree one.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction ZeroObject

universe w v u

/-- In a locally finite category a morphism between simple objects is zero or an isomorphism. -/
theorem eq_zero_or_isIso_of_isLocallyFinite (k : Type w) [Field k] {A : Type u} [Category.{v} A]
    [Preadditive A] [Linear k A] [IsLocallyFinite k A] {X Y : A} [Simple X] [Simple Y]
    (f : X ⟶ Y) : f = 0 ∨ IsIso f := by
  obtain ⟨_, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := A)
  exact (em (f = 0)).imp_right fun h => isIso_of_hom_simple h

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]
  {M : G → FinBimodCat k C C}

namespace GluingData

variable (Γ : GluingData M)

include Γ in
/-- The category of degree one is semisimple. -/
theorem isSemisimple_one (hC : IsFusion k C.carrier) : IsSemisimple (M 1).carrier :=
  have := hC
  have : Γ.unitFunctor.IsEquivalence := Γ.unit_isEquivalence
  IsSemisimple.of_isEquivalence Γ.unitFunctor

/-- The image of the unit of `C` is not zero. -/
theorem not_isZero_unitObj (hC : IsFusion k C.carrier) : ¬ IsZero Γ.unitObj := by
  have := hC
  have : Γ.unitFunctor.IsEquivalence := Γ.unit_isEquivalence
  obtain ⟨_, _, -⟩ := Γ.unit.isRightExactLinear
  have := simple_unit_of_isSemisimple k (C := C.carrier)
  exact fun h => Simple.not_isZero (𝟙_ C.carrier)
    (IsZero.of_full_of_faithful_of_isZero Γ.unitFunctor _ h)

include Γ in
/-- Every category of gluing data over a fusion category is semisimple: it is a retract of a
composite through the category of degree one. -/
theorem isSemisimple_comp (hC : IsFusion k C.carrier) (g : G) : IsSemisimple (M g).carrier := by
  have := Γ.isSemisimple_one hC
  obtain ⟨W, Y, π, hπ⟩ := (Γ.prod (inv_mul_cancel g)).exists_epi_pure Γ.unitObj
  have : IsSplitEpi π := IsSemisimple.isSplitEpi_of_epi_of_isLocallyFinite k π
  have := Γ.isEquivalence_mulRightOne_unitObj g
  let R := Γ.mulRightOne Γ.unitObj g
  let P := (Γ.prod (mul_inv_cancel g)).functor.functor.flip.obj W
  obtain ⟨_, _, _⟩ := (Γ.prod (mul_inv_cancel g)).functor.isRightExactBilinear.2 W
  let Q := (Γ.prod (one_mul g)).functor.functor.flip.obj Y
  let a (X : (M g).carrier) : Q.obj (P.obj X) ≅ Γ.box (mul_one g) X (Γ.box (inv_mul_cancel g) W Y) :=
    (Γ.assoc (mul_inv_cancel g) (inv_mul_cancel g) (one_mul g) (mul_one g)).iso X W Y
  have ha : ∀ {X X' : (M g).carrier} (f : X ⟶ X'), Q.map (P.map f) ≫ (a X').hom =
      (a X).hom ≫ ((Γ.prod (mul_one g)).functor.functor.map f).app _ := fun {X X'} f =>
    (Γ.assoc (mul_inv_cancel g) (inv_mul_cancel g) (one_mul g) (mul_one g)).naturality₁ f W Y
  let s : R ⟶ P ⋙ Q :=
    { app X := ((Γ.prod (mul_one g)).functor.functor.obj X).map (section_ π) ≫ (a X).inv
      naturality {X X'} f := by
        rw [← cancel_mono (a X').hom]
        simp only [Category.assoc, Functor.comp_map, Iso.inv_hom_id, Category.comp_id, ha,
          Iso.inv_hom_id_assoc]
        exact (NatTrans.naturality _ _).symm }
  let r : P ⋙ Q ⟶ R :=
    { app X := (a X).hom ≫ ((Γ.prod (mul_one g)).functor.functor.obj X).map π
      naturality {X X'} f := by
        rw [Functor.comp_map, reassoc_of% ha f, Category.assoc]
        exact congrArg _ (NatTrans.naturality _ _).symm }
  have hsr : s ≫ r = 𝟙 R := by
    ext X
    simp only [s, r, NatTrans.comp_app, Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp,
      IsSplitEpi.id, CategoryTheory.Functor.map_id]
    rfl
  let u : R ⋙ R.inv ≅ 𝟭 _ := R.asEquivalence.unitIso.symm
  refine isSemisimple_of_retract_comp k P (Q ⋙ R.inv)
    (u.inv ≫ Functor.whiskerRight s R.inv ≫ (Functor.associator _ _ _).hom)
    ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight r R.inv ≫ u.hom) ?_
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Functor.whiskerRight_comp_assoc, hsr, Functor.whiskerRight_id', Category.id_comp,
    Iso.inv_hom_id]

include Γ in
/-- Every object is a retract of a product, in any two degrees with the given product. -/
theorem nonempty_retract_box (hC : IsFusion k C.carrier) {g h m : G} (p : g * h = m)
    (z : (M m).carrier) : ∃ (W : (M g).carrier) (Y : (M h).carrier),
      Nonempty (Retract z (Γ.box p W Y)) := by
  have := Γ.isSemisimple_comp hC m
  obtain ⟨W, Y, π, hπ⟩ := (Γ.prod p).exists_epi_pure z
  have : IsSplitEpi π := IsSemisimple.isSplitEpi_of_epi_of_isLocallyFinite k π
  exact ⟨W, Y, ⟨{ i := section_ π, r := π, retract := IsSplitEpi.id π }⟩⟩

include Γ in
/-- No category of gluing data over a fusion category is zero. -/
theorem exists_not_isZero (hC : IsFusion k C.carrier) (g : G) :
    ∃ x : (M g).carrier, ¬ IsZero x := by
  obtain ⟨x, y, π, hπ⟩ := (Γ.prod (mul_inv_cancel g)).exists_epi_pure Γ.unitObj
  refine ⟨x, fun hx => Γ.not_isZero_unitObj hC (IsZero.of_epi π ?_)⟩
  exact ((Γ.prod (mul_inv_cancel g)).functor.functor.flip.obj y).map_isZero hx

/-- The endomorphisms of an object that generates the category of degree one freely under `C`
are the scalars. -/
theorem bijective_algebraMap_end (hC : IsFusion k C.carrier) {x : (M 1).carrier}
    (hx : ((MonoidalLeftAction.curriedAction C.carrier (M 1).carrier).flip.obj x).IsEquivalence) :
    Function.Bijective (algebraMap k (End x)) := by
  have := hC
  let F := (MonoidalLeftAction.curriedAction C.carrier (M 1).carrier).flip.obj x
  obtain ⟨_, _, -⟩ := (M 1).leftAction_bilinear.2 x
  have : F.IsEquivalence := hx
  let l : F.obj (𝟙_ C.carrier) ≅ x := λₗ x
  have key : ∀ a : k, F.map (a • 𝟙 (𝟙_ C.carrier)) = l.hom ≫ (a • 𝟙 x) ≫ l.inv := fun a => by
    rw [Functor.map_smul, CategoryTheory.Functor.map_id]
    simp
  refine ⟨fun a b h => ?_, fun f => ?_⟩
  · refine hC.unit_end.1 (F.map_injective ?_)
    change F.map (a • 𝟙 (𝟙_ C.carrier)) = F.map (b • 𝟙 (𝟙_ C.carrier))
    rw [key, key]
    exact congrArg (fun t : x ⟶ x => l.hom ≫ t ≫ l.inv) h
  · obtain ⟨a, ha⟩ := hC.unit_end.2 (F.preimage (l.hom ≫ f ≫ l.inv))
    refine ⟨a, ?_⟩
    have h : F.map (a • 𝟙 (𝟙_ C.carrier)) = l.hom ≫ f ≫ l.inv :=
      (congrArg F.map ha).trans (F.map_preimage _)
    rwa [key, cancel_epi, cancel_mono] at h

section Total

variable {Γ}

theorem sum_apply {X Y : Γ.Total} {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) (m : G) :
    (∑ i ∈ s, f i) m = ∑ i ∈ s, f i m :=
  map_sum (AddMonoidHom.mk' (fun e : X ⟶ Y => e m) fun _ _ => rfl) f s

/-- The glued category has finite biproducts. -/
instance : HasFiniteBiproducts Γ.Total :=
  ⟨fun n => ⟨fun F => by
    let b : Bicone F :=
      { pt := ⟨fun g => ⨁ fun j => (F j).obj g⟩
        π j g := biproduct.π (fun j => (F j).obj g) j
        ι j g := biproduct.ι (fun j => (F j).obj g) j
        ι_π j j' := by
          split_ifs with h
          · subst h
            exact hom_ext fun g => biproduct.ι_π_self (fun j => (F j).obj g) j
          · exact hom_ext fun g => biproduct.ι_π_ne (fun j => (F j).obj g) h }
    exact HasBiproduct.mk ⟨b, isBilimitOfTotal b
      (hom_ext fun g => (sum_apply _ _ g).trans biproduct.total)⟩⟩⟩

variable (Γ) in
/-- The map out of a family concentrated in degree `g` given in that degree. -/
def fromSingle {g : G} {x : (M g).carrier} {Y : Γ.Total} (f : x ⟶ Y.obj g) :
    (Γ.single g).obj x ⟶ Y :=
  letI := Classical.decEq G
  Function.update (β := fun m => ((Γ.single g).obj x).obj m ⟶ Y.obj m) (fun _ => 0) g
    ((Γ.singleSelfIso g x).hom ≫ f)

variable (Γ) in
/-- The map into a family concentrated in degree `g` given in that degree. -/
def toSingle {g : G} {x : (M g).carrier} {Y : Γ.Total} (f : Y.obj g ⟶ x) :
    Y ⟶ (Γ.single g).obj x :=
  letI := Classical.decEq G
  Function.update (β := fun m => Y.obj m ⟶ ((Γ.single g).obj x).obj m) (fun _ => 0) g
    (f ≫ (Γ.singleSelfIso g x).inv)

@[simp]
theorem fromSingle_self {g : G} {x : (M g).carrier} {Y : Γ.Total} (f : x ⟶ Y.obj g) :
    Γ.fromSingle f g = (Γ.singleSelfIso g x).hom ≫ f := by
  classical
  exact Function.update_self ..

@[simp]
theorem toSingle_self {g : G} {x : (M g).carrier} {Y : Γ.Total} (f : Y.obj g ⟶ x) :
    Γ.toSingle f g = f ≫ (Γ.singleSelfIso g x).inv := by
  classical
  exact Function.update_self ..

theorem fromSingle_hom_ext {g : G} {x : (M g).carrier} {Y : Γ.Total}
    {f f' : (Γ.single g).obj x ⟶ Y} (h : f g = f' g) : f = f' :=
  hom_ext fun m => by
    by_cases hm : g = m
    · subst hm
      exact h
    · exact (Γ.isZero_single hm x).eq_of_src _ _

/-- Families concentrated in different degrees have no maps between them. -/
theorem single_hom_eq_zero {g g' : G} (h : g ≠ g') {x : (M g).carrier} {x' : (M g').carrier}
    (f : (Γ.single g).obj x ⟶ (Γ.single g').obj x') : f = 0 :=
  fromSingle_hom_ext ((Γ.isZero_single h.symm x').eq_of_tgt _ _)

variable [Finite G]

/-- Finitely many simple objects of the glued category in single degrees with the Schur property
and finite-dimensional morphism spaces have biproducts exhausting it. -/
theorem exists_simple_family (hC : IsFusion k C.carrier) :
    ∃ (I : Type w) (_ : Finite I) (d : I → G) (x : ∀ i, (M (d i)).carrier),
      (∀ i, Simple (x i)) ∧
      (∀ i j (f : (Γ.single (d i)).obj (x i) ⟶ (Γ.single (d j)).obj (x j)), f = 0 ∨ IsIso f) ∧
      (∀ i j, Module.Finite k ((Γ.single (d i)).obj (x i) ⟶ (Γ.single (d j)).obj (x j))) ∧
      ∀ X : Γ.Total, ∃ (n : ℕ) (c : Fin n → I)
        (b : Bicone fun a => (Γ.single (d (c a))).obj (x (c a))),
        Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) := by
  classical
  have := Fintype.ofFinite G
  have hs : ∀ g, IsSemisimple (M g).carrier := Γ.isSemisimple_comp hC
  have hl : ∀ g, ∃ (n : ℕ) (S : Fin n → (M g).carrier),
      (∀ i, Simple (S i)) ∧ ∀ X : (M g).carrier, Simple X → ∃ i, Nonempty (X ≅ S i) :=
    fun g => IsFiniteAbelian.finite_simples (k := k) (C := (M g).carrier)
  choose n S hS hall using hl
  refine ⟨Σ g, Fin (n g), inferInstance, Sigma.fst, fun i => S i.1 i.2, fun i => hS i.1 i.2,
    fun i j f => ?_, fun i j => ?_, fun X => ?_⟩
  · obtain ⟨g, a⟩ := i
    obtain ⟨g', a'⟩ := j
    by_cases h : g = g'
    · subst h
      have : Simple (((Γ.single g).obj (S g a)).obj g) := by
        have := hS g a
        exact Simple.of_iso (Γ.singleSelfIso g (S g a))
      have : Simple (((Γ.single g).obj (S g a')).obj g) := by
        have := hS g a'
        exact Simple.of_iso (Γ.singleSelfIso g (S g a'))
      refine (eq_zero_or_isIso_of_isLocallyFinite k (f g)).imp
        (fun h => fromSingle_hom_ext h) fun hf => ?_
      have := hf
      exact ⟨Γ.fromSingle ((Γ.singleSelfIso g _).inv ≫ inv (f g)),
        fromSingle_hom_ext (by simp), fromSingle_hom_ext (by simp)⟩
    · exact Or.inl (single_hom_eq_zero h f)
  · have : ∀ m, Module.Finite k (((Γ.single i.1).obj (S i.1 i.2)).obj m ⟶
        ((Γ.single j.1).obj (S j.1 j.2)).obj m) := fun m => IsLocallyFinite.finite_hom _ _
    exact (inferInstance : Module.Finite k (∀ m, ((Γ.single i.1).obj (S i.1 i.2)).obj m ⟶
      ((Γ.single j.1).obj (S j.1 j.2)).obj m))
  · have hd : ∀ g, ∃ (l : ℕ) (T : Fin l → (M g).carrier) (b : Bicone T),
        (∀ a, Simple (T a)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X.obj g ≅ b.pt) :=
      fun g => (hs g).isSemisimpleObject (X.obj g)
    choose l T b hT hb φ using hd
    choose c hc using fun g a => hall g (T g a) (hT g a)
    let e := Fintype.equivFin (Σ g, Fin (l g))
    let q (i : Σ g, Fin (l g)) : Σ g, Fin (n g) := ⟨i.1, c i.1 i.2⟩
    let π (i : Σ g, Fin (l g)) : X ⟶ (Γ.single (q i).1).obj (S (q i).1 (q i).2) :=
      Γ.toSingle ((φ i.1).some.hom ≫ (b i.1).π i.2 ≫ (hc i.1 i.2).some.hom)
    let ι (i : Σ g, Fin (l g)) : (Γ.single (q i).1).obj (S (q i).1 (q i).2) ⟶ X :=
      Γ.fromSingle ((hc i.1 i.2).some.inv ≫ (b i.1).ι i.2 ≫ (φ i.1).some.inv)
    have hιπ : ∀ i, ι i ≫ π i = 𝟙 _ := fun ⟨g, a⟩ =>
      fromSingle_hom_ext (by simp [ι, π, q])
    have hne : ∀ i j, i ≠ j → ι i ≫ π j = 0 := by
      rintro ⟨g, a⟩ ⟨g', a'⟩ h
      by_cases hg : g = g'
      · subst hg
        have h' : a ≠ a' := fun e => h (by rw [e])
        refine fromSingle_hom_ext ?_
        change (ι ⟨g, a⟩ ≫ π ⟨g, a'⟩) g = 0
        simp [ι, π, q, bicone_ι_π_ne_assoc (b g) h']
      · exact single_hom_eq_zero hg _
    refine ⟨_, fun i => q (e.symm i),
      { pt := X, π := fun i => π (e.symm i), ι := fun i => ι (e.symm i), ι_π := ?_ },
      ⟨isBilimitOfTotal _ (hom_ext fun m => ?_)⟩, ⟨Iso.refl X⟩⟩
    · intro i j
      split_ifs with h
      · subst h
        exact hιπ _
      · exact hne _ _ fun e' => h (e.symm.injective e')
    · change (∑ i, π (e.symm i) ≫ ι (e.symm i)) m = 𝟙 (X.obj m)
      rw [Equiv.sum_comp e.symm fun i => π i ≫ ι i, sum_apply, Fintype.sum_sigma,
        Finset.sum_eq_single m]
      · calc ∑ a, (π ⟨m, a⟩ ≫ ι ⟨m, a⟩) m
            = ∑ a, (φ m).some.hom ≫ ((b m).π a ≫ (b m).ι a) ≫ (φ m).some.inv :=
              Finset.sum_congr rfl fun a _ => by simp [π, ι, q]
          _ = 𝟙 _ := by
            rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, IsBilimit.total (hb m).some,
              Category.id_comp, Iso.hom_inv_id]
      · intro g _ hg
        refine Finset.sum_eq_zero fun a _ => ?_
        change π ⟨g, a⟩ m ≫ ι ⟨g, a⟩ m = 0
        rw [(Γ.isZero_single hg _).eq_of_tgt (π ⟨g, a⟩ m) 0, zero_comp]
      · simp

/-- The glued category is semisimple. -/
theorem isSemisimple_total (hC : IsFusion k C.carrier) : IsSemisimple Γ.Total := by
  obtain ⟨I, _, d, x, -, hschur, -, hdec⟩ := Γ.exists_simple_family hC
  exact SemisimpleAbelian.isSemisimple_of_family (fun i => (Γ.single (d i)).obj (x i)) hschur hdec

/-- The glued category is finite. -/
theorem isFiniteAbelian_total (hC : IsFusion k C.carrier) : IsFiniteAbelian k Γ.Total := by
  obtain ⟨I, _, d, x, -, hschur, hfin, hdec⟩ := Γ.exists_simple_family hC
  let S := fun i => (Γ.single (d i)).obj (x i)
  obtain ⟨m, R, hR⟩ := SemisimpleAbelian.exists_list_of_family S
  refine SemisimpleAbelian.isFiniteAbelian_of_schur k (· ∈ Set.range S)
    (SemisimpleAbelian.schur_range_of_family S hschur) ?_
    (SemisimpleAbelian.forall_bicone_range_of_family S hdec) R hR
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  exact hfin i j

instance (X : Γ.Total) : (Γ.tensor.obj X).Additive :=
  ⟨fun {_ _ f f'} => Γ.tensorHom_add_right _ f f'⟩

instance (X : Γ.Total) : (Γ.tensor.obj X).Linear k :=
  ⟨fun f r => Γ.tensorHom_smul_right _ r f⟩

instance (Y : Γ.Total) : (Γ.tensor.flip.obj Y).Additive :=
  ⟨fun {_ _ f f'} => Γ.tensorHom_add_left f f' _⟩

instance (Y : Γ.Total) : (Γ.tensor.flip.obj Y).Linear k :=
  ⟨fun f r => Γ.tensorHom_smul_left r f _⟩

/-- Multiplication by a family on either side has a right adjoint. -/
theorem exists_rightAdjoint_tensor (hC : IsFusion k C.carrier) (X : Γ.Total) :
    (∃ R, Nonempty (Γ.tensor.obj X ⊣ R)) ∧ ∃ R, Nonempty (Γ.tensor.flip.obj X ⊣ R) := by
  have := Γ.isSemisimple_total hC
  have := Γ.isFiniteAbelian_total hC
  constructor
  · obtain ⟨R, hR, -⟩ := IsFiniteAbelian.exists_rightAdjoint_of_isSemisimple (k := k)
      (F := Γ.tensor.obj X) ⟨inferInstance, inferInstance,
        preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k _⟩
    exact ⟨R, hR⟩
  · obtain ⟨R, hR, -⟩ := IsFiniteAbelian.exists_rightAdjoint_of_isSemisimple (k := k)
      (F := Γ.tensor.flip.obj X) ⟨inferInstance, inferInstance,
        preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k _⟩
    exact ⟨R, hR⟩

omit [Finite G] in
/-- Restriction to a degree identifies the endomorphisms of a family concentrated there. -/
theorem bijective_algebraMap_end_single {g : G} {x : (M g).carrier}
    (hx : Function.Bijective (algebraMap k (End x))) :
    Function.Bijective (algebraMap k (End ((Γ.single g).obj x))) := by
  let i := Γ.singleSelfIso g x
  refine ⟨fun a b h => hx.1 ?_, fun f => ?_⟩
  · have h' : a • 𝟙 (((Γ.single g).obj x).obj g) = b • 𝟙 (((Γ.single g).obj x).obj g) :=
      congrArg (fun t : (Γ.single g).obj x ⟶ (Γ.single g).obj x => t g) h
    have h'' := congrArg (fun t => i.inv ≫ t ≫ i.hom) h'
    simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id] at h''
    exact h''
  · obtain ⟨a, ha⟩ := hx.2 (i.inv ≫ f g ≫ i.hom)
    refine ⟨a, fromSingle_hom_ext ?_⟩
    change a • 𝟙 _ = f g
    have ha' : a • 𝟙 x = i.inv ≫ f g ≫ i.hom := ha
    rw [← cancel_epi i.inv, ← cancel_mono i.hom, Category.assoc, Category.assoc, ← ha']
    simp

end Total

end GluingData

end TensorCat

end
