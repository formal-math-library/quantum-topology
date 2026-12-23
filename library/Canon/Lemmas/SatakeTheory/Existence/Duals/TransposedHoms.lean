import Canon.Lemmas.CategoryTheory.DualityFunctor
import Canon.Lemmas.Comodule.Tannaka.CorestrictionEquivalence
import Canon.Lemmas.SatakeTheory.Existence.Duals.ChevalleyDual

/-!
# Transposed maps of representations

A contravariant functor of a linear monoidal category to itself that keeps tensor products, is fully
faithful and fixes given objects up to isomorphism turns the maps from tensor products of two of
these objects to a third into the maps back, and associated sums of composites into such sums.  The
duals read through a Chevalley involution fix the irreducible representations of a connected
reductive group.

## Main definitions and results

* `SatakeTheory.HasTransposedHoms`: maps from tensor products of given objects are transposed.
* `SatakeTheory.HasTransposedHoms.of_map`: transposed maps along a monoidal functor.
* `SatakeTheory.hasTransposedHoms`: the transposed maps of irreducible representations.
-/

universe v v' u u'

open CategoryTheory MonoidalCategory Opposite HopfAlgebra FDComod Functor.LaxMonoidal
  Functor.Monoidal Functor.OplaxMonoidal

noncomputable section

namespace SatakeTheory

section Functor

variable {I : Type*} (R : Type*) [Semiring R] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear R C]

/-- **Transposed maps**: the maps from a tensor product of two of the objects to a third correspond
to the maps back, and sums of composites that are associated to sums that are. -/
def HasTransposedHoms (s : I → C) : Prop :=
  ∃ star : ∀ i j l, (s i ⊗ s j ⟶ s l) ≃ₗ[R] (s l ⟶ s i ⊗ s j),
    ∀ {i j g l : I} {κ κ' : Type} [Fintype κ] [Fintype κ'] (m : κ → I)
      (p : ∀ x, s i ⊗ s j ⟶ s (m x)) (q : ∀ x, s (m x) ⊗ s g ⟶ s l) (m' : κ' → I)
      (p' : ∀ x, s j ⊗ s g ⟶ s (m' x)) (q' : ∀ x, s i ⊗ s (m' x) ⟶ s l),
      ∑ x, p x ▷ s g ≫ q x = (α_ _ _ _).hom ≫ ∑ x, s i ◁ p' x ≫ q' x →
        (∑ x, star _ _ _ (q x) ≫ star _ _ _ (p x) ▷ s g) ≫ (α_ _ _ _).hom =
          ∑ x, star _ _ _ (q' x) ≫ s i ◁ star _ _ _ (p' x)

variable {R}

/-- Objects whose images under a fully faithful monoidal functor have transposed maps have them. -/
theorem HasTransposedHoms.of_map {E : Type u'} [Category.{v'} E] [MonoidalCategory E]
    [Preadditive E] [Linear R E] (F : C ⥤ E) [F.Monoidal] [F.Full] [F.Faithful] [F.Additive]
    [F.Linear R] {s : I → C} (h : HasTransposedHoms R fun i => F.obj (s i)) :
    HasTransposedHoms R s := by
  obtain ⟨star, h⟩ := h
  beta_reduce at star h
  let e (X Y : C) : (X ⟶ Y) ≃ₗ[R] (F.obj X ⟶ F.obj Y) :=
    LinearEquiv.ofBijective (F.mapLinearMap R) ⟨F.map_injective, F.map_surjective⟩
  let star' (i j l : I) : (s i ⊗ s j ⟶ s l) ≃ₗ[R] (s l ⟶ s i ⊗ s j) :=
    (((e _ _).trans (Linear.homCongr R (μIso F (s i) (s j)).symm (Iso.refl _))).trans
      (star i j l)).trans ((Linear.homCongr R (Iso.refl _) (μIso F (s i) (s j))).trans (e _ _).symm)
  have hs {i j l : I} (f : s i ⊗ s j ⟶ s l) :
      F.map (star' i j l f) = star i j l (μ F _ _ ≫ F.map f) ≫ μ F _ _ := by
    refine ((e _ _).apply_symm_apply _).trans ?_
    change (𝟙 _ ≫ star i j l (((μIso F _ _).symm.inv ≫ F.map f) ≫ 𝟙 _)) ≫ μ F _ _ = _
    rw [Category.comp_id, Category.id_comp]
    rfl
  refine ⟨star', ?_⟩
  intro i j g l κ κ' _ _ m p q m' p' q' hpq
  have h₁ (x) : F.map (star' _ _ _ (q x) ≫ star' _ _ _ (p x) ▷ s g) =
      (star _ _ _ (μ F _ _ ≫ F.map (q x)) ≫ star _ _ _ (μ F _ _ ≫ F.map (p x)) ▷ F.obj (s g)) ≫
        μ F _ _ ▷ F.obj (s g) ≫ μ F _ _ := by
    rw [F.map_comp, map_whiskerRight, hs, hs]
    simp
  have h₂ (x) : F.map (star' _ _ _ (q' x) ≫ s i ◁ star' _ _ _ (p' x)) =
      (star _ _ _ (μ F _ _ ≫ F.map (q' x)) ≫ F.obj (s i) ◁ star _ _ _ (μ F _ _ ≫ F.map (p' x))) ≫
        F.obj (s i) ◁ μ F _ _ ≫ μ F _ _ := by
    rw [F.map_comp, map_whiskerLeft, hs, hs]
    simp
  have H := h m (fun x => μ F _ _ ≫ F.map (p x)) (fun x => μ F _ _ ≫ F.map (q x)) m'
    (fun x => μ F _ _ ≫ F.map (p' x)) (fun x => μ F _ _ ≫ F.map (q' x)) ?_
  · refine F.map_injective ?_
    rw [F.map_comp, F.map_sum, F.map_sum]
    simp_rw [h₁, h₂]
    rw [← Preadditive.sum_comp, ← Preadditive.sum_comp, ← H]
    simp
  · have h₃ := congrArg (fun f => (μ F _ _ ▷ F.obj (s g) ≫ μ F _ _) ≫ F.map f) hpq
    simpa [Preadditive.comp_sum] using h₃

/-- Maps from tensor products are transposed by a contravariant monoidal functor that fixes the
objects. -/
theorem HasTransposedHoms.of_functor (D : Cᵒᵖ ⥤ C) [D.Monoidal]
    (e : ∀ X Y : C, (X ⟶ Y) ≃ₗ[R] (D.obj (op Y) ⟶ D.obj (op X)))
    (he : ∀ {X Y : C} (f : X ⟶ Y), e X Y f = D.map f.op) {s : I → C}
    (θ : ∀ i, D.obj (op (s i)) ≅ s i) : HasTransposedHoms R s := by
  let c (i j : I) : D.obj (op (s i) ⊗ op (s j)) ≅ s i ⊗ s j :=
    (μIso D (op (s i)) (op (s j))).symm ≪≫ (θ i ⊗ᵢ θ j)
  let star (i j l : I) : (s i ⊗ s j ⟶ s l) ≃ₗ[R] (s l ⟶ s i ⊗ s j) :=
    (e _ _).trans (Linear.homCongr R (θ l) (c i j))
  have hs {i j l : I} (f : s i ⊗ s j ⟶ s l) : star i j l f = (θ l).inv ≫ D.map f.op ≫ (c i j).hom :=
    (congrArg (fun x => ((θ l).inv ≫ x) ≫ (c i j).hom) (he f)).trans (Category.assoc _ _ _)
  refine ⟨star, ?_⟩
  intro i j g l κ κ' _ _ m p q m' p' q' h
  have h₁ (x) : star _ _ _ (q x) ≫ star _ _ _ (p x) ▷ s g = (θ l).inv ≫ e _ _ (p x ▷ s g ≫ q x) ≫
      δ D (op (s i) ⊗ op (s j)) (op (s g)) ≫ ((c i j).hom ⊗ₘ (θ g).hom) := by
    have h₀ : (c (m x) g).hom ≫ ((θ (m x)).inv ≫ D.map (p x).op ≫ (c i j).hom) ▷ s g =
        D.map ((p x).op ▷ op (s g)) ≫ δ D _ _ ≫ ((c i j).hom ⊗ₘ (θ g).hom) := by
      rw [← δ_natural_left_assoc, whiskerRight_comp_tensorHom]
      refine (Category.assoc _ _ _).trans (congrArg (δ D _ _ ≫ ·) ?_)
      exact (tensorHom_comp_whiskerRight _ _ _).trans (by rw [Iso.hom_inv_id_assoc])
    rw [hs, hs, he, Category.assoc, Category.assoc, h₀, ← Functor.map_comp_assoc]
    rfl
  have h₂ (x) : star _ _ _ (q' x) ≫ s i ◁ star _ _ _ (p' x) = (θ l).inv ≫
      e _ _ (s i ◁ p' x ≫ q' x) ≫ δ D (op (s i)) (op (s j) ⊗ op (s g)) ≫
        ((θ i).hom ⊗ₘ (c j g).hom) := by
    have h₀ : (c i (m' x)).hom ≫ s i ◁ ((θ (m' x)).inv ≫ D.map (p' x).op ≫ (c j g).hom) =
        D.map (op (s i) ◁ (p' x).op) ≫ δ D _ _ ≫ ((θ i).hom ⊗ₘ (c j g).hom) := by
      rw [← δ_natural_right_assoc, whiskerLeft_comp_tensorHom]
      refine (Category.assoc _ _ _).trans (congrArg (δ D _ _ ≫ ·) ?_)
      exact (tensorHom_comp_whiskerLeft _ _ _).trans (by rw [Iso.hom_inv_id_assoc])
    rw [hs, hs, he, Category.assoc, Category.assoc, h₀, ← Functor.map_comp_assoc]
    rfl
  have h₃ : δ D (op (s i) ⊗ op (s j)) (op (s g)) ≫ ((c i j).hom ⊗ₘ (θ g).hom) ≫ (α_ _ _ _).hom =
      D.map (α_ (op (s i)) (op (s j)) (op (s g))).hom ≫ δ D (op (s i)) (op (s j) ⊗ op (s g)) ≫
        ((θ i).hom ⊗ₘ (c j g).hom) := by
    change δ D _ _ ≫ ((δ D _ _ ≫ ((θ i).hom ⊗ₘ (θ j).hom)) ⊗ₘ (θ g).hom) ≫ _ =
      D.map _ ≫ δ D _ _ ≫ ((θ i).hom ⊗ₘ (δ D _ _ ≫ ((θ j).hom ⊗ₘ (θ g).hom)))
    rw [← whiskerRight_comp_tensorHom, ← whiskerLeft_comp_tensorHom, Category.assoc,
      MonoidalCategory.associator_naturality, Functor.OplaxMonoidal.associativity_assoc]
  simp_rw [h₁, h₂]
  rw [← Preadditive.comp_sum, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
    ← Preadditive.sum_comp, ← map_sum, ← map_sum, h, he, he, Category.assoc, Category.assoc,
    Category.assoc, h₃, ← Functor.map_comp_assoc]
  simp

/-- Maps from tensor products are transposed by the duals, followed by a fully faithful monoidal
functor, if this fixes the objects. -/
theorem HasTransposedHoms.of_dual [SymmetricCategory C] [MonoidalPreadditive C]
    [MonoidalLinear R C] [RightRigidCategory C] (K : C ⥤ C) [K.Monoidal] [K.Full] [K.Faithful]
    [K.Additive] [K.Linear R] {s : I → C}
    (θ : ∀ i, Nonempty ((opRightDualFunctor C ⋙ K).obj (op (s i)) ≅ s i)) :
    HasTransposedHoms R s :=
  .of_functor (opRightDualFunctor C ⋙ K) (fun X Y => (LinearEquiv.ofBijective
    { toFun := rightAdjointMate (X := X) (Y := Y)
      map_add' := rightAdjointMate_add
      map_smul' := rightAdjointMate_smul R }
    ⟨rightAdjointMate_injective, rightAdjointMate_surjective⟩).trans
      (LinearEquiv.ofBijective (K.mapLinearMap R) ⟨K.map_injective, K.map_surjective⟩))
    (fun _ => rfl) fun i => (θ i).some

end Functor

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- **Irreducible representations of a connected reductive group have transposed maps.** -/
theorem hasTransposedHoms (hH : IsReductive k H) {I : Type*} {s : I → FDComod k H}
    (hs : ∀ i, Simple (s i)) : HasTransposedHoms k s := by
  let _ : RightRigidCategory (FDComod k H) :=
    { rightDual := fun M => (nonempty_hasRightDual M).some }
  obtain ⟨ω, hω, h⟩ := exists_chevalleyDual k H hH
  have := isEquivalence_corestrict ω.toCoalgHom (Function.Involutive.bijective hω)
  have : (corestrict ω.toCoalgHom).Additive := { }
  have : (corestrict ω.toCoalgHom).Linear k := { }
  exact .of_dual (corestrict ω.toCoalgHom) fun i => h (s i)

end SatakeTheory
