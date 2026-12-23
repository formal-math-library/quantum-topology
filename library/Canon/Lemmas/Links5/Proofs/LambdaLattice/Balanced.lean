import Canon.Lemmas.Links5.Proofs.LambdaLattice.TensorPower

/-!
# Standard solutions and endomorphisms of the dual

A standard solution of the conjugate equations is balanced for the endomorphisms of `X`. It is
balanced for the endomorphisms of the dual `X̄` too.
-/

universe v u

namespace Links5

open TensorCat CategoryTheory MonoidalCategory MonoidalLeftAction DaggerCategory
open Functor.OplaxLeftLinear

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M]
  [MonoidalLeftAction C M] [DaggerCategory M] {X : M} {conj : M ⥤ C} [conj.LeftLinear C]
  {U : Canon.UnitaryModuleStructure C M} {d : ℝ}

namespace IsSolution

variable {rbar : ∀ c : C, c ⟶ conj.obj (c ⊙ₗ X)} {r : ∀ m : M, m ⟶ conj.obj m ⊙ₗ X}
  (h : IsSolution X conj rbar r d)

include h

/-- A module endomorphism of `conj` is transposed to an endomorphism of `X`. -/
theorem exists_transpose (hU : HasDaggers U) (η : conj ⟶ conj)
    (hη : ∀ (c : C) (m : M), c ◁ η.app m ≫ (conjMul conj c m).hom =
      (conjMul conj c m).hom ≫ η.app (c ⊙ₗ m)) : ∃ f : X ⟶ X, ∀ c : C,
      (rbar c ≫ η.app (c ⊙ₗ X)) ⊵ₗ X ≫ dagger (r (c ⊙ₗ X)) = c ⊴ₗ f := by
  obtain ⟨i, hi⟩ : ∃ i : 𝟙_ C ⟶ conj.obj X, ∀ c : C, rbar c =
    (ρ_ c).inv ≫ c ◁ i ≫ (conjMul conj c X).hom := ⟨_, h.rbar_eq⟩
  refine ⟨(λₗ[C] X).inv ≫ (i ≫ η.app X) ⊵ₗ X ≫ dagger (r X), fun c => ?_⟩
  have h1 : (ρ_ c).inv ⊵ₗ X ≫ (αₗ c (𝟙_ C) X).hom = c ⊴ₗ (λₗ[C] X).inv := by
    rw [← cancel_epi ((ρ_ c).hom ⊵ₗ X), hom_inv_actionHomLeft_assoc, rightUnitor_actionHom,
      Category.assoc, ← actionHomRight_comp, Iso.hom_inv_id, actionHomRight_id, Category.comp_id]
  rw [hi, Category.assoc, Category.assoc, ← hη, ← whiskerLeft_comp_assoc, comp_actionHomLeft,
    comp_actionHomLeft, Category.assoc, Category.assoc, h.dagger_r_action hU,
    hom_inv_actionHomLeft_assoc, whiskerLeft_actionHomLeft]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% h1, ← actionHomRight_comp, ← actionHomRight_comp]

/-- The transpose gives the endomorphism of `conj` back. -/
theorem action_comp_of_transpose (hU : HasDaggers U) {η : conj ⟶ conj} {f : X ⟶ X}
    (hf : ∀ c : C, (rbar c ≫ η.app (c ⊙ₗ X)) ⊵ₗ X ≫ dagger (r (c ⊙ₗ X)) = c ⊴ₗ f) (m : M) :
    conj.obj m ⊴ₗ f ≫ dagger (r m) = η.app m ⊵ₗ X ≫ dagger (r m) := by
  rw [← hf, Category.assoc, ← h.naturality_dagger_r hU, ← comp_actionHomLeft_assoc, Category.assoc,
    ← η.naturality, reassoc_of% (h.rbar_comp m)]

end IsSolution

/-- A standard solution is balanced for the module endomorphisms of the dual. -/
theorem exists_smul_of_natTrans {rbar : 𝟭 C ⟶ actionRight C X ⋙ conj}
    {r : 𝟭 M ⟶ conj ⋙ actionRight C X} (hs : IsStandardSolution C X conj rbar r d)
    (h : IsSolution X conj (fun c => rbar.app c) (fun m => r.app m) d) (hU : HasDaggers U)
    (η : conj ⟶ conj)
    (hη : ∀ (c : C) (m : M), δₗ conj c m ≫ c ◁ η.app m = η.app (c ⊙ₗ m) ≫ δₗ conj c m) :
    ∃ s : ℂ, (∀ c : C, rbar.app c ≫ η.app (c ⊙ₗ X) ≫ dagger (rbar.app c) = s • 𝟙 c) ∧
      ∀ m : M, r.app m ≫ η.app m ⊵ₗ X ≫ dagger (r.app m) = s • 𝟙 m := by
  obtain ⟨f, hf⟩ := h.exists_transpose hU η fun c m => by
    have h1 : (conjMul conj c m).inv ≫ c ◁ η.app m = η.app (c ⊙ₗ m) ≫ (conjMul conj c m).inv :=
      hη c m
    rw [← cancel_epi (conjMul conj c m).inv, reassoc_of% h1, Iso.inv_hom_id, Category.comp_id,
      Iso.inv_hom_id_assoc]
  obtain ⟨s, hs₁, hs₂⟩ := hs.2.2.2.2.2.2.2 f
  refine ⟨s, fun c => Eq.trans ?_ (hs₁ c), fun m => Eq.trans ?_ (hs₂ m)⟩
  · have h1 : rbar.app c ≫ η.app (c ⊙ₗ X) = rbar.app c ≫ conj.map (c ⊴ₗ f) := by
      rw [← hf]
      exact (h.rbar_comp_map _).symm
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ dagger (rbar.app c)) h1).trans
      (Category.assoc _ _ _))
  · exact congrArg (r.app m ≫ ·) (h.action_comp_of_transpose hU hf m).symm

end Links5
