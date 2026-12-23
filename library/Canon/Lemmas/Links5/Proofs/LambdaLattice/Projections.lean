import Canon.Lemmas.Links5.Proofs.LambdaLattice.Balanced
import Canon.Lemmas.Links5.Proofs.LambdaLattice.OfPowerModel
import Canon.Lemmas.Links5.Proofs.LambdaLattice.SecondRow

/-!
# The Jones projections of a lattice of tensor powers
-/

universe v u

namespace Links5

open TensorCat CategoryTheory MonoidalCategory MonoidalLeftAction DaggerCategory
open Canon (tensorPow tensorPowSuccIso)
open Canon.Subfactor.StandardLambdaLattice (evalLast insertLast mulFirst)

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄} {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [DaggerCategory C] {M : Type u} [Category.{v} M] [Preadditive M]
  [Linear ℂ M] [MonoidalLeftAction C M] [DaggerCategory M] {X : M} {conj : M ⥤ C}
  [conj.LeftLinear C] {U : Canon.UnitaryModuleStructure C M}
  {rbar : ∀ c : C, c ⟶ conj.obj (c ⊙ₗ X)} {r : ∀ m : M, m ⟶ conj.obj m ⊙ₗ X} {d : ℝ}
  {A : C} {e : ((actionRight C X).op ⋙ yoneda.obj X).RepresentableBy A} {b : conj.obj X ≅ A}
  {t c : ℂ} {ψ : ∀ n, End (tensorPow A n) →ₐ[ℂ] 𝔄} {ψ' : ∀ n, End (tensorPow A n ⊙ₗ X) →ₐ[ℂ] 𝔄}

namespace IsPowerModel

variable (h : IsPowerModel L U e t c ψ ψ') (hs : IsSolution X conj rbar r d) (hU : HasDaggers U)
  (hb : IsComparison e b r)

include h hs hU hb

/-- The odd Jones projections, through the comparison with the tensor powers. -/
theorem e_odd_eq (n : ℕ) : L.e (2 * n + 1) = t⁻¹ • evenMap b ψ (n + 1)
    (((evenPower b (n + 1)).hom ≫ dagger (evenPower b (n + 1)).hom) ≫
      dagger (rbar (evenObj C X conj n)) ≫
        (dagger (evenPower b n).inv ≫ (evenPower b n).inv) ≫ rbar (evenObj C X conj n)) := by
  have h1 : insertLast e n = (evenPower b n).inv ≫ rbar (evenObj C X conj n) ≫
      (evenPower b (n + 1)).hom := by
    rw [← evenPower_comp_insertLast hs hU hb n, Iso.inv_hom_id_assoc]
  rw [h.e_odd, ← evenMap_isoConj (b := b)]
  refine congrArg (fun f => t⁻¹ • evenMap b ψ (n + 1) f) ?_
  change (evenPower b (n + 1)).hom ≫ (U.dagger (insertLast e n) ≫
    insertLast e n) ≫ (evenPower b (n + 1)).inv = _
  rw [hU.dagger_eq, h1, dagger_comp, dagger_comp]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The even Jones projections, through the comparison with the tensor powers. -/
theorem e_even_eq (n : ℕ) : L.e (2 * n + 2) = c⁻¹ • oddMap b ψ' (n + 1)
    ((dagger (r (evenObj C X conj n ⊙ₗ X)) ≫
      ((evenPower b n).hom ≫ dagger (evenPower b n).hom) ⊵ₗ X ≫ r (evenObj C X conj n ⊙ₗ X)) ≫
        (dagger (evenPower b (n + 1)).inv ≫ (evenPower b (n + 1)).inv) ⊵ₗ X) := by
  have h1 : evalLast e n = (evenPower b (n + 1)).inv ⊵ₗ X ≫
      dagger (r (evenObj C X conj n ⊙ₗ X)) ≫ (evenPower b n).hom ⊵ₗ X := by
    rw [← evenPower_comp_evalLast hs hU hb n, inv_hom_actionHomLeft_assoc]
  rw [h.e_even, ← oddMap_isoConj (b := b)]
  refine congrArg (fun f => c⁻¹ • oddMap b ψ' (n + 1) f) ?_
  change (evenPower b (n + 1)).hom ⊵ₗ X ≫ (evalLast e n ≫
    U.moduleDagger (evalLast e n)) ≫ (evenPower b (n + 1)).inv ⊵ₗ X = _
  rw [hU.moduleDagger_eq, h1, dagger_comp, dagger_comp, dagger_dagger, hU.dagger_actionHomLeft,
    hU.dagger_actionHomLeft, comp_actionHomLeft, comp_actionHomLeft]
  simp only [Category.assoc, hom_inv_actionHomLeft_assoc]

/-- The first Jones projection is twisted by the failure of the comparison to be unitary. -/
theorem e_one_eq : L.e 1 = t⁻¹ • (evenMap b ψ 1
      ((dagger (rbar (𝟙_ C)) ≫ rbar (𝟙_ C) : evenObj C X conj 1 ⟶ evenObj C X conj 1)) *
    evenMap b ψ 1 ((evenPower b 1).hom ≫ dagger (evenPower b 1).hom)) := by
  rw [← map_mul]
  refine (h.e_odd_eq hs hU hb 0).trans (congrArg (fun f => t⁻¹ • evenMap b ψ 1 f) ?_)
  change _ ≫ _ ≫ (dagger (𝟙 (𝟙_ C)) ≫ 𝟙 (𝟙_ C)) ≫ _ = _ ≫ _
  rw [dagger_id, Category.id_comp, Category.id_comp]

/-- The second Jones projection is twisted by the failure of the comparison to be unitary. -/
theorem e_two_eq : L.e 2 = c⁻¹ • (evenMap b ψ 1
      (dagger (evenPower b 1).inv ≫ (evenPower b 1).inv) *
    oddMap b ψ' 1 (dagger (r (𝟙_ C ⊙ₗ X)) ≫ r (𝟙_ C ⊙ₗ X) :
      evenObj C X conj 1 ⊙ₗ X ⟶ evenObj C X conj 1 ⊙ₗ X)) := by
  rw [← (h.isRowModel hs hU hb).map_action, ← map_mul]
  refine (h.e_even_eq hs hU hb 0).trans (congrArg (fun f => c⁻¹ • oddMap b ψ' 1 f) ?_)
  change (_ ≫ (𝟙 (𝟙_ C) ≫ dagger (𝟙 (𝟙_ C))) ⊵ₗ X ≫ _) ≫ _ = _ ≫ _
  rw [dagger_id, Category.id_comp, id_actionHomLeft, Category.id_comp]

end IsPowerModel

end Links5
