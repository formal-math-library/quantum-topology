/-
The range of degrees of homological stability.
-/
import Canon.Lemmas.StableMappingClass.Assembly.Stages
import Canon.Lemmas.StableMappingClass.Tower.ChainSteps
import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree

/-!
# The range of degrees of homological stability

Every homomorphism is a bijection on homology of degree zero.  If the chains of every tower are
exact from the stage `4 q + 8` on, then adding a handle is a bijection on `H_i` for
`3 i + 3 ≤ g`, and so is forgetting `k` protected handles among `g + k`.

## Main results

* `StableMappingClass.Assembly.bijective_trivialMap_zero`: degree zero.
* `StableMappingClass.Assembly.bijective_stabExt_back_of_exact`: adding a handle.
* `StableMappingClass.Assembly.bijective_protectedIncl_of_exact`: forgetting protected handles.
-/

namespace StableMappingClass.Assembly

open CategoryTheory GroupStability Boundaries Tower groupHomology

noncomputable section

/-- Every homomorphism induces a bijection on homology of degree zero. -/
theorem bijective_trivialMap_zero {L G : Type} [Group L] [Group G] (φ : L →* G) :
    Function.Bijective (trivialMap φ 0) := by
  have h : trivialMap φ 0 = (H0IsoOfIsTrivial (Rep.trivial ℤ L ℤ)).hom ≫
      H0π (Rep.trivial ℤ G ℤ) := by
    rw [← cancel_epi (H0IsoOfIsTrivial (Rep.trivial ℤ L ℤ)).inv, Iso.inv_hom_id_assoc,
      H0IsoOfIsTrivial_inv_eq_π]
    exact (H0π_comp_map φ (trivialHom φ)).trans (Category.id_comp _)
  rw [h, ← H0IsoOfIsTrivial_inv_eq_π]
  exact (ConcreteCategory.isIso_iff_bijective _).1 inferInstance

/-- The stage from which the chains of the towers are exact up to degree `q`. -/
def exactFrom (q : ℕ) : ℕ := 4 * q + 8

/-- The chains of every tower are exact in the range. -/
def IsExactInRange : Prop :=
  ∀ p q N, exactFrom q ≤ N → ∀ k, k ≤ q →
    ∀ z ∈ Finsupp.supported ℤ ℤ (stageFaces p N (k + 1)), Acyclic.bd z = 0 →
      ∃ y ∈ Finsupp.supported ℤ ℤ (stageFaces p N (k + 2)), Acyclic.bd y = z

/-- Stability of the towers in the range. -/
theorem bijective_stageIncl_of_exact (H : IsExactInRange) :
    ∀ p q n, exactFrom q ≤ n → Function.Bijective (trivialMap (stageIncl p n.le_succ) q) :=
  fun p => Tower.bijective_trivialMap_stageIncl hasChainSteps p exactFrom
    (fun q => by simp only [exactFrom]; omega) (fun j q hj => by simp only [exactFrom]; omega)
    (H p)

/-- **Adding a handle** is a bijection on `H_i` for `3 i + 3 ≤ g`. -/
theorem bijective_stabExt_back_of_exact (H : IsExactInRange) {g i : ℕ} (hi : 3 * i + 3 ≤ g) :
    Function.Bijective (trivialMap (Handles.stabExt (backEmb g)) i) := by
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · exact bijective_trivialMap_zero _
  · exact bijective_stabExt_back exactFrom (bijective_stageIncl_of_exact H) i g
      (by simp only [exactFrom]; omega)

/-- **Forgetting protected handles** is a bijection on `H_i` when the other handles are enough:
`k` protected ones among `g + k`, with `3 i + 3 ≤ g`. -/
theorem bijective_protectedIncl_of_exact (H : IsExactInRange) {g i : ℕ} (k : ℕ)
    (hi : 3 * i + 3 ≤ g) :
    Function.Bijective (trivialMap (protectedIncl (g + k) k) i) := by
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · exact bijective_trivialMap_zero _
  · exact bijective_protectedIncl exactFrom
      (bijective_lastIncl exactFrom (bijective_stageIncl_of_exact H)) i k (g + k) (by omega)
      (by simp only [exactFrom]; omega)

end

end StableMappingClass.Assembly
