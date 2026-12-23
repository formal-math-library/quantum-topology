import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.CohomologyMap
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.Existence

/-!
# The cohomology of triangular lattices

A quotient of a bundle on a curve has at most the first cohomology of the bundle. Now let a bundle
be a sum of lines up to unitriangular matrices at the places. If the lines have large degrees, then
it has no first cohomology. If this holds for all lines but that of greatest height, then it has at
most the first cohomology of this line.

## Main definition

* `CurveField.IsTriangular`

## Main results

* `CurveField.mapH1_surjective`
* `CurveField.finrank_H1_divisorLattice_le`: the first cohomology of a line.
* `CurveField.IsTriangular.subsingleton_H1`
* `CurveField.IsTriangular.finrank_H1_le`
-/

noncomputable section

open AlgebraicSet Module
open SatakeTheory.CoarseFunctor
open scoped Matrix

namespace CurveField

variable {k F V : Type*} [Field k] [Field F] [Algebra k F] [AddCommGroup V] [Module k V]
  [Module F V] [IsScalarTower k F V] {L : Place k F → Submodule k V}

/-- A map of bundles that is onto at the generic point is onto on the first cohomology. -/
theorem mapH1_surjective {W : Type*} [AddCommGroup W] [Module k W] [Module F W]
    [IsScalarTower k F W] {M : Place k F → Submodule k W} {φ : V →ₗ[F] W}
    (h : ∀ x, φ ∈ Lambda.homLattice L M x) (hφ : Function.Surjective φ) :
    Function.Surjective (Lambda.mapH1 φ h) := fun y ↦ by
  classical
  obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  choose a ha using fun x ↦ hφ (b x)
  let a' (x : Place k F) : V := if b x ∈ M x then 0 else a x
  have ha' : a' ∈ adeles L := Set.Finite.subset hb fun x hx h ↦ hx (by simp [a', h])
  refine ⟨Submodule.Quotient.mk ⟨a', ha'⟩, (Submodule.Quotient.eq _).2 (Submodule.mem_sup_left
    (mem_boundedAdeles.2 fun x ↦ ?_))⟩
  change φ (a' x) - b x ∈ M x
  by_cases hx : b x ∈ M x
  · simp [a', hx]
  · simp [a', hx, ha]

variable [IsAlgClosed k] [IsCurveField k F]

/-- The dimension of the first cohomology of a line on a curve. -/
theorem finrank_H1_divisorLattice_le {D : Place k F →₀ ℤ} {r : ℕ} (h : -1 - r ≤ degree D) :
    finrank k (H1 (divisorLattice D)) ≤ genus k F + r := by
  classical
  obtain ⟨t, ht⟩ := exists_transcendental (k := k) (K := F)
  obtain ⟨x, -⟩ := exists_notMem_ring ht
  let E := D - Finsupp.single x (degree D + 1 + r)
  have hE : degree E = -1 - r := by
    rw [degree_sub, show degree (Finsupp.single x (degree D + 1 + r)) = degree D + 1 + r from
      Finsupp.sum_single_index rfl]
    ring
  have h1 := chi_divisorLattice E
  rw [chi, H0_divisorLattice_eq_bot (by omega), finrank_bot, hE] at h1
  have := (isLatticeFamily_divisorLattice E).isFiniteFamily.2
  have h2 := LinearMap.finrank_le_finrank_of_surjective (mapH1_surjective (L := divisorLattice E)
    (M := divisorLattice D) (φ := LinearMap.id) (fun y ↦ Lambda.mem_homLattice.2 fun f hf ↦ ?_)
    Function.surjective_id)
  · omega
  · refine hf.imp_right fun h2 ↦ le_trans ?_ h2
    rw [Finsupp.sub_apply, Finsupp.single_apply]
    split_ifs <;> omega

/-- A bundle on a curve in coordinates over the field of functions: at each place a matrix that is
unitriangular for given heights carries its lattice to a sum of lines. -/
structure IsTriangular {n : ℕ} (L : Place k F → Submodule k V) (e : V ≃ₗ[F] Fin n → F)
    (h : Fin n → ℤ) (U : Place k F → Matrix (Fin n) (Fin n) F) (D : Fin n → Place k F →₀ ℤ) :
    Prop where
  mem_iff : ∀ x v, v ∈ L x ↔ ∀ j, (e v ᵥ* U x) j ∈ divisorLattice (D j) x
  apply_of_le : ∀ x p q, h p ≤ h q → U x p q = (1 : Matrix (Fin n) (Fin n) F) p q

namespace IsTriangular

variable {n : ℕ} {e : V ≃ₗ[F] Fin n → F} {h : Fin n → ℤ}
  {U : Place k F → Matrix (Fin n) (Fin n) F} {D : Fin n → Place k F →₀ ℤ}
  (H : IsTriangular L e h U D) (hL : IsLatticeFamily L)
include H hL

/-- The coordinates of a function may be found in the order of the heights if the degrees of the
lines are large. -/
theorem exists_forall_sub_mem [CharZero k] {a : Place k F → V} (ha : a ∈ adeles L)
    (S : Finset (Fin n)) (hS : ∀ j ∈ S, ∀ p, h j < h p → p ∈ S)
    (hD : ∀ j ∉ S, 2 * (genus k F : ℤ) - 2 < degree (D j)) (w : V)
    (hw : ∀ x, ∀ j ∈ S, (e (a x - w) ᵥ* U x) j ∈ divisorLattice (D j) x) :
    ∃ w, ∀ x, a x - w ∈ L x := by
  induction hc : Sᶜ.card generalizing S w with
  | zero =>
    refine ⟨w, fun x ↦ (H.mem_iff x _).2 fun j ↦ hw x j ?_⟩
    rw [(Finset.compl_eq_empty_iff S).1 (Finset.card_eq_zero.1 hc)]
    exact Finset.mem_univ j
  | succ m ih =>
    obtain ⟨q, hq, hmax⟩ := Sᶜ.exists_max_image h (Finset.card_pos.1 (by omega))
    rw [Finset.mem_compl] at hq
    obtain ⟨c, hc'⟩ := Lambda.exists_forall_sub_mem (hD q hq)
      (a := fun x ↦ (e (a x - w) ᵥ* U x) q) <| by
        have h1 := sub_mem ha (diag_mem_adeles hL w)
        exact h1.subset fun x hx h2 ↦ hx ((H.mem_iff x _).1 h2 q)
    have h1 (x : Place k F) (j : Fin n) : (e (a x - (w + e.symm (Pi.single q c))) ᵥ* U x) j =
        (e (a x - w) ᵥ* U x) j - c * U x q j := by
      rw [← sub_sub, map_sub, e.apply_symm_apply, Matrix.sub_vecMul, Pi.sub_apply,
        Matrix.single_vecMul]
      rfl
    refine ih (insert q S) (fun j hj p hp ↦ ?_) (fun j hj ↦ hD j fun h ↦ hj (by simp [h]))
      (w + e.symm (Pi.single q c)) (fun x j hj ↦ ?_) ?_
    · by_contra hn
      rw [Finset.mem_insert, not_or] at hn
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact (hmax p (Finset.mem_compl.2 hn.2)).not_gt hp
      · exact hn.2 (hS j hj p hp)
    · rw [h1]
      rcases Finset.mem_insert.1 hj with rfl | hj
      · rw [H.apply_of_le x j j le_rfl, Matrix.one_apply_eq, mul_one]
        exact hc' x
      · have hqj : q ≠ j := by
          rintro rfl
          exact hq hj
        rw [H.apply_of_le x q j (not_lt.1 fun h ↦ hq (hS j hj q h)), Matrix.one_apply_ne hqj,
          mul_zero, sub_zero]
        exact hw x j hj
    · rw [Finset.compl_insert, Finset.card_erase_of_mem (Finset.mem_compl.2 hq), hc]
      rfl

/-- A triangular bundle whose lines have large degrees has no first cohomology. -/
theorem subsingleton_H1 [CharZero k] (hD : ∀ j, 2 * (genus k F : ℤ) - 2 < degree (D j)) :
    Subsingleton (H1 L) := by
  rw [Submodule.Quotient.subsingleton_iff, Submodule.comap_subtype_eq_top]
  intro a ha
  obtain ⟨w, hw⟩ := H.exists_forall_sub_mem hL ha ∅ (by simp) (fun j _ ↦ hD j) 0 (by simp)
  exact Submodule.mem_sup.2 ⟨a - diag k F V w, mem_boundedAdeles.2 hw, _, ⟨w, rfl⟩,
    sub_add_cancel _ _⟩

/-- If all lines but that of greatest height have large degrees, then the bundle has at most the
first cohomology of this line. -/
theorem finrank_H1_le [CharZero k] {q : Fin n} (hq : ∀ p ≠ q, h p < h q)
    (hD : ∀ j ≠ q, 2 * (genus k F : ℤ) - 2 < degree (D j)) :
    finrank k (H1 L) ≤ finrank k (H1 (divisorLattice (D q))) := by
  have hq' (p) : h p ≤ h q := by
    rcases eq_or_ne p q with rfl | hp
    · rfl
    · exact (hq p hp).le
  have hU (x : Place k F) (w : Fin n → F) : (w ᵥ* U x) q = w q := by
    have h1 (p : Fin n) : w p * U x p q = if p = q then w p else 0 := by
      rw [H.apply_of_le x p q (hq' p), Matrix.one_apply]
      split_ifs <;> simp
    simp [Matrix.vecMul, dotProduct, h1]
  let φ : V →ₗ[F] F := LinearMap.proj q ∘ₗ e.toLinearMap
  have hφ (x) : φ ∈ Lambda.homLattice L (divisorLattice (D q)) x :=
    Lambda.mem_homLattice.2 fun v hv ↦ (congrArg (· ∈ divisorLattice (D q) x) (hU x (e v))).mp
      ((H.mem_iff x v).1 hv q)
  have := (isLatticeFamily_divisorLattice (D q)).isFiniteFamily.2
  refine LinearMap.finrank_le_finrank_of_injective (f := Lambda.mapH1 φ hφ)
    ((injective_iff_map_eq_zero _).2 fun y hy ↦ ?_)
  obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [show Lambda.mapH1 φ hφ _ = Submodule.Quotient.mk (Lambda.mapAdeles φ hφ ⟨a, ha⟩) from rfl,
    Submodule.Quotient.mk_eq_zero] at hy
  obtain ⟨b, hb, _, ⟨c, rfl⟩, hbc⟩ := Submodule.mem_sup.1 hy
  obtain ⟨w, hw⟩ := H.exists_forall_sub_mem hL ha {q} (fun j hj p hp ↦ by
    rw [Finset.mem_singleton.1 hj] at hp
    exact absurd hp (hq' p).not_gt) (fun j hj ↦ hD j (by simpa using hj))
    (e.symm (Pi.single q c)) (fun x j hj ↦ by
      rw [Finset.mem_singleton.1 hj, hU, map_sub, e.apply_symm_apply, Pi.sub_apply,
        Pi.single_eq_same]
      have h1 : b x + c = e (a x) q := congrFun hbc x
      rw [← h1, add_sub_cancel_right]
      exact mem_boundedAdeles.1 hb x)
  exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup.2
    ⟨a - diag k F V w, mem_boundedAdeles.2 hw, _, ⟨w, rfl⟩, sub_add_cancel _ _⟩)

end IsTriangular

end CurveField

end
