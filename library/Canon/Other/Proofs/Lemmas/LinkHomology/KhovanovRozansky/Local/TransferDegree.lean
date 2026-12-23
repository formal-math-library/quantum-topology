import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.TransferUp
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Outside.Homogeneous

/-!
# The extension to more marks keeps degrees

The map that extends a homogeneous map to a marking with more marks outside sends chains of one
parity and degrees to chains of the parity and degrees shifted as before.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

namespace LinkMarking

variable {D : LinkDiagram} (μ : LinkMarking D) {n : ℕ} {p : ZMod 2} {i j : ℤ}

/-- Multiplication by a mark raises the quantum degree by `2`. -/
lemma X_smul_mem_part (x : μ.InternalMark) {v : μ.Chain} (hv : v ∈ μ.part n p i j) :
    (X x : μ.Ring) • v ∈ μ.part n p i (j + 2) := by
  classical
  intro s S a b h
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, coeff_X_mul'] at h
  split at h
  · next hx =>
    obtain ⟨h₁, h₂, h₃⟩ := hv s S _ b h
    refine ⟨h₁, h₂, ?_⟩
    obtain ⟨c, rfl⟩ : ∃ c, a = Finsupp.single x 1 + c :=
      ⟨a - Finsupp.single x 1, by
        rw [add_comm, tsub_add_cancel_of_le]
        exact Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hx))⟩
    rw [add_tsub_cancel_left] at h₃
    rw [map_add, Finsupp.degree_single]
    push_cast
    linarith
  · simp at h

end LinkMarking

namespace DiagramMatching.Refinement

variable {D D' : LinkDiagram} {L M : DiagramMatching D D'} (R : L.Refinement M) {n : ℕ}
  {p : ZMod 2} {h q : ℤ} {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}

lemma extensionKernel_splitMarks_mem_part (hf : L.IsHomogeneous n p h q f)
    (b : M.marking.InternalMark →₀ ℕ) :
    ∀ {p₀ : ZMod 2} {i j : ℤ} {w : L.marking.Chain}, w ∈ L.marking.part n p₀ i j →
      R.extensionKernel f (R.splitMarks (monomial b 1)) w ∈
        M.marking'.part n (p₀ + p) (i + h) (j + q + 2 * (b.degree : ℤ)) := by
  induction b using Finsupp.induction with
  | zero =>
    intro p₀ i j w hw
    rw [show (monomial 0 1 : M.marking.Ring) = 1 from rfl, map_one, extensionKernel_one,
      map_zero, Nat.cast_zero, mul_zero, add_zero]
    exact R.right.lift_mem_part n (hf p₀ i j hw)
  | single_add x k b hxb hk ih =>
    clear hxb hk
    induction k with
    | zero =>
      intro p₀ i j w hw
      rw [Finsupp.single_zero, zero_add]
      exact ih hw
    | succ k ihk =>
      intro p₀ i j w hw
      have e : (monomial (Finsupp.single x (k + 1) + b) 1 : M.marking.Ring) =
          X x * monomial (Finsupp.single x k + b) 1 := by
        rw [X, monomial_mul, one_mul, ← add_assoc, ← Finsupp.single_add, add_comm k 1]
      have hdeg : ((Finsupp.single x (k + 1) + b).degree : ℤ) =
          (Finsupp.single x k + b).degree + 1 := by
        simp only [map_add, Finsupp.degree_single]
        push_cast
        ring
      rw [e, map_mul, hdeg]
      rcases hx : M.marks x with _ | x'
      · obtain ⟨m, rfl, hm⟩ := R.exists_eq_mark_of_none hx
        rw [R.splitMarks_X_mark_of_none hm, mul_comm (X (Sum.inr m)), extensionKernel_mul_inr]
        have := ihk (L.marking.X_smul_mem_part m hw)
        rwa [show ∀ a : ℤ, j + q + 2 * (a + 1) = j + 2 + q + 2 * a from fun a => by ring]
      · rw [R.splitMarks_X_of_mem hx, extensionKernel_inl_mul]
        have := M.marking'.X_smul_mem_part x' (ihk hw)
        rwa [show ∀ a : ℤ, j + q + 2 * (a + 1) = j + q + 2 * a + 2 from fun a => by ring]

/-- The extension sends chains free of the outside of one parity and degrees to chains of the
parity and degrees shifted by those of the map. -/
theorem extensionMap_mem_part (hf : L.IsHomogeneous n p h q f) {p₀ : ZMod 2} {i j : ℤ}
    {v : M.marking.Chain} (hv : v ∈ M.marking.part n p₀ i j) :
    R.extensionMap f v ∈ M.marking'.part n (p₀ + p) (i + h) (j + q) := by
  classical
  simp only [extensionMap, LinearMap.coe_mk, AddHom.coe_mk]
  refine M.marking'.sum_mem_part n _ _ fun t _ => M.marking'.sum_mem_part n _ _ fun S _ => ?_
  conv => arg 2; rw [MvPolynomial.as_sum (v t (S.map R.left.row))]
  rw [map_sum, map_sum, LinearMap.sum_apply]
  refine M.marking'.sum_mem_part n _ _ fun b hb => ?_
  obtain ⟨c, hc⟩ := MvPolynomial.C_surjective (Fin 0) ((v t (S.map R.left.row)).coeff b)
  have hc0 : c ≠ 0 := fun h0 => MvPolynomial.mem_support_iff.1 hb (by rw [← hc, h0, C_0])
  obtain ⟨h₁, h₂, h₃⟩ := hv t (S.map R.left.row) b 0 (by rw [← hc, coeff_zero_C]; exact hc0)
  rw [← hc, show (monomial b (C c) : M.marking.Ring) = C (C c) * monomial b 1 by
      rw [C_mul_monomial, mul_one],
    R.splitMarks_C_mul, map_smul, LinearMap.smul_apply]
  refine M.marking'.smul_mem_part n c ?_
  rw [Finset.card_map] at h₁
  rw [Finset.sum_map] at h₃
  have hw : (Pi.single t (Pi.single S 1) : L.marking.Chain) ∈
      L.marking.part n p₀ i (j - 2 * (b.degree : ℤ)) := by
    intro t' S' a b' hne
    by_cases ht : t' = t
    · subst ht
      rw [Pi.single_eq_same] at hne
      by_cases hS : S' = S
      · subst hS
        rw [Pi.single_eq_same, MvPolynomial.coeff_one] at hne
        split at hne
        · next ha =>
          subst ha
          refine ⟨h₁, h₂, ?_⟩
          rw [map_zero, Nat.cast_zero]
          rw [Finset.sum_congr rfl fun r _ => R.left.rowDegree_row n t' r] at h₃
          push_cast
          linarith
        · simp at hne
      · simp [hS] at hne
    · simp [ht] at hne
  have := R.extensionKernel_splitMarks_mem_part hf b hw
  rwa [show j - 2 * (b.degree : ℤ) + q + 2 * (b.degree : ℤ) = j + q by ring] at this

end DiagramMatching.Refinement

end Canon.LinkHomology.KhovanovRozansky

end
