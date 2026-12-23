import Canon.Lemmas.WRT.LarsenWang.Generate
import Canon.Lemmas.WRT.LarsenWang.Ideal
import Canon.Lemmas.WRT.LarsenWang.Seed
import Mathlib.Logic.Relation

/-!
# Density from linked seeds

Let a closed multiplicative star-stable set `H` of unitary matrices contain the scalars of
modulus one and twists with scalar commutant, and let the complex span of its Lie algebra contain
seeds, each with a pure element. Suppose that the seeds are linked, two seeds being linked when
the element of one does not commute with the element of the other or with a twist that is a
scalar on the projections of the other, and that each twist is a scalar on the projections of a
seed. Then all off-diagonal parts have one centralizer, the scalars, and `H` is the unitary
group.

## Main results

* `WRT.LarsenWang.forall_unitary_mem_of_seeds`
-/

noncomputable section

namespace WRT.LarsenWang

open Matrix JonesRep Polynomial
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix `t` acts on both projections as a scalar, from either side. -/
def IsScalarOn (t A B : Matrix n n ℂ) : Prop :=
  ∃ a b : ℂ, t * A = a • A ∧ A * t = a • A ∧ t * B = b • B ∧ B * t = b • B

/-- The complex span of the Lie algebra of a closed multiplicative set of unitary matrices is
twisted by each family of its elements with scalar commutant. -/
lemma isTwisted_span_lieSet {H : Set (Matrix n n ℂ)} (hcl : IsClosed H)
    (hmul : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H) (hu : ∀ u ∈ H, star u * u = 1)
    (hstar : ∀ u ∈ H, star u ∈ H) {r : ℕ} (hr : r.Prime) {T : Set (Matrix n n ℂ)} (hT : T ⊆ H)
    (hirr : ∀ M, (∀ t ∈ T, M * t = t * M) → ∃ c : ℂ, M = c • 1)
    (hord : ∀ t ∈ T, ∃ c : ℂ, c ≠ 0 ∧ t ^ r = c • 1)
    (hpoly : ∀ t ∈ T, ∃ p : ℂ[X], p ≠ 0 ∧ p.natDegree < r ∧ aeval t p = 0) :
    IsTwisted r T (Submodule.span ℂ (lieSet H)) where
  prime := hr
  unitary t ht := hu t (hT ht)
  irreducible := hirr
  order := hord
  degree := hpoly
  bracket X hX Y hY := by
    induction hX using Submodule.span_induction with
    | mem X hX =>
      induction hY using Submodule.span_induction with
      | mem Y hY => exact Submodule.subset_span (lieSet_bracket_mem hcl hmul hX hY)
      | zero => simp
      | add a b _ _ ha hb =>
        convert Submodule.add_mem _ ha hb using 1
        noncomm_ring
      | smul s a _ ha =>
        convert Submodule.smul_mem _ s ha using 1
        rw [smul_sub, mul_smul_comm, smul_mul_assoc]
    | zero => simp
    | add a b _ _ ha hb =>
      convert Submodule.add_mem _ ha hb using 1
      noncomm_ring
    | smul s a _ ha =>
      convert Submodule.smul_mem _ s ha using 1
      rw [smul_sub, mul_smul_comm, smul_mul_assoc]
  star_mem X hX := by
    induction hX using Submodule.span_induction with
    | mem X hX =>
      rw [star_eq_neg_of_mem_lieSet hu hX]
      exact Submodule.subset_span (lieSet_neg_mem hX)
    | zero => rw [star_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [star_add]; exact Submodule.add_mem _ ha hb
    | smul s a _ ha => rw [star_smul]; exact Submodule.smul_mem _ _ ha
  conj t ht X hX := by
    induction hX using Submodule.span_induction with
    | mem X hX =>
      exact Submodule.subset_span (lieSet_conj_mem hmul (hT ht) (hstar t (hT ht))
        (mul_eq_one_comm.1 (hu t (hT ht))) (hu t (hT ht)) hX)
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add, add_mul]; exact Submodule.add_mem _ ha hb
    | smul s a _ ha => rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ _ ha
  conj' t ht X hX := by
    induction hX using Submodule.span_induction with
    | mem X hX =>
      exact Submodule.subset_span (lieSet_conj_mem hmul (hstar t (hT ht)) (hT ht)
        (hu t (hT ht)) (mul_eq_one_comm.1 (hu t (hT ht))) hX)
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add, add_mul]; exact Submodule.add_mem _ ha hb
    | smul s a _ ha => rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ _ ha

/-- **Density from seeds.** A closed multiplicative star-stable set of unitary matrices that
contains the scalars and twists with scalar commutant, whose Lie algebra has linked seeds with
pure elements covering all twists, is the unitary group. -/
theorem forall_unitary_mem_of_seeds {H : Set (Matrix n n ℂ)} (hcl : IsClosed H)
    (hmul : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H) (hu : ∀ u ∈ H, star u * u = 1)
    (hstar : ∀ u ∈ H, star u ∈ H)
    (hsc : ∀ c : ℂ, ‖c‖ = 1 → c • (1 : Matrix n n ℂ) ∈ H)
    {r : ℕ} (hr : r.Prime) {T : Set (Matrix n n ℂ)} (hT : T ⊆ H)
    (hirr : ∀ M, (∀ t ∈ T, M * t = t * M) → ∃ c : ℂ, M = c • 1)
    (hord : ∀ t ∈ T, ∃ c : ℂ, c ≠ 0 ∧ t ^ r = c • 1)
    (hpoly : ∀ t ∈ T, ∃ p : ℂ[X], p ≠ 0 ∧ p.natDegree < r ∧ aeval t p = 0)
    {ι : Type*} [Nonempty ι] {A B E : ι → Matrix n n ℂ}
    (hseed : ∀ i, IsSeed (Submodule.span ℂ (lieSet H)) (A i) (B i) (E i))
    (hpure : ∀ i, ∃ u ∈ Submodule.span ℂ (lieSet H), u ≠ 0 ∧
      A i * u * (1 - A i - B i) = u)
    (hlink : ∀ i j, Relation.EqvGen (fun i j => star (E i) * E j ≠ E j * star (E i) ∨
      E i * E j ≠ E j * E i ∨ ∃ t ∈ T, IsScalarOn t (A i) (B i) ∧ t * E j ≠ E j * t) i j)
    (hcover : ∀ t ∈ T, ∃ i, IsScalarOn t (A i) (B i))
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) : U ∈ H := by
  have hW := isTwisted_span_lieSet hcl hmul hu hstar hr hT hirr hord hpoly
  set W := Submodule.span ℂ (lieSet H)
  have hA : ∀ i, A i ≠ 0 := fun i h => by
    obtain ⟨u, -, hu0, hue⟩ := hpure i
    exact hu0 (by rw [← hue, h, zero_mul, zero_mul])
  have hoff : ∀ i, offDiagonal W (A i) (B i) ⊆ W := by
    rintro i Y ⟨X, hX, hY⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (hseed i).offDiagonal_mem hW (hpure i) hX
    rcases hY with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hfix : ∀ i, ∀ t ∈ T, IsScalarOn t (A i) (B i) →
      ∀ c ∈ (offDiagonal W (A i) (B i)).centralizer, t * c = c * t :=
    fun i t ht ⟨a, b, ha, ha', hb, hb'⟩ c hc =>
      (hseed i).commute_centralizer hW (hA i) (hoff i) ht ha ha' hb hb' hc
  -- linked seeds have the same centralizer
  have heq : ∀ i j, (offDiagonal W (A i) (B i)).centralizer =
      (offDiagonal W (A j) (B j)).centralizer := by
    intro i j
    induction hlink i j with
    | rel i j h =>
      refine (hseed i).centralizer_eq hW (hoff i) (hseed j) (hoff j) fun hc => ?_
      obtain ⟨h1, h2⟩ := (hseed i).mem_offDiagonal hW
      rcases h with h | h | ⟨t, ht, hs, h⟩
      exacts [h (hc _ h2), h (hc _ h1), h (hfix i t ht hs _ hc)]
    | refl i => rfl
    | symm i j _ h => exact h.symm
    | trans i j k _ _ h h' => exact h.trans h'
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hcent : ∀ c ∈ (offDiagonal W (A i) (B i)).centralizer, ∃ s : ℂ, c = s • 1 := fun c hc =>
    hirr c fun t ht => by
      obtain ⟨j, hj⟩ := hcover t ht
      exact (hfix j t ht hj c (heq i j ▸ hc)).symm
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := (hseed i).compl
  have hR : 1 - A i - B i ≠ 0 := fun h => by
    obtain ⟨u, -, hu0, hue⟩ := hpure i
    exact hu0 (by rw [← hue, h, mul_zero])
  refine forall_unitary_mem hcl hmul hu hsc (fun Z hZ => ?_) hU
  refine mem_of_forall_offDiagonal hW.bracket hW.star_mem (P := ![A i, B i, 1 - A i - B i])
    ?_ ?_ ?_ ?_ (by simpa using hR) (fun X hX k l hkl => ?_) (hseed i).mem
    (by simpa using (hseed i).mul_star) (by simpa using (hseed i).adj_mul)
    (fun M hM => hcent M fun Y hY => ?_) hZ
  · intro k
    fin_cases k <;> simp [(hseed i).star_left, (hseed i).star_right]
  · intro k
    fin_cases k <;> simp [(hseed i).idem, (hseed i).idem_right, c5]
  · intro k l hkl
    fin_cases k <;> fin_cases l <;>
      simp [(hseed i).orth, (hseed i).orth', c1, c2, c3, c4] at hkl ⊢
  · simp [Fin.sum_univ_three]
  · refine hoff i ⟨X, hX, ?_⟩
    fin_cases k <;> fin_cases l <;> simp at hkl ⊢
  · obtain ⟨X, hX, hY'⟩ := hY
    rcases hY' with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(hM X hX 0 1 (by decide)).symm, (hM X hX 1 0 (by decide)).symm,
      (hM X hX 0 2 (by decide)).symm, (hM X hX 2 0 (by decide)).symm,
      (hM X hX 1 2 (by decide)).symm, (hM X hX 2 1 (by decide)).symm]

end WRT.LarsenWang
