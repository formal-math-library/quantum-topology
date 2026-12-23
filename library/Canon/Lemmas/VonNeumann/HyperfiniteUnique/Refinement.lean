import Canon.Lemmas.VonNeumann.Comparison
import Canon.Lemmas.VonNeumann.HyperfiniteUnique.Amplify
import Canon.Lemmas.VonNeumann.HyperfiniteUnique.Corner
import Canon.Lemmas.VonNeumann.HyperfiniteUnique.Expectation
import Canon.Lemmas.VonNeumann.RelativeDixmier

/-!
# The refinement step for dyadic matrix units

In a factor of type II₁ with a trace sequence, a system `e` of `2 ^ k × 2 ^ k` matrix units can
be refined to a system of `2 ^ (k + j) × 2 ^ (k + j)` matrix units whose span approximates
finitely many given elements in trace norm (Murray and von Neumann).

The construction: approximate the corner entries `e 0 a * x * e b 0` and the base projection
`p = e 0 0` by a dyadic matrix algebra `Q`; replace `p` by a projection `f ∈ Q` of the same trace
and take a partial isometry `v` from `f` to `p` close to `f`; the corner `f Q f` has matrix units
`h`, and the refined system is `amplifyUnits e v h`, with entries `e a 0 * v * h c d * v⋆ * e 0 b`.

## Main statements

* `VonNeumannAlgebra.IsTraceSeq.norm_ampApply_corner_sub_conj_le`: the trace-norm distance
  between a corner `p z p` and a conjugate `v y v⋆`.
* `VonNeumannAlgebra.IsTraceSeq.norm_ampApply_sub_amplify_le`: approximating the corner entries
  of `x` approximates `x`.
* `VonNeumannAlgebra.IsTraceSeq.exists_refinement_near_of`: the refinement step, from dyadic
  approximation and the two perturbation lemmas for projections.
-/

open scoped InnerProductSpace

namespace VonNeumannAlgebra

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H} {Ξ : lp (fun _ : ℕ => H) 2}

section PartialIsometry

variable {v f : H →L[ℂ] H}

/-- An operator `v` whose initial operator `star v * v` is a projection `f` is fixed by right
multiplication with `f`. -/
theorem mul_eq_self_of_star_mul_self (hv : star v * v = f) (hf : IsStarProjection f) :
    v * f = v := by
  have h : star (v - v * f) * (v - v * f) = 0 := by
    have h1 : star (v - v * f) * (v - v * f) =
        star v * v - star v * v * f - f * (star v * v) + f * (star v * v) * f := by
      rw [star_sub, star_mul, hf.isSelfAdjoint.star_eq]
      noncomm_ring
    rw [h1, hv, hf.isIdempotentElem.eq, hf.isIdempotentElem.eq]
    simp
  have h2 := (CStarRing.star_mul_self_eq_zero_iff _).mp h
  exact (sub_eq_zero.mp h2).symm

/-- An operator whose initial operator is a projection has norm at most one. -/
theorem norm_le_one_of_star_mul_self (hv : star v * v = f) (hf : IsStarProjection f) :
    ‖v‖ ≤ 1 :=
  norm_le_one_of_partialIsometry (by rw [mul_assoc, hv, mul_eq_self_of_star_mul_self hv hf])

end PartialIsometry

section TwoNorm

omit [CompleteSpace H] in
/-- The map `a ↦ (a Ξ_i)_i` of a finite sum of operators. -/
theorem ampApply_sum {κ : Type*} (Ξ : lp (fun _ : ℕ => H) 2) (s : Finset κ)
    (f : κ → H →L[ℂ] H) : ampApply Ξ (∑ c ∈ s, f c) = ∑ c ∈ s, ampApply Ξ (f c) :=
  map_sum (⟨⟨ampApply Ξ, by ext i; simp⟩, ampApply_add Ξ⟩ : (H →L[ℂ] H) →+ _) f s

/-- **Conjugation estimate.** Let `v` be an operator of `M` whose initial operator is the
projection `f`, and `p` a projection of `M`. The trace-norm distance from the corner `p z p` to
`v y v⋆` is at most `2 ‖z‖ ‖p - f‖₂ + ‖z - y‖₂ + 2 ‖y‖ ‖v - f‖₂`. -/
theorem IsTraceSeq.norm_ampApply_corner_sub_conj_le (hΞ : M.IsTraceSeq Ξ)
    {p f v z y : H →L[ℂ] H} (hp : p ∈ M) (hf : f ∈ M) (hv : v ∈ M) (hz : z ∈ M) (hy : y ∈ M)
    (hpp : IsStarProjection p) (hff : IsStarProjection f) (hvf : star v * v = f) :
    ‖ampApply Ξ (p * z * p - v * y * star v)‖ ≤
      2 * ‖z‖ * ‖ampApply Ξ (p - f)‖ + ‖ampApply Ξ (z - y)‖ +
        2 * ‖y‖ * ‖ampApply Ξ (v - f)‖ := by
  have hvf' : v * f = v := mul_eq_self_of_star_mul_self hvf hff
  have hfv : f * star v = star v := by
    have h := congrArg star hvf'
    rwa [star_mul, hff.isSelfAdjoint.star_eq] at h
  have hf2 : f * f = f := hff.isIdempotentElem.eq
  have hp1 : ‖p‖ ≤ 1 := hpp.norm_le
  have hf1 : ‖f‖ ≤ 1 := hff.norm_le
  have hv1 : ‖v‖ ≤ 1 := norm_le_one_of_star_mul_self hvf hff
  have hid : p * z * p - v * y * star v =
      (p - f) * (z * p) + (f * z) * (p - f) + f * (z - y) * f + (f - v) * (f * y * f) +
        (v * (f * y * f)) * (f - star v) := by
    have h1 : (f - v) * (f * y * f) = f * y * f - v * y * f := by
      calc (f - v) * (f * y * f) = f * f * y * f - v * f * y * f := by noncomm_ring
        _ = f * y * f - v * y * f := by rw [hf2, hvf']
    have h2 : (v * (f * y * f)) * (f - star v) = v * y * f - v * y * star v := by
      calc (v * (f * y * f)) * (f - star v)
          = v * f * y * (f * f) - v * f * y * (f * star v) := by noncomm_ring
        _ = v * y * f - v * y * star v := by rw [hf2, hvf', hfv]
    rw [h1, h2]
    noncomm_ring
  have hzp : ‖z * p‖ ≤ ‖z‖ :=
    (norm_mul_le z p).trans (mul_le_of_le_one_right (norm_nonneg z) hp1)
  have hfz : ‖f * z‖ ≤ ‖z‖ :=
    (norm_mul_le f z).trans (mul_le_of_le_one_left (norm_nonneg z) hf1)
  have hfyf : ‖f * y * f‖ ≤ ‖y‖ := by
    refine (norm_mul_le _ f).trans ((mul_le_of_le_one_right (norm_nonneg _) hf1).trans ?_)
    exact (norm_mul_le f y).trans (mul_le_of_le_one_left (norm_nonneg y) hf1)
  have hvfyf : ‖v * (f * y * f)‖ ≤ ‖y‖ :=
    (norm_mul_le v _).trans ((mul_le_of_le_one_left (norm_nonneg _) hv1).trans hfyf)
  have hpf : p - f ∈ M := sub_mem hp hf
  have hfvm : f - v ∈ M := sub_mem hf hv
  have hsymm : ‖ampApply Ξ (f - v)‖ = ‖ampApply Ξ (v - f)‖ := by
    rw [ampApply_sub, ampApply_sub, norm_sub_rev]
  have hstar : ‖ampApply Ξ (f - star v)‖ = ‖ampApply Ξ (v - f)‖ := by
    have h : f - star v = star (f - v) := by rw [star_sub, hff.isSelfAdjoint.star_eq]
    rw [h, norm_ampApply_star hΞ.mul_comm hfvm, hsymm]
  have t1 : ‖ampApply Ξ ((p - f) * (z * p))‖ ≤ ‖z‖ * ‖ampApply Ξ (p - f)‖ :=
    (norm_ampApply_mul_le hΞ.mul_comm hpf (mul_mem hz hp)).trans
      (mul_le_mul_of_nonneg_right hzp (norm_nonneg _))
  have t2 : ‖ampApply Ξ ((f * z) * (p - f))‖ ≤ ‖z‖ * ‖ampApply Ξ (p - f)‖ :=
    (norm_ampApply_mul_left_le Ξ (f * z) (p - f)).trans
      (mul_le_mul_of_nonneg_right hfz (norm_nonneg _))
  have t3 : ‖ampApply Ξ (f * (z - y) * f)‖ ≤ ‖ampApply Ξ (z - y)‖ := by
    refine (norm_ampApply_mul_le hΞ.mul_comm (mul_mem hf (sub_mem hz hy)) hf).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) hf1).trans ?_
    exact (norm_ampApply_mul_left_le Ξ f (z - y)).trans
      (mul_le_of_le_one_left (norm_nonneg _) hf1)
  have t4 : ‖ampApply Ξ ((f - v) * (f * y * f))‖ ≤ ‖y‖ * ‖ampApply Ξ (v - f)‖ := by
    rw [← hsymm]
    exact (norm_ampApply_mul_le hΞ.mul_comm hfvm (mul_mem (mul_mem hf hy) hf)).trans
      (mul_le_mul_of_nonneg_right hfyf (norm_nonneg _))
  have t5 : ‖ampApply Ξ ((v * (f * y * f)) * (f - star v))‖ ≤ ‖y‖ * ‖ampApply Ξ (v - f)‖ := by
    rw [← hstar]
    exact (norm_ampApply_mul_left_le Ξ _ _).trans
      (mul_le_mul_of_nonneg_right hvfyf (norm_nonneg _))
  rw [hid, ampApply_add, ampApply_add, ampApply_add, ampApply_add]
  calc ‖ampApply Ξ ((p - f) * (z * p)) + ampApply Ξ ((f * z) * (p - f)) +
          ampApply Ξ (f * (z - y) * f) + ampApply Ξ ((f - v) * (f * y * f)) +
          ampApply Ξ ((v * (f * y * f)) * (f - star v))‖
      ≤ ‖ampApply Ξ ((p - f) * (z * p))‖ + ‖ampApply Ξ ((f * z) * (p - f))‖ +
          ‖ampApply Ξ (f * (z - y) * f)‖ + ‖ampApply Ξ ((f - v) * (f * y * f))‖ +
          ‖ampApply Ξ ((v * (f * y * f)) * (f - star v))‖ :=
        (norm_add_le _ _).trans (add_le_add_left norm_add₄_le _)
    _ ≤ _ := by linarith

/-- **Amplified approximation.** Let `e` be a system of matrix units of `M` with sum `1` and
`o` an index. If the operators `w a b` of `M` approximate the corner entries `e o a * x * e b o`
of `x ∈ M` within `η` in trace norm, then `∑ a b, e a o * w a b * e o b` approximates `x` within
`(card ι)² * η`. -/
theorem IsTraceSeq.norm_ampApply_sub_amplify_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hΞ : M.IsTraceSeq Ξ) {e : ι → ι → H →L[ℂ] H} (he : IsMatrixUnitsOf e 1)
    (hemem : ∀ a b, e a b ∈ M) (o : ι) {x : H →L[ℂ] H} (hx : x ∈ M)
    {w : ι → ι → H →L[ℂ] H} (hw : ∀ a b, w a b ∈ M) {η : ℝ}
    (hη : ∀ a b, ‖ampApply Ξ (e o a * x * e b o - w a b)‖ ≤ η) :
    ‖ampApply Ξ (x - ∑ a, ∑ b, e a o * w a b * e o b)‖ ≤ (Fintype.card ι : ℝ) ^ 2 * η := by
  have hdiff : x - ∑ a, ∑ b, e a o * w a b * e o b =
      ∑ a, ∑ b, e a o * (e o a * x * e b o - w a b) * e o b := by
    conv_lhs => rw [he.eq_sum_corner o x]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_sub, sub_mul]
  have hn : ∀ a b, ‖e a b‖ ≤ 1 := fun a b =>
    norm_le_one_of_star_mul_self (f := e b b) (by rw [he.star_eq, he.mul_same])
      ⟨he.mul_same b b b, he.star_eq b b⟩
  have hterm : ∀ a b, ‖ampApply Ξ (e a o * (e o a * x * e b o - w a b) * e o b)‖ ≤ η := by
    intro a b
    have hm : e o a * x * e b o - w a b ∈ M :=
      sub_mem (mul_mem (mul_mem (hemem _ _) hx) (hemem _ _)) (hw a b)
    calc ‖ampApply Ξ (e a o * (e o a * x * e b o - w a b) * e o b)‖
        ≤ ‖e o b‖ * ‖ampApply Ξ (e a o * (e o a * x * e b o - w a b))‖ :=
          norm_ampApply_mul_le hΞ.mul_comm (mul_mem (hemem _ _) hm) (hemem _ _)
      _ ≤ ‖ampApply Ξ (e a o * (e o a * x * e b o - w a b))‖ :=
          mul_le_of_le_one_left (norm_nonneg _) (hn _ _)
      _ ≤ ‖e a o‖ * ‖ampApply Ξ (e o a * x * e b o - w a b)‖ :=
          norm_ampApply_mul_left_le Ξ _ _
      _ ≤ ‖ampApply Ξ (e o a * x * e b o - w a b)‖ :=
          mul_le_of_le_one_left (norm_nonneg _) (hn _ _)
      _ ≤ η := hη a b
  rw [hdiff, ampApply_sum]
  calc ‖∑ a, ampApply Ξ (∑ b, e a o * (e o a * x * e b o - w a b) * e o b)‖
      ≤ ∑ a, ‖ampApply Ξ (∑ b, e a o * (e o a * x * e b o - w a b) * e o b)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _a : ι, (Fintype.card ι : ℝ) * η := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [ampApply_sum]
        calc ‖∑ b, ampApply Ξ (e a o * (e o a * x * e b o - w a b) * e o b)‖
            ≤ ∑ b, ‖ampApply Ξ (e a o * (e o a * x * e b o - w a b) * e o b)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _b : ι, η := Finset.sum_le_sum fun b _ => hterm a b
          _ = (Fintype.card ι : ℝ) * η := by simp
    _ = (Fintype.card ι : ℝ) ^ 2 * η := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end TwoNorm

section Refinement

/-- The span of a family of operators of `M` lies in `M`. -/
private theorem mem_of_mem_span {ι : Type*} {g : ι → ι → H →L[ℂ] H} (hmem : ∀ a b, g a b ∈ M)
    {x : H →L[ℂ] H} (hx : x ∈ unitsSpan g) : x ∈ M := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨a, b⟩, rfl⟩ := hx
    exact hmem a b
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul c x _ hx => exact M.smul_mem c hx

/-- **Refinement step**, from three inputs: approximation of finitely many elements by a dyadic
system of units (`hU5`), a projection near a dyadic matrix algebra (`hU6a`) and a partial
isometry near a projection (`hU6b`). Given dyadic units `e` of level `k` in `M`, finitely many
`x i ∈ M` and `ε > 0`, there are dyadic units of some level `k + j` in `M` which refine `e` and
whose span meets the `ε`-ball around each `x i` in trace norm. -/
theorem IsTraceSeq.exists_refinement_near_of (hΞ : M.IsTraceSeq Ξ)
    (hU5 : ∀ (m : ℕ) (x : Fin m → H →L[ℂ] H), (∀ i, x i ∈ M) → ∀ (k₀ : ℕ) (ε : ℝ), 0 < ε →
      ∃ (k : ℕ) (e : (Fin k → Bool) → (Fin k → Bool) → H →L[ℂ] H), k₀ ≤ k ∧
        IsMatrixUnitsOf e 1 ∧ (∀ a b, e a b ∈ M) ∧
        ∀ i, ∃ y ∈ unitsSpan e, ‖ampApply Ξ (x i - y)‖ < ε)
    (hU6a : ∀ (k : ℕ) (e : (Fin k → Bool) → (Fin k → Bool) → H →L[ℂ] H), IsMatrixUnitsOf e 1 →
      (∀ a b, e a b ∈ M) → ∀ p ∈ M, IsStarProjection p → ∀ j ≤ k,
      vecSum Ξ p = ((2 : ℂ)⁻¹) ^ j → ∀ y ∈ unitsSpan e,
      ∃ f ∈ unitsSpan e, IsStarProjection f ∧ vecSum Ξ f = vecSum Ξ p ∧
        ‖ampApply Ξ (p - f)‖ ≤ 3 * ‖ampApply Ξ (p - y)‖)
    (hU6b : ∀ p ∈ M, ∀ f ∈ M, IsStarProjection p → IsStarProjection f →
      vecSum Ξ p = vecSum Ξ f →
      ∃ v ∈ M, star v * v = f ∧ v * star v = p ∧
        ‖ampApply Ξ (v - f)‖ ≤ 5 * ‖ampApply Ξ (p - f)‖)
    {k : ℕ} {e : (Fin k → Bool) → (Fin k → Bool) → H →L[ℂ] H}
    (he : IsMatrixUnitsOf e 1) (hemem : ∀ a b, e a b ∈ M) {m : ℕ} (x : Fin m → H →L[ℂ] H)
    (hx : ∀ i, x i ∈ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ (j : ℕ) (e' : (Fin (k + j) → Bool) → (Fin (k + j) → Bool) → H →L[ℂ] H),
      IsMatrixUnitsOf e' 1 ∧ (∀ a b, e' a b ∈ M) ∧
      (∀ a b, e a b = ∑ c : Fin j → Bool, e' (Fin.append a c) (Fin.append b c)) ∧
      ∀ i, ∃ y ∈ unitsSpan e', ‖ampApply Ξ (x i - y)‖ < ε := by
  classical
  -- the base word and the base projection
  set o : Fin k → Bool := fun _ => false with ho
  have hpM : e o o ∈ M := hemem o o
  have hpp : IsStarProjection (e o o) := ⟨he.mul_same o o o, he.star_eq o o⟩
  have hn : ∀ a b, ‖e a b‖ ≤ 1 := fun a b =>
    norm_le_one_of_star_mul_self (f := e b b) (by rw [he.star_eq, he.mul_same])
      ⟨he.mul_same b b b, he.star_eq b b⟩
  have hzn : ∀ (i : Fin m) (a b : Fin k → Bool), ‖e o a * x i * e b o‖ ≤ ‖x i‖ := by
    intro i a b
    calc ‖e o a * x i * e b o‖ ≤ ‖e o a * x i‖ * ‖e b o‖ := norm_mul_le _ _
      _ ≤ ‖e o a * x i‖ := mul_le_of_le_one_right (norm_nonneg _) (hn _ _)
      _ ≤ ‖e o a‖ * ‖x i‖ := norm_mul_le _ _
      _ ≤ ‖x i‖ := mul_le_of_le_one_left (norm_nonneg _) (hn _ _)
  have hzM : ∀ (i : Fin m) (a b : Fin k → Bool), e o a * x i * e b o ∈ M := fun i a b =>
    mul_mem (mul_mem (hemem _ _) (hx i)) (hemem _ _)
  have htrp : vecSum Ξ (e o o) = ((2 : ℂ)⁻¹) ^ k := by
    rw [he.vecSum_unit hΞ hemem, if_pos rfl]
    simp
  -- the constants
  set S : ℝ := ∑ i, ‖x i‖ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => norm_nonneg _
  set N : ℝ := (Fintype.card (Fin k → Bool) : ℝ) ^ 2 with hN
  have hN0 : 0 ≤ N := sq_nonneg _
  have hden : 0 < N * (1 + 36 * S) + 1 := by positivity
  set δ : ℝ := ε / (N * (1 + 36 * S) + 1) with hδ
  have hδ0 : 0 < δ := div_pos hε hden
  -- the family to approximate: the base projection and the corner entries of the `x i`
  let zfam : Option (Fin m × (Fin k → Bool) × (Fin k → Bool)) → H →L[ℂ] H := fun t =>
    t.elim (e o o) fun iab => e o iab.2.1 * x iab.1 * e iab.2.2 o
  have hzfam : ∀ t, zfam t ∈ M := by
    rintro (_ | ⟨i, a, b⟩)
    · exact hpM
    · exact hzM i a b
  let φ := Fintype.equivFin (Option (Fin m × (Fin k → Bool) × (Fin k → Bool)))
  obtain ⟨K, g, hkK, hg, hgmem, happ⟩ := hU5 _ (fun n => zfam (φ.symm n))
    (fun n => hzfam _) k δ hδ0
  have happ' : ∀ t, ∃ y ∈ unitsSpan g, ‖ampApply Ξ (zfam t - y)‖ < δ := by
    intro t
    have h := happ (φ t)
    rwa [Equiv.symm_apply_apply] at h
  have hQM : ∀ y ∈ unitsSpan g, y ∈ M := fun y hy => mem_of_mem_span hgmem hy
  -- the projection of the dyadic algebra near the base projection
  obtain ⟨yp, hypQ, hypd⟩ := happ' none
  obtain ⟨f, hfQ, hff, htrf, hpf⟩ := hU6a K g hg hgmem (e o o) hpM hpp k hkK htrp yp hypQ
  have hfM : f ∈ M := hQM f hfQ
  have hpf' : ‖ampApply Ξ (e o o - f)‖ ≤ 3 * δ := hpf.trans (by
    have : ‖ampApply Ξ (e o o - yp)‖ < δ := hypd
    linarith)
  -- the partial isometry from `f` to the base projection
  obtain ⟨v, hvM, hvf, hvp, hvn⟩ := hU6b (e o o) hpM f hfM hpp hff htrf.symm
  have hvn' : ‖ampApply Ξ (v - f)‖ ≤ 15 * δ := by linarith
  have hvf' : v * f = v := mul_eq_self_of_star_mul_self hvf hff
  have hfv : f * star v = star v := by
    have h := congrArg star hvf'
    rwa [star_mul, hff.isSelfAdjoint.star_eq] at h
  -- units of the corner of the dyadic algebra cut by `f`
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkK
  have hcard : (Fintype.card (Fin (k + j) → Bool) : ℂ) * vecSum Ξ f =
      Fintype.card (Fin j → Bool) := by
    rw [htrf, htrp]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat]
    rw [pow_add, inv_pow]
    field_simp
  obtain ⟨h, hh, hhQ, hcorner⟩ := hg.exists_corner_units hΞ hgmem hfQ hff
    (κ := Fin j → Bool) hcard
  refine ⟨j, amplifyUnits e v h, he.amplifyUnits hh hvf hvp,
    amplifyUnits_mem hemem hvM fun c d => hQM _ (hhQ c d),
    he.eq_sum_amplifyUnits hh hvf hvp, fun i => ?_⟩
  -- approximants of the corner entries of `x i` in the dyadic algebra, of norm at most `‖x i‖`
  have hex : ∀ a b, ∃ y ∈ unitsSpan g, ‖y‖ ≤ ‖x i‖ ∧
      ‖ampApply Ξ (e o a * x i * e b o - y)‖ < δ := by
    intro a b
    obtain ⟨y0, hy0Q, hy0d⟩ := happ' (some (i, a, b))
    obtain ⟨y, hyD, hyn, -, hybest⟩ := hΞ.exists_expectation hg.starSubalgebra
      (fun a ha => hQM a (hg.mem_starSubalgebra.mp ha)) (hzM i a b)
    exact ⟨y, hg.mem_starSubalgebra.mp hyD, hyn.trans (hzn i a b),
      (hybest y0 (hg.mem_starSubalgebra.mpr hy0Q)).trans_lt hy0d⟩
  choose y hyQ hyn hyd using hex
  refine ⟨∑ a, ∑ b, e a o * (v * y a b * star v) * e o b, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
    have h1 : e a o * (v * y a b * star v) * e o b =
        e a o * v * (f * y a b * f) * star v * e o b := by
      calc e a o * (v * y a b * star v) * e o b
          = e a o * (v * f * y a b * (f * star v)) * e o b := by rw [hvf', hfv]
        _ = _ := by simp only [mul_assoc]
    rw [h1]
    exact mul_mul_mem_unitsSpan_amplifyUnits e v (hcorner _ (hyQ a b)) a b
  · have hxS : ‖x i‖ ≤ S :=
      Finset.single_le_sum (f := fun i => ‖x i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ i)
    have hw : ∀ a b, ‖ampApply Ξ (e o a * x i * e b o - v * y a b * star v)‖ ≤
        (1 + 36 * S) * δ := by
      intro a b
      have hz : e o o * (e o a * x i * e b o) * e o o = e o a * x i * e b o := by
        calc e o o * (e o a * x i * e b o) * e o o
            = (e o o * e o a) * x i * (e b o * e o o) := by simp only [mul_assoc]
          _ = _ := by rw [he.mul_same, he.mul_same]
      have hD := hΞ.norm_ampApply_corner_sub_conj_le hpM hfM hvM (hzM i a b) (hQM _ (hyQ a b))
        hpp hff hvf
      rw [hz] at hD
      have h1 : 2 * ‖e o a * x i * e b o‖ * ‖ampApply Ξ (e o o - f)‖ ≤ 2 * S * (3 * δ) :=
        mul_le_mul (by linarith [hzn i a b]) hpf' (norm_nonneg _) (by positivity)
      have h2 : 2 * ‖y a b‖ * ‖ampApply Ξ (v - f)‖ ≤ 2 * S * (15 * δ) :=
        mul_le_mul (by linarith [hyn a b]) hvn' (norm_nonneg _) (by positivity)
      have h3 : ‖ampApply Ξ (e o a * x i * e b o - y a b)‖ ≤ δ := (hyd a b).le
      calc ‖ampApply Ξ (e o a * x i * e b o - v * y a b * star v)‖
          ≤ 2 * S * (3 * δ) + δ + 2 * S * (15 * δ) := by linarith
        _ = (1 + 36 * S) * δ := by ring
    have hfin := hΞ.norm_ampApply_sub_amplify_le he hemem o (hx i)
      (w := fun a b => v * y a b * star v)
      (fun a b => mul_mem (mul_mem hvM (hQM _ (hyQ a b))) (star_mem hvM)) hw
    have hlt : N * ((1 + 36 * S) * δ) < ε := by
      have h1 : N * ((1 + 36 * S) * δ) < (N * (1 + 36 * S) + 1) * δ := by nlinarith
      have h2 : (N * (1 + 36 * S) + 1) * δ = ε := by
        rw [hδ]
        field_simp
      linarith
    exact lt_of_le_of_lt hfin hlt

end Refinement

end VonNeumannAlgebra
