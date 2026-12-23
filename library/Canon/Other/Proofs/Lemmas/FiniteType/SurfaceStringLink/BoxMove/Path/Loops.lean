import Canon.Other.Proofs.Lemmas.Analysis.CountableAvoidance
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Path.Pushes
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Loops of points and of directions in space are undone

Two moving configurations of distinct points of a convex open set of space that agree before the
time `0` and after the time `1` differ by a motion that rests at those times, as space less
finitely many points is simply connected: the straight homotopy, bumped by a small general vector,
never lets two points collide. The same holds for nonzero vectors.

## Main results

* `Canon.exists_motion_push_loop`
* `Canon.exists_motion_turn_loop`
-/

noncomputable section

open Set Filter Function Metric Module
open scoped Manifold ContDiff Topology

namespace Canon

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- The bump of the straight homotopies. -/
private def loopBump (q : ℝ × ℝ) : ℝ :=
  q.1 * (1 - q.1) * (Real.smoothTransition q.2 * Real.smoothTransition (1 - q.2))

private theorem contDiff_loopBump : ContDiff ℝ ∞ loopBump :=
  (contDiff_fst.mul (contDiff_const.sub contDiff_fst)).mul
    ((Real.smoothTransition.contDiff.comp contDiff_snd).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_snd)))

private theorem loopBump_of_outside {u s : ℝ} (hs : s ∉ Ioo (0 : ℝ) 1) : loopBump (u, s) = 0 := by
  rcases not_and_or.1 hs with h | h <;> rw [not_lt] at h
  · simp [loopBump, Real.smoothTransition.zero_of_nonpos h]
  · simp [loopBump, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h)]

private theorem loopBump_eq_zero {u s : ℝ} (h : loopBump (u, s) = 0) :
    u = 0 ∨ u = 1 ∨ s ∉ Ioo (0 : ℝ) 1 := by
  simp only [loopBump, mul_eq_zero, Real.smoothTransition.zero_iff_nonpos] at h
  rcases h with (h | h) | h | h
  · exact .inl h
  · exact .inr (.inl (by linarith))
  · exact .inr (.inr fun hs => (not_lt.2 h) hs.1)
  · exact .inr (.inr fun hs => by linarith [hs.2])

/-- A general small vector pushes straight homotopies off zero wherever a scalar factor is not
zero. -/
theorem exists_small_avoiding {κ : Type*} [Finite κ] {a b : κ → ℝ → V}
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) (hb : ∀ j, ContDiff ℝ ∞ (b j)) {k : κ → ℝ}
    (hk : ∀ j, k j ≠ 0) {c : ℝ × ℝ → ℝ} (hc : ContDiff ℝ ∞ c) {W : Set V} (hW : W ∈ 𝓝 (0 : V)) :
    ∃ w ∈ W, ∀ j q, c q ≠ 0 →
      (1 - q.1) • a j q.2 + q.1 • b j q.2 + (c q * k j) • w ≠ 0 := by
  set φ : κ → ℝ × ℝ → V := fun j q =>
    -(c q * k j)⁻¹ • ((1 - q.1) • a j q.2 + q.1 • b j q.2)
  have hdense : Dense (⋃ j, φ j '' {q | c q ≠ 0})ᶜ := dense_compl_iUnion_of_dimH_lt fun j => by
    refine lt_of_le_of_lt (dimH_image_le_of_locally_lipschitzOn fun q hq => ?_) ?_
    · have h : ContDiffAt ℝ 1 (φ j) q :=
        ((((hc.mul contDiff_const).contDiffAt.inv (mul_ne_zero hq (hk j))).neg.smul
          (((contDiff_const.sub contDiff_fst).smul ((ha j).comp contDiff_snd)).add
            (contDiff_fst.smul ((hb j).comp contDiff_snd))).contDiffAt)).of_le (by simp)
      obtain ⟨K, t, ht, hK⟩ := h.exists_lipschitzOnWith
      exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩
    · refine (dimH_mono (subset_univ _)).trans_lt ?_
      rw [Real.dimH_univ_eq_finrank, finrank_prod, finrank_self, finrank_euclideanSpace_fin]
      norm_num
  obtain ⟨w, hw, hwW⟩ := hdense.exists_mem_open isOpen_interior
    ⟨0, mem_interior_iff_mem_nhds.2 hW⟩
  refine ⟨w, interior_subset hwW, fun j q hq h => hw (mem_iUnion.2 ⟨j, q, hq, ?_⟩)⟩
  simp only [φ]
  rw [eq_neg_of_add_eq_zero_left h, smul_neg, neg_smul, neg_neg, smul_smul,
    inv_mul_cancel₀ (mul_ne_zero hq (hk j)), one_smul]

variable {ι : Type*} [Fintype ι] {f g : ι → ℝ → V}

/-- A moving configuration of distinct points of a convex open set is carried to another one that
agrees with it before `0` and after `1` by a motion that rests at those times. -/
theorem exists_motion_push_loop (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hle : ∀ i, ∀ s ≤ 0, f i s = f i 0) (hge : ∀ i s, 1 ≤ s → f i s = f i 1)
    (heq : ∀ i, ∀ s ∉ Ioo (0 : ℝ) 1, f i s = g i s) {U : Set V} (hU : IsOpen U)
    (hUc : Convex ℝ U) (hfU : ∀ i s, f i s ∈ U) (hgU : ∀ i s, g i s ∈ U)
    (hfne : ∀ i j, i ≠ j → ∀ s, f i s ≠ f j s) (hgne : ∀ i j, i ≠ j → ∀ s, g i s ≠ g j s) :
    ∃ T : LinkMotion (𝓡 3) V,
      (∃ K ⊆ U, IsCompact K ∧ ∀ s, ∀ x ∉ K, T.toFun s x = x) ∧
      (∀ i s, T.toFun s (f i s) = g i s) ∧ ∀ s ∉ Ioo (0 : ℝ) 1, ∀ x, T.toFun s x = x := by
  classical
  let k : ι → ℝ := fun i => ((Fintype.equivFin ι i : ℕ) : ℝ)
  have hk : ∀ i j, i ≠ j → k i ≠ k j := fun i j hij h =>
    hij ((Fintype.equivFin ι).injective (Fin.ext (Nat.cast_injective h)))
  set G : V → ι → ℝ × ℝ → V := fun w i q =>
    (1 - q.1) • f i q.2 + q.1 • g i q.2 + (loopBump q * k i) • w
  have hcont : ∀ i, Continuous fun z : V × ℝ × ℝ => G z.1 i z.2 := fun i => by
    have := (contDiff_loopBump).continuous
    have := (hf i).continuous
    have := (hg i).continuous
    fun_prop
  have hWn : ∀ᶠ w in 𝓝 (0 : V), ∀ i, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, G w i q ∈ U := by
    refine eventually_all.2 fun i => IsCompact.eventually_forall_of_forall_eventually
      (isCompact_Icc.prod isCompact_Icc) fun q hq => ?_
    refine (hcont i).continuousAt.eventually_mem (hU.mem_nhds ?_)
    simpa [G] using hUc (hfU i q.2) (hgU i q.2) (sub_nonneg.2 hq.1.2) hq.1.1 (sub_add_cancel _ _)
  obtain ⟨w, hwU, hw⟩ := exists_small_avoiding
    (a := fun p : {p : ι × ι // p.1 ≠ p.2} => fun s => f p.1.1 s - f p.1.2 s)
    (b := fun p s => g p.1.1 s - g p.1.2 s) (fun p => (hf _).sub (hf _))
    (fun p => (hg _).sub (hg _)) (k := fun p => k p.1.1 - k p.1.2)
    (fun p => sub_ne_zero.2 (hk _ _ p.2)) contDiff_loopBump hWn
  have hz : ∀ u, ∀ i, ∀ s ∉ Ioo (0 : ℝ) 1, G w i (u, s) = f i s := fun u i s hs => by
    simp [G, loopBump_of_outside hs, ← heq i s hs, ← add_smul]
  obtain ⟨T, hK, hT, hrest⟩ := exists_motion_push (H := G w)
    (fun i => (((contDiff_const.sub contDiff_fst).smul ((hf i).comp contDiff_snd)).add
      (contDiff_fst.smul ((hg i).comp contDiff_snd))).add
        ((contDiff_loopBump.mul contDiff_const).smul contDiff_const))
    (fun s => by
      by_cases hs : s ∈ Ioo (0 : ℝ) 1
      · exact ⟨s, Ioo_subset_Icc_self hs, fun _ _ => rfl⟩
      rcases not_and_or.1 hs with h | h <;> rw [not_lt] at h
      · exact ⟨0, by simp, fun i u => by rw [hz u i s hs, hz u i 0 (by simp), hle i s h]⟩
      · exact ⟨1, by simp, fun i u => by rw [hz u i s hs, hz u i 1 (by simp), hge i s h]⟩)
    (fun i u => by rw [hz u i 0 (by simp), hz 0 i 0 (by simp)]) hU
    (fun i u hu s hs => hwU i _ ⟨hu, hs⟩)
    (fun i j hij u hu s _ h => by
      by_cases hc : loopBump (u, s) = 0
      · rcases loopBump_eq_zero hc with rfl | rfl | hs
        · exact hfne i j hij s (by simpa [G, hc] using h)
        · exact hgne i j hij s (by simpa [G, hc] using h)
        · exact hfne i j hij s (by rwa [hz u i s hs, hz u j s hs] at h)
      · refine hw ⟨(i, j), hij⟩ (u, s) hc ?_
        rw [← sub_eq_zero] at h
        rw [← h]
        simp only [G, smul_sub, mul_sub, sub_smul]
        abel)
  exact ⟨T, hK, fun i s => by simpa [G, loopBump] using hT i s,
    fun s hs => hrest s fun i u => by rw [hz u i s hs, hz 0 i s hs]⟩

/-- Moving nonzero vectors at fixed points are turned to others that agree with them before `0`
and after `1` by a motion that rests at those times, fixed outside small balls about the points. -/
theorem exists_motion_turn_loop {m : ι → V} {ρ : ℝ} (hρ : 0 < ρ)
    (hm : ∀ i j, i ≠ j → 2 * ρ < ‖m i - m j‖)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hle : ∀ i, ∀ s ≤ 0, f i s = f i 0) (hge : ∀ i s, 1 ≤ s → f i s = f i 1)
    (heq : ∀ i, ∀ s ∉ Ioo (0 : ℝ) 1, f i s = g i s)
    (hfne : ∀ i s, f i s ≠ 0) (hgne : ∀ i s, g i s ≠ 0) :
    ∃ T : LinkMotion (𝓡 3) V,
      (∀ s x, (∀ i, ρ < dist x (m i)) → T.toFun s x = x) ∧
      (∀ i s, T.toFun s (m i) = m i) ∧
      (∀ i s (c : ℝ → V) z₀, c z₀ = m i → HasDerivAt c (f i s) z₀ →
        HasDerivAt (fun z => T.toFun s (c z)) (g i s) z₀) ∧
      ∀ s ∉ Ioo (0 : ℝ) 1, ∀ x, T.toFun s x = x := by
  obtain ⟨w, -, hw⟩ := exists_small_avoiding hf hg (k := fun _ : ι => (1 : ℝ))
    (fun _ => one_ne_zero) contDiff_loopBump (univ_mem (f := 𝓝 (0 : V)))
  set G : ι → ℝ × ℝ → V := fun i q =>
    (1 - q.1) • f i q.2 + q.1 • g i q.2 + (loopBump q * 1) • w
  have hz : ∀ u, ∀ i, ∀ s ∉ Ioo (0 : ℝ) 1, G i (u, s) = f i s := fun u i s hs => by
    simp [G, loopBump_of_outside hs, ← heq i s hs, ← add_smul]
  obtain ⟨T, h1, h2, h3, h4⟩ := exists_motion_turn hρ hm (H := G)
    (fun i => (((contDiff_const.sub contDiff_fst).smul ((hf i).comp contDiff_snd)).add
      (contDiff_fst.smul ((hg i).comp contDiff_snd))).add
        ((contDiff_loopBump.mul contDiff_const).smul contDiff_const))
    (fun s => by
      by_cases hs : s ∈ Ioo (0 : ℝ) 1
      · exact ⟨s, Ioo_subset_Icc_self hs, fun _ _ => rfl⟩
      rcases not_and_or.1 hs with h | h <;> rw [not_lt] at h
      · exact ⟨0, by simp, fun i u => by rw [hz u i s hs, hz u i 0 (by simp), hle i s h]⟩
      · exact ⟨1, by simp, fun i u => by rw [hz u i s hs, hz u i 1 (by simp), hge i s h]⟩)
    (fun i u => by rw [hz u i 0 (by simp), hz 0 i 0 (by simp)])
    (fun i u hu s _ h => by
      by_cases hc : loopBump (u, s) = 0
      · rcases loopBump_eq_zero hc with rfl | rfl | hs
        · exact hfne i s (by simpa [G, hc] using h)
        · exact hgne i s (by simpa [G, hc] using h)
        · exact hfne i s (by rwa [hz u i s hs] at h)
      · exact hw i (u, s) hc h)
  exact ⟨T, h1, h2, fun i s c z₀ hcz hc => by
      simpa [G, loopBump] using h3 i s c z₀ hcz (by simpa [G, loopBump] using hc),
    fun s hs => h4 s fun i u => by rw [hz u i s hs, hz 0 i s hs]⟩

end Canon
