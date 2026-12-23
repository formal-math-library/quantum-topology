import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Matched
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Basic

/-!
# Exchanging a monotone arc inside a convex set

An arc of a link along which a linear function increases, and which alone enters a convex set,
can be straightened to any other arc of the same kind with the same germs at its ends.
-/

noncomputable section

open scoped ContDiff
open Set Filter Function

namespace Canon

namespace Link

variable {L : Link} {i : Fin L.numComponents} {φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
  {K : Set (EuclideanSpace ℝ (Fin 3))} {a b : ℝ} {c : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The arc over `(a, b)` of the curve `c` can take the place of that of the component `i`: the
two agree elsewhere in the period from `a`, along both `φ` increases on the arc, both arcs lie
in the convex set `K`, and `L` meets `K` only there. -/
structure IsMonotoneArc (L : Link) (i : Fin L.numComponents)
    (φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (K : Set (EuclideanSpace ℝ (Fin 3))) (a b : ℝ)
    (c : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  smooth : ContDiff ℝ ∞ c
  periodic : Periodic c 1
  le : a ≤ b
  lt_add_one : b < a + 1
  eq_outside : ∀ t ∈ Icc b (a + 1), c t = L.curve i t
  mem_arc : ∀ t ∈ Ioo a b, L.curve i t ∈ K ∧ c t ∈ K
  increasing : ∀ t ∈ Icc a b, 0 < φ (deriv (L.curve i) t) ∧ 0 < φ (deriv c t)
  convex : Convex ℝ K
  only_arc : ∀ j t, L.curve j t ∈ K → j = i ∧ ∃ k : ℤ, t + k ∈ Ioo a b

namespace IsMonotoneArc

/-- The component `i` on the straight way from the old arc to the new one. -/
private def blend (L : Link) (i : Fin L.numComponents) (c : ℝ → EuclideanSpace ℝ (Fin 3))
    (u t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (1 - u) • L.curve i t + u • c t

private lemma periodic_blend (h : L.IsMonotoneArc i φ K a b c) (u : ℝ) :
    Periodic (blend L i c u) 1 := fun t => by simp [blend, L.periodic i t, h.periodic t]

private lemma contDiff_blend (h : L.IsMonotoneArc i φ K a b c) :
    ContDiff ℝ ∞ (uncurry (blend L i c)) :=
  ((contDiff_const.sub contDiff_fst).smul ((L.smooth i).comp contDiff_snd)).add
    (contDiff_fst.smul (h.smooth.comp contDiff_snd))

private lemma blend_eq_outside (h : L.IsMonotoneArc i φ K a b c) (u : ℝ) {t : ℝ}
    (ht : t ∈ Ico a (a + 1)) (hn : t ∉ Ioo a b) : blend L i c u t = L.curve i t := by
  have hc : c t = L.curve i t := by
    rcases eq_or_lt_of_le ht.1 with rfl | hat
    · rw [← h.periodic a, ← L.periodic i a]
      exact h.eq_outside _ ⟨h.lt_add_one.le, le_rfl⟩
    · exact h.eq_outside t ⟨le_of_not_gt fun hb => hn ⟨hat, hb⟩, ht.2.le⟩
  rw [blend, hc, ← add_smul, sub_add_cancel, one_smul]

private lemma hasDerivAt_blend (h : L.IsMonotoneArc i φ K a b c) (u t : ℝ) :
    HasDerivAt (blend L i c u) ((1 - u) • deriv (L.curve i) t + u • deriv c t) t :=
  (((L.smooth i).differentiable (by simp) t).hasDerivAt.fun_const_smul (1 - u)).fun_add
    ((h.smooth.differentiable (by simp) t).hasDerivAt.fun_const_smul u)

private lemma pos_deriv_blend (h : L.IsMonotoneArc i φ K a b c) {u t : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc a b) : 0 < φ (deriv (blend L i c u) t) := by
  obtain ⟨h₁, h₂⟩ := h.increasing t ht
  rw [(h.hasDerivAt_blend u t).deriv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · simpa using h₁
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hu.2]) h₁.le) (mul_pos hu0 h₂)

private lemma strictMonoOn_blend (h : L.IsMonotoneArc i φ K a b c) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : StrictMonoOn (fun t => φ (blend L i c u t)) (Icc a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc a b)
    (φ.continuous.comp (continuous_iff_continuousAt.2 fun t =>
      (h.hasDerivAt_blend u t).continuousAt)).continuousOn fun t ht => ?_
  rw [interior_Icc] at ht
  rw [show (fun t => φ (blend L i c u t)) = φ ∘ blend L i c u from rfl,
    (φ.hasFDerivAt.comp_hasDerivAt t
      (h.hasDerivAt_blend u t).differentiableAt.hasDerivAt).deriv]
  exact h.pos_deriv_blend hu ⟨ht.1.le, ht.2.le⟩

private lemma blend_mem (h : L.IsMonotoneArc i φ K a b c) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Ioo a b) : blend L i c u t ∈ K :=
  h.convex (h.mem_arc t ht).1 (h.mem_arc t ht).2 (by linarith [hu.2]) hu.1 (by ring)

private lemma deriv_blend_ne_zero (h : L.IsMonotoneArc i φ K a b c) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) : deriv (blend L i c u) t ≠ 0 := by
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico (zero_lt_one' ℝ) t a
  rw [zsmul_one] at hk
  have hs : (fun s => blend L i c u (s + k)) = blend L i c u := funext fun s => by
    simpa using (h.periodic_blend u).int_mul k s
  rw [← hs, deriv_comp_add_const]
  rcases le_or_gt (t + k) b with hb | hb
  · intro h0
    exact (h.pos_deriv_blend hu ⟨hk.1, hb⟩).ne' (by rw [h0, map_zero])
  · have he : blend L i c u =ᶠ[nhds (t + k)] L.curve i := by
      filter_upwards [Ioo_mem_nhds hb hk.2] with s hs'
      exact h.blend_eq_outside u ⟨h.le.trans hs'.1.le, hs'.2⟩ fun hs'' => lt_asymm hs''.2 hs'.1
    rw [he.deriv_eq]
    exact L.deriv_ne_zero i _

private lemma mem_Ioo_of_add_int (h : L.IsMonotoneArc i φ K a b c) {x : ℝ} {m : ℤ}
    (hx : x ∈ Ico a (a + 1)) (hm : x + m ∈ Ioo a b) : x ∈ Ioo a b := by
  have h₁ : (m : ℝ) < (1 : ℤ) := by push_cast; linarith [hm.2, hx.1, h.lt_add_one]
  have h₂ : ((-1 : ℤ) : ℝ) < m := by push_cast; linarith [hm.1, hx.2]
  rw [Int.cast_lt] at h₁ h₂
  obtain rfl : m = 0 := by omega
  simpa using hm

private lemma eq_of_blend_eq (h : L.IsMonotoneArc i φ K a b c) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    {s t : ℝ} (e : blend L i c u s = blend L i c u t) : ∃ k : ℤ, t = s + k := by
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico (zero_lt_one' ℝ) s a
  obtain ⟨l, hl, -⟩ := existsUnique_add_zsmul_mem_Ico (zero_lt_one' ℝ) t a
  rw [zsmul_one] at hk hl
  have hp : ∀ x (m : ℤ), blend L i c u (x + m) = blend L i c u x := fun x m => by
    simpa using (h.periodic_blend u).int_mul m x
  rw [← hp s k, ← hp t l] at e
  suffices ∃ m : ℤ, t + l = s + k + m by
    obtain ⟨m, hm⟩ := this
    exact ⟨k + m - l, by push_cast; linarith⟩
  by_cases hs : s + k ∈ Ioo a b <;> by_cases ht : t + l ∈ Ioo a b
  · exact ⟨0, by
      simpa using ((h.strictMonoOn_blend hu).injOn ⟨hs.1.le, hs.2.le⟩ ⟨ht.1.le, ht.2.le⟩
        (congrArg φ e)).symm⟩
  · have hm := h.blend_mem hu hs
    rw [e, h.blend_eq_outside u hl ht] at hm
    obtain ⟨-, m, hm⟩ := h.only_arc i _ hm
    exact (ht (h.mem_Ioo_of_add_int hl hm)).elim
  · have hm := h.blend_mem hu ht
    rw [← e, h.blend_eq_outside u hk hs] at hm
    obtain ⟨-, m, hm⟩ := h.only_arc i _ hm
    exact (hs (h.mem_Ioo_of_add_int hk hm)).elim
  · rw [h.blend_eq_outside u hk hs, h.blend_eq_outside u hl ht] at e
    exact (L.eq_imp i i _ _ e).2

private lemma blend_ne (h : L.IsMonotoneArc i φ K a b c) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    {j : Fin L.numComponents} (hj : j ≠ i) (s t : ℝ) : blend L i c u s ≠ L.curve j t := by
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico (zero_lt_one' ℝ) s a
  rw [zsmul_one] at hk
  intro e
  rw [← show blend L i c u (s + k) = blend L i c u s by
    simpa using (h.periodic_blend u).int_mul k s] at e
  by_cases hs : s + k ∈ Ioo a b
  · exact hj (h.only_arc j t (e ▸ h.blend_mem hu hs)).1
  · rw [h.blend_eq_outside u hk hs] at e
    exact hj (L.eq_imp i j _ _ e).1.symm

/-- The link at the time `u` of the exchange. -/
private def member (h : L.IsMonotoneArc i φ K a b c) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : Link where
  numComponents := L.numComponents
  curve := update L.curve i (blend L i c u)
  smooth j := by
    rcases eq_or_ne j i with rfl | hj
    · simp only [update_self]; exact h.contDiff_blend.comp (contDiff_prodMk_right u)
    · simpa [hj] using L.smooth j
  periodic j := by
    rcases eq_or_ne j i with rfl | hj
    · simpa using h.periodic_blend u
    · simpa [hj] using L.periodic j
  deriv_ne_zero j t := by
    rcases eq_or_ne j i with rfl | hj
    · simpa using h.deriv_blend_ne_zero hu t
    · simpa [hj] using L.deriv_ne_zero j t
  eq_imp j l s t e := by
    rcases eq_or_ne j i with rfl | hj <;> rcases eq_or_ne l j with rfl | hl
    · exact ⟨rfl, h.eq_of_blend_eq hu (by simpa using e)⟩
    · exact absurd (by simpa [hl] using e) (h.blend_ne hu hl s t)
    · exact ⟨rfl, (L.eq_imp l l s t (by simpa [hj] using e)).2⟩
    · rcases eq_or_ne l i with rfl | hli
      · exact absurd (by simpa [hj] using e.symm) (h.blend_ne hu hj t s)
      · exact L.eq_imp j l s t (by simpa [hj, hli] using e)

/-- Exchanging a monotone arc gives a link. -/
theorem exists_link (h : L.IsMonotoneArc i φ K a b c) :
    ∃ (L' : Link) (e : Fin L.numComponents ≃ Fin L'.numComponents),
      L'.curve (e i) = c ∧ ∀ j, j ≠ i → L'.curve (e j) = L.curve j :=
  ⟨h.member (u := 1) ⟨zero_le_one, le_rfl⟩, Equiv.refl _, by
    funext t; show update L.curve i (blend L i c 1) i t = _; simp [blend],
    fun j hj => update_of_ne hj ..⟩

/-- Exchanging a monotone arc gives an isotopic link, the components keeping their names. -/
theorem isIsotopicMatching (h : L.IsMonotoneArc i φ K a b c) {L' : Link}
    (e : Fin L.numComponents ≃ Fin L'.numComponents) (hi : L'.curve (e i) = c)
    (hj : ∀ j, j ≠ i → L'.curve (e j) = L.curve j) : L.IsIsotopicMatching L' id e := by
  refine isIsotopicMatching_of_family (H := fun j u => update L.curve i (blend L i c u) j)
    (fun j => ?_) (a := 0) (b := 1) (fun u hu => ?_) (Equiv.refl _) (fun j => ?_) e fun j => ?_
  · rcases eq_or_ne j i with rfl | hne
    · simpa using h.contDiff_blend
    · simp only [update_of_ne hne]; exact (L.smooth j).comp contDiff_snd
  · rw [uIcc_of_le zero_le_one] at hu
    exact ⟨h.member hu, Equiv.refl _, fun j => rfl⟩
  · rcases eq_or_ne j i with rfl | hne
    · simp only [Equiv.refl_apply, update_self]; funext t; simp [blend]
    · simp [hne]
  · rcases eq_or_ne j i with rfl | hne
    · simp only [update_self, hi]; funext t; simp [blend]
    · simp [hne, hj j hne]

/-- Exchanging a monotone arc gives an isotopic link. -/
theorem isIsotopic (h : L.IsMonotoneArc i φ K a b c) {L' : Link}
    (e : Fin L.numComponents ≃ Fin L'.numComponents) (hi : L'.curve (e i) = c)
    (hj : ∀ j, j ≠ i → L'.curve (e j) = L.curve j) : L.IsIsotopic L' :=
  (h.isIsotopicMatching e hi hj).isIsotopic

end IsMonotoneArc

end Link

end Canon
