import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Weights
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Secant maps of embeddings

A continuously differentiable map that expands distances by a definite factor on a compact convex
set has injective secant maps on all triangulations of convex parts by small triangles with a
corner angle far from flat.

## Main results

* `Canon.PLDisc.exists_secant_isEmbedded`
-/

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace Canon.PLDisc

/-- A function on an interval covered by finitely many closed sets, with a distance bound on each,
has that bound on the interval. -/
theorem norm_sub_le_of_closed_cover {F ι : Type*} [NormedAddCommGroup F] {g : ℝ → F} {L : ℝ}
    {J : ι → Set ℝ} {P : Finset ι} (hJ : ∀ i ∈ P, IsClosed (J i))
    (hg : ∀ i ∈ P, ∀ u ∈ J i, ∀ v ∈ J i, ‖g v - g u‖ ≤ L * |v - u|) :
    ∀ {a b : ℝ}, a ≤ b → Icc a b ⊆ ⋃ i ∈ P, J i → ‖g b - g a‖ ≤ L * (b - a) := by
  classical
  induction P using Finset.strongInduction with
  | H P ih =>
    intro a b hab hcov
    obtain ⟨i, hi, hai⟩ := mem_iUnion₂.1 (hcov (left_mem_Icc.2 hab))
    obtain ⟨c, ⟨hci, hac, hcb⟩, hmax⟩ := (isCompact_Icc.inter_left (hJ i hi)).exists_isGreatest
      (s := J i ∩ Icc a b) ⟨a, hai, left_mem_Icc.2 hab⟩
    have hstep : ‖g c - g a‖ ≤ L * (c - a) := by
      simpa [abs_of_nonneg (sub_nonneg.2 hac)] using hg i hi a hai c hci
    rcases hcb.eq_or_lt with rfl | hcb'
    · exact hstep
    have hrest : Icc c b ⊆ ⋃ j ∈ P.erase i, J j := by
      have hopen : Ioc c b ⊆ ⋃ j ∈ P.erase i, J j := fun s hs => by
        obtain ⟨j, hj, hsj⟩ := mem_iUnion₂.1 (hcov ⟨hac.trans hs.1.le, hs.2⟩)
        refine mem_iUnion₂.2 ⟨j, Finset.mem_erase.2 ⟨fun e => ?_, hj⟩, hsj⟩
        exact (hmax ⟨e ▸ hsj, hac.trans hs.1.le, hs.2⟩).not_gt hs.1
      have hcl : IsClosed (⋃ j ∈ P.erase i, J j) :=
        isClosed_biUnion_finset fun j hj => hJ j (Finset.mem_of_mem_erase hj)
      exact (closure_Ioc hcb'.ne).ge.trans (closure_minimal hopen hcl)
    have := ih (P.erase i) (Finset.erase_ssubset hi)
      (fun j hj => hJ j (Finset.mem_of_mem_erase hj))
      (fun j hj => hg j (Finset.mem_of_mem_erase hj)) hcb hrest
    calc ‖g b - g a‖ ≤ ‖g b - g c‖ + ‖g c - g a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ L * (b - a) := by linarith

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [DecidableEq E]

omit [DecidableEq E] in
/-- Two vectors at an angle far from flat bound their coefficients. -/
theorem coeff_le_norm {u v : E} (h : |⟪u, v⟫| ≤ ‖u‖ * ‖v‖ / 2) (a b : ℝ) :
    |a| * ‖u‖ + |b| * ‖v‖ ≤ 2 * ‖a • u + b • v‖ := by
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  have hab : -(|a| * |b| * (‖u‖ * ‖v‖ / 2)) ≤ a * b * ⟪u, v⟫ := by
    refine (neg_le_neg ?_).trans (neg_abs_le _)
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  rw [mul_pow, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs]
  nlinarith [sq_nonneg (|a| * ‖u‖ - |b| * ‖v‖)]

/-- On one small fat triangle the secant map differs from the map by little more than a
constant. -/
theorem norm_secant_sub_le {Φ : E → F} (hΦ : Differentiable ℝ Φ) {x y z : E} {ε : ℝ}
    (ht : ({x, y, z} : Finset E).card = 3) (hang : |⟪y - x, z - x⟫| ≤ ‖y - x‖ * ‖z - x‖ / 2)
    (hε : ∀ p ∈ convexHull ℝ (({x, y, z} : Finset E) : Set E),
      ‖fderiv ℝ Φ p - fderiv ℝ Φ x‖ ≤ ε) {W W' : E → ℝ}
    (hW : IsWeight {x, y, z} W) (hW' : IsWeight {x, y, z} W') :
    ‖(∑ v ∈ {x, y, z}, W v • Φ v - Φ (∑ v ∈ {x, y, z}, W v • v)) -
        (∑ v ∈ {x, y, z}, W' v • Φ v - Φ (∑ v ∈ {x, y, z}, W' v • v))‖ ≤
      3 * ε * ‖∑ v ∈ {x, y, z}, W v • v - ∑ v ∈ {x, y, z}, W' v • v‖ := by
  obtain ⟨hxy, hxz, hyz⟩ : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
    · rw [Finset.insert_eq_of_mem (Finset.mem_insert_self x {z})] at ht
      have := @Finset.card_le_two _ _ x z
      omega
    · rw [Finset.insert_eq_of_mem (by simp)] at ht
      have := @Finset.card_le_two _ _ y x
      omega
    · rw [Finset.pair_eq_singleton] at ht
      have := @Finset.card_le_two _ _ x y
      omega
  set H := convexHull ℝ (({x, y, z} : Finset E) : Set E)
  have hH : ∀ {p}, p ∈ ({x, y, z} : Finset E) → p ∈ H := fun hp => subset_convexHull ℝ _ hp
  have hmean : ∀ {p q}, p ∈ H → q ∈ H →
      ‖Φ q - Φ p - fderiv ℝ Φ x (q - p)‖ ≤ ε * ‖q - p‖ := fun hp hq =>
    (convex_convexHull ℝ _).norm_image_sub_le_of_norm_fderiv_le' (fun r _ => hΦ r) hε hp hq
  have hpt : ∀ {U : E → ℝ}, IsWeight {x, y, z} U →
      ∑ v ∈ {x, y, z}, U v • v = x + (U y • (y - x) + U z • (z - x)) ∧
      ∑ v ∈ {x, y, z}, U v • Φ v = Φ x + (U y • (Φ y - Φ x) + U z • (Φ z - Φ x)) ∧
      ∑ v ∈ {x, y, z}, U v • v ∈ H := fun {U} hU => by
    have h1 := hU.sum_eq
    simp [hxy, hxz, hyz] at h1
    have hx : U x = 1 - U y - U z := by linarith
    refine ⟨?_, ?_, by simpa [H] using hU.sum_mem_convexHull id⟩
    · simp [hxy, hxz, hyz, hx]; module
    · simp [hxy, hxz, hyz, hx]; module
  obtain ⟨eP, eΦ, hP⟩ := hpt hW
  obtain ⟨eP', eΦ', hP'⟩ := hpt hW'
  rw [eΦ, eΦ']
  set P := ∑ v ∈ {x, y, z}, W v • v
  set P' := ∑ v ∈ {x, y, z}, W' v • v
  set a := W y - W' y
  set b := W z - W' z
  have hd : P - P' = a • (y - x) + b • (z - x) := by rw [eP, eP']; module
  have key : (Φ x + (W y • (Φ y - Φ x) + W z • (Φ z - Φ x)) - Φ P) -
      (Φ x + (W' y • (Φ y - Φ x) + W' z • (Φ z - Φ x)) - Φ P') =
      a • (Φ y - Φ x - fderiv ℝ Φ x (y - x)) + b • (Φ z - Φ x - fderiv ℝ Φ x (z - x)) -
        (Φ P - Φ P' - fderiv ℝ Φ x (P - P')) := by
    rw [hd, map_add, map_smul, map_smul]; module
  rw [key]
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε x (hH (by simp)))
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) (hmean hP' hP)).trans ?_)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := mul_le_mul_of_nonneg_left (hmean (hH (p := x) (by simp)) (hH (p := y) (by simp)))
    (abs_nonneg a)
  have h2 := mul_le_mul_of_nonneg_left (hmean (hH (p := x) (by simp)) (hH (p := z) (by simp)))
    (abs_nonneg b)
  have h3 := mul_le_mul_of_nonneg_left (coeff_le_norm hang a b) hε0
  rw [← hd] at h3
  linarith

/-- Secant maps of a map that expands distances on a compact convex set embed every small fat
triangulation of a convex part of it. -/
theorem exists_secant_isEmbedded {Φ : E → F} (hΦ : ContDiff ℝ 1 Φ) {K : Set E} (hK : IsCompact K)
    {κ : ℝ} (hκ : 0 < κ) (hexp : ∀ a ∈ K, ∀ b ∈ K, κ * ‖a - b‖ ≤ ‖Φ a - Φ b‖) :
    ∃ h₀ > 0, ∀ (T : Finset (Finset E)) (C : Set E), IsEmbedded T id → Convex ℝ C → C ⊆ K →
      (∀ t ∈ T, (t : Set E) ⊆ C) →
      (∀ p ∈ C, ∃ t ∈ T, p ∈ convexHull ℝ (id '' (t : Set E))) →
      (∀ t ∈ T, ∃ x y z : E, t = {x, y, z} ∧ ‖y - x‖ ≤ h₀ ∧ ‖z - x‖ ≤ h₀ ∧
        |⟪y - x, z - x⟫| ≤ ‖y - x‖ * ‖z - x‖ / 2) →
      IsEmbedded T Φ := by
  classical
  obtain ⟨δ, hδ, hUC⟩ := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous
    (hΦ.continuous_fderiv one_ne_zero).continuousOn) (κ / 6) (by linarith)
  refine ⟨δ / 2, half_pos hδ, fun T C hT hC hCK htC hcov hshape => ?_⟩
  -- the bound on one triangle
  have hloc : ∀ t ∈ T, ∀ W W' : E → ℝ, IsWeight t W → IsWeight t W' →
      ‖(∑ v ∈ t, W v • Φ v - Φ (∑ v ∈ t, W v • v)) -
          (∑ v ∈ t, W' v • Φ v - Φ (∑ v ∈ t, W' v • v))‖ ≤
        κ / 2 * ‖∑ v ∈ t, W v • v - ∑ v ∈ t, W' v • v‖ := by
    intro t ht W W' hW hW'
    obtain ⟨x, y, z, rfl, hy, hz, hang⟩ := hshape t ht
    refine (norm_secant_sub_le (hΦ.differentiable one_ne_zero) (hT.card_eq _ ht) hang (ε := κ / 6)
      (fun p hp => ?_) hW hW').trans_eq (by ring)
    have hball : convexHull ℝ (({x, y, z} : Finset E) : Set E) ⊆ Metric.closedBall x (δ / 2) := by
      refine convexHull_min (fun v hv => ?_) (convex_closedBall _ _)
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hv
      rw [Metric.mem_closedBall, dist_eq_norm]
      rcases hv with rfl | rfl | rfl
      · rw [sub_self, norm_zero]; exact (half_pos hδ).le
      · exact hy
      · exact hz
    rw [← dist_eq_norm]
    refine (hUC p (hCK ((convexHull_min (htC _ ht) hC) hp)) x (hCK (htC _ ht (by simp))) ?_).le
    exact (Metric.mem_closedBall.1 (hball hp)).trans_lt (half_lt_self hδ)
  -- the difference as a function of the point
  have hex : ∀ p ∈ C, ∃ t ∈ T, ∃ W, IsWeight t W ∧ ∑ v ∈ t, W v • v = p := fun p hp => by
    obtain ⟨t, ht, hpt⟩ := hcov p hp
    obtain ⟨W, hW, hWp⟩ := exists_weight_of_mem_convexHull hpt
    exact ⟨t, ht, W, hW, hWp⟩
  choose! τ hτ U hU hUp using hex
  let G : E → F := fun p => ∑ v ∈ τ p, U p v • Φ v - Φ p
  have hG : ∀ t ∈ T, ∀ W, IsWeight t W →
      G (∑ v ∈ t, W v • v) = ∑ v ∈ t, W v • Φ v - Φ (∑ v ∈ t, W v • v) := by
    intro t ht W hW
    set p := ∑ v ∈ t, W v • v with hp
    have hpC : p ∈ C := hC.sum_mem (fun v _ => hW.nonneg v) hW.sum_eq fun v hv => htC t ht hv
    have heq := hT.weight_eq (hτ p hpC) ht (hU p hpC) hW (by simpa using (hUp p hpC).trans hp)
    have hmono := (hU p hpC).mono (x := Φ) (u := τ p ∪ t) Finset.subset_union_left
    have hmono' := hW.mono (x := Φ) (u := τ p ∪ t) Finset.subset_union_right
    simp only [G]
    rw [← hmono.2, ← hmono'.2, heq]
  have hLip : ∀ p ∈ C, ∀ q ∈ C, ‖G q - G p‖ ≤ κ / 2 * ‖q - p‖ := by
    intro p hp q hq
    set γ := AffineMap.lineMap (k := ℝ) p q
    have hγ : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ C := fun s hs => hC.lineMap_mem hp hq hs
    have := norm_sub_le_of_closed_cover (g := fun s => G (γ s)) (L := κ / 2 * ‖q - p‖)
      (J := fun t : Finset E => γ ⁻¹' convexHull ℝ (id '' (t : Set E))) (P := T)
      (fun t _ => ?_) (fun t ht u hu v hv => ?_) zero_le_one (fun s hs => ?_)
    · simpa [γ] using this
    · exact ((t.finite_toSet.image id).isCompact_convexHull (𝕜 := ℝ)).isClosed.preimage
        AffineMap.lineMap_continuous
    · obtain ⟨W, hW, hWu⟩ := exists_weight_of_mem_convexHull (mem_preimage.1 hu)
      obtain ⟨W', hW', hWv⟩ := exists_weight_of_mem_convexHull (mem_preimage.1 hv)
      simp only [id_eq] at hWu hWv
      rw [← hWu, ← hWv, hG t ht W hW, hG t ht W' hW']
      refine (hloc t ht W' W hW' hW).trans_eq ?_
      rw [hWu, hWv, show γ v - γ u = (v - u) • (q - p) by
        simp [γ, AffineMap.lineMap_apply_module']; module, norm_smul, Real.norm_eq_abs]
      ring
    · obtain ⟨t, ht, hst⟩ := hcov _ (hγ s hs)
      exact mem_iUnion₂.2 ⟨t, ht, hst⟩
  refine .of_weight_eq hT.card_eq fun s hs t ht W W' hW hW' e => hT.weight_eq hs ht hW hW' ?_
  set p := ∑ v ∈ s, W v • v
  set q := ∑ v ∈ t, W' v • v
  have hpC : p ∈ C := hC.sum_mem (fun v _ => hW.nonneg v) hW.sum_eq fun v hv => htC s hs hv
  have hqC : q ∈ C := hC.sum_mem (fun v _ => hW'.nonneg v) hW'.sum_eq fun v hv => htC t ht hv
  have h1 := hexp p (hCK hpC) q (hCK hqC)
  have h2 := hLip p hpC q hqC
  rw [hG s hs W hW, hG t ht W' hW', e, sub_sub_sub_cancel_left, norm_sub_rev q p] at h2
  have : ‖p - q‖ = 0 := le_antisymm (by nlinarith) (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

end Canon.PLDisc
