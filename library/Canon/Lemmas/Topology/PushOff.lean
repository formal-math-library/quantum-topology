/-
The complement of a subset and the complement of a thinner one.
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.UrysohnsLemma

/-!
# The complement of a thickened core

Let a part of a space be a product `Z × E` with a normed space `E`, in which a closed subset `K`
contains the core `Z × {0}`, and let a larger subset `B` differ from `K` by points at distance at
most `1` from the core.  If moving away from the core does not lead into `K` or `B`, then the points
of `B` can be pushed off along the rays of `E`, and the complement of `B` is included in that of `K`
by a homotopy equivalence.

## Main results

* `Set.exists_homotopyEquiv_of_homotopy`: inclusions that are homotopy equivalences.
* `Set.exists_homotopyEquiv_compl_of_radial`: the complement of a thickened core.
* `Set.exists_homotopyEquiv_compl_of_strip`: the complement of a band and of its core.
-/

open Metric Topology
open scoped unitInterval

namespace Set

variable {X : Type*} [TopologicalSpace X]

/-- If a homotopy moves a subset `Q` of a space within itself, keeps a smaller subset `T`, and ends
in `T`, then `T` is included in `Q` by a homotopy equivalence. -/
theorem exists_homotopyEquiv_of_homotopy {Q T : Set X} (hTQ : T ⊆ Q) (H : C(I × Q, X))
    (h0 : ∀ x : Q, H (0, x) = x) (hQ : ∀ p, H p ∈ Q) (hT : ∀ t (x : Q), (x : X) ∈ T → H (t, x) ∈ T)
    (h1 : ∀ x, H (1, x) ∈ T) : ∃ e : ContinuousMap.HomotopyEquiv T Q, ∀ x, (e x : X) = x := by
  let j : C(T, Q) := ⟨inclusion hTQ, continuous_inclusion hTQ⟩
  let r : C(Q, T) := ⟨fun x => ⟨H (1, x), h1 x⟩, by fun_prop⟩
  refine ⟨⟨j, r, ⟨?_⟩, ⟨?_⟩⟩, fun _ => rfl⟩
  · exact ContinuousMap.Homotopy.symm
      { toFun := fun p => ⟨H (p.1, j p.2), hT _ _ p.2.2⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun x => Subtype.ext (h0 _)
        map_one_left := fun x => rfl }
  · exact ContinuousMap.Homotopy.symm
      { toFun := fun p => ⟨H p, hQ p⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun x => Subtype.ext (h0 _)
        map_one_left := fun x => rfl }

variable {Z E : Type*} [TopologicalSpace Z] [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- The factor by which a vector of length `ρ < R` is stretched to a longer one, not longer than
`R`. -/
private noncomputable def stretch (R θ ρ : ℝ) : ℝ :=
  1 + θ * ((1 + R) / 2) * max 0 (ρ⁻¹ - R⁻¹)

private theorem one_le_stretch {R θ ρ : ℝ} (hR : 1 < R) (hθ : 0 ≤ θ) : 1 ≤ stretch R θ ρ := by
  have : 0 ≤ θ * ((1 + R) / 2) * max 0 (ρ⁻¹ - R⁻¹) := by positivity
  unfold stretch
  linarith

private theorem stretch_eq_one {R θ ρ : ℝ} (h : θ = 0 ∨ 0 < R ∧ R ≤ ρ) : stretch R θ ρ = 1 := by
  unfold stretch
  rcases h with rfl | ⟨h, h'⟩
  · simp
  · rw [max_eq_left (sub_nonpos.2 (inv_anti₀ h h'))]
    simp

private theorem stretch_mul {R θ ρ : ℝ} (hρ : 0 < ρ) (hR : ρ ≤ R) :
    stretch R θ ρ * ρ = ρ + θ * ((1 + R) / 2) * (1 - ρ / R) := by
  unfold stretch
  rw [max_eq_right (sub_nonneg.2 (inv_anti₀ hρ hR))]
  field_simp

/-- **The complement of a thickened core.**  Let the chart `e` describe a part of a Hausdorff space
as a product `Z × E`.  Let the subset `K` contain the core `J × {0}`, and let `B` be a larger subset
whose points outside `K` lie at distance at most `1` from the core, over points where the function
`χ` is `1`.  Moving away from the core does not lead into `K` or into `B`, nor back into `B`.  Then
the complement of `B` is included in that of `K` by a homotopy equivalence. -/
theorem exists_homotopyEquiv_compl_of_radial [T2Space X] (e : OpenPartialHomeomorph (Z × E) X)
    {χ : Z → ℝ} (hχ : Continuous χ) (hχI : ∀ z, χ z ∈ Icc (0 : ℝ) 1) {J : Set Z} (hJ : IsCompact J)
    (hχJ : ∀ z ∉ J, χ z = 0) {R : ℝ} (hR : 1 < R) (hs : J ×ˢ closedBall 0 R ⊆ e.source)
    {K B : Set X} (hKB : K ⊆ B) (hK0 : ∀ z ∈ J, e (z, 0) ∈ K)
    (hK : ∀ z ∈ J, ∀ v, ∀ l : ℝ, 1 ≤ l → ‖l • v‖ ≤ R → e (z, l • v) ∈ K → e (z, v) ∈ K)
    (hB : ∀ z ∈ J, ∀ v, ∀ l : ℝ, 1 ≤ l → ‖l • v‖ ≤ R → e (z, l • v) ∈ B → e (z, v) ∈ B)
    (hBK : ∀ p ∈ B \ K, ∃ z ∈ J, ∃ v, χ z = 1 ∧ ‖v‖ ≤ R ∧ e (z, v) = p ∧
      ∀ l : ℝ, 1 ≤ l → 1 < ‖l • v‖ → ‖l • v‖ ≤ R → e (z, l • v) ∉ B) :
    ∃ e : ContinuousMap.HomotopyEquiv ↥Bᶜ ↥Kᶜ, ∀ x, (e x : X) = x := by
  have hR0 : 0 < R := one_pos.trans hR
  -- the movement in the product
  let h : I × Z × E → Z × E := fun p =>
    (p.2.1, stretch R (p.1 * χ p.2.1) ‖p.2.2‖ • p.2.2)
  have hθ (t : I) (z : Z) : 0 ≤ (t : ℝ) * χ z ∧ (t : ℝ) * χ z ≤ 1 :=
    ⟨mul_nonneg t.2.1 (hχI z).1, mul_le_one₀ t.2.2 (hχI z).1 (hχI z).2⟩
  have hnorm (t : I) (z : Z) (v : E) (hv : ‖v‖ ≤ R) :
      ‖stretch R (t * χ z) ‖v‖ • v‖ ≤ R := by
    rcases eq_or_ne v 0 with rfl | hv0
    · simpa using hR0.le
    · have h1 := norm_pos_iff.2 hv0
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (zero_le_one.trans (one_le_stretch hR (hθ t z).1)), stretch_mul h1 hv]
      have h2 : 0 ≤ 1 - ‖v‖ / R := sub_nonneg.2 ((div_le_one hR0).2 hv)
      have h3 : (t : ℝ) * χ z * ((1 + R) / 2) * (1 - ‖v‖ / R) ≤ R * (1 - ‖v‖ / R) := by
        refine mul_le_mul_of_nonneg_right ?_ h2
        nlinarith [(hθ t z).1, (hθ t z).2]
      have h4 : R * (1 - ‖v‖ / R) = R - ‖v‖ := by field_simp
      linarith
  have hid (t : I) (q : Z × E) (hq : q ∉ J ×ˢ closedBall (0 : E) R) : h (t, q) = q := by
    refine Prod.ext rfl ?_
    show stretch R _ _ • q.2 = q.2
    rw [stretch_eq_one, one_smul]
    by_cases hz : q.1 ∈ J
    · refine .inr ⟨hR0, le_of_not_ge fun hv => hq ⟨hz, mem_closedBall_zero_iff.2 hv⟩⟩
    · exact .inl (by rw [hχJ _ hz, mul_zero])
  have hmem (t : I) (q : Z × E) (hq : q ∈ J ×ˢ closedBall (0 : E) R) :
      h (t, q) ∈ J ×ˢ closedBall (0 : E) R :=
    ⟨hq.1, mem_closedBall_zero_iff.2 (hnorm t _ _ (mem_closedBall_zero_iff.1 hq.2))⟩
  have hcont (t : I) (q : Z × E) (hq : q.2 ≠ 0) : ContinuousAt h (t, q) := by
    have h1 : ContinuousAt (fun p : I × Z × E => ‖p.2.2‖⁻¹) (t, q) :=
      ContinuousAt.inv₀ (by fun_prop) (norm_ne_zero_iff.2 hq)
    have h2 : ContinuousAt (fun p : I × Z × E => χ p.2.1) (t, q) := by fun_prop
    have h3 : ContinuousAt (fun p : I × Z × E => (p.1 : ℝ)) (t, q) := by fun_prop
    refine ContinuousAt.prodMk (by fun_prop) (ContinuousAt.smul ?_ (by fun_prop))
    exact continuousAt_const.add (((h3.mul h2).mul continuousAt_const).mul
      (continuousAt_const.max (h1.sub continuousAt_const)))
  -- the part of the space that moves
  have hC : IsClosed (e '' (J ×ˢ closedBall (0 : E) R)) :=
    ((hJ.prod (isCompact_closedBall 0 R)).image_of_continuousOn (e.continuousOn.mono hs)).isClosed
  classical
  let H : I × ↥Kᶜ → X := fun p =>
    if (p.2 : X) ∈ e.target then e (h (p.1, e.symm p.2)) else p.2
  have hH (t : I) (x : ↥Kᶜ) : ((x : X) ∉ e '' (J ×ˢ closedBall (0 : E) R) → H (t, x) = x) ∧
      ∀ q ∈ J ×ˢ closedBall (0 : E) R, e q = x → H (t, x) = e (h (t, q)) := by
    constructor
    · intro hx
      by_cases ht : (x : X) ∈ e.target
      · show ite _ _ _ = _
        rw [if_pos ht, hid, e.right_inv ht]
        exact fun hq => hx ⟨_, hq, e.right_inv ht⟩
      · exact if_neg ht
    · rintro q hq hx
      show ite _ _ _ = _
      rw [if_pos (hx ▸ e.map_source (hs hq)), ← hx, e.left_inv (hs hq)]
  have hHc : Continuous H := by
    refine continuous_iff_continuousAt.2 fun ⟨t, x⟩ => ?_
    have hval : ContinuousAt (fun p : I × ↥Kᶜ => (p.2 : X)) (t, x) := by fun_prop
    by_cases hx : (x : X) ∈ e '' (J ×ˢ closedBall (0 : E) R)
    · obtain ⟨q, hq, hqx⟩ := hx
      have hqs := e.map_source (hs hq)
      rw [hqx] at hqs
      have hq0 : q.2 ≠ 0 := fun h0 => x.2 (hqx ▸ by
        have := hK0 q.1 hq.1
        rwa [← h0] at this)
      have h1 : ContinuousAt (fun p : I × ↥Kᶜ => e (h (p.1, e.symm p.2))) (t, x) := by
        have h2 : e.symm (x : X) = q := by rw [← hqx, e.left_inv (hs hq)]
        have h3 : ContinuousAt (fun p : I × ↥Kᶜ => (p.1, e.symm (p.2 : X))) (t, x) :=
          ContinuousAt.prodMk (by fun_prop) (ContinuousAt.comp (g := e.symm)
            (e.continuousAt_symm hqs) (by fun_prop))
        refine ContinuousAt.comp (g := e) (e.continuousAt (hs ?_))
          (ContinuousAt.comp (g := h) ?_ h3)
        · simpa only [h2] using hmem t q hq
        · simpa only [h2] using hcont t q hq0
      refine h1.congr ?_
      filter_upwards [hval.eventually (e.open_target.mem_nhds hqs)] with p hp
      exact (if_pos hp).symm
    · refine hval.congr ?_
      filter_upwards [hval.eventually (hC.isOpen_compl.mem_nhds hx)] with p hp
      exact ((hH p.1 p.2).1 hp).symm
  have hkeep {A : Set X} (hA : ∀ z ∈ J, ∀ v, ∀ l : ℝ, 1 ≤ l → ‖l • v‖ ≤ R → e (z, l • v) ∈ A →
      e (z, v) ∈ A) (t : I) (x : ↥Kᶜ) (hx : (x : X) ∉ A) : H (t, x) ∉ A := by
    by_cases h1 : (x : X) ∈ e '' (J ×ˢ closedBall (0 : E) R)
    · obtain ⟨⟨z, v⟩, hq, hqx⟩ := h1
      rw [(hH t x).2 _ hq hqx]
      exact fun h2 => hx (hqx ▸ hA z hq.1 v _ (one_le_stretch hR (hθ t z).1)
        (hnorm t z v (mem_closedBall_zero_iff.1 hq.2)) h2)
    · rwa [(hH t x).1 h1]
  refine exists_homotopyEquiv_of_homotopy (compl_subset_compl.2 hKB) ⟨H, hHc⟩ (fun x => ?_)
    (fun p => hkeep hK p.1 p.2 p.2.2) (fun t x hx => hkeep hB t x hx) fun x => ?_
  · by_cases h1 : (x : X) ∈ e '' (J ×ˢ closedBall (0 : E) R)
    · obtain ⟨⟨z, v⟩, hq, hqx⟩ := h1
      refine ((hH 0 x).2 _ hq hqx).trans ?_
      rw [← hqx]
      refine congrArg e (Prod.ext rfl ?_)
      show stretch R _ _ • v = v
      rw [stretch_eq_one (.inl (by simp)), one_smul]
    · exact (hH 0 x).1 h1
  · by_cases hx : (x : X) ∈ B
    · obtain ⟨z, hz, v, hz1, hv, hqx, hfar⟩ := hBK x ⟨hx, x.2⟩
      have hq : (z, v) ∈ J ×ˢ closedBall (0 : E) R := ⟨hz, mem_closedBall_zero_iff.2 hv⟩
      have hv0 : v ≠ 0 := fun h0 => x.2 (hqx ▸ h0 ▸ hK0 z hz)
      refine (fun h2 => ?_ : H (1, x) ∉ B)
      rw [(hH 1 x).2 _ hq hqx] at h2
      refine hfar _ (one_le_stretch hR (hθ 1 z).1) ?_ (hnorm 1 z v hv) h2
      have h1 := norm_pos_iff.2 hv0
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (zero_le_one.trans (one_le_stretch hR (hθ 1 z).1)), stretch_mul h1 hv, hz1]
      have h3 : ‖v‖ / R ≤ 1 := (div_le_one hR0).2 hv
      have h4 : ‖v‖ = R * (‖v‖ / R) := by field_simp
      have h5 : 0 < ‖v‖ / R := div_pos h1 hR0
      simp only [Icc.coe_one, one_mul]
      nlinarith
    · exact hkeep hB 1 x hx

/-- **The complement of a band and of its core.**  Let the chart `e` describe a part of a Hausdorff
space as a product `Z × ℝ × ℝ`.  Near the band `J × [-1, 1] × {0}` let `K` consist of the core
`Z × {0} × {0}` and of the points of the plane `Z × ℝ × {0}` over `G`, and let `B` contain the band
in addition.  If `B` and `K` do not differ elsewhere, the complement of `B` is included in that of
`K` by a homotopy equivalence. -/
theorem exists_homotopyEquiv_compl_of_strip [T2Space X] [T2Space Z] [LocallyCompactSpace Z]
    (e : OpenPartialHomeomorph (Z × ℝ × ℝ) X) {J G : Set Z} (hJ : IsCompact J)
    (he : J ×ˢ Icc (-1 : ℝ) 1 ×ˢ {0} ⊆ e.source) {K B : Set X} (hKB : K ⊆ B)
    (hK : ∀ᶠ p in 𝓝ˢ (J ×ˢ Icc (-1 : ℝ) 1 ×ˢ {0}), e p ∈ K ↔ p.2.2 = 0 ∧ (p.1 ∈ G ∨ p.2.1 = 0))
    (hB : ∀ᶠ p in 𝓝ˢ (J ×ˢ Icc (-1 : ℝ) 1 ×ˢ {0}), e p ∈ B ↔ p.2.2 = 0 ∧ (p.1 ∈ G ∨ |p.2.1| ≤ 1))
    (hBK : B \ K ⊆ e '' (J ×ˢ Icc (-1 : ℝ) 1 ×ˢ {0})) :
    ∃ e : ContinuousMap.HomotopyEquiv ↥Bᶜ ↥Kᶜ, ∀ x, (e x : X) = x := by
  have hI : IsCompact (Icc (-1 : ℝ) 1 ×ˢ ({0} : Set ℝ)) := isCompact_Icc.prod isCompact_singleton
  obtain ⟨O, hO, hJO, hOs⟩ := mem_nhdsSet_iff_exists.1
    ((hK.and hB).and (e.open_source.mem_nhdsSet.2 he))
  obtain ⟨W, V, hW, hV, hJW, hIV, hWV⟩ := generalized_tube_lemma hJ hI hO hJO
  obtain ⟨δ, hδ, hδV⟩ := hI.exists_cthickening_subset_open hV hIV
  obtain ⟨L, hL, hJL, hLW⟩ := exists_compact_between hJ hW hJW
  obtain ⟨χ, hχ1, hχ0, -, hχI⟩ := exists_continuous_one_zero_of_isCompact hJ
    isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.2 hJL)
  have hc : 0 < δ / (1 + δ) := by positivity
  -- the chart with a smaller unit of length across the band
  let g : Z × ℝ × ℝ ≃ₜ Z × ℝ × ℝ := (Homeomorph.refl Z).prodCongr
    ((Homeomorph.refl ℝ).prodCongr (Homeomorph.mulLeft₀ (δ / (1 + δ)) hc.ne'))
  have hg (z : Z) (v : ℝ × ℝ) (hz : z ∈ L) (hv : ‖v‖ ≤ 1 + δ) : g (z, v) ∈ O := by
    refine hWV ⟨hLW hz, hδV (mem_cthickening_of_dist_le _ (max (-1) (min 1 v.1), 0) _ _
      ⟨⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, rfl⟩ ?_)⟩
    obtain ⟨h1, h2⟩ := max_le_iff.1 (Prod.norm_def v ▸ hv)
    rw [Real.norm_eq_abs, abs_le] at h1 h2
    rw [Prod.dist_eq]
    refine max_le ?_ ?_
    · show |v.1 - max (-1) (min 1 v.1)| ≤ δ
      rw [abs_le]
      rcases le_total v.1 1 with h3 | h3 <;> rcases le_total (-1) v.1 with h4 | h4 <;>
        simp only [h3, h4, min_eq_left, min_eq_right, max_eq_left, max_eq_right] <;>
        constructor <;> first | linarith | (norm_num; linarith)
    · show |δ / (1 + δ) * v.2 - 0| ≤ δ
      rw [sub_zero, abs_mul, abs_of_pos hc, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      exact mul_le_mul_of_nonneg_left (abs_le.2 h2) hδ.le
  have hgK (z : Z) (v : ℝ × ℝ) (hz : z ∈ L) (hv : ‖v‖ ≤ 1 + δ) :
      (e (g (z, v)) ∈ K ↔ v.2 = 0 ∧ (z ∈ G ∨ v.1 = 0)) ∧
        (e (g (z, v)) ∈ B ↔ v.2 = 0 ∧ (z ∈ G ∨ |v.1| ≤ 1)) := by
    have h1 : (g (z, v)).2.2 = 0 ↔ v.2 = 0 := mul_eq_zero_iff_left hc.ne'
    obtain ⟨⟨h2, h3⟩, -⟩ := hOs (hg z v hz hv)
    exact ⟨h2.trans (and_congr_left' h1), h3.trans (and_congr_left' h1)⟩
  have hnorm {v : ℝ × ℝ} {l : ℝ} (hl : 1 ≤ l) (hv : ‖l • v‖ ≤ 1 + δ) : ‖v‖ ≤ 1 + δ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)] at hv
    exact (le_mul_of_one_le_left (norm_nonneg v) hl).trans hv
  refine exists_homotopyEquiv_compl_of_radial (g.transOpenPartialHomeomorph e) χ.continuous hχI hL
    (fun z hz => hχ0 fun h => hz (interior_subset h)) (R := 1 + δ) (by linarith)
    (fun p hp => (hOs (hg p.1 p.2 hp.1 (mem_closedBall_zero_iff.1 hp.2))).2) hKB
    (fun z hz => ((hgK z 0 hz (by simpa using by linarith)).1.2 ⟨rfl, .inr rfl⟩))
    (fun z hz v l hl hv h => ?_) (fun z hz v l hl hv h => ?_) fun p hp => ?_
  · have hv' : ‖v‖ ≤ 1 + δ := hnorm hl hv
    obtain ⟨h1, h2⟩ := (hgK z _ hz hv).1.1 h
    refine (hgK z v hz hv').1.2
      ⟨(mul_eq_zero_iff_left (by linarith)).1 h1, h2.imp_right fun h3 => ?_⟩
    exact (mul_eq_zero_iff_left (by linarith)).1 h3
  · have hv' : ‖v‖ ≤ 1 + δ := hnorm hl hv
    obtain ⟨h1, h2⟩ := (hgK z _ hz hv).2.1 h
    refine (hgK z v hz hv').2.2
      ⟨(mul_eq_zero_iff_left (by linarith)).1 h1, h2.imp_right fun h3 => ?_⟩
    refine le_trans ?_ h3
    show |v.1| ≤ |l * v.1|
    rw [abs_mul, abs_of_pos (by linarith : 0 < l)]
    exact le_mul_of_one_le_left (abs_nonneg _) hl
  · obtain ⟨⟨z, a, b⟩, ⟨hz, ha, rfl : b = 0⟩, rfl⟩ := hBK hp
    have hzL := interior_subset (hJL hz)
    have ha' : ‖(a, (0 : ℝ))‖ ≤ 1 + δ := by
      rw [Prod.norm_def]
      exact max_le ((abs_le.2 ha).trans (by linarith)) (by simpa using by linarith)
    have hga : g (z, a, 0) = (z, a, 0) := Prod.ext rfl (Prod.ext rfl (mul_zero _))
    have hzG : z ∉ G := fun h => hp.2 (hga ▸ (hgK z _ hzL ha').1.2 ⟨rfl, .inl h⟩)
    refine ⟨z, hzL, (a, 0), hχ1 hz, ha', congrArg e hga, fun l hl h1 h2 h3 => ?_⟩
    obtain ⟨-, h4⟩ := (hgK z _ hzL h2).2.1 h3
    refine h1.not_ge ?_
    rw [Prod.norm_def]
    exact max_le (h4.resolve_left hzG) (by simp)

end Set
