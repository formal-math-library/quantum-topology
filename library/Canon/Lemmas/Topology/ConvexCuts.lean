/-
Hyperplane sections cut convex bodies.
-/
import Canon.Lemmas.Topology.BallCuts
import Canon.Lemmas.Topology.BallGluing
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Hyperplane sections cut convex bodies

A hyperplane which passes through the interior of a convex body cuts it into two balls with a
connected remainder of the boundary, and the body can be squeezed onto either side along the rays
from an interior point, fixing a given compact subset of that side off the hyperplane.

## Main results

* `BallCut.exists_squeeze`: the squeeze.
* `BallCut.isGoodCut_hyperplane`: a hyperplane section is a squeezable cut.
-/

open Set Metric Topology

namespace BallCut

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Set V} {f : V →ᵃ[ℝ] ℝ}

omit [FiniteDimensional ℝ V] in
/-- An affine function along a line through a point. -/
theorem affine_apply_add (f : V →ᵃ[ℝ] ℝ) (p u : V) : f (p + u) = f p + f.linear u := by
  have := f.map_vadd p u
  rw [vadd_eq_add, vadd_eq_add, add_comm u p] at this
  linarith

omit [FiniteDimensional ℝ V] in
/-- A convex body near an interior point, in the coordinates centred at it. -/
theorem exists_gauge_data (hK : Convex ℝ K) (hKc : IsCompact K) {p : V} (hp : p ∈ interior K) :
    ∃ γ : V → ℝ, Continuous γ ∧ (∀ u, u ≠ 0 → 0 < γ u) ∧ γ 0 = 0 ∧
      (∀ t : ℝ, 0 ≤ t → ∀ u, γ (t • u) = t * γ u) ∧ (∀ u, p + u ∈ K ↔ γ u ≤ 1) ∧
      ∀ u, p + u ∈ frontier K ↔ γ u = 1 := by
  set h : V ≃ₜ V := Homeomorph.addLeft p
  set K' : Set V := h ⁻¹' K with hK'
  have hconv : Convex ℝ K' := hK.translate_preimage_right p
  have hnhds : K' ∈ 𝓝 (0 : V) := h.continuous.continuousAt.preimage_mem_nhds <| by
    simpa [h] using mem_interior_iff_mem_nhds.1 hp
  have hclosed : IsClosed K' := hKc.isClosed.preimage h.continuous
  have hb : Bornology.IsVonNBounded ℝ K' :=
    NormedSpace.isVonNBounded_of_isBounded _ (h.isCompact_preimage.2 hKc).isBounded
  refine ⟨gauge K', continuous_gauge hconv hnhds, fun u hu => ?_, gauge_zero,
    fun t ht u => gauge_smul_of_nonneg ht u, fun u => ?_, fun u => ?_⟩
  · exact (gauge_pos (absorbent_nhds_zero hnhds) hb).2 hu
  · rw [gauge_le_one_iff_mem_closure hconv hnhds, hclosed.closure_eq]
    rfl
  · rw [gauge_eq_one_iff_mem_frontier hconv hnhds, hK', ← h.preimage_frontier]
    rfl

/-- Interior points of both signs, and on the hyperplane. -/
theorem exists_interior_signs (hK : Convex ℝ K) (hi : (interior K).Nonempty)
    (hn : ∃ x ∈ K, f x < 0) (hp : ∃ x ∈ K, 0 < f x) :
    (∃ x ∈ interior K, f x < 0) ∧ (∃ x ∈ interior K, 0 < f x) ∧ ∃ x ∈ interior K, f x = 0 := by
  have hf : Continuous f := f.continuous_of_finiteDimensional
  have hdense : ∀ {O : Set V}, IsOpen O → (K ∩ O).Nonempty → ∃ x ∈ interior K, x ∈ O := by
    rintro O hO ⟨x, hx, hxO⟩
    obtain ⟨y, hy⟩ := mem_closure_iff.1
      ((hK.closure_interior_eq_closure_of_nonempty_interior hi).symm ▸ subset_closure hx) O hO hxO
    exact ⟨y, hy.2, hy.1⟩
  obtain ⟨a, ha, han⟩ := hdense (isOpen_lt hf continuous_const) hn
  obtain ⟨b, hb, hbp⟩ := hdense (isOpen_lt continuous_const hf) hp
  exact ⟨⟨a, ha, han⟩, ⟨b, hb, hbp⟩,
    hK.interior.isPreconnected.intermediate_value₂ ha hb hf.continuousOn continuousOn_const
      (le_of_lt han) (le_of_lt hbp) |>.imp fun _ h => h⟩

/-- The interior of a side of a hyperplane. -/
theorem interior_inter_halfspace (hn : ∃ x, f x < 0) :
    interior (K ∩ {x | 0 ≤ f x}) = interior K ∩ {x | 0 < f x} := by
  have hf : Continuous f := f.continuous_of_finiteDimensional
  refine Subset.antisymm (fun x hx => ?_)
    (interior_maximal (inter_subset_inter interior_subset fun _ h => le_of_lt (mem_ofPred.1 h))
      (isOpen_interior.inter (isOpen_lt continuous_const hf)))
  refine ⟨interior_mono inter_subset_left hx, ?_⟩
  obtain ⟨q, hq⟩ := hn
  have h0 : 0 ≤ f x := (interior_subset hx).2
  refine h0.lt_of_ne fun h => ?_
  -- moving towards the negative point leaves the side
  have hc : Continuous fun t : ℝ => x + t • (q - x) := by fun_prop
  have hev := hc.continuousAt.preimage_mem_nhds (x := (0 : ℝ)) (t := K ∩ {x | 0 ≤ f x})
    (by simpa using mem_interior_iff_mem_nhds.1 hx)
  obtain ⟨t, ht, htpos⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) hev) self_mem_nhdsWithin)
  have hv : f (x + t • (q - x)) = t * f q := by
    rw [affine_apply_add, map_smul, smul_eq_mul, ← h, zero_add]
    have := affine_apply_add f x (q - x)
    rw [add_sub_cancel, ← h, zero_add] at this
    rw [this]
  have h1 : 0 ≤ f (x + t • (q - x)) := ht.2
  rw [hv] at h1
  exact absurd h1 (not_le.2 (mul_neg_of_pos_of_neg htpos hq))

/-- **The squeeze.**  A convex body is squeezed onto a side of a hyperplane along the rays from a
point, fixing a given compact subset of that side. -/
theorem exists_squeeze (hK : Convex ℝ K) (hKc : IsCompact K) (hi : (interior K).Nonempty)
    (hn : ∃ x ∈ K, f x < 0) (hp : ∃ x ∈ K, 0 < f x) {C : Set V} (hC : IsCompact C)
    (hCK : C ⊆ K) (hCf : ∀ x ∈ C, 0 < f x) :
    ∃ s : K ≃ₜ ↥(K ∩ {x | 0 ≤ f x}), (∀ x : K, (x : V) ∈ C → (s x : V) = x) ∧
      ∀ x : K, (s x : V) ∈ frontier (K ∩ {x | 0 ≤ f x}) ↔ (x : V) ∈ frontier K := by
  have hf : Continuous f := f.continuous_of_finiteDimensional
  obtain ⟨-, ⟨p, hpi, hfp⟩, -⟩ := exists_interior_signs hK hi hn hp
  obtain ⟨e, he, hep, hCe⟩ : ∃ e, 0 < e ∧ e < f p ∧ ∀ x ∈ C, e ≤ f x := by
    rcases C.eq_empty_or_nonempty with rfl | hne
    · exact ⟨f p / 2, by linarith, by linarith, by simp⟩
    · obtain ⟨x, hx, hmin⟩ := hC.exists_isMinOn hne hf.continuousOn
      exact ⟨min (f x) (f p / 2), lt_min (hCf x hx) (by linarith),
        (min_le_right _ _).trans_lt (by linarith), fun y hy => (min_le_left _ _).trans (hmin hy)⟩
  obtain ⟨γ, hγc, hγpos, hγ0, hγs, hγK, hγF⟩ := exists_gauge_data hK hKc hpi
  set R : ℝ := f p / (f p - e) with hR
  have hR1 : 1 < R := by rw [hR, lt_div_iff₀ (by linarith)]; linarith
  -- the gauge of the half space
  let α : V → ℝ := fun u => max 0 (-(f.linear u) / f p)
  have hαc : Continuous α := continuous_const.max
    ((f.linear.continuous_of_finiteDimensional.neg).div_const _)
  have hα0 : ∀ u, 0 ≤ α u := fun u => le_max_left _ _
  have hαs : ∀ t : ℝ, 0 ≤ t → ∀ u, α (t • u) = t * α u := fun t ht u => by
    simp only [α, map_smul, smul_eq_mul]
    rw [show -(t * f.linear u) / f p = t * (-(f.linear u) / f p) by ring,
      mul_max_of_nonneg _ _ ht, mul_zero]
  have hαf : ∀ u, 0 ≤ f (p + u) ↔ α u ≤ 1 := fun u => by
    rw [affine_apply_add]
    simp only [α, max_le_iff, zero_le_one, true_and, div_le_one hfp]
    constructor <;> intro h <;> linarith
  have hαe : ∀ u, e ≤ f (p + u) → R * α u ≤ 1 := fun u h => by
    rw [affine_apply_add] at h
    simp only [α, mul_max_of_nonneg _ _ (zero_le_one.trans hR1.le), mul_zero, max_le_iff,
      zero_le_one, true_and]
    rw [hR, div_mul_div_comm, mul_comm (f p - e), mul_div_mul_left _ _ hfp.ne',
      div_le_one (by linarith)]
    linarith
  -- the rate and the factor
  let c : V → ℝ := fun u => R * max 0 (α u - γ u) / max (R * α u - γ u) ((R - 1) * γ u)
  let gε : V → ℝ := fun u => max (γ u) (R * α u)
  let ρ : V → ℝ := fun u => 1 - c u * max 0 (1 - (gε u)⁻¹)
  have hden : ∀ u ≠ 0, 0 < max (R * α u - γ u) ((R - 1) * γ u) := fun u hu =>
    lt_max_of_lt_right (mul_pos (by linarith) (hγpos u hu))
  have hgpos : ∀ u ≠ 0, 0 < gε u := fun u hu => lt_max_of_lt_left (hγpos u hu)
  have hc0 : ∀ u ≠ 0, 0 ≤ c u := fun u hu =>
    div_nonneg (mul_nonneg (by linarith) (le_max_left _ _)) (hden u hu).le
  have hc1 : ∀ u ≠ 0, c u < 1 := fun u hu => by
    rw [div_lt_one (hden u hu)]
    rcases le_or_gt (α u) (γ u) with h | h
    · rw [max_eq_left (by linarith), mul_zero]
      exact hden u hu
    · rw [max_eq_right (by linarith)]
      refine lt_max_of_lt_left ?_
      have := mul_lt_mul_of_pos_right hR1 (hγpos u hu)
      linarith
  have hcs : ∀ t : ℝ, 0 < t → ∀ u, c (t • u) = c u := fun t ht u => by
    simp only [c, hαs t ht.le, hγs t ht.le]
    rw [show t * α u - t * γ u = t * (α u - γ u) by ring,
      show R * (t * α u) - t * γ u = t * (R * α u - γ u) by ring,
      show (R - 1) * (t * γ u) = t * ((R - 1) * γ u) by ring,
      show (max 0 (t * (α u - γ u))) = t * max 0 (α u - γ u) by
        rw [mul_max_of_nonneg _ _ ht.le, mul_zero],
      ← mul_max_of_nonneg _ _ ht.le, mul_left_comm, mul_div_mul_left _ _ ht.ne']
  have hρ1 : ∀ u, γ u ≤ 1 → R * α u ≤ 1 → ρ u = 1 := fun u h1 h2 => by
    rcases eq_or_ne u 0 with rfl | hu
    · simp [ρ, c, α, hγ0]
    · simp only [ρ]
      rw [max_eq_left (sub_nonpos.2 ((one_le_inv₀ (hgpos u hu)).2 (max_le h1 h2))), mul_zero,
        sub_zero]
  have hρpos : ∀ u, 0 < ρ u := fun u => by
    rcases eq_or_ne u 0 with rfl | hu
    · simp [ρ, c, α, hγ0]
    · have h1 : max 0 (1 - (gε u)⁻¹) ≤ 1 :=
        max_le zero_le_one (by linarith [inv_pos.2 (hgpos u hu)])
      have := mul_le_of_le_one_right (hc0 u hu) h1
      simp only [ρ]
      linarith [hc1 u hu]
  have hρc : Continuous ρ := by
    refine continuous_iff_continuousAt.2 fun u => ?_
    rcases eq_or_ne u 0 with rfl | hu
    · have hev : ∀ᶠ v in 𝓝 (0 : V), γ v < 1 ∧ R * α v < 1 :=
        (hγc.continuousAt.eventually_lt continuousAt_const (by simp [hγ0])).and
          ((hαc.const_mul R).continuousAt.eventually_lt continuousAt_const (by simp [α]))
      refine (continuousAt_const (y := (1 : ℝ))).congr (hev.mono fun v hv => ?_)
      exact (hρ1 v hv.1.le hv.2.le).symm
    · have hg : ContinuousAt (fun v => max 0 (1 - (gε v)⁻¹)) u :=
        continuousAt_const.max (continuousAt_const.sub
          ((hγc.max (hαc.const_mul R)).continuousAt.inv₀ (hgpos u hu).ne'))
      refine continuousAt_const.sub (ContinuousAt.mul ?_ hg)
      exact ((continuous_const.mul (continuous_const.max (hαc.sub hγc))).continuousAt).div
        (((hαc.const_mul R).sub hγc).max (hγc.const_mul (R - 1))).continuousAt (hden u hu).ne'
  -- along a ray the squeeze increases strictly
  have hmono : ∀ u ≠ 0, StrictMonoOn (fun t : ℝ => t * ρ (t • u)) (Ici 0) := by
    intro u hu
    have hform : ∀ t : ℝ, 0 < t → t * ρ (t • u) = t - c u * max 0 (t - (gε u)⁻¹) := by
      intro t ht
      simp only [ρ, hcs t ht, gε, hγs t ht.le, hαs t ht.le]
      rw [mul_left_comm R t, ← mul_max_of_nonneg _ _ ht.le, mul_inv, mul_sub, mul_one,
        mul_left_comm t (c u), mul_max_of_nonneg _ _ ht.le, mul_zero, mul_sub, mul_one,
        mul_inv_cancel_left₀ ht.ne']
    intro s hs t ht hst
    have ht' : 0 < t := (mem_Ici.1 hs).trans_lt hst
    rcases (mem_Ici.1 hs).eq_or_lt with rfl | hs'
    · simpa using mul_pos ht' (hρpos _)
    · show s * ρ (s • u) < t * ρ (t • u)
      rw [hform s hs', hform t ht']
      have h1 : max 0 (t - (gε u)⁻¹) - max 0 (s - (gε u)⁻¹) ≤ t - s := by
        rw [sub_le_iff_le_add]
        exact max_le (by linarith [le_max_left 0 (s - (gε u)⁻¹)])
          (by linarith [le_max_right 0 (s - (gε u)⁻¹)])
      nlinarith [mul_le_mul_of_nonneg_left h1 (hc0 u hu), mul_pos (sub_pos.2 (hc1 u hu))
        (sub_pos.2 hst)]
  -- the squeeze takes the boundary of the body to the boundary of the side
  have htop : ∀ u, γ u = 1 → max (γ (ρ u • u)) (α (ρ u • u)) = 1 := by
    intro u h1
    have hu : u ≠ 0 := by rintro rfl; simp [hγ0] at h1
    rw [hγs _ (hρpos u).le, hαs _ (hρpos u).le, ← mul_max_of_nonneg _ _ (hρpos u).le, h1]
    simp only [ρ, c, gε, h1]
    rcases le_or_gt (α u) 1 with h | h
    · rw [max_eq_left (by linarith : α u - 1 ≤ 0), max_eq_left h]
      simp
    · have hR' : 1 < R * α u := one_lt_mul hR1.le h
      rw [max_eq_right (by linarith : (0 : ℝ) ≤ α u - 1), max_eq_right h.le,
        max_eq_right hR'.le, max_eq_right (sub_nonneg.2 (inv_le_one_of_one_le₀ hR'.le)),
        max_eq_left (by nlinarith : (R - 1) * 1 ≤ R * α u - 1)]
      have : R * α u - 1 ≠ 0 := by linarith
      field_simp
      ring
  -- the side, in the coordinates at the point
  have hside : ∀ u, p + u ∈ K ∩ {x | 0 ≤ f x} ↔ max (γ u) (α u) ≤ 1 := fun u => by
    rw [max_le_iff, ← hγK, ← hαf]
    rfl
  have hsideF : ∀ u, p + u ∈ frontier (K ∩ {x | 0 ≤ f x}) ↔ max (γ u) (α u) = 1 := fun u => by
    rw [(hKc.isClosed.inter (isClosed_le continuous_const hf)).frontier_eq,
      interior_inter_halfspace (hn.imp fun x h => h.2), mem_sdiff, hside]
    have hγF' := hγF u
    rw [hKc.isClosed.frontier_eq, mem_sdiff, hγK] at hγF'
    have hα' : 0 < f (p + u) ↔ α u < 1 := by
      rw [affine_apply_add]
      simp only [α, max_lt_iff, zero_lt_one, true_and, div_lt_one hfp]
      constructor <;> intro h <;> linarith
    constructor
    · rintro ⟨h1, h2⟩
      refine h1.antisymm (not_lt.1 fun h => h2 ⟨?_, hα'.2 (max_lt_iff.1 h).2⟩)
      by_contra hni
      exact (max_lt_iff.1 h).1.ne (hγF'.1 ⟨(max_le_iff.1 h1).1, hni⟩)
    · intro h
      refine ⟨h.le, fun hin => ?_⟩
      have hγ' : γ u < 1 := (max_le_iff.1 h.le).1.lt_of_ne fun he => (hγF'.2 he).2 hin.1
      exact (max_lt hγ' (hα'.1 hin.2)).ne h
  -- monotonicity bounds the image
  have hscale : ∀ t : ℝ, 0 ≤ t → ∀ u, max (γ (t • u)) (α (t • u)) = t * max (γ u) (α u) :=
    fun t ht u => by rw [hγs t ht, hαs t ht, ← mul_max_of_nonneg _ _ ht]
  have htopu : ∀ u ≠ 0, (γ u)⁻¹ * ρ ((γ u)⁻¹ • u) * max (γ u) (α u) = 1 := fun u hu => by
    have h := htop ((γ u)⁻¹ • u)
      (by rw [hγs _ (inv_pos.2 (hγpos u hu)).le, inv_mul_cancel₀ (hγpos u hu).ne'])
    rwa [smul_smul, hscale _ (mul_nonneg (hρpos _).le (inv_pos.2 (hγpos u hu)).le), mul_comm
      (ρ _)] at h
  have hbound : ∀ u, γ u ≤ 1 → max (γ (ρ u • u)) (α (ρ u • u)) ≤ 1 ∧
      (max (γ (ρ u • u)) (α (ρ u • u)) = 1 ↔ γ u = 1) := by
    intro u h1
    rcases eq_or_ne u 0 with rfl | hu
    · simp [hγ0, α]
    have hg := hγpos u hu
    have hM : 0 < max (γ u) (α u) := lt_max_of_lt_left hg
    rw [hscale _ (hρpos u).le]
    rcases h1.eq_or_lt with h | h
    · have h' := htopu u hu
      rw [h, inv_one, one_smul, one_mul] at h'
      rw [h]
      exact ⟨h'.le, iff_of_true h' rfl⟩
    · have hlt : (1 : ℝ) < (γ u)⁻¹ := (one_lt_inv₀ hg).2 h
      have hm := hmono u hu (mem_Ici.2 zero_le_one) (mem_Ici.2 (inv_pos.2 hg).le) hlt
      simp only [one_smul, one_mul] at hm
      have hlt' : ρ u * max (γ u) (α u) < 1 :=
        htopu u hu ▸ mul_lt_mul_of_pos_right hm hM
      exact ⟨hlt'.le, iff_of_false hlt'.ne h.ne⟩
  -- the squeeze
  let S₀ : K → ↥(K ∩ {x | 0 ≤ f x}) := fun x => ⟨p + ρ ((x : V) - p) • ((x : V) - p),
    (hside _).2 (hbound _ ((hγK _).1 (by rw [add_sub_cancel]; exact x.2))).1⟩
  have hS₀c : Continuous S₀ := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_const.add ((hρc.comp (by fun_prop)).smul (by fun_prop))
  have hS₀b : Function.Bijective S₀ := by
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · have h : ρ ((x : V) - p) • ((x : V) - p) = ρ ((y : V) - p) • ((y : V) - p) :=
        add_left_cancel (a := p) (congrArg Subtype.val hxy :)
      rcases eq_or_ne ((x : V) - p) 0 with hx | hx
      · rw [hx, smul_zero, eq_comm, smul_eq_zero, or_iff_right (hρpos _).ne'] at h
        exact Subtype.ext (sub_left_injective (hx.trans h.symm))
      · set t := ρ ((x : V) - p) / ρ ((y : V) - p) with ht
        have hyx : (y : V) - p = t • ((x : V) - p) := by
          rw [ht, div_eq_inv_mul, ← smul_smul, h, smul_smul, inv_mul_cancel₀ (hρpos _).ne',
            one_smul]
        rw [hyx, smul_smul] at h
        have h' := smul_left_injective ℝ hx h
        have ht1 : t = 1 := (hmono _ hx).injOn (mem_Ici.2 (div_pos (hρpos _) (hρpos _)).le)
          (mem_Ici.2 zero_le_one) (by simp only [one_smul, one_mul]; rw [mul_comm]; exact h'.symm)
        rw [ht1, one_smul] at hyx
        exact Subtype.ext (sub_left_injective hyx.symm)
    · have hy' : max (γ ((y : V) - p)) (α ((y : V) - p)) ≤ 1 :=
        (hside _).1 (by rw [add_sub_cancel]; exact y.2)
      set v := (y : V) - p with hv
      rcases eq_or_ne v 0 with h0 | h0
      · exact ⟨⟨p, interior_subset hpi⟩, Subtype.ext (by simpa [S₀] using (sub_eq_zero.1 h0).symm)⟩
      have hg := hγpos v h0
      have htv : 1 ≤ (γ v)⁻¹ * ρ ((γ v)⁻¹ • v) := by
        refine le_of_mul_le_mul_right ?_ (hg.trans_le (le_max_left _ (α v)))
        rw [one_mul, htopu v h0]
        exact hy'
      obtain ⟨t, ht, htv'⟩ : ∃ t ∈ Icc 0 (γ v)⁻¹, t * ρ (t • v) = 1 :=
        intermediate_value_Icc (inv_pos.2 hg).le
          (continuous_id.mul (hρc.comp (by fun_prop))).continuousOn
          (show (1 : ℝ) ∈ Icc (id (0 : ℝ) * ρ ((0 : ℝ) • v)) _ from ⟨by simp, htv⟩)
      refine ⟨⟨p + t • v, (hγK _).2 ?_⟩, Subtype.ext ?_⟩
      · rw [hγs t ht.1]
        calc t * γ v ≤ (γ v)⁻¹ * γ v := mul_le_mul_of_nonneg_right ht.2 hg.le
          _ = 1 := inv_mul_cancel₀ hg.ne'
      · simp only [S₀, add_sub_cancel_left, smul_smul, mul_comm _ t, htv', one_smul]
        rw [hv, add_sub_cancel]
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  refine ⟨hS₀c.homeoOfEquivCompactToT2 (f := Equiv.ofBijective S₀ hS₀b), fun x hx => ?_,
    fun x => ?_⟩
  · show p + ρ ((x : V) - p) • ((x : V) - p) = x
    rw [hρ1 _ ((hγK _).1 (by rw [add_sub_cancel]; exact x.2))
      (hαe _ (by rw [add_sub_cancel]; exact hCe _ hx)), one_smul, add_sub_cancel]
  · show p + ρ ((x : V) - p) • ((x : V) - p) ∈ _ ↔ _
    rw [hsideF, (hbound _ ((hγK _).1 (by rw [add_sub_cancel]; exact x.2))).2, ← hγF,
      add_sub_cancel]

section Pairs

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A convex body, as a subset of a larger one, is a ball. -/
theorem isBallPair_convex (hE : Module.finrank ℝ E = Module.finrank ℝ V) {A : Set V}
    (hA : Convex ℝ A) (hAc : IsCompact A) (hAi : (interior A).Nonempty) (hAK : A ⊆ K) {T : Set V}
    (hT : ∀ x ∈ A, x ∈ T ↔ x ∈ frontier A) :
    IsBallPair E ((↑) ⁻¹' A : Set K) ((↑) ⁻¹' T) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨e, he⟩ := Convex.exists_homeomorph_of_finrank_eq hE.symm hA hAc hAi
    (convex_closedBall (0 : E) 1) (isCompact_closedBall 0 1)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self one_pos)⟩
  let j : ((↑) ⁻¹' A : Set K) ≃ₜ A :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun y => ⟨⟨y.1, hAK y.2⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨j.trans e, fun x => ?_⟩
  rw [mem_preimage, hT _ x.2, show (x.1.1 : V) = (j x : V) from rfl, he,
    frontier_closedBall _ one_ne_zero, mem_sphere_zero_iff_norm]
  rfl

/-- The part of the boundary strictly on one side of a hyperplane is connected. -/
theorem isConnected_frontier_inter (hK : Convex ℝ K) (hKc : IsCompact K)
    (hi : (interior K).Nonempty) (hn : ∃ x ∈ K, f x < 0) (hp : ∃ x ∈ K, 0 < f x) :
    IsConnected (frontier K ∩ {x | 0 < f x}) := by
  obtain ⟨⟨p, hpi, hfp⟩, -, -⟩ := exists_interior_signs hK hi hn hp
  obtain ⟨γ, hγc, hγpos, -, hγs, hγK, hγF⟩ := exists_gauge_data hK hKc hpi
  have hne : ∀ {x}, 0 < f x → x - p ≠ 0 := fun {x} hx h => by
    rw [sub_eq_zero] at h
    exact lt_asymm hfp (h ▸ hx)
  have himg : frontier K ∩ {x | 0 < f x} =
      (fun x => p + (γ (x - p))⁻¹ • (x - p)) '' (K ∩ {x | 0 < f x}) := by
    refine Subset.antisymm (fun x hx => ⟨x, ⟨hKc.isClosed.frontier_subset hx.1, hx.2⟩, ?_⟩) ?_
    · show p + (γ (x - p))⁻¹ • (x - p) = x
      rw [(hγF _).1 (by rw [add_sub_cancel]; exact hx.1), inv_one, one_smul, add_sub_cancel]
    · rintro _ ⟨x, ⟨hxK, hx⟩, rfl⟩
      have hg := hγpos _ (hne hx)
      refine ⟨(hγF _).2 (by rw [hγs _ (inv_pos.2 hg).le, inv_mul_cancel₀ hg.ne']), ?_⟩
      have h1 : 1 ≤ (γ (x - p))⁻¹ :=
        (one_le_inv₀ hg).2 ((hγK _).1 (by rw [add_sub_cancel]; exact hxK))
      have h2 : f x = f p + f.linear (x - p) := by rw [← affine_apply_add, add_sub_cancel]
      show 0 < f (p + (γ (x - p))⁻¹ • (x - p))
      rw [affine_apply_add, map_smul, smul_eq_mul]
      have hx' : 0 < f x := hx
      nlinarith
  rw [himg]
  refine IsConnected.image ?_ _ ?_
  · obtain ⟨x, hx, hxf⟩ := hp
    exact (hK.inter ((convex_Ioi (0 : ℝ)).affine_preimage f)).isConnected ⟨x, hx, hxf⟩
  · have hsub : Continuous fun x : V => x - p := by fun_prop
    exact continuousOn_const.add (((hγc.comp hsub).continuousOn
      |>.inv₀ fun x hx => (hγpos _ (hne hx.2)).ne').smul (by fun_prop))

/-- One side of a hyperplane section of a convex body. -/
theorem hyperplane_side (hE : Module.finrank ℝ E = Module.finrank ℝ V) (hK : Convex ℝ K)
    (hKc : IsCompact K) (hi : (interior K).Nonempty) (hn : ∃ x ∈ K, f x < 0)
    (hp : ∃ x ∈ K, 0 < f x) {S D A : Set K} (hS : S = (↑) ⁻¹' frontier K)
    (hD : D = {x : K | f x = 0}) (hA : A = {x : K | 0 ≤ f x}) :
    IsBallPair E A (S ∪ D) ∧ IsConnected ((A \ D) ∩ S) ∧ IsSqueezable S D A := by
  have hf : Continuous f := f.continuous_of_finiteDimensional
  set A₀ : Set V := K ∩ {x | 0 ≤ f x}
  have hA₀ : A = (↑) ⁻¹' A₀ := by
    rw [hA]
    ext x
    simp [A₀]
  have hfr : ∀ x ∈ A₀, x ∈ frontier K ∪ {x | f x = 0} ↔ x ∈ frontier A₀ := by
    intro x hx
    rw [(hKc.isClosed.inter (isClosed_le continuous_const hf)).frontier_eq,
      interior_inter_halfspace (hn.imp fun x h => h.2), hKc.isClosed.frontier_eq]
    have h0 : 0 ≤ f x := hx.2
    simp only [mem_union, mem_sdiff, mem_inter_iff, hx.1, true_and, mem_ofPred_eq, not_and,
      not_lt, h0]
    constructor
    · rintro (h | h) hxi
      exacts [absurd hxi h, h.le]
    · intro h
      by_cases hxi : x ∈ interior K
      exacts [Or.inr (le_antisymm (h hxi) h0), Or.inl hxi]
  have hSD : S ∪ D = (↑) ⁻¹' (frontier K ∪ {x | f x = 0}) := by rw [hS, hD]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hA₀, hSD]
    obtain ⟨-, ⟨q, hq, hfq⟩, -⟩ := exists_interior_signs hK hi hn hp
    refine isBallPair_convex hE (hK.inter ((convex_Ici (0 : ℝ)).affine_preimage f))
      (hKc.inter_right (isClosed_le continuous_const hf)) ?_ inter_subset_left hfr
    show (interior (K ∩ {x | 0 ≤ f x})).Nonempty
    rw [interior_inter_halfspace (hn.imp fun x h => h.2)]
    exact ⟨q, hq, hfq⟩
  · have h : (Subtype.val : K → V) '' ((A \ D) ∩ S) = frontier K ∩ {x | 0 < f x} := by
      subst hS hD hA
      ext x
      simp only [mem_image, mem_inter_iff, mem_sdiff, mem_ofPred_eq, mem_preimage]
      constructor
      · rintro ⟨z, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
        exact ⟨h3, h1.lt_of_ne (Ne.symm h2)⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨x, hKc.isClosed.frontier_subset h1⟩, ⟨⟨h2.le, h2.ne'⟩, h1⟩, rfl⟩
    have hc := isConnected_frontier_inter hK hKc hi hn hp
    rw [← h] at hc
    exact ⟨image_nonempty.1 hc.nonempty,
      IsInducing.subtypeVal.isPreconnected_image.1 hc.isPreconnected⟩
  · intro C hC hCA
    obtain ⟨s, hsC, hsF⟩ := exists_squeeze hK hKc hi hn hp (hC.image continuous_subtype_val)
      (by rintro _ ⟨x, -, rfl⟩; exact x.2) (by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨h1, h2⟩ := hCA hx
        rw [hA] at h1
        rw [hD] at h2
        exact lt_of_le_of_ne h1 (Ne.symm h2))
    let j : ↥A₀ ≃ₜ A :=
      { toFun := fun y => ⟨⟨y.1, y.2.1⟩, hA₀.symm.subset y.2⟩
        invFun := fun x => ⟨x.1.1, hA₀.subset x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine ⟨s.trans j, fun x hx => Subtype.ext (hsC x (mem_image_of_mem _ hx)), fun x => ?_⟩
    rw [hSD, mem_preimage, hS, mem_preimage]
    exact (hfr _ (s x).2).trans (hsF x)

/-- A section of a convex body by a hyperplane through its interior is a disc. -/
theorem isBallPair_section (hF : Module.finrank ℝ F + 1 = Module.finrank ℝ V)
    (hK : Convex ℝ K) (hKc : IsCompact K) (hi : (interior K).Nonempty)
    (hn : ∃ x ∈ K, f x < 0) (hp : ∃ x ∈ K, 0 < f x) :
    IsBallPair F {x : K | f x = 0} ((↑) ⁻¹' frontier K) := by
  have : ProperSpace F := FiniteDimensional.proper_real F
  obtain ⟨⟨a, -, hfa⟩, -, ⟨m, hm, hfm⟩⟩ := exists_interior_signs hK hi hn hp
  set W := LinearMap.ker f.linear with hW
  have hval : ∀ w : W, f (m + w) = 0 := fun w => by
    rw [affine_apply_add, hfm, zero_add]
    exact w.2
  have hfin : Module.finrank ℝ W = Module.finrank ℝ F := by
    have hsurj : Function.Surjective f.linear := by
      refine LinearMap.surjective_of_ne_zero fun h => ?_
      have := affine_apply_add f m (a - m)
      rw [add_sub_cancel, h, hfm, LinearMap.zero_apply, zero_add] at this
      exact hfa.ne this
    have := f.linear.finrank_range_add_finrank_ker
    have hk : Module.finrank ℝ W = Module.finrank ℝ (LinearMap.ker f.linear) := rfl
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self] at this
    omega
  set P : Set W := (fun w => m + (w : V)) ⁻¹' K with hP
  have hPc : IsCompact P := by
    have : IsClosedEmbedding fun w : W => m + (w : V) :=
      (Homeomorph.addLeft m).isClosedEmbedding.comp
        W.closed_of_finiteDimensional.isClosedEmbedding_subtypeVal
    exact this.isCompact_preimage hKc
  have hPconv : Convex ℝ P := (hK.translate_preimage_right m).linear_preimage W.subtype
  have hPi : ∀ w : W, w ∈ interior P ↔ m + (w : V) ∈ interior K := by
    intro w
    refine ⟨fun hw => ?_, fun hw => preimage_interior_subset_interior_preimage
      (by fun_prop : Continuous fun w : W => m + (w : V)) hw⟩
    have hev : ∀ᶠ t in 𝓝[>] (1 : ℝ), t • w ∈ interior P :=
      nhdsWithin_le_nhds <|
        ((by fun_prop : Continuous fun t : ℝ => t • w).continuousAt.preimage_mem_nhds
        (by rw [one_smul]; exact isOpen_interior.mem_nhds hw))
    obtain ⟨t, ht, ht1⟩ := (hev.and self_mem_nhdsWithin).exists
    refine hK.openSegment_interior_self_subset_interior hm
      (show m + ((t • w : W) : V) ∈ K from interior_subset (s := P) ht) ?_
    rw [openSegment_eq_image']
    refine ⟨t⁻¹, ⟨by have : (1 : ℝ) < t := ht1; positivity, inv_lt_one_of_one_lt₀ ht1⟩, ?_⟩
    simp only [Submodule.coe_smul, add_sub_cancel_left, smul_smul]
    rw [inv_mul_cancel₀ (by linarith [show (1 : ℝ) < t from ht1]), one_smul]
  obtain ⟨e, he⟩ := Convex.exists_homeomorph_of_finrank_eq hfin hPconv hPc
    ⟨0, (hPi 0).2 (by simpa using hm)⟩ (convex_closedBall (0 : F) 1) (isCompact_closedBall 0 1)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self one_pos)⟩
  have hker : ∀ x : {x : K | f x = 0}, (x.1.1 : V) - m ∈ W := fun x => by
    have := affine_apply_add f m (x.1.1 - m)
    rw [add_sub_cancel, hfm, zero_add] at this
    exact LinearMap.mem_ker.2 (this.symm.trans x.2)
  let j : {x : K | f x = 0} ≃ₜ P :=
    { toFun := fun x => ⟨⟨x.1.1 - m, hker x⟩, show m + (x.1.1 - m) ∈ K by
        rw [add_sub_cancel]; exact x.1.2⟩
      invFun := fun w => ⟨⟨m + (w.1 : V), w.2⟩, hval w.1⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (by simp))
      right_inv := fun w => Subtype.ext (Subtype.ext (by simp)) }
  refine ⟨j.trans e, fun x => ?_⟩
  rw [Homeomorph.trans_apply, ← mem_sphere_zero_iff_norm, ← frontier_closedBall (0 : F) one_ne_zero,
    ← he, hKc.isClosed.frontier_eq, hPc.isClosed.frontier_eq, mem_preimage, mem_sdiff, mem_sdiff,
    hPi]
  have : m + ((j x).1 : V) = x.1.1 := add_sub_cancel m x.1.1
  rw [this]
  exact and_congr_left fun _ => iff_of_true x.1.2 (j x).2

/-- **A hyperplane section of a convex body is a squeezable cut.** -/
theorem isGoodCut_hyperplane (hE : Module.finrank ℝ E = Module.finrank ℝ V)
    (hF : Module.finrank ℝ F + 1 = Module.finrank ℝ V) (hK : Convex ℝ K) (hKc : IsCompact K)
    (hi : (interior K).Nonempty) (hn : ∃ x ∈ K, f x < 0) (hp : ∃ x ∈ K, 0 < f x) :
    IsGoodCut E F ((↑) ⁻¹' frontier K) {x : K | f x = 0} := by
  obtain ⟨h1, h2, h3⟩ := hyperplane_side (S := (↑) ⁻¹' frontier K) hE hK hKc hi hn hp rfl rfl rfl
  obtain ⟨k1, k2, k3⟩ := hyperplane_side (f := -f) (S := (↑) ⁻¹' frontier K)
    (D := {x : K | f x = 0}) (A := {x : K | f x ≤ 0}) hE hK hKc hi (hp.imp fun x h => ⟨h.1, by
      simpa using h.2⟩) (hn.imp fun x h => ⟨h.1, by simpa using h.2⟩) rfl (by simp) (by simp)
  exact ⟨_, _, ⟨eq_univ_of_forall fun x => le_total 0 (f x),
    Set.ext fun x => ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩, h1, k1,
    isBallPair_section hF hK hKc hi hn hp, h2, k2⟩,
    h3, k3⟩

end Pairs

end BallCut
