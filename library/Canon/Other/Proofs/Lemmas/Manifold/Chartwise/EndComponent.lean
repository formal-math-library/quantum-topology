import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.EndSlab
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Deletion
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# One component of the zeros separates the ends

For a clopen part of the zeros of an end level, the map to the circle which turns once across the
slab over that part lifts to the line, since it is trivial on a far level. When the lift takes
different values at the two ends it gives an end level with zeros in that part, and this happens
for one of any two complementary parts. So an end level with the smallest surface measure has
connected zeros.

## Main results

* `Canon.IsEndLevel.exists_endLift`: the lift;
* `Canon.IsEndLevel.exists_lt_of_not_isConnected`: a smaller end level unless the zeros are
  connected.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff Real unitInterval

namespace Canon

/-- Two real functions with the same image on the circle differ by a constant near a point where
both are continuous. -/
theorem eventuallyEq_add_of_exp_eq {X : Type*} [TopologicalSpace X] {L g : X → ℝ} {z : X}
    (hL : ContinuousAt L z) (hg : ContinuousAt g z)
    (h : ∀ᶠ y in 𝓝 z, Circle.exp (L y) = Circle.exp (g y)) :
    L =ᶠ[𝓝 z] fun y => g y + (L z - g z) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h.self_of_nhds
  filter_upwards [h, (hL.sub hg).eventually (Metric.ball_mem_nhds _ Real.pi_pos)] with y hy hd
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 hy
  rw [Real.dist_eq, abs_lt, Pi.sub_apply, Pi.sub_apply, hk, hm] at hd
  have hlt : |((k - m : ℤ) : ℝ) * (2 * π)| < π := by
    rw [abs_lt]
    push_cast
    constructor <;> linarith [hd.1, hd.2]
  have h0 : k - m = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |((k - m : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hne
    rw [abs_mul, abs_of_pos Real.two_pi_pos] at hlt
    nlinarith [Real.pi_pos]
  rw [hk, hm, sub_eq_zero.1 h0]
  ring

/-- A continuous real function on a preconnected set whose image on the circle is one point is
constant. -/
theorem eq_of_isPreconnected_of_exp_eq {X : Type*} [TopologicalSpace X] {L : X → ℝ} {P : Set X}
    (hP : IsPreconnected P) (hL : ContinuousOn L P) {u : Circle}
    (hu : ∀ x ∈ P, Circle.exp (L x) = u) {x y : X} (hx : x ∈ P) (hy : y ∈ P) : L x = L y := by
  by_contra hne
  wlog hlt : L x < L y generalizing x y
  · exact this hy hx (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 ((hu y hy).trans (hu x hx).symm)
  have hk1 : (1 : ℝ) ≤ k := by
    have : (0 : ℝ) < k := by nlinarith [Real.two_pi_pos]
    exact_mod_cast Int.add_one_le_iff.2 (Int.cast_pos.1 this)
  obtain ⟨z, hz, hz'⟩ := hP.intermediate_value hx hy hL
    (show L x + π ∈ Icc (L x) (L y) from ⟨by linarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hu z hz).trans (hu x hx).symm)
  have h2 : ((2 * m : ℤ) : ℝ) = 1 := by
    push_cast
    nlinarith [Real.pi_pos]
  exact absurd (show 2 * m = 1 from by exact_mod_cast h2) (by omega)

variable {Sig : Type*} [TopologicalSpace Sig] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {e : Sig × ℝ → N} {H : N → ℝ} {ε : ℝ}
  {c : endZeros e H × Ioo (-1 : ℝ) 1 → N} {ψ : ℝ → ℝ}

/-- The closed middle half of the slab over a part of the zeros. -/
def slabMiddle (c : endZeros e H × Ioo (-1 : ℝ) 1 → N) (A : Set (endZeros e H)) : Set N :=
  c '' A ×ˢ (Subtype.val ⁻¹' Icc (-(1 / 2)) (1 / 2))

omit [TopologicalSpace Sig] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- The middle of the slab lies in the slab over that part. -/
theorem slabMiddle_subset {A : Set (endZeros e H)} : slabMiddle c A ⊆ c '' A ×ˢ univ :=
  image_mono (prod_mono subset_rfl (subset_univ _))

variable [CompactSpace Sig]

/-- The middle of the slab over a closed part of the zeros is compact. -/
theorem IsEndLevel.isCompact_slabMiddle [T2Space N] (he : IsOpenEmbedding e) (h : IsEndLevel e H)
    (hc : Continuous c) {A : Set (endZeros e H)} (hA : IsClosed A) :
    IsCompact (slabMiddle c A) := by
  have : CompactSpace (endZeros e H) := isCompact_iff_compactSpace.1 (h.isCompact_endZeros he)
  refine (hA.isCompact.prod ?_).image hc
  rw [IsInducing.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
    inter_eq_right.2 (Icc_subset_Ioo (by norm_num) (by norm_num))]
  exact isCompact_Icc

section Lift

variable [T2Space N] [ConnectedSpace Sig] (he : IsOpenEmbedding e) (h : IsEndLevel e H)
  (hε : ε ≠ 0) (hc : IsOpenEmbedding c) (hcW : range c ⊆ range e)
  (hcH : ∀ s t, H (c (s, t)) = ε * t)
  (hψ : ContDiff ℝ ∞ ψ) (hψp : ∀ u, 1 ≤ u → ψ u = 1) (hψn : ∀ u, u ≤ -1 → ψ u = -1)

include he h hε hc hcW hcH hψ hψp hψn in
/-- The map to the circle which turns once across the slab over a clopen part of the zeros lifts
to a smooth function on the image, constant near the two ends. -/
theorem IsEndLevel.exists_endLift {A : Set (endZeros e H)} (hA : IsClopen A) :
    ∃ (L : N → ℝ) (R a b : ℝ), ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ L (range e) ∧
      (∀ s ∈ A, ∀ t : Ioo (-1 : ℝ) 1,
        Circle.exp (L (c (s, t))) = Circle.exp (π * (ψ (2 * t) + 1))) ∧
      (∀ z ∈ range e, z ∉ slabMiddle c A → Circle.exp (L z) = 1) ∧
      ∀ x t, (t ≤ -R → L (e (x, t)) = a) ∧ (R ≤ t → L (e (x, t)) = b) := by
  classical
  set g : N → ℝ := fun z => π * (ψ (2 * (H z / ε)) + 1)
  have hgc : ∀ s t, g (c (s, t)) = π * (ψ (2 * (t : ℝ)) + 1) := fun s t => by
    change π * (ψ (2 * (H (c (s, t)) / ε)) + 1) = _
    rw [hcH, mul_div_cancel_left₀ _ hε]
  have hgs : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ g (range e) :=
    (contDiff_const.mul ((hψ.comp (contDiff_const.mul (contDiff_id.div_const ε))).add
      contDiff_const)).contMDiff.comp_contMDiffOn h.smooth
  set P := c '' A ×ˢ univ
  have hPo : IsOpen P := hc.isOpenMap _ (hA.2.prod isOpen_univ)
  set T := slabMiddle c A
  have hT : IsCompact T := h.isCompact_slabMiddle he hc.continuous hA.1
  have hTP : T ⊆ P := slabMiddle_subset
  have hone : ∀ z ∈ P, z ∉ T → Circle.exp (g z) = 1 := by
    rintro _ ⟨⟨s, t⟩, ⟨hs, -⟩, rfl⟩ hn
    have ht : (t : ℝ) ∉ Icc (-(1 / 2)) (1 / 2) := fun ht => hn ⟨_, ⟨hs, ht⟩, rfl⟩
    rw [hgc]
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · rw [hψn _ (by linarith)]
      simp
    · rw [hψp _ (by linarith), show π * (1 + 1) = 2 * π by ring]
      exact Circle.exp_two_pi
  let θ : N → Circle := fun z => if z ∈ P then Circle.exp (g z) else 1
  have hθT : ∀ z ∉ T, θ z = 1 := fun z hz => by
    simp only [θ]
    split_ifs with hP
    · exact hone z hP hz
    · rfl
  have hev : ∀ z ∈ range e, ∃ u : N → ℝ, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ u z ∧
      ∀ᶠ y in 𝓝 z, θ y = Circle.exp (u y) := fun z hz => by
    by_cases hP : z ∈ P
    · exact ⟨g, hgs.contMDiffAt (he.isOpen_range.mem_nhds hz),
        eventually_of_mem (hPo.mem_nhds hP) fun y hy => if_pos hy⟩
    · exact ⟨0, contMDiffAt_const, eventually_of_mem
        (hT.isClosed.isOpen_compl.mem_nhds fun hzT => hP (hTP hzT))
        fun y hy => by simp [hθT y hy]⟩
  obtain ⟨R, hR0, hR⟩ := exists_subset_endBand he hT
    (hTP.trans ((image_subset_range _ _).trans hcW))
  have hfar : ∀ x t, R ≤ |t| → θ (e (x, t)) = 1 := fun x t ht => hθT _ fun hm => by
    obtain ⟨p, ⟨-, hp⟩, hpe⟩ := hR hm
    rw [he.injective hpe] at hp
    exact ((abs_lt.2 hp).trans_le ht).false
  -- the lift
  have hθc : Continuous fun p : Sig × ℝ => θ (e p) := continuous_iff_continuousAt.2 fun p => by
    obtain ⟨u, hu, heq⟩ := hev (e p) (mem_range_self p)
    have hc' : ContinuousAt (fun y => θ y) (e p) :=
      (Circle.exp.continuous.continuousAt.comp hu.continuousAt).congr
        (heq.mono fun y hy => hy.symm)
    exact hc'.comp he.continuous.continuousAt
  let F : C(I × (Sig × ℝ), Circle) :=
    ⟨fun q => θ (e (q.2.1, (1 - (q.1 : ℝ)) * R + (q.1 : ℝ) * q.2.2)),
      hθc.comp (f := fun q : I × (Sig × ℝ) => (q.2.1, (1 - (q.1 : ℝ)) * R + (q.1 : ℝ) * q.2.2))
        (by fun_prop)⟩
  have hF0 : ∀ p, F (0, p) = Circle.exp ((ContinuousMap.const (Sig × ℝ) (0 : ℝ)) p) := fun p => by
    simp [F, hfar _ _ (le_abs_self R)]
  set Λ := Circle.isCoveringMap_exp.liftHomotopy F (ContinuousMap.const _ 0) hF0
  have hΛ : ∀ p, Circle.exp (Λ (1, p)) = θ (e p) := fun p => by
    have := congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts F _ hF0) (1, p)
    rw [show Λ (1, p) = _ from rfl]
    refine this.trans ?_
    simp [F]
  set L : N → ℝ := Function.extend e (fun p => Λ (1, p)) 0
  have hLe : ∀ p, L (e p) = Λ (1, p) := fun p => he.injective.extend_apply _ _ p
  have hLθ : ∀ z ∈ range e, Circle.exp (L z) = θ z := by
    rintro _ ⟨p, rfl⟩
    rw [hLe, hΛ]
  have hLc : ∀ z ∈ range e, ContinuousAt L z := by
    rintro _ ⟨p, rfl⟩
    rw [← he.continuousAt_iff]
    exact (Λ.continuous.comp (Continuous.prodMk continuous_const continuous_id)).continuousAt.congr
      (Eventually.of_forall fun q => (hLe q).symm)
  have hconst : ∀ (S : Set ℝ), IsPreconnected S → (∀ t ∈ S, R ≤ |t|) →
      ∀ x y : Sig, ∀ t ∈ S, ∀ u ∈ S, L (e (x, t)) = L (e (y, u)) := fun S hS hSR x y t ht u hu =>
    eq_of_isPreconnected_of_exp_eq (L := L ∘ e) (u := 1) (P := univ ×ˢ S)
      (isPreconnected_univ.prod hS)
      (fun p _ => ((hLc _ (mem_range_self p)).comp he.continuous.continuousAt).continuousWithinAt)
      (fun p hp => by
        rw [Function.comp_apply, hLθ _ (mem_range_self p), hfar p.1 p.2 (hSR _ hp.2)])
      (x := (x, t)) (y := (y, u)) ⟨trivial, ht⟩ ⟨trivial, hu⟩
  obtain ⟨x₀⟩ := (inferInstance : Nonempty Sig)
  refine ⟨L, R, L (e (x₀, -R)), L (e (x₀, R)), fun z hz => ?_, fun s hs t => ?_,
    fun z hz hzT => (hLθ z hz).trans (hθT z hzT), fun x t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · obtain ⟨u, hu, heq⟩ := hev z hz
    have he' : ∀ᶠ y in 𝓝 z, Circle.exp (L y) = Circle.exp (u y) := by
      filter_upwards [heq, he.isOpen_range.mem_nhds hz] with y hy hy'
      rw [hLθ y hy', hy]
    exact ((hu.add (contMDiffAt_const (c := L z - u z))).congr_of_eventuallyEq
      (eventuallyEq_add_of_exp_eq (hLc z hz) hu.continuousAt he')).contMDiffWithinAt
  · rw [hLθ _ (hcW (mem_range_self _)), ← hgc s]
    exact if_pos ⟨_, ⟨hs, mem_univ t⟩, rfl⟩
  · exact hconst (Iic (-R)) isPreconnected_Iic
      (fun t ht => le_trans (by linarith [show t ≤ -R from ht]) (neg_le_abs t)) x x₀ t ht (-R)
      (mem_Iic.2 (le_refl _))
  · exact hconst (Ici R) isPreconnected_Ici (fun t ht => le_trans ht (le_abs_self t)) x x₀ t ht R
      (mem_Ici.2 (le_refl _))

include he h hε hc hcW hcH in
/-- A lift with different values at the two ends, less a constant, is an end level with zeros in
its part of the zeros, and clopen there. -/
theorem IsEndLevel.exists_of_jump (hψid : ∀ u, |u| ≤ 1 / 2 → ψ u = u) (hψb : ∀ u, |ψ u| ≤ 1)
    (hψ0 : ∀ u, ψ u = 0 ↔ u = 0) (hc0 : ∀ s, c (s, ⟨0, by simp⟩) = s) {A : Set (endZeros e H)}
    (hA : IsClopen A) {L : N → ℝ} {R a b : ℝ}
    (hL : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ L (range e))
    (hLA : ∀ s ∈ A, ∀ t : Ioo (-1 : ℝ) 1,
      Circle.exp (L (c (s, t))) = Circle.exp (π * (ψ (2 * t) + 1)))
    (hLo : ∀ z ∈ range e, z ∉ slabMiddle c A → Circle.exp (L z) = 1)
    (hLe : ∀ x t, (t ≤ -R → L (e (x, t)) = a) ∧ (R ≤ t → L (e (x, t)) = b)) (hab : a ≠ b) :
    ∃ H', IsEndLevel e H' ∧ endZeros e H' ⊆ Subtype.val '' A ∧
      IsClopen (Subtype.val ⁻¹' endZeros e H' : Set (endZeros e H)) := by
  obtain ⟨R₀, hR₀0, hR₀⟩ := exists_subset_endBand he (h.isCompact_slabMiddle he hc.continuous hA.1)
    (slabMiddle_subset.trans ((image_subset_range _ _).trans hcW))
  have hexp : ∀ x t, R₀ ≤ |t| → Circle.exp (L (e (x, t))) = 1 := fun x t ht =>
    hLo _ (mem_range_self _) fun hm => by
      obtain ⟨p, ⟨-, hp⟩, hpe⟩ := hR₀ hm
      rw [he.injective hpe] at hp
      exact ((abs_lt.2 hp).trans_le ht).false
  obtain ⟨x₀⟩ := (inferInstance : Nonempty Sig)
  obtain ⟨d, hd⟩ : ∃ d : ℤ, b = a + d * (2 * π) := by
    refine Circle.exp_eq_exp.1 ?_
    have h1 := hexp x₀ (max R R₀) (le_trans (le_max_right _ _) (le_abs_self _))
    have h2 := hexp x₀ (min (-R) (-R₀))
      (le_trans (le_neg.2 (min_le_right (-R) (-R₀))) (neg_le_abs _))
    rw [(hLe x₀ _).2 (le_max_left _ _)] at h1
    rw [(hLe x₀ _).1 (min_le_left _ _)] at h2
    rw [h1, h2]
  have hexpa : Circle.exp a = 1 := by
    rw [← (hLe x₀ (min (-R) (-R₀))).1 (min_le_left _ _)]
    exact hexp _ _ (le_trans (le_neg.2 (min_le_right (-R) (-R₀))) (neg_le_abs _))
  obtain ⟨k, β, hk, hβ, hka, hkb⟩ : ∃ k β : ℝ, k ≠ 0 ∧ Circle.exp β = Circle.exp π ∧
      k * (a - β) < 0 ∧ 0 < k * (b - β) := by
    rcases lt_trichotomy d 0 with hd0 | hd0 | hd0
    · have : (d : ℝ) ≤ -1 := by exact_mod_cast (show d ≤ -1 by omega)
      refine ⟨-1, a - π, by norm_num, ?_, by linarith [Real.pi_pos],
        by nlinarith [Real.pi_pos]⟩
      rw [show a - π = a + π + (-1 : ℤ) * (2 * π) by push_cast; ring,
        Circle.exp_eq_exp.2 ⟨-1, rfl⟩, Circle.exp_add, hexpa, one_mul]
    · exact absurd (by simp [hd, hd0]) hab
    · have : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
      refine ⟨1, a + π, one_ne_zero, ?_, by linarith [Real.pi_pos],
        by nlinarith [Real.pi_pos]⟩
      rw [Circle.exp_add, hexpa, one_mul]
  have hzero : ∀ z ∈ range e, L z = β → ∃ s ∈ A, (s : N) = z := by
    intro z hz hzβ
    by_cases hm : z ∈ slabMiddle c A
    · obtain ⟨⟨s, t⟩, ⟨hs, -⟩, rfl⟩ := hm
      refine ⟨s, hs, ?_⟩
      have he1 := (hLA s hs t).symm.trans ((congrArg Circle.exp hzβ).trans hβ)
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he1
      have h2 : ψ (2 * t) = ((2 * m : ℤ) : ℝ) := by
        push_cast
        nlinarith [Real.pi_pos]
      have hm0 : 2 * m = 0 := by
        have hle : |((2 * m : ℤ) : ℝ)| ≤ 1 := h2 ▸ hψb _
        rw [← Int.cast_abs] at hle
        obtain ⟨h3, h4⟩ := abs_le.1 (show |2 * m| ≤ 1 by exact_mod_cast hle)
        omega
      rw [hm0, Int.cast_zero, hψ0, mul_eq_zero, or_iff_right two_ne_zero] at h2
      rw [show t = ⟨0, by simp⟩ from Subtype.ext h2, hc0]
    · exfalso
      have := (hLo z hz hm).symm.trans ((congrArg Circle.exp hzβ).trans hβ)
      obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 this.symm
      have h2 : ((2 * m : ℤ) : ℝ) = 1 := by
        push_cast
        nlinarith [Real.pi_pos]
      exact absurd (show 2 * m = 1 by exact_mod_cast h2) (by omega)
  have hnear : ∀ s ∈ A, L =ᶠ[𝓝 (s : N)] fun y => 2 * π / ε * H y + (L s) := by
    intro s hs
    have hpre : c '' (A ×ˢ {t : Ioo (-1 : ℝ) 1 | |(t : ℝ)| < 1 / 4}) ∈ 𝓝 (s : N) :=
      (hc.isOpenMap _ (hA.2.prod (isOpen_lt (by fun_prop) continuous_const))).mem_nhds
        ⟨(s, ⟨0, by simp⟩), ⟨hs, by simp⟩, hc0 s⟩
    have hsW : (s : N) ∈ range e := s.2.1
    have hev : ∀ᶠ y in 𝓝 (s : N),
        Circle.exp (L y) = Circle.exp (2 * π / ε * H y + π) := by
      filter_upwards [hpre] with y hy
      obtain ⟨⟨r, t⟩, ⟨hr, ht⟩, rfl⟩ := hy
      rw [hLA r hr t, hcH, hψid _ (by
        rw [abs_mul, abs_two]
        linarith [show |(t : ℝ)| < 1 / 4 from ht])]
      congr 1
      field_simp
    have := eventuallyEq_add_of_exp_eq (hL.continuousOn.continuousAt (he.isOpen_range.mem_nhds hsW))
      ((continuousAt_const.mul (h.smooth.continuousOn.continuousAt
        (he.isOpen_range.mem_nhds hsW))).add continuousAt_const) hev
    refine this.trans (Eventually.of_forall fun y => ?_)
    simp [s.2.2]
  refine ⟨fun z => k * (L z - β),
    ⟨contMDiffOn_const.mul (hL.sub contMDiffOn_const), ?_, R, ?_⟩, ?_, ?_, ?_⟩
  · intro z hz hz0
    obtain ⟨s, hs, rfl⟩ := hzero z hz (sub_eq_zero.1 ((mul_eq_zero.1 hz0).resolve_left hk))
    have hev : (fun z => k * (L z - β)) =ᶠ[𝓝 (s : N)] fun y => k * (2 * π / ε) • H y := by
      filter_upwards [hnear s hs] with y hy
      rw [hy, show L s = β from sub_eq_zero.1 ((mul_eq_zero.1 hz0).resolve_left hk), smul_eq_mul]
      ring
    rw [hev.mfderiv_eq]
    have hd' : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) H (s : N) :=
      (h.smooth.contMDiffAt (he.isOpen_range.mem_nhds hz)).mdifferentiableAt (by simp)
    rw [show (fun y => k * (2 * π / ε) • H y) = (k * (2 * π / ε)) • H by
      ext y; simp [mul_assoc], const_smul_mfderiv hd']
    exact smul_ne_zero (mul_ne_zero hk (div_ne_zero Real.two_pi_pos.ne' hε))
      (h.regular _ hz s.2.2)
  · exact fun x t => ⟨fun ht => by rw [(hLe x t).1 ht]; exact hka,
      fun ht => by rw [(hLe x t).2 ht]; exact hkb⟩
  · rintro z ⟨hz, hz0⟩
    exact hzero z hz (sub_eq_zero.1 ((mul_eq_zero.1 hz0).resolve_left hk))
  · have hcont : Continuous fun s : endZeros e H => L s :=
      hL.continuousOn.comp_continuous continuous_subtype_val fun s => s.2.1
    have hset : (Subtype.val ⁻¹' endZeros e (fun z => k * (L z - β)) : Set (endZeros e H)) =
        {s : endZeros e H | L s = β} := by
      ext s
      refine ⟨fun hs => sub_eq_zero.1 ((mul_eq_zero.1 hs.2).resolve_left hk),
        fun hs => ⟨s.2.1, ?_⟩⟩
      simp [show L (s : N) = β from hs]
    rw [hset]
    exact isClosed_eq hcont continuous_const
  · refine isOpen_iff_mem_nhds.2 fun s hs => ?_
    have hsA : s ∈ A := by
      obtain ⟨r, hr, hrs⟩ := hzero s s.2.1 (sub_eq_zero.1 ((mul_eq_zero.1 hs.2).resolve_left hk))
      exact Subtype.ext hrs ▸ hr
    filter_upwards [continuous_subtype_val.continuousAt.eventually (hnear s hsA)] with r hr
    refine ⟨r.2.1, ?_⟩
    simp [hr, r.2.2, show L (s : N) = β from sub_eq_zero.1 ((mul_eq_zero.1 hs.2).resolve_left hk)]

end Lift

variable [ConnectedSpace Sig] [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N]

/-- An end level with zeros that are not connected can be replaced by one of smaller measure,
whose zeros are some of the components. -/
theorem IsEndLevel.exists_lt_of_not_isConnected (he : IsOpenEmbedding e) (h : IsEndLevel e H)
    (hS : ¬ IsConnected (endZeros e H)) :
    ∃ H', IsEndLevel e H' ∧ surfaceMeasure (endZeros e H') < surfaceMeasure (endZeros e H) := by
  classical
  obtain ⟨R₁, hR₁⟩ := h.ends
  have hne : (endZeros e H).Nonempty := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty Sig)
    obtain ⟨p, -, hp⟩ := (isPreconnected_univ (α := Sig × ℝ)).intermediate_value
      (mem_univ (x₀, -|R₁|)) (mem_univ (x₀, |R₁|)) (f := fun p => H (e p))
      (h.smooth.continuousOn.comp_continuous he.continuous fun p => mem_range_self p).continuousOn
      ⟨((hR₁ x₀ _).1 (neg_le_neg (le_abs_self R₁))).le, ((hR₁ x₀ _).2 (le_abs_self R₁)).le⟩
    exact ⟨e p, mem_range_self p, hp⟩
  obtain ⟨ε, c, hε, hc, hcW, hcH, hc0⟩ := h.exists_slab he
  obtain ⟨ψ, hψ, hψid, hψp, hψn, hψb, -, hψ0⟩ := exists_signProfile
  obtain ⟨A, hA, hA0, hA1⟩ : ∃ A : Set (endZeros e H), IsClopen A ∧ A ≠ ∅ ∧ A ≠ univ := by
    by_contra! hall
    exact hS ⟨hne, isPreconnected_iff_preconnectedSpace.2 (preconnectedSpace_iff_clopen.2
      fun A hA => A.eq_empty_or_nonempty.imp id (hall A hA))⟩
  obtain ⟨LA, RA, aA, bA, hLA, hLA1, hLA0, hLAe⟩ :=
    h.exists_endLift he hε.ne' hc hcW hcH hψ hψp hψn hA
  obtain ⟨LB, RB, aB, bB, hLB, hLB1, hLB0, hLBe⟩ :=
    h.exists_endLift he hε.ne' hc hcW hcH hψ hψp hψn hA.compl
  -- their sum differs by a constant from the lift across the whole slab
  set Φ : N → ℝ := fun z =>
    if z ∈ range c then π * (ψ (2 * (H z / ε)) + 1) else if 0 < H z then 2 * π else 0
  have hΦc : ∀ s t, Φ (c (s, t)) = π * (ψ (2 * (t : ℝ)) + 1) := fun s t => by
    simp only [Φ, if_pos (mem_range_self (f := c) (s, t)), hcH, mul_div_cancel_left₀ _ hε.ne']
  have hout : ∀ z ∈ range e, z ∉ slabMiddle c univ → Φ z = if 0 < H z then 2 * π else 0 := by
    intro z hz hm
    by_cases hzc : z ∈ range c
    · obtain ⟨⟨s, t⟩, rfl⟩ := hzc
      have ht : (t : ℝ) ∉ Icc (-(1 / 2)) (1 / 2) := fun ht => hm ⟨(s, t), ⟨mem_univ s, ht⟩, rfl⟩
      rw [hΦc, hcH]
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with ht | ht
      · rw [hψn _ (by linarith), if_neg (not_lt.2 (by nlinarith))]
        ring
      · rw [hψp _ (by linarith), if_pos (by nlinarith)]
        ring
    · exact if_neg hzc
  have hKm := h.isCompact_slabMiddle he hc.continuous isClosed_univ
  have hnz : ∀ z ∈ range e, z ∉ slabMiddle c univ → H z ≠ 0 := fun z hz hm h0 =>
    hm ⟨(⟨z, hz, h0⟩, ⟨0, by simp⟩), ⟨mem_univ _, by norm_num⟩, hc0 _⟩
  have hΦcont : ContinuousOn Φ (range e) := fun z hz => ContinuousAt.continuousWithinAt <| by
    have hHc : ContinuousAt H z := h.smooth.continuousOn.continuousAt (he.isOpen_range.mem_nhds hz)
    by_cases hzc : z ∈ range c
    · exact (continuousAt_const.mul ((hψ.continuous.continuousAt.comp
        (continuousAt_const.mul (hHc.div_const ε))).add continuousAt_const)).congr
        (eventually_of_mem (hc.isOpen_range.mem_nhds hzc) fun y hy => (if_pos hy).symm)
    · have hm : z ∉ slabMiddle c univ := fun hm => hzc (image_subset_range _ _ hm)
      refine (continuousAt_const (y := if 0 < H z then 2 * π else 0)).congr ?_
      have hsg : ∀ᶠ y in 𝓝 z, (0 < H y ↔ 0 < H z) := by
        rcases (hnz z hz hm).lt_or_gt with h' | h'
        · filter_upwards [hHc.eventually (gt_mem_nhds h')] with y hy
          exact iff_of_false hy.le.not_gt h'.le.not_gt
        · filter_upwards [hHc.eventually (lt_mem_nhds h')] with y hy
          exact iff_of_true hy h'
      filter_upwards [hsg, he.isOpen_range.mem_nhds hz,
        hKm.isClosed.isOpen_compl.mem_nhds hm] with y hy hy' hy''
      rw [hout y hy' hy'']
      simp only [hy]
  have hsum : ∀ z ∈ range e, Circle.exp (LA z + LB z - Φ z) = 1 := by
    intro z hz
    rw [Circle.exp_sub, Circle.exp_add, div_eq_one]
    by_cases hzc : z ∈ range c
    · obtain ⟨⟨s, t⟩, rfl⟩ := hzc
      rw [hΦc]
      by_cases hs : s ∈ A
      · rw [hLA1 s hs t, hLB0 _ hz fun ⟨p, hp, hpe⟩ => ?_, mul_one]
        rw [hc.injective hpe] at hp
        exact hp.1 hs
      · rw [hLB1 s hs t, hLA0 _ hz fun ⟨p, hp, hpe⟩ => ?_, one_mul]
        rw [hc.injective hpe] at hp
        exact hs hp.1
    · rw [hLA0 z hz fun hm => hzc (image_subset_range _ _ hm),
        hLB0 z hz fun hm => hzc (image_subset_range _ _ hm),
        show Φ z = _ from if_neg hzc]
      split_ifs
      · simp [Circle.exp_two_pi]
      · simp
  obtain ⟨R₀, hR₀0, hR₀⟩ := exists_subset_endBand he hKm
    ((image_subset_range _ _).trans hcW)
  set R := max (max |RA| |RB|) (max |R₁| R₀)
  obtain ⟨x₀⟩ := (inferInstance : Nonempty Sig)
  have hkey := eq_of_isPreconnected_of_exp_eq (L := fun z => LA z + LB z - Φ z) (u := 1)
    (isConnected_range he.continuous).isPreconnected
    ((hLA.continuousOn.add hLB.continuousOn).sub hΦcont) hsum
    (mem_range_self (x₀, -R)) (mem_range_self (x₀, R))
  have hRA : RA ≤ R ∧ RB ≤ R ∧ R₁ ≤ R ∧ R₀ ≤ R := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [R, le_abs_self]
  have hΦe : ∀ t, R₀ ≤ |t| → Φ (e (x₀, t)) = if 0 < H (e (x₀, t)) then 2 * π else 0 := fun t ht =>
    hout _ (mem_range_self _) fun hm => by
      obtain ⟨p, ⟨-, hp⟩, hpe⟩ := hR₀ hm
      rw [he.injective hpe] at hp
      exact ((abs_lt.2 hp).trans_le ht).false
  have hRabs : R₀ ≤ |R| := hRA.2.2.2.trans (le_abs_self R)
  simp only [(hLAe x₀ (-R)).1 (neg_le_neg hRA.1), (hLBe x₀ (-R)).1 (neg_le_neg hRA.2.1),
    (hLAe x₀ R).2 hRA.1, (hLBe x₀ R).2 hRA.2.1, hΦe (-R) (hRabs.trans_eq (abs_neg R).symm),
    hΦe R hRabs,
    if_neg (not_lt.2 ((hR₁ x₀ (-R)).1 (neg_le_neg hRA.2.2.1)).le),
    if_pos ((hR₁ x₀ R).2 hRA.2.2.1)] at hkey
  obtain ⟨H', hH', hsub, hclo⟩ : ∃ H', IsEndLevel e H' ∧
      (∃ B : Set (endZeros e H), B ≠ univ ∧ endZeros e H' ⊆ Subtype.val '' B) ∧
      IsClopen (Subtype.val ⁻¹' endZeros e H' : Set (endZeros e H)) := by
    by_cases hab : aA = bA
    · obtain ⟨H', h1, h2, h3⟩ := h.exists_of_jump he hε.ne' hc hcW hcH hψid hψb hψ0 hc0 hA.compl
        hLB hLB1 hLB0 hLBe fun hb => by linarith [Real.pi_pos]
      exact ⟨H', h1, ⟨Aᶜ, fun hu => hA0 (compl_univ_iff.1 hu), h2⟩, h3⟩
    · obtain ⟨H', h1, h2, h3⟩ := h.exists_of_jump he hε.ne' hc hcW hcH hψid hψb hψ0 hc0 hA
        hLA hLA1 hLA0 hLAe hab
      exact ⟨H', h1, ⟨A, hA1, h2⟩, h3⟩
  obtain ⟨B, hB, hB'⟩ := hsub
  refine ⟨H', hH', ?_⟩
  set A' : Set (endZeros e H) := Subtype.val ⁻¹' endZeros e H'
  have hne' : A' ≠ univ := fun hu => hB (eq_univ_of_forall fun s => by
    obtain ⟨r, hr, hrs⟩ := hB' (hu ▸ mem_univ s : s ∈ A')
    exact Subtype.ext hrs ▸ hr)
  have : CompactSpace (endZeros e H) := isCompact_iff_compactSpace.1 (h.isCompact_endZeros he)
  obtain ⟨hw, hn⟩ := surfaceWeight_le_and_natCard_lt_of_isClopen
    (h.isTopologicalManifoldWithBoundary_endZeros he) hclo hne'
  let φ : A' ≃ₜ endZeros e H' := (IsEmbedding.subtypeVal.homeomorphImage A').trans
    (Homeomorph.setCongr (by
      rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left]
      exact hB'.trans (Subtype.coe_image_subset _ _)))
  rw [surfaceWeight_congr φ] at hw
  rw [natCard_connectedComponents_congr φ] at hn
  rw [surfaceMeasure, surfaceMeasure, Prod.Lex.toLex_lt_toLex]
  exact hw.lt_or_eq.imp id fun h => ⟨h, hn⟩

end Canon
