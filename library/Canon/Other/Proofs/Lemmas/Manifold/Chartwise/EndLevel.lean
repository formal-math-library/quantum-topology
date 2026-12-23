import Canon.Other.Proofs.Lemmas.Analysis.MorseSard
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.TietzeExtension

/-!
# Levels separating the ends of an open product

An open embedding of the product of a compact space with the line into a smooth 3-manifold has,
on its image, a smooth function with regular zeros which is negative towards one end and positive
towards the other: a regular level of a smooth approximation of the height.

## Main results

* `Canon.IsEndLevel`: such functions.
* `Canon.IsEndSurface`: those whose zeros are a surface with the fundamental group of the product.
* `Canon.exists_isEndLevel`: they exist.
-/

noncomputable section

open Set Filter MeasureTheory Topology
open scoped Manifold ContDiff

namespace Canon

/-- A smooth function of a real variable that is the identity near zero, is `-1` and `1` outside
the unit interval, is bounded by one in absolute value and has the sign of the variable. -/
theorem exists_signProfile :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ u, |u| ≤ 1 / 2 → σ u = u) ∧ (∀ u, 1 ≤ u → σ u = 1) ∧
      (∀ u, u ≤ -1 → σ u = -1) ∧ (∀ u, |σ u| ≤ 1) ∧ (∀ u, 0 < σ u ↔ 0 < u) ∧
      ∀ u, σ u = 0 ↔ u = 0 := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let sgn : ℝ → ℝ := fun u => 2 * Real.smoothTransition (2 * u + 1 / 2) - 1
  have hsgn : ContDiff ℝ ∞ sgn :=
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).add contDiff_const))).sub contDiff_const
  have hp : ∀ u, 1 / 4 ≤ u → sgn u = 1 := fun u hu => by
    simp only [sgn, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 * u + 1 / 2 by linarith)]
    norm_num
  have hn : ∀ u, u ≤ -(1 / 4) → sgn u = -1 := fun u hu => by
    simp only [sgn, Real.smoothTransition.zero_of_nonpos (show 2 * u + 1 / 2 ≤ 0 by linarith)]
    norm_num
  set σ : ℝ → ℝ := fun u => φ u * u + (1 - φ u) * sgn u
  have h1 : ∀ u, |u| ≤ 1 / 2 → σ u = u := fun u hu => by
    have : φ u = 1 := φ.one_of_mem_closedBall (by simpa [φ] using hu)
    simp [σ, this]
  have h0 : ∀ u, 1 ≤ |u| → φ u = 0 := fun u hu => φ.zero_of_le_dist (by simpa [φ] using hu)
  have hbig : ∀ u, 1 / 2 < |u| → (0 < u ∧ 0 < σ u ∧ σ u ≤ 1) ∨
      (u < 0 ∧ σ u < 0 ∧ -1 ≤ σ u) := fun u hu => by
    have hl := φ.nonneg (x := u)
    have hr := φ.le_one (x := u)
    rcases lt_abs.1 hu with h | h
    · refine .inl ⟨by linarith, ?_⟩
      simp only [σ, hp u (by linarith), mul_one]
      rcases le_or_gt u 1 with h' | h'
      · constructor <;> nlinarith
      · rw [h0 u (h'.le.trans (le_abs_self u))]
        norm_num
    · refine .inr ⟨by linarith, ?_⟩
      simp only [σ, hn u (by linarith), mul_neg, mul_one]
      rcases le_or_gt (-1) u with h' | h'
      · constructor <;> nlinarith
      · rw [h0 u (le_trans (by linarith) (neg_le_abs u))]
        norm_num
  refine ⟨σ, (φ.contDiff.mul contDiff_id).add ((contDiff_const.sub φ.contDiff).mul hsgn), h1,
    fun u hu => ?_, fun u hu => ?_, fun u => ?_, fun u => ?_, fun u => ?_⟩
  · simp [σ, h0 u (hu.trans (le_abs_self u)), hp u (by linarith)]
  · simp [σ, h0 u (le_trans (by linarith) (neg_le_abs u)), hn u (by linarith)]
  · rcases le_or_gt |u| (1 / 2) with h | h
    · rw [h1 u h]
      linarith
    · rcases hbig u h with ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩ <;> rw [abs_le] <;>
        constructor <;> linarith
  · rcases le_or_gt |u| (1 / 2) with h | h
    · rw [h1 u h]
    · rcases hbig u h with ⟨h2, h3, -⟩ | ⟨h2, h3, -⟩
      · exact iff_of_true h3 h2
      · exact iff_of_false h3.le.not_gt h2.le.not_gt
  · rcases le_or_gt |u| (1 / 2) with h | h
    · rw [h1 u h]
    · rcases hbig u h with ⟨h2, h3, -⟩ | ⟨h2, h3, -⟩
      · exact iff_of_false h3.ne' h2.ne'
      · exact iff_of_false h3.ne h2.ne

variable {Sig : Type*} {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A smooth function on the image of a product with the line whose differential vanishes at none
of its zeros there and which is negative near one end and positive near the other. -/
structure IsEndLevel (e : Sig × ℝ → N) (H : N → ℝ) : Prop where
  smooth : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H (range e)
  regular : ∀ x ∈ range e, H x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x ≠ 0
  ends : ∃ R : ℝ, ∀ a t, (t ≤ -R → H (e (a, t)) < 0) ∧ (R ≤ t → 0 < H (e (a, t)))

/-- The zeros of a function on the image of a product with the line. -/
def endZeros (e : Sig × ℝ → N) (H : N → ℝ) : Set N :=
  {x ∈ range e | H x = 0}

/-- The product with the line, the other way up. -/
def endReverse (e : Sig × ℝ → N) : Sig × ℝ → N :=
  fun p => e (p.1, -p.2)

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- Reversal does not change the image. -/
theorem range_endReverse (e : Sig × ℝ → N) : range (endReverse e) = range e := by
  ext x
  exact ⟨fun ⟨p, hp⟩ => ⟨_, hp⟩, fun ⟨p, hp⟩ => ⟨(p.1, -p.2), by simp [endReverse, hp]⟩⟩

/-- The negative of an end level is one for the reversed product. -/
theorem IsEndLevel.reverse {e : Sig × ℝ → N} {H : N → ℝ} (h : IsEndLevel e H) :
    IsEndLevel (endReverse e) (-H) := by
  obtain ⟨R, hR⟩ := h.ends
  refine ⟨?_, fun x hx h0 hd => ?_, R, fun a t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · rw [range_endReverse]
    exact contDiff_neg.contMDiff.comp_contMDiffOn h.smooth
  · rw [range_endReverse] at hx
    refine h.regular x hx (neg_eq_zero.1 h0) ?_
    rw [mfderiv_neg] at hd
    exact neg_eq_zero.1 hd
  · simpa [endReverse] using (hR a (-t)).2 (by linarith)
  · simpa [endReverse] using (hR a (-t)).1 (by linarith)

/-- An end level that is `-1` and `1` towards the two ends, with connected zeros and sides, whose
zeros have the fundamental group of the product. -/
structure IsEndSurface (e : Sig × ℝ → N) (H : N → ℝ) : Prop extends IsEndLevel e H where
  eq_sign : ∃ R : ℝ, ∀ a t, (t ≤ -R → H (e (a, t)) = -1) ∧ (R ≤ t → H (e (a, t)) = 1)
  isConnected_zeros : IsConnected (endZeros e H)
  isConnected_neg : IsConnected {x ∈ range e | H x < 0}
  isConnected_pos : IsConnected {x ∈ range e | 0 < H x}
  bijective : ∀ s : endZeros e H, Function.Bijective (FundamentalGroup.map
    (⟨inclusion (fun _ hx => hx.1), continuous_inclusion _⟩ : C(endZeros e H, range e)) s)

variable [TopologicalSpace Sig] [CompactSpace Sig]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- A compact band of a product with the line. -/
theorem isCompact_endBand {e : Sig × ℝ → N} (he : Continuous e) (a b : ℝ) :
    IsCompact (e '' univ ×ˢ Icc a b) :=
  (isCompact_univ.prod isCompact_Icc).image he

omit [CompactSpace Sig] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- A compact subset of the image lies in a band. -/
theorem exists_subset_endBand {e : Sig × ℝ → N} (he : IsOpenEmbedding e) {K : Set N}
    (hK : IsCompact K) (hKe : K ⊆ range e) : ∃ R : ℝ, 0 < R ∧ K ⊆ e '' univ ×ˢ Ioo (-R) R := by
  obtain ⟨C, hC⟩ := ((he.isInducing.isCompact_preimage' hK hKe).image continuous_snd).isBounded
    |>.subset_closedBall 0
  refine ⟨|C| + 1, by positivity, fun x hx => ?_⟩
  obtain ⟨p, rfl⟩ := hKe hx
  have := hC ⟨p, hx, rfl⟩
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
  exact ⟨p, ⟨mem_univ _, abs_lt.1 (by linarith [le_abs_self C])⟩, rfl⟩

omit [CompactSpace Sig] in
/-- An end level changed only on a compact set, keeping its zeros regular, is an end level. -/
theorem IsEndLevel.of_eqOn {e : Sig × ℝ → N} (he : IsOpenEmbedding e) {H H' : N → ℝ}
    (h : IsEndLevel e H) (hs : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H' (range e))
    (hr : ∀ x ∈ range e, H' x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H' x ≠ 0)
    {K : Set N} (hK : IsCompact K) (hKe : K ⊆ range e) (heq : EqOn H' H (range e \ K)) :
    IsEndLevel e H' := by
  obtain ⟨R, hR⟩ := h.ends
  obtain ⟨R', hR'0, hR'⟩ := exists_subset_endBand he hK hKe
  have hout : ∀ a t, R' ≤ |t| → H' (e (a, t)) = H (e (a, t)) := fun a t ht =>
    heq ⟨mem_range_self _, fun hm => by
      obtain ⟨p, ⟨-, hp⟩, hpe⟩ := hR' hm
      rw [he.injective hpe] at hp
      exact ((abs_lt.2 hp).trans_le ht).false⟩
  refine ⟨hs, hr, max R R', fun a t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · rw [hout a t (le_trans (by linarith [le_max_right R R']) (neg_le_abs t))]
    exact (hR a t).1 (by linarith [le_max_left R R'])
  · rw [hout a t (le_trans (by linarith [le_max_right R R']) (le_abs_self t))]
    exact (hR a t).2 (by linarith [le_max_left R R'])

/-- The zeros of an end level form a compact set. -/
theorem IsEndLevel.isCompact_endZeros {e : Sig × ℝ → N} (he : IsOpenEmbedding e) [T2Space N]
    {H : N → ℝ} (h : IsEndLevel e H) : IsCompact (endZeros e H) := by
  obtain ⟨R, hR⟩ := h.ends
  refine (isCompact_endBand he.continuous (-R) R).of_isClosed_subset ?_ ?_
  · have : endZeros e H = e '' univ ×ˢ Icc (-R) R ∩ H ⁻¹' {0} := by
      ext x
      refine ⟨?_, fun hx => ⟨image_subset_range _ _ hx.1, hx.2⟩⟩
      rintro ⟨⟨⟨a, t⟩, rfl⟩, h0⟩
      refine ⟨⟨_, ⟨mem_univ _, ?_, ?_⟩, rfl⟩, h0⟩ <;> refine (le_of_not_gt fun ht => ?_)
      · exact ((hR a t).1 ht.le).ne h0
      · exact ((hR a t).2 ht.le).ne' h0
    rw [this]
    exact (h.smooth.continuousOn.mono (image_subset_range _ _)).preimage_isClosed_of_isClosed
      (isCompact_endBand he.continuous _ _).isClosed isClosed_singleton
  · rintro x ⟨⟨⟨a, t⟩, rfl⟩, h0⟩
    refine ⟨_, ⟨mem_univ _, ?_, ?_⟩, rfl⟩ <;> refine (le_of_not_gt fun ht => ?_)
    · exact ((hR a t).1 ht.le).ne h0
    · exact ((hR a t).2 ht.le).ne' h0

omit [TopologicalSpace Sig] [CompactSpace Sig] in
/-- Almost every value of a smooth function on an open set of a 3-manifold without boundary is
regular. -/
theorem volume_image_critical_manifold_eq_zero [IsManifold (𝓡 3) ∞ N]
    [SecondCountableTopology N] {U : Set N} (hU : IsOpen U) {h : N → ℝ}
    (hh : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ h U) :
    volume (h '' {x ∈ U | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x = 0}) = 0 := by
  refine measure_image_eq_zero_of_locally h fun z hz => ?_
  set c := extChartAt (𝓡 3) z
  refine ⟨c.source, extChartAt_source_mem_nhds z, ?_⟩
  set O := c.target ∩ c.symm ⁻¹' U
  have hO : IsOpen O := (continuousOn_extChartAt_symm z).isOpen_inter_preimage
    (isOpen_extChartAt_target z) hU
  have hg : ContDiffOn ℝ ∞ (h ∘ c.symm) O :=
    (hh.comp ((contMDiffOn_extChartAt_symm (n := ∞) z).mono inter_subset_left)
      fun p hp => hp.2).contDiffOn
  refine measure_mono_null ?_ (volume_image_critical_eq_zero hO hg)
  rintro _ ⟨x, ⟨⟨hxU, hx0⟩, hxs⟩, rfl⟩
  have hxt : c x ∈ c.target := c.map_source hxs
  have hsymm : c.symm (c x) = x := c.left_inv hxs
  refine ⟨c x, ⟨⟨hxt, by rwa [mem_preimage, hsymm]⟩, ?_⟩, congrArg h hsymm⟩
  have hhd : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) h x (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x) :=
    ((hh.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp)).hasMFDerivAt
  have hc : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) c.symm (c x) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) z).contMDiffAt
      ((isOpen_extChartAt_target z).mem_nhds hxt)).mdifferentiableAt (by simp)
  rw [hx0, ← hsymm] at hhd
  have hd := hhd.comp (c x) hc.hasMFDerivAt
  rw [← mfderiv_eq_fderiv, hd.mfderiv]
  ext v
  rfl

/-- An open embedding of a product with the line into a σ-compact 3-manifold has an end level. -/
theorem exists_isEndLevel [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
    {e : Sig × ℝ → N} (he : IsOpenEmbedding e) : ∃ H, IsEndLevel e H := by
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  set K := e '' univ ×ˢ Icc (-3 : ℝ) 3
  have hK : IsClosed K := (isCompact_endBand he.continuous _ _).isClosed
  let g : C(Sig × Icc (-3 : ℝ) 3, N) :=
    ⟨fun p => e (p.1, p.2), he.continuous.comp (by fun_prop)⟩
  have hgemb : IsClosedEmbedding g := g.continuous.isClosedEmbedding fun p q hpq => by
    have h := Prod.ext_iff.1 (he.injective hpq)
    exact Prod.ext h.1 (Subtype.ext h.2)
  obtain ⟨G, hG⟩ := ContinuousMap.exists_extension hgemb
    (⟨fun p => (p.2 : ℝ), by fun_prop⟩ : C(Sig × Icc (-3 : ℝ) 3, ℝ))
  obtain ⟨h, hh, -⟩ := G.continuous.exists_contMDiff_approx (𝓡 3) (⊤ : ℕ∞)
    (continuous_const (y := (1 / 2 : ℝ))) fun _ => by norm_num
  have hclose : ∀ a t, |t| ≤ 3 → |h (e (a, t)) - t| < 1 / 2 := fun a t ht => by
    have hGt : G (g (a, ⟨t, abs_le.1 ht⟩)) = t := by
      simpa using DFunLike.congr_fun hG (a, ⟨t, abs_le.1 ht⟩)
    have := hh (e (a, t))
    rw [Real.dist_eq] at this
    change G (e (a, t)) = t at hGt
    rwa [hGt] at this
  obtain ⟨c, hc, hreg⟩ : ∃ c ∈ Ioo (-1 : ℝ) 1,
      c ∉ h '' {x ∈ (univ : Set N) | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x = 0} := by
    refine not_subset.1 fun hsub => ?_
    have := measure_mono_null hsub
      (volume_image_critical_manifold_eq_zero isOpen_univ h.contMDiff.contMDiffOn)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
    linarith
  obtain ⟨σ, hσ, hσid, hσp, hσn, -, -, hσ0⟩ := exists_signProfile
  classical
  set U := e '' univ ×ˢ Ioo (-3 : ℝ) 3
  have hU : IsOpen U := he.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
  let sg : Sig × ℝ → ℝ := fun p => if 0 < p.2 then 1 else -1
  let H : N → ℝ := fun x => if x ∈ U then σ (h x - c) else Function.extend e sg 0 x
  have hin : ∀ a t, |t| < 3 → e (a, t) ∈ U := fun a t ht => ⟨_, ⟨mem_univ _, abs_lt.1 ht⟩, rfl⟩
  have hout : ∀ a t, 5 / 2 < |t| → H (e (a, t)) = sg (a, t) := fun a t ht => by
    by_cases hm : e (a, t) ∈ U
    · obtain ⟨p, ⟨-, hp⟩, hpe⟩ := id hm
      obtain rfl := he.injective hpe
      have hlt : |t| < 3 := abs_lt.2 hp
      have hcl := abs_lt.1 (hclose a t hlt.le)
      simp only [H, if_pos hm, sg]
      rcases lt_abs.1 ht with h' | h'
      · rw [if_pos (by linarith), hσp _ (by linarith [hc.2])]
      · rw [if_neg (by linarith), hσn _ (by linarith [hc.1])]
    · simp [H, if_neg hm, he.injective.extend_apply]
  have hfar : ∀ a t, 5 / 2 < |t| → H =ᶠ[𝓝 (e (a, t))] fun _ => sg (a, t) := fun a t ht => by
    have hp : {p : Sig × ℝ | 5 / 2 < |p.2| ∧ (0 < p.2 ↔ 0 < t)} ∈ 𝓝 (a, t) := by
      have h1 : ∀ᶠ p : Sig × ℝ in 𝓝 (a, t), 5 / 2 < |p.2| :=
        (continuous_abs.comp continuous_snd).continuousAt.eventually (lt_mem_nhds ht)
      have h2 : ∀ᶠ p : Sig × ℝ in 𝓝 (a, t), (0 < p.2 ↔ 0 < t) := by
        rcases lt_abs.1 ht with h' | h'
        · filter_upwards [continuous_snd.continuousAt.eventually
            (lt_mem_nhds (show 0 < t by linarith))] with p hp
          exact iff_of_true hp (by linarith)
        · filter_upwards [continuous_snd.continuousAt.eventually
            (gt_mem_nhds (show t < 0 by linarith))] with p hp
          exact iff_of_false (not_lt.2 hp.le) (by linarith)
      exact h1.and h2
    filter_upwards [he.isOpenMap.image_mem_nhds hp] with x hx
    obtain ⟨⟨b, s⟩, ⟨hs, hsg⟩, rfl⟩ := hx
    rw [hout b s hs]
    simp only [sg, hsg]
  have hnear : ∀ x ∈ U, H =ᶠ[𝓝 x] fun y => σ (h y - c) := fun x hx =>
    eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy => if_pos hy
  have hσh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => σ (h y - c) :=
    hσ.contMDiff.comp (h.contMDiff.sub contMDiff_const)
  refine ⟨H, fun x hx => ContMDiffAt.contMDiffWithinAt ?_, fun x hx hx0 => ?_, 3,
    fun a t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · obtain ⟨⟨a, t⟩, rfl⟩ := hx
    rcases lt_or_ge |t| 3 with h' | h'
    · exact hσh.contMDiffAt.congr_of_eventuallyEq (hnear _ (hin a t h'))
    · exact contMDiffAt_const.congr_of_eventuallyEq (hfar a t (by linarith))
  · obtain ⟨⟨a, t⟩, rfl⟩ := hx
    rcases lt_or_ge |t| 3 with h' | h'
    · rw [(hnear _ (hin a t h')).eq_of_nhds, hσ0] at hx0
      have hev : H =ᶠ[𝓝 (e (a, t))] fun y => h y - c := by
        have h1 : ∀ᶠ y in 𝓝 (e (a, t)), |h y - c| ≤ 1 / 2 := by
          refine ((continuous_abs.comp (h.contMDiff.continuous.sub continuous_const)
            ).continuousAt.eventually (gt_mem_nhds ?_)).mono fun y => le_of_lt
          simp [hx0]
        filter_upwards [h1, hnear _ (hin a t h')] with y hy hy'
        rw [hy', hσid _ hy]
      rw [hev.mfderiv_eq]
      intro hd
      refine hreg ⟨e (a, t), ⟨trivial, ?_⟩, by linarith⟩
      have hh' := (h.contMDiff.contMDiffAt (x := e (a, t))).mdifferentiableAt (by simp)
      have hs := (hh'.hasMFDerivAt.sub
        (hasMFDerivAt_const (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ)) c (e (a, t)))).mfderiv
      ext v
      exact ((sub_zero _).symm.trans (DFunLike.congr_fun hs v).symm).trans
        (DFunLike.congr_fun hd v)
    · rw [hout a t (by linarith)] at hx0
      simp only [sg] at hx0
      split_ifs at hx0 <;> norm_num at hx0
  · rw [hout a t (by linarith [neg_le_abs t])]
    simp [sg, not_lt.2 (show t ≤ 0 by linarith)]
  · rw [hout a t (by linarith [le_abs_self t])]
    simp [sg, show 0 < t by linarith]

end Canon
