/-
An extension of a rectangle of a relative framed link to a map of space, along its core.
-/
import Canon.Lemmas.Analysis.PeriodicFold
import Canon.Lemmas.Skein.CoreTube
import Canon.Lemmas.Skein.Relative.FlatChart

/-!
# Extension of a rectangle along its core

Let `a j₀` be a rectangle of a relative framed link in a region of an oriented three-manifold
`W`, and let `[u, v]` be a window strictly inside its parameter interval.  This file constructs a
smooth map `Ψ : ℝ³ → W` which is the rectangle on the plane of the first two coordinates, over a
slightly larger window and half the width of the rectangle, and which preserves orientation at
the points of the first axis over the window.

The rectangle over the window is first made into a smooth band of period `1` on the whole plane,
by a periodic fold of its first variable (`SmoothReparam.exists_periodic_fold`) and a compression
of its second variable; the fold is the identity near the window, so there the band is the
rectangle.  The construction of `Skein.CoreTube.exists_preservesAt_axis` is then run over the
window only: its windows are needed around the parameters where the band is immersed in the
interior of the manifold, and finitely many of them cover a compact set of such parameters.

## Main results

* `Skein.CoreTube.exists_window_at`: a window around one parameter of the core of a band.
* `Skein.CoreTube.exists_preservesAt_axis_of_isCompact`: the extension of a band which preserves
  orientation along a compact part of its core.
* `Skein.IsRelLinkParam.exists_preservesAt_axis`: the extension of a rectangle of a relative
  framed link.
-/

open Set Filter Topology
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W]

namespace CoreTube

/-! ### Windows over a part of the core -/

/-- **A window at a parameter.**  Let `b` be a smooth map of the plane into an oriented
three-manifold, of period `1` in the first variable, whose differential at the point `(s₀, 0)`
is injective and which sends this point to an interior point.  Then there are a smooth injective
orientation-preserving chart `ι`, a vector `m₀` and a periodic window about `s₀` over which the
core `s ↦ b (s, 0)` lies in the range of the chart and `m₀` completes the two tangent directions
of `b`, read in the chart, to a positive frame.  This is `Skein.CoreTube.exists_window` with its
two conditions asked at the parameter `s₀` only. -/
theorem exists_window_at (o : Manifold.Orientation I W) (hE : Module.finrank ℝ E = 3)
    {b : ℝ × ℝ → W} (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ b) (hper : ∀ s t, b (s + 1, t) = b (s, t))
    {s₀ : ℝ} (hinj : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I b (s₀, 0)))
    (hint : I.IsInteriorPoint (b (s₀, 0))) :
    ∃ (ι : EuclideanSpace ℝ (Fin 3) → W) (m₀ : EuclideanSpace ℝ (Fin 3)) (δ : ℝ),
      ContMDiff (𝓡 3) I ∞ ι ∧ Function.Injective ι ∧
      (Manifold.Orientation.euclidean 3).Preserves o ι ∧ 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ s, Real.cos (2 * Real.pi * δ) ≤ Real.cos (2 * Real.pi * (s - s₀)) →
        b (s, 0) ∈ range ι ∧
          0 < ⟪Knot.cross (fderiv ℝ (Function.invFunOn ι univ ∘ b) (s, 0) (1, 0))
            (fderiv ℝ (Function.invFunOn ι univ ∘ b) (s, 0) (0, 1)), m₀⟫_ℝ := by
  -- a chart at the point of the core, and the band read in it
  obtain ⟨ι, hι, hιinj, ho, hι0, -⟩ := exists_contMDiff_injective_preserves o hE hint univ_mem
  obtain ⟨g, hg⟩ : ∃ g : ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
      g = Function.invFunOn ι univ ∘ b := ⟨_, rfl⟩
  have hUo : IsOpen (b ⁻¹' range ι) := (isOpen_range_of_preserves hι ho).preimage hb.continuous
  have h0U : ((s₀, 0) : ℝ × ℝ) ∈ b ⁻¹' range ι := ⟨0, hι0⟩
  have hgs : ContDiffOn ℝ ∞ g (b ⁻¹' range ι) := by
    rw [hg]
    exact contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_invFunOn_of_preserves hι hιinj ho).comp
      hb.contMDiffOn fun p hp => hp)
  have hdg : ContinuousOn (fun p => fderiv ℝ g p) (b ⁻¹' range ι) :=
    hgs.continuousOn_fderiv_of_isOpen hUo (by simp)
  -- the normal vector at the parameter
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : EuclideanSpace ℝ (Fin 3),
      m₀ = Knot.cross (fderiv ℝ g (s₀, 0) (1, 0)) (fderiv ℝ g (s₀, 0) (0, 1)) := ⟨_, rfl⟩
  have hm₀ne : m₀ ≠ 0 := by
    rw [hm₀]
    refine cross_ne_zero_of_injective ((injective_iff_map_eq_zero _).2 fun w hw => ?_)
    rw [hg] at hw
    exact (injective_iff_map_eq_zero _).1 hinj w
      (mfderiv_eq_zero_of_fderiv_invFunOn_comp hι hιinj ho hb.contMDiffAt h0U hw)
  -- the frame stays positive near the parameter
  have hcr : Continuous fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      Knot.cross z.1 z.2 :=
    (Knot.contDiff_cross (m := ∞) contDiff_fst contDiff_snd).continuous
  have hF : ContinuousOn (fun p : ℝ × ℝ =>
      ⟪Knot.cross (fderiv ℝ g p (1, 0)) (fderiv ℝ g p (0, 1)), m₀⟫_ℝ) (b ⁻¹' range ι) :=
    (hcr.comp_continuousOn ((hdg.clm_apply continuousOn_const).prodMk
      (hdg.clm_apply continuousOn_const))).inner continuousOn_const
  have hgood : b ⁻¹' range ι ∩ (fun p : ℝ × ℝ =>
      ⟪Knot.cross (fderiv ℝ g p (1, 0)) (fderiv ℝ g p (0, 1)), m₀⟫_ℝ) ⁻¹' Ioi 0 ∈
        𝓝 ((s₀, 0) : ℝ × ℝ) := by
    refine (hF.isOpen_inter_preimage hUo isOpen_Ioi).mem_nhds ⟨h0U, ?_⟩
    rw [mem_preimage, mem_Ioi, ← hm₀]
    exact real_inner_self_pos.2 hm₀ne
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hgood
  have hδ : 0 < min (r / 2) (1 / 2) := lt_min (by positivity) (by norm_num)
  have hδ' : min (r / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  refine ⟨ι, m₀, min (r / 2) (1 / 2), hι, hιinj, ho, hδ, hδ', fun s hs => ?_⟩
  rw [← hg]
  -- a parameter of the window is a translate by an integer of a parameter near `s₀`
  obtain ⟨z, hz⟩ := exists_int_abs_sub_le_of_cos_le hδ hδ' hs
  have hmem : ((s - z, 0) : ℝ × ℝ) ∈ Metric.ball ((s₀, 0) : ℝ × ℝ) r := by
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
      show s - z - s₀ = s - s₀ - z by ring]
    exact lt_of_le_of_lt hz (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  obtain ⟨h1, h2⟩ := hball hmem
  have hshift : (fun p : ℝ × ℝ => g (p + ((z : ℝ), 0))) = g := by
    funext ⟨p1, p2⟩
    simp only [hg, Function.comp_apply, Prod.mk_add_mk, add_zero]
    rw [apply_add_int_of_periodic hper]
  have hfd : fderiv ℝ g (s, 0) = fderiv ℝ g (s - z, 0) := by
    have h3 := fderiv_comp_add_right (𝕜 := ℝ) (f := g) (x := ((s - z, 0) : ℝ × ℝ)) ((z : ℝ), 0)
    rw [hshift, show ((s - z, 0) : ℝ × ℝ) + ((z : ℝ), 0) = (s, 0) by simp] at h3
    exact h3.symm
  refine ⟨?_, ?_⟩
  · have h3 := apply_add_int_of_periodic hper z (s - z) 0
    rw [sub_add_cancel] at h3
    rw [h3]
    exact h1
  · rw [hfd]
    exact h2

/-- **Orientation along a compact part of the core.**  Let `b` be a smooth map of the plane into
an oriented three-manifold, of period `1` in the first variable, and `K` a compact set of
parameters `s` at which the differential of `b` at `(s, 0)` is injective and `b (s, 0)` is an
interior point.  Then there is a smooth map `Ψ` of `ℝ³` with period the first basis vector which
is `b` on the plane of the first two coordinates and preserves orientation at the points
`(s, 0, 0)` of the first axis with `s` in `K`. -/
theorem exists_preservesAt_axis_of_isCompact (o : Manifold.Orientation I W)
    (hE : Module.finrank ℝ E = 3) {b : ℝ × ℝ → W} (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ b)
    (hper : ∀ s t, b (s + 1, t) = b (s, t)) {K : Set ℝ} (hK : IsCompact K)
    (hinj : ∀ s ∈ K, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I b (s, 0)))
    (hint : ∀ s ∈ K, I.IsInteriorPoint (b (s, 0))) :
    ∃ Ψ : EuclideanSpace ℝ (Fin 3) → W, ContMDiff (𝓡 3) I ∞ Ψ ∧
      (∀ q, Ψ (q + EuclideanSpace.single 0 1) = Ψ q) ∧
      (∀ q : EuclideanSpace ℝ (Fin 3), q 2 = 0 → Ψ q = b (q 0, q 1)) ∧
      ∀ s ∈ K, (Manifold.Orientation.euclidean 3).PreservesAt o Ψ !₂[s, 0, 0] := by
  -- a window at every parameter of `K`, and finitely many whose interiors cover `K`
  choose ι m₀ δ hι hιinj ho hδ hδ' hwin using fun s₀ : K =>
    exists_window_at o hE hb hper (hinj s₀ s₀.2) (hint s₀ s₀.2)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun s₀ : K => {s | Real.cos (2 * Real.pi * δ s₀) < Real.cos (2 * Real.pi * (s - s₀))})
    (fun s₀ => isOpen_lt continuous_const (by fun_prop))
    (fun s hs => mem_iUnion.2 ⟨⟨s, hs⟩, cos_lt_cos_self (hδ _) (hδ' _) s⟩)
  -- the steps over the windows of a finite set, one at a time
  have key : ∀ t : Finset K, ∃ Ψ : EuclideanSpace ℝ (Fin 3) → W, ContMDiff (𝓡 3) I ∞ Ψ ∧
      (∀ q, Ψ (q + EuclideanSpace.single 0 1) = Ψ q) ∧
      (∀ q : EuclideanSpace ℝ (Fin 3), q 2 = 0 → Ψ q = b (q 0, q 1)) ∧
      (∀ s,
        mfderiv (𝓡 3) I Ψ !₂[s, 0, 0] (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) = 0 ∨
        (Manifold.Orientation.euclidean 3).PreservesAt o Ψ !₂[s, 0, 0]) ∧
      ∀ s₀ ∈ t, ∀ s, Real.cos (2 * Real.pi * δ s₀) < Real.cos (2 * Real.pi * (s - s₀)) →
        (Manifold.Orientation.euclidean 3).PreservesAt o Ψ !₂[s, 0, 0] := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      -- the band does not move in the third direction
      refine ⟨b ∘ planeProj, hb.comp planeProj.contMDiff, fun q => ?_, fun q _ => rfl,
        fun s => Or.inl ?_, fun s₀ hs₀ => absurd hs₀ (Finset.notMem_empty _)⟩
      · simp only [Function.comp_apply, planeProj_apply]
        rw [show (q + (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) 0 = q 0 + 1 by simp,
          show (q + (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) 1 = q 1 by simp, hper]
      · have h0 : planeProj (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) = 0 := by
          rw [planeProj_apply]
          simp
        have h1 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) planeProj !₂[s, 0, 0]
            (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) = 0 := by
          rw [mfderiv_eq_fderiv, planeProj.fderiv]
          exact h0
        have h2 := mfderiv_comp (I := (𝓡 3)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := I)
          (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3)) (g := b) (f := planeProj)
          (hb.mdifferentiableAt (by simp)) planeProj.differentiableAt.mdifferentiableAt
        refine (DFunLike.congr_fun h2 _).trans ?_
        exact (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) I b (planeProj !₂[s, 0, 0])) h1).trans (map_zero _)
    | insert s₁ t _ ih =>
      obtain ⟨Ψ, hΨ, hΨper, hΨb, hdich, hpres⟩ := ih
      obtain ⟨Ψ', hΨ', hΨ'per, hΨ'b, hdich', hkeep, hgain⟩ :=
        exists_step (hι s₁) (hιinj s₁) (ho s₁) hΨ hΨper hΨb (m₀ s₁) s₁ (δ s₁) (hwin s₁) hdich
      refine ⟨Ψ', hΨ', hΨ'per, hΨ'b, hdich', fun s₀ hs₀ s hs => ?_⟩
      rcases Finset.mem_insert.1 hs₀ with rfl | h
      · exact hgain s hs
      · exact hkeep s (hpres s₀ h s hs)
  obtain ⟨Ψ, hΨ, hΨper, hΨb, -, hpres⟩ := key t
  refine ⟨Ψ, hΨ, hΨper, hΨb, fun s hs => ?_⟩
  obtain ⟨s₀, hs₀, hmem⟩ := mem_iUnion₂.1 (ht hs)
  exact hpres s₀ hs₀ s hmem

end CoreTube

/-! ### The extension of a rectangle of a relative framed link -/

variable [T2Space W] {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-- **The extension of a rectangle along its core.**  Let `b`, `a` parametrise a relative framed
link of a region of an oriented three-manifold, and let `[u, v]` be a window strictly inside the
parameter interval of the rectangle `a j₀`.  Then there are a smooth map `Ψ` of `ℝ³` and a
margin `η > 0` such that `Ψ` is the rectangle on the plane of the first two coordinates over the
window widened by `η` and half the width of the rectangle, `Ψ (x, y, 0) = a j₀ (x, y)` for
`u - η ≤ x ≤ v + η` and `|y| ≤ 1/2`, and `Ψ` preserves orientation at the points `(s, 0, 0)` of
the first axis with `u ≤ s ≤ v`. -/
theorem IsRelLinkParam.exists_preservesAt_axis (o : Manifold.Orientation I W)
    (hE : Module.finrank ℝ E = 3) (h : IsRelLinkParam I N ξ b a) (j₀ : Fin m) {u v : ℝ}
    (hu : 0 < u) (hv : v < 1) :
    ∃ (Ψ : EuclideanSpace ℝ (Fin 3) → W) (η : ℝ), 0 < η ∧ ContMDiff (𝓡 3) I ∞ Ψ ∧
      (∀ x y : ℝ, u - η ≤ x → x ≤ v + η → |y| ≤ 1 / 2 → Ψ !₂[x, y, 0] = a j₀ (x, y)) ∧
      ∀ s ∈ Icc u v, (Manifold.Orientation.euclidean 3).PreservesAt o Ψ !₂[s, 0, 0] := by
  obtain ⟨-, -, has, hainj, -, -, haN, -, -⟩ := h
  -- the fold of the first variable, with its margin, and the compression of the second
  obtain ⟨ρ, η, lo, hi, hη, hlo, -, -, hhi, hρs, hρper, hρmem, hρid⟩ :=
    SmoothReparam.exists_periodic_fold hu hv
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ → ℝ, κ = fun y => compressLine 1 (6 * y) / 6 := ⟨_, rfl⟩
  have hκs : ContDiff ℝ ∞ κ := by
    rw [hκ]
    exact ((contDiff_compressLine 1).comp (contDiff_const.mul contDiff_id)).div_const 6
  have hκid : ∀ y : ℝ, |y| ≤ 1 / 2 → κ y = y := by
    intro y hy
    rw [hκ]
    simp only
    rw [compressLine_of_abs_le one_pos (by rw [abs_mul]; norm_num; linarith)]
    ring
  have hκlt : ∀ y : ℝ, |κ y| < 1 := by
    intro y
    have h1 := abs_compressLine_lt one_pos (6 * y)
    rw [hκ]
    simp only
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 6 by norm_num), div_lt_one (by norm_num)]
    linarith
  -- the rectangle as a periodic band of the plane
  obtain ⟨β, hβ⟩ : ∃ β : ℝ × ℝ → W, β = fun q => a j₀ (ρ q.1, κ q.2) := ⟨_, rfl⟩
  have hβs : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ β := by
    intro q
    have hnhds : Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ∈ 𝓝 ((ρ q.1, κ q.2) : ℝ × ℝ) :=
      prod_mem_nhds (Icc_mem_nhds (hlo.trans_le (hρmem _).1) ((hρmem _).2.trans_lt hhi))
        (Icc_mem_nhds (abs_lt.1 (hκlt _)).1 (abs_lt.1 (hκlt _)).2)
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun q : ℝ × ℝ => (ρ q.1, κ q.2)) q :=
      ((hρs.comp contDiff_fst).prodMk (hκs.comp contDiff_snd)).contMDiff.contMDiffAt
    rw [hβ]
    exact ((has j₀).contMDiffAt hnhds).comp q h1
  have hβper : ∀ s t, β (s + 1, t) = β (s, t) := fun s t => by
    rw [hβ]
    simp only
    rw [hρper]
  have hβeq : ∀ x y : ℝ, u - η ≤ x → x ≤ v + η → |y| ≤ 1 / 2 → β (x, y) = a j₀ (x, y) := by
    intro x y hx1 hx2 hy
    rw [hβ]
    simp only
    rw [hρid x ⟨hx1, hx2⟩, hκid y hy]
  -- over the window the band is the rectangle, immersed in the interior of the manifold
  have hR : ∀ s ∈ Icc u v, Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ∈ 𝓝 ((s, 0) : ℝ × ℝ) := fun s hs =>
    prod_mem_nhds (Icc_mem_nhds (by linarith [hs.1]) (by linarith [hs.2]))
      (Icc_mem_nhds (by norm_num) (by norm_num))
  have hβnhds : ∀ s ∈ Icc u v, β =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] a j₀ := by
    intro s hs
    have h1 : Ioo (u - η) (v + η) ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2) ∈ 𝓝 ((s, 0) : ℝ × ℝ) :=
      prod_mem_nhds (Ioo_mem_nhds (by linarith [hs.1]) (by linarith [hs.2]))
        (Ioo_mem_nhds (by norm_num) (by norm_num))
    filter_upwards [h1] with q hq
    exact hβeq q.1 q.2 hq.1.1.le hq.1.2.le (abs_le.2 ⟨hq.2.1.le, hq.2.2.le⟩)
  have hβinj : ∀ s ∈ Icc u v, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I β (s, 0)) := by
    intro s hs
    rw [(hβnhds s hs).mfderiv_eq, ← mfderivWithin_of_mem_nhds (hR s hs)]
    exact hainj j₀ _ (mem_of_mem_nhds (hR s hs))
  have hβint : ∀ s ∈ Icc u v, I.IsInteriorPoint (β (s, 0)) := by
    intro s hs
    rw [(hβnhds s hs).eq_of_nhds]
    obtain ⟨hN, hbd⟩ := haN j₀ _ (mem_of_mem_nhds (hR s hs))
    by_contra hcon
    have h1 : a j₀ (s, 0) ∈ I.boundary W :=
      (I.isInteriorPoint_or_isBoundaryPoint (a j₀ (s, 0))).resolve_left hcon
    rcases hbd.1 (Or.inr ⟨hN, h1⟩) with h2 | h2
    · have h3 : s = 0 := h2
      linarith [hs.1]
    · have h3 : s = 1 := h2
      linarith [hs.2]
  obtain ⟨Ψ, hΨ, -, hΨb, hpres⟩ :=
    CoreTube.exists_preservesAt_axis_of_isCompact o hE hβs hβper isCompact_Icc hβinj hβint
  refine ⟨Ψ, η, hη, hΨ, fun x y hx1 hx2 hy => ?_, hpres⟩
  rw [hΨb _ (by simp)]
  simpa using hβeq x y hx1 hx2 hy

end Skein
