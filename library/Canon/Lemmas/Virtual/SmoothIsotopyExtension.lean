/-
Smooth isotopy extension in the product of a closed manifold with the interval.
-/
import Canon.Lemmas.Knot.IsotopyFlow
import Canon.Lemmas.Knot.IsotopyVelocityField
import Canon.Lemmas.Manifold.CylinderDiffeomorph
import Canon.Lemmas.Manifold.IccCurve
import Canon.Lemmas.Virtual.ExampleIsotopies

/-!
# Smooth isotopy extension in a thickened manifold

Let `M` be a closed manifold.  Two isotopic links in the interior of `M × [0, 1]` differ by a
smooth ambient isotopy which fixes the neighbourhood of the two ends.  The moving link is read in
the open manifold `M × ℝ`, where its velocity extends to a field whose component along `M × ℝ`
vanishes outside a band `a < h < b` inside `(0, 1)`; the flow, cut off in time and height, never
leaves the strip `0 ≤ h ≤ 1` and restricts to the isotopy wanted.

## Main results

* `Manifold.preserves_of_eventually_id`: a local diffeomorphism of `M × [0, 1]` which is the
  identity near the lower end preserves the product orientation.
* `Knot.Link.exists_ambient_isotopy_of_isotopicB`: the ambient isotopy.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A diffeomorphism of a cylinder which agrees with the identity near the lower end preserves
every product orientation: on each fibre the points where it does form an open and closed set. -/
theorem preserves_of_eventually_id (o : Orientation (I.prod (𝓡∂ 1)) (M × unitInterval))
    (Φ : (M × unitInterval) ≃ₘ⟮I.prod (𝓡∂ 1), I.prod (𝓡∂ 1)⟯ (M × unitInterval))
    (hΦ : ∀ x, ∀ᶠ p in 𝓝 ((x, 0) : M × unitInterval), Φ p = p) : o.Preserves o Φ := by
  have hbij : ∀ p, Function.Bijective (mfderiv (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) Φ p) := fun p =>
    (Φ.mfderivToContinuousLinearEquiv (by simp) p).bijective
  have hf : ∀ p, ContMDiffAt (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) 1 Φ p := fun p =>
    (Φ.contMDiff.of_le (by simp)).contMDiffAt
  have hopen : ∀ o' : Orientation (I.prod (𝓡∂ 1)) (M × unitInterval),
      IsOpen {p | o.PreservesAt o' Φ p} := fun o' =>
    isOpen_iff_mem_nhds.2 fun p hp => hp.eventually (hf p)
  intro p
  have hcont : Continuous fun u : unitInterval => ((p.1, u) : M × unitInterval) :=
    continuous_const.prodMk continuous_id
  have hclopen : IsClopen {u : unitInterval | o.PreservesAt o Φ (p.1, u)} := by
    refine ⟨⟨?_⟩, (hopen o).preimage hcont⟩
    have hc : {u : unitInterval | o.PreservesAt o Φ (p.1, u)}ᶜ =
        (fun u : unitInterval => ((p.1, u) : M × unitInterval)) ⁻¹'
          {q | o.PreservesAt (-o) Φ q} := by
      ext u
      exact ⟨fun h => (Orientation.preservesAt_or_neg o o (hbij _)).resolve_left h,
        fun h h' => h'.not_neg h⟩
    rw [hc]
    exact (hopen (-o)).preimage hcont
  have h0 : o.PreservesAt o Φ (p.1, 0) :=
    (o.preservesAt_id _).congr_of_eventuallyEq ((hΦ p.1).mono fun q hq => hq.symm)
  have huniv := hclopen.eq_univ ⟨0, h0⟩
  exact (huniv.ge (mem_univ p.2) : _)

end Manifold

namespace IsotopyFlow

/-- A function whose derivative vanishes where it is at least `c` stays below `c` if it starts
there. -/
theorem le_of_hasDerivAt_zero_of_le {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t) {c : ℝ}
    (h0 : g 0 ≤ c) (hz : ∀ t, c ≤ g t → g' t = 0) (t : ℝ) : g t ≤ c := by
  by_contra ht
  have hcont : Continuous g := continuous_iff_continuousAt.2 fun s => (hg s).continuousAt
  have hopen : IsOpen {s | g s = g t} := by
    refine Metric.isOpen_iff.2 fun s hs => ?_
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 ((isOpen_lt continuous_const hcont).mem_nhds
      (show s ∈ {y | c < g y} by rw [mem_ofPred_eq, show g s = g t from hs]; linarith))
    refine ⟨r, hr, fun y hy => Eq.trans ?_ hs⟩
    refine (convex_ball s r).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun z _ => (hg z).differentiableAt.differentiableWithinAt) (fun z hz' => ?_) hy
      (Metric.mem_ball_self hr)
    rw [fderivWithin_eq_fderiv (Metric.isOpen_ball.uniqueDiffWithinAt hz') (hg z).differentiableAt]
    refine ContinuousLinearMap.ext_ring ?_
    rw [fderiv_apply_one_eq_deriv, (hg z).deriv, hz z (le_of_lt (hball hz'))]
    rfl
  have huniv : {s | g s = g t} = univ :=
    (show IsClopen {s | g s = g t} from ⟨isClosed_eq hcont continuous_const, hopen⟩).eq_univ
      ⟨t, rfl⟩
  have h1 : g 0 = g t := huniv.ge (mem_univ 0)
  linarith

/-- A function whose derivative vanishes outside `(a, b)` stays in any interval around it in
which it starts. -/
theorem mem_Icc_of_hasDerivAt_zero_outside {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t)
    {a b c d : ℝ} (hca : c ≤ a) (hbd : b ≤ d) (h0 : g 0 ∈ Icc c d)
    (hz : ∀ t, g t ∉ Ioo a b → g' t = 0) (t : ℝ) : g t ∈ Icc c d := by
  refine ⟨?_, le_of_hasDerivAt_zero_of_le hg h0.2
    (fun s hs => hz s fun h => by linarith [h.2]) t⟩
  have h1 : -g t ≤ -c := le_of_hasDerivAt_zero_of_le (g := fun s => -g s) (fun s => (hg s).neg)
    (c := -c) (by simpa using h0.1)
    (fun s hs => by rw [hz s (fun h => by linarith [h.1]), neg_zero]) t
  linarith

end IsotopyFlow

namespace Knot.Link

open IsotopyFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [BoundarylessManifold I M] {n : ℕ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [BoundarylessManifold I M] in
/-- An isotopy through links in the interior of a cylinder, run in bounded time, keeps its
heights in a band inside the open interval. -/
theorem exists_band_of_family {F : ℝ → Link (I.prod (𝓡∂ 1)) (M × unitInterval) n}
    (hF : IsSmoothFamily F) (h01 : ∀ u i t, 0 < ((F u i t).2 : ℝ) ∧ ((F u i t).2 : ℝ) < 1) :
    ∃ δ ∈ Ioo (0 : ℝ) (1 / 2), ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t,
      δ < ((F u i t).2 : ℝ) ∧ ((F u i t).2 : ℝ) < 1 - δ := by
  set g : Fin n → ℝ × ℝ → ℝ := fun i z =>
    min ((F z.1 i z.2).2 : ℝ) (1 - (F z.1 i z.2).2) with hg
  have hgc : ∀ i, Continuous (g i) := fun i => by
    have := continuous_subtype_val.comp (continuous_snd.comp (hF i).continuous)
    exact this.min (continuous_const.sub this)
  have hgp : ∀ i z, 0 < g i z := fun i z =>
    lt_min (h01 z.1 i z.2).1 (sub_pos.2 (h01 z.1 i z.2).2)
  have hK : IsCompact (⋃ i, g i '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi))) :=
    isCompact_iUnion fun i => (isCompact_Icc.prod isCompact_Icc).image (hgc i)
  obtain ⟨m, hm, hmle⟩ : ∃ m > 0, ∀ r ∈ ⋃ i, g i '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)),
      m ≤ r := hK.exists_forall_le' (f := id) continuousOn_id fun r hr => by
    obtain ⟨i, z, -, rfl⟩ := mem_iUnion.1 hr
    exact hgp i z
  refine ⟨min (m / 2) (1 / 4), ⟨lt_min (by linarith) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num)⟩, fun u hu i t => ?_⟩
  obtain ⟨s, hs, hst⟩ := ((F u).periodic i).exists_mem_Ico₀ Real.two_pi_pos t
  have h : m ≤ g i (u, s) := hmle _ (mem_iUnion.2 ⟨i, _, ⟨hu, hs.1, hs.2.le⟩, rfl⟩)
  have h1 := min_le_left (m / 2) (1 / 4 : ℝ)
  simp only [hg, le_min_iff] at h
  rw [hst]
  constructor <;> linarith [h.1, h.2]

/-- **Smooth isotopy extension in a thickened manifold.**  If two links in the interior of
`M × [0, 1]`, `M` closed, are isotopic, then a smooth ambient isotopy which starts at the identity
and fixes a neighbourhood of the two ends carries the first to the second, parameter by
parameter. -/
theorem exists_ambient_isotopy_of_isotopicB {L L' : Link (I.prod (𝓡∂ 1)) (M × unitInterval) n}
    (hL : ∀ i t, ((L i t).2 : ℝ) ∈ Ioo (0 : ℝ) 1)
    (hL' : ∀ i t, ((L' i t).2 : ℝ) ∈ Ioo (0 : ℝ) 1) (hiso : L.IsotopicB L') :
    ∃ ψ : ℝ → (M × unitInterval) ≃ₘ⟮I.prod (𝓡∂ 1), I.prod (𝓡∂ 1)⟯ (M × unitInterval),
      ContMDiff (𝓘(ℝ, ℝ).prod (I.prod (𝓡∂ 1))) (I.prod (𝓡∂ 1)) ∞
          (fun p : ℝ × (M × unitInterval) => ψ p.1 p.2) ∧
        ψ 0 = Diffeomorph.refl (I.prod (𝓡∂ 1)) (M × unitInterval) ∞ ∧
        (∀ i t, ψ 1 (L i t) = L' i t) ∧
        ∃ δ > (0 : ℝ), ∀ u (p : M × unitInterval),
          (p.2 : ℝ) ∉ Ioo δ (1 - δ) → ψ u p = p := by
  obtain ⟨F, hF, rfl, rfl, h01⟩ := Virtual.Witnesses.exists_interior_family hL hL' hiso
  obtain ⟨δ, ⟨hδ0, hδ⟩, hband⟩ := exists_band_of_family hF h01
  -- the family in the open manifold `M × ℝ`
  let e : M × unitInterval → M × ℝ := Prod.map id Subtype.val
  have he : ContMDiff (I.prod (𝓡∂ 1)) (I.prod 𝓘(ℝ)) ∞ e :=
    contMDiff_id.prodMap contMDiff_subtypeVal_Icc
  have heinj : Function.Injective e := Function.injective_id.prodMap Subtype.val_injective
  have hed : ∀ p, Function.Injective (mfderiv (I.prod (𝓡∂ 1)) (I.prod 𝓘(ℝ)) e p) := fun p => by
    rw [mfderiv_prodMap mdifferentiableAt_id
      ((contMDiff_subtypeVal_Icc (n := ∞)).mdifferentiable (by simp) _), mfderiv_id]
    exact Function.injective_id.prodMap (Virtual.Witnesses.mfderiv_val_injective p.2)
  have hσ : ∀ u : ℝ, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  let G : ℝ → Link (I.prod 𝓘(ℝ)) (M × ℝ) n := fun u =>
    (F (Real.smoothTransition u)).map e he heinj hed
  have hG : IsSmoothFamily G :=
    IsSmoothFamily.map (IsSmoothFamily.comp hF Real.smoothTransition.contDiff) e he heinj hed
  have hGU : ∀ u i t, G u i t ∈ {p : M × ℝ | p.2 ∈ Ioo δ (1 - δ)} := fun u i t =>
    hband _ (hσ u) i t
  obtain ⟨s, hs, hs1, hs2, hs3⟩ := IsotopyExtension.exists_velocity_section hG
    (isOpen_Ioo.preimage continuous_snd) hGU
  obtain ⟨χ, hχ, hχ1, hχ0⟩ := exists_contDiff_cutoff
  -- the field cut off in time and height
  let V : (y : ℝ × (M × ℝ)) → TangentSpace (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ))) y := fun y =>
    (χ y.1 * χ y.2.2) • s y
  have hV : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ))) (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ))).tangent ∞
      (fun y => (⟨y, V y⟩ : TangentBundle (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ))) (ℝ × (M × ℝ)))) :=
    ContMDiff.smul_section ((hχ.contMDiff.comp contMDiff_fst).mul
      (hχ.contMDiff.comp (contMDiff_snd.comp contMDiff_snd))) hs
  obtain ⟨Θ, hΘ, hΘ0, hΘint, hΘadd, -, -, hΘuniq⟩ :=
    Manifold.exists_contMDiff_flow hV
      (K := Icc (-2 : ℝ) 3 ×ˢ ((univ : Set M) ×ˢ Icc (-2 : ℝ) 3))
      (isCompact_Icc.prod (isCompact_univ.prod isCompact_Icc))
      (fun y _ => BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ))))
      (fun y hy => by
        change (χ y.1 * χ y.2.2) • s y = 0
        by_cases h1 : y.1 ∈ Icc (-2 : ℝ) 3
        · rw [hχ0 y.2.2 (fun h => hy ⟨h1, mem_univ _, h⟩), mul_zero, zero_smul]
        · rw [hχ0 y.1 h1, zero_mul, zero_smul])
  have hχh : ∀ h : ℝ, h ∈ Icc (0 : ℝ) 1 → χ h = 1 := fun h hh =>
    hχ1 h ⟨by linarith [hh.1], by linarith [hh.2]⟩
  -- orbits in the strip
  have hstrip : ∀ (y : ℝ × (M × ℝ)), y.2.2 ∈ Icc (0 : ℝ) 1 → ∀ t,
      (Θ t y).2.2 ∈ Icc (0 : ℝ) 1 := by
    intro y hy t
    have hh : ∀ t, HasDerivAt (fun t => (Θ t y).2.2)
        (show ℝ × (E × ℝ) from V (Θ t y)).2.2 t := fun t => by
      have h := ((hasMFDerivAt_snd (I := I) (I' := 𝓘(ℝ)) _).comp _
        (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := I.prod 𝓘(ℝ)) (Θ t y))).comp t (hΘint y t)
      have h' : HasFDerivAt (fun t => (Θ t y).2.2)
          (((ContinuousLinearMap.snd ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (E × ℝ))).comp
            ((1 : ℝ →L[ℝ] ℝ).smulRight (V (Θ t y) : ℝ × (E × ℝ)))) t :=
        hasMFDerivAt_iff_hasFDerivAt.1 h
      have key : ∀ w : ℝ × (E × ℝ), (((ContinuousLinearMap.snd ℝ E ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (E × ℝ))).comp ((1 : ℝ →L[ℝ] ℝ).smulRight w)) 1 = w.2.2 :=
        fun w => by simp
      exact h'.hasDerivAt.congr_deriv (key _)
    refine mem_Icc_of_hasDerivAt_zero_outside hh hδ0.le (by linarith : 1 - δ ≤ 1)
      (by rw [hΘ0]; exact hy) (fun t ht => ?_) t
    have h := hs3 (Θ t y).1 (Θ t y).2 ht
    show (χ (Θ t y).1 * χ (Θ t y).2.2) * (show ℝ × (E × ℝ) from s (Θ t y)).2.2 = 0
    rw [show (show ℝ × (E × ℝ) from s (Θ t y)).2 = 0 from h]
    exact mul_zero _
  have htime : ∀ (y : ℝ × (M × ℝ)) (t : ℝ), y.2.2 ∈ Icc (0 : ℝ) 1 → y.1 ∈ Ioo (-1 : ℝ) 2 →
      y.1 + t ∈ Ioo (-1 : ℝ) 2 → (Θ t y).1 = y.1 + t := by
    intro y t hy hy1 ht
    have hg : ∀ t, HasDerivAt (fun t => (Θ t y).1) (χ (Θ t y).1) t := fun t => by
      refine (hasDerivAt_fst_of_isMIntegralCurve (hΘint y) t).congr_deriv ?_
      show χ (Θ t y).1 * χ (Θ t y).2.2 * (show ℝ × (E × ℝ) from s (Θ t y)).1 = χ (Θ t y).1
      rw [hs1, mul_one, hχh _ (hstrip y hy t), mul_one]
    have := eq_add_of_hasDerivAt_cutoff hχ hχ1 hχ0 hg (t := t) (by simpa [hΘ0] using hy1)
      (by simpa [hΘ0] using ht)
    simpa [hΘ0] using this
  -- a curve in the strip tangent to the field is an orbit
  have horbit : ∀ γ : ℝ → M × ℝ, (∀ u, (γ u).2 ∈ Icc (0 : ℝ) 1) →
      (∀ u, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ))) (fun u => (u, γ u)) u
        ((1 : ℝ →L[ℝ] ℝ).smulRight (s (u, γ u)))) →
      ∀ u ∈ Ioo (-1 : ℝ) 2, Θ u (0, γ 0) = (u, γ u) := by
    intro γ hγh hγ u hu
    have hint : IsMIntegralCurveOn (fun u => (u, γ u)) V (Ioo (-1 : ℝ) 2) := by
      intro u hu
      have := (hγ u).hasMFDerivWithinAt (s := Ioo (-1 : ℝ) 2)
      have hVs : V (u, γ u) = s (u, γ u) := by
        show (χ u * χ (γ u).2) • s (u, γ u) = _
        rw [hχ1 u ⟨hu.1.le, hu.2.le⟩, hχh _ (hγh u), mul_one, one_smul]
      rwa [← hVs] at this
    exact (hΘuniq _ (-1) 2 (by norm_num) hint u hu).symm
  -- the isotopy
  let π₁ : ℝ × (M × ℝ) → M × unitInterval := fun y => (y.2.1, projIcc 0 1 zero_le_one y.2.2)
  have hπ : ∀ (f : ℝ × (M × unitInterval) → ℝ × (M × ℝ)), ContMDiff (𝓘(ℝ, ℝ).prod (I.prod (𝓡∂ 1)))
        (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ))) ∞ f → (∀ z, (f z).2.2 ∈ Icc (0 : ℝ) 1) →
      ContMDiff (𝓘(ℝ, ℝ).prod (I.prod (𝓡∂ 1))) (I.prod (𝓡∂ 1)) ∞ (π₁ ∘ f) := fun f hf hfh =>
    Manifold.contMDiff_prodMk_projIcc (contMDiff_fst.comp (contMDiff_snd.comp hf))
      (contMDiff_snd.comp (contMDiff_snd.comp hf)) hfh
  have hmem : ∀ (a : ℝ) (p : M × unitInterval), (((a, e p) : ℝ × (M × ℝ))).2.2 ∈ Icc (0 : ℝ) 1 :=
    fun a p => p.2.2
  have hfwd : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod (𝓡∂ 1))) (I.prod (𝓡∂ 1)) ∞
      (π₁ ∘ fun z : ℝ × (M × unitInterval) => Θ (Real.smoothTransition z.1) (0, e z.2)) :=
    hπ _ (hΘ.comp ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk
      (contMDiff_const.prodMk (he.comp contMDiff_snd)))) fun z => hstrip _ (hmem 0 z.2) _
  have hbwd : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod (𝓡∂ 1))) (I.prod (𝓡∂ 1)) ∞
      (π₁ ∘ fun z : ℝ × (M × unitInterval) =>
        Θ (-Real.smoothTransition z.1) (Real.smoothTransition z.1, e z.2)) :=
    hπ _ (hΘ.comp (((Real.smoothTransition.contDiff.neg.contMDiff).comp contMDiff_fst).prodMk
      ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk
        (he.comp contMDiff_snd)))) fun z => hstrip _ (hmem _ z.2) _
  have heπ : ∀ y : ℝ × (M × ℝ), y.2.2 ∈ Icc (0 : ℝ) 1 → e (π₁ y) = y.2 := fun y hy =>
    Prod.ext rfl (congrArg Subtype.val (projIcc_of_mem zero_le_one hy))
  have hπe : ∀ (a : ℝ) (p : M × unitInterval), π₁ (a, e p) = p := fun a p =>
    Prod.ext rfl (Subtype.ext (congrArg Subtype.val (projIcc_val zero_le_one p.2)))
  have hsmall : ∀ u : ℝ, Real.smoothTransition u ∈ Ioo (-1 : ℝ) 2 := fun u =>
    ⟨by linarith [(hσ u).1], by linarith [(hσ u).2]⟩
  let ψ : ℝ → (M × unitInterval) ≃ₘ⟮I.prod (𝓡∂ 1), I.prod (𝓡∂ 1)⟯ (M × unitInterval) := fun u =>
    { toFun := fun p => π₁ (Θ (Real.smoothTransition u) (0, e p))
      invFun := fun p => π₁ (Θ (-Real.smoothTransition u) (Real.smoothTransition u, e p))
      left_inv := fun p => by
        have h1 := htime (0, e p) (Real.smoothTransition u) (hmem 0 p) (by norm_num)
          (by simpa using hsmall u)
        have h2 := heπ (Θ (Real.smoothTransition u) (0, e p)) (hstrip _ (hmem 0 p) _)
        simp only [zero_add] at h1
        dsimp only
        rw [h2, ← show Θ (Real.smoothTransition u) (0, e p) =
          (Real.smoothTransition u, (Θ (Real.smoothTransition u) (0, e p)).2) from Prod.ext h1 rfl,
          ← hΘadd, neg_add_cancel, hΘ0, hπe]
      right_inv := fun p => by
        have h1 := htime (Real.smoothTransition u, e p) (-Real.smoothTransition u) (hmem _ p)
          (hsmall u) (by simp)
        have h2 := heπ (Θ (-Real.smoothTransition u) (Real.smoothTransition u, e p))
          (hstrip _ (hmem _ p) _)
        simp only [add_neg_cancel] at h1
        dsimp only
        rw [h2, ← show Θ (-Real.smoothTransition u) (Real.smoothTransition u, e p) =
          ((0 : ℝ), (Θ (-Real.smoothTransition u) (Real.smoothTransition u, e p)).2) from
            Prod.ext h1 rfl, ← hΘadd, add_neg_cancel, hΘ0, hπe]
      contMDiff_toFun := hfwd.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hbwd.comp (contMDiff_const.prodMk contMDiff_id) }
  refine ⟨ψ, hfwd, Diffeomorph.ext fun p => ?_, fun i t => ?_, δ, hδ0, fun u p hp => ?_⟩
  · show π₁ (Θ (Real.smoothTransition 0) (0, e p)) = p
    rw [Real.smoothTransition.zero, hΘ0, hπe]
  · have h := horbit (fun u => G u i t) (fun u => ⟨(h01 _ i t).1.le, (h01 _ i t).2.le⟩)
      (fun u => ?_) 1 (by norm_num)
    · show π₁ (Θ (Real.smoothTransition 1) (0, e (F 0 i t))) = F 1 i t
      have h' : Θ 1 (0, e (F (Real.smoothTransition 0) i t)) =
          (1, e (F (Real.smoothTransition 1) i t)) := h
      rw [Real.smoothTransition.zero, Real.smoothTransition.one] at h'
      rw [Real.smoothTransition.one, h', hπe]
    · have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ)) (fun u' => G u' i t) u :=
        ((hG i).comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
      have e' : (ContinuousLinearMap.id ℝ ℝ).prod
          (mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ)) (fun u' => G u' i t) u : ℝ →L[ℝ] E × ℝ) =
          (1 : ℝ →L[ℝ] ℝ).smulRight (s (u, G u i t) : ℝ × (E × ℝ)) :=
        id_prod_eq_smulRight (E := E × ℝ) (hs1 _) (hs2 u i t)
      exact e' ▸ (hasMFDerivAt_id u).prodMk hd.hasMFDerivAt
  · have h := horbit (fun _ => e p) (fun _ => p.2.2) (fun v => ?_) (Real.smoothTransition u)
      (hsmall u)
    · show π₁ (Θ (Real.smoothTransition u) (0, e p)) = p
      rw [h, hπe]
    · have e' : (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E × ℝ) =
          (1 : ℝ →L[ℝ] ℝ).smulRight (s (v, e p) : ℝ × (E × ℝ)) :=
        id_prod_eq_smulRight (E := E × ℝ) (hs1 _) (hs3 v (e p) hp)
      exact e' ▸ (hasMFDerivAt_id v).prodMk
        (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := I.prod 𝓘(ℝ)) (e p) v)

end Knot.Link
