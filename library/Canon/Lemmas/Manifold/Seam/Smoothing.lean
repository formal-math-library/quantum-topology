/-
A parametrisation of a surface that is smooth on each side of a line becomes a local
diffeomorphism along the line after a correction on one side.
-/
import Canon.Lemmas.Analysis.LineGerm.HalfPlane
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.Lemmas.Manifold.Seam.Collar

/-!
# Smoothing a parametrisation along a seam

Let `q` be a homeomorphism from an open set of the plane `ℝ × ℝ`, containing the line `t = 0`,
onto an open set of a surface `M`.  Suppose that `q` is smooth with bijective differential on
the part `t ≤ 0` of its domain and on the part `0 ≤ t`, both up to the line, and that the points
of the image of the line are interior points of `M`.  In general `q` is not smooth across the
line: the two sides need not fit together even to the first order.

`Manifold.Seam.exists_homeomorph_isLocalDiffeomorphAt` corrects `q` on one side: there is a
diffeomorphism `H` of the plane, equal to the identity outside any given neighbourhood of the
line and at the points of the line, and preserving the two half-planes, such that the map equal
to `q` on `t < 0` and to `q ∘ H⁻¹` on `0 ≤ t` is a local diffeomorphism at every point of the
line.

The proof inverts `q` on the side `t ≤ 0` by a smooth map `c` from `M` to the plane
(`Manifold.Seam.exists_contMDiffOn_leftInverse`).  Then `c ∘ q` is the identity on `t ≤ 0`, it is
smooth on `0 ≤ t` up to the line, and it maps the side `0 < t` to itself near the line, because
`c` is injective near the image of the line.  So `c ∘ q` agrees on `0 ≤ t`, near the line, with a
diffeomorphism `H` of the plane supported near the line
(`LineGerm.exists_homeomorph_of_contDiffOn`), and `c` composed with the corrected map is the
identity near the line.
-/

open scoped ContDiff Topology Manifold
open Set

namespace Manifold.Seam

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

/-- The closed upper half-plane is convex. -/
theorem convex_setOf_snd_nonneg : Convex ℝ {p : ℝ × ℝ | 0 ≤ p.2} :=
  convex_halfSpace_ge (LinearMap.snd ℝ ℝ ℝ).isLinear 0

/-- **Smoothing a parametrisation along a seam.**  Let `q` be a homeomorphism from an open set
of the plane, containing the line `t = 0`, onto an open set of a surface, which is smooth with
bijective differential on the part `t ≤ 0` of its domain and, along the line, on the part
`0 ≤ t`, and which sends the line to interior points.  Then there is a homeomorphism `H` of the
plane, smooth with smooth inverse, equal to the identity outside a given neighbourhood `V` of the
line and at the points of the line, and preserving the two half-planes, such that the map equal
to `q ∘ H⁻¹` on `0 ≤ t` and to `q` on `t < 0` is a local diffeomorphism at every point of the
line. -/
theorem exists_homeomorph_isLocalDiffeomorphAt (q : OpenPartialHomeomorph (ℝ × ℝ) M)
    (hline : ∀ s : ℝ, (s, (0 : ℝ)) ∈ q.source)
    (hlow : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ q (q.source ∩ {p | p.2 ≤ 0}))
    (hup : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ q (q.source ∩ {p | 0 ≤ p.2}))
    (hlowbij : ∀ p ∈ q.source, p.2 ≤ 0 → Function.Bijective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) q (q.source ∩ {p | p.2 ≤ 0}) p))
    (hupbij : ∀ s : ℝ, Function.Bijective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) q (q.source ∩ {p | 0 ≤ p.2}) (s, 0)))
    (hint : ∀ s : ℝ, (𝓡∂ 2).IsInteriorPoint (q (s, 0)))
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) (hVline : ∀ s : ℝ, (s, (0 : ℝ)) ∈ V) :
    ∃ H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ H.symm ∧ (∀ p ∉ V, H p = p) ∧
      (∀ p : ℝ × ℝ, SignType.sign (H p).2 = SignType.sign p.2) ∧
      (∀ s : ℝ, H (s, 0) = (s, 0)) ∧
      ∀ s : ℝ, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞
        (fun p : ℝ × ℝ => if 0 ≤ p.2 then q (H.symm p) else q p) (s, 0) := by
  obtain ⟨c, hc, hcq⟩ := exists_contMDiffOn_leftInverse q hlow hlowbij
  have hcat : ∀ y ∈ q.target, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ c y := fun y hy =>
    (hc y hy).contMDiffAt (q.open_target.mem_nhds hy)
  have hcd : ∀ s : ℝ, MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) c (q (s, 0)) := fun s =>
    (hcat _ (q.map_source (hline s))).mdifferentiableAt (by simp)
  -- the differential of `c` along the image of the line
  have hcbij : ∀ s : ℝ, Function.Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) c (q (s, 0))) := by
    intro s
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (q.source ∩ {p : ℝ × ℝ | p.2 ≤ 0}) (s, 0) := by
      rw [inter_comm]
      exact ((uniqueDiffOn_setOf_snd_nonpos.inter q.open_source) (s, 0)
        ⟨le_refl (0 : ℝ), hline s⟩).uniqueMDiffWithinAt
    have hqd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) q (q.source ∩ {p | p.2 ≤ 0}) (s, 0) :=
      (hlow _ ⟨hline s, le_refl (0 : ℝ)⟩).mdifferentiableWithinAt (by simp)
    have h1 := mfderiv_comp_mfderivWithin (s, (0 : ℝ)) (hcd s) hqd hu
    have h2 := mfderivWithin_congr (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (f₁ := c ∘ q)
      (f := id) (s := q.source ∩ {p : ℝ × ℝ | p.2 ≤ 0}) (x := (s, (0 : ℝ)))
      (fun p hp => hcq p hp.1 hp.2) (hcq _ (hline s) (le_refl (0 : ℝ)))
    have h3 : Function.Bijective ((mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) c (q (s, 0))) ∘
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) q (q.source ∩ {p | p.2 ≤ 0}) (s, 0))) := by
      have h4 : ((mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) c (q (s, 0))) ∘
          (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) q (q.source ∩ {p | p.2 ≤ 0}) (s, 0))) = id := by
        funext v
        have e1 := DFunLike.congr_fun h1 v
        have e2 := DFunLike.congr_fun h2 v
        have e3 := DFunLike.congr_fun (mfderivWithin_id hu) v
        exact e1.symm.trans (e2.trans e3)
      rw [h4]
      exact Function.bijective_id
    exact (Function.Bijective.of_comp_iff _ (hlowbij _ (hline s) (le_refl (0 : ℝ)))).1 h3
  have hcloc : ∀ s : ℝ, IsLocalDiffeomorphAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ c (q (s, 0)) := fun s =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) (hint s)
      (by
        filter_upwards [q.open_target.mem_nhds (q.map_source (hline s))] with y hy
        exact hcat y hy)
      (hcbij s)
  -- the map `c ∘ q`
  set G : ℝ × ℝ → ℝ × ℝ := fun p => c (q p) with hGdef
  have hG : ContDiffOn ℝ ∞ G (q.source ∩ {p | 0 ≤ p.2}) := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact hc.comp hup fun p hp => q.map_source hp.1
  have hG0 : ∀ s : ℝ, G (s, 0) = (s, 0) := fun s => hcq _ (hline s) (le_refl (0 : ℝ))
  have hGpos : ∀ s : ℝ, 0 < (fderivWithin ℝ G {p | 0 ≤ p.2} (s, 0) (0, 1)).2 := by
    intro s
    set x : ℝ × ℝ := (s, 0) with hx
    have hxU : x ∈ {p : ℝ × ℝ | 0 ≤ p.2} := le_refl (0 : ℝ)
    have hmem : q.source ∩ {p : ℝ × ℝ | 0 ≤ p.2} ∈ 𝓝[{p : ℝ × ℝ | 0 ≤ p.2}] x :=
      Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (q.open_source.mem_nhds (hline s)))
        self_mem_nhdsWithin
    set L := fderivWithin ℝ G {p : ℝ × ℝ | 0 ≤ p.2} x with hL
    have hGd : HasFDerivWithinAt G L {p : ℝ × ℝ | 0 ≤ p.2} x :=
      (((hG x ⟨hline s, hxU⟩).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
        hmem).hasFDerivWithinAt
    -- the derivative is bijective
    have hLbij : Function.Bijective L := by
      have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (q.source ∩ {p : ℝ × ℝ | 0 ≤ p.2}) x := by
        rw [inter_comm]
        exact ((LineGerm.uniqueDiffOn_setOf_snd_nonneg.inter q.open_source) x
          ⟨hxU, hline s⟩).uniqueMDiffWithinAt
      have hqd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) q (q.source ∩ {p | 0 ≤ p.2}) x :=
        (hup _ ⟨hline s, hxU⟩).mdifferentiableWithinAt (by simp)
      have h1 := mfderiv_comp_mfderivWithin x (hcd s) hqd hu
      have h2 : L = mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (c ∘ q)
          (q.source ∩ {p | 0 ≤ p.2}) x := by
        rw [mfderivWithin_eq_fderivWithin, hL, inter_comm,
          fderivWithin_inter (q.open_source.mem_nhds (hline s))]
        rfl
      rw [h2, h1]
      exact (hcbij s).comp (hupbij s)
    -- the derivative fixes the direction of the line
    have hL1 : L (1, 0) = (1, 0) := by
      have h1 : HasDerivWithinAt (fun s' : ℝ => ((s', (0 : ℝ)) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ))
          univ s :=
        ((hasDerivAt_id' s).prodMk (hasDerivAt_const s (0 : ℝ))).hasDerivWithinAt
      have h2 := hGd.comp_hasDerivWithinAt (f := fun s' : ℝ => ((s', (0 : ℝ)) : ℝ × ℝ)) s h1
        (fun s' _ => le_refl (0 : ℝ))
      rw [hasDerivWithinAt_univ] at h2 h1
      have h3 : (G ∘ fun s' : ℝ => ((s', (0 : ℝ)) : ℝ × ℝ)) =
          fun s' : ℝ => ((s', (0 : ℝ)) : ℝ × ℝ) :=
        funext fun s' => hG0 s'
      rw [h3] at h2
      exact h2.unique h1
    -- `G` maps the upper half-plane to itself near the line
    have hmin : IsLocalMinOn (fun p => (G p).2) {p : ℝ × ℝ | 0 ≤ p.2} x := by
      obtain ⟨U', hU', hinj⟩ := (hcloc s).exists_injOn
      have hN : q.source ∩ q ⁻¹' U' ∈ 𝓝 x :=
        Filter.inter_mem (q.open_source.mem_nhds (hline s))
          ((q.continuousAt (hline s)).preimage_mem_nhds hU')
      have hGc : ContinuousWithinAt G {p : ℝ × ℝ | 0 ≤ p.2} x :=
        ((hG x ⟨hline s, hxU⟩).continuousWithinAt).mono_of_mem_nhdsWithin hmem
      have hN' : q.source ∩ q ⁻¹' U' ∈ 𝓝 (G x) := by
        rw [hG0]
        exact hN
      filter_upwards [hGc.eventually hN', mem_nhdsWithin_of_mem_nhds hN, self_mem_nhdsWithin]
        with p hGp hp hpU
      change (G x).2 ≤ (G p).2
      rw [hG0]
      by_contra hneg
      have hneg' : (G p).2 < 0 := not_le.1 hneg
      have h1 : c (q (G p)) = G p := hcq _ hGp.1 hneg'.le
      have h2 : q (G p) = q p := hinj hGp.2 hp.2 h1
      have h3 : G p = p := q.injOn hGp.1 hp.1 h2
      rw [h3] at hneg'
      exact absurd hpU (not_le.2 hneg')
    have hnonneg : 0 ≤ (L (0, 1)).2 := by
      have hder : HasFDerivWithinAt (fun p => (G p).2)
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp L) {p : ℝ × ℝ | 0 ≤ p.2} x :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasFDerivWithinAt x hGd
      have hcone : ((0 : ℝ), (1 : ℝ)) ∈ posTangentConeAt {p : ℝ × ℝ | 0 ≤ p.2} x := by
        refine mem_posTangentConeAt_of_segment_subset ?_
        refine convex_setOf_snd_nonneg.segment_subset hxU ?_
        change (0 : ℝ) ≤ (x + (0, 1)).2
        simp [hx]
      exact hmin.hasFDerivWithinAt_nonneg hder hcone
    refine lt_of_le_of_ne hnonneg fun h0 => ?_
    have h1 : L (0, 1) = L ((L (0, 1)).1, 0) := by
      have h2 : ((L (0, 1)).1, (0 : ℝ)) = (L (0, 1)).1 • ((1 : ℝ), (0 : ℝ)) := by
        ext <;> simp
      rw [h2, map_smul, hL1]
      ext
      · simp
      · simp [← h0]
    have h3 := congrArg Prod.snd (hLbij.1 h1)
    simp at h3
  -- the correction
  obtain ⟨H, O, hH, hHs, hO, hOline, hHG, hHV, hHsign⟩ :=
    LineGerm.exists_homeomorph_of_contDiffOn q.open_source hline hG hG0 hGpos hV hVline
  have hHline : ∀ p : ℝ × ℝ, p.2 = 0 → H.symm p = p := by
    intro p hp
    obtain ⟨s, t⟩ := p
    obtain rfl : t = 0 := hp
    rw [H.symm_apply_eq, hHG _ (hOline s) (le_refl (0 : ℝ)), hG0]
  have hHnonneg : ∀ p : ℝ × ℝ, 0 ≤ p.2 → 0 ≤ (H.symm p).2 := by
    intro p hp
    have h := hHsign (H.symm p)
    rw [H.apply_symm_apply] at h
    rw [← sign_nonneg_iff, ← h, sign_nonneg_iff]
    exact hp
  refine ⟨H, hH, hHs, hHV, hHsign, fun s => (H.symm_apply_eq.1 (hHline (s, 0) rfl)).symm,
    fun s => ?_⟩
  set x : ℝ × ℝ := (s, 0) with hx
  set Q : ℝ × ℝ → M := fun p => if 0 ≤ p.2 then q (H.symm p) else q p with hQ
  have hQx : Q x = q x := by
    simp only [hQ, hx, le_refl, if_true, hHline (s, 0) rfl]
  -- the corrected map is continuous at the point
  have hQc : ContinuousAt Q x := by
    have hcont : Continuous fun p : ℝ × ℝ => if (0 : ℝ) ≤ p.2 then H.symm p else p :=
      Continuous.if_le H.symm.continuous continuous_id continuous_const continuous_snd
        fun p hp => hHline p hp.symm
    have hQeq : Q = q ∘ fun p : ℝ × ℝ => if (0 : ℝ) ≤ p.2 then H.symm p else p := by
      funext p
      simp only [hQ, Function.comp_apply]
      split_ifs <;> rfl
    rw [hQeq]
    refine ContinuousAt.comp ?_ hcont.continuousAt
    simp only [hx, le_refl, if_true, hHline (s, 0) rfl]
    exact q.continuousAt (hline s)
  -- `c` inverts the corrected map near the point
  have hcQ : (c ∘ Q) =ᶠ[𝓝 x] id := by
    have hN : H.symm ⁻¹' O ∩ q.source ∈ 𝓝 x :=
      Filter.inter_mem (H.symm.continuous.continuousAt.preimage_mem_nhds
        (hO.mem_nhds (by rw [hHline x rfl]; exact hOline s)))
        (q.open_source.mem_nhds (hline s))
    filter_upwards [hN] with p hp
    simp only [Function.comp_apply, hQ, id]
    split_ifs with h0
    · have h1 := hHG (H.symm p) hp.1 (hHnonneg p h0)
      rw [H.apply_symm_apply] at h1
      exact h1.symm
    · exact hcq p hp.2 (not_le.1 h0).le
  have hg : IsLocalDiffeomorphAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ c (Q x) := by
    rw [hQx]
    exact hcloc s
  have hid : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (c ∘ Q) x :=
    Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((Diffeomorph.refl 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ∞).isLocalDiffeomorph x) hcQ.symm
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (hg.localInverse ∘ (c ∘ Q)) x :=
    IsLocalDiffeomorphAt.comp _ _ hid hg.localInverse_isLocalDiffeomorphAt
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h1 ?_
  filter_upwards [hQc.eventually hg.localInverse_eventuallyEq_left] with z hz
  exact hz

end Manifold.Seam
