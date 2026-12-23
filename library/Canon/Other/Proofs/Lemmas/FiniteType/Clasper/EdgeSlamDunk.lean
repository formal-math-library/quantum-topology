import Canon.Other.Proofs.FiniteType.Clasper.Surgery
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.ArmChart
import Canon.Other.Proofs.Lemmas.FiniteType.ClasperClasp.ClaspTube
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ThinGluing

/-!
# The slam-dunk at an edge of a clasper

When the component of one half of an edge bounds, inside the boxes of the discs of its hairpins,
a disc missing a closed set `A`, surgery on the two components of the edge gives the manifold
back by a map which is the identity near `A` and outside the neighbourhood of the clasper.

## Main results

* `Canon.GraphClasper.exists_edgeSlamDunk`
-/

noncomputable section

open Set Topology Function
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon

open Clasper
open UnknotTube (V)
open ClasperCharts (flipLinear flipLinear_apply)

namespace Clasper

/-- The tube about either oval around the disc of the other one. -/
theorem exists_ovalPairTube (b : Bool) {O : Set V} (hO : IsOpen O) (hA : oval b ⊆ O)
    (hB : ovalDisc (!b) ⊆ O) :
    ∃ Φ : Circle × ℂ → V, IsOrientedTube (standardOrientation 3) (oval b) Φ ∧ range Φ ⊆ O ∧
      (∀ z (t : ℝ), endCoord true b (Φ (z, (t : ℂ))) 2 = 0) ∧
      (∀ w : ℂ, endCoord true (!b) (Φ (1, w)) 2 = 0) ∧
      range (fun u : Circle => Φ (1, (u : ℂ))) = oval (!b) := by
  obtain ⟨hl, hr⟩ := oval_eq
  have hdisc : ∀ x : V, x 1 = 0 → x 0 ∈ Icc (-3 / 2 : ℝ) (23 / 2) → |x 2| ≤ 1 →
      x ∈ ovalDisc true := fun x h1 h0 h2 => by
    refine ⟨by simpa [endCoord] using h1, ?_, by simpa [endCoord] using h2⟩
    show (10 : ℝ) - x 0 ∈ Icc _ _
    exact ⟨by linarith [h0.2], by linarith [h0.1]⟩
  cases b
  · obtain ⟨Φ, hΦ, hΦO, hre, hone, hcirc⟩ := ClaspModel.exists_claspTube hO (hl ▸ hA)
      fun x h1 h0 h2 => hB (hdisc x h1 h0 h2)
    exact ⟨Φ, hl.symm ▸ hΦ, hΦO, fun z t => by simpa [endCoord] using hre z t,
      fun w => by simpa [endCoord] using hone w, hr.symm ▸ hcirc⟩
  · have hflip : ∀ x : V, flipLinear (flipLinear x) = x := fun x => by
      ext i; fin_cases i <;> simp [flipLinear_apply]
    obtain ⟨Φ, hΦ, hΦO, hre, hone, hcirc⟩ :=
      ClaspModel.exists_claspTube (hO.preimage flipLinear.continuous)
        (fun x hx => hA (hr ▸ mem_image_of_mem _ hx)) fun x h1 h0 h2 => hB <| by
          show endCoord true false (flipLinear x) 2 = 0 ∧ _ ∧ _
          rw [endCoord_flipLinear]
          exact hdisc x h1 h0 h2
    have hT := hΦ.comp_of_subset (o₁ := standardOrientation 3) (ψ := flipLinear) (subset_univ _)
      flipLinear.injective.injOn (fun p _ => flipLinear.toDiffeomorph.isLocalDiffeomorph p)
      fun p _ => ClaspModel.preserves_flipLinear p
    have hc : coreCircle (flipLinear ∘ Φ) = oval true := by
      rw [hr, ClaspModel.rightOval, ← hΦ.range_core, coreCircle, ← range_comp]; rfl
    refine ⟨flipLinear ∘ Φ, hc ▸ hT, range_subset_iff.2 fun q => hΦO (mem_range_self q),
      fun z t => ?_, fun w => ?_, ?_⟩
    · rw [comp_apply, endCoord_flipLinear]; simpa [endCoord] using hre z t
    · rw [comp_apply, endCoord_flipLinear]; simpa [endCoord] using hone w
    · show range (flipLinear ∘ fun u : Circle => Φ (1, (u : ℂ))) = oval false
      rw [range_comp, hcirc, hl, ClaspModel.rightOval, image_image]
      simp [hflip]

end Clasper

namespace SlamDunk

/-- The two knots of the slam-dunk and their real annuli. -/
theorem pairTube_props :
    (∀ z, pairTube false (z, 0) = (z, 0) ∧ pairTube true (z, 0) = (1, (z : ℂ))) ∧
      (∀ z (t : ℝ), ∃ s : ℝ, pairTube false (z, (t : ℂ)) = (z, (s : ℂ))) ∧
      (∀ z (t : ℝ), (pairTube true (z, (t : ℂ))).1 = 1) ∧
      ∀ c q, ‖(pairTube c q).2‖ ≤ 2 := by
  refine ⟨fun z => ⟨?_, ?_⟩, fun z t => ?_, fun z t => ?_, fun c q => ?_⟩
  · simp [pairTube, coreTube, BorromeanTubes.squeeze_zero]
  · simp [pairTube, meridianTube, BorromeanTubes.squeeze_zero, exchangeCircles]
  · obtain ⟨s, hs⟩ := exists_squeeze_ofReal (1 / 4) t
    exact ⟨s, by simp only [pairTube, coreTube, hs]⟩
  · obtain ⟨s, hs⟩ := exists_squeeze_ofReal (1 / 4) t
    have hn := norm_squeeze (t : ℂ)
    rw [hs, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hn
    simp only [pairTube, meridianTube, exchangeCircles, Complex.conj_ofReal, hs]
    rw [show (1 : ℂ) + (s : ℂ) = ((1 + s : ℝ) : ℂ) by push_cast; rfl,
      Complex.arg_ofReal_of_nonneg (by linarith), Circle.exp_zero]
  · cases c
    · exact (norm_squeeze _).le.trans (by norm_num)
    · show ‖(exchangeCircles _).2‖ ≤ 2
      rw [norm_exchangeCircles_snd]
      exact (norm_add_le _ _).trans
        (by linarith [norm_squeeze (starRingEnd ℂ q.2), norm_one (α := ℂ)])

end SlamDunk

namespace GraphClasper

open SlamDunk (pairTube)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {o : ManifoldOrientation (𝓡 3) M} {G : GraphClasper o}

/-- The slam-dunk at an edge `e` in a given tube about the oval of the half `b`, which avoids
`A`: the half `b` is the knot, the other half its meridian, and in the tube the map is the
exchange of circles conjugating the shift `g` of the disc. -/
theorem exists_edgeSlamDunk_of_tube (e : Fin G.numEdges) (b : Bool)
    (hv : (G.attach (e, false)).1 ≠ (G.attach (e, true)).1) {A : Set M}
    {Φ : Circle × ℂ → V} (hΦ : IsOrientedTube (standardOrientation 3) (oval b) Φ)
    (hΦO : range Φ ⊆ G.armDomain e ∩ G.armChart e ⁻¹' Aᶜ)
    (hre : ∀ z (t : ℝ), endCoord true b (Φ (z, (t : ℂ))) 2 = 0)
    (hone : ∀ w : ℂ, endCoord true (!b) (Φ (1, w)) 2 = 0)
    (hcirc : range (fun u : Circle => Φ (1, (u : ℂ))) = oval (!b))
    {g : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ} {R : ℝ} (hR : 2 ≤ R) (hg : ∀ x, ‖x‖ ≤ 2 → g x = x - 1)
    (hfar : ∀ x, R ≤ ‖x‖ → g x = x) :
    ∃ (τ σ : Bool → Circle × ℂ → M) (ψ : M → M) (K : Set M),
      IsFramedSurgeryGluing o o τ σ ψ ∧ IsCompact K ∧ K ⊆ G.armChart e '' range Φ ∧
      K ⊆ interior G.region ∧ Disjoint K A ∧ (∀ p ∉ K, ψ p = p) ∧
      (∀ q, ψ (G.armChart e (Φ q)) = G.armChart e (Φ (SlamDunk.shiftMap g q))) ∧
      ∀ c, range (τ c) ⊆ K ∧ coreCircle (τ c) = G.halfEdgeImage (e, c) hairpin ∧
        ∀ z (t : ℝ), τ c (z, (t : ℂ)) ∈ G.halfEdgeImage (e, c) framingPlane := by
  set ch := G.armChart e
  set U := G.armDomain e
  have hU : range Φ ⊆ U := hΦO.trans inter_subset_left
  have hT := hΦ.comp_of_subset (o₁ := o) hU (armChart_injOn hv)
    (fun _ hx => isLocalDiffeomorphAt_armChart hv hx) fun _ hx => (armChart_smooth hx).2
  set Ψ : Circle × ℂ → M := ch ∘ Φ
  obtain ⟨ψ, h, hψΨ, hfix⟩ := SlamDunk.exists_isFramedSurgeryGluing_shiftMap hT hR hg hfar
  obtain ⟨hzero, hreal, hmer, hnorm⟩ := SlamDunk.pairTube_props
  set K : Set M := Ψ '' {q | ‖q.2‖ ≤ R}
  have hK : IsCompact K := by
    have : {q : Circle × ℂ | ‖q.2‖ ≤ R} = univ ×ˢ Metric.closedBall (0 : ℂ) (R) := by
      ext q; simp
    exact (this ▸ isCompact_univ.prod (isCompact_closedBall _ _)).image
      hT.isOpenEmbedding.continuous
  -- renumber the pair by the halves of the edge
  let sel : Bool ≃ Bool := (show Involutive fun c => xor c b from fun c => by
    cases c <;> cases b <;> rfl).toPerm
  have h' := h.reindex sel
  -- the two cores
  have hΦc : ∀ z, Φ (pairTube (sel b) (z, 0)) = Φ (z, 0) := fun z => by
    rw [show sel b = false by cases b <;> rfl, (hzero z).1]
  have hΦm : ∀ z, Φ (pairTube (sel (!b)) (z, 0)) = Φ (1, (z : ℂ)) := fun z => by
    rw [show sel (!b) = true by cases b <;> rfl, (hzero z).2]
  have hov : ∀ c, range (fun z => Φ (pairTube (sel c) (z, 0))) = oval c := fun c => by
    rcases Bool.eq_or_eq_not c b with rfl | rfl
    · simpa only [hΦc] using hΦ.range_core
    · simpa only [hΦm] using hcirc
  have hplane : ∀ c z (t : ℝ), endCoord true c (Φ (pairTube (sel c) (z, (t : ℂ)))) 2 = 0 :=
    fun c z t => by
      rcases Bool.eq_or_eq_not c b with rfl | rfl
      · obtain ⟨s, hs⟩ := hreal z t
        rw [show sel c = false by cases c <;> rfl, hs]
        exact hre z s
      · rw [show sel (!b) = true by cases b <;> rfl]
        conv_lhs => rw [← Prod.mk.eta (p := pairTube true (z, (t : ℂ))), hmer z t]
        exact hone _
  have hcores : ∀ c, coreCircle (Ψ ∘ pairTube (sel c)) = G.halfEdgeImage (e, c) hairpin :=
    fun c => by
      rw [← armChart_image_oval, ← hov c, ← range_comp]; rfl
  -- thin tubes in the windows of the planes
  obtain ⟨τ, σ, hgl, hrange, hcore', hline⟩ := h'.exists_thin
    (W := fun c => Ψ '' (Φ ⁻¹' ovalWindow c))
    (fun c => hT.isOpenEmbedding.isOpenMap _
      ((isOpen_ovalWindow c).preimage hΦ.isOpenEmbedding.continuous))
    fun c => by
      rintro _ ⟨z, rfl⟩
      exact ⟨_, (oval_subset c (hov c ▸ mem_range_self z)).2, rfl⟩
  refine ⟨τ, σ, ψ, K, hgl, hK, ?_, ?_, ?_, hfix, hψΨ, fun c => ⟨?_, ?_, fun z t => ?_⟩⟩
  · rintro _ ⟨q, -, rfl⟩
    exact mem_image_of_mem _ (mem_range_self q)
  · refine (image_subset_range _ _).trans (interior_maximal ?_ hT.isOpenEmbedding.isOpen_range)
    exact range_subset_iff.2 fun q => armChart_mem_region (hU (mem_range_self q))
  · refine disjoint_left.2 ?_
    rintro _ ⟨q, -, rfl⟩ hq
    exact (hΦO (mem_range_self q)).2 hq
  · rintro _ ⟨p, rfl⟩
    obtain ⟨q, hq⟩ := (hrange c (mem_range_self p)).2
    exact ⟨pairTube (sel c) q, (hnorm _ _).trans hR, hq⟩
  · exact (hcore' c).trans (hcores c)
  · obtain ⟨s, hs⟩ := hline c z t
    obtain ⟨q, hq, hq'⟩ := (hrange c (mem_range_self (z, (t : ℂ)))).1
    rw [hs] at hq'
    rw [hs, ← hq']
    have e' : q = pairTube (sel c) (z, (s : ℂ)) := hT.isOpenEmbedding.injective hq'
    exact armChart_mem_framingPlane (hU (mem_range_self q)) hq (e' ▸ hplane c z s)

/-- The slam-dunk at an edge `e`: the half `b` is the knot, and the other half, whose end has no
hole, is its meridian. -/
theorem exists_edgeSlamDunk (e : Fin G.numEdges) (b : Bool)
    (hv : (G.attach (e, false)).1 ≠ (G.attach (e, true)).1)
    (hk : G.kind (G.attach (e, !b)).1 ≠ .leaf) {A : Set M} (hA : IsClosed A)
    (hcore : Disjoint (G.halfEdgeImage (e, b) hairpin) A)
    (hdisc : Disjoint (G.halfEdgeImage (e, !b) hairpinBox) A) :
    ∃ (τ σ : Bool → Circle × ℂ → M) (ψ : M → M) (K : Set M),
      IsFramedSurgeryGluing o o τ σ ψ ∧ IsCompact K ∧ K ⊆ interior G.region ∧ Disjoint K A ∧
      (∀ p ∉ K, ψ p = p) ∧ ∀ c, range (τ c) ⊆ K ∧
        coreCircle (τ c) = G.halfEdgeImage (e, c) hairpin ∧
        ∀ z (t : ℝ), τ c (z, (t : ℂ)) ∈ G.halfEdgeImage (e, c) framingPlane := by
  set g := G.armChart e
  set U := G.armDomain e
  have hgc : ContinuousOn g U := fun x hx => (armChart_smooth hx).1.continuousAt.continuousWithinAt
  have hO : IsOpen (U ∩ g ⁻¹' Aᶜ) := hgc.isOpen_inter_preimage (G.isOpen_armDomain e)
    hA.isOpen_compl
  obtain ⟨Φ, hΦ, hΦO, hre, hone, hcirc⟩ := exists_ovalPairTube b hO
    (fun x hx => ⟨oval_subset_armDomain b hx, fun h => disjoint_left.1 hcore
      (armChart_image_oval (G := G) (e := e) b ▸ mem_image_of_mem g hx) h⟩)
    fun x hx => ⟨mem_armDomain hx fun h => absurd h hk, fun h => disjoint_left.1 hdisc
      (armChart_image_ovalDisc hk (mem_image_of_mem g hx)) h⟩
  obtain ⟨d, R, hR, hd, -, hfar, -⟩ := SlamDunk.exists_discShift
  obtain ⟨τ, σ, ψ, K, h, hK, -, hKreg, hKA, hfix, -, hτ⟩ :=
    G.exists_edgeSlamDunk_of_tube e b hv hΦ hΦO hre hone hcirc hR hd hfar
  exact ⟨τ, σ, ψ, K, h, hK, hKreg, hKA, hfix, hτ⟩

end GraphClasper

end Canon
