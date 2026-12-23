/-
Along tangles with inverse images in the pieces run bands which cross the cuts vertically.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Links5.Proofs.StatedCut.Level
import Canon.Lemmas.Links5.Proofs.StatedCut.Straighten
import Canon.Lemmas.Skein.Wall.HeightShear
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Lift.Existence

/-!
# Tangles which are cut into tangles of the pieces

Along a tangle of framed curves with an inverse image in the pieces of a cut surface run bands which
cross the cuts vertically.

## Main results

* `Links5.exists_isAlong_isVerticalCrossing`: the bands.
-/

open Set Canon Function
open Canon.Skein (LevelBand FramedPoint IsAdmissible IsTangle Strands TangleClass times
  thickeningModel)
open Skein (connectedComponentIn_iUnion_eq_of_isPreconnected)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5

variable {S : MarkedSurface} {G : SurfaceGluing S} {b : Fin G.numCuts → LevelBand S.punctured}

section Strands

variable {n m : ℕ} {γ : Strands S.punctured n m}

/-- The strands of an admissible tangle cross the cuts transversally. -/
theorem isTransverseAtB_of_isAdmissible (hb : Pairwise (Disjoint on fun e => (b e).range))
    (hzero : ∀ c, (b c).strip 0 0 =
      (Subtype.val : S.punctured → S.carrier) ⁻¹' (G.cutArc c).inner)
    (hγ : IsTangle γ) (h : IsAdmissible b (fun _ => 0) γ) {k : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ times k) (hW : (γ k s).proj.1 ∈ G.offCutᶜ) :
    Skein.IsTransverseAtB (𝓡∂ 2) G.offCutᶜ (fun u => (γ k u).proj.1) s := by
  have hin := hγ.mem_innerTimes hs
    (SurfaceGluing.isInteriorPoint_of_notMem_offCut (SurfaceGluing.mem_offCut_of_cutBands hzero) hW)
  rw [offCut_compl_eq hzero] at hW ⊢
  obtain ⟨e, he⟩ := mem_iUnion.1 hW
  have hr := (b e).strip_subset_range 0 0 he
  refine ⟨(b e).range, (b e).isOpen_range.mem_nhds hr, (b e).level, contMDiffOn_level (b e), ?_, _,
    SurfaceGluing.mfderiv_level_ne_zero hγ (h e).transverse hin he, ?_⟩
  · rw [← strip_inter_range]
    ext z
    refine ⟨fun ⟨hz, hz'⟩ => ⟨?_, hz'⟩, fun ⟨hz, hz'⟩ => ⟨mem_iUnion.2 ⟨e, hz⟩, hz'⟩⟩
    obtain ⟨e', he'⟩ := mem_iUnion.1 hz
    obtain rfl : e' = e := by_contra fun hne =>
      (hb hne).notMem_of_mem_left ((b e').strip_subset_range 0 0 he') hz'
    exact he'
  · have hx : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) (fun u => (γ k u).proj.1) s :=
      (contMDiffAt_fst.comp s (Canon.Skein.contMDiffAt_proj_comp (hγ.contMDiffAt hin)))
        |>.mdifferentiableAt (n := ∞) (by simp)
    have hl := SurfaceGluing.mdifferentiableAt_level hr
    have h2 := (hl.comp s hx).differentiableAt.hasDerivAt
    rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv, mfderiv_comp s hl hx] at h2
    exact h2

variable {c : Fin n → ℝ × ℝ → S.punctured × ℝ} {a : Fin m → ℝ × ℝ → S.punctured × ℝ}

/-- The cores of bands along an admissible tangle are in good position. -/
theorem isCoreGood_of_isAdmissible (o : Manifold.Orientation (𝓡∂ 2) S.punctured)
    (hb : Pairwise (Disjoint on fun e => (b e).range))
    (hzero : ∀ c, (b c).strip 0 0 =
      (Subtype.val : S.punctured → S.carrier) ⁻¹' (G.cutArc c).inner)
    (hγ : IsTangle γ) (h : IsAdmissible b (fun _ => 0) γ)
    (hg : Skein.KRel.IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary S.punctured) c a)
    (hcore : ∀ k, ∀ s ∈ times k, Skein.KRel.core c a k s = (γ k s).proj) :
    Skein.KRel.IsCoreGood o G.offCutᶜ c a := by
  refine ⟨fun e ψ hψ k s hs hsrc h0 => ?_, fun k k' s hs s' hs' hW hW' hcomp hh => ?_⟩
  · have hW : (γ k s).proj.1 ∈ G.offCutᶜ := hcore k s hs ▸ (hψ.mem_wall_iff _ hsrc).2 h0
    have hin := hγ.mem_innerTimes hs
      (SurfaceGluing.isInteriorPoint_of_notMem_offCut (SurfaceGluing.mem_offCut_of_cutBands hzero)
        hW)
    have hev : (fun u => (Skein.KRel.core c a k u).1) =ᶠ[𝓝 s] fun u => (γ k u).proj.1 := by
      filter_upwards [(Canon.Skein.isOpen_innerTimes k).mem_nhds hin] with u hu
      rw [hcore k u (Canon.Skein.innerTimes_subset_times k hu)]
    obtain ⟨U, hU, φ, hφ, hWU, d, hd, hder⟩ :=
      isTransverseAtB_of_isAdmissible hb hzero hγ h hs hW
    exact hψ.deriv_chart_zero_ne_zero_of_isTransverseAtB
      (γ := fun s' => (Skein.KRel.core c a k s').1) hsrc h0
      (continuous_fst.continuousAt.comp (hψ.contMDiffAt_core hg hs hsrc).continuousAt)
      (hψ.differentiableAt_chart_core hg hs hsrc)
      ⟨U, by simpa only [hcore k s hs] using hU, φ, hφ, hWU, d, hd,
        hder.congr_of_eventuallyEq (hev.fun_comp φ)⟩
  · rw [hcore k s hs] at hW hcomp hh
    rw [hcore k' s' hs'] at hW' hcomp hh
    rw [offCut_compl_eq hzero] at hW hW' hcomp
    obtain ⟨e, he⟩ := mem_iUnion.1 hW
    have he' : (γ k' s').proj.1 ∈ (b e).strip 0 0 := by
      rw [← connectedComponentIn_iUnion_eq_of_isPreconnected (c := fun e => (b e).strip 0 0)
        (fun e => (b e).isClosed_strip 0 0) (fun c d hcd => (hb hcd).mono
          ((b c).strip_subset_range 0 0) ((b d).strip_subset_range 0 0))
        (fun e => isPreconnected_strip (b e)) he, hcomp]
      exact mem_connectedComponentIn hW'
    obtain ⟨rfl, z, rfl, hz⟩ := (h e).heights k k' s hs s' hs' he he' hh
    refine ⟨rfl, ?_⟩
    rcases k with i | j
    · exact .inr ⟨rfl, z, rfl⟩
    · exact .inl (by simp [hz rfl])

end Strands

section Vertical

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F} {W : Set F} {n m : ℕ}
  {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}

/-- A transversal with a vertical velocity is vertical in a wall chart. -/
theorem deriv_transversal_of_eq {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → F × ℝ} (hψ : Skein.KRel.IsWallChart o W e ψ) {X : ℝ → F × ℝ}
    (hX : MDifferentiableAt 𝓘(ℝ) thickeningModel X 0) (hsrc : (X 0).1 ∈ e.source) {r : ℝ}
    (hr : (curveVelocity thickeningModel X 0 : EuclideanSpace ℝ (Fin 2) × ℝ) = (0, r)) :
    deriv (fun t => e (X t).1) 0 = 0 ∧ deriv (fun t => (X t).2) 0 = r := by
  have he : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e (X 0).1 :=
    (hψ.contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds hsrc)).mdifferentiableAt (by simp)
  have h1 : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) (fun t => (X t).1) 0 :=
    mdifferentiableAt_fst.comp (0 : ℝ) hX
  have h2 : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (fun t => (X t).2) 0 :=
    mdifferentiableAt_snd.comp (0 : ℝ) hX
  constructor
  · rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv, show (fun t => e (X t).1) =
      e ∘ fun t => (X t).1 from rfl, mfderiv_comp (0 : ℝ) he h1, show (fun t => (X t).1) =
      Prod.fst ∘ X from rfl, mfderiv_comp (0 : ℝ) mdifferentiableAt_fst hX, mfderiv_fst]
    exact (congrArg (fun v : EuclideanSpace ℝ (Fin 2) × ℝ =>
      mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e (X 0).1 v.1) hr).trans (map_zero _)
  · rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv, show (fun t => (X t).2) =
      Prod.snd ∘ X from rfl, mfderiv_comp (0 : ℝ) mdifferentiableAt_snd hX, mfderiv_snd]
    exact congrArg Prod.snd hr

/-- Bands with upright widths over a wall are vertical there. -/
theorem isVerticalAtWall_of_bandWidth
    (hg : Skein.KRel.IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
    (h : ∀ k, ∀ s ∈ Skein.KRel.coreDom (n := n) (m := m) k, (Skein.KRel.core c a k s).1 ∈ W →
      ∃ r > 0, bandWidth (Sum.elim c a k) s = (0, r)) :
    Skein.KRel.IsVerticalAtWall o W c a := by
  refine fun e ψ hψ => ⟨fun i s hsrc h0 => ?_, fun j s hs hsrc h0 => ?_⟩
  · obtain ⟨r, hr, hw⟩ := h (.inl i) s trivial ((hψ.mem_wall_iff _ hsrc).2 h0)
    have hX := (hg.closed.1 i).comp (f := fun t : ℝ => (s, t))
      (contDiff_const.prodMk contDiff_id).contMDiff
    have := deriv_transversal_of_eq hψ (hX.mdifferentiableAt (by simp)) hsrc hw
    exact ⟨this.1, this.2 ▸ hr⟩
  · obtain ⟨r, hr, hw⟩ := h (.inr j) s hs ((hψ.mem_wall_iff _ hsrc).2 h0)
    have hX := (hg.contMDiffOn j).comp (f := fun t : ℝ => (s, t)) (s := univ)
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn fun t _ => ⟨hs, trivial⟩
    have := deriv_transversal_of_eq hψ
      ((hX.contMDiffAt Filter.univ_mem).mdifferentiableAt (by simp)) hsrc hw
    exact ⟨this.1, this.2 ▸ hr⟩

end Vertical

/-- **Bands which cross the cuts vertically.**  Along every tangle which crosses the cuts of a
surface transversally, upright and with different heights over each cut run bands which cross the
cuts vertically. -/
theorem exists_isAlong_isVerticalCrossing (hb : Pairwise (Disjoint on fun e => (b e).range))
    (hzero : ∀ c, (b c).strip 0 0 =
      (Subtype.val : S.punctured → S.carrier) ⁻¹' (G.cutArc c).inner)
    {α : Canon.Skein.Tangle S.punctured} (hα : IsAdmissible b (fun _ => 0) α.strands) :
    ∃ (c : Fin α.numLoops → ℝ × ℝ → S.punctured × ℝ) (a : Fin α.numArcs → ℝ × ℝ → S.punctured × ℝ),
      Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S.punctured) c a ∧ IsAlong α.loop α.arc c a ∧
      (∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (c i p).1 ∈ G.offCutᶜ →
        Skein.IsVerticalCrossing (𝓡∂ 2) G.offCutᶜ (c i) p) ∧
      (∀ j, ∀ p ∈ Skein.bandRect, (a j p).1 ∈ G.offCutᶜ →
        Skein.IsVerticalCrossing (𝓡∂ 2) G.offCutᶜ (a j) p) ∧
      ∀ p ∈ Skein.bandSystemSet c a, ∀ q ∈ Skein.bandSystemSet c a, p.1 ∈ G.offCutᶜ →
        q.1 ∈ G.offCutᶜ →
        connectedComponentIn G.offCutᶜ p.1 = connectedComponentIn G.offCutᶜ q.1 → p.2 = q.2 →
        p = q := by
  let o := Manifold.Orientation.ofOther S.puncturedOrientation
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨η, hη, hfam⟩ := exists_isTangleGermFamily (Φ := fun i p => α.loop i p.2)
    (Ψ := fun j p => α.arc j p.2)
    (fun i => (α.isTangleBand.loops.smooth i).comp contDiff_snd.contMDiff)
    (fun j => (α.isTangleBand.smooth j).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2)
    fun _ _ => α.isTangleBand
  obtain ⟨hside, C, A, hCA, hC, hA⟩ := hfam η hη le_rfl
  have hg := hCA.isTangleGerm h0
  have hcore : ∀ k, ∀ s ∈ times k, Skein.KRel.core (C 0) (A 0) k s = (α.strands k s).proj := by
    rintro (i | j) s hs
    · exact congrArg (·.proj) (hC 0 i s)
    · exact congrArg (·.proj) (hA 0 j s hs)
  have hvert : Skein.KRel.IsVerticalAtWall o G.offCutᶜ (C 0) (A 0) := by
    refine isVerticalAtWall_of_bandWidth hg fun k s hs hW => ?_
    rw [hcore k s hs, offCut_compl_eq hzero] at hW
    obtain ⟨e, he⟩ := mem_iUnion.1 hW
    obtain ⟨r, hr, hv⟩ := (hα e).upright k s hs he
    refine ⟨r, hr, ?_⟩
    rcases k with i | j
    · exact (congrArg FramedPoint.vector (hC 0 i s)).trans hv
    · exact (congrArg FramedPoint.vector ((hA 0 j s hs).trans
        (tilt_of_eq_zero _ (congrArg Prod.fst hv)))).trans hv
  obtain ⟨θ, _, _, w, hθ, hθ01, -, hstr, rfl, rfl, hw, hp, hcross⟩ :=
    Skein.KRel.exists_verticalizeBy_isVerticalCrossing (by simp) o (isWallCurve_offCut_compl G)
      hg.isTangleGermFamily_const isClosed_univ
      (fun _ _ _ => isCoreGood_of_isAdmissible o hb hzero α.isTangle_strands hα hg hcore)
      fun _ _ => hvert
  exact ⟨_, _, hp 0 h0, (isAlong_verticalizeBy α.isTangleBand hg (endCut_mem_Icc η) (hC 0) (hA 0)
    (hside 0 h0) hθ hθ01 (hstr 0 h0)).thinBand (hg.verticalizeBy hθ hθ01 ⟨zero_le_one, le_rfl⟩
      (hstr 0 h0)) hw, hcross 0 h0 trivial⟩

end Links5
