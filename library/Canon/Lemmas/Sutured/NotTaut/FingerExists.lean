/-
A finger system on a diagram isotopic to a diagram with spots.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscIsotopy
import Canon.Lemmas.FloerAnalysis.BP.SlideCurves
import Canon.Lemmas.Sutured.Moves.IsotopedDiagram
import Canon.Lemmas.Sutured.NotTaut.FingerCharts
import Canon.Lemmas.Sutured.NotTaut.FingerCrossing
import Canon.Lemmas.Sutured.NotTaut.FingerShear
import Canon.Lemmas.Sutured.NotTaut.FingerSpan

/-!
# Finger systems exist

Let a diagram have two disjoint families, together more than the circles of one kind, and spots
at which its periodic domains are detected on the pieces of the families.  Pushing, in the
rectangles of the closed pieces, the axis to the graph of the profile is an isotopy of the upper
circles, which cross the lower ones transversally afterwards; the diagram of a field that follows
it carries a finger system whose old circles are the given ones.

## Main results

* `Sutured.BalancedDiagram.exists_fingerIsotopy`: the isotopy.
* `Sutured.BalancedDiagram.exists_fingerSystem`: the diagram and the system.
-/

open Set Function Filter Topology
open Manifold3 (circleSet IsPeriodicDomain)
open FloerAnalysis.Isotopy (AmbientIsotopy)
open scoped Manifold ContDiff

noncomputable section

namespace Sutured

/-- The velocity of a circle at a point depends on its germ there. -/
private theorem velocity_eq_of_eventuallyEq {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {c c' : Circle → S} {s : Circle} (h : c =ᶠ[𝓝 s] c') :
    HeegaardFloer.velocity c s = HeegaardFloer.velocity c' s := by
  unfold HeegaardFloer.velocity
  rw [h.self_of_nhds]
  refine Filter.EventuallyEq.deriv_eq ?_
  have hc : Tendsto (fun θ : ℝ => s * Circle.exp θ) (𝓝 0) (𝓝 s) :=
    (continuous_const.mul Circle.exp.continuous).tendsto' 0 s (by simp)
  filter_upwards [hc.eventually h] with θ hθ
  rw [hθ]

namespace BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (D : BalancedDiagram γ)

/-- **The isotopy.**  In disjoint rectangles in which the axis is an upper circle and the lower
circles are verticals at levels between the axis and the tip, an isotopy fixing the other points
moves the upper circles to circles that are the graphs in the rectangles and cross the lower
ones transversally. -/
theorem exists_fingerIsotopy {n : ℕ} {chart : Fin n → ℂ → D.Surface}
    {levels : Fin n → Finset ℝ} {arc : Fin n → Fin D.size}
    (hdisc : ∀ C, FloerAnalysis.BP.IsDisc (chart C) fingerBox)
    (hdisj : Pairwise fun C C' => Disjoint (chart C '' fingerBox) (chart C' '' fingerBox))
    (hlev : ∀ C, (levels C : Set ℝ) ⊆ Ioo 0 1)
    (hlow : ∀ C, ∀ z ∈ fingerBox, chart C z ∈ circleSet D.lower ↔ z.re ∈ levels C)
    (hup : ∀ C, ∀ z ∈ fingerBox, ∀ j,
      chart C z ∈ range (D.upper j) ↔ j = arc C ∧ z.re = 0) :
    ∃ L : Set D.Surface, IsCompact L ∧ ∃ A : AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ,
      (∀ j x, (∀ C, x ∉ chart C '' fingerBox) →
        (x ∈ range (D.upper j) ↔ x ∈ range (A.map 1 ∘ D.upper j))) ∧
      (∀ C, ∀ z ∈ fingerBox, ∀ j, chart C z ∈ range (A.map 1 ∘ D.upper j) ↔
        j = arc C ∧ z.re = fingerProfile z.im) ∧
      HeegaardFloer.CurveFamily.Crosses D.lower fun j => A.map 1 ∘ D.upper j := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  have : T2Space D.Surface := D.t2Space_surface
  obtain ⟨Θ, hΘ, hΘ1⟩ := exists_fingerShear
  obtain ⟨K, hK, hKbox, hKfix⟩ := hΘ.2.2.2
  have hΘK : Manifold.IsSupportedFamily K Θ :=
    ⟨hΘ.1, hΘ.2.1, hΘ.2.2.1, K, hK, subset_rfl, hKfix⟩
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  obtain ⟨A, hA⟩ := FloerAnalysis.BP.exists_ambientIsotopy_of_discs hdisc hdisj hKbox hΘK
  have hLc : IsCompact (⋃ C, chart C '' K) := isCompact_iUnion fun C =>
    hK.image_of_continuousOn ((hdisc C).contMDiffOn.continuousOn.mono hKbox)
  have hfix : ∀ x ∉ ⋃ C, chart C '' K, A.map 1 x = x := fun x hx => A.map_eq_self 1 x hx
  have hinjA : Injective ⇑(A.map 1) := (A.map 1).injective
  -- the graphs
  have hgraph : ∀ C, ∀ z ∈ fingerBox, ∀ j, chart C z ∈ range (A.map 1 ∘ D.upper j) ↔
      j = arc C ∧ z.re = fingerProfile z.im := by
    intro C z hz j
    have hw : Θ' 1 z ∈ fingerBox := hΘ'.mapsTo 1 hz
    have hwA : A.map 1 (chart C (Θ' 1 z)) = chart C z := by rw [hA C _ hw, (hinv 1 z).2]
    rw [← hwA, range_comp, hinjA.mem_set_image, hup C _ hw j]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
    · have e := (hΘ1 _ h).symm.trans (hinv 1 z).2
      rw [← e]
    · have e : Θ 1 ⟨0, z.im⟩ = z := by
        rw [hΘ1 _ rfl]
        exact Complex.ext h.symm rfl
      have e' : Θ' 1 z = ⟨0, z.im⟩ := by
        conv_lhs => rw [← e]
        exact (hinv 1 _).1
      rw [e']
  have hsm : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (A.map 1 ∘ D.upper j) :=
    fun j => (D.upper_isSmoothEmbedding j).diffeomorph_comp (A.map 1)
  have hvel := (FloerAnalysis.Diag.isCurveFamily_of_isSmoothEmbedding hsm fun i j hij => by
    simp only [range_comp]
    exact disjoint_image_of_injective hinjA
      (D.upper_pairwise_disjoint hij)).velocity_ne_zero
  refine ⟨_, hLc, A, fun j x hx => ?_, hgraph, fun i j s t hst => ?_⟩
  · have hxL : x ∉ ⋃ C, chart C '' K := fun h => by
      obtain ⟨C, hC⟩ := mem_iUnion.1 h
      exact hx C (image_mono hKbox hC)
    rw [range_comp, ← hinjA.mem_set_image, hfix x hxL]
  · have hst' : D.lower i s = A.map 1 (D.upper j t) := hst
    by_cases hs : D.lower i s ∈ ⋃ C, chart C '' K
    · obtain ⟨C, hC⟩ := mem_iUnion.1 hs
      rw [← FloerAnalysis.BP.signedArea_eq_im]
      refine signedArea_ne_zero_of_graph_of_verticals (hdisc C)
        (D.lower_isSmoothEmbedding i).contMDiff (hsm j).contMDiff
        (D.isCurveFamily_lower.velocity_ne_zero i s) (hvel j t)
        (L := levels C) (fun c hc => ?_) (fun z hz h => ?_) (fun z hz h => ?_) hst
        (image_mono hKbox hC)
      · exact ⟨(hlev C hc).1, by linarith [(hlev C hc).2]⟩
      · exact (hlow C z hz).1 (mem_iUnion.2 ⟨i, h⟩)
      · exact ((hgraph C z hz j).1 h).2
    · have e : D.upper j t = D.lower i s :=
        hinjA (hst'.symm.trans (hfix _ hs).symm)
      have hev : A.map 1 ∘ D.upper j =ᶠ[𝓝 t] D.upper j := by
        filter_upwards [(D.upper_isSmoothEmbedding j).contMDiff.continuous.continuousAt
          |>.preimage_mem_nhds (hLc.isClosed.isOpen_compl.mem_nhds (e ▸ hs))] with u hu
        exact hfix _ hu
      rw [velocity_eq_of_eventuallyEq hev]
      exact D.transverse i j s t e.symm

/-- **A finger system.**  A diagram with two disjoint families, together more than the circles of
one kind, and spots at which periodic domains are detected gives an isotopic diagram with a
finger system whose old circles and spots are the given ones. -/
theorem exists_fingerSystem {Pl Pu : Finset (Fin D.size)} (hcard : D.size < Pl.card + Pu.card)
    (hsep : ∀ i ∈ Pl, ∀ j ∈ Pu, Disjoint (range (D.lower i)) (range (D.upper j)))
    {spots : Finset D.Surface}
    (hspots : ∀ s ∈ spots, s ∉ circleSet D.lower ∪ circleSet D.upper)
    (hdet : ∀ ψ : D.Surface → ℤ, IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper)
        (D.reachingPoints (circleSet D.lower ∪ circleSet D.upper)) ψ →
      (∀ s ∈ spots, 0 ≤ ψ s) →
      ∀ x ∉ circleSet D.lower ∪ circleSet D.upper,
        (∀ y ∉ circleSet D.lower ∪ circleSet D.upper,
          y ∈ connectedComponentIn
            ((⋃ i ∈ Pl, range (D.lower i)) ∪ ⋃ j ∈ Pu, range (D.upper j))ᶜ x → ψ y = ψ x) ∧
        ((closure (D.inclusion '' connectedComponentIn
            ((⋃ i ∈ Pl, range (D.lower i)) ∪ ⋃ j ∈ Pu, range (D.upper j))ᶜ x) ∩
          (𝓡∂ 3).boundary M).Nonempty → ψ x = 0)) :
    ∃ (L : Set D.Surface) (hL : IsCompact L) (A : AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ)
      (hcr : HeegaardFloer.CurveFamily.Crosses D.lower fun j => A.map 1 ∘ D.upper j)
      (w' : ∀ q : M, TangentSpace (𝓡∂ 3) q)
      (hgl : IsGradientLike γ w' D.height D.lowerZero D.upperZero)
      (hlow : ∀ q, D.height q ≤ 0 → w' q = D.field q)
      (hA : ∀ i, ascendingTrace w' D.height (D.lowerZero i) =
        ascendingTrace D.field D.height (D.lowerZero i))
      (hB : ∀ j, ascendingTrace (fun q => -w' q) (fun q => -D.height q) (D.upperZero j) =
        D.inclusion '' (A.map 1 '' (D.inclusion ⁻¹'
          ascendingTrace (fun q => -D.field q) (fun q => -D.height q) (D.upperZero j)))),
      ∃ F : FingerSystem (D.pushedDiagram hL A hcr hgl hlow hA hB) Pl Pu,
        F.source = D.upper ∧ F.spots = spots := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  obtain ⟨n, piece, sample, parent, arc, chart, levels, hpiece, hinj, hclosed, hexists, hwf,
    harc, harcinj, hdisj, hsample, hchart⟩ := D.exists_fingerCharts hsep
      spots.finite_toSet (disjoint_left.2 fun s hs => hspots s hs)
  choose hdisc hP hlev hlow hup hchild hparent htip using hchart
  obtain ⟨L, hL, A, hout, hgraph, hcr⟩ := D.exists_fingerIsotopy hdisc hdisj hlev hlow hup
  obtain ⟨w', hgl, hlo, hasc, hdesc⟩ := D.isGradientLike.exists_push D.tori_eq_empty
    (fun _ hq => D.isGradientLike.abs_lt_one_of_zero hq) D.contMDiff D.isEmbedding
    D.range_inclusion
    (fun z => Manifold.exists_localRetraction D.contMDiff (D.injective_mfderiv z)) hL A
  have hnew : ∀ x ∉ circleSet D.lower ∪ circleSet D.upper,
      (∀ C, x ∉ chart C '' fingerBox) →
        x ∉ circleSet D.lower ∪ circleSet fun j => A.map 1 ∘ D.upper j := fun x hx hC h => by
    rcases h with h | h
    · exact hx (Or.inl h)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact hx (Or.inr (mem_iUnion.2 ⟨j, (hout j x hC).2 hj⟩))
  let E := D.pushedDiagram hL A hcr hgl hlo hasc hdesc
  let F : FingerPush E Pl Pu :=
    { count := n
      source := D.upper
      piece := piece
      sample := sample
      parent := parent
      arc := arc
      chart := chart
      levels := levels
      spots := spots
      source_isSmoothEmbedding := D.upper_isSmoothEmbedding
      source_pairwise_disjoint := D.upper_pairwise_disjoint
      source_crosses := D.transverse
      separated := hsep
      size_lt := hcard
      piece_eq := hpiece
      piece_injective := hinj
      piece_closed := hclosed
      exists_piece := hexists
      parent_wellFounded := hwf
      arc_mem := harc
      arc_injective := harcinj
      isDisc := hdisc
      chart_disjoint := hdisj
      levels_subset := hlev
      mem_lower := hlow
      mem_upper := hgraph
      mem_source := hup
      source_eq := hout
      child_side := hchild
      parent_side := hparent
      tip_notMem := htip
      sample_notMem := fun C => ⟨hnew _ (hsample C).1 (hsample C).2,
        fun h => (hsample C).1 (Or.inr h), (hsample C).2⟩
      spots_notMem := fun s hs =>
        have hsC : ∀ C, s ∉ chart C '' fingerBox := fun C h =>
          disjoint_left.1 (hP C) h (Finset.mem_coe.2 hs)
        ⟨hnew s (hspots s hs) hsC, fun h => hspots s hs (Or.inr h), hsC⟩ }
  exact ⟨L, hL, A, hcr, w', hgl, hlo, hasc, hdesc, { F with span := F.exists_span hdet }, rfl, rfl⟩

end BalancedDiagram

end Sutured

end
