/-
The ratio of two orientations over one family of structures.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.ModuliSpace
import Canon.Lemmas.Supplements.TriangleRatio.Charts
import Canon.Lemmas.Supplements.TriangleRatio.SmoothHomotopy

/-!
# One ratio over one family of structures

A triangle that settles at its vertices has a section in some chart family, and there the section
`0` gives a smooth triangle.  Two smooth triangles of one class are joined by smooth ones, along
which the ratio of two orientations of the determinant lines cannot change.

## Main results

* `Supplements.TriangleRatio.contMDiffOn_zero_triangle`: the triangle of the zero section is
  smooth.
* `Supplements.TriangleRatio.exists_chart_of_settles`: a triangle that settles has a section.
* `Supplements.TriangleRatio.IsRatioAt.of_isOverTriangle`: one ratio at all representatives.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer SingularInstanton FloerAnalysis
open FarFloer.Signs (FramedTriple IsTamedTriangleFamily IsTriangleSetting)
open FarFloer.ContactIndependence (IsOverTriangle triangleSections)

noncomputable section

namespace Supplements.TriangleRatio

/-- **The triangle of the zero section is smooth** on the closed disc: near the vertices it stands
still. -/
theorem contMDiffOn_zero_triangle {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] {Tα Tβ Tγ : Set X} {x y v : X}
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
    (hΦ : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R) {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u)
    (h0 : ∀ p ∈ FloerAnalysis.triangleStrip, stripForm u p = Φ (p, 0)) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (closedBall 0 1) := by
  have hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) puncturedTriangle :=
    contMDiffOn_triangle_of_stripForm ((hΦ.contMDiffOn.comp
      (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn fun p hp =>
        hΦ.zero_mem hp).congr h0)
  obtain ⟨hv, hx, hy⟩ := hΦ.eventually_zero_vertex
  have key : ∀ {c : ℂ} {w : X}, diskExtension u c = w →
      (∀ᶠ z in 𝓝[puncturedTriangle] c, Φ (IndexBridge.stripPoint z, 0) = w) →
      ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (closedBall 0 1) c :=
    fun {c w} hc hev => by
      refine (contMDiffWithinAt_const (c := w)).congr_of_eventuallyEq ?_ hc
      have hfin : ({-Complex.I, -1, Complex.I} \ {c} : Set ℂ)ᶜ ∈ 𝓝 c :=
        ((Set.toFinite _).isClosed.isOpen_compl).mem_nhds fun h => h.2 rfl
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_nhdsWithin_iff.1 hev),
        nhdsWithin_le_nhds hfin] with z hz hzc hzf
      rcases eq_or_ne z c with rfl | hne
      · exact hc
      · have hp : z ∈ puncturedTriangle := ⟨hz, fun h => hzf ⟨h, hne⟩⟩
        obtain ⟨h₁, h₂⟩ := stripPoint_mem_triangleStrip (X := X) hp
        rw [← h₂ u, h0 _ h₁, hzc hp]
  intro z hz
  by_cases hp : z ∈ puncturedTriangle
  · exact (hsm z hp).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds ((Set.toFinite _).isClosed.isOpen_compl.mem_nhds hp.2)))
  · have h : z = -Complex.I ∨ z = -1 ∨ z = Complex.I := by
      simpa [puncturedTriangle, mem_closedBall_zero_iff.1 hz, or_iff_not_imp_left] using hp
    rcases h with rfl | rfl | rfl
    · exact key ((StripDisc.diskExtension_apply hz).trans (hu.1 _ rfl)) hx
    · exact key ((StripDisc.diskExtension_apply hz).trans (hu.2.1 _ rfl)) hy
    · exact key ((StripDisc.diskExtension_apply hz).trans (hu.2.2.1 _ rfl)) hv

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D) {i j l : Fin n} (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l)
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
  {x y v : SymmetricProductSpace D.Surface D.d}
  {ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) x y v}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {sgn sgn' : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) →
    StripRep D.d (SymmetricProductSpace D.Surface D.d) → StripBorder D.d → ℤ}
  (ho : IsClassOrientation 𝒦 ψ sgn) (ho' : IsClassOrientation 𝒦 ψ sgn')
  {F : FramedTriple (d := D.d) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l))} (hF : F.ExtendsLocally)
  (h𝒦 : ∀ K ∈ 𝒦, IsTamedTriangleFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) K)
  {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} (hK : K ∈ 𝒦)
  {T : ℝ} (hfam : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T K)

include Δ hij hjl hil hab in
/-- A chart family along a triangle that settles at its vertices. -/
theorem exists_chart_of_settles {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v u) (hs : Settles (E := Fin D.d → ℂ) x y v u) :
    ∃ (Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d)
      (Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ) (V : Set _) (W : Set _)
      (ρ R : ℝ), IsTriangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x y v Φ Ψ V W ρ R ∧ ∃ f, IsTriangleSection Φ ρ f u := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  obtain ⟨m, e, he⟩ := Δ.exists_isStripTarget
  obtain ⟨hsm, hx, hy, hv⟩ := hs
  obtain ⟨C, hC, hpc⟩ := exists_isPieceTriangle (he i l hil).contMDiff hsm
    (by rwa [stripForm_eq_cornerForm]) hy (by rwa [stripForm_eq_cornerForm])
  obtain ⟨Φ, Ψ, V, W, ρ, R, hΦ, ξ, hξ, -⟩ := Δ.exists_sectionChart_triangle (p := 3) hij hjl hil hab
    (he i l hil) (by norm_num) hu hsm hC hpc
  exact ⟨Φ, Ψ, V, W, ρ, R, hΦ, _, hξ⟩

include Δ hij hjl hil hab hbc hac ho ho' hF h𝒦 hK hfam in
/-- **One ratio over one family of structures.** -/
theorem IsRatioAt.of_isOverTriangle
    {r r' : StripRep D.d (SymmetricProductSpace D.Surface D.d)} {ε : ℤˣ}
    (h : IsRatioAt sgn sgn' K r ε) (hr : IsOverTriangle r K ψ) (hr' : IsOverTriangle r' K ψ) :
    IsRatioAt sgn sgn' K r' ε := by
  obtain ⟨m, e, he⟩ := Δ.exists_isStripTarget
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  obtain ⟨u, hu, hψ, ha⟩ := hr.1
  obtain ⟨u', hu', hψ', ha'⟩ := hr'.1
  replace ha : IsAlong r u := fun p hp =>
    (ha p hp).trans (Orientation.diskExtension_stripPoint_eq u p)
  replace ha' : IsAlong r' u' := fun p hp =>
    (ha' p hp).trans (Orientation.diskExtension_stripPoint_eq u' p)
  obtain ⟨mx, my, mv⟩ := hu.vertices_mem_inter
  have hS := FarFloer.Signs.isTriangleSetting_of_ends mx my mv hab.1 hbc.1 hac.1 hfam.1
    (fun z hz => (hfam.2.1 z hz).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩)
    hfam.2.2.1 hfam.2.2.2.1 hfam.2.2.2.2 fun _ _ _ _ _ _ hc =>
      (Δ.hasTriangleCoefficients hij hjl _ _ _ T).exists_const hc ⟨K, hfam⟩ 0
  have hzero : ∀ {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
      (hw : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x y v w), Settles (E := Fin D.d → ℂ) x y v w →
      ∃ w₀, ∃ hw₀ : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x y v w₀,
        (Quot.mk _ ⟨w₀, hw₀⟩ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
          (torus (range ∘ D.curve l)) x y v) = Quot.mk _ ⟨w, hw⟩ ∧
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension w₀) (closedBall 0 1) ∧
        (HasRatio ψ sgn sgn' K ε w ↔ HasRatio ψ sgn sgn' K ε w₀) := fun {w} hw hs => by
    obtain ⟨Φ, Ψ, V, W, ρ, R, hΦ, f, hf⟩ := exists_chart_of_settles Δ hij hjl hil hab hw hs
    obtain ⟨g, hg, hgw⟩ := (eventually_exists_section hΦ (he i j hij) hf).self_of_nhds hw hs
    obtain ⟨w₀, hw₀, h0, -⟩ := hΦ.exists_zero_triangle hw hf
    have hz : IsTriangleSection Φ ρ (fun _ => 0) w₀ :=
      ⟨⟨0, hΦ.radius_pos, fun _ _ => norm_zero.le⟩, h0⟩
    have hz0 := (FarFloer.Signs.triangleSectionSubmodule D.d).zero_mem
    exact ⟨w₀, hw₀, FarFloer.Signs.mk_eq_of_isTriangleSection hΦ hw₀ hw hz hf,
      contMDiffOn_zero_triangle hΦ hw₀ h0,
      fun h => h.of_sections hΦ ho ho' hF h𝒦 hK hS hw₀ hg hz0 hgw hz,
      fun h => h.of_sections hΦ ho ho' hF h𝒦 hK hS hw hz0 hg hz hgw⟩
  obtain ⟨w, hw, hwψ, hws, hwr⟩ := hzero hu (settles_of_isOverTriangle hr ha)
  obtain ⟨w', hw', hwψ', hws', hwr'⟩ := hzero hu' (settles_of_isOverTriangle hr' ha')
  obtain ⟨H, hH, rfl, rfl, hHW⟩ := exists_smooth_triangle_homotopy D hij hjl hil hw hw'
    ((hwψ.trans hψ).trans (hwψ'.trans hψ').symm) hws hws'
  refine (hwr'.2 (HasRatio.of_path (he i j hij) (fun u hu hs =>
    exists_chart_of_settles Δ hij hjl hil hab hu hs) hH (fun τ hτ => ⟨(hHW τ hτ).1,
      (hHW τ hτ).2.mono sdiff_subset, convergesExponentially_of_smooth (hHW τ hτ).1 (hHW τ hτ).2⟩)
    (hwr.1 ⟨⟨hu, hψ⟩, fun s hs hsu => h.of_map_eq ho ho' hF h𝒦 hK hr hs fun p hp =>
      (hsu p hp).trans (ha p hp).symm⟩) ho ho' hF h𝒦 hK hS)).2 r' hr' ha'

end Supplements.TriangleRatio

end
