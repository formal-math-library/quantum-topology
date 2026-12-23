/-
The ratio of two orientations in a chart family along a triangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.EvalFraming
import Canon.Lemmas.FloerAnalysis.TRI.JoinedTopCharts
import Canon.Lemmas.Supplements.TriangleRatio.SameMap
import Canon.Lemmas.Supplements.TriangleRatio.Vertices

/-!
# One ratio in a chart family

The good sections of one chart family along a triangle are joined by segments, so two orientations
of the determinant lines over a class of triangles have one ratio at all representatives along
triangles with good sections there.  Triangles that settle at the vertices and are near one with a
section have good sections themselves, so the ratio stays the same along a path of such triangles.

## Main definitions

* `Supplements.TriangleRatio.HasRatio`: one ratio at all representatives along a triangle.

## Main results

* `Supplements.TriangleRatio.eventually_exists_section`: nearby triangles have good sections.
* `Supplements.TriangleRatio.IsRatioAt.of_sections`: one ratio in one chart family.
* `Supplements.TriangleRatio.HasRatio.of_path`: one ratio along a path of triangles.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer SingularInstanton FloerAnalysis
open FarFloer.Signs (FramedTriple IsTamedTriangleFamily IsTriangleSetting triangleRep)
open FarFloer.ContactIndependence (IsOverTriangle triangleSections)

noncomputable section

namespace Supplements.TriangleRatio

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  (hΦ : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
include hΦ

/-- **Nearby triangles have good sections** when they settle at the vertices. -/
theorem eventually_exists_section {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {e : X → E} {T₀ T₁ : Set X}
    (he : IsStripTarget (E := Fin d → ℂ) T₀ T₁ e) {u : C(closedBall (0 : ℂ) 1, X)}
    {f : ℝ × ℝ → Fin d → ℂ} (hf : IsTriangleSection Φ ρ f u) :
    ∀ᶠ w in 𝓝 u, IsWhitneyTriangle Tα Tβ Tγ x y v w → Settles (E := Fin d → ℂ) x y v w →
      ∃ g ∈ triangleSections d, IsTriangleSection Φ ρ g w := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  obtain ⟨⟨r, hr, hle⟩, hform⟩ := hf
  obtain ⟨r₁, hrr₁, hr₁⟩ := exists_between (max_lt hr hΦ.radius_pos)
  obtain ⟨ε, hε, hinv⟩ := hΦ.exists_dist_inverse_le hr (sub_pos.2 ((le_max_left _ _).trans_lt hrr₁))
  filter_upwards [closedBall_mem_nhds u hε] with w hw hW hs
  obtain ⟨hsm, hx, hy, hv⟩ := hs
  obtain ⟨K, hK, hpc⟩ := exists_isPieceTriangle he.contMDiff hsm
    (by rwa [stripForm_eq_cornerForm]) hy (by rwa [stripForm_eq_cornerForm])
  obtain ⟨ξ, hξ, -⟩ := exists_smallSection_triangle (p := 3) he hΦ (by norm_num) hW hsm hK hpc
    ((le_max_right _ _).trans hrr₁.le) hr₁ fun q hq => by
      have hmem : stripMap (q.1 + q.2 * Complex.I) ∈ closedBall (0 : ℂ) 1 :=
        (trianglePoint_mem hq).1
      have hd : dist (stripForm w q) (Φ (q, f q)) ≤ ε := by
        rw [← hform q hq]
        simpa only [stripForm, StripDisc.diskExtension_apply hmem] using
          (ContinuousMap.dist_apply_le_dist ⟨_, hmem⟩).trans hw
      obtain ⟨hmW, hdist⟩ := hinv q hq _ (mem_closedBall_zero_iff.2 (hle q hq)) _ hd
      refine ⟨hmW, ?_⟩
      rw [dist_eq_norm] at hdist
      linarith [norm_le_norm_add_norm_sub' (Ψ (q, stripForm w q)) (f q), hle q hq]
  exact ⟨_, FarFloer.Signs.rep_mem_triangleSections_of_triangle hΦ hsm hx hy hv hξ, hξ⟩

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {ψ : TriangleClass Tα Tβ Tγ x y v}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)}
  {sgn sgn' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X → StripRep d X → StripBorder d → ℤ}
  {F : FramedTriple (d := d) Tα Tβ Tγ} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {r r' : StripRep d X} {ε : ℤˣ}

/-- **One ratio in one chart family**: it is that of all representatives along triangles with good
sections there. -/
theorem IsRatioAt.of_sections (h : IsRatioAt sgn sgn' K r ε) (ho : IsClassOrientation 𝒦 ψ sgn)
    (ho' : IsClassOrientation 𝒦 ψ sgn') (hF : F.ExtendsLocally)
    (h𝒦 : ∀ K ∈ 𝒦, IsTamedTriangleFamily Tα Tβ Tγ K) (hK : K ∈ 𝒦)
    (hS : IsTriangleSetting Tα Tβ Tγ x y v Jab Jbc Jac K) (hr : IsOverTriangle r K ψ)
    (hr' : IsOverTriangle r' K ψ) {u u' : C(closedBall (0 : ℂ) 1, X)} (hu : IsAlong r u)
    (hu' : IsAlong r' u') {f f' : ℝ × ℝ → Fin d → ℂ} (hf : f ∈ triangleSections d)
    (hf' : f' ∈ triangleSections d) (hfu : IsTriangleSection Φ ρ f u)
    (hfu' : IsTriangleSection Φ ρ f' u') : IsRatioAt sgn sgn' K r' ε := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  obtain ⟨w, hw, rfl, hrw⟩ := hr.1
  have hwf : IsTriangleSection Φ ρ f w := ⟨hfu.1, fun q hq => by
    rw [← Orientation.diskExtension_stripPoint_eq, ← hrw q hq, hu q hq, hfu.2 q hq]⟩
  obtain ⟨s, hs, hle⟩ := hfu.1
  obtain ⟨s', hs', hle'⟩ := hfu'.1
  set m := max (max s s') 0
  have hm : m < ρ := max_lt (max_lt hs hs') hΦ.radius_pos
  have hfm : ∀ q ∈ FloerAnalysis.triangleStrip, ‖f q‖ ≤ m := fun q hq =>
    (hle q hq).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hfm' : ∀ q ∈ FloerAnalysis.triangleStrip, ‖f' q‖ ≤ m := fun q hq =>
    (hle' q hq).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hover := fun {g : ℝ × ℝ → Fin d → ℂ} (hg : g ∈ triangleSections d) hgm =>
    FarFloer.Signs.isOverTriangle_of_section (p := 3) hS (by norm_num) (by norm_num) hΦ hw hwf hg hm
      hgm
  obtain ⟨R', hab⟩ := hS.coeff _ _ _ _ _ _ hΦ
  have h0 := h.of_map_eq ho ho' hF h𝒦 hK hr (hover hf hfm) fun q hq =>
    (hfu.2 q hq).symm.trans (hu q hq).symm
  have h1 := (isRatioAt_iff_of_family (ε := ε) ho ho' hF h𝒦 (K := fun _ => K)
    (fun τ hτ => ⟨hK, (fun hg => hover hg.1 hg.2)
      (FarFloer.Signs.segment_mem_triangleSections hf hf' hfm hfm' hτ)⟩) continuousOn_const
    (FarFloer.Signs.isContinuousTriangleFamily_segment hΦ hab
      (FarFloer.Signs.isContinuousTriangleFamily_zero_section hS hΦ hw hwf) hf hf'
      (le_max_right _ _) hm hfm hfm')).1 (by simpa using h0)
  refine IsRatioAt.of_map_eq ho ho' hF h𝒦 (r := triangleRep Φ K f') (by simpa using h1) hK
    (hover hf' hfm') hr' fun q hq => (hu' q hq).trans (hfu'.2 q hq)

variable (sgn sgn' K ψ ε) in
/-- The triangle `u` lies in the class `ψ`, and `ε` is the ratio of the signs at all representatives
along it. -/
def HasRatio (u : C(closedBall (0 : ℂ) 1, X)) : Prop :=
  (∃ h : IsWhitneyTriangle Tα Tβ Tγ x y v u, Quot.mk _ ⟨u, h⟩ = ψ) ∧
    ∀ r, IsOverTriangle r K ψ → IsAlong r u → IsRatioAt sgn sgn' K r ε

/-- Triangles with good sections in one chart family have the same ratio. -/
theorem HasRatio.of_sections {u w : C(closedBall (0 : ℂ) 1, X)} (h : HasRatio ψ sgn sgn' K ε u)
    (ho : IsClassOrientation 𝒦 ψ sgn) (ho' : IsClassOrientation 𝒦 ψ sgn')
    (hF : F.ExtendsLocally) (h𝒦 : ∀ K ∈ 𝒦, IsTamedTriangleFamily Tα Tβ Tγ K) (hK : K ∈ 𝒦)
    (hS : IsTriangleSetting Tα Tβ Tγ x y v Jab Jbc Jac K)
    (hw : IsWhitneyTriangle Tα Tβ Tγ x y v w) {f g : ℝ × ℝ → Fin d → ℂ}
    (hf : f ∈ triangleSections d) (hg : g ∈ triangleSections d) (hfu : IsTriangleSection Φ ρ f u)
    (hgw : IsTriangleSection Φ ρ g w) : HasRatio ψ sgn sgn' K ε w := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  obtain ⟨⟨hu, rfl⟩, hr⟩ := h
  refine ⟨⟨hw, FarFloer.Signs.mk_eq_of_isTriangleSection hΦ hw hu hgw hfu⟩, fun r' hr' ha => ?_⟩
  obtain ⟨s, hs, hle⟩ := hfu.1
  have h₁ := FarFloer.Signs.isOverTriangle_of_section (p := 3) hS (by norm_num) (by norm_num) hΦ hu
    hfu hf hs hle
  have h₂ : IsAlong (triangleRep Φ K f) u := fun q hq => (hfu.2 q hq).symm
  exact (hr _ h₁ h₂).of_sections hΦ ho ho' hF h𝒦 hK hS h₁ hr' h₂ ha hf hg hfu hgw

omit hΦ in
/-- **One ratio along a path of triangles** that settle at their vertices, when each of them has a
section in some chart family. -/
theorem HasRatio.of_path {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {e : X → E} {T₀ T₁ : Set X}
    (he : IsStripTarget (E := Fin d → ℂ) T₀ T₁ e)
    (hchart : ∀ u, IsWhitneyTriangle Tα Tβ Tγ x y v u → Settles (E := Fin d → ℂ) x y v u →
      ∃ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ : (ℝ × ℝ) × X → Fin d → ℂ) (V : Set _) (W : Set _)
        (ρ R : ℝ), IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R ∧ ∃ f, IsTriangleSection Φ ρ f u)
    {H : ℝ → C(closedBall (0 : ℂ) 1, X)} (hH : ContinuousOn H (Icc 0 1))
    (hW : ∀ τ ∈ Icc (0 : ℝ) 1, IsWhitneyTriangle Tα Tβ Tγ x y v (H τ) ∧
      Settles (E := Fin d → ℂ) x y v (H τ))
    (h : HasRatio ψ sgn sgn' K ε (H 0)) (ho : IsClassOrientation 𝒦 ψ sgn)
    (ho' : IsClassOrientation 𝒦 ψ sgn') (hF : F.ExtendsLocally)
    (h𝒦 : ∀ K ∈ 𝒦, IsTamedTriangleFamily Tα Tβ Tγ K) (hK : K ∈ 𝒦)
    (hS : IsTriangleSetting Tα Tβ Tγ x y v Jab Jbc Jac K) : HasRatio ψ sgn sgn' K ε (H 1) := by
  refine (isPreconnected_Icc.induction₂ (fun τ τ' => HasRatio ψ sgn sgn' K ε (H τ) ↔
    HasRatio ψ sgn sgn' K ε (H τ')) (fun τ hτ => ?_) (fun _ _ _ _ _ _ => Iff.trans)
    (fun _ _ _ _ => Iff.symm) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)).1 h
  obtain ⟨Φ, Ψ, V, W, ρ, R, hΦ, f, hf⟩ := hchart _ (hW τ hτ).1 (hW τ hτ).2
  have hev := eventually_exists_section hΦ he hf
  obtain ⟨g, hg, hgu⟩ := hev.self_of_nhds (hW τ hτ).1 (hW τ hτ).2
  filter_upwards [(hH τ hτ).eventually hev, self_mem_nhdsWithin] with τ' h' hτ'
  obtain ⟨g', hg', hgw⟩ := h' (hW τ' hτ').1 (hW τ' hτ').2
  exact ⟨fun h => h.of_sections hΦ ho ho' hF h𝒦 hK hS (hW τ' hτ').1 hg hg' hgu hgw,
    fun h => h.of_sections hΦ ho ho' hF h𝒦 hK hS (hW τ hτ).1 hg' hg hgw hgu⟩

end Supplements.TriangleRatio

end
