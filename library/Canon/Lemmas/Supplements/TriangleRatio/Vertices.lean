/-
Triangles that settle at their vertices.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.GoodSection
import Canon.Lemmas.FloerApplications.Signs.Triangle.Reframe

/-!
# Triangles that settle at their vertices

The triangle of a representative is smooth off the three vertices and converges there exponentially
with all derivatives, in the coordinates of each vertex.

## Main definitions

* `Supplements.TriangleRatio.Settles`: such triangles.
* `Supplements.TriangleRatio.IsAlong`: the triangle of a representative.

## Main results

* `Supplements.TriangleRatio.convergesExponentially_of_endLimit`: from limits at an end.
* `Supplements.TriangleRatio.contMDiffOn_triangle_of_stripForm`: from the strip to the disc.
* `Supplements.TriangleRatio.settles_of_isOverTriangle`: the triangles of representatives.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (EndLimit endRegion endLimit_of_convergesAtEnd)
open FloerAnalysis.Transverse (endMap endMap_apply endMap_mem_strip)
open FarFloer.Signs (IsFramedOn)
open FarFloer.ContactIndependence (IsOverTriangle cornerPoint cornerRep)
open Complex (I)

noncomputable section

namespace Supplements.TriangleRatio

section End

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- **Limits at an end**, read in the preferred coordinates of the limit, are exponential with all
derivatives. -/
theorem convergesExponentially_of_endLimit {f g : ℝ × ℝ → X} {z : X} {σ : ℤˣ} {T : ℝ}
    (hsrc : ∀ q ∈ HeegaardFloer.strip, T ≤ ((σ : ℤ) : ℝ) * q.2 →
      f q ∈ (extChartAt 𝓘(ℝ, E) z).source)
    (h : EndLimit (fun q => extChartAt 𝓘(ℝ, E) z (f q)) (fun _ => extChartAt 𝓘(ℝ, E) z z) σ)
    (hg : ∀ q ∈ halfStrip T, g q = f (endMap σ q)) : ConvergesExponentially 𝓘(ℝ, E) g z := by
  obtain ⟨T', δ, C, hT, h0, hC, hδ, hb, hd⟩ := h.exists_bounds_ge T
  set c := extChartAt 𝓘(ℝ, E) z z
  have hgT : ∀ q ∈ halfStrip T', g q = f (endMap σ q) := fun q hq =>
    hg q (Orientation.halfStrip_anti hT hq)
  have hb' : HasBoundedDerivs (fun q => extChartAt 𝓘(ℝ, E) z (g q) - c) T' :=
    Transverse.hasBoundedDerivs_congr (Orientation.hasBoundedDerivs_of_uniformBounds
      ((Orientation.uniformBounds_of_hasBoundedDerivs hb).sub
        (HasUniformDerivBounds.of_const (c := fun _ : Unit => c) (C := ‖c‖) fun _ => le_rfl)
        (uniqueDiffOn_halfStrip T'))) fun q hq => by rw [hgT q hq]; rfl
  obtain ⟨δ', hδ', hr⟩ := exists_rate_forall_iteratedFDerivWithin_le hb' hδ (C := C)
    fun q hq => by
      rw [hgT q hq]
      refine (hd q hq).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)
      nlinarith
  refine ⟨δ', hδ', T', fun q hq => ?_, ?_, hr⟩
  · rw [hgT q hq]
    refine hsrc _ (endMap_mem_strip σ ⟨hq.1, mem_univ _⟩) (hT.trans ?_)
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simpa [endMap_apply] using hq.2
  · simpa using hb'.1.add (contDiffOn_const (c := c))

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- **From the strip to the disc.**  A map of the disc whose strip form is smooth on the strip
without the origin is smooth off the three vertices. -/
theorem contMDiffOn_triangle_of_stripForm {u : C(closedBall (0 : ℂ) 1, X)}
    (h : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (stripForm u) FloerAnalysis.triangleStrip) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension u) puncturedTriangle := by
  have hne : ∀ {z : ℂ}, z ∈ puncturedTriangle → z ∈ closedBall (0 : ℂ) 1 ∧ z ≠ I ∧ z ≠ -I ∧
      z ≠ -1 := fun hz => by
    simp only [puncturedTriangle, Set.mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or] at hz
    exact ⟨hz.1, hz.2.2.2, hz.2.1, hz.2.2.1⟩
  intro z hz
  have key : ∀ g : ℂ → ℂ, ContDiffAt ℝ ∞ g z → (∀ z' ∈ puncturedTriangle,
      (g z').re ∈ Icc (0 : ℝ) 1 ∧ stripMap (g z') = z') →
      ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension u) puncturedTriangle z := by
    intro g hg hg'
    have hmaps : MapsTo (Complex.equivRealProdCLM ∘ g) puncturedTriangle
        FloerAnalysis.triangleStrip := fun z' hz' =>
      ⟨⟨by simpa using (hg' z' hz').1, trivial⟩, fun h0 => (hne hz').2.2.2 (by
        rw [← (hg' z' hz').2, ← stripMap_zero_eq]
        exact congrArg stripMap (Complex.equivRealProdCLM.injective (by simpa using h0)))⟩
    have he : ∀ z' ∈ puncturedTriangle,
        diskExtension u z' = stripForm u (Complex.equivRealProdCLM (g z')) := fun z' hz' => by
      rw [StripDisc.stripForm_eq, ContinuousLinearEquiv.symm_apply_apply, (hg' z' hz').2]
    exact ((h _ (hmaps hz)).comp z (Complex.equivRealProdCLM.contDiff.contDiffAt.comp z
      hg).contDiffWithinAt.contMDiffWithinAt hmaps).congr he (he z hz)
  rcases StripDisc.mem_slitPlane_or_neg (hne hz).2.1 (hne hz).2.2.1 with hs | hs
  · exact key stripInv (StripDisc.contDiffAt_stripInv (hne hz).2.2.1 hs) fun z' hz' =>
      ⟨StripDisc.re_stripInv_mem (hne hz').1,
        StripDisc.stripMap_stripInv (hne hz').2.1 (hne hz').2.2.1⟩
  · refine key (fun z' => 1 - stripInv (-z')) (contDiffAt_const.sub
      ((StripDisc.contDiffAt_stripInv (fun h => (hne hz).2.1 (neg_inj.1 h)) hs).comp z
        contDiffAt_id.neg)) fun z' hz' => ⟨?_,
      StripDisc.stripMap_one_sub_stripInv_neg (hne hz').1 (hne hz').2.1 (hne hz').2.2.1⟩
    have h' := StripDisc.re_stripInv_mem (z := -z') (by simpa using (hne hz').1)
    simp only [Complex.sub_re, Complex.one_re, mem_Icc]
    exact ⟨by linarith [h'.2], by linarith [h'.1]⟩

/-- The triangle `u` is smooth off the three vertices and converges at these exponentially with all
derivatives, each time in the coordinates of the vertex. -/
def Settles (x y v : X) (u : C(closedBall (0 : ℂ) 1, X)) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension u) puncturedTriangle ∧
    ConvergesExponentially 𝓘(ℝ, E) (fun q => cornerForm 1 (diskExtension u) (q.1, -q.2)) x ∧
    ConvergesExponentially 𝓘(ℝ, E) (fun q => cornerForm (-I) (diskExtension u) (q.1, -q.2)) y ∧
    ConvergesExponentially 𝓘(ℝ, E) (cornerForm 1 (diskExtension u)) v

end End

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- The map of the representative `r` is the triangle `u`, read in the strip. -/
def IsAlong (r : StripRep d X) (u : C(closedBall (0 : ℂ) 1, X)) : Prop :=
  ∀ p ∈ FloerAnalysis.triangleStrip, r.map p = stripForm u p

/-- The map of a framed representative is smooth. -/
theorem contMDiffOn_map_of_isFramedOn {r : StripRep d X} {S : Set (ℝ × ℝ)} (hr : IsFramedOn r S) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ r.map S :=
  ((Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, Fin d → ℂ) : X → Type _)).comp_contMDiffOn
    hr.2).comp (f := fun q : ℝ × ℝ => (q, (0 : Fin d → ℂ)))
      (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn fun _ hq => ⟨hq, mem_univ _⟩

/-- At an end of a framed representative its map converges exponentially with all derivatives. -/
theorem convergesExponentially_of_hasEnd {r : StripRep d X} {σ : ℤˣ} {z : X} {N : ℝ}
    (hr : IsFramedOn r (endRegion σ N)) (he : r.HasEnd z σ) {g : ℝ × ℝ → X} {T : ℝ}
    (hg : ∀ q ∈ halfStrip T, g q = r.map (endMap σ q)) :
    ConvergesExponentially 𝓘(ℝ, Fin d → ℂ) g z := by
  obtain ⟨l, l', -, -, ⟨R, hR⟩, hc, -, -⟩ := he
  have hsm := contMDiffOn_map_of_isFramedOn hr
  have hsub : endRegion σ (max N R) ⊆ endRegion σ N := fun q hq =>
    ⟨hq.1, (le_max_left _ _).trans_lt (show max N R < _ from hq.2)⟩
  refine convergesExponentially_of_endLimit (T := max T R)
    (fun q hq h => hR q hq ((le_max_right _ _).trans h))
    (endLimit_of_convergesAtEnd (R := max N R) ?_ contDiffOn_const hc)
    fun q hq => hg q (Orientation.halfStrip_anti (le_max_left _ _) hq)
  exact (contMDiffOn_extChartAt.comp (hsm.mono hsub) fun q hq => by
    simpa [extChartAt_source] using hR q hq.1 ((le_max_right _ _).trans hq.2.le)).contDiffOn

/-- **The triangle of a representative settles** at its vertices. -/
theorem settles_of_isOverTriangle {Tα Tβ Tγ : Set X} {x y v : X}
    {ψ : TriangleClass Tα Tβ Tγ x y v} {r : StripRep d X}
    {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} (hr : IsOverTriangle r K ψ)
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsAlong r u) : Settles (E := Fin d → ℂ) x y v u := by
  have hf := FarFloer.Signs.isFramedOn_triangle hr
  have hend : ∀ σ : ℤˣ, IsFramedOn r (endRegion σ 0) := fun σ =>
    ⟨fun p hp => hf.1 p (FarFloer.Signs.endRegion_subset_triangleStrip σ hp),
      hf.2.mono (Set.prod_mono (FarFloer.Signs.endRegion_subset_triangleStrip σ) Subset.rfl)⟩
  have hin : ∀ {p : ℝ × ℝ}, p.1 ∈ Icc (0 : ℝ) 1 → p.2 ≠ 0 → p ∈ FloerAnalysis.triangleStrip :=
    fun hp h => ⟨⟨hp, mem_univ _⟩, fun e => h (congrArg Prod.snd (mem_singleton_iff.1 e))⟩
  obtain ⟨-, -, -, -, -, hx, hv, hy⟩ := id hr
  refine ⟨contMDiffOn_triangle_of_stripForm ((contMDiffOn_map_of_isFramedOn hf).congr
    fun p hp => (hu p hp).symm), ?_, ?_, ?_⟩
  · refine convergesExponentially_of_hasEnd (T := 1) (hend (-1)) hx fun q hq => ?_
    have h1 : (1 : ℝ) ≤ q.2 := hq.2
    rw [← stripForm_eq_cornerForm, ← hu (q.1, -q.2) (hin hq.1 (show -q.2 ≠ 0 by linarith)),
      endMap_apply]
    simp
  · refine convergesExponentially_of_hasEnd (T := 1) (FarFloer.Signs.isFramedOn_cornerRep hr) hy
      fun q hq => ?_
    have h1 : (1 : ℝ) ≤ q.2 := hq.2
    have hq0 : ((q.1, -q.2) : ℝ × ℝ).2 < 0 := by simp only; linarith
    have he : endMap (-1) q = (q.1, -q.2) := by simp [endMap_apply]
    rw [he, show (cornerRep r K).map (q.1, -q.2) = r.map (cornerPoint (q.1, -q.2)) from rfl,
      hu _ (FarFloer.Signs.cornerPoint_mem_triangleStrip hq0 hq.1),
      ← Orientation.diskExtension_stripPoint_eq, FarFloer.Signs.stripPoint_eq_of_halfPlanePoint
        (FarFloer.ContactIndependence.add_one_ne_zero hq0)
        (FarFloer.ContactIndependence.halfPlanePoint_cornerPoint hq0),
      Orientation.stripPoint_eq_stripMap]
    rfl
  · refine convergesExponentially_of_hasEnd (T := 1) (hend 1) hv fun q hq => ?_
    have h1 : (1 : ℝ) ≤ q.2 := hq.2
    rw [← stripForm_eq_cornerForm, ← hu _ (hin hq.1 (by linarith)), endMap_apply]
    simp

end Supplements.TriangleRatio

end
