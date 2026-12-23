/-
Restricting a class to points and reading points near a corner.
-/
import Canon.Lemmas.NormalSurfaces.Orientation.Signs

/-!
# Classes at points and points near a corner

A class along a neighbourhood restricts to each point, with one sign on a connected chart inside
it.  Points of a tetrahedron are read in the corner simplex and moved into the open simplex and
into the domain of the chart of a face.

## Main results

* `NormalSurfaces.exists_sign_classAt`: one sign on a connected chart.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric Equiv Module Filter Topology AlgebraicTopology

noncomputable section

namespace NormalSurfaces

variable {τ : Type} (g : TetrahedralGluing τ)

/-- The restriction of a class to a point. -/
def classAt {X : Type} [TopologicalSpace X] {V : Set X} (z : homologyAlong ℤ V 3) {y : X}
    (hy : y ∈ V) : homologyAlong ℤ ({y} : Set X) 3 :=
  (homologyAlong.restrict ℤ (singleton_subset_iff.2 hy) 3).hom z

/-- **A class along a neighbourhood has one sign on a connected chart inside it.** -/
theorem exists_sign_classAt {X : Type} [TopologicalSpace X] [T2Space X]
    (hchart : ∀ x : X, ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)), x ∈ e.source)
    {D : Set Coords} {f : Coords → X} {hf : ContinuousOn f D} (hD : IsOpen D)
    (hconn : IsPreconnected D) (hinj : InjOn f D)
    (hopen : ∀ U ⊆ D, IsOpen U → IsOpen (f '' U)) {V : Set X} (hV : IsOpen V)
    (hmaps : MapsTo f D V) (z : homologyAlong ℤ V 3)
    (hgen : ∀ y (hy : y ∈ V), Submodule.span ℤ {classAt z hy} = ⊤) :
    ∃ s : ZMod 2, ∀ u (hu : u ∈ D),
      HasSimplexClass hf (f u) (signOrientation s) (classAt z (hmaps hu)) := by
  have hF : finrank ℝ Coords = 3 := by simp
  let P : ZMod 2 → Set Coords := fun s => {u | ∃ hu : u ∈ D,
    HasSimplexClass hf (f u) (signOrientation s) (classAt z (hmaps hu))}
  have hdisj : ∀ u ∈ P 0, u ∉ P 1 := fun u ⟨hu, h0⟩ ⟨_, h1⟩ => by
    have h2 := h0.neg hF (by norm_num) hD hinj
    rw [← signOrientation_add_one, zero_add] at h2
    exact ne_neg_of_span_eq_top hchart (hgen _ (hmaps hu)) (h1.unique h2 hD hinj)
  have hor : ∀ u ∈ D, u ∈ P 0 ∨ u ∈ P 1 := fun u hu => by
    obtain ⟨κ, hκ, hcl⟩ := exists_hasSimplexClass (hg := hf) hF (by norm_num) hD hinj hopen hu
      (signOrientation 0)
    obtain ⟨e, he⟩ := hchart (f u)
    obtain ⟨μ₀, h₀⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ e he
      finrank_euclideanSpace_fin
    obtain ⟨a, ha⟩ := (span_singleton_eq_top_iff_exists_units_smul h₀ _).1 (hgen _ (hmaps hu))
    obtain ⟨b, hb⟩ := (span_singleton_eq_top_iff_exists_units_smul h₀ κ).1 hκ
    have key : classAt z (hmaps hu) = κ ∨ classAt z (hmaps hu) = -κ := by
      rcases Int.units_eq_one_or a with rfl | rfl <;>
        rcases Int.units_eq_one_or b with rfl | rfl <;> simp [ha, hb]
    rcases key with h | h
    · exact Or.inl ⟨hu, h ▸ hcl⟩
    · refine Or.inr ⟨hu, ?_⟩
      have h2 := hcl.neg hF (by norm_num) hD hinj
      rw [← signOrientation_add_one, zero_add] at h2
      exact h ▸ h2
  have hop : ∀ s, IsOpen (P s) := fun s => isOpen_iff_mem_nhds.2 fun u ⟨hu, h⟩ => by
    obtain ⟨U, hU, huU, ζ, hζ⟩ := h.exists_nhds hinj hopen
    obtain ⟨e, he⟩ := hchart (f u)
    have hev := homologyAlong.eventually_restrict_eq_iff ℤ e he (hU.mem_nhds huU)
      (hV.mem_nhds (hmaps hu)) ζ z
    have heq := (hζ (f u) huU).unique h hD hinj
    have htend : Tendsto f (𝓝 u) (𝓝 (f u)) := hf.continuousAt (hD.mem_nhds hu)
    filter_upwards [htend.eventually hev, htend.eventually (hU.mem_nhds huU), hD.mem_nhds hu]
      with v hv hvU hvD
    refine ⟨hvD, ?_⟩
    have he := (hv hvU (hmaps hvD)).2 heq
    unfold classAt
    rw [← he]
    exact hζ (f v) hvU
  by_contra! hcon
  obtain ⟨u₀, hu₀, h₀⟩ := hcon 0
  obtain ⟨u₁, hu₁, h₁⟩ := hcon 1
  obtain ⟨w, -, hw0, hw1⟩ := hconn (P 0) (P 1) (hop 0) (hop 1) (fun w hw => hor w hw)
    ⟨u₁, hu₁, (hor u₁ hu₁).resolve_right fun ⟨_, h⟩ => h₁ h⟩
    ⟨u₀, hu₀, (hor u₀ hu₀).resolve_left fun ⟨_, h⟩ => h₀ h⟩
  exact hdisj w hw0 hw1

/-- A point of the simplex read in another order. -/
theorem cornerRead_mem_cornerSimplex (π π' : Perm (Fin 4)) {u : Coords} (hu : u ∈ cornerSimplex) :
    cornerRead π' (cornerCoords π u) ∈ cornerSimplex := by
  refine ⟨fun j => (cornerPointOf π hu).2.1 _, ?_⟩
  have h1 := sum_cornerCoords π u
  rw [← Equiv.sum_comp π' (cornerCoords π u), Fin.sum_univ_succ] at h1
  have : 0 ≤ cornerCoords π u (π' 0) := (cornerPointOf π hu).2.1 _
  show ∑ j : Fin 3, cornerRead π' (cornerCoords π u) j ≤ 1
  simp only [cornerRead]
  linarith

/-- The chart in any order from the chart in the standard one. -/
theorem cornerChart_eq_one (t : τ) (π : Perm (Fin 4)) {u : Coords} (hu : u ∈ cornerSimplex) :
    cornerChart g t π u = cornerChart g t 1 (cornerRead 1 (cornerCoords π u)) := by
  rw [cornerChart_eq g t π hu, cornerChart_eq g t 1 (cornerRead_mem_cornerSimplex π 1 hu)]
  exact congrArg (fun p => Quot.mk g.Glued (⟨t, p⟩ : Σ _ : τ, stdSimplex ℝ (Fin 4)))
    (Subtype.ext (cornerCoords_cornerRead 1 (sum_cornerCoords π u)).symm)

/-- A point of the closed simplex moved towards an inner one is inner. -/
theorem lineMap_mem_openCornerSimplex {u c : Coords} (hu : u ∈ cornerSimplex)
    (hc : c ∈ openCornerSimplex) {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) :
    AffineMap.lineMap u c l ∈ openCornerSimplex := by
  have e : ∀ j, AffineMap.lineMap u c l j = (1 - l) * u j + l * c j := fun j => by
    simp [AffineMap.lineMap_apply_module]
  refine ⟨fun j => ?_, ?_⟩
  · rw [e]; nlinarith [hu.1 j, hc.1 j]
  · show ∑ j, AffineMap.lineMap u c l j < 1
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
    nlinarith [hu.2, show ∑ j, c j < 1 from hc.2]

/-- A point of a plane through a face moved towards one of the domain of its chart is in it. -/
theorem lineMap_mem_bipyramid {w u : Coords} (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (hu : u ∈ bipyramid) {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) :
    AffineMap.lineMap w u l ∈ bipyramid ∧
      ∑ j, AffineMap.lineMap w u l j - 1 = l * (∑ j, u j - 1) := by
  have e : ∀ j, AffineMap.lineMap w u l j = (1 - l) * w j + l * u j := fun j => by
    simp [AffineMap.lineMap_apply_module]
  have hs : ∑ j, AffineMap.lineMap w u l j - 1 = l * (∑ j, u j - 1) := by
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hw1]; ring
  refine ⟨fun j => ?_, hs⟩
  have h := hu j
  constructor
  · rw [e, show 1 - ∑ i, AffineMap.lineMap w u l i = l * (1 - ∑ i, u i) by linarith]
    nlinarith [hw j, h.1]
  · rw [e, hs]
    nlinarith [hw j, h.2]

/-- Small parameters on a segment stay in a ball about its start. -/
theorem exists_lineMap_mem_ball (w u : Coords) {δ : ℝ} (hδ : 0 < δ) :
    ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ AffineMap.lineMap w u l ∈ ball w δ := by
  refine ⟨min 1 (δ / (dist w u + 1)), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
  rw [mem_ball, dist_lineMap_left, Real.norm_of_nonneg (le_min zero_le_one (by positivity))]
  calc min 1 (δ / (dist w u + 1)) * dist w u ≤ δ / (dist w u + 1) * dist w u :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) dist_nonneg
    _ < δ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [dist_nonneg (x := w) (y := u)]

/-- A point of the tetrahedron is read inside the simplex. -/
theorem cornerRead_one_mem (y : stdSimplex ℝ (Fin 4)) :
    cornerRead 1 (y : Fin 4 → ℝ) ∈ cornerSimplex := by
  have h0 : 0 ≤ (y : Fin 4 → ℝ) 0 := y.2.1 0
  have h1 : ∑ i, (y : Fin 4 → ℝ) i = 1 := y.2.2
  rw [Fin.sum_univ_succ] at h1
  refine ⟨fun j => y.2.1 _, ?_⟩
  show ∑ j : Fin 3, cornerRead 1 (y : Fin 4 → ℝ) j ≤ 1
  simp only [cornerRead, Perm.coe_one, id_eq]
  linarith

/-- A point of the tetrahedron is the point of the chart read from it. -/
theorem cornerChart_cornerRead_one (p : Σ _ : τ, stdSimplex ℝ (Fin 4)) :
    cornerChart g p.1 1 (cornerRead 1 (p.2 : Fin 4 → ℝ)) = Quot.mk g.Glued p := by
  obtain ⟨t, y⟩ := p
  rw [cornerChart_eq g t 1 (cornerRead_one_mem y)]
  exact congrArg (fun p => Quot.mk g.Glued (⟨t, p⟩ : Σ _ : τ, stdSimplex ℝ (Fin 4)))
    (Subtype.ext (cornerCoords_cornerRead 1 y.2.2))

/-- The centre of the simplex. -/
theorem centre_mem_openCornerSimplex : (fun _ => 1 / 4 : Coords) ∈ openCornerSimplex :=
  ⟨fun _ => by norm_num, by simp only [Set.mem_ofPred_eq]; norm_num [Fin.sum_univ_three]⟩

end NormalSurfaces
