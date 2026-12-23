/-
The ball and a handlebody times the circle, glued along a thickened Seifert surface.
-/
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Manifold3.HeegaardManifold
import Canon.Lemmas.Manifold3.SmoothHandlebody
import Canon.Lemmas.Manifold3.SmoothHandlebodyModel
import Canon.Lemmas.TopologicalFour.SolvableAlgebraic.PuncturedGauge
import Canon.Lemmas.TopologicalFour.SolvableAlgebraic.RegionGluing
import Canon.Lemmas.TopManifold.Basic
import Canon.Surface.Basic
import Mathlib.Analysis.Complex.Circle

/-!
# The four-manifold of a derivative

Let `δ` be a plane on the standard surface of genus `g` and `β` an open embedding of the
punctured surface times the line in `ℝ³`: the bicollar of a Seifert surface.  The four-manifold is
the ball glued to the handlebody times the circle along the region `F × [-1, 1]`, which sits in
the sphere by `β` and in the surface times the circle by the inverse Cayley map of the line into
the circle.

## Main definitions and results

* `TopologicalFour.SolvableAlgebraic.heightCircle`: the inverse Cayley map.
* `TopologicalFour.SolvableAlgebraic.Solution`: the four-manifold.
* `TopologicalFour.SolvableAlgebraic.boundary_handlebody_prod_circle`: the boundary of the
  handlebody times the circle.
* `TopologicalFour.SolvableAlgebraic.isTopologicalManifold_solution`,
  `TopologicalFour.SolvableAlgebraic.boundary_solution`: the manifold and its boundary.
-/

open Set Function Topology Metric TopManifold Manifold3

noncomputable section

namespace TopologicalFour.SolvableAlgebraic

/-- The point `((1 - v²) + 2 v i) / (1 + v²)` of the circle. -/
def heightCircle (v : ℝ) : Circle :=
  ⟨⟨(1 - v ^ 2) / (1 + v ^ 2), 2 * v / (1 + v ^ 2)⟩, mem_sphere_zero_iff_norm.2 (by
    have h : (1 + v ^ 2) ≠ 0 := by positivity
    rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]
    field_simp
    ring)⟩

/-- The real coordinate of `heightCircle`. -/
theorem re_heightCircle (v : ℝ) : (heightCircle v : ℂ).re = (1 - v ^ 2) / (1 + v ^ 2) := rfl

/-- The imaginary coordinate of `heightCircle`. -/
theorem im_heightCircle (v : ℝ) : (heightCircle v : ℂ).im = 2 * v / (1 + v ^ 2) := rfl

/-- The line is recovered from its point on the circle. -/
theorem im_div_one_add_re_heightCircle (v : ℝ) :
    (heightCircle v : ℂ).im / (1 + (heightCircle v : ℂ).re) = v := by
  have h : (1 + v ^ 2) ≠ 0 := by positivity
  rw [re_heightCircle, im_heightCircle]
  field_simp
  ring

/-- The line goes onto the circle less `-1`. -/
theorem range_heightCircle : range heightCircle = {z : Circle | (z : ℂ).re ≠ -1} := by
  ext z
  constructor
  · rintro ⟨v, rfl⟩ h
    rw [re_heightCircle, div_eq_iff (by positivity)] at h
    nlinarith
  · intro (hz : (z : ℂ).re ≠ -1)
    refine ⟨(z : ℂ).im / (1 + (z : ℂ).re), Circle.ext ?_⟩
    have h1 : 1 + (z : ℂ).re ≠ 0 := fun h => hz (by linarith)
    have hn : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
      rw [← Complex.normSq_apply]
      exact Circle.normSq_coe z
    have hd : (1 + (z : ℂ).re) ^ 2 + (z : ℂ).im ^ 2 = 2 * (1 + (z : ℂ).re) := by nlinarith
    apply Complex.ext
    · rw [re_heightCircle, div_pow, one_sub_div (pow_ne_zero 2 h1), one_add_div (pow_ne_zero 2 h1),
        div_div_div_cancel_right₀ (pow_ne_zero 2 h1), hd,
        div_eq_iff (mul_ne_zero two_ne_zero h1)]
      nlinarith
    · rw [im_heightCircle, div_pow, one_add_div (pow_ne_zero 2 h1), hd]
      field_simp

/-- The inverse Cayley map is continuous. -/
theorem continuous_heightCircle : Continuous heightCircle := by
  refine Continuous.subtype_mk ?_ _
  exact Complex.equivRealProdCLM.symm.continuous.comp
    (((continuous_const.sub (continuous_pow 2)).div (by fun_prop) fun v => by positivity).prodMk
      ((continuous_const.mul continuous_id).div (by fun_prop) fun v => by positivity))

/-- The line is an open part of the circle. -/
theorem isOpenEmbedding_heightCircle : IsOpenEmbedding heightCircle := by
  refine ⟨⟨⟨?_⟩, LeftInverse.injective (g := fun z : Circle => (z : ℂ).im / (1 + (z : ℂ).re))
    im_div_one_add_re_heightCircle⟩, ?_⟩
  · refine le_antisymm continuous_heightCircle.le_induced fun U hU => ?_
    refine isOpen_induced_iff.2 ⟨(fun z : Circle => (z : ℂ).im / (1 + (z : ℂ).re)) ⁻¹' U ∩
      {z : Circle | (z : ℂ).re ≠ -1}, ?_, ?_⟩
    · have ho : IsOpen {z : Circle | (z : ℂ).re ≠ -1} :=
        isOpen_ne_fun (Complex.continuous_re.comp continuous_subtype_val) continuous_const
      rw [inter_comm]
      refine ContinuousOn.isOpen_inter_preimage ?_ ho hU
      exact (Complex.continuous_im.comp continuous_subtype_val).continuousOn.div
        (continuous_const.add (Complex.continuous_re.comp continuous_subtype_val)).continuousOn
        fun z hz h => hz (by linarith [h])
    · ext v
      simp only [mem_preimage, mem_inter_iff, im_div_one_add_re_heightCircle, and_iff_left_iff_imp]
      exact fun _ => range_heightCircle.subset (mem_range_self v)
  · rw [range_heightCircle]
    exact isOpen_ne_fun (Complex.continuous_re.comp continuous_subtype_val) continuous_const

variable {g : ℕ}

/-- The standard surface in the handlebody. -/
def surfaceIncl (g : ℕ) (q : Surface.standard g) : smoothHandlebody g :=
  ⟨q, le_of_eq (show (q : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = _ from q.2)⟩

/-- The standard surface is embedded in the handlebody. -/
theorem isEmbedding_surfaceIncl (g : ℕ) : IsEmbedding (surfaceIncl g) :=
  IsEmbedding.of_comp (IsEmbedding.subtypeVal.continuous.subtype_mk _) continuous_subtype_val
    IsEmbedding.subtypeVal

/-- Every point of the handlebody has a chart into the half-space. -/
theorem exists_smoothHandlebody_halfSpaceChart (x : smoothHandlebody g) :
    ∃ ψ : OpenPartialHomeomorph (smoothHandlebody g) (EuclideanHalfSpace 3), x ∈ ψ.source := by
  obtain ⟨e, -⟩ := exists_homeomorph_smoothHandlebody_handlebody g
  exact exists_halfSpaceChart_of_homeomorph_handlebody e x

/-- The boundary of the handlebody is the standard surface. -/
theorem boundary_smoothHandlebody :
    boundary 3 (smoothHandlebody g) = range (surfaceIncl g) := by
  obtain ⟨e, he⟩ := exists_homeomorph_smoothHandlebody_handlebody g
  ext x
  rw [mem_boundary_iff_of_homeomorph_handlebody e x, ← he, frontier_smoothHandlebody]
  exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨q, hq⟩ => hq ▸ q.2⟩

/-- The handlebody times the circle is a manifold. -/
theorem isTopologicalManifold_handlebody_prod_circle :
    IsTopologicalManifold 4 (smoothHandlebody g × Circle) :=
  isTopologicalManifold_of_forall_exists_chart fun p => by
    obtain ⟨ψ, hψ⟩ := exists_smoothHandlebody_halfSpaceChart p.1
    obtain ⟨φ, hφ⟩ := exists_chart_circle p.2
    exact ⟨(ψ.prod φ).trans (halfSpaceAppend 3 1).toOpenPartialHomeomorph, by simp [hψ, hφ]⟩

/-- Its boundary is the standard surface times the circle. -/
theorem boundary_handlebody_prod_circle :
    boundary 4 (smoothHandlebody g × Circle) = range (Prod.map (surfaceIncl g) id) := by
  ext ⟨x, u⟩
  rw [mem_boundary_prod_iff (k := 3) (m := 1) (exists_smoothHandlebody_halfSpaceChart x)
    (exists_chart_circle u), boundary_smoothHandlebody, range_prodMap, range_id]
  simp

variable {δ : ℂ → Surface.standard g} (hδ : IsOpenEmbedding δ)

/-- The bicollar in the boundary of the ball. -/
def ballSeam (β : Puncture δ × ℝ → EuclideanSpace ℝ (Fin 3)) (p : Puncture δ × ℝ) :
    closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨Knot.stereoInv (β p), sphere_subset_closedBall (Knot.stereoInv (β p)).2⟩

/-- The punctured surface times the line in the boundary of the handlebody times the circle. -/
def handleSeam (δ : ℂ → Surface.standard g) (p : Puncture δ × ℝ) : smoothHandlebody g × Circle :=
  (surfaceIncl g p.1.1, heightCircle p.2)

/-- The second seam is an embedding. -/
theorem isEmbedding_handleSeam : IsEmbedding (handleSeam δ) :=
  ((isEmbedding_surfaceIncl g).comp IsEmbedding.subtypeVal).prodMap
    isOpenEmbedding_heightCircle.isEmbedding

/-- The second seam lies in the boundary. -/
theorem range_handleSeam_subset :
    range (handleSeam δ) ⊆ boundary 4 (smoothHandlebody g × Circle) := by
  rintro _ ⟨p, rfl⟩
  rw [boundary_handlebody_prod_circle]
  exact ⟨(p.1.1, heightCircle p.2), rfl⟩

variable {β : Puncture δ × ℝ → EuclideanSpace ℝ (Fin 3)} (hβ : IsOpenEmbedding β)

include hβ in
/-- The first seam is an embedding. -/
theorem isEmbedding_ballSeam : IsEmbedding (ballSeam β) :=
  (IsEmbedding.subtypeVal.comp (Knot.isOpenEmbedding_stereoInv.isEmbedding.comp
    hβ.isEmbedding)).codRestrict _ _

/-- The first seam lies in the boundary. -/
theorem range_ballSeam_subset : range (ballSeam β) ⊆
    boundary 4 (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  rintro _ ⟨p, rfl⟩
  rw [boundary_closedBall]
  exact mem_sphere_zero_iff_norm.1 (Knot.stereoInv (β p)).2

include hβ in
/-- The seam is a three-manifold. -/
theorem exists_seam_chart (p : Puncture δ × ℝ) :
    ∃ φ : OpenPartialHomeomorph (Puncture δ × ℝ) (EuclideanSpace ℝ (Fin 3)), p ∈ φ.source :=
  have : Nonempty (Puncture δ × ℝ) := ⟨p⟩
  ⟨hβ.toOpenPartialHomeomorph β, mem_univ _⟩

variable (g) in
/-- The standard surface is compact. -/
theorem compactSpace_standard : CompactSpace (Surface.standard g) :=
  isCompact_iff_compactSpace.1 (Surface.StandardModel.isCompact_carrier g)

/-- The four-manifold: the ball and the handlebody times the circle glued along the region. -/
abbrev Solution (hδ : IsOpenEmbedding δ) (β : Puncture δ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    Type :=
  RegionGluing.Glued (puncturedGauge hδ) (ballSeam β) (handleSeam δ)

/-- The ball in the four-manifold. -/
abbrev solutionBall (hδ : IsOpenEmbedding δ) (β : Puncture δ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 → Solution hδ β :=
  GluedSpace.inl _ _

/-- The handlebody times the circle in the four-manifold. -/
abbrev solutionHandle (hδ : IsOpenEmbedding δ) (β : Puncture δ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    smoothHandlebody g × Circle → Solution hδ β :=
  GluedSpace.inr _ _

/-- The four-manifold is compact. -/
theorem compactSpace_solution : CompactSpace (Solution hδ β) :=
  have := isCompact_iff_compactSpace.1 (isCompact_smoothHandlebody g)
  inferInstance

include hβ

/-- The four-manifold is a manifold. -/
theorem isTopologicalManifold_solution : IsTopologicalManifold 4 (Solution hδ β) :=
  have := isCompact_iff_compactSpace.1 (isCompact_smoothHandlebody g)
  have := compactSpace_standard g
  RegionGluing.isTopologicalManifold_glued (n := 3) _ (exists_seam_chart hβ)
    (isCompact_region_puncturedGauge hδ) isTopologicalManifold_closedBall
    (isEmbedding_ballSeam hβ) range_ballSeam_subset isTopologicalManifold_handlebody_prod_circle
    isEmbedding_handleSeam range_handleSeam_subset

/-- The boundary of the four-manifold. -/
theorem boundary_solution : boundary 4 (Solution hδ β) =
    solutionBall hδ β '' ({x | ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1} \
        ballSeam β '' (puncturedGauge hδ).core) ∪
      solutionHandle hδ β '' (range (Prod.map (surfaceIncl g) id) \
        handleSeam δ '' (puncturedGauge hδ).core) := by
  have := isCompact_iff_compactSpace.1 (isCompact_smoothHandlebody g)
  have := compactSpace_standard g
  rw [← boundary_closedBall, ← boundary_handlebody_prod_circle]
  exact RegionGluing.boundary_glued (n := 3) _ (exists_seam_chart hβ)
    (isCompact_region_puncturedGauge hδ) isTopologicalManifold_closedBall
    (isEmbedding_ballSeam hβ) range_ballSeam_subset isTopologicalManifold_handlebody_prod_circle
    isEmbedding_handleSeam range_handleSeam_subset

end TopologicalFour.SolvableAlgebraic
