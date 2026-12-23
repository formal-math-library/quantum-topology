/-
Seifert blocks give a presentation of a Seifert manifold.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertPresentation.Filling
import Canon.Lemmas.Manifold.Orientation.LinearSign
import Canon.Lemmas.Manifold.Orientation.LocalSignPush
import Canon.Published3.Seifert.ReversePresentation

/-!
# The presentation given by Seifert blocks

The proofs about Seifert manifolds with three singular fibres use smooth coordinates of the whole
manifold, `Manifold3.SeifertBlocks`: open pants times the circle and three open solid tori.  The
part over the compact pants and the closed unit solid tori are a presentation of the manifold in the
official sense, with the same integers.  Reversing the blocks reverses the presentation.

## Main definitions and results

* `Published3.Links.SeifertBlocks.toPresentation`: the presentation given by Seifert blocks.
* `Published3.Links.SeifertBlocks.toPresentation_reverse`: the two reverses agree.
-/

open Set Metric Topology Filter Manifold3
open Manifold3.SeifertBlocks (domain ring)
open Canon (SolidTorus Torus)
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace Published3.Links.SeifertBlocks

/-- The unit disc is symmetric in the real axis. -/
private theorem conj_mem {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    conj z ∈ closedBall (0 : ℂ) 1 := by
  rwa [mem_closedBall_zero_iff, Complex.norm_conj, ← mem_closedBall_zero_iff]

/-- The solid torus of the official presentations and that of the fillings: the factors are
exchanged and both are reflected. -/
private def turn : closedBall (0 : ℂ) 1 × Circle ≃ₜ SolidTorus where
  toFun x := (x.2⁻¹, ⟨conj (x.1 : ℂ), conj_mem x.1.2⟩)
  invFun x := (⟨conj (x.2 : ℂ), conj_mem x.2.2⟩, x.1⁻¹)
  left_inv _ := Prod.ext (Subtype.ext (Complex.conj_conj _)) (inv_inv _)
  right_inv _ := Prod.ext (inv_inv _) (Subtype.ext (Complex.conj_conj _))
  continuous_toFun := continuous_snd.inv.prodMk
    ((Complex.continuous_conj.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _)
  continuous_invFun := ((Complex.continuous_conj.comp
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _).prodMk continuous_fst.inv

/-- The boundary tori correspond. -/
private theorem image_turn : turn '' {x | ‖(x.1 : ℂ)‖ = 1} = SolidTorus.boundary := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(x.2⁻¹, ⟨conj (x.1 : ℂ), mem_sphere_zero_iff_norm.2 (by simpa using hx)⟩), rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨turn.symm (SolidTorus.boundaryMap p), (Complex.norm_conj _).trans (Circle.norm_coe p.2),
      turn.apply_symm_apply _⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : Manifold3.SeifertBlocks o α β a b)

/-- The circle bundle over the compact pants. -/
def bundle (x : holedAnnulus 1 × Circle) : M := B.pants (Complex.arg x.2, x.1)

/-- The closed unit solid tori. -/
def tube (i : Fin 3) (x : closedBall (0 : ℂ) 1 × Circle) : M := B.torus i (Complex.arg x.2, x.1)

/-- The circle bundle in the coordinates of the pants. -/
theorem bundle_exp (z : holedAnnulus 1) (φ : ℝ) : bundle B (z, Circle.exp φ) = B.pants (φ, z) :=
  B.pantsMap_exp (Manifold3.SeifertBlocks.holedAnnulus_subset_domain z.2) φ

/-- The solid tori in their coordinates. -/
theorem tube_exp (i : Fin 3) (w : closedBall (0 : ℂ) 1) (t : ℝ) :
    tube B i (w, Circle.exp t) = B.torus i (t, w) := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
  exact (B.torus_eq_iff _ _ _ _ _ _).2 ⟨rfl, rfl, k, by linarith⟩

/-- The solid tori are those of the filling. -/
private theorem tube_eq (i : Fin 3) : tube B i = B.tubeMap i ∘ turn := by
  funext ⟨w, v⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective v
  rw [tube_exp]
  show _ = B.tubeMap i ((Circle.exp t)⁻¹, _)
  rw [← Circle.exp_neg, B.tubeMap_exp, neg_neg, Complex.conj_conj]

/-- The gluing maps of the boundary tori. -/
theorem tube_boundary (i : Fin 3) (u w : Circle) :
    tube B i (⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩, w) =
      bundle B (boundaryCircle 1 i (u ^ β i * w ^ b i), u ^ α i * w ^ a i) := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  obtain ⟨t, rfl⟩ := Circle.exp_surjective w
  simp only [← Circle.exp_zsmul, ← Circle.exp_add, zsmul_eq_mul]
  rw [tube_exp, bundle_exp, Manifold3.SeifertBlocks.coe_boundaryCircle_exp]
  have h := B.torus_exp i t 0 θ
  rwa [Complex.ofReal_zero, zero_add, ← Circle.coe_exp] at h

/-- The circle bundle is that of the filling. -/
private theorem range_bundle : range (bundle B) = range (Subtype.val :
    B.pantsMap '' (Manifold3.SeifertBlocks.planarPart ×ˢ univ) → M) := by
  rw [Subtype.range_coe]
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨((x.1 : ℂ), x.2), ⟨⟨x.1, x.1.2, rfl⟩, mem_univ _⟩, rfl⟩
  · rintro ⟨⟨_, v⟩, ⟨⟨z, hz, rfl⟩, -⟩, rfl⟩
    exact ⟨(⟨z, hz⟩, v), rfl⟩

/-- The boundary tori of the circle bundle are those of the filling. -/
private theorem image_boundaryTorus [T2Space M] (i : Fin 3) :
    bundle B '' boundaryTorus 1 i = B.tubeMap i '' SolidTorus.boundary := by
  rw [← B.isDehnFillingBy_pantsMap.image_torus i, ← range_comp]
  ext y
  constructor
  · rintro ⟨⟨z, v⟩, ⟨u, rfl⟩, rfl⟩
    obtain ⟨χ, rfl⟩ := Circle.exp_surjective u
    refine ⟨(v, Circle.exp (-χ)), ?_⟩
    show B.pantsMap (Manifold3.SeifertBlocks.endDisc i.castSucc (Circle.exp (-χ)), v) = _
    rw [Manifold3.SeifertBlocks.endDisc_castSucc_exp, neg_neg,
      ← Manifold3.SeifertBlocks.coe_boundaryCircle_exp]
    rfl
  · rintro ⟨⟨v, u⟩, rfl⟩
    obtain ⟨χ, rfl⟩ := Circle.exp_surjective u
    refine ⟨(boundaryCircle 1 i (Circle.exp (-χ)), v), ⟨_, rfl⟩, ?_⟩
    show _ = B.pantsMap (Manifold3.SeifertBlocks.endDisc i.castSucc (Circle.exp χ), v)
    rw [Manifold3.SeifertBlocks.endDisc_castSucc_exp,
      ← Manifold3.SeifertBlocks.coe_boundaryCircle_exp]
    rfl

/-- The circle bundle and the solid tori are a Dehn filling. -/
theorem isDehnFillingGluing [T2Space M] :
    IsDehnFillingGluing (bundle B) (tube B) (boundaryTorus 1)
      fun i u => (boundaryCircle 1 i (u ^ β i), u ^ α i) := by
  have h := B.isDehnFillingBy_pantsMap
  have hr (i : Fin 3) : range (tube B i) = range (B.tubeMap i) := by
    rw [tube_eq]
    exact turn.surjective.range_comp _
  have hc : CompactSpace (holedAnnulus 1) := isCompact_iff_compactSpace.1
    (((isCompact_closedBall (0 : ℂ) 2).diff isOpen_ball).diff (isOpen_iUnion fun _ => isOpen_ball))
  refine ⟨Continuous.isClosedEmbedding ?_ fun x y hxy => ?_, fun i => ?_, fun i k hik => ?_, ?_,
    fun i => ?_, fun i => ?_, fun i u => ?_⟩
  · exact B.continuousOn_pantsMap.comp_continuous (f := fun x : holedAnnulus 1 × Circle =>
      (((x.1 : ℂ) : OnePoint ℂ), x.2)) ((OnePoint.continuous_coe.comp
        (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
      fun x => ⟨⟨x.1, x.1.2, rfl⟩, mem_univ _⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (B.injOn_pantsMap (x₁ := (((x.1 : ℂ) : OnePoint ℂ), x.2))
      (x₂ := (((y.1 : ℂ) : OnePoint ℂ), y.2)) ⟨⟨x.1, x.1.2, rfl⟩, mem_univ _⟩
      ⟨⟨y.1, y.1.2, rfl⟩, mem_univ _⟩ hxy)
    exact Prod.ext (Subtype.ext (OnePoint.coe_injective h1)) h2
  · rw [tube_eq]
    exact (h.isClosedEmbedding_solidTorus i).comp turn.isClosedEmbedding
  · rw [hr, hr]
    exact h.disjoint hik
  · rw [range_bundle, iUnion_congr hr, h.union_eq_univ]
  · rw [range_bundle, hr, h.inter_eq, image_boundaryTorus]
  · rw [tube_eq, image_comp, image_turn, image_boundaryTorus]
  · have := tube_boundary B i u 1
    rwa [one_zpow, one_zpow, mul_one, mul_one] at this

/-- The coordinates `(t, x + i y)` of the point `(x, y, t)` of space. -/
private def coord : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ :=
  (EuclideanSpace.proj (2 : Fin 3)).prod (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))))

/-- These coordinates are positive. -/
private theorem preservesAt_coord (w : EuclideanSpace ℝ (Fin 3)) :
    (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex) coord w := by
  have h : (0 : ℝ) < realComplexBasis.det
      (fun i => coord ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i)) := by
    rw [Module.Basis.det_apply, Matrix.det_fin_three]
    simp [Module.Basis.toMatrix_apply, realComplexBasis_repr_zero, realComplexBasis_repr_one,
      realComplexBasis_repr_two, coord]
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3) finrank_euclideanSpace_fin
    finrank_real_prod_complex (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    realComplexBasis (Module.Basis.orientation_reindex _ _).symm
    stdOrientationRealComplex_eq (lt_of_lt_of_eq h (congrArg _ (funext fun i => ?_)))
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  rfl

/-- The pants preserve orientation in these coordinates. -/
private theorem hasLocalSign_pants {y : EuclideanSpace ℝ (Fin 3)} (hy : (coord y).2 ∈ domain) :
    o.HasLocalSign (B.pants ∘ coord) y 1 := by
  have hD : IsOpen ((univ : Set ℝ) ×ˢ domain) :=
    isOpen_univ.prod Manifold3.SeifertBlocks.isOpen_domain
  have hp (w : EuclideanSpace ℝ (Fin 3)) (hw : (coord w).2 ∈ domain) :
      MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.pants (coord w) :=
    (B.contMDiffOn_pants.contMDiffAt (hD.mem_nhds ⟨mem_univ _, hw⟩)).mdifferentiableAt (by simp)
  have hc (w : EuclideanSpace ℝ (Fin 3)) : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) coord w :=
    coord.differentiableAt.mdifferentiableAt
  refine Manifold.Orientation.HasLocalSign.comp_differentiable (f := id) continuousAt_id
    BoundarylessManifold.isInteriorPoint ((hp y hy).comp y (hc y)) ?_
    ((B.preservesAt_pants _ ⟨mem_univ _, hy⟩).comp (preservesAt_coord y) (hp y hy) (hc y))
    (Manifold.Orientation.hasLocalSign_of_det_pos (LinearEquiv.refl ℝ _) y (by simp))
  have hcont (w : EuclideanSpace ℝ (Fin 3)) (hw : (coord w).2 ∈ domain) :
      ContinuousAt (B.pants ∘ coord) w := (hp w hw).continuousAt.comp coord.continuous.continuousAt
  filter_upwards [(coord.continuous.snd.isOpen_preimage _
    Manifold3.SeifertBlocks.isOpen_domain).mem_nhds hy, (hcont y hy).preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := 𝓡 3) _)] with w hw hw'
  exact (continuousAt_extChartAt' hw').comp (hcont w hw)

/-- **Seifert blocks as a presentation.**  The circle bundle over the compact pants and the closed
unit solid tori of the blocks are a presentation of the manifold with the same integers. -/
def toPresentation [T2Space M] : SeifertPresentation (n := 1) o α β where
  bundle := bundle B
  tube := tube B
  a := a
  b := b
  det_eq_one := B.det
  isDehnFillingGluing := isDehnFillingGluing B
  tube_boundary := tube_boundary B
  isPositive := ⟨B.pants ∘ coord, fun y h => (bundle_exp B ⟨_, h⟩ (y 2)).symm, fun _ hy =>
    hasLocalSign_pants B (Manifold3.SeifertBlocks.holedAnnulus_subset_domain (interior_subset hy))⟩

/-- A presentation is determined by its maps and its longitudes. -/
private theorem ext_presentation {P Q : SeifertPresentation (n := 1) o α β}
    (h1 : P.bundle = Q.bundle) (h2 : P.tube = Q.tube) (h3 : P.a = Q.a) (h4 : P.b = Q.b) :
    P = Q := by
  cases P
  cases Q
  cases h1
  cases h2
  cases h3
  cases h4
  rfl

/-- **The reverse.**  The reversed blocks give the reverse of the presentation. -/
theorem toPresentation_reverse [T2Space M] :
    toPresentation B.reverse = (toPresentation B).reverse := by
  refine ext_presentation (funext fun ⟨z, v⟩ => ?_) (funext fun i => funext fun ⟨w, v⟩ => ?_)
    rfl rfl
  · obtain ⟨φ, rfl⟩ := Circle.exp_surjective v
    refine (bundle_exp B.reverse z φ).trans (Eq.trans ?_ (congrArg (bundle B)
      (Prod.ext (x := (z, Circle.exp (-φ))) rfl (Circle.exp_neg φ))))
    rw [bundle_exp]
    exact congrArg B.pants (Manifold3.SeifertBlocks.turn_apply φ z)
  · obtain ⟨t, rfl⟩ := Circle.exp_surjective v
    refine (tube_exp B.reverse i w t).trans (Eq.trans ?_ (congrArg (tube B i)
      (Prod.ext (x := (w, Circle.exp (-t))) rfl (Circle.exp_neg t))))
    rw [tube_exp]
    exact congrArg (B.torus i) (Manifold3.SeifertBlocks.turn_apply t w)

end Published3.Links.SeifertBlocks
