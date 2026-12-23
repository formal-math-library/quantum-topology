/-
The half turn of the twice marked sphere which exchanges the poles.
-/
import Canon.Lemmas.DGGPR.LawsHold.CylinderGluing
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.QuantisationTheory.SkeinFunctor.CylinderDirection
import Canon.Lemmas.QuantisationTheory.SkeinFunctor.MorphismComposition
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PoleDiscs
import Canon.Lemmas.SingularCohomology.One

/-!
# The half turn which exchanges the poles

The half turn `(x₀, x₁, x₂) ↦ (-x₀, x₁, -x₂)` of the round sphere carries the disc about either
pole to that about the other, so it is a morphism of the sphere with both poles marked.  Its
cobordism is no cobordism of the identity: the ribbon which starts at the first pole ends at the
second.

## Main definitions

* `QuantisationTheory.SkeinFunctor.halfTurn`: the marked diffeomorphism.
* `QuantisationTheory.SkeinFunctor.halfTurnHom`: the morphism with weight `0`.

## Main results

* `QuantisationTheory.SkeinFunctor.exists_isMorphismCobordism_halfTurn`: a cobordism of the half
  turn which is none of the identity.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface CategoryTheory DGGPR MonoidalCategory Set
open FarTopology.ConformalBlocks FarTopology.PoleDiscs FarTopology.RoundSphere
open OpenPartialHomeomorph
open scoped Manifold ContDiff

noncomputable section

universe u

namespace QuantisationTheory.SkeinFunctor

/-- The signs `(-1, 1, -1)` of the half turn. -/
def halfTurnLinear : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 3 =>
    if i = 1 then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ

/-- The coordinates of the image of a point under the half turn. -/
theorem halfTurnLinear_apply (x : EuclideanSpace ℝ (Fin 3)) :
    halfTurnLinear x = !₂[-x 0, x 1, -x 2] := by
  ext i
  fin_cases i <;> simp [halfTurnLinear]

/-- The half turn has determinant one. -/
theorem det_halfTurnLinear :
    LinearMap.det (halfTurnLinear.toLinearEquiv :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, halfTurnLinear_apply]

/-- The half turn as a diffeomorphism of the sphere. -/
def halfTurnDiffeomorph :
    (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier :=
  letI := Manifold.fact_finrank_euclideanSpace_succ 2
  { toEquiv := Manifold.sphereEquiv halfTurnLinear
    contMDiff_toFun := (Manifold.contMDiff_sphereEquiv halfTurnLinear).of_le le_top
    contMDiff_invFun := (Manifold.contMDiff_sphereEquiv halfTurnLinear.symm).of_le le_top }

/-- The half turn exchanges the discs about the poles. -/
theorem halfTurn_poleDisc (z : ℂ) :
    halfTurnDiffeomorph (poleDisc pos z) = poleDisc neg z ∧
      halfTurnDiffeomorph (poleDisc neg z) = poleDisc pos z := by
  constructor <;> refine Subtype.ext ((halfTurnLinear_apply _).trans (PiLp.ext fun i => ?_)) <;>
    fin_cases i <;> simp [poleDisc, poleInverse, polePoint, pos, neg] <;> ring

/-- The differential of the half turn exchanges the images of `1`. -/
theorem mfderiv_halfTurn_poleDisc :
    mfderiv (𝓡 2) (𝓡 2) halfTurnDiffeomorph (poleDisc pos 0)
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (poleDisc pos) 0 (1 : ℂ)) =
      mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (poleDisc neg) 0 (1 : ℂ) ∧
    mfderiv (𝓡 2) (𝓡 2) halfTurnDiffeomorph (poleDisc neg 0)
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (poleDisc neg) 0 (1 : ℂ)) =
      mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (poleDisc pos) 0 (1 : ℂ) := by
  have key : ∀ σ τ : Sign, (∀ z, halfTurnDiffeomorph (poleDisc σ z) = poleDisc τ z) →
      mfderiv (𝓡 2) (𝓡 2) halfTurnDiffeomorph (poleDisc σ 0)
          (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (poleDisc σ) 0 (1 : ℂ)) =
        mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (poleDisc τ) 0 (1 : ℂ) := fun σ τ h =>
    (mfderiv_comp_apply (0 : ℂ) (halfTurnDiffeomorph.mdifferentiable (by simp) _)
      ((isLocalDiffeomorphAt_poleDisc σ 0).contMDiffAt.mdifferentiableAt (by simp))
      (1 : ℂ)).symm.trans
        (by rw [show halfTurnDiffeomorph ∘ poleDisc σ = poleDisc τ from funext h])
  exact ⟨key pos neg fun z => (halfTurn_poleDisc z).1, key neg pos fun z => (halfTurn_poleDisc z).2⟩

/-- The points of the twice marked sphere are the two poles. -/
theorem eq_pole (p : twoSphere.points) :
    (p : twoSphere.surface.carrier) = poleDisc pos 0 ∨
      (p : twoSphere.surface.carrier) = poleDisc neg 0 :=
  ((Finset.mem_cons (h := poleDisc_zero_notMem)).1 p.2).imp_right Finset.mem_singleton.1

/-- The half turn is a diffeomorphism of the twice marked sphere. -/
theorem isMarkedDiffeo_halfTurn :
    Morphism.IsMarkedDiffeo twoSphere twoSphere halfTurnDiffeomorph := by
  refine ⟨?_, ?_, fun p hp => ?_⟩
  · have h := (Manifold.preserves_sphereEquiv_iff 2 halfTurnLinear).2
      (by rw [det_halfTurnLinear]; exact one_pos)
    exact h
  · show halfTurnDiffeomorph ''
      ↑(Finset.cons (poleDisc pos 0) {poleDisc neg 0} poleDisc_zero_notMem) =
      ↑(Finset.cons (poleDisc pos 0) {poleDisc neg 0} poleDisc_zero_notMem)
    rw [Finset.coe_cons, Finset.coe_singleton, image_insert_eq, image_singleton,
      (halfTurn_poleDisc 0).1, (halfTurn_poleDisc 0).2, pair_comm]
  · obtain ⟨x, hx⟩ := p
    rcases eq_pole ⟨x, hx⟩ with e | e
    · change x = poleDisc pos 0 at e
      subst e
      show discRay (halfTurnDiffeomorph (poleDisc pos 0)) =
        Module.Ray.map (halfTurnDiffeomorph.mfderivToContinuousLinearEquiv (by simp)
          (poleDisc pos 0)).toLinearEquiv (discRay (poleDisc pos 0))
      simp only [(halfTurn_poleDisc 0).1, discRay_poleDisc]
      erw [Module.Ray.map_apply]
      congr 1
      exact mfderiv_halfTurn_poleDisc.1.symm
    · change x = poleDisc neg 0 at e
      subst e
      show discRay (halfTurnDiffeomorph (poleDisc neg 0)) =
        Module.Ray.map (halfTurnDiffeomorph.mfderivToContinuousLinearEquiv (by simp)
          (poleDisc neg 0)).toLinearEquiv (discRay (poleDisc neg 0))
      simp only [(halfTurn_poleDisc 0).2, discRay_poleDisc]
      erw [Module.Ray.map_apply]
      congr 1
      exact mfderiv_halfTurn_poleDisc.2.symm

/-- The half turn as a marked diffeomorphism. -/
def halfTurn : Morphism.MarkedDiffeo twoSphere twoSphere :=
  ⟨halfTurnDiffeomorph, isMarkedDiffeo_halfTurn⟩

/-- The half turn moves both poles. -/
theorem halfTurn_apply_ne (p : twoSphere.points) : halfTurn.1 p ≠ p := by
  have hne : poleDisc pos 0 ≠ poleDisc neg 0 := fun h =>
    Set.disjoint_left.1 disjoint_range_poleDisc ⟨0, rfl⟩ ⟨0, h.symm⟩
  obtain ⟨x, hx⟩ := p
  rcases eq_pole ⟨x, hx⟩ with e | e
  · change x = poleDisc pos 0 at e
    subst e
    exact fun h => hne ((halfTurn_poleDisc 0).1.symm.trans h).symm
  · change x = poleDisc neg 0 at e
    subst e
    exact fun h => hne ((halfTurn_poleDisc 0).2.symm.trans h)

/-- The morphism of the half turn with weight `0`. -/
def halfTurnHom : (Labeled.mk twoSphere fun _ => () : Labeled Unit) ⟶
    Labeled.mk twoSphere fun _ => () :=
  ⟨⟨Quot.mk _ halfTurn, 0⟩, fun _ _ _ => rfl⟩

/-- The framing vectors at the poles which the discs give. -/
def poleVectors : SurfaceDecoration twoSphere := fun p =>
  if h : 0 < (p : twoSphere.surface.carrier).1 0 then
    ⟨mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (poleDisc pos) 0 (1 : ℂ), mfderiv_poleDisc_ne_zero pos,
      (if_pos h).symm⟩
  else
    ⟨mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (poleDisc neg) 0 (1 : ℂ), mfderiv_poleDisc_ne_zero neg,
      (if_neg h).symm⟩

/-- The framing at the first pole is the image of `1`. -/
theorem poleVectors_northPoint :
    ((poleVectors northPoint).1 : EuclideanSpace ℝ (Fin 2)) =
      mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (poleDisc pos) 0 (1 : ℂ) := by
  have h : (0 : ℝ) < (poleDisc pos 0).1 0 := by simpa [pos] using mul_poleDisc_pos pos 0
  exact congrArg Subtype.val (dif_pos h)

/-- The framing at the second pole is the image of `1`. -/
theorem poleVectors_southPoint :
    ((poleVectors southPoint).1 : EuclideanSpace ℝ (Fin 2)) =
      mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (poleDisc neg) 0 (1 : ℂ) := by
  have h : ¬(0 : ℝ) < (poleDisc neg 0).1 0 := by
    have := mul_poleDisc_pos neg 0
    simp only [neg] at this ⊢
    linarith
  exact congrArg Subtype.val (dif_neg h)

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The half turn maps the decorated sphere of these vectors and one colour to itself. -/
theorem image_marks_halfTurn (a : C) :
    MarkedPoint.map halfTurn.1 '' (poleVectors.decorate (fun _ => a) univ).marks =
      (poleVectors.decorate (fun _ => a) univ).marks := by
  have k₁ : MarkedPoint.map halfTurn.1 (poleVectors.mark (fun _ => a) northPoint) =
      poleVectors.mark (fun _ => a) southPoint :=
    MarkedPoint.ext_of (halfTurn_poleDisc 0).1 rfl
      (((congrArg _ poleVectors_northPoint).trans mfderiv_halfTurn_poleDisc.1).trans
        poleVectors_southPoint.symm) rfl
  have k₂ : MarkedPoint.map halfTurn.1 (poleVectors.mark (fun _ => a) southPoint) =
      poleVectors.mark (fun _ => a) northPoint :=
    MarkedPoint.ext_of (halfTurn_poleDisc 0).2 rfl
      (((congrArg _ poleVectors_southPoint).trans mfderiv_halfTurn_poleDisc.2).trans
        poleVectors_northPoint.symm) rfl
  have hpts : (univ : Set twoSphere.points) = {northPoint, southPoint} :=
    (eq_univ_of_forall fun p => (eq_pole p).imp Subtype.ext Subtype.ext).symm
  show MarkedPoint.map halfTurn.1 '' (poleVectors.mark (fun _ => a) '' univ) =
    poleVectors.mark (fun _ => a) '' univ
  rw [hpts, image_pair, image_pair, k₁, k₂, pair_comm]

/-- The half turn has a mapping cylinder for these framing vectors. -/
theorem exists_isMappingCylinder_halfTurn (a : C) {δ₂ : SurfaceDecoration twoSphere}
    (e : δ₂ = poleVectors) :
    ∃ A : DecoratedCobordism (δ₂.decorate (fun _ => a) univ) (δ₂.decorate (fun _ => a) univ),
      A.weight = 0 ∧ A.IsMappingCylinder halfTurn.1 := by
  subst e
  have hsub : Subsingleton
      (singularCohomologyB ℝ (ClosedOrientedManifold.sphere 2).carrier ℝ 1) :=
    subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  let g : SurfaceIso (poleVectors.decorate (fun _ => a) univ)
      (poleVectors.decorate (fun _ => a) univ) :=
    { toDiffeomorph := halfTurn.1
      preserves := halfTurn.2.1
      image_marks := image_marks_halfTurn a
      comap_lagrangian := Submodule.ext fun c => by
        rw [show c = 0 from hsub.elim _ _]
        simp }
  obtain ⟨A, -, hA⟩ := DecoratedCobordism.exists_isMappingCylinder g
  obtain ⟨ψ, hψ, hfig, hw⟩ := hA
  exact ⟨A, hw, ψ, hψ, hfig, hw⟩

open Classical in
/-- **The half turn's cobordism is none of the identity**: for suitable framing vectors the
morphism of the half turn has a cobordism, and this is no cobordism of the identity. -/
theorem exists_isMorphismCobordism_halfTurn (a : C) :
    ∃ (δ : ∀ S, SurfaceDecoration S)
      (M : DecoratedCobordism
        (decorationOf δ (fun _ : Unit => a) (Labeled.mk twoSphere fun _ => ()))
        (decorationOf δ (fun _ : Unit => a) (Labeled.mk twoSphere fun _ => ()))),
      IsMorphismCobordism δ (fun _ : Unit => a) halfTurnHom M ∧
        ¬ IsMorphismCobordism δ (fun _ : Unit => a) (𝟙 (Labeled.mk twoSphere fun _ => ())) M := by
  refine ⟨Function.update rayVectors twoSphere poleVectors, ?_⟩
  obtain ⟨A, hw, hA⟩ :=
    exists_isMappingCylinder_halfTurn a (Function.update_self twoSphere poleVectors rayVectors)
  have hA0 : DecoratedCobordism.IsMappingCylinder halfTurn.1 { A with weight := 0 } := by
    obtain ⟨ψ, hψ, hfig, -⟩ := hA
    exact ⟨ψ, hψ, hfig, rfl⟩
  refine ⟨A, ⟨hw.trans neg_zero.symm, halfTurn, rfl, hA0⟩, fun h => ?_⟩
  exact halfTurn_apply_ne northPoint (apply_eq_of_isMorphismCobordism h hA0
    (h := ⟨Diffeomorph.refl (𝓡 2) _ ∞, Morphism.isMarkedDiffeo_refl twoSphere⟩) rfl northPoint)

end QuantisationTheory.SkeinFunctor

end
