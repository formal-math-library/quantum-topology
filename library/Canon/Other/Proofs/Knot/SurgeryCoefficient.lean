import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Manifold.DehnFilling
import Canon.Other.Proofs.Manifold.FirstHomology
import Canon.Other.Proofs.Manifold.TopologicalOrientation

/-!
# Surgery coefficients for knots in the three-sphere

The meridian and longitude loops of a tube, the preferred (Seifert) longitude, and the surgery
on a knot in the 3-sphere with a coefficient in `ℚ ∪ {∞}`.
-/

noncomputable section

namespace Canon

open Topology SphereThree

variable {X : Type*} [TopologicalSpace X] {τ : SolidTorus → X}

lemma IsTube.boundaryMap_notMem_tubeCore (hτ : IsTube τ) (p : Torus) :
    τ (SolidTorus.boundaryMap p) ∉ tubeCore τ := by
  rintro ⟨z, hz⟩
  have h := congrArg (fun q : SolidTorus => (q.2 : ℂ)) (hτ.isEmbedding.injective hz)
  exact Circle.coe_ne_zero p.2 h.symm

/-- The boundary torus of a tube, seen in the complement of the core. -/
def IsTube.torusToCompl (hτ : IsTube τ) : C(Torus, ↥(tubeCore τ)ᶜ) :=
  ⟨fun p => ⟨τ (SolidTorus.boundaryMap p), hτ.boundaryMap_notMem_tubeCore p⟩,
    (hτ.isEmbedding.continuous.comp SolidTorus.continuous_boundaryMap).subtype_mk _⟩

/-- The meridian loop `w ↦ τ (1, w)` of a tube, in the complement of the core: it bounds the disc
`{1} × D²` of the tube.

-/
def IsTube.meridianLoop (hτ : IsTube τ) : C(Circle, ↥(tubeCore τ)ᶜ) :=
  hτ.torusToCompl.comp ⟨fun w => (1, w), by fun_prop⟩

/-- The longitude loop `z ↦ τ (z, 1)` of a tube, in the complement of the core.
-/
def IsTube.longitudeLoop (hτ : IsTube τ) : C(Circle, ↥(tubeCore τ)ᶜ) :=
  hτ.torusToCompl.comp ⟨fun z => (z, 1), by fun_prop⟩

/-- The class of the meridian loop in the group of the complement, based at the point `τ (1, 1)`. -/
def IsTube.meridianClass (hτ : IsTube τ) :
    FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl (1, 1)) :=
  curveClass hτ.meridianLoop

/-- The class of the longitude loop in the group of the complement, based at the point `τ (1, 1)`. -/
def IsTube.longitudeClass (hτ : IsTube τ) :
    FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl (1, 1)) :=
  curveClass hτ.longitudeLoop

/-- A tube is Seifert framed when its longitude is the preferred one: null-homologous in the
complement of the core.
-/
def IsSeifertFramed (τ : SolidTorus → X) : Prop :=
  ∃ hτ : IsTube τ, IsNullHomologousCurve hτ.longitudeLoop

/-- A tube in the 3-sphere which preserves orientation, `S¹ × D²` being oriented as a product
and read in the coordinates `(exp (i t), x + i y)`, and the sphere as the boundary of the ball.

-/
def IsOrientationPreservingTube (τ : SolidTorus → SphereThree) : Prop :=
  ∃ f : Circle × ℂ → SphereThree, IsOpenEmbedding f ∧ (∀ p, τ p = f (p.1, p.2)) ∧
    ∀ v : EuclideanSpace ℝ (Fin 3), f (Circle.exp (v 0), ⟨v 1, v 2⟩) ≠ northPole →
      IsOrientationPreservingAt
        (fun u => ofSphereThree (f (Circle.exp (u 0), ⟨u 1, u 2⟩))) v

/-- The space `N` is the result of surgery on the knot `K` in the 3-sphere with coefficient
`r = p / q`: Dehn surgery in an orientation-preserving Seifert-framed tube about `K`, along the
slope of `p μ + q λ`.

-/
def IsRationalSurgery (K : Set SphereThree) (r : OnePoint ℚ) (N : Type*) [TopologicalSpace N] :
    Prop :=
  ∃ τ : SolidTorus → SphereThree, IsOrientationPreservingTube τ ∧ IsSeifertFramed τ ∧
    tubeCore τ = K ∧ IsDehnSurgery τ (Slope.ofRat r) N

/-- The space `N` is the result of zero surgery on the knot `K`: filling of the exterior along
the preferred longitude.
-/
def IsZeroSurgery (K : Set SphereThree) (N : Type*) [TopologicalSpace N] : Prop :=
  IsRationalSurgery K (0 : ℚ) N

end Canon
