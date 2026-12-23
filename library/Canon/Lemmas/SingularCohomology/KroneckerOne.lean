/-
The Kronecker pairing is injective in degree one.
-/
import Canon.Lemmas.SingularCohomology.Kronecker
import Canon.Lemmas.SingularCohomology.One

/-!
# The Kronecker pairing in degree one

A singular `1`-cocycle which vanishes on every loop is a coboundary, whether the space is
path-connected or not: choose a base point in every path component and a path from it to every
point of the component.  Hence a class of the first singular cohomology which pairs to zero with
every homology class is zero, for every space and all coefficients.

## Main results

* `SingularCochain.mem_oneCoboundaries_of_forall_ofPath_eq_zero`: a `1`-cocycle which vanishes
  on the simplices of all loops is a coboundary.
* `AlgebraicTopology.singularCohomologyB.kronecker_one_injective`: the Kronecker pairing
  `H¹(X; A) → Hom (H₁(X; R), A)` is injective.
-/

universe u v w

open CategoryTheory Simplicial Opposite

namespace SingularSimplex

variable {X : Type u} [TopologicalSpace X]

/-- The simplex of a path does not change when its end points are rewritten. -/
theorem ofPath_cast {a b a' b' : X} (γ : Path a b) (ha : a' = a) (hb : b' = b) :
    ofPath (γ.cast ha hb) = ofPath γ := by
  subst ha hb
  rfl

end SingularSimplex

namespace SingularCochain

open SingularSimplex

variable {X : Type u} [TopologicalSpace X] {A : Type*} [AddCommGroup A]

/-- A singular `1`-cocycle which vanishes on the simplex of every loop is a coboundary.  The
space need not be path-connected: the cochain `ψ` with coboundary `φ` is the value of `φ` on a
path from a chosen base point of the path component. -/
theorem mem_oneCoboundaries_of_forall_ofPath_eq_zero (φ : oneCocycles X A)
    (h : ∀ (x : X) (γ : Path x x), φ.1 (ofPath γ) = 0) : φ.1 ∈ oneCoboundaries X A := by
  let b : X → X := fun y => Quotient.out (Quotient.mk (pathSetoid X) y)
  have hb : ∀ y, Joined (b y) y := fun y => Quotient.mk_out (s := pathSetoid X) y
  let p : ∀ y : X, Path (b y) y := fun y => (hb y).somePath
  let ψ' : X → A := fun y => φ.1 (ofPath (p y))
  have key : ∀ {a c : X} (γ : Path a c), φ.1 (ofPath γ) = ψ' c - ψ' a := by
    intro a c γ
    have hbc : b a = b c :=
      congrArg Quotient.out (Quotient.sound (s := pathSetoid X) ⟨γ⟩)
    have h0 := h (b a) (((p a).trans γ).trans ((p c).symm.cast rfl hbc))
    rw [map_ofPath_trans φ.2, map_ofPath_trans φ.2, ofPath_cast, map_ofPath_symm φ.2] at h0
    rw [eq_sub_iff_add_eq, ← sub_eq_zero, ← h0]
    abel
  refine ⟨fun v => ψ' (toMap v default), fun e => ?_⟩
  obtain ⟨a, c, γ, rfl⟩ : ∃ (a c : X) (γ : Path a c), ofPath γ = e :=
    ⟨_, _, edgePath e, ofPath_edgePath e⟩
  rw [δ_zero_ofPath, δ_one_ofPath, key]
  simp [vertexAt]

end SingularCochain

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] (X : Type u) [TopologicalSpace X]
  (A : Type v) [AddCommGroup A] [Module R A]

/-- **The Kronecker pairing is injective in degree one.**  A class of `H¹(X; A)` whose pairing
with every class of `H₁(X; R)` vanishes is zero: a cocycle representing it vanishes on all loops,
so it is a coboundary. -/
theorem singularCohomologyB.kronecker_one_injective :
    Function.Injective (singularCohomologyB.kronecker R X A 1) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  have hφ : (φ : singularCochain X A 1) ∈ SingularCochain.oneCocycles X A :=
    (SingularCochain.mem_oneCocyclesSubmodule R).1 ((singularCocycles_one_eq R X A).le φ.2)
  have hloop : ∀ (x : X) (γ : Path x x),
      (φ : singularCochain X A 1) (SingularSimplex.ofPath γ) = 0 := by
    intro x γ
    obtain ⟨z, -, hz⟩ := singularCohomologyB.kronecker_mk_ofPath R φ γ
    rw [← hz]
    exact LinearMap.congr_fun ha _
  have hcob := SingularCochain.mem_oneCoboundaries_of_forall_ofPath_eq_zero ⟨_, hφ⟩ hloop
  exact (Submodule.Quotient.mk_eq_zero _).2 ((singularCoboundaries_one_eq R X A).ge
    ((SingularCochain.mem_oneCoboundariesSubmodule R).2 hcob))

end AlgebraicTopology
