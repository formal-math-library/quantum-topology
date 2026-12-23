import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Ring.Periodic

/-!
# Parallel transport of a representation of the fundamental group

A homomorphism out of the fundamental group of a path connected space gives a value to every
homotopy class of paths, multiplicative for concatenation, once a path from the base point to each
point is chosen. A map from a simply connected space then has a transport between any two
parameters. The value at the transport once round a closed curve of a function that is invariant
under conjugation and inversion, such as the trace on `SL₂`, is unchanged by a shift or reversal of
the parameter and by free homotopy.
-/

noncomputable section

open scoped MatrixGroups unitInterval
open CategoryTheory

namespace Port.Skein

variable {M : Type*} [TopologicalSpace M] [PathConnectedSpace M] {x₀ : M}
  {G : Type*} [Group G] (ρ : FundamentalGroup M x₀ →* G) {a b c : M}

/-- The loop at the base point made of a path between chosen connecting paths. -/
def basedLoop (p : Path.Homotopic.Quotient a b) : FundamentalGroup M x₀ :=
  FundamentalGroup.fromPath
    (((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ a)).trans p).trans
      (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ b)).symm)

/-- The value of a homomorphism on a class of paths, multiplicative for concatenation. -/
def pathValue (p : Path.Homotopic.Quotient a b) : G := (ρ (basedLoop p))⁻¹

lemma pathValue_trans (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c) :
    pathValue ρ (p.trans q) = pathValue ρ p * pathValue ρ q := by
  rw [pathValue, pathValue, pathValue, ← mul_inv_rev, ← map_mul]
  congr 2
  simp only [basedLoop, FundamentalGroup.mul_def, Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.symm _)
      (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ b)),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

lemma pathValue_congr {a' b' : M} (p : Path a b) (q : Path a' b') (h : ∀ t, p t = q t) :
    pathValue ρ (.mk p) = pathValue ρ (.mk q) := by
  obtain rfl : a = a' := by simpa using h 0
  obtain rfl : b = b' := by simpa using h 1
  rw [Path.ext (funext h)]

variable {X Y : Type*} [TopologicalSpace X] [SimplyConnectedSpace X] [TopologicalSpace Y]
  [SimplyConnectedSpace Y]

/-- The value of a homomorphism on the image under `f` of any path from `p` to `q`. -/
def transport (f : C(X, M)) (p q : X) : G :=
  pathValue ρ ((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath p q)).map f)

variable {ρ}

lemma transport_eq (f : C(X, M)) {p q : X} (γ : Path p q) :
    transport ρ f p q = pathValue ρ (.mk (γ.map f.continuous)) := by
  rw [transport, ← Path.Homotopic.Quotient.mk_map, Path.Homotopic.Quotient.eq.2
    ((SimplyConnectedSpace.paths_homotopic (PathConnectedSpace.somePath p q) γ).map f)]

@[simp]
lemma transport_mul (f : C(X, M)) (p q r : X) :
    transport ρ f p q * transport ρ f q r = transport ρ f p r := by
  rw [transport, transport, ← pathValue_trans, transport_eq f
    ((PathConnectedSpace.somePath p q).trans (PathConnectedSpace.somePath q r)),
    Path.map_trans, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_trans]

@[simp]
lemma transport_self (f : C(X, M)) (p : X) : transport ρ f p p = 1 :=
  mul_eq_right.1 (transport_mul f p p p)

lemma transport_inv (f : C(X, M)) (p q : X) : (transport ρ f p q)⁻¹ = transport ρ f q p :=
  inv_eq_of_mul_eq_one_right (by simp)

lemma transport_comp (f : C(X, M)) (g : C(Y, X)) (p q : Y) :
    transport ρ (f.comp g) p q = transport ρ f (g p) (g q) := by
  rw [transport_eq f ((PathConnectedSpace.somePath p q).map g.continuous), transport_eq]
  exact pathValue_congr ρ _ _ fun _ => rfl

/-- A function on a group that is invariant under conjugation and inversion, as the value at a
closed curve, which has no base point and no direction, must be. -/
structure IsLoopInvariant {V : Type*} (τ : G → V) : Prop where
  mul_comm : ∀ a b, τ (a * b) = τ (b * a)
  inv : ∀ a, τ a⁻¹ = τ a

variable {V : Type*} {τ : G → V}

lemma IsLoopInvariant.conj (hτ : IsLoopInvariant τ) (a b : G) : τ (a⁻¹ * b * a) = τ b := by
  rw [hτ.mul_comm, mul_inv_cancel_left]

lemma IsLoopInvariant.comp (hτ : IsLoopInvariant τ) {W : Type*} (f : V → W) :
    IsLoopInvariant (f ∘ τ) :=
  ⟨fun a b => congrArg f (hτ.mul_comm a b), fun a => congrArg f (hτ.inv a)⟩

variable (ρ τ) in
/-- The value of a function at the transport once round a curve of period one. -/
def loopValue (c : C(ℝ, M)) : V := τ (transport ρ c 0 1)

section Trace

variable {R : Type*} [CommRing R]

/-- The trace of a matrix of determinant one. -/
def slTrace (A : SL(2, R)) : R := Matrix.trace (A : Matrix (Fin 2) (Fin 2) R)

end Trace

end Port.Skein
