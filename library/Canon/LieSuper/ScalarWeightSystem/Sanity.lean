import Canon.LieSuper.ScalarWeightSystem
import Canon.LieSuper.ClosedWeightSystem.Sanity
import Canon.LieSuper.ClosedUniversalWeightSystem.Sanity
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Canon.Lemmas.LieSuper.EnvelopingInduction
import Canon.Lemmas.LieSuper.CharacterTripod

/-!
# Tests of the weight systems coming from Lie superalgebras

Irreducible families of matrices on a super vector space: every family on a line, the multiples
of the odd matrix that exchanges the two basis vectors of the super plane, and the adjoint
representation of the rotation algebra are irreducible; the zero map on a plane and every family
on the zero space are not.

Scalar weight systems: a representation has at most one; it takes the value `1` on the Wilson
loop without chords, and on two chords side by side the square of its value on one chord. The
universal weight system behind it is a homomorphism of algebras from the closed diagrams, with
the connected sum, to `U(g)` with values in the centre, and the scalar weight system is a
homomorphism of algebras to the ground field: on a connected sum it takes the product of the
values. Over an algebraically closed field every irreducible representation of a metrized Lie superalgebra has
one, by Schur's lemma for super vector spaces. For the rotation algebra with the dot product in
its adjoint representation the values on one chord and on the tripod are `-2` and `2`; for the
abelian Lie algebra of dimension one on which `x` acts as `x * c` the value on one chord is
`c ^ 2`. In a representation of dimension one the value on the tripod is `0`. For `gl(1|1)`,
whose odd part is not zero, with the form `sTr(xy)` in its defining representation the values on
one chord, on two crossing chords and on the tripod are `0`, `1` and `-1`. On a purely even
space irreducibility is the usual one.

The space of the weight systems coming from Lie superalgebras: its elements are the linear
combinations of finitely many scalar weight systems. It contains the weight system of the cross
product and, over the complex numbers, the weight system of every irreducible representation of a
metrized Lie superalgebra; a combination of two scalar weight systems with the value `2` on the
loop without chords is in it and is not a scalar weight system, and one of its elements takes the
value `2` on the tripod, which the representations of dimension one do not give. That some linear
form on the closed diagrams is not in this space is a theorem of Vogel, and no such form is given
here.
-/

namespace LieSuperalgebraB

namespace ScalarWeightSystemSanity

open Jacobi LieSuper Witness Matrix
open ClosedWeightSystemSanity (rotationAdMatrix rotationAdMatrix_apply rotationAdMatrix_basisFun)

section Irreducible

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {κ : Type*} [Fintype κ]

/-- Example. Every family of matrices on a space of dimension one is irreducible. -/
theorem isIrreducible_of_unique [Unique κ] (ε : κ → ZMod 2) (ρ : L →ₗ[K] Matrix κ κ K) :
    IsIrreducible ε ρ := by
  refine ⟨⟨default⟩, fun W _ _ => ?_⟩
  by_cases hW : W = ⊥
  · exact Or.inl hW
  · right
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W).mp hW
    have hd : v default ≠ 0 := fun h =>
      hv0 (funext fun a => by rw [Unique.eq_default a, h]; rfl)
    refine eq_top_iff.mpr fun u _ => ?_
    have hu : u = (u default / v default) • v := by
      funext a
      rw [Unique.eq_default a, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hd]
    rw [hu]
    exact W.smul_mem _ hv

/-- Property. On a purely even space, as for the representations of an ordinary Lie algebra,
this is the usual irreducibility: the space is not zero and no subspace but zero and the whole
space is invariant under all the matrices, in the sense of `Module.End.invtSubmodule`. Every
subspace is graded there. -/
theorem isIrreducible_zero_iff [DecidableEq κ] (ρ : L →ₗ[K] Matrix κ κ K) :
    IsIrreducible (fun _ => 0) ρ ↔ Nonempty κ ∧ ∀ W : Submodule K (κ → K),
      (∀ x : L, W ∈ Module.End.invtSubmodule (Matrix.toLin' (ρ x))) → W = ⊥ ∨ W = ⊤ := by
  have key : ∀ W : Submodule K (κ → K),
      (∀ x : L, W ∈ Module.End.invtSubmodule (Matrix.toLin' (ρ x))) ↔
        ∀ (x : L), ∀ v ∈ W, (ρ x).mulVec v ∈ W := fun W => by
    refine forall_congr' fun x => ?_
    rw [Module.End.mem_invtSubmodule]
    exact ⟨fun h v hv => by simpa using h hv, fun h v hv => by simpa using h v hv⟩
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨hne, fun W hW => h W (fun i v hv => ?_) ((key W).mp hW)⟩
    by_cases hi : (0 : ZMod 2) = i
    · simpa [hi] using hv
    · simp only [hi, if_false]
      exact W.zero_mem
  · rintro ⟨hne, h⟩
    exact ⟨hne, fun W _ hW => h W ((key W).mpr hW)⟩

/-- Non-example. On the zero space no family of matrices is irreducible. -/
theorem not_isIrreducible_of_isEmpty [IsEmpty κ] (ε : κ → ZMod 2) (ρ : L →ₗ[K] Matrix κ κ K) :
    ¬ IsIrreducible ε ρ :=
  fun h => h.1.elim isEmptyElim

/-- Non-example. The zero map from the rational numbers to the matrices of size zero is not
irreducible: the zero space is not an irreducible representation. -/
theorem not_isIrreducible_fin_zero :
    ¬ IsIrreducible (Fin.elim0 : Fin 0 → ZMod 2) (0 : ℚ →ₗ[ℚ] Matrix (Fin 0) (Fin 0) ℚ) :=
  not_isIrreducible_of_isEmpty _ _

/-- Non-example. The zero map to the matrices of size two is not irreducible, whatever the
degrees of the two basis vectors: the vectors with second coordinate zero form a graded subspace
that the zero matrix maps into itself. -/
theorem not_isIrreducible_zero (ε : Fin 2 → ZMod 2) :
    ¬ IsIrreducible ε (0 : L →ₗ[K] Matrix (Fin 2) (Fin 2) K) := by
  intro h
  have h2 := h.2 (LinearMap.ker (LinearMap.proj (R := K) (φ := fun _ : Fin 2 => K) 1))
    (fun i v hv => by
      rw [LinearMap.mem_ker, LinearMap.proj_apply] at hv ⊢
      simp only [hv, ite_self])
    (fun x v _ => by
      rw [LinearMap.zero_apply, Matrix.zero_mulVec]
      exact Submodule.zero_mem _)
  rcases h2 with h2 | h2
  · have h3 : (![1, 0] : Fin 2 → K) ∈
        LinearMap.ker (LinearMap.proj (R := K) (φ := fun _ : Fin 2 => K) 1) := by
      rw [LinearMap.mem_ker, LinearMap.proj_apply]
      rfl
    rw [h2, Submodule.mem_bot] at h3
    exact one_ne_zero (congrFun h3 0)
  · have h3 : (![0, 1] : Fin 2 → K) ∈
        LinearMap.ker (LinearMap.proj (R := K) (φ := fun _ : Fin 2 => K) 1) := by
      rw [h2]
      exact Submodule.mem_top
    rw [LinearMap.mem_ker, LinearMap.proj_apply] at h3
    exact one_ne_zero h3

/-- Example. On the super plane with one even and one odd basis vector, the multiples of the odd
matrix that exchanges the two basis vectors are irreducible: a graded subspace that is not zero
contains one of the basis vectors, and with it the other one. -/
theorem isIrreducible_swap :
    IsIrreducible ![0, 1]
      (LinearMap.toSpanSingleton ℚ (Matrix (Fin 2) (Fin 2) ℚ) !![0, 1; 1, 0]) := by
  refine ⟨⟨0⟩, fun W hgr hst => ?_⟩
  by_cases hW : W = ⊥
  · exact Or.inl hW
  right
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W).mp hW
  have h0 : (![v 0, 0] : Fin 2 → ℚ) ∈ W := by
    have h := hgr 0 v hv
    have e : (fun a => if (![0, 1] : Fin 2 → ZMod 2) a = 0 then v a else 0) = ![v 0, 0] := by
      funext a
      fin_cases a <;> simp
    rwa [e] at h
  have h1 : (![0, v 1] : Fin 2 → ℚ) ∈ W := by
    have h := hgr 1 v hv
    have e : (fun a => if (![0, 1] : Fin 2 → ZMod 2) a = 1 then v a else 0) = ![0, v 1] := by
      funext a
      fin_cases a <;> simp
    rwa [e] at h
  have hsw : ∀ u : Fin 2 → ℚ, u ∈ W → ![u 1, u 0] ∈ W := fun u hu => by
    have h := hst 1 u hu
    have e : (LinearMap.toSpanSingleton ℚ (Matrix (Fin 2) (Fin 2) ℚ) !![0, 1; 1, 0] 1).mulVec u =
        ![u 1, u 0] := by
      funext a
      fin_cases a <;> simp [LinearMap.toSpanSingleton_apply, Matrix.mulVec, dotProduct]
    rwa [e] at h
  have key : (![1, 0] : Fin 2 → ℚ) ∈ W ∧ (![0, 1] : Fin 2 → ℚ) ∈ W := by
    by_cases hv0' : v 0 = 0
    · have hv1 : v 1 ≠ 0 := fun h => hv0 (by funext a; fin_cases a <;> simp [hv0', h])
      have e1 : (![0, 1] : Fin 2 → ℚ) ∈ W := by
        have h := W.smul_mem (v 1)⁻¹ h1
        have e : (v 1)⁻¹ • (![0, v 1] : Fin 2 → ℚ) = ![0, 1] := by
          funext a
          fin_cases a <;> simp [hv1]
        rwa [e] at h
      exact ⟨by simpa using hsw _ e1, e1⟩
    · have e0 : (![1, 0] : Fin 2 → ℚ) ∈ W := by
        have h := W.smul_mem (v 0)⁻¹ h0
        have e : (v 0)⁻¹ • (![v 0, 0] : Fin 2 → ℚ) = ![1, 0] := by
          funext a
          fin_cases a <;> simp [hv0']
        rwa [e] at h
      exact ⟨e0, by simpa using hsw _ e0⟩
  refine eq_top_iff.mpr fun u _ => ?_
  have hu : u = u 0 • (![1, 0] : Fin 2 → ℚ) + u 1 • (![0, 1] : Fin 2 → ℚ) := by
    funext a
    fin_cases a <;> simp
  rw [hu]
  exact W.add_mem (W.smul_mem _ key.1) (W.smul_mem _ key.2)

/-- Property. The grading matters: the line spanned by the sum of the two basis vectors of the
super plane is mapped into itself by the multiples of the matrix that exchanges them, and it is
neither zero nor the whole plane; it is not graded. -/
theorem exists_stable_line_swap :
    ∃ W : Submodule ℚ (Fin 2 → ℚ),
      (∀ (x : ℚ), ∀ v ∈ W,
        (LinearMap.toSpanSingleton ℚ (Matrix (Fin 2) (Fin 2) ℚ) !![0, 1; 1, 0] x).mulVec v ∈ W) ∧
      W ≠ ⊥ ∧ W ≠ ⊤ := by
  refine ⟨Submodule.span ℚ {![1, 1]}, fun x v hv => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    refine Submodule.mem_span_singleton.mpr ⟨x * c, ?_⟩
    funext a
    fin_cases a <;> simp [LinearMap.toSpanSingleton_apply, Matrix.mulVec, dotProduct]
  · have h1 : (![1, 1] : Fin 2 → ℚ) ∈ Submodule.span ℚ {(![1, 1] : Fin 2 → ℚ)} :=
      Submodule.mem_span_singleton_self _
    rw [h, Submodule.mem_bot] at h1
    exact one_ne_zero (congrFun h1 0)
  · have h1 : (![1, 0] : Fin 2 → ℚ) ∈ Submodule.span ℚ {(![1, 1] : Fin 2 → ℚ)} := by
      rw [h]
      exact Submodule.mem_top
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h1
    have hc0 := congrFun hc 0
    have hc1 := congrFun hc 1
    simp at hc0 hc1
    rw [hc0] at hc1
    exact one_ne_zero hc1

/-- Example. The adjoint representation of the rotation algebra, in which a vector acts by the
cross product with it, is irreducible: a subspace mapped into itself contains with a vector `v`
the vectors `v j • e j`, since `e j × (e j × v) = v j • e j - v`, so it contains a basis vector
if it is not zero, and then the two others, which are cross products with the first. -/
theorem isIrreducible_rotationAdMatrix :
    IsIrreducible (fun _ : Fin 3 => (0 : ZMod 2)) rotationAdMatrix := by
  refine ⟨⟨0⟩, fun W _ hst => ?_⟩
  by_cases hW : W = ⊥
  · exact Or.inl hW
  right
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W).mp hW
  have hcross : ∀ x u : Fin 3 → ℚ, u ∈ W → crossProduct x u ∈ W := fun x u hu => by
    have h := hst x u hu
    rwa [rotationAdMatrix_apply, LinearMap.toMatrix'_mulVec] at h
  have hcomp : ∀ j : Fin 3, v j • (Pi.single j 1 : Fin 3 → ℚ) ∈ W := fun j => by
    have h := W.add_mem hv (hcross (Pi.single j 1) _ (hcross (Pi.single j 1) v hv))
    have e : v + crossProduct (Pi.single j 1) (crossProduct (Pi.single j 1) v) =
        v j • (Pi.single j 1 : Fin 3 → ℚ) := by
      funext a
      fin_cases j <;> fin_cases a <;> simp [cross_apply]
    rwa [e] at h
  have c0 : crossProduct (Pi.single 1 1 : Fin 3 → ℚ) (Pi.single 2 1) = Pi.single 0 1 := by
    funext a
    fin_cases a <;> simp [cross_apply]
  have c1 : crossProduct (Pi.single 2 1 : Fin 3 → ℚ) (Pi.single 0 1) = Pi.single 1 1 := by
    funext a
    fin_cases a <;> simp [cross_apply]
  have c2 : crossProduct (Pi.single 0 1 : Fin 3 → ℚ) (Pi.single 1 1) = Pi.single 2 1 := by
    funext a
    fin_cases a <;> simp [cross_apply]
  have hex : (Pi.single 0 1 : Fin 3 → ℚ) ∈ W ∨ (Pi.single 1 1 : Fin 3 → ℚ) ∈ W ∨
      (Pi.single 2 1 : Fin 3 → ℚ) ∈ W := by
    by_contra hne
    obtain ⟨n0, n1, n2⟩ := not_or.mp hne |>.imp id not_or.mp
    refine hv0 (funext fun j => ?_)
    by_contra hj
    have h := W.smul_mem (v j)⁻¹ (hcomp j)
    rw [smul_smul, inv_mul_cancel₀ hj, one_smul] at h
    fin_cases j
    · exact n0 h
    · exact n1 h
    · exact n2 h
  have h0 : (Pi.single 0 1 : Fin 3 → ℚ) ∈ W := by
    rcases hex with h | h | h
    · exact h
    · have h2 := hcross (Pi.single 0 1) _ h
      rw [c2] at h2
      have h3 := hcross (Pi.single 1 1) _ h2
      rwa [c0] at h3
    · have h1 := hcross (Pi.single 2 1) _ (hcross (Pi.single 1 1) _ h)
      rw [c0, c1] at h1
      have h3 := hcross (Pi.single 1 1) _ h
      rwa [c0] at h3
  have h1 : (Pi.single 1 1 : Fin 3 → ℚ) ∈ W := by
    have h := hcross (Pi.single 2 1) _ h0
    rwa [c1] at h
  have h2 : (Pi.single 2 1 : Fin 3 → ℚ) ∈ W := by
    have h := hcross (Pi.single 0 1) _ h1
    rwa [c2] at h
  have hall : ∀ k : Fin 3, (Pi.single k 1 : Fin 3 → ℚ) ∈ W := by
    intro k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
  refine eq_top_iff.mpr fun u _ => ?_
  have hu : u = ∑ k, u k • (Pi.single k 1 : Fin 3 → ℚ) := by
    funext a
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hu]
  exact W.sum_mem fun k _ => W.smul_mem _ (hall k)

end Irreducible

section Scalar

variable {K : Type*} [Field K] [CharZero K] {L : Type*} [AddCommGroup L] [Module K L]
  [FiniteDimensional K L] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} {ε : κ → ZMod 2}
  {ρ : L →ₗ[K] Matrix κ κ K}

/-- Property. The requirement determines the scalar weight system: two linear forms that are
scalar weight systems of the same metrized Lie superalgebra with the same representation are
equal. -/
theorem IsScalarWeightSystem.unique {w w' : ClosedSpace K →ₗ[K] K}
    (h : g.IsScalarWeightSystem B ε ρ w) (h' : g.IsScalarWeightSystem B ε ρ w') : w = w' := by
  obtain ⟨-, ⟨⟨a⟩, -⟩, hρ, hw⟩ := h
  obtain ⟨-, -, _, hw'⟩ := h'
  refine TangleSpace.hom_ext fun D => ?_
  have h1 := congrFun (congrFun ((hw D).symm.trans (hw' D)) a) a
  simpa using h1

/-- Value. A scalar weight system takes the value `1` on the Wilson loop without chords, the
unit of the algebra of closed diagrams. -/
theorem IsScalarWeightSystem.apply_empty {w : ClosedSpace K →ₗ[K] K}
    (h : g.IsScalarWeightSystem B ε ρ w) :
    w (TangleSpace.of K _ (TangleDiagram.empty Unit)) = 1 := by
  obtain ⟨hB, ⟨⟨a⟩, -⟩, hρ, hw⟩ := h
  have h1 := hw (TangleDiagram.empty Unit)
  rw [ClosedUniversalWeightSystemSanity.closedUniversalWeightSystem_empty hB, map_one] at h1
  have h2 := congrFun (congrFun h1 a) a
  simpa using h2.symm

/-- Value. A scalar weight system is multiplicative on the product of the chord with itself: on
the Wilson loop with two chords side by side it takes the square of its value on the loop with
one chord, as the universal weight system takes there the square of the Casimir element. -/
theorem IsScalarWeightSystem.apply_parallelChords {w : ClosedSpace K →ₗ[K] K}
    (h : g.IsScalarWeightSystem B ε ρ w) :
    w (TangleSpace.of K _ SmallDiagram.parallelChords) =
      w (TangleSpace.of K _ SmallDiagram.strut) ^ 2 := by
  obtain ⟨-, ⟨⟨a⟩, -⟩, hρ, hw⟩ := h
  have h1 := hw SmallDiagram.parallelChords
  rw [ClosedUniversalWeightSystemSanity.closedUniversalWeightSystem_parallelChords_eq_mul,
    map_mul, hw SmallDiagram.strut] at h1
  have h2 := congrFun (congrFun h1 a) a
  simp only [smul_mul_smul_comm, mul_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
    at h2
  rw [pow_two]
  exact h2.symm

/-- The universal weight system of a metrized Lie superalgebra is a homomorphism of algebras on
the closed diagrams: there is a homomorphism of algebras from the algebra of closed diagrams,
whose product is the connected sum, to `U(g)` that takes the class of every diagram to the value
of the universal weight system. -/
theorem exists_algHom_closedUniversalWeightSystem (hB : g.IsMetrized B) :
    ∃ W : ClosedSpace K →ₐ[K] UniversalEnveloping g, ∀ D : TangleDiagram Unit,
      W (TangleSpace.of K _ D) = g.closedUniversalWeightSystem B (TangleSpace.of _ _ D) := by
  let W := g.closedUniversalWeightSystem B
  have hW : ∀ D : TangleDiagram Unit, W (TangleSpace.of K _ D) =
      g.closedUniversalWeightSystem B (TangleSpace.of K _ D) := fun _ => rfl
  obtain ⟨Φ, hΦ, -⟩ := WeightSystemSanity.exists_algHom_universalWeightSystem g hB
  have hW' : ∀ a, W (ofChordSpace K a) = Φ a := fun a =>
    LinearMap.congr_fun (f := W ∘ₗ ofChordSpace K) (g := Φ.toLinearMap)
      (ChordDiagram.Space.hom_ext fun C => by
        rw [LinearMap.comp_apply, ofChordSpace_of, hW,
          ClosedUniversalWeightSystemSanity.closedUniversalWeightSystem_ofChordDiagram hB,
          AlgHom.toLinearMap_apply, hΦ]) a
  have hsurj : Function.Surjective (ofChordSpace K) := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← span_range_ofChordDiagram K, Submodule.span_le]
    rintro _ ⟨C, rfl⟩
    exact ⟨ChordDiagram.Space.of K C, ofChordSpace_of K C⟩
  refine ⟨AlgHom.ofLinearMap W ?_ fun x y => ?_, hW⟩
  · rw [ClosedSpace.one_def, hW,
      ClosedUniversalWeightSystemSanity.closedUniversalWeightSystem_empty hB]
  · obtain ⟨a, rfl⟩ := hsurj x
    obtain ⟨b, rfl⟩ := hsurj y
    rw [← ofChordSpace_mul, hW', hW', hW', map_mul]

/-- Property. **The universal weight system behind a scalar weight system**, as the source
describes it: it is a homomorphism of algebras `W` from the algebra of closed diagrams, whose
product is the connected sum, to `U(g)`; it takes its values in the centre of `U(g)`; and in the
representation `W x` acts as the multiple of the identity by `w x`, for every `x`. -/
theorem IsScalarWeightSystem.exists_algHom_center {w : ClosedSpace K →ₗ[K] K}
    (h : g.IsScalarWeightSystem B ε ρ w) :
    ∃ (W : ClosedSpace K →ₐ[K] UniversalEnveloping g) (hρ : g.IsRepresentation ε ρ),
      (∀ D : TangleDiagram Unit,
        W (TangleSpace.of K _ D) = g.closedUniversalWeightSystem B (TangleSpace.of _ _ D)) ∧
      (∀ x, W x ∈ Subalgebra.center K (UniversalEnveloping g)) ∧
      ∀ x, hρ.envelopingMap (W x) = w x • (1 : Matrix κ κ K) := by
  obtain ⟨hB, -, hρ, hw⟩ := h
  obtain ⟨W, hW⟩ := exists_algHom_closedUniversalWeightSystem hB
  refine ⟨W, hρ, hW, fun x => ?_, fun x => ?_⟩
  · have hle : (⊤ : Submodule K (ClosedSpace K)) ≤
        (Subalgebra.toSubmodule (Subalgebra.center K (UniversalEnveloping g))).comap
          W.toLinearMap := by
      rw [← TangleSpace.span_range_of, Submodule.span_le]
      rintro _ ⟨D, rfl⟩
      change W _ ∈ Subalgebra.center K (UniversalEnveloping g)
      rw [hW]
      exact Subalgebra.mem_center_iff.mpr fun u =>
        (ClosedUniversalWeightSystemSanity.closedUniversalWeightSystem_mul_comm D u).symm
    exact hle Submodule.mem_top
  · exact LinearMap.congr_fun (f := hρ.envelopingMap.toLinearMap ∘ₗ W.toLinearMap)
      (g := (LinearMap.toSpanSingleton K (Matrix κ κ K) 1) ∘ₗ w)
      (TangleSpace.hom_ext fun D => by
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hW, hw D,
          LinearMap.toSpanSingleton_apply]) x

/-- Property. **A scalar weight system is a homomorphism of algebras** from the algebra of closed
diagrams, whose product is the connected sum, to the ground field: it takes the unit to `1` and
products to products. -/
theorem IsScalarWeightSystem.exists_algHom {w : ClosedSpace K →ₗ[K] K}
    (h : g.IsScalarWeightSystem B ε ρ w) : ∃ φ : ClosedSpace K →ₐ[K] K, φ.toLinearMap = w := by
  obtain ⟨W, hρ, -, -, hs⟩ := IsScalarWeightSystem.exists_algHom_center h
  have ha : Nonempty κ := h.2.1.1
  obtain ⟨a⟩ := ha
  refine ⟨AlgHom.ofLinearMap w (IsScalarWeightSystem.apply_empty h) fun x y => ?_, rfl⟩
  have h1 := hs (x * y)
  rw [map_mul, map_mul, hs x, hs y] at h1
  have h2 := congrFun (congrFun h1 a) a
  simp only [smul_mul_smul_comm, mul_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
    at h2
  exact h2.symm

/-- Value. On the connected sum of two closed diagrams a scalar weight system takes the product
of its values on the two diagrams. -/
theorem IsScalarWeightSystem.apply_unionAt {w : ClosedSpace K →ₗ[K] K}
    (h : g.IsScalarWeightSystem B ε ρ w) (D E : TangleDiagram Unit) :
    w (TangleSpace.of K _ (TangleDiagram.unionAt () D E)) =
      w (TangleSpace.of K _ D) * w (TangleSpace.of K _ E) := by
  obtain ⟨φ, rfl⟩ := IsScalarWeightSystem.exists_algHom h
  rw [← ClosedSpace.of_mul_of]
  exact map_mul φ _ _

/-- Value. A scalar weight system of a representation on a super vector space of dimension one
vanishes on the tripod with its three legs on the Wilson loop: the odd elements act by zero and
the matrices of size one commute. -/
theorem IsScalarWeightSystem.apply_tripod_of_unique [Unique κ] {w : ClosedSpace K →ₗ[K] K}
    (h : g.IsScalarWeightSystem B ε ρ w) :
    w (TangleSpace.of K _ SmallDiagram.tripod) = 0 := by
  obtain ⟨-, -, hρ, hw⟩ := h
  have h1 := hw SmallDiagram.tripod
  rw [envelopingMap_closedUniversalWeightSystem_tripod_of_unique hρ] at h1
  have h2 := congrFun (congrFun h1 default) default
  simpa using h2.symm

/-- Property. The zero form is not a scalar weight system. -/
theorem not_isScalarWeightSystem_zero : ¬ g.IsScalarWeightSystem B ε ρ 0 := fun h => by
  have h1 := IsScalarWeightSystem.apply_empty h
  rw [LinearMap.zero_apply] at h1
  exact zero_ne_one h1

/-- Link. The weight system of an irreducible representation, with the supertrace, is the
superdimension of the representation times its scalar weight system. -/
theorem IsScalarWeightSystem.weightSystem_eq {w : ClosedSpace K →ₗ[K] K}
    (h : g.IsScalarWeightSystem B ε ρ w) :
    g.weightSystem K B ε ρ = Matrix.supertrace ε (1 : Matrix κ κ K) • w := by
  obtain ⟨-, -, hρ, hw⟩ := h
  refine TangleSpace.hom_ext fun D => ?_
  rw [ClosedWeightSystemSanity.weightSystem_of_eq_supertrace K hρ D, hw D, map_smul,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]

/-- Example. For a representation on an even space of dimension one, the weight system of the
representation is its scalar weight system: a matrix of size one is its entry times the
identity. -/
theorem isScalarWeightSystem_of_unique [Unique κ] (hB : g.IsMetrized B)
    (hρ : g.IsRepresentation (fun _ : κ => (0 : ZMod 2)) ρ) :
    g.IsScalarWeightSystem B (fun _ => 0) ρ (g.weightSystem K B (fun _ => 0) ρ) := by
  refine ⟨hB, isIrreducible_of_unique _ _, hρ, fun D => ?_⟩
  rw [ClosedWeightSystemSanity.weightSystem_of_eq_supertrace K hρ D]
  ext a b
  rw [Unique.eq_default a, Unique.eq_default b]
  simp [Matrix.supertrace]

omit [CharZero K] [FiniteDimensional K L] in
/-- The homomorphism of algebras `U(ρ)` of a representation respects the degrees: it sends the
elements of degree `i` of `U(g)` to matrices of degree `i`. -/
theorem envelopingMap_mem_parityPart (hρ : g.IsRepresentation ε ρ) {i : ZMod 2}
    {u : UniversalEnveloping g} (hu : u ∈ UniversalEnveloping.part g i) :
    hρ.envelopingMap u ∈ Matrix.parityPart ε i := by
  refine UniversalEnveloping.part_induction_left
    (P := fun i u => hρ.envelopingMap u ∈ Matrix.parityPart ε i) ?_ ?_ ?_ ?_ ?_ hu
  · rw [map_one]
    exact Matrix.one_mem_parityPart ε
  · intro i
    rw [map_zero]
    exact Submodule.zero_mem _
  · intro i a b ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  · intro i r a ha
    rw [map_smul]
    exact Submodule.smul_mem _ r ha
  · intro i j x u hx _ hPu
    rw [map_mul, ClosedWeightSystemSanity.envelopingMap_ι]
    exact Matrix.mul_mem_parityPart ε j i _ _ (hρ.1 j x hx) hPu

omit [CharZero K] [FiniteDimensional K L] in
/-- Schur's lemma for a super vector space: over an algebraically closed field, an even matrix
that commutes with the matrices of an irreducible family is a multiple of the identity. An
eigenspace of the matrix is a graded subspace that the family maps into itself. -/
theorem exists_eq_smul_one_of_isIrreducible [IsAlgClosed K] (hirr : IsIrreducible ε ρ)
    {T : Matrix κ κ K} (hT : T ∈ Matrix.parityPart ε 0) (hc : ∀ x, T * ρ x = ρ x * T) :
    ∃ c : K, T = c • 1 := by
  have : Nonempty κ := hirr.1
  obtain ⟨c, hc'⟩ := Module.End.exists_eigenvalue (Matrix.toLin' T)
  refine ⟨c, ?_⟩
  have hmem : ∀ v : κ → K, v ∈ Module.End.eigenspace (Matrix.toLin' T) c ↔ T.mulVec v = c • v :=
    fun v => by rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
  have hgr : ∀ (i : ZMod 2), ∀ v ∈ Module.End.eigenspace (Matrix.toLin' T) c,
      (fun a => if ε a = i then v a else 0) ∈ Module.End.eigenspace (Matrix.toLin' T) c := by
    intro i v hv
    rw [hmem] at hv ⊢
    funext a
    have ha := congrFun hv a
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at ha ⊢
    by_cases hai : ε a = i
    · rw [if_pos hai, ← ha]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hbi : ε b = i
      · rw [if_pos hbi]
      · rw [if_neg hbi, mul_zero, hT a b (fun h0 => hbi ?_), zero_mul]
        rw [← hai]
        have h2 : ε b + ε b = 0 := by
          rcases ZMod.two_eq_zero_or_one (ε b) with hb | hb <;> rw [hb] <;> decide
        calc ε b = ε b + (ε a + ε b) := by rw [h0, add_zero]
          _ = ε a + (ε b + ε b) := by ring
          _ = ε a := by rw [h2, add_zero]
    · rw [if_neg hai, mul_zero]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hbi : ε b = i
      · rw [if_pos hbi, hT a b (fun h0 => hai ?_), zero_mul]
        rw [← hbi]
        have h2 : ε b + ε b = 0 := by
          rcases ZMod.two_eq_zero_or_one (ε b) with hb | hb <;> rw [hb] <;> decide
        calc ε a = ε a + (ε b + ε b) := by rw [h2, add_zero]
          _ = (ε a + ε b) + ε b := by ring
          _ = ε b := by rw [h0, zero_add]
      · rw [if_neg hbi, mul_zero]
  have hst : ∀ (x : L), ∀ v ∈ Module.End.eigenspace (Matrix.toLin' T) c,
      (ρ x).mulVec v ∈ Module.End.eigenspace (Matrix.toLin' T) c := by
    intro x v hv
    rw [hmem] at hv ⊢
    rw [Matrix.mulVec_mulVec, hc x, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  rcases hirr.2 _ hgr hst with h | h
  · exact absurd h hc'
  · have h1 : ∀ v : κ → K, T.mulVec v = c • v := fun v => (hmem v).mp (h ▸ Submodule.mem_top)
    have h2 : Matrix.toLin' T = Matrix.toLin' (c • (1 : Matrix κ κ K)) := by
      refine LinearMap.ext fun v => ?_
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, h1, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact Matrix.toLin'.injective h2

/-- Property. **Over an algebraically closed field every irreducible representation of a
metrized Lie superalgebra has a scalar weight system**: the values of the universal weight
system are even and central in `U(g)`, so they act in the representation by even matrices that
commute with the representation, and by Schur's lemma these are multiples of the identity. -/
theorem exists_isScalarWeightSystem [IsAlgClosed K] (hB : g.IsMetrized B)
    (hρ : g.IsRepresentation ε ρ) (hirr : IsIrreducible ε ρ) :
    ∃ w : ClosedSpace K →ₗ[K] K, g.IsScalarWeightSystem B ε ρ w := by
  obtain ⟨a⟩ := hirr.1
  refine ⟨Matrix.entryLinearMap K K a a ∘ₗ hρ.envelopingMap.toLinearMap ∘ₗ
    g.closedUniversalWeightSystem B, hB, hirr, hρ,
    fun D => ?_⟩
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_isIrreducible hirr
    (envelopingMap_mem_parityPart hρ
      (ClosedUniversalWeightSystemSanity.closedUniversalWeightSystem_mem_part_zero
        (B := B) D))
    (fun x => by
      rw [← ClosedWeightSystemSanity.envelopingMap_ι hρ x, ← map_mul, ← map_mul,
        ClosedUniversalWeightSystemSanity.closedUniversalWeightSystem_mul_comm])
  rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hc]
  simp

end Scalar

section Rotation

/-- A matrix of size three that commutes with the matrices of the cross products with the three
basis vectors is a multiple of the identity. -/
theorem eq_smul_one_of_commute_rotationAdMatrix (M : Matrix (Fin 3) (Fin 3) ℚ)
    (h : ∀ x, M * rotationAdMatrix x = rotationAdMatrix x * M) : M = (M.trace / 3) • 1 := by
  have h0 := h (Pi.basisFun ℚ (Fin 3) 0)
  have h1 := h (Pi.basisFun ℚ (Fin 3) 1)
  rw [rotationAdMatrix_basisFun] at h0 h1
  have e : ∀ (a i j : Fin 3), (M * -so3Matrix ℚ a) i j = (-so3Matrix ℚ a * M) i j →
      ∑ k, M i k * epsilon ℚ a k j = ∑ k, epsilon ℚ a i k * M k j := by
    intro a i j hij
    simp only [Matrix.mul_apply, Matrix.neg_apply, so3Matrix, Matrix.of_apply, mul_neg, neg_mul,
      Finset.sum_neg_distrib, neg_inj] at hij
    exact hij
  have e0 := fun i j => e 0 i j (congrFun (congrFun h0 i) j)
  have e1 := fun i j => e 1 i j (congrFun (congrFun h1 i) j)
  have a01 := e0 0 2
  have a02 := e0 0 1
  have a10 := e0 2 0
  have a20 := e0 1 0
  have a11 := e0 1 2
  have a12 := e1 0 1
  have a21 := e1 1 0
  have a00 := e1 0 2
  simp [Fin.sum_univ_three, epsilon, epsilonInt] at a01 a02 a10 a20 a11 a12 a21 a00
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace, Fin.sum_univ_three] <;> linarith

/-- Example. The scalar weight system of the rotation algebra with the dot product in its adjoint
representation, which is irreducible of dimension three, is a third of the weight system of the
representation: the values of the universal weight system are central in `U(g)`, so they act by
matrices that commute with the cross products, and these are multiples of the identity. -/
theorem isScalarWeightSystem_rotation :
    rotation.IsScalarWeightSystem dotForm (fun _ => 0) rotationAdMatrix
      ((3 : ℚ)⁻¹ • rotation.weightSystem ℚ dotForm (fun _ => 0) rotationAdMatrix) := by
  refine ⟨MetrizedSanity.rotation_isMetrized_dotForm, isIrreducible_rotationAdMatrix,
    ClosedWeightSystemSanity.isRepresentation_rotationAdMatrix, fun D => ?_⟩
  have hc : ∀ x, ClosedWeightSystemSanity.isRepresentation_rotationAdMatrix.envelopingMap
      (rotation.closedUniversalWeightSystem dotForm (TangleSpace.of _ _ D)) * rotationAdMatrix x =
      rotationAdMatrix x * ClosedWeightSystemSanity.isRepresentation_rotationAdMatrix.envelopingMap
        (rotation.closedUniversalWeightSystem dotForm (TangleSpace.of _ _ D)) := fun x => by
    rw [← ClosedWeightSystemSanity.envelopingMap_ι
      ClosedWeightSystemSanity.isRepresentation_rotationAdMatrix x, ← map_mul, ← map_mul,
      ClosedUniversalWeightSystemSanity.closedUniversalWeightSystem_mul_comm]
  rw [eq_smul_one_of_commute_rotationAdMatrix _ hc, LinearMap.smul_apply,
    ClosedWeightSystemSanity.weightSystem_of_eq_supertrace ℚ
      ClosedWeightSystemSanity.isRepresentation_rotationAdMatrix D,
    ClosedWeightSystemSanity.supertrace_zero, smul_eq_mul, div_eq_inv_mul]

/-- Value. The scalar weight system of the rotation algebra in its adjoint representation takes
the value `-2` on the Wilson loop with one chord: the Casimir element acts as `-2`. -/
theorem isScalarWeightSystem_rotation_strut (w : ClosedSpace ℚ →ₗ[ℚ] ℚ)
    (h : rotation.IsScalarWeightSystem dotForm (fun _ => 0) rotationAdMatrix w) :
    w (TangleSpace.of ℚ _ SmallDiagram.strut) = -2 := by
  rw [IsScalarWeightSystem.unique h isScalarWeightSystem_rotation, LinearMap.smul_apply,
    ClosedWeightSystemSanity.weightSystem_rotation_strut]
  norm_num

/-- Value. The scalar weight system of the rotation algebra in its adjoint representation takes
the value `2` on the tripod with its three legs on the Wilson loop. -/
theorem isScalarWeightSystem_rotation_tripod (w : ClosedSpace ℚ →ₗ[ℚ] ℚ)
    (h : rotation.IsScalarWeightSystem dotForm (fun _ => 0) rotationAdMatrix w) :
    w (TangleSpace.of ℚ _ SmallDiagram.tripod) = 2 := by
  rw [IsScalarWeightSystem.unique h isScalarWeightSystem_rotation, LinearMap.smul_apply,
    ClosedWeightSystemSanity.weightSystem_rotation_tripod]
  norm_num

/-- Value. Every scalar weight system of the rotation algebra, for any form and any
representation, takes the value `1` on the Wilson loop without chords. -/
theorem isScalarWeightSystem_rotation_empty (B : LinearMap.BilinForm ℚ (Fin 3 → ℚ)) (r : ℕ)
    (ε : Fin r → ZMod 2) (ρ : (Fin 3 → ℚ) →ₗ[ℚ] Matrix (Fin r) (Fin r) ℚ)
    (w : ClosedSpace ℚ →ₗ[ℚ] ℚ) (h : rotation.IsScalarWeightSystem B ε ρ w) :
    w (TangleSpace.of ℚ _ (TangleDiagram.empty Unit)) = 1 :=
  IsScalarWeightSystem.apply_empty h

end Rotation

section Line

variable (K : Type*) [Field K]

/-- The abelian Lie algebra of dimension one over a field, as a purely even Lie superalgebra. -/
def line : LieSuperalgebraB K K :=
  ofBracket 0 (fun _ _ => by simp) (fun _ _ _ => by simp)

/-- Example. The product of the field metrizes the abelian Lie algebra of dimension one. -/
theorem line_isMetrized_mul : (line K).IsMetrized (LinearMap.mul K K) := by
  refine ⟨⟨fun x hx => ?_, fun y hy => ?_⟩, ?_, ?_, ?_⟩
  · simpa using hx 1
  · simpa using hy 1
  · intro x _ y hy
    rw [eq_zero_of_mem_evenPart_one hy]
    simp
  · intro i j x y hx hy
    rcases Witness.zmod_two_cases i with rfl | rfl
    · rw [ZMod.val_zero, zero_mul, pow_zero, one_mul]
      exact mul_comm x y
    · rw [eq_zero_of_mem_evenPart_one hx]
      simp
  · intro x y z
    simp [line, ofBracket]

/-- The basis of the line that consists of the unit of the field, an even vector. -/
noncomputable def lineBasis : (line K).HomogeneousBasis Unit where
  basis := Module.Basis.singleton Unit K
  degree _ := 0
  mem_part _ := mem_evenPart_zero _

/-- The representation of the abelian Lie algebra of dimension one on the even line in which
`x` acts as the multiplication by `x * c`. -/
def character (c : K) : K →ₗ[K] Matrix (Fin 1) (Fin 1) K :=
  LinearMap.toSpanSingleton K _ (c • 1)

/-- Example. Every multiple of the identity gives a representation of the abelian Lie algebra of
dimension one on the even line. -/
theorem isRepresentation_character (c : K) :
    (line K).IsRepresentation (fun _ : Fin 1 => (0 : ZMod 2)) (character K c) := by
  refine ⟨fun i x hx => ?_, fun i j x y hx hy => ?_⟩
  · rcases Witness.zmod_two_cases i with rfl | rfl
    · intro a b hab
      exact absurd (add_zero _) hab
    · rw [eq_zero_of_mem_evenPart_one hx, map_zero]
      exact Submodule.zero_mem _
  · rcases Witness.zmod_two_cases i with rfl | rfl
    · rcases Witness.zmod_two_cases j with rfl | rfl
      · ext a b
        simp [line, ofBracket, character, LinearMap.toSpanSingleton_apply, mul_left_comm]
      · rw [eq_zero_of_mem_evenPart_one hy]
        simp
    · rw [eq_zero_of_mem_evenPart_one hx]
      simp

variable [CharZero K]

/-- Example. For the abelian Lie algebra of dimension one with the product as its form, the
weight system of the representation in which `x` acts as `x * c` is its scalar weight system. -/
theorem isScalarWeightSystem_character (c : K) :
    (line K).IsScalarWeightSystem (LinearMap.mul K K) (fun _ => 0) (character K c)
      ((line K).weightSystem K (LinearMap.mul K K) (fun _ => 0) (character K c)) :=
  isScalarWeightSystem_of_unique (line_isMetrized_mul K) (isRepresentation_character K c)

/-- Value. For the abelian Lie algebra of dimension one the scalar weight system of the
representation in which `x` acts as `x * c` takes the value `c ^ 2` on the Wilson loop with one
chord: the Casimir element is the square of the unit vector. -/
theorem weightSystem_character_strut (c : K) :
    (line K).weightSystem K (LinearMap.mul K K) (fun _ => 0) (character K c)
      (TangleSpace.of K _ SmallDiagram.strut) = c ^ 2 := by
  rw [ClosedWeightSystemSanity.weightSystem_strut K (line_isMetrized_mul K) (lineBasis K)
    (isRepresentation_character K c)]
  have h : casimirMatrix (LinearMap.mul K K) (lineBasis K).basis = 1 := by
    unfold casimirMatrix
    have h1 : LinearMap.BilinForm.toMatrix (lineBasis K).basis (LinearMap.mul K K) = 1 := by
      ext i j
      simp [LinearMap.BilinForm.toMatrix_apply, lineBasis]
    rw [h1, inv_one]
  rw [h]
  simp [lineBasis, character, LinearMap.toSpanSingleton_apply, Matrix.supertrace, pow_two]

/-- Value. Over the complex numbers, the scalar weight system of the abelian Lie algebra of
dimension one in the representation in which `x` acts as `x * i` takes the value `-1` on the
Wilson loop with one chord. -/
theorem weightSystem_character_complex_strut :
    (line ℂ).weightSystem ℂ (LinearMap.mul ℂ ℂ) (fun _ => 0) (character ℂ Complex.I)
      (TangleSpace.of ℂ _ SmallDiagram.strut) = -1 := by
  rw [weightSystem_character_strut, Complex.I_sq]

end Line

section Span

universe u

variable {K : Type u} [Field K] [CharZero K]

/-- Example. A scalar weight system comes from Lie superalgebras. -/
theorem mem_fromLieSuperalgebras {L : Type u} [AddCommGroup L] [Module K L]
    [FiniteDimensional K L] {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} {r : ℕ}
    {ε : Fin r → ZMod 2} {ρ : L →ₗ[K] Matrix (Fin r) (Fin r) K} {w : ClosedSpace K →ₗ[K] K}
    (h : g.IsScalarWeightSystem B ε ρ w) : w ∈ ClosedSpace.fromLieSuperalgebras K :=
  Submodule.subset_span ⟨L, inferInstance, inferInstance, inferInstance, g, B, r, ε, ρ, h⟩

/-- Property. A linear form on the closed diagrams comes from Lie superalgebras if and only if it
is a linear combination of finitely many scalar weight systems, each of a metrized Lie
superalgebra of its own with an irreducible representation. -/
theorem mem_fromLieSuperalgebras_iff (w : ClosedSpace K →ₗ[K] K) :
    w ∈ ClosedSpace.fromLieSuperalgebras K ↔
      ∃ (n : ℕ) (c : Fin n → K) (v : Fin n → ClosedSpace K →ₗ[K] K),
        (∀ i, ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module K L) (_ : FiniteDimensional K L)
          (g : LieSuperalgebraB K L) (B : LinearMap.BilinForm K L) (r : ℕ) (ε : Fin r → ZMod 2)
          (ρ : L →ₗ[K] Matrix (Fin r) (Fin r) K), g.IsScalarWeightSystem B ε ρ (v i)) ∧
        w = ∑ i, c i • v i := by
  unfold ClosedSpace.fromLieSuperalgebras
  rw [Submodule.mem_span_set']
  constructor
  · rintro ⟨n, c, v, rfl⟩
    exact ⟨n, c, fun i => (v i : ClosedSpace K →ₗ[K] K), fun i => (v i).2, rfl⟩
  · rintro ⟨n, c, v, hv, rfl⟩
    exact ⟨n, c, fun i => ⟨v i, hv i⟩, rfl⟩

/-- Property. The weight system of an irreducible representation of a metrized Lie superalgebra,
taken with the supertrace, comes from Lie superalgebras when the representation has a scalar
weight system: it is the superdimension times the scalar weight system. -/
theorem weightSystem_mem_fromLieSuperalgebras {L : Type u} [AddCommGroup L] [Module K L]
    [FiniteDimensional K L] {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} {r : ℕ}
    {ε : Fin r → ZMod 2} {ρ : L →ₗ[K] Matrix (Fin r) (Fin r) K} {w : ClosedSpace K →ₗ[K] K}
    (h : g.IsScalarWeightSystem B ε ρ w) :
    g.weightSystem K B ε ρ ∈ ClosedSpace.fromLieSuperalgebras K := by
  rw [IsScalarWeightSystem.weightSystem_eq h]
  exact Submodule.smul_mem _ _ (mem_fromLieSuperalgebras h)

/-- Example. The weight system of the rotation algebra in its adjoint representation, the weight
system of the cross product, comes from Lie superalgebras. -/
theorem so3Closed_mem_fromLieSuperalgebras :
    so3Closed ℚ ∈ ClosedSpace.fromLieSuperalgebras ℚ := by
  rw [← ClosedWeightSystemSanity.weightSystem_rotation_eq_so3Closed]
  exact weightSystem_mem_fromLieSuperalgebras isScalarWeightSystem_rotation

/-- Example. A combination of the scalar weight systems of two Lie algebras, the rotation algebra
in its adjoint representation and the abelian Lie algebra of dimension one in the representation
in which `x` acts as `2 x`, comes from Lie superalgebras. On the Wilson loop with one chord it
takes the value `5 * (-2) - 3 * 4 = -22`. -/
theorem combination_mem_fromLieSuperalgebras :
    (5 : ℚ) • ((3 : ℚ)⁻¹ • rotation.weightSystem ℚ dotForm (fun _ => 0) rotationAdMatrix) -
        (3 : ℚ) • (line ℚ).weightSystem ℚ (LinearMap.mul ℚ ℚ) (fun _ => 0) (character ℚ 2) ∈
      ClosedSpace.fromLieSuperalgebras ℚ :=
  Submodule.sub_mem _
    (Submodule.smul_mem _ _ (mem_fromLieSuperalgebras isScalarWeightSystem_rotation))
    (Submodule.smul_mem _ _ (mem_fromLieSuperalgebras (isScalarWeightSystem_character ℚ 2)))

/-- Value. The combination above takes the value `-22` on the Wilson loop with one chord and the
value `2` on the loop without chords, so it is not a scalar weight system. -/
theorem combination_apply :
    ((5 : ℚ) • ((3 : ℚ)⁻¹ • rotation.weightSystem ℚ dotForm (fun _ => 0) rotationAdMatrix) -
        (3 : ℚ) • (line ℚ).weightSystem ℚ (LinearMap.mul ℚ ℚ) (fun _ => 0) (character ℚ 2))
        (TangleSpace.of ℚ _ SmallDiagram.strut) = -22 ∧
    ((5 : ℚ) • ((3 : ℚ)⁻¹ • rotation.weightSystem ℚ dotForm (fun _ => 0) rotationAdMatrix) -
        (3 : ℚ) • (line ℚ).weightSystem ℚ (LinearMap.mul ℚ ℚ) (fun _ => 0) (character ℚ 2))
        (TangleSpace.of ℚ _ (TangleDiagram.empty Unit)) = 2 := by
  constructor
  · rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      ClosedWeightSystemSanity.weightSystem_rotation_strut, weightSystem_character_strut]
    norm_num
  · rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      ClosedWeightSystemSanity.weightSystem_rotation_empty,
      IsScalarWeightSystem.apply_empty (isScalarWeightSystem_character ℚ 2)]
    norm_num

/-- Value. Some weight system coming from Lie superalgebras takes the value `2` on the Wilson
loop without chords and the value `-22` on the loop with one chord. -/
theorem exists_mem_fromLieSuperalgebras_apply_empty_strut :
    ∃ w ∈ ClosedSpace.fromLieSuperalgebras ℚ,
      w (TangleSpace.of ℚ _ (TangleDiagram.empty Unit)) = 2 ∧
        w (TangleSpace.of ℚ _ SmallDiagram.strut) = -22 :=
  ⟨_, combination_mem_fromLieSuperalgebras, combination_apply.2, combination_apply.1⟩

/-- Property. The weight systems coming from Lie superalgebras are more than the scalar weight
systems: one of them is not the scalar weight system of any metrized Lie superalgebra with an
irreducible representation, since a scalar weight system takes the value `1` on the Wilson loop
without chords. -/
theorem exists_mem_fromLieSuperalgebras_not_isScalarWeightSystem :
    ∃ w ∈ ClosedSpace.fromLieSuperalgebras ℚ, ∀ (L : Type) (_ : AddCommGroup L)
      (_ : Module ℚ L) (_ : FiniteDimensional ℚ L) (g : LieSuperalgebraB ℚ L)
      (B : LinearMap.BilinForm ℚ L) (r : ℕ) (ε : Fin r → ZMod 2)
      (ρ : L →ₗ[ℚ] Matrix (Fin r) (Fin r) ℚ), ¬ g.IsScalarWeightSystem B ε ρ w := by
  refine ⟨_, combination_mem_fromLieSuperalgebras, ?_⟩
  intro L _ _ _ g B r ε ρ h
  have h1 := IsScalarWeightSystem.apply_empty h
  rw [combination_apply.2] at h1
  norm_num at h1

/-- Value. Some weight system coming from Lie superalgebras takes the value `2` on the tripod
with its three legs on the Wilson loop: the scalar weight system of the rotation algebra in its
adjoint representation, of dimension three. The scalar weight systems of the representations of
dimension one vanish on the tripod, so these alone do not span the space. -/
theorem exists_mem_fromLieSuperalgebras_apply_tripod :
    ∃ w ∈ ClosedSpace.fromLieSuperalgebras ℚ,
      w (TangleSpace.of ℚ _ SmallDiagram.tripod) = 2 :=
  ⟨_, mem_fromLieSuperalgebras isScalarWeightSystem_rotation,
    isScalarWeightSystem_rotation_tripod _ isScalarWeightSystem_rotation⟩

/-- Example. Over every field of characteristic zero, whatever its universe, the scalar weight
system of the abelian Lie algebra of dimension one in the representation in which `x` acts as
`x * c` comes from Lie superalgebras; its value on the Wilson loop with one chord is `c ^ 2`, so
the space is not zero. -/
theorem character_mem_fromLieSuperalgebras (c : K) :
    (line K).weightSystem K (LinearMap.mul K K) (fun _ => 0) (character K c) ∈
        ClosedSpace.fromLieSuperalgebras K ∧
      (line K).weightSystem K (LinearMap.mul K K) (fun _ => 0) (character K c)
        (TangleSpace.of K _ SmallDiagram.strut) = c ^ 2 :=
  ⟨mem_fromLieSuperalgebras (isScalarWeightSystem_character K c),
    weightSystem_character_strut K c⟩

/-- Example. Over the complex numbers, the scalar weight system of the abelian Lie algebra of
dimension one in the representation in which `x` acts as `x * i` comes from Lie
superalgebras. -/
theorem character_complex_mem_fromLieSuperalgebras :
    (line ℂ).weightSystem ℂ (LinearMap.mul ℂ ℂ) (fun _ => 0) (character ℂ Complex.I) ∈
      ClosedSpace.fromLieSuperalgebras ℂ :=
  mem_fromLieSuperalgebras (isScalarWeightSystem_character ℂ Complex.I)

/-- Property. Over the complex numbers, as in the source, every irreducible representation of a
metrized Lie superalgebra has exactly one scalar weight system: the linear form `W_{g,ρ,B}`. -/
theorem existsUnique_isScalarWeightSystem_complex {L : Type} [AddCommGroup L] [Module ℂ L]
    [FiniteDimensional ℂ L] {g : LieSuperalgebraB ℂ L} {B : LinearMap.BilinForm ℂ L} {r : ℕ}
    {ε : Fin r → ZMod 2} {ρ : L →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ} (hB : g.IsMetrized B)
    (hρ : g.IsRepresentation ε ρ) (hirr : IsIrreducible ε ρ) :
    ∃! w : ClosedSpace ℂ →ₗ[ℂ] ℂ, g.IsScalarWeightSystem B ε ρ w := by
  obtain ⟨w, hw⟩ := exists_isScalarWeightSystem hB hρ hirr
  exact ⟨w, hw, fun w' hw' => IsScalarWeightSystem.unique hw' hw⟩

/-- Property. Over the complex numbers, the weight system of every irreducible representation of
a metrized Lie superalgebra, taken with the supertrace, comes from Lie superalgebras. -/
theorem weightSystem_complex_mem_fromLieSuperalgebras {L : Type} [AddCommGroup L] [Module ℂ L]
    [FiniteDimensional ℂ L] {g : LieSuperalgebraB ℂ L} {B : LinearMap.BilinForm ℂ L} {r : ℕ}
    {ε : Fin r → ZMod 2} {ρ : L →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ} (hB : g.IsMetrized B)
    (hρ : g.IsRepresentation ε ρ) (hirr : IsIrreducible ε ρ) :
    g.weightSystem ℂ B ε ρ ∈ ClosedSpace.fromLieSuperalgebras ℂ := by
  obtain ⟨w, hw⟩ := exists_isScalarWeightSystem hB hρ hirr
  exact weightSystem_mem_fromLieSuperalgebras hw

end Span

section Gl11

open LieSuperalgebraB.Sanity LieSuperalgebraB.FormSanity

/-- Example. The defining representation of `gl(1|1)` on the super vector space of dimension
`1 + 1`, in which the odd part acts by the antidiagonal matrices, is irreducible: the matrices
carry a non-zero vector to every vector. -/
theorem isIrreducible_id_gl11 :
    IsIrreducible ![0, 1] (LinearMap.id : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] _) := by
  refine ⟨⟨0⟩, fun W _ hst => ?_⟩
  by_cases hW : W = ⊥
  · exact Or.inl hW
  · right
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W).mp hW
    obtain ⟨a, ha⟩ : ∃ a, v a ≠ 0 := by
      by_contra hcon
      exact hv0 (funext fun a => not_not.mp fun h => hcon ⟨a, h⟩)
    refine eq_top_iff.mpr fun u _ => ?_
    have h1 := hst (Matrix.of fun i j => if j = a then u i * (v a)⁻¹ else 0) v hv
    have h2 : (Matrix.of fun i j => if j = a then u i * (v a)⁻¹ else 0 :
        Matrix (Fin 2) (Fin 2) ℚ).mulVec v = u := by
      funext i
      simp [Matrix.mulVec, dotProduct, ha]
    rwa [LinearMap.id_apply, h2] at h1

/-- A matrix of size two that commutes with every matrix is a multiple of the identity. -/
theorem eq_smul_one_of_commute_gl11 (T : Matrix (Fin 2) (Fin 2) ℚ)
    (h : ∀ x : Matrix (Fin 2) (Fin 2) ℚ, T * x = x * T) : T = T 0 0 • 1 := by
  have h1 := h Qp
  have h2 := h Qm
  have a1 := congrFun (congrFun h1 1) 0
  have a2 := congrFun (congrFun h1 1) 1
  have a3 := congrFun (congrFun h2 0) 0
  simp [Qp, Qm, Matrix.mul_apply, Fin.sum_univ_two] at a1 a2 a3
  ext i j
  fin_cases i <;> fin_cases j
  · simp
  · simpa using a2.symm
  · simpa using a3.symm
  · simpa using a1

/-- Example (a Lie superalgebra with an odd part). **The defining representation of `gl(1|1)`
has a scalar weight system** for the form `sTr(xy)`: the values of the universal weight system
are central in `U(gl(1|1))`, so they act by matrices that commute with every matrix. Here the
odd part of the Lie superalgebra is not zero and acts by odd matrices. -/
theorem exists_isScalarWeightSystem_gl11 :
    ∃ w : ClosedSpace ℚ →ₗ[ℚ] ℚ,
      gl11.IsScalarWeightSystem strForm ![0, 1] LinearMap.id w := by
  have hρ := ClosedWeightSystemSanity.isRepresentation_id_gl11
  refine ⟨Matrix.entryLinearMap ℚ ℚ 0 0 ∘ₗ hρ.envelopingMap.toLinearMap ∘ₗ
    gl11.closedUniversalWeightSystem strForm,
    MetrizedSanity.gl11_isMetrized_strForm, isIrreducible_id_gl11, hρ, fun D => ?_⟩
  have hc : ∀ x : Matrix (Fin 2) (Fin 2) ℚ,
      hρ.envelopingMap (gl11.closedUniversalWeightSystem strForm (TangleSpace.of _ _ D)) * x =
        x * hρ.envelopingMap (gl11.closedUniversalWeightSystem strForm
            (TangleSpace.of _ _ D)) := fun x => by
    have hx := ClosedWeightSystemSanity.envelopingMap_ι hρ x
    rw [LinearMap.id_apply] at hx
    rw [← hx, ← map_mul, ← map_mul,
      ClosedUniversalWeightSystemSanity.closedUniversalWeightSystem_mul_comm]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  exact eq_smul_one_of_commute_gl11 _ hc

/-- Value. The scalar weight system of `gl(1|1)` with the form `sTr(xy)` in its defining
representation takes the value `0` on the Wilson loop with one chord, `1` on the loop with two
crossing chords and `-1` on the tripod: the Casimir element
`c = h² - 2 h G + Q₊ Q₋ - Q₋ Q₊` acts as zero and `h` as the identity, and the universal weight
system takes the values `c`, `c² + h²` and `-h²` there. The value on two crossing chords is not
the square of the value on one chord. -/
theorem isScalarWeightSystem_gl11_apply (w : ClosedSpace ℚ →ₗ[ℚ] ℚ)
    (h : gl11.IsScalarWeightSystem strForm ![0, 1] LinearMap.id w) :
    w (TangleSpace.of ℚ _ SmallDiagram.strut) = 0 ∧
      w (TangleSpace.of ℚ _ SmallDiagram.crossedChords) = 1 ∧
      w (TangleSpace.of ℚ _ SmallDiagram.tripod) = -1 := by
  obtain ⟨-, -, hρ, hw⟩ := h
  have hι : ∀ x : Matrix (Fin 2) (Fin 2) ℚ,
      hρ.envelopingMap (UniversalEnveloping.ι gl11 x) = x := fun x => by
    rw [ClosedWeightSystemSanity.envelopingMap_ι hρ x, LinearMap.id_apply]
  have hc : hρ.envelopingMap (gl11.closedUniversalWeightSystem strForm
      (TangleSpace.of _ _ SmallDiagram.strut)) =
      0 := by
    rw [ClosedUniversalWeightSystemSanity.closedUniversalWeightSystem_gl11_strut]
    simp only [map_sub, map_add, map_mul, map_smul, hι]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [H, G, Qp, Qm]
  have hh : (H * H : Matrix (Fin 2) (Fin 2) ℚ) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H]
  have h1 := hw SmallDiagram.strut
  have h2 := hw SmallDiagram.crossedChords
  have h3 := hw SmallDiagram.tripod
  rw [hc] at h1
  rw [ClosedUniversalWeightSystemSanity.closedUniversalWeightSystem_gl11_crossedChords, map_add,
    map_mul, map_mul, hc, hι, hh, zero_mul, zero_add] at h2
  rw [ClosedUniversalWeightSystemSanity.closedUniversalWeightSystem_gl11_tripod, map_neg,
    map_mul, hι, hh] at h3
  have e1 := congrFun (congrFun h1 0) 0
  have e2 := congrFun (congrFun h2 0) 0
  have e3 := congrFun (congrFun h3 0) 0
  simp only [Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.neg_apply,
    smul_eq_mul, mul_one] at e1 e2 e3
  exact ⟨e1.symm, e2.symm, e3.symm⟩

/-- Example. Some weight system coming from Lie superalgebras is the scalar weight system of a
Lie superalgebra whose odd part is not zero: that of `gl(1|1)` in its defining representation,
with the values `1`, `0`, `1` and `-1` on the Wilson loop without chords, with one chord, with
two crossing chords and on the tripod. -/
theorem exists_mem_fromLieSuperalgebras_gl11 :
    ∃ w ∈ ClosedSpace.fromLieSuperalgebras ℚ,
      gl11.IsScalarWeightSystem strForm ![0, 1] LinearMap.id w ∧ gl11.part 1 ≠ ⊥ ∧
      w (TangleSpace.of ℚ _ (TangleDiagram.empty Unit)) = 1 ∧
      w (TangleSpace.of ℚ _ SmallDiagram.strut) = 0 ∧
      w (TangleSpace.of ℚ _ SmallDiagram.crossedChords) = 1 ∧
      w (TangleSpace.of ℚ _ SmallDiagram.tripod) = -1 := by
  obtain ⟨w, hw⟩ := exists_isScalarWeightSystem_gl11
  refine ⟨w, mem_fromLieSuperalgebras hw, hw, fun h0 => ?_, IsScalarWeightSystem.apply_empty hw,
    isScalarWeightSystem_gl11_apply w hw⟩
  have hq : Qp ∈ (⊥ : Submodule ℚ (Matrix (Fin 2) (Fin 2) ℚ)) := h0 ▸ Qp_mem_odd
  rw [Submodule.mem_bot] at hq
  have h10 : Qp 1 0 = 0 := by rw [hq]; rfl
  simp [Qp] at h10

end Gl11

end ScalarWeightSystemSanity

end LieSuperalgebraB
