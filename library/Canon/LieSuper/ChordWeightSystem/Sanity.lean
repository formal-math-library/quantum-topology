import Canon.LieSuper.ChordWeightSystem
import Canon.LieSuper.ClosedWeightSystem.Sanity
import Canon.LieSuper.ClosedUniversalWeightSystem.Sanity
import Canon.Jacobi.ChordSpace.Sanity
import Canon.ChordDiagram.Product.Sanity

/-!
# Tests of the weight system of a representation on chord diagrams

On the class of a chord diagram the value is the supertrace of the image under `U(ρ)` of the
value in `U(g)` of Kontsevich's universal weight system, the sum over the labellings of the chords
by a basis of the products of the basis vectors and the dual basis vectors along the circle. The
weight system on closed Jacobi diagrams is the only linear form that restricts to it. For `sl_2`
with the form `Tr(xy)` in its standard representation the values on the diagrams with no chord,
one chord, two chords side by side and two crossing chords are `2`, `3`, `9 / 2` and `-3 / 2`;
for `gl_N` in its standard representation they are `N`, `N ^ 2`, `N ^ 3` and `N`, and the value
on the square of the diagram with one chord is not the square of its value. For the zero
representation on the odd line the value on the diagram without chords is `-1`, the
superdimension. For the rotation algebra in its adjoint representation the value on the diagram
with one chord is `-6` with the dot product and `3` with the Killing form. The map is zero when
the representation or the form fails its conditions.

With the Killing form, the trace form of `so_3`, the value on two crossing chords is `3 / 2`.
The value on the diagram with one chord is inversely proportional to the form, and it depends on
the representation: for the zero representation on the same space it is `0`.
-/

namespace LieSuperalgebraB

namespace ChordWeightSystemSanity

open Jacobi ChordDiagram LieSuper LieSuperalgebraB.Witness ClosedWeightSystemSanity

section General

variable {K : Type*} [Field K] [CharZero K] {L : Type*} [AddCommGroup L] [Module K L]
  [FiniteDimensional K L] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} {ε : κ → ZMod 2}
  {ρ : L →ₗ[K] Matrix κ κ K}

/-- Value. On the class of a chord diagram `D` the weight system of a representation takes the
supertrace of the image under `U(ρ)` of `φ_g(D)`, the value of Kontsevich's universal weight
system at `D`: the composition `Tr ∘ U(T) ∘ φ_g` of the source. -/
theorem chordWeightSystem_of (k : Type*) [CommRing k] [Algebra k K] (hB : g.IsMetrized B)
    (hρ : g.IsRepresentation ε ρ) (D : OnCircles 1) :
    g.chordWeightSystem k B ε ρ (ChordDiagram.Space.of k D) =
      Matrix.supertrace ε
        (hρ.envelopingMap (universalWeightSystem g B hB D : UniversalEnveloping g)) := by
  unfold chordWeightSystem
  rw [LinearMap.comp_apply, ChordSpaceSanity.ofChordSpace_of, weightSystem_of_eq_supertrace k hρ,
    ClosedUniversalWeightSystemSanity.closedUniversalWeightSystem_ofChordDiagram hB D]

/-- Property. The weight system of a representation on closed Jacobi diagrams is the only linear
form on the closed diagrams that restricts to the weight system on chord diagrams: every closed
diagram is a combination of chord diagrams. -/
theorem eq_weightSystem_of_comp_ofChordSpace (k : Type*) [CommRing k] [Algebra k K]
    (w : ClosedSpace k →ₗ[k] K) (h : w ∘ₗ ofChordSpace k = g.chordWeightSystem k B ε ρ) :
    w = g.weightSystem k B ε ρ := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := ChordSpaceSanity.ofChordSpace_surjective k x
  exact LinearMap.congr_fun h y

/-- Default value. The weight system on chord diagrams is zero when the map is not a
representation. -/
theorem chordWeightSystem_of_not_isRepresentation (k : Type*) [CommRing k] [Algebra k K]
    (B : LinearMap.BilinForm K L) (hρ : ¬ g.IsRepresentation ε ρ) :
    g.chordWeightSystem k B ε ρ = 0 := by
  unfold chordWeightSystem
  rw [weightSystem_of_not_isRepresentation k B hρ, LinearMap.zero_comp]

/-- Default value. The weight system on chord diagrams is zero when the form does not metrize
the Lie superalgebra. -/
theorem chordWeightSystem_of_not_isMetrized (k : Type*) [CommRing k] [Algebra k K]
    (hB : ¬ g.IsMetrized B) (ε : κ → ZMod 2) (ρ : L →ₗ[K] Matrix κ κ K) :
    g.chordWeightSystem k B ε ρ = 0 := by
  unfold chordWeightSystem
  rw [weightSystem_of_not_isMetrized k hB, LinearMap.zero_comp]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Value. On the diagram without chords the weight system takes the supertrace of the identity
matrix, the superdimension of the representation. -/
theorem chordWeightSystem_empty (k : Type*) [CommRing k] [Algebra k K] (hB : g.IsMetrized B)
    (b : g.HomogeneousBasis ι) (hρ : g.IsRepresentation ε ρ) :
    g.chordWeightSystem k B ε ρ
        (ChordDiagram.Space.of k (OnCircles.mk (fun _ => []) isCode_empty)) =
      Matrix.supertrace ε 1 := by
  unfold chordWeightSystem
  rw [LinearMap.comp_apply, ChordSpaceSanity.ofChordSpace_of_mk, of_chordTangle_nil,
    weightSystem_empty k hB b hρ]

/-- Value. On the diagram with one chord the weight system takes the supertrace of the Casimir
element in the representation: the sum of the Casimir coefficients times the supertraces of the
products of the matrices of two basis vectors. -/
theorem chordWeightSystem_theta (k : Type*) [CommRing k] [Algebra k K] (hB : g.IsMetrized B)
    (b : g.HomogeneousBasis ι) (hρ : g.IsRepresentation ε ρ) :
    g.chordWeightSystem k B ε ρ
        (ChordDiagram.Space.of k (OnCircles.mk ![[0, 0]] (by decide))) =
      ∑ i, ∑ j, casimirMatrix B b.basis i j *
        Matrix.supertrace ε (ρ (b.basis i) * ρ (b.basis j)) := by
  unfold chordWeightSystem
  rw [LinearMap.comp_apply, ChordSpaceSanity.ofChordSpace_theta, weightSystem_strut k hB b hρ]

end General

section Values

/-- Value. For `sl_2` with the form `Tr(xy)` in its standard representation the weight system
takes the values `2` on the diagram without chords, `3` on the diagram with one chord, `9 / 2` on
two chords side by side and `-3 / 2` on two crossing chords: the traces of `1`, `c`, `c ^ 2` and
`c (c - 2)`, where the Casimir element `c` acts as `3 / 2` on the plane. -/
theorem chordWeightSystem_sl2 :
    sl2.chordWeightSystem ℚ sl2Form (fun _ => 0) sl2Rep
        (ChordDiagram.Space.of ℚ (OnCircles.mk (fun _ => []) isCode_empty)) = 2 ∧
      sl2.chordWeightSystem ℚ sl2Form (fun _ => 0) sl2Rep
        (ChordDiagram.Space.of ℚ (OnCircles.mk ![[0, 0]] (by decide))) = 3 ∧
      sl2.chordWeightSystem ℚ sl2Form (fun _ => 0) sl2Rep
        (ChordDiagram.Space.of ℚ (OnCircles.mk ![[0, 0, 1, 1]] (by decide))) = 9 / 2 ∧
      sl2.chordWeightSystem ℚ sl2Form (fun _ => 0) sl2Rep
        (ChordDiagram.Space.of ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide))) = -3 / 2 := by
  unfold chordWeightSystem
  simp only [LinearMap.comp_apply]
  rw [ChordSpaceSanity.ofChordSpace_of_mk, of_chordTangle_nil, ChordSpaceSanity.ofChordSpace_theta,
    ChordSpaceSanity.ofChordSpace_parallel, ChordSpaceSanity.ofChordSpace_cross]
  exact ⟨weightSystem_sl2_empty, weightSystem_sl2_strut, weightSystem_sl2_chords.1,
    weightSystem_sl2_chords.2⟩

/-- Value. For `gl_N` with the form `Tr(xy)` in its standard representation the weight system
takes the values `N` on the diagram without chords, `N ^ 2` on the diagram with one chord,
`N ^ 3` on two chords side by side and `N` on two crossing chords. -/
theorem chordWeightSystem_glN (N : ℕ) :
    (glN N).chordWeightSystem ℚ (glTraceForm N) (fun _ => 0) LinearMap.id
        (ChordDiagram.Space.of ℚ (OnCircles.mk (fun _ => []) isCode_empty)) = N ∧
      (glN N).chordWeightSystem ℚ (glTraceForm N) (fun _ => 0) LinearMap.id
        (ChordDiagram.Space.of ℚ (OnCircles.mk ![[0, 0]] (by decide))) = (N : ℚ) ^ 2 ∧
      (glN N).chordWeightSystem ℚ (glTraceForm N) (fun _ => 0) LinearMap.id
        (ChordDiagram.Space.of ℚ (OnCircles.mk ![[0, 0, 1, 1]] (by decide))) = (N : ℚ) ^ 3 ∧
      (glN N).chordWeightSystem ℚ (glTraceForm N) (fun _ => 0) LinearMap.id
        (ChordDiagram.Space.of ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide))) = N := by
  unfold chordWeightSystem
  simp only [LinearMap.comp_apply]
  rw [ChordSpaceSanity.ofChordSpace_of_mk, of_chordTangle_nil, ChordSpaceSanity.ofChordSpace_theta,
    ChordSpaceSanity.ofChordSpace_parallel, ChordSpaceSanity.ofChordSpace_cross]
  exact ⟨weightSystem_glN_empty N, weightSystem_glN_strut N, (weightSystem_glN_chords N).2,
    (weightSystem_glN_chords N).1⟩

/-- The square of the diagram with one chord in the algebra of chord diagrams is the diagram with
two chords side by side. -/
theorem theta_mul_theta :
    ChordDiagram.Space.of ℚ (OnCircles.mk ![[0, 0]] (by decide)) *
        ChordDiagram.Space.of ℚ (OnCircles.mk ![[0, 0]] (by decide)) =
      ChordDiagram.Space.of ℚ (OnCircles.mk ![[0, 0, 1, 1]] (by decide)) := by
  have key : ∀ (w : Fin 1 → List ℕ) (h : IsCode w), w = ![[0, 0, 1, 1]] →
      ChordDiagram.Space.of ℚ (OnCircles.mk w h) =
        ChordDiagram.Space.of ℚ (OnCircles.mk ![[0, 0, 1, 1]] (by decide)) := by
    rintro w h rfl
    rfl
  have e : OnCircles.mk ![[0, 0]] (by decide) = OnCircles.mk ![[1, 1]] (by decide) :=
    ((OnCircles.mk_eq_mk_iff _ _).mpr ⟨fun _ => 0, fun a => a + 1,
      fun a _ b _ h => by simpa using h, fun c => by fin_cases c; rfl⟩).symm
  rw [ChordDiagram.Space.mul_eq_connectedSum]
  nth_rewrite 2 [e]
  obtain ⟨h, e1⟩ := ProductSanity.connectedSum_of_mk (R := ℚ) (0 : Fin 1)
    (u := ![[0, 0]]) (w := ![[1, 1]]) (by decide) (by decide) (by decide)
  rw [e1]
  exact key _ h (by decide)

/-- Property. The weight system of a representation is not multiplicative in general: for `gl_2`
in its standard representation the value `8` on the square of the diagram with one chord is not
the square `16` of the value `4` on that diagram. -/
theorem chordWeightSystem_glN_two_theta_mul_theta_ne :
    (glN 2).chordWeightSystem ℚ (glTraceForm 2) (fun _ => 0) LinearMap.id
        (ChordDiagram.Space.of ℚ (OnCircles.mk ![[0, 0]] (by decide)) *
          ChordDiagram.Space.of ℚ (OnCircles.mk ![[0, 0]] (by decide))) ≠
      (glN 2).chordWeightSystem ℚ (glTraceForm 2) (fun _ => 0) LinearMap.id
          (ChordDiagram.Space.of ℚ (OnCircles.mk ![[0, 0]] (by decide))) *
        (glN 2).chordWeightSystem ℚ (glTraceForm 2) (fun _ => 0) LinearMap.id
          (ChordDiagram.Space.of ℚ (OnCircles.mk ![[0, 0]] (by decide))) := by
  rw [theta_mul_theta, (chordWeightSystem_glN 2).2.2.1, (chordWeightSystem_glN 2).2.1]
  norm_num

/-- Value. For the zero representation of the rotation algebra on the odd line the weight system
takes the value `-1` on the diagram without chords: the superdimension of the odd line, where
the trace would give `1`. -/
theorem chordWeightSystem_rotation_zero_empty :
    rotation.chordWeightSystem ℚ dotForm (fun _ : Fin 1 => (1 : ZMod 2)) 0
      (ChordDiagram.Space.of ℚ (OnCircles.mk (fun _ => []) isCode_empty)) = -1 := by
  rw [chordWeightSystem_empty ℚ MetrizedSanity.rotation_isMetrized_dotForm rotationBasis
    (isRepresentation_zero rotation _)]
  simp [Matrix.supertrace, ZMod.val_one]

/-- Default value. For the form with weights `1, 1, 2` on `ℚ³`, which is not invariant for the
cross product, the weight system of every representation of the rotation algebra is zero. -/
theorem chordWeightSystem_rotation_diagForm :
    rotation.chordWeightSystem ℚ (diagForm ![1, 1, 2]) (fun _ => 0) rotationAdMatrix = 0 :=
  chordWeightSystem_of_not_isMetrized ℚ not_isMetrized_rotation_diagForm _ _

/-- Value. The form is inverted on the chords. For the rotation algebra in its adjoint
representation the weight system takes on the diagram with one chord the trace of the Casimir
element of the form: `-6` for the dot product, whose Casimir element acts as `-2`, and `3`, the
dimension, for the Killing form `Tr(ad x ∘ ad y)`, which is `-2` times the dot product. -/
theorem chordWeightSystem_rotation_ad_theta :
    rotation.chordWeightSystem ℚ dotForm (fun _ => 0) rotationAdMatrix
        (ChordDiagram.Space.of ℚ (OnCircles.mk ![[0, 0]] (by decide))) = -6 ∧
      rotation.chordWeightSystem ℚ ((-2 : ℚ) • dotForm) (fun _ => 0) rotationAdMatrix
        (ChordDiagram.Space.of ℚ (OnCircles.mk ![[0, 0]] (by decide))) = 3 := by
  have h2 : (-2 : ℚ) ≠ 0 := by norm_num
  have hsum : ∑ i : Fin 3, Matrix.supertrace (fun _ : Fin 3 => (0 : ZMod 2))
      (rotationAdMatrix (Pi.basisFun ℚ (Fin 3) i) * rotationAdMatrix (Pi.basisFun ℚ (Fin 3) i)) =
      -6 := by
    simp [rotationAdMatrix_apply, Matrix.supertrace, Matrix.mul_apply, Fin.sum_univ_three,
      LinearMap.toMatrix'_apply, cross_apply, Pi.single_apply]
    norm_num
  constructor
  · rw [chordWeightSystem_theta ℚ MetrizedSanity.rotation_isMetrized_dotForm rotationBasis
      isRepresentation_rotationAdMatrix]
    simp only [rotationBasis_basis, casimirMatrix_rotation, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact hsum
  · rw [chordWeightSystem_theta ℚ
      (isMetrized_smul MetrizedSanity.rotation_isMetrized_dotForm h2) rotationBasis
      isRepresentation_rotationAdMatrix]
    simp only [rotationBasis_basis, casimirMatrix_smul _ _ h2, Matrix.smul_apply,
      casimirMatrix_rotation, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← Finset.mul_sum, hsum]
    norm_num

/-- Value. For the rotation algebra with its Killing form, the Lie algebra `so_3` of the
antisymmetric matrices of size `N = 3` with the form `Tr(xy)` in its standard representation, the
weight system takes the value `3 / 2 = (N ^ 2 - N) / 4` on two crossing chords. -/
theorem chordWeightSystem_rotation_killing_cross :
    rotation.chordWeightSystem ℚ ((-2 : ℚ) • dotForm) (fun _ => 0) rotationAdMatrix
      (ChordDiagram.Space.of ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide))) = 3 / 2 := by
  unfold chordWeightSystem
  rw [LinearMap.comp_apply, ChordSpaceSanity.ofChordSpace_cross]
  exact weightSystem_rotation_traceForm.2

/-- Property. The value on the diagram with one chord depends on the representation: for the
rotation algebra with the dot product it is `0` for the zero representation on the space of
dimension `3`, and not the value `-6` of the adjoint representation on that space. -/
theorem chordWeightSystem_rotation_zero_theta :
    rotation.chordWeightSystem ℚ dotForm (fun _ : Fin 3 => (0 : ZMod 2)) 0
      (ChordDiagram.Space.of ℚ (OnCircles.mk ![[0, 0]] (by decide))) = 0 := by
  rw [chordWeightSystem_theta ℚ MetrizedSanity.rotation_isMetrized_dotForm rotationBasis
    (isRepresentation_zero rotation _)]
  simp

end Values

section Form

variable {K : Type*} [Field K] [CharZero K] {L : Type*} [AddCommGroup L] [Module K L]
  [FiniteDimensional K L] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} {ε : κ → ZMod 2}
  {ρ : L →ₗ[K] Matrix κ κ K} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Property. The value on the diagram with one chord is inversely proportional to the form: for
the multiple `c • B` of a form `B` that metrizes `g`, with `c ≠ 0`, it is the value for `B`
divided by `c`. The tensor `Ω` of a chord is the inverse of the form, and not the form. -/
theorem chordWeightSystem_smul_theta (k : Type*) [CommRing k] [Algebra k K] (hB : g.IsMetrized B)
    (b : g.HomogeneousBasis ι) (hρ : g.IsRepresentation ε ρ) {c : K} (hc : c ≠ 0) :
    g.chordWeightSystem k (c • B) ε ρ
        (ChordDiagram.Space.of k (OnCircles.mk ![[0, 0]] (by decide))) =
      c⁻¹ * g.chordWeightSystem k B ε ρ
        (ChordDiagram.Space.of k (OnCircles.mk ![[0, 0]] (by decide))) := by
  rw [chordWeightSystem_theta k (isMetrized_smul hB hc) b hρ, chordWeightSystem_theta k hB b hρ,
    casimirMatrix_smul B b.basis hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, mul_assoc]

end Form

section Super

open LieSuperalgebraB.Sanity in
/-- Value. A Lie superalgebra whose odd part is not zero: for `osp(1|2)` in its defining
representation, on the space with two even and one odd basis vector, the weight system takes the
value `1` on the diagram without chords, the superdimension `2 - 1` of the representation, the
value `1` on the diagram with one chord and on two chords side by side, and the value `-1 / 2` on
two crossing chords. -/
theorem chordWeightSystem_osp12 :
    osp12.chordWeightSystem ℚ osp12Form ![0, 0, 1] osp12Rep
        (ChordDiagram.Space.of ℚ (OnCircles.mk (fun _ => []) isCode_empty)) = 1 ∧
      osp12.chordWeightSystem ℚ osp12Form ![0, 0, 1] osp12Rep
        (ChordDiagram.Space.of ℚ (OnCircles.mk ![[0, 0]] (by decide))) = 1 ∧
      osp12.chordWeightSystem ℚ osp12Form ![0, 0, 1] osp12Rep
        (ChordDiagram.Space.of ℚ (OnCircles.mk ![[0, 0, 1, 1]] (by decide))) = 1 ∧
      osp12.chordWeightSystem ℚ osp12Form ![0, 0, 1] osp12Rep
        (ChordDiagram.Space.of ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide))) = -1 / 2 := by
  unfold chordWeightSystem
  simp only [LinearMap.comp_apply]
  rw [ChordSpaceSanity.ofChordSpace_of_mk, of_chordTangle_nil, ChordSpaceSanity.ofChordSpace_theta,
    ChordSpaceSanity.ofChordSpace_parallel, ChordSpaceSanity.ofChordSpace_cross]
  exact ⟨weightSystem_osp12_empty, weightSystem_osp12_strut, weightSystem_osp12_chords.1,
    weightSystem_osp12_chords.2⟩

end Super

section Trace

variable {K : Type*} [Field K] [CharZero K] {L : Type*} [AddCommGroup L] [Module K L]
  [FiniteDimensional K L] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} {ρ : L →ₗ[K] Matrix κ κ K}

/-- The source's case. For a representation on a vector space, the case of even degrees, the
weight system takes on the class of a chord diagram `D` the trace of the image under `U(ρ)` of
`φ_g(D)`, the value of Kontsevich's universal weight system at `D`: the linear form
`Tr ∘ U(T) ∘ φ_g` of the source. -/
theorem chordWeightSystem_of_even (k : Type*) [CommRing k] [Algebra k K] (hB : g.IsMetrized B)
    (hρ : g.IsRepresentation (fun _ => 0) ρ) (D : OnCircles 1) :
    g.chordWeightSystem k B (fun _ => 0) ρ (ChordDiagram.Space.of k D) =
      Matrix.trace (hρ.envelopingMap (universalWeightSystem g B hB D : UniversalEnveloping g)) := by
  rw [chordWeightSystem_of k hB hρ D]
  simp [Matrix.supertrace, Matrix.trace]

end Trace

end ChordWeightSystemSanity

end LieSuperalgebraB
