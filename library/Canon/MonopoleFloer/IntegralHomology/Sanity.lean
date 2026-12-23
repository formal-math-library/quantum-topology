/-
Tests of the monopole Floer groups with signs: the signed counts, their reduction modulo two, the
change of orientations, and the groups of some manifolds.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.RadialCube.Counts
import Canon.Lemmas.FurtherTheory.MonopoleFloer.SurfaceTimesCircle
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.EdgeCounts
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.TurnCounts
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TransposeHomology
import Canon.Lemmas.FloerAnalysis.Fix.PolynomialHomologyMap
import Canon.Lemmas.InstantonFloer.TransportCompose
import Canon.Lemmas.Supplements.Monopole.FieldTwo
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.MonopoleFloer.BlownUp.Orientations
import Canon.Lemmas.MonopoleFloer.EmptyManifold
import Canon.Lemmas.MonopoleFloer.FlatTorusModel
import Canon.Lemmas.MonopoleFloer.Reducible.Ends
import Canon.Lemmas.MonopoleFloer.Signs.OrientationChange
import Canon.Lemmas.MonopoleFloer.Signs.RadialPart
import Canon.Lemmas.MonopoleFloer.Tower.IrreducibleData
import Canon.Lemmas.MonopoleFloer.Tower.SphereGroups
import Canon.Lemmas.MonopoleFloer.Unique
import Canon.Lemmas.FurtherProofs.MonopoleCounts.Fields
import Canon.Lemmas.SeibergWitten.TorusGaugeGroup
import Canon.MonopoleFloer.Homology.Sanity
import Canon.MonopoleFloer.IntegralHomology
import Canon.MonopoleFloer.Orientation.DeterminantLine.Sanity
import Canon.MonopoleFloer.Orientation.Sanity
import Canon.SeibergWitten.Spinor.Sanity
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Tests of the monopole Floer groups with signs

* A signed count adds the signs: one trajectory gives its sign, two of opposite signs cancel, and
  what has no sign, two signs, or is one of infinitely many counts zero.
* Only the outward normal completes an obstructed border, minus the spinor points out of the
  blow-up, and the order of the vectors on which a border is positive matters.
* Where the critical points are non-degenerate there are orientation data, and a class has two
  orientations.  Reversing orientations changes a count by a sign for each end that is reversed.
  Any other orientation data change the four counts by one sign for each class and leave both groups
  as they are.
* Out of a stable class all trajectories stay in the boundary, and the counts of all trajectories
  are those inside it.
* Modulo two the counts are the numbers of trajectories, and over the field with two elements both
  notions are the groups of the source.
* The matrices of the complexes read the counts of all trajectories only between classes where
  these may leave the boundary.
* In a model on the flat three-torus the trajectories inside the boundary run along the edges of a
  cube.  Each counts `1` or `-1`, with the direction of time as its orientation, and the
  differential of the reducible complex has square zero.  Over each corner a section cuts out one
  trajectory, which counts `1` or `-1`, too, and the matrix of these counts commutes with the
  differential.  In a second model one trajectory leaves the boundary for an irreducible class.  It
  also counts `1` or `-1`, with the same orientation.
* Over a field, or the integers, the homology of a “from” complex with finitely many generators is a
  “from” cohomology group too.
* Orientation data ask for a smooth field without zeros and for borders without trivial equations.
* The product of a closed surface of genus at least two and the circle has an oriented critical
  class and groups of rank one over every ring.
* Over every ring the “to” homology of the three-sphere is a tower, on which `U` moves the
  generators down, and its “from” cohomology is free on the natural numbers.
* The three-sphere has data without irreducible classes, and others with one.  Both give the tower.
* The empty manifold has no groups.  Both groups of the pillowcase structure of the flat
  three-torus vanish.
-/

noncomputable section

namespace MonopoleFloer.IntegralHomology.Sanity

open scoped Manifold ContDiff Quaternion Polynomial
open Set Manifold Manifold.FlatTorus MeasureTheory Filter
open Supplements (OperatorOrientation)
open SingularInstanton (Border)
open InstantonFloer.Closed (EmptyThreeManifold)

section Counts

variable {α : Type*} {S : Set α} {R R' : α → ℤ → Prop}

/-- Where every member has exactly the sign `f P` the count is the sum of the signs. -/
theorem signedCount_eq_sum (hS : S.Finite) (f : α → ℤ) (h : ∀ P ∈ S, ∀ σ, R P σ ↔ σ = f P) :
    signedCount S R = ∑ P ∈ hS.toFinset, f P := by
  classical
  rw [signedCount, if_pos hS, finsum_mem_eq_finite_toFinset_sum _ hS]
  refine Finset.sum_congr rfl fun P hP => ?_
  have hP' := h P (hS.mem_toFinset.1 hP)
  have hu : ∃! σ, R P σ := ⟨f P, (hP' _).2 rfl, fun σ hσ => (hP' σ).1 hσ⟩
  rw [dif_pos hu]
  exact (hP' _).1 hu.choose_spec.1

/-- A single member counts with its sign. -/
theorem signedCount_singleton : signedCount ({()} : Set Unit) (fun _ σ => σ = -1) = -1 := by
  rw [signedCount_eq_sum (finite_singleton _) (fun _ => -1) fun _ _ _ => Iff.rfl]
  simp

/-- Opposite signs cancel. -/
theorem signedCount_pair : signedCount ({1, -1} : Set ℤ) (fun x σ => σ = x) = 0 := by
  rw [signedCount_eq_sum ((finite_singleton (-1 : ℤ)).insert 1) (fun x => x) fun _ _ _ => Iff.rfl]
  simp

/-- Equal signs add. -/
theorem signedCount_two : signedCount (Set.univ : Set Bool) (fun _ σ => σ = 1) = 2 := by
  rw [signedCount_eq_sum Set.finite_univ (fun _ => 1) fun _ _ _ => Iff.rfl]
  simp

/-- A member with two signs counts zero. -/
theorem signedCount_ambiguous :
    signedCount ({()} : Set Unit) (fun _ σ => σ = 1 ∨ σ = -1) = 0 := by
  classical
  rw [signedCount, if_pos (finite_singleton _), finsum_mem_singleton, dif_neg]
  rintro ⟨σ, -, h⟩
  have h1 := h 1 (Or.inl rfl)
  have h2 := h (-1) (Or.inr rfl)
  omega

/-- A member without a sign counts zero. -/
theorem signedCount_none : signedCount ({()} : Set Unit) (fun _ _ => False) = 0 := by
  classical
  rw [signedCount, if_pos (finite_singleton _), finsum_mem_singleton, dif_neg]
  rintro ⟨σ, h, -⟩
  exact h

/-- Infinitely many members count zero. -/
theorem signedCount_infinite : signedCount (Set.univ : Set ℕ) (fun _ σ => σ = 1) = 0 :=
  if_neg Set.infinite_univ.not_finite

/-- Where the signs change by the factor `k = ±1` so does the count. -/
theorem signedCount_scale {k : ℤ} (hk : k * k = 1)
    (h : ∀ P ∈ S, ∀ σ, R' P σ ↔ R P (k * σ)) : signedCount S R' = k * signedCount S R := by
  classical
  by_cases hS : S.Finite
  · rw [signedCount, if_pos hS, signedCount, if_pos hS,
      finsum_mem_eq_finite_toFinset_sum _ hS, finsum_mem_eq_finite_toFinset_sum _ hS,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun P hP => ?_
    have hP' := h P (hS.mem_toFinset.1 hP)
    by_cases hu : ∃! σ, R P σ
    · obtain ⟨σ₀, h0, h1⟩ := id hu
      have hu' : ∃! σ, R' P σ := ⟨k * σ₀, (hP' _).2 (by rwa [← mul_assoc, hk, one_mul]),
        fun τ hτ => by rw [← h1 _ ((hP' τ).1 hτ), ← mul_assoc, hk, one_mul]⟩
      rw [dif_pos hu', dif_pos hu, ← hu.unique ((hP' _).1 hu'.choose_spec.1) hu.choose_spec.1,
        ← mul_assoc, hk, one_mul]
    · rw [dif_neg hu, dif_neg, mul_zero]
      rintro ⟨τ, h0, h1⟩
      refine hu ⟨k * τ, (hP' τ).1 h0, fun σ hσ => ?_⟩
      rw [← h1 (k * σ) ((hP' _).2 (by rwa [← mul_assoc, hk, one_mul])), ← mul_assoc, hk, one_mul]
  · rw [signedCount, if_neg hS, signedCount, if_neg hS, mul_zero]

/-- Where every member has exactly one sign and it is a unit, the count reduces to the count
modulo two. -/
theorem intCast_signedCount (h : ∀ P ∈ S, (∃! σ, R P σ) ∧ ∀ σ, R P σ → IsUnit σ) :
    ((signedCount S R : ℤ) : ZMod 2) = parity S := by
  classical
  by_cases hS : S.Finite
  · rw [signedCount, if_pos hS, finsum_mem_eq_finite_toFinset_sum _ hS, Int.cast_sum, parity,
      Set.ncard_eq_toFinset_card S hS]
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ZMod 2)) fun P hP => ?_]
    · simp
    obtain ⟨hu, hσ⟩ := h P (hS.mem_toFinset.1 hP)
    rw [dif_pos hu]
    rcases Int.isUnit_iff.1 (hσ _ hu.choose_spec.1) with h1 | h1 <;> rw [h1]
    · simp
    · simp
  · rw [signedCount, if_neg hS, parity, Set.Infinite.ncard hS]
    simp

end Counts

section Rules

/-- The parity of an index: one equation is odd, one unknown is odd, two equations or one of
each are even. -/
theorem borderParity_values :
    borderParity (⟨0, 1, Fin.elim0, fun _ _ => 0, 0⟩ : Border ℝ ℝ) = -1 ∧
      borderParity (⟨1, 0, fun _ => 0, fun _ => Fin.elim0, 0⟩ : Border ℝ ℝ) = -1 ∧
      borderParity (⟨0, 2, Fin.elim0, fun _ _ => 0, 0⟩ : Border ℝ ℝ) = 1 ∧
      borderParity (⟨1, 1, fun _ => 0, fun _ _ => 0, 0⟩ : Border ℝ ℝ) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl

/-- All framings of one linear operator have one parity. -/
theorem borderParity_eq_of_isFraming {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T]
    [Module ℝ T] {D : U → T} {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}
    (hD : IsLinearMap ℝ fun u : U0 => D u) {f g : Border U T} (hf : f.IsFraming D U0 T0 Q0)
    (hg : g.IsFraming D U0 T0 Q0) : borderParity f = borderParity g := by
  have h := hf.index_eq hD hg
  rw [borderParity, borderParity, neg_one_pow_eq_pow_mod_two,
    neg_one_pow_eq_pow_mod_two (g.n + g.m)]
  congr 1
  omega

/-- The border `b` with one unknown, the spinor `1` times minus `k` at the time `t`. -/
def normalBorder (k : ℝ → ℝ) : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3)) :=
  ⟨1, 1, fun _ => fun t => (0, (0, fun _ => -k t • 1)), fun _ _ => 0, 0⟩

/-- An obstructed border is completed by the normal that points out of the blow-up. -/
theorem isCompleted_outward (f : ContDiffBump (0 : ℝ)) :
    IsCompleted (fun _ => constantPoint 1) (normalBorder f) := by
  refine ⟨rfl, fun _ => ⟨f, f.contDiff, f.hasCompactSupport, fun t => f.nonneg, fun h => ?_, rfl⟩⟩
  have h0 : f (0 : ℝ) = 0 := congrFun h 0
  rw [f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le)] at h0
  exact one_ne_zero h0

/-- The normal that points into the blow-up does not complete an obstructed border. -/
theorem not_isCompleted_inward (f : ContDiffBump (0 : ℝ)) :
    ¬ IsCompleted (fun _ => constantPoint 1) (normalBorder fun t => -f t) := by
  rintro ⟨-, hv⟩
  obtain ⟨χ, h2, h3, hχ, h5, h⟩ := hv ⟨0, one_pos⟩
  have h1 := congrArg (fun v : ExtendedPath (FlatTorus 3) => ((v 0).2.2 0).re) h
  have h0 : f (0 : ℝ) = 1 := f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le)
  simp [Border.ψ, constantPoint, h0, normalBorder] at h1
  linarith [hχ 0]

/-- Minus the spinor points out of the blow-up, the spinor itself does not. -/
theorem pointsOutward_neg_spinor :
    PointsOutward (torusFrame (d := 3)) (fun _ => constantPoint 1)
        (fun _ => (0, (0, fun _ => -(1 : ℍ[ℝ])))) ∧
      ¬ PointsOutward (torusFrame (d := 3)) (fun _ => constantPoint 1)
        (fun _ => (0, (0, fun _ => (1 : ℍ[ℝ])))) := by
  constructor <;> simp [PointsOutward, toTangent, constantPoint,
    frameVolume_torusFrame_eq_haar]

/-- Two equations are positive on two vectors in their order, not in the other one, nor where one
of the vectors is zero. -/
theorem isPositiveOn_coordinates :
    IsPositiveOn (⟨0, 2, Fin.elim0, fun v i => v i, 0⟩ : Border (Fin 2 → ℝ) ℝ)
        ![![1, 0], ![0, 1]] ∧
      ¬ IsPositiveOn (⟨0, 2, Fin.elim0, fun v i => v i, 0⟩ : Border (Fin 2 → ℝ) ℝ)
        ![![0, 1], ![1, 0]] ∧
      ¬ IsPositiveOn (⟨0, 2, Fin.elim0, fun v i => v i, 0⟩ : Border (Fin 2 → ℝ) ℝ)
        ![![1, 0], 0] := by
  refine ⟨⟨rfl, ?_⟩, fun ⟨_, h⟩ => ?_, fun ⟨_, h⟩ => ?_⟩
  · simp [Border.Q, Matrix.det_fin_two]
  · simp [Border.Q, Matrix.det_fin_two] at h
    linarith
  · simp [Border.Q, Matrix.det_fin_two] at h

end Rules

section Data

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} (d : OrientationData he u q)

/-- Different classes have different representatives. -/
theorem representative_injective : Function.Injective d.representative := by
  intro a b h
  obtain ⟨ha, ha'⟩ := (d.isOrientation a).1
  obtain ⟨hb, hb'⟩ := (d.isOrientation b).1
  rw [← ha', ← hb']
  exact congrArg (Quot.mk _) (Subtype.ext h)

variable (hq : IsTame he u q) {a b : CriticalClass he u q}
include hq

/-- **From a stable class** all trajectories stay in the boundary, and the count of the rigid ones
is that inside the boundary.  Between unstable classes it is the opposite. -/
theorem integralRigid_boundary :
    (a ∈ stableClasses he u q → integralRigid d a b = integralRigidReducible d a b) ∧
      (a ∈ unstableClasses he u q → b ∈ unstableClasses he u q →
        integralRigid d a b = -integralRigidReducible d a b) := by
  have hu := d.contMDiff_field
  have hu₀ := d.field_ne_zero
  have h {x : CriticalClass he u q} (hx : x ∈ stableClasses he u q) :=
    notMem_unstableClasses hu hu₀ hq hx
  refine ⟨fun ha => ?_, fun ha hb => ?_⟩
  · rw [integralRigid]
    split_ifs with hab
    · rfl
    rw [integralRigidReducible, if_neg hab, if_neg fun h1 => h ha h1.1, if_neg (h ha),
      rigidTrajectories_eq_rigidReducibleTrajectories hu hu₀ hq (.inl ha)]
  · rw [integralRigid, if_neg fun h1 => h h1.1 ha, integralRigidReducible,
      if_neg fun h1 => h h1.1 ha, if_neg fun h1 => h h1.2 hb, if_pos ha, neg_neg,
      rigidTrajectories_eq_rigidReducibleTrajectories hu hu₀ hq (.inr hb)]

/-- The same holds for the trajectories that a section cuts out, without a change of sign. -/
theorem integralCut_boundary {p : Y} (σ : {σ : BlownUp Y → ℂ // IsGenericSection he u q p σ})
    (h : a ∈ stableClasses he u q ∨ b ∈ unstableClasses he u q) :
    integralCut d σ a b = integralCutReducible d σ a b := by
  have hu := d.contMDiff_field
  have hu₀ := d.field_ne_zero
  rw [integralCut]
  split_ifs with hab
  · rfl
  rw [integralCutReducible, if_neg hab, if_neg fun h1 => h.elim
    (fun ha => notMem_unstableClasses hu hu₀ hq ha h1.1)
    fun hb => notMem_unstableClasses hu hu₀ hq h1.2 hb,
    cutTrajectories_eq_cutReducibleTrajectories d.contMDiff_field d.field_ne_zero hq h]

end Data

section Matrices

variable {A : Type*} (O S U : Set A) {ε : A → ℤ} {n n' nb nb' m m' mb mb' : A → A → ℤ}

/-- Signs on the generators conjugate the matrices of the two complexes and of the map. -/
theorem matrices_conjugate (hε : ∀ a, ε a * ε a = 1) (hn : ∀ a b, n' a b = ε a * ε b * n a b)
    (hnb : ∀ a b, nb' a b = ε a * ε b * nb a b) (hm : ∀ a b, m' a b = ε a * ε b * m a b)
    (hmb : ∀ a b, mb' a b = ε a * ε b * mb a b) :
    (∀ x y, checkMatrix O S U n' nb' x y = ε x * ε y * checkMatrix O S U n nb x y) ∧
      (∀ x y, hatMatrix O S U n' nb' x y = ε x * ε y * hatMatrix O S U n nb x y) ∧
      ∀ x y, checkMapMatrix O S U n' nb' m' mb' x y =
        ε x * ε y * checkMapMatrix O S U n nb m mb x y := by
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
  · unfold checkMatrix
    split_ifs <;> simp only [hn, hnb, mul_sub, mul_zero, mul_finsum_mem] <;>
      congr 1 <;> refine finsum_congr fun c => finsum_congr fun _ => ?_ <;>
      linear_combination (ε x * ε y * nb x c * n c y) * hε c
  · unfold hatMatrix
    split_ifs <;> simp only [hn, hnb, mul_sub, mul_neg, neg_zero, mul_zero, mul_finsum_mem] <;>
      congr 1 <;> refine finsum_congr fun c => finsum_congr fun _ => ?_ <;>
      linear_combination (ε x * ε y * n x c * nb c y) * hε c
  · unfold checkMapMatrix
    split_ifs <;> simp only [hn, hnb, hm, hmb, mul_sub, mul_zero, mul_finsum_mem] <;>
      congr 1 <;> refine finsum_congr fun c => finsum_congr fun _ => ?_ <;>
      linear_combination (ε x * ε y * (nb x c * m c y + mb x c * n c y)) * hε c

variable {G : Type*} {η : G → ℤ} (hη : ∀ g, η g * η g = 1)

/-- The change of sign of the generators, an automorphism of the chains. -/
def signEquiv : (G →₀ ℤ) ≃ₗ[ℤ] (G →₀ ℤ) :=
  LinearEquiv.ofInvolutive (Finsupp.linearCombination ℤ fun g => Finsupp.single g (η g))
    fun x => by
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => simp [hx, hy]
      | single g r =>
        rw [Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul,
          Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul, mul_assoc, hη,
          mul_one]

/-- It multiplies a generator by its sign. -/
theorem signEquiv_single (g : G) (r : ℤ) :
    signEquiv hη (Finsupp.single g r) = Finsupp.single g (η g * r) := by
  change Finsupp.linearCombination ℤ (fun g => Finsupp.single g (η g)) (Finsupp.single g r) = _
  simp [mul_comm]

/-- It carries the map of a conjugated matrix to that of the matrix. -/
theorem signEquiv_matrixEndomorphism {k k' : G → G → ℤ}
    (hk : ∀ x y, k' x y = η x * η y * k x y) (v : G →₀ ℤ) :
    signEquiv hη (matrixEndomorphism k' v) = matrixEndomorphism k (signEquiv hη v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single x r =>
    rw [signEquiv_single]
    simp only [matrixEndomorphism, Finsupp.linearCombination_single, smul_finsum]
    rw [show signEquiv hη (∑ᶠ y, r • Finsupp.single y (k' x y)) =
        ∑ᶠ y, signEquiv hη (r • Finsupp.single y (k' x y)) from
      AddEquiv.map_finsum (signEquiv hη).toAddEquiv _]
    refine finsum_congr fun y => ?_
    rw [Finsupp.smul_single, signEquiv_single, Finsupp.smul_single, hk, smul_eq_mul, smul_eq_mul]
    congr 1
    linear_combination (η x * r * k x y) * hη y

/-- Conjugated matrices have isomorphic homology, as groups and as modules over `ℤ[U]`. -/
theorem nonempty_homology_conjugate (hη : ∀ g, η g * η g = 1) {k k' v v' : G → G → ℤ}
    (hk : ∀ x y, k' x y = η x * η y * k x y) (hv : ∀ x y, v' x y = η x * η y * v x y) :
    Nonempty (matrixHomology k' ≃ₗ[ℤ] matrixHomology k) ∧
      Nonempty (matrixModuleHomology k' v' ≃ₗ[ℤ[X]] matrixModuleHomology k v) := by
  refine ⟨?_, FloerAnalysis.nonempty_polynomialHomology_equiv (signEquiv hη)
    (signEquiv_matrixEndomorphism hη hv) (signEquiv_matrixEndomorphism hη hk)⟩
  have hmap := signEquiv_matrixEndomorphism hη hk
  have hker : (LinearMap.ker (matrixEndomorphism k')).map (signEquiv hη).toLinearMap =
      LinearMap.ker (matrixEndomorphism k) := by
    ext x
    obtain ⟨x, rfl⟩ := (signEquiv hη).surjective x
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, LinearMap.mem_ker,
      LinearMap.mem_ker, ← hmap, map_eq_zero_iff _ (signEquiv hη).injective]
  let T : ↥(LinearMap.ker (matrixEndomorphism k')) ≃ₗ[ℤ] ↥(LinearMap.ker (matrixEndomorphism k)) :=
    ((signEquiv hη).submoduleMap _).trans (LinearEquiv.ofEq _ _ hker)
  refine ⟨Submodule.Quotient.equiv _ _ T ?_⟩
  ext ⟨x, hx⟩
  rw [Submodule.mem_map_equiv]
  simp only [Submodule.submoduleOf, Submodule.mem_comap, LinearMap.mem_range]
  refine ⟨fun ⟨y, hy⟩ => ⟨signEquiv hη y, ?_⟩, fun ⟨y, hy⟩ => ⟨(signEquiv hη).symm y, ?_⟩⟩
  · rw [← hmap, hy]
    exact (signEquiv hη).apply_symm_apply x
  · refine (signEquiv hη).injective ?_
    rw [hmap, LinearEquiv.apply_symm_apply, hy]
    exact ((signEquiv hη).apply_symm_apply x).symm

variable {O S U}

/-- The matrices read the counts of trajectories that neither start at a stable nor end at an
unstable class, and inside the boundary those that start at a stable or end at an unstable class. -/
theorem matrices_congr {R : Type*} [CommRing R] {n n' nb nb' m m' mb mb' : A → A → R}
    (hn : ∀ a ∈ O ∪ U, ∀ b ∈ O ∪ S, n' a b = n a b)
    (hnb : ∀ a ∈ S ∪ U, ∀ b ∈ S ∪ U, a ∈ S ∨ b ∈ U → nb' a b = nb a b)
    (hm : ∀ a ∈ O ∪ U, ∀ b ∈ O ∪ S, m' a b = m a b)
    (hmb : ∀ a ∈ S, ∀ b ∈ S ∪ U, mb' a b = mb a b) :
    checkMatrix O S U n' nb' = checkMatrix O S U n nb ∧
      hatMatrix O S U n' nb' = hatMatrix O S U n nb ∧
      checkMapMatrix O S U n' nb' m' mb' = checkMapMatrix O S U n nb m mb := by
  classical
  have hx : ∀ x : ↥(O ∪ S), (x : A) ∉ O → (x : A) ∈ S := fun x => x.2.resolve_left
  have hb : ∀ {a}, a ∈ S → ∀ b ∈ S ∪ U, nb' a b = nb a b := fun {a} ha b hb =>
    hnb a (Or.inl ha) b hb (Or.inl ha)
  refine ⟨funext fun x => funext fun y => ?_, funext fun x => funext fun y => ?_,
    funext fun x => funext fun y => ?_⟩
  · by_cases hxO : (x : A) ∈ O
    · simp [checkMatrix, hxO, hn x (Or.inl hxO) y y.2]
    · simp only [checkMatrix, hxO, if_false]
      congr 1
      · by_cases hy : (y : A) ∈ S
        · simp [hy, hb (hx x hxO) y (Or.inl hy)]
        · simp [hy]
      · exact finsum_congr fun c => finsum_congr fun hc => by
          rw [hb (hx x hxO) c (Or.inr hc), hn c (Or.inr hc) y y.2]
  · by_cases hy : (y : A) ∈ O
    · simp [hatMatrix, hy, hn x x.2 y (Or.inl hy)]
    · have hU := y.2.resolve_left hy
      simp only [hatMatrix, hy, if_false]
      congr 1
      · by_cases hx : (x : A) ∈ U
        · simp [hx, hnb x (Or.inr hx) y (Or.inr hU) (Or.inr hU)]
        · simp [hx]
      · exact finsum_congr fun c => finsum_congr fun hc => by
          rw [hn x x.2 c (Or.inr hc), hb hc y (Or.inr hU)]
  · by_cases hxO : (x : A) ∈ O
    · simp [checkMapMatrix, hxO, hm x (Or.inl hxO) y y.2]
    · simp only [checkMapMatrix, hxO, if_false]
      congr 1
      · by_cases hy : (y : A) ∈ S
        · simp [hy, hmb x (hx x hxO) y (Or.inl hy)]
        · simp [hy]
      · exact finsum_congr fun c => finsum_congr fun hc => by
          rw [hb (hx x hxO) c (Or.inr hc), hm c (Or.inr hc) y y.2, hmb x (hx x hxO) c (Or.inr hc),
            hn c (Or.inr hc) y y.2]

end Matrices

section Orientations

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} (hq : IsTame he u q)
  (d : OrientationData he u q)

include hq in
/-- **Orientations exist** where the critical points are non-degenerate. -/
theorem nonempty_orientationData
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hc : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c) :
    Nonempty (OrientationData he u q) :=
  MonopoleFloer.nonempty_orientationData hu hu0 hq hc

include hq in
/-- **A class of critical points has two orientations.** -/
theorem natCard_orientation (a : CriticalClass he u q) :
    Nat.card (OperatorOrientation (endOperator he u q (d.representative a)) (weightedPaths Y)
      (weightedPaths Y) (evalForms Y)) = 2 :=
  OrientationData.natCard_orientations hq d a

/-- The representatives of `d` with the orientations `o`. -/
abbrev reoriented (o : ∀ a : CriticalClass he u q,
    OperatorOrientation (endOperator he u q (d.representative a)) (weightedPaths Y)
      (weightedPaths Y) (evalForms Y)) : OrientationData he u q :=
  { d with orientation := o }

open Classical in
/-- The factor of the class `a`: minus one if its two orientations are opposite. -/
def changeSign (o : ∀ a : CriticalClass he u q,
    OperatorOrientation (endOperator he u q (d.representative a)) (weightedPaths Y)
      (weightedPaths Y) (evalForms Y)) (a : CriticalClass he u q) : ℤ :=
  if o a = d.orientation a then 1 else -1

open FurtherProofs.MonopoleKnot in
include hq in
/-- The operator that orients a critical point is linear. -/
theorem isLinearMap_endOperator (a : CriticalClass he u q) :
    IsLinearMap ℝ fun v : slowPaths Y 0 => endOperator he u q (d.representative a) v := by
  have hu := d.contMDiff_field
  have hu0 := d.field_ne_zero
  have h1 := d.isRepresentedBy a
  have hT := solvableOperator_of_isLocalFrameOn (he := he) hu hu0
    (SeibergWitten.contMDiff_direction he u hu hu0)
  obtain rfl : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
  let D : SliceDatum := ⟨Y, e, he, u, hu, hu0, q, hq, univ, fun _ _ _ _ => trivial⟩
  exact SliceDatum.isLinearMap_endOperator (D := D) hT ⟨_, h1.choose⟩

variable (ha : IsAdmissiblePerturbation he u q) {p : Y}
  (σ : {σ : BlownUp Y → ℂ // IsGenericSection he u q p σ})

include hq ha

/-- The factors are the relative signs of the framings. -/
theorem relSign_reoriented (o) (a : CriticalClass he u q) :
    d.relSign (reoriented d o) a = changeSign d o a := by
  classical
  have h1 : o a = d.orientation a ↔ d.relSign (reoriented d o) a = 1 := by
    conv_lhs => rw [← (o a).ofFraming_framing, ← (d.orientation a).ofFraming_framing]
    exact OperatorOrientation.ofFraming_eq_iff
      (T0 := FurtherProofs.MonopoleKnot.slowPaths Y 0) (isLinearMap_endOperator hq d a) _ _
  rw [changeSign]
  split_ifs with h
  · exact h1.1 h
  · exact (mul_self_eq_one_iff.1 (OrientationData.relSign_mul_self (d := d)
      (d' := reoriented d o) hq ha
      rfl a)).resolve_left (mt h1.2 h)

/-- **Reversing orientations** changes the four counts by the factors of both ends. -/
theorem counts_reoriented (o) (a b : CriticalClass he u q) :
    integralRigid (reoriented d o) a b = changeSign d o a * changeSign d o b * integralRigid d a b ∧
      integralRigidReducible (reoriented d o) a b =
        changeSign d o a * changeSign d o b * integralRigidReducible d a b ∧
      integralCut (reoriented d o) σ a b =
        changeSign d o a * changeSign d o b * integralCut d σ a b ∧
      integralCutReducible (reoriented d o) σ a b =
        changeSign d o a * changeSign d o b * integralCutReducible d σ a b := by
  obtain ⟨h1, h2, h3⟩ := OrientationData.counts_eq_mul (d := d) (d' := reoriented d o) hq ha rfl a b
  rw [← relSign_reoriented hq d ha o a, ← relSign_reoriented hq d ha o b]
  exact ⟨h1, h2, h3 p σ⟩

/-- Any two orientation data give the same counts up to one sign for each class. -/
theorem exists_signs (d' : OrientationData he u q) :
    ∃ ε : CriticalClass he u q → ℤ, (∀ a, ε a * ε a = 1) ∧ ∀ a b,
      integralRigid d' a b = ε a * ε b * integralRigid d a b ∧
        integralRigidReducible d' a b = ε a * ε b * integralRigidReducible d a b ∧
        integralCut d' σ a b = ε a * ε b * integralCut d σ a b ∧
        integralCutReducible d' σ a b = ε a * ε b * integralCutReducible d σ a b := by
  obtain ⟨ε, h1, h2⟩ := OrientationData.exists_signs hq ha d d'
  exact ⟨ε, h1, fun a b => ⟨(h2 a b).1, (h2 a b).2.1, (h2 a b).2.2 p σ⟩⟩

/-- The two groups do not depend on the orientation data. -/
theorem nonempty_groups_orientationData (d' : OrientationData he u q) :
    let O := irreducibleClasses he u q
    let S := stableClasses he u q
    let U := unstableClasses he u q
    Nonempty (matrixModuleHomology
        (checkMatrix O S U (integralRigid d') (integralRigidReducible d'))
        (checkMapMatrix O S U (integralRigid d') (integralRigidReducible d') (integralCut d' σ)
          (integralCutReducible d' σ)) ≃ₗ[ℤ[X]]
      matrixModuleHomology (checkMatrix O S U (integralRigid d) (integralRigidReducible d))
        (checkMapMatrix O S U (integralRigid d) (integralRigidReducible d) (integralCut d σ)
          (integralCutReducible d σ))) ∧
      Nonempty (matrixHomology
          (fun x y => hatMatrix O S U (integralRigid d') (integralRigidReducible d') y x) ≃ₗ[ℤ]
        matrixHomology
          (fun x y => hatMatrix O S U (integralRigid d) (integralRigidReducible d) y x)) := by
  intro O S U
  obtain ⟨ε, h1, h2⟩ := exists_signs hq d ha σ d'
  obtain ⟨hc, hh, hm⟩ := matrices_conjugate O S U h1 (fun a b => (h2 a b).1)
    (fun a b => (h2 a b).2.1) (fun a b => (h2 a b).2.2.1) (fun a b => (h2 a b).2.2.2)
  refine ⟨(nonempty_homology_conjugate (fun x => h1 x.1) hc hm).2,
    (nonempty_homology_conjugate (v := 0) (v' := 0) (fun x => h1 x.1)
      (fun x y => ?_) fun x y => by simp).1⟩
  rw [hh, mul_comm (ε (y : CriticalClass he u q))]

end Orientations

section ModTwo

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]

section Numbers

variable [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} (hq : IsTame he u q)
  (ha : IsAdmissiblePerturbation he u q) (d : OrientationData he u q) {p : Y}
  (σ : {σ : BlownUp Y → ℂ // IsGenericSection he u q p σ}) {a b : CriticalClass he u q}

include hq ha

/-- **Modulo two** the count `n(a, b)` is the number of rigid trajectories. -/
theorem integralRigid_modTwo :
    (integralRigid d a b : ZMod 2) = parity (rigidTrajectories he u q a b) :=
  intCast_integralRigid hq ha d

/-- **Modulo two** the count `n̄(a, b)` is the number of rigid trajectories inside the boundary. -/
theorem integralRigidReducible_modTwo :
    (integralRigidReducible d a b : ZMod 2) = parity (rigidReducibleTrajectories he u q a b) :=
  intCast_integralRigidReducible hq ha d

/-- **Modulo two** the count `m(a, b)` is the number of trajectories that the section cuts out. -/
theorem integralCut_modTwo :
    (integralCut d σ a b : ZMod 2) = parity (cutTrajectories he u q σ a b) :=
  intCast_integralCut hq ha d σ

/-- **Modulo two** the count `m̄(a, b)` is the number of trajectories that the section cuts out
inside the boundary. -/
theorem integralCutReducible_modTwo :
    (integralCutReducible d σ a b : ZMod 2) = parity (cutReducibleTrajectories he u q σ a b) :=
  intCast_integralCutReducible hq ha d σ

end Numbers

variable (o : Manifold.Orientation (𝓡 3) Y) (s : Manifold.VectorFieldClass (𝓡 3) Y)

/-- **Over the field with two elements** the “to” homology is that of the source. -/
theorem isCheckHomology_modTwo (V : ModuleCat.{0} (ZMod 2)[X]) :
    IsCheckHomology o s V ↔ IsCheckHomologyModTwo o s V :=
  Supplements.Monopole.isCheckHomology_zmodTwo_iff

/-- **Over the field with two elements** the “from” cohomology is that of the source. -/
theorem isHatCohomology_modTwo (V : ModuleCat.{0} (ZMod 2)) :
    IsHatCohomology o s V ↔ IsHatCohomologyModTwo o s V :=
  Supplements.Monopole.isHatCohomology_zmodTwo_iff

end ModTwo

section Signs

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

omit [T2Space Y] [CompactSpace Y] in
/-- The equations of a normal border are coordinates of the solutions, whatever the right side. -/
theorem existsUnique_of_isNormalBorder {γ : ℝ → BlownUp Y}
    {β : Border (ExtendedPath Y) (ExtendedPath Y)} (h : IsNormalBorder he u q γ β)
    {f : ExtendedPath Y} (hf : f ∈ weightedPaths Y) (y : Fin β.n → ℝ) :
    ∃! v, v ∈ weightedPaths Y ∧ pathOperator he u q γ (fun _ => 0) v = f ∧ β.Q v = y := by
  obtain ⟨⟨-, -, -, -, h1⟩, h2, -⟩ := h
  obtain ⟨m, n, ψ, Q, M⟩ := β
  obtain rfl : m = 0 := h2
  have e (v : ExtendedPath Y) (c : Fin 0 → ℝ) : Border.extend (pathOperator he u q γ fun _ => 0)
      ψ Q M (v, c) = (f, y) ↔ pathOperator he u q γ (fun _ => 0) v = f ∧ Q v = y := by
    rw [Border.extend, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Matrix.mulVec_empty,
      add_zero, Prod.mk.injEq]
  obtain ⟨⟨v, c⟩, ⟨hv, h⟩, hu⟩ := h1 f hf y
  exact ⟨v, ⟨hv, (e v c).1 h⟩, fun w hw => congrArg Prod.fst (hu (w, c) ⟨hw.1, (e w c).2 hw.2⟩)⟩

open Classical in
/-- The borders that orient the rigid trajectories inside the boundary from `a` to `b`. -/
def IsReducibleBorder (a b : CriticalClass he u q) (γ : ℝ → BlownUp Y)
    (β : Border (ExtendedPath Y) (ExtendedPath Y)) : Prop :=
  if a ∈ stableClasses he u q ∧ b ∈ unstableClasses he u q then
    IsRigidBorder he u q γ β ∧ IsCompleted γ β
  else if a ∈ unstableClasses he u q ∧ b ∈ stableClasses he u q then IsNormalBorder he u q γ β
  else IsRigidBorder he u q γ β ∧ β.m = 0

open Classical in
/-- The borders that orient the trajectories which a section cuts out inside the boundary. -/
def IsReducibleCutBorder (σ : BlownUp Y → ℂ) (a b : CriticalClass he u q) (γ : ℝ → BlownUp Y)
    (β : Border (ExtendedPath Y) (ExtendedPath Y)) : Prop :=
  if a ∈ stableClasses he u q ∧ b ∈ unstableClasses he u q then
    IsPlaneBorder he u q σ γ β ∧ IsCompleted γ β
  else if a ∈ unstableClasses he u q ∧ b ∈ stableClasses he u q then
    IsNormalPlaneBorder he u q σ γ β
  else IsPlaneBorder he u q σ γ β ∧ β.m = 0

end Signs

section Groups

universe w

variable {Y : Type w} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}

/-- Modules isomorphic to the two groups are such groups. -/
theorem groups_congr {R : Type*} [CommRing R] :
    (∀ {V W : ModuleCat.{w} R[X]}, IsCheckHomology o s V → (V ≃ₗ[R[X]] W) →
        IsCheckHomology o s W) ∧
      ∀ {V W : ModuleCat.{w} R}, IsHatCohomology o s V → (V ≃ₗ[R] W) → IsHatCohomology o s W :=
  ⟨fun ⟨hY, e, he, u, q, hd, d, p, σ, ⟨g⟩⟩ f => ⟨hY, e, he, u, q, hd, d, p, σ, ⟨g.trans f⟩⟩,
    fun ⟨hY, e, he, u, q, hd, d, ⟨g⟩⟩ f => ⟨hY, e, he, u, q, hd, d, ⟨g.trans f⟩⟩⟩

/-- **The homology of the “from” complex is a “from” cohomology group** over a principal ideal
domain, as a field or the integers, where the classes are finite in number and the differential
squares to zero. -/
theorem isHatCohomology_of_homology [hY : ConnectedSpace Y] [m : MeasurableSpace Y]
    [hm : BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} (hq : IsFloerDatum o s he u q)
    (d : OrientationData he u q) {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [Finite (CriticalClass he u q)] {V : ModuleCat.{w} R} :
    let k := hatMatrix (irreducibleClasses he u q) (stableClasses he u q)
      (unstableClasses he u q) (fun a b => (integralRigid d a b : R))
      (fun a b => (integralRigidReducible d a b : R))
    (∀ x, matrixEndomorphism k (matrixEndomorphism k x) = 0) → (matrixHomology k ≃ₗ[R] V) →
      IsHatCohomology o s V := by
  intro k hk f
  obtain rfl : m = borel Y := hm.measurable_eq
  obtain ⟨g⟩ := FurtherTheory.nonempty_matrixHomology_transpose hk
  exact ⟨hY, e, he, u, q, hq, d, ⟨g.trans f⟩⟩

omit [T2Space Y] [CompactSpace Y] in
/-- The finite combinations of some critical classes are at most as many as those of points of the
blow-up. -/
theorem mk_classes_le [MeasurableSpace Y] [BorelSpace Y]
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} (G : Set (CriticalClass he u q))
    (R : Type) [CommRing R] : Cardinal.mk (G →₀ R) ≤ Cardinal.mk (BlownUp Y →₀ R) := by
  have hr : Function.Injective fun a : G => (Quot.out a.1).1 := fun a b hab =>
    Subtype.ext ((Function.LeftInverse.injective Quot.out_eq) (Subtype.ext hab))
  exact Cardinal.mk_le_of_injective (Finsupp.mapDomain_injective hr)

/-- **The groups have a bounded size**: they have at most as many elements as there are finite
combinations of points of the blow-up.  So not every module is a group of a spin-c structure. -/
theorem mk_groups_le {R : Type} [CommRing R] :
    (∀ {V : ModuleCat.{w} R[X]}, IsCheckHomology o s V →
        Cardinal.mk V ≤ Cardinal.mk (BlownUp Y →₀ R)) ∧
      ∀ {V : ModuleCat.{w} R}, IsHatCohomology o s V →
        Cardinal.mk V ≤ Cardinal.mk (BlownUp Y →₀ R) := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  refine ⟨fun ⟨_, e, he, u, q, _, d, _, _, ⟨g⟩⟩ => ?_, fun ⟨_, e, he, u, q, _, d, ⟨g⟩⟩ => ?_⟩
  · exact (Cardinal.mk_congr g.symm.toEquiv).le.trans
      ((Cardinal.mk_le_of_surjective (Submodule.mkQ_surjective _)).trans
        ((Cardinal.mk_subtype_le _).trans (mk_classes_le _ R)))
  · exact (Cardinal.mk_congr g.symm.toEquiv).le.trans
      ((Cardinal.mk_le_of_surjective (Submodule.mkQ_surjective _)).trans
        ((Cardinal.mk_subtype_le _).trans (mk_classes_le _ R)))

end Groups

/-- **The integral “to” homology does not depend on the data.** -/
theorem isCheckHomology_unique {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
    {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
    {V V' : ModuleCat.{0} ℤ[X]} (h : IsCheckHomology o s V) (h' : IsCheckHomology o s V') :
    Nonempty (V ≃ₗ[ℤ[X]] V') :=
  have := h.1
  nonempty_linearEquiv_of_isCheckHomology h h'

section Cube

open Function FurtherTheory FurtherTheory.TorusCube

/-- The data that a model on the flat three-torus orients.  Its constant forms flow along the edges
of a cube, and their spinors have the two eigenvalues `1` and `-1`. -/
abbrev CubeOrientation (ν : Fin 3 → ℝ) (β : ℝ) : Type :=
  OrientationData isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)

/-- The critical classes of the model. -/
abbrev CubeClass (ν : Fin 3 → ℝ) (β : ℝ) : Type :=
  CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)

variable {ν : Fin 3 → ℝ} {β : ℝ}

/-- **The two models in formulas.**  At a constant one-form `m`, a radius `r` and a constant unit
spinor `p` the vector field on the blow-up drives the components of `m` between `-1` and `1` and
turns `p` to an eigenvector of `p ↦ i p i`. -/
theorem blownGradient_constant (m : Fin 3 → ℝ) (r κ : ℝ) {p : ℍ[ℝ]} (hp : ‖p‖ = 1) :
    let i : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
    let s := inner ℝ p (i * p * i)
    blownGradient isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
        ⟨fun _ => m, r, fun _ => p⟩ =
      (fun _ k => 2 * (m k ^ 2 - 1), (s + ν ⬝ᵥ m + β) * r, fun _ => i * p * i - s • p) ∧
    blownGradient isLocalFrameOn_torus (torusFrame 0) (RadialCube.radialCube β κ)
        ⟨fun _ => m, r, fun _ => p⟩ =
      (fun _ k => 2 * (m k ^ 2 - 1), (s + β + κ * r ^ 2) * r, fun _ => i * p * i - s • p) := by
  have hi : (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) = unitI := by
    ext <;> simp [unitI, SeibergWitten.imQ]
  rw [hi]
  exact ⟨blownGradient_cubePoint m r hp, RadialCube.blownGradient_radialCube_cubePoint m r hp⟩

/-- **The points, paths and sections of the models in formulas.** -/
theorem model_formulas (m : Fin 3 → ℝ) (k : Fin 3) (r θ t : ℝ) (p x y : ℍ[ℝ])
    (c : BlownUp (FlatTorus 3)) :
    unitI = ⟨0, 1, 0, 0⟩ ∧ cubePoint m r p = ⟨fun _ => m, r, fun _ => p⟩ ∧
      crossPath m k p t = ⟨fun _ => update m k (Real.tanh (2 * t)), 0, fun _ => p⟩ ∧
      TorusCube.turnPath m x y t = ⟨fun _ => m, 0, fun _ =>
        (√(Real.exp (2 * t) + Real.exp (-(2 * t))))⁻¹ • (Real.exp (-t) • x + Real.exp t • y)⟩ ∧
      RadialCube.radialPath θ m p t = ⟨fun _ => m, √(8 * θ * (1 + 2 * θ)) *
        (Real.exp (θ * t) / √(Real.exp (2 * (θ * t)) + Real.exp (-(2 * (θ * t))))), fun _ => p⟩ ∧
      valueSection p c = SeibergWitten.spinorInner ![1, 0, 0] (c.spinor 0) p := by
  refine ⟨?_, rfl, ?_, ?_, rfl, ?_⟩
  · ext <;> simp [unitI, SeibergWitten.imQ]
  · have h : 0 < Real.exp (2 * t) + Real.exp (-(2 * t)) := by positivity
    have h1 : crossForm t = Real.tanh (2 * t) := by
      rw [crossForm, flowUnstable, flowStable, flowNorm, div_pow, div_pow, Real.sq_sqrt h.le,
        Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, ← Real.exp_nat_mul,
        ← Real.exp_nat_mul]
      push_cast
      rw [mul_neg]
      field_simp
    rw [crossPath, h1]
    rfl
  · refine BlownUp.ext rfl rfl (funext fun _ => ?_)
    change flowStable t • x + flowUnstable t • y = _
    rw [flowStable, flowUnstable, flowNorm, smul_add, smul_smul, smul_smul]
    ring_nf
  · rw [valueSection, direction_torus]
    rfl

/-- The class `a` lies at the corner `m` of the cube and has the unit spinor `p` of the eigenvalue
`s`.  It is stable if `s + ν ⬝ m + β` is positive and unstable if this is negative. -/
structure IsAt (a : CubeClass ν β) (m : Fin 3 → ℝ) (s : ℝ) (p : ℍ[ℝ]) : Prop where
  hasRates : HasRates ν β
  sq_eq_one : ∀ j, m j ^ 2 = 1
  norm_eq_one : ‖p‖ = 1
  eigenvector : unitI * p * unitI = s • p
  isRepresentedBy : a.IsRepresentedBy _ _ _ (cubePoint m 0 p)

/-- The trajectory `γ` from the representative of `a` to that of `b` has the sign `σ` for one of the
borders that `B` allows. -/
def HasSignAlong (d : CubeOrientation ν β) (a b : CubeClass ν β)
    (B : (ℝ → BlownUp (FlatTorus 3)) →
      Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3)) → Prop)
    (γ : ℝ → BlownUp (FlatTorus 3)) (σ : ℤ) : Prop :=
  ∃ f, B γ f ∧ IsTrajectorySign isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) γ f
    (d.framing a) (d.framing b) σ

/-- The border whose one equation is the component `k` of the one-form at time zero. -/
def componentBorder (k : Fin 3) :
    Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3)) :=
  ⟨0, 1, fun j => j.elim0, fun u _ => (u 0).2.1 0 k, 0⟩

variable (d : CubeOrientation ν β) {a b c c' : CubeClass ν β} {m : Fin 3 → ℝ} {s : ℝ} {p : ℍ[ℝ]}

/-- A count of one element that is a unit is any of its signs. -/
private theorem signedCount_eq_of_isUnit {α : Type*} {P : α} {R : α → ℤ → Prop} {σ : ℤ}
    (h : IsUnit (signedCount {P} R)) (hσ : R P σ) : signedCount {P} R = σ := by
  by_cases hu : ∃! τ, R P τ
  · exact TorusCube.signedCount_singleton fun τ => ⟨fun hτ => hu.unique hτ hσ, fun hτ => hτ ▸ hσ⟩
  · simp [signedCount, hu] at h

variable {k : Fin 3}

/-- **The count of an edge.**  The signed count of the one trajectory along an edge of the cube is
`1` or `-1`, whatever the kinds of its two ends. -/
theorem isUnit_integralRigidReducible_edge (ha : IsAt a (update m k (-1)) s p)
    (hb : IsAt b (update m k 1) s p) : IsUnit (integralRigidReducible d a b) :=
  isUnit_integralRigidReducible d (k := k) ha.1 ha.2 ha.3 ha.4 (by simpa using ha.5)
    (by simpa using hb.5)

/-- **The value of the count.**  Let the trajectory along the edge join the representatives of the
two classes.  Its count is its sign for any border that orients it, and the opposite between
unstable classes. -/
theorem integralRigidReducible_edge (ha : IsAt a (update m k (-1)) s p)
    (hb : IsAt b (update m k 1) s p) (ha' : d.representative a = cubePoint (update m k (-1)) 0 p)
    (hb' : d.representative b = cubePoint (update m k 1) 0 p)
    {σ : ℤ} (hσ : HasSignAlong d a b (IsReducibleBorder a b) (crossPath m k p) σ) :
    (a ∉ unstableClasses _ _ _ → b ∉ unstableClasses _ _ _ → integralRigidReducible d a b = σ) ∧
      (a ∈ unstableClasses _ _ _ → b ∈ unstableClasses _ _ _ →
        integralRigidReducible d a b = -σ) := by
  obtain ⟨f, hf, hσ⟩ := hσ
  have hp0 : p ≠ 0 := norm_ne_zero_iff.1 (ha.norm_eq_one ▸ one_ne_zero)
  have h1 := isUnit_integralRigidReducible_edge d ha hb
  obtain ⟨h2, h3, h4, h5⟩ := (mem_unparametrisedOrbit_crossPath_iff (m := m) (k := k)
    (γ := crossPath m k p) norm_one hp0 (by rw [phase_one, mul_one])).2 ⟨⟨0, by simp⟩, rfl⟩
  have e1 : crossPath (update m k (-1)) k p = crossPath m k p :=
    funext fun t => by rw [crossPath, crossPath, update_idem]
  have key {B : (ℝ → BlownUp (FlatTorus 3)) →
      Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3)) → Prop}
      (hB : B (crossPath m k p) f) (h : IsUnit (signedCount (rigidReducibleTrajectories
        isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) a b) (d.IsSignOf B a b))) :
      signedCount (rigidReducibleTrajectories isLocalFrameOn_torus (torusFrame 0)
        (cubePerturbation ν β) a b) (d.IsSignOf B a b) = σ := by
    rw [rigidReducibleTrajectories_crossPath (k := k) ha.2 ha.3 ha.4 ha.1 (by simpa using ha.5)
      (by simpa using hb.5), e1] at h ⊢
    exact signedCount_eq_of_isUnit h ⟨_, h2, _, h3, ha' ▸ h4, hb' ▸ h5, f, hB, by
      rwa [← phaseBorder_one (d.framing b)] at hσ⟩
  refine ⟨fun ua ub => ?_, fun ua ub => ?_⟩
  · simp only [integralRigidReducible, IsReducibleBorder, ua, ub, and_false, false_and,
      if_false] at h1 hf ⊢
    exact key hf h1
  · have h6 := mt (TorusCube.mem_stableClasses_iff ha.3 ha.4 ha.5 ha.1).1
      ((TorusCube.mem_unstableClasses_iff ha.3 ha.4 ha.5 ha.1).1 ua).not_gt
    have h7 := mt (TorusCube.mem_stableClasses_iff hb.3 hb.4 hb.5 hb.1).1
      ((TorusCube.mem_unstableClasses_iff hb.3 hb.4 hb.5 hb.1).1 ub).not_gt
    simp only [integralRigidReducible, IsReducibleBorder, ua, ub, h6, h7, and_false, false_and,
      if_false, if_true, IsUnit.neg_iff] at h1 hf ⊢
    rw [key hf h1]

/-- **The direction of time.**  The component `k` of the one-form grows along the edge.  Let the
trajectory join the representatives of two stable classes.  Its count is its sign for the border
whose one equation is that component at time zero.  Between unstable classes it is the opposite. -/
theorem integralRigidReducible_component (ha : IsAt a (update m k (-1)) s p)
    (hb : IsAt b (update m k 1) s p) (ha' : d.representative a = cubePoint (update m k (-1)) 0 p)
    (hb' : d.representative b = cubePoint (update m k 1) 0 p) {σ : ℤ}
    (hσ : IsTrajectorySign isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (crossPath m k p) (componentBorder k) (d.framing a) (d.framing b) σ) :
    (a ∈ stableClasses _ _ _ → b ∈ stableClasses _ _ _ → integralRigidReducible d a b = σ) ∧
      (a ∈ unstableClasses _ _ _ → b ∈ unstableClasses _ _ _ →
        integralRigidReducible d a b = -σ) := by
  have hc : componentBorder k = cubeBorder ![] (fun _ => p) ![(Pi.single k 1, 0)] := by
    refine congrArg₂ (fun ψ Q => (⟨0, 1, ψ, Q, 0⟩ : Border (ExtendedPath (FlatTorus 3)) _))
      (Subsingleton.elim _ _) (funext fun u => funext fun i => ?_)
    rw [Subsingleton.elim i 0]
    simp
  have a1 := TorusCube.mem_stableClasses_iff ha.3 ha.4 ha.5 ha.1
  have a2 := TorusCube.mem_unstableClasses_iff ha.3 ha.4 ha.5 ha.1
  have b1 := TorusCube.mem_stableClasses_iff hb.3 hb.4 hb.5 hb.1
  have b2 := TorusCube.mem_unstableClasses_iff hb.3 hb.4 hb.5 hb.1
  have e1 : crossPath (update m k (-1)) k p = crossPath m k p :=
    funext fun t => by rw [crossPath, crossPath, update_idem]
  obtain ⟨_, hr⟩ := exists_hasRatesAt_cross ν (update m k (-1)) β s k
  rw [update_idem, update_idem] at hr
  have key (h : 0 < (s + ν ⬝ᵥ update m k (-1) + β) * (s + ν ⬝ᵥ update m k 1 + β)) :
      IsRigidBorder isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) (crossPath m k p)
        (componentBorder k) := by
    rw [hc, ← e1]
    exact isRigidBorder_crossPath ha.2 ha.3 ha.4 (fun j => j.elim0) (hr.isSolved h id)
  refine ⟨fun sa sb => ?_, fun ua ub => ?_⟩
  · have h1 := mt a2.1 (a1.1 sa).not_gt
    have h2 := mt b2.1 (b1.1 sb).not_gt
    refine (integralRigidReducible_edge d ha hb ha' hb' ⟨_, ?_, hσ⟩).1 h1 h2
    simpa [IsReducibleBorder, h1, h2] using ⟨key (mul_pos (a1.1 sa) (b1.1 sb)), rfl⟩
  · have h1 := mt a1.1 (a2.1 ua).not_gt
    have h2 := mt b1.1 (b2.1 ub).not_gt
    refine (integralRigidReducible_edge d ha hb ha' hb' ⟨_, ?_, hσ⟩).2 ua ub
    simpa [IsReducibleBorder, h1, h2] using
      ⟨key (mul_pos_of_neg_of_neg (a2.1 ua) (b2.1 ub)), rfl⟩

/-- **The two ways round a face** of the cube cancel, whatever the kinds of its four corners. -/
theorem integralRigidReducible_face {l : Fin 3} (hkl : k ≠ l)
    (ha : IsAt a (update (update m l (-1)) k (-1)) s p)
    (hc : IsAt c (update (update m l (-1)) k 1) s p)
    (hc' : IsAt c' (update (update m l 1) k (-1)) s p)
    (hb : IsAt b (update (update m l 1) k 1) s p) :
    integralRigidReducible d a c * integralRigidReducible d c b +
      integralRigidReducible d a c' * integralRigidReducible d c' b = 0 := by
  have h (x y : ℝ) : update (update (update (update m l (-1)) k (-1)) l x) k y =
      update (update m l x) k y := by
    rw [update_comm hkl.symm, update_idem, update_comm hkl, update_idem, update_comm hkl.symm]
  exact integralRigidReducible_square d ha.1 hkl ha.2 ha.3 ha.4 ((h _ _).symm ▸ ha.5)
    ((h _ _).symm ▸ hc.5) ((h _ _).symm ▸ hc'.5) ((h _ _).symm ▸ hb.5)

/-- **The differential of the reducible complex has square zero**, with all four kinds of
entries. -/
theorem finsum_integralRigidReducible_mul_cube (h0 : HasRates ν β) :
    ∑ᶠ c, integralRigidReducible d a c * integralRigidReducible d c b = 0 :=
  finsum_integralRigidReducible_mul d h0 a b

/-- Where the rate of the spinor does not grow along the edges, no trajectory leaves the boundary.
The count of all trajectories along an edge is then that inside the boundary, `1` or `-1`, from a
stable class, and the opposite from an unstable one. -/
theorem integralRigid_edge (hν : ν ≤ 0) (ha : IsAt a (update m k (-1)) s p)
    (hb : IsAt b (update m k 1) s p) :
    (a ∈ stableClasses _ _ _ → integralRigid d a b = integralRigidReducible d a b) ∧
      (a ∈ unstableClasses _ _ _ → integralRigid d a b = -integralRigidReducible d a b) ∧
      IsUnit (integralRigid d a b) := by
  have a1 := TorusCube.mem_stableClasses_iff ha.3 ha.4 ha.5 ha.1
  have a2 := TorusCube.mem_unstableClasses_iff ha.3 ha.4 ha.5 ha.1
  have b1 := TorusCube.mem_stableClasses_iff hb.3 hb.4 hb.5 hb.1
  have h : ν ⬝ᵥ update m k 1 ≤ ν ⬝ᵥ update m k (-1) := Finset.sum_le_sum fun j _ => by
    refine mul_le_mul_of_nonpos_left ?_ (hν j)
    by_cases hj : j = k <;> simp [hj]
  have h1 (sa : a ∈ stableClasses _ _ _) :
      integralRigid d a b = integralRigidReducible d a b := by
    rw [integralRigid]
    split_ifs with h2
    · rfl
    have ua := fun ua => (a1.1 sa).not_gt (a2.1 ua)
    rw [integralRigidReducible, if_neg h2, if_neg fun h => ua h.1, if_neg ua,
      rigidTrajectories_eq hν ha.1]
  have h2 (ua : a ∈ unstableClasses _ _ _) :
      integralRigid d a b = -integralRigidReducible d a b := by
    have sa := fun sa => (a1.1 sa).not_gt (a2.1 ua)
    have sb := fun sb => (b1.1 sb).not_gt (by linarith [a2.1 ua])
    rw [integralRigid, if_neg fun h => sa h.1, integralRigidReducible, if_neg fun h => sa h.1,
      if_neg fun h => sb h.2, if_pos ua, neg_neg, rigidTrajectories_eq hν ha.1]
  refine ⟨h1, h2, ?_⟩
  have h3 := isUnit_integralRigidReducible_edge d ha hb
  have h4 := ha.1 _ s ha.2 (sq_eq_one_of_unitI (norm_ne_zero_iff.1 (ha.3 ▸ one_ne_zero)) ha.4)
  obtain h4 | h4 := lt_or_gt_of_ne h4
  · exact h2 (a2.2 h4) ▸ h3.neg
  · exact h1 (a1.2 h4) ▸ h3

section Turns

variable {x y : ℍ[ℝ]} (σ : {σ : BlownUp (FlatTorus 3) → ℂ //
    IsGenericSection isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) 0 σ})
  (hσ : σ.1 = valueSection (x - y)) (ha : IsAt a m 1 x) (hb : IsAt b m (-1) y)
include hσ ha hb

omit hσ in
/-- No turn leads from an unstable to a stable class. -/
private theorem not_unstable_and_stable : ¬(a ∈ unstableClasses _ _ _ ∧ b ∈ stableClasses _ _ _) :=
  fun h => by
    linarith [(TorusCube.mem_unstableClasses_iff ha.3 ha.4 ha.5 ha.1).1 h.1,
      (TorusCube.mem_stableClasses_iff hb.3 hb.4 hb.5 hb.1).1 h.2]

/-- **The count of a turn.**  Over a corner of the cube the trajectories from the higher to the
lower eigenvalue of the spinor fill a plane.  The section that pairs the value of the spinor at the
origin with `x - y` vanishes on one of them.  It counts `1` or `-1`, whatever the kinds of its
ends. -/
theorem isUnit_integralCutReducible_turn : IsUnit (integralCutReducible d σ a b) :=
  TorusCube.isUnit_integralCutReducible d σ hσ (ha.4.trans (one_smul _ _))
    (hb.4.trans (neg_one_smul _ _)) ha.3 hb.3 ha.1 ha.2 ha.5 hb.5

/-- **The value of the count.**  Let this trajectory join the representatives of the two classes.
Unless it leads from a stable to an unstable class, its count is its sign for any border that the
section orients. -/
theorem integralCutReducible_turn (ha' : d.representative a = cubePoint m 0 x)
    (hb' : d.representative b = cubePoint m 0 y)
    (hab : ¬(a ∈ stableClasses _ _ _ ∧ b ∈ unstableClasses _ _ _))
    {τ : ℤ} (hτ : HasSignAlong d a b (IsReducibleCutBorder σ a b) (TorusCube.turnPath m x y) τ) :
    integralCutReducible d σ a b = τ := by
  obtain ⟨f, hf, hτ⟩ := hτ
  have hx0 : x ≠ 0 := norm_ne_zero_iff.1 (ha.norm_eq_one ▸ one_ne_zero)
  have hy0 : y ≠ 0 := norm_ne_zero_iff.1 (hb.norm_eq_one ▸ one_ne_zero)
  have h1 := isUnit_integralCutReducible_turn d σ hσ ha hb
  obtain ⟨h2, h3, h4, h5⟩ := (mem_gaugeOrbit_turnPath_iff (m := m)
    (γ := TorusCube.turnPath m x y) norm_one hx0 hy0 (by rw [phase_one, mul_one])).2 ⟨rfl, rfl⟩
  simp only [integralCutReducible, IsReducibleCutBorder, hab, not_unstable_and_stable ha hb,
    if_false] at h1 hf ⊢
  rw [hσ, cutReducibleTrajectories_turnPath (ha.4.trans (one_smul _ _))
    (hb.4.trans (neg_one_smul _ _)) ha.3 hb.3 ha.1 ha.2 ha.5 hb.5] at h1 ⊢
  exact signedCount_eq_of_isUnit h1 ⟨_, h2, _, h3, ha' ▸ h4, hb' ▸ h5, f, hσ ▸ hf, by
    rwa [← phaseBorder_one (d.framing b)] at hτ⟩

/-- Where no trajectory leaves the boundary the count of all trajectories that the section cuts out
is that of those inside the boundary, `1` or `-1`. -/
theorem integralCut_turn (hν : ν ≤ 0) : integralCut d σ a b = integralCutReducible d σ a b ∧
    IsUnit (integralCut d σ a b) := by
  rw [integralCut_eq d σ hν ha.1 (not_unstable_and_stable ha hb)]
  exact ⟨rfl, isUnit_integralCutReducible_turn d σ hσ ha hb⟩

/-- **The map commutes with the differential** of the reducible complex. -/
theorem finsum_integralCutReducible_comm_cube (c c' : CubeClass ν β) :
    ∑ᶠ i, integralRigidReducible d c i * integralCutReducible d σ i c' =
      ∑ᶠ i, integralCutReducible d σ c i * integralRigidReducible d i c' :=
  finsum_integralCutReducible_comm d σ hσ (ha.4.trans (one_smul _ _))
    (hb.4.trans (neg_one_smul _ _)) ha.3 hb.3 ha.1 c c'

end Turns

open RadialCube in
/-- **The count of an irreducible trajectory.**  A second model has oriented classes, and a
trajectory that leaves an unstable one for an irreducible one counts `1` or `-1`. -/
theorem exists_isUnit_integralRigid_irreducible {θ : ℝ} (hθ : 0 < θ) (h1 : θ ≤ 1 / 64) :
    Nonempty (OrientationData isLocalFrameOn_torus (torusFrame 0)
      (radialCube (offset θ) (coupling θ))) ∧
    ∃ a ∈ unstableClasses isLocalFrameOn_torus (torusFrame 0) (radialCube (offset θ) (coupling θ)),
    ∃ b ∈ irreducibleClasses isLocalFrameOn_torus (torusFrame 0)
        (radialCube (offset θ) (coupling θ)),
      ∀ d : OrientationData isLocalFrameOn_torus (torusFrame 0)
        (radialCube (offset θ) (coupling θ)), IsUnit (integralRigid d a b) :=
  exists_isUnit_integralRigid hθ h1

/-- The border whose one equation is the product of the spinor with `p` at time zero. -/
def spinorBorder (p : ℍ[ℝ]) : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3)) :=
  ⟨0, 1, fun j => j.elim0, fun u _ => inner ℝ p ((u 0).2.2 0), 0⟩

open RadialCube in
/-- **The direction of time** for the irreducible trajectory.  The product of the spinor with `p`
grows along it.  Let it join the representatives of the two classes.  Its count is its sign for the
border whose one equation is that product at time zero. -/
theorem integralRigid_irreducible {θ : ℝ} (hθ : 0 < θ) (h1 : θ ≤ 1 / 64)
    (d : OrientationData isLocalFrameOn_torus (torusFrame 0) (radialCube (offset θ) (coupling θ)))
    {a b : CriticalClass isLocalFrameOn_torus (torusFrame 0) (radialCube (offset θ) (coupling θ))}
    {m : Fin 3 → ℝ} {p : ℍ[ℝ]} (hm : ∀ j, m j ^ 2 = 1) (hp : ‖p‖ = 1)
    (hs : unitI * p * unitI = -p) (ha : d.representative a = cubePoint m 0 p)
    (hb : d.representative b = cubePoint m (finalRadius θ) p) {σ : ℤ}
    (hσ : IsTrajectorySign isLocalFrameOn_torus (torusFrame 0) (radialCube (offset θ) (coupling θ))
      (RadialCube.radialPath θ m p) (spinorBorder p) (d.framing a) (d.framing b) σ) :
    integralRigid d a b = σ := by
  have ra := ha ▸ (d.isOrientation a).1
  have rb := hb ▸ (d.isOrientation b).1
  have hc : spinorBorder p = cubeBorder ![] (fun _ => p) ![(0, p)] := by
    refine congrArg₂ (fun ψ Q => (⟨0, 1, ψ, Q, 0⟩ : Border (ExtendedPath (FlatTorus 3)) _))
      (Subsingleton.elim _ _) (funext fun u => funext fun i => ?_)
    rw [Subsingleton.elim i 0]
    simp
  have h2 := isUnit_integralRigid hθ hp hs ra h1 hm rb d
  have h3 : ¬ (a ∈ stableClasses isLocalFrameOn_torus (torusFrame 0)
      (radialCube (offset θ) (coupling θ)) ∧ b ∈ unstableClasses isLocalFrameOn_torus (torusFrame 0)
        (radialCube (offset θ) (coupling θ))) := fun h =>
    (mem_unstableClasses_and_notMem_stableClasses hθ hp hs ra).2 h.1
  rw [integralRigid, if_neg h3, rigidTrajectories_eq hθ hm hp hs (by linarith) ra rb] at h2 ⊢
  obtain ⟨t0, t1⟩ := tendsto_radius hθ
  have h4 (r : ℝ) : (cubePoint m r p).gauge (e := torusFrame (d := 3)) isLocalFrameOn_torus
      (torusFrame 0) (fun _ => 1) = cubePoint m r p := by
    rw [gauge_cubePoint, phase_one, mul_one]
  have h5 := FurtherProofs.MonopoleKnot.const_mem_gaugeGroup (Y := FlatTorus 3) (z := 1) norm_one
  refine signedCount_eq_of_isUnit h2 ⟨RadialCube.radialPath θ m p,
    ⟨0, fun _ => 1, h5, funext fun t => ?_⟩, fun _ => 1, h5, ?_, ?_, _,
    ⟨hc ▸ isRigidBorder_radialPath hθ hp hs h1 hm, rfl⟩, ?_⟩
  · simp only [add_zero]
    exact (h4 _).symm
  · exact ha ▸ tendsToPoint_cubePoint tendsto_const_nhds t0 tendsto_const_nhds
  · rw [hb, h4]
    exact tendsToPoint_cubePoint tendsto_const_nhds t1 tendsto_const_nhds
  · rwa [← phaseBorder_one (d.framing b)] at hσ

end Cube

section Product

open FurtherProofs.PropertyP (IsCircleMap)

variable {S Y : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  (o : Manifold.Orientation (𝓡 3) Y) {g : ℕ} (hS : Surface.IsOfType S g 0 0) {η : Y → ℂ}
  {f : S × ℝ → Y} (hη : IsCircleMap η) (hf : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f)
  (hper : ∀ p t, f (p, t + 1) = f (p, t)) (hbij : BijOn f (univ ×ˢ Ico 0 1) univ)
  (hηf : ∀ p t, η (f (p, t)) = Complex.exp (2 * Real.pi * t * .I))
include hS hη hf hper hbij hηf

/-- **The product of a closed surface of genus at least two and the circle** has data with a single
critical class.  It is irreducible and has an orientation, and no rigid trajectory leads back to
it. -/
theorem exists_orientationData_product (hg : 2 ≤ g) :
    ∃ (s : Manifold.VectorFieldClass (𝓡 3) Y) (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x)
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y) (_ : IsFloerDatum o s he u q)
      (d : OrientationData he u q) (a : CriticalClass he u q),
        irreducibleClasses he u q = {a} ∧ (∀ b, b = a) ∧ integralRigid d a a = 0 := by
  obtain ⟨s, e, he, u, q, -, hq, ⟨d⟩, -, hi, a, ha, h0⟩ :=
    FurtherTheory.exists_isFloerDatum_product o hS hη hf hper hbij hηf hg
  refine ⟨s, e, he, u, q, hq, d, a, ?_, ha, ?_⟩
  · rw [FurtherProofs.MonopoleKnot.irreducibleClasses_eq_univ hi]
    exact (eq_univ_of_forall ha).symm
  · rw [integralRigid, FurtherProofs.MonopoleKnot.stableClasses_eq_empty hi,
      FurtherProofs.MonopoleKnot.unstableClasses_eq_empty hi, h0, signedCount]
    simp

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- **Its groups have rank one** in the spin-c structures whose first Chern class has the value
`2g - 2` on the surface, with coefficients in any ring. -/
theorem exists_groups_product (hg : 2 ≤ g) :
    ∃ s : Manifold.VectorFieldClass (𝓡 3) Y, HasChernValue o s η (2 * g - 2) ∧
      ∀ (R : Type) [CommRing R], IsHatCohomology o s (ModuleCat.of R R) ∧
        ∃ V : ModuleCat.{0} R[X], IsCheckHomology o s V ∧ Nonempty (V ≃+ R) :=
  FurtherTheory.exists_isCheckHomology_product o hS hη hf hper hbij hηf hg

end Product

section Sphere

variable (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  (s : Manifold.VectorFieldClass (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  (R : Type) [CommRing R]

/-- **The “to” homology of the three-sphere is a tower**: it has a generator for each natural
number, and `U` takes each generator to the one before and the first one to zero. -/
theorem isCheckHomology_threeSphere : IsCheckHomology o s (ModuleCat.of R[X]
    (Module.AEval' (Finsupp.lcomapDomain (M := R) (R := R) Nat.succ Nat.succ_injective))) :=
  isCheckHomology_sphere o s R

/-- **The integral “to” homology of the three-sphere** is the tower and nothing else: it does not
depend on the data. -/
theorem isCheckHomology_threeSphere_iff (V : ModuleCat ℤ[X]) : IsCheckHomology o s V ↔
    Nonempty (V ≃ₗ[ℤ[X]] Module.AEval' (Finsupp.lcomapDomain (M := ℤ) (R := ℤ) Nat.succ
      Nat.succ_injective)) := by
  have h := isCheckHomology_threeSphere o s ℤ
  exact ⟨fun hV => isCheckHomology_unique hV h, fun ⟨f⟩ => groups_congr.1 h f.symm⟩

/-- **The “from” cohomology of the three-sphere** has a generator for each natural number. -/
theorem isHatCohomology_threeSphere : IsHatCohomology o s (ModuleCat.of R (ℕ →₀ R)) :=
  isHatCohomology_sphere o s R

end Sphere

section Classes

open Metric

/-- **Data on the three-sphere with `k` irreducible classes**, for `k = 0, 1`.  The boundary stable
classes are `M 1`, `M 2`, … and the boundary unstable ones `M 0`, `M (-1)`, ….  Inside the boundary no
trajectory is rigid, and a section cuts out trajectories only from a number to the one before.  None
that counts leads from an irreducible class to a generator.  In both cases the integral “to” homology
is the tower. -/
theorem exists_classes_threeSphere (k : ℕ) (hk : k ≤ 1) :
    letI : MeasurableSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := borel _
    haveI : BorelSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⟨rfl⟩
    ∃ (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (s : Manifold.VectorFieldClass (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (e : Fin 3 → (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → TangentSpace (𝓡 3) x)
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      (u : (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → TangentSpace (𝓡 3) x)
      (q : Field (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
        Field (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      IsFloerDatum o s he u q ∧ Nonempty (OrientationData he u q) ∧
      (∃ (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (σ : {σ : BlownUp (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → ℂ //
          IsGenericSection he u q p σ})
        (M : ℤ → CriticalClass he u q), Function.Injective M ∧
        (irreducibleClasses he u q).encard = k ∧ stableClasses he u q = M '' Ioi 0 ∧
        unstableClasses he u q = M '' Iic 0 ∧
        (∀ x y, rigidReducibleTrajectories he u q x y = ∅) ∧
        (∀ i j, i ≠ j + 1 → cutReducibleTrajectories he u q σ (M i) (M j) = ∅) ∧
        ∀ x ∈ irreducibleClasses he u q, ∀ y ∈ irreducibleClasses he u q ∪ stableClasses he u q,
          rigidTrajectories he u q x y = ∅ ∧ cutTrajectories he u q σ x y = ∅) ∧
      ∀ V : ModuleCat ℤ[X], IsCheckHomology o s V → Nonempty (V ≃ₗ[ℤ[X]]
        Module.AEval' (Finsupp.lcomapDomain (M := ℤ) (R := ℤ) Nat.succ Nat.succ_injective)) := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  obtain ⟨q, a, h⟩ := exists_hasOneZero_sphere
  obtain ⟨o, s, e, he, u, q, hd, hd', h'⟩ := h.exists_classes hk
  exact ⟨o, s, e, he, u, q, hd, hd', h', fun V => (isCheckHomology_threeSphere_iff o s V).1⟩

end Classes

section Empty

variable (o : Manifold.Orientation (𝓡 3) EmptyThreeManifold)
  (s : Manifold.VectorFieldClass (𝓡 3) EmptyThreeManifold)

/-- The empty manifold has no groups: they are those of a connected manifold. -/
theorem not_isCheckHomology_empty {R : Type*} [CommRing R] :
    (∀ V : ModuleCat.{0} R[X], ¬ IsCheckHomology o s V) ∧
      ∀ V : ModuleCat.{0} R, ¬ IsHatCohomology o s V :=
  ⟨fun _ ⟨h, _⟩ => isEmptyElim h.toNonempty.some, fun _ ⟨h, _⟩ => isEmptyElim h.toNonempty.some⟩

end Empty

open Classical in
/-- The fields and perturbations of the next two tests in formulas. -/
theorem field_formulas (u : (x : FlatTorus 3) → TangentSpace (𝓡 3) x) (x : Field (FlatTorus 3))
    (μ : ℝ) (y : FlatTorus 3) (k : Fin 3) :
    let i : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
    torusFrame k y = EuclideanSpace.single k (1 : ℝ) ∧
      (jumpField y = if y = 0 then torusFrame 0 y else torusFrame 1 y) ∧
      driftOf u x = (fun y k => 1 - (gradient isLocalFrameOn_torus u 0 x).1 y k, 0) ∧
      torusPerturbation μ x =
        (fun _ k => Real.sin ((∫ y, x.1 y k ∂frameVolume (torusFrame (d := 3))) / 2),
          fun y => μ • (i * x.2 y * i)) := by
  rw [← show unitI = (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) by ext <;> simp [unitI, SeibergWitten.imQ]]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Orientation data are data of a smooth field without zeros.  Where no point is critical, and so
nothing has to be oriented, the first field of the torus has them, and the zero field and a field
with a jump have none. -/
theorem orientationData_fields :
    Nonempty (OrientationData isLocalFrameOn_torus (torusFrame 0) (driftOf (torusFrame 0))) ∧
      IsEmpty (OrientationData isLocalFrameOn_torus 0 (driftOf 0)) ∧
      IsEmpty (OrientationData isLocalFrameOn_torus jumpField (driftOf jumpField)) :=
  ⟨⟨contMDiff_torusFrame 0,
      fun x => (isLocalFrameOn_torus.linearIndependent (mem_univ x)).ne_zero 0,
      (isEmpty_criticalClass_driftOf _).elim, (isEmpty_criticalClass_driftOf _).elim,
      (isEmpty_criticalClass_driftOf _).elim⟩,
    ⟨fun d => d.field_ne_zero 0 rfl⟩, ⟨fun d => not_contMDiff_jumpField d.contMDiff_field⟩⟩

/-- Not every border orients a class: no equation of an orientation is trivial. -/
theorem framing_row_ne_zero
    (d : OrientationData isLocalFrameOn_torus (torusFrame 0) (torusPerturbation 1))
    (a : CriticalClass isLocalFrameOn_torus (torusFrame 0) (torusPerturbation 1))
    (i : Fin (d.framing a).n) :
    (∃ v, (d.framing a).Q v i ≠ 0) ∨ (d.framing a).M i ≠ 0 := by
  by_contra! h
  have h0 : (0 : ExtendedPath (FlatTorus 3)) ∈ weightedPaths (FlatTorus 3) :=
    ⟨contMDiff_const, ⟨contMDiff_const, contMDiff_const⟩, ⟨1, one_pos, 0, by simp⟩,
      fun _ _ => ⟨0, by simp⟩⟩
  obtain ⟨x, ⟨-, hx⟩, -⟩ := (d.isOrientation a).2.2.2.2.2 0 h0 (Pi.single i 1)
  have h1 := congrFun (congrArg Prod.snd hx) i
  simp [Border.extend, h.1, Matrix.mulVec, h.2] at h1

section Pillow

open SeibergWitten Homology.Sanity
open Count.Sanity (evalSection)

variable [MeasurableSpace (FlatTorus 3)] [BorelSpace (FlatTorus 3)]

/-- Without critical classes there is one choice of orientation data. -/
def pillowOrientationData :
    OrientationData (isLocalFrameOn_torusFrame (d := 3)) pillowField 0 where
  contMDiff_field := isFloerDatum_pillow.2.2.1
  field_ne_zero := isFloerDatum_pillow.2.1.choose.2.1
  representative a := isEmpty_criticalClass_pillow.elim a
  isRepresentedBy a := isEmpty_criticalClass_pillow.elim a
  orientation a := isEmpty_criticalClass_pillow.elim a

omit [MeasurableSpace (FlatTorus 3)] [BorelSpace (FlatTorus 3)] in
/-- **The “to” homology of the pillowcase structure of the three-torus vanishes**, and so does the
“from” cohomology with any coefficients. -/
theorem isCheckHomology_isHatCohomology_pillow :
    IsCheckHomology (FlatTorus.orientation 3) pillowClass (ModuleCat.of ℤ[X] PUnit) ∧
      ∀ {R : Type} [CommRing R],
        IsHatCohomology (FlatTorus.orientation 3) pillowClass (ModuleCat.of R PUnit) := by
  obtain ⟨p⟩ : Nonempty (FlatTorus 3) := inferInstance
  let : MeasurableSpace (FlatTorus 3) := borel _
  have : BorelSpace (FlatTorus 3) := ⟨rfl⟩
  have := isEmpty_criticalClass_pillow
  have : ConnectedSpace (FlatTorus 3) := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 3)))
  refine ⟨⟨inferInstance, torusFrame, isLocalFrameOn_torusFrame, pillowField, 0,
    isFloerDatum_pillow, pillowOrientationData, p, ⟨_, isGenericSection_pillow p⟩, ⟨?_⟩⟩,
    fun {R} _ => ⟨inferInstance, torusFrame, isLocalFrameOn_torusFrame, pillowField, 0,
      isFloerDatum_pillow, pillowOrientationData, ⟨?_⟩⟩⟩
  · have := subsingleton_matrixModuleHomology (R := ℤ)
      (G := ↥(irreducibleClasses (isLocalFrameOn_torusFrame (d := 3)) pillowField 0 ∪
        stableClasses (isLocalFrameOn_torusFrame (d := 3)) pillowField 0))
    exact LinearEquiv.ofSubsingleton _ _
  · have := subsingleton_matrixHomology (R := R)
      (G := ↥(irreducibleClasses (isLocalFrameOn_torusFrame (d := 3)) pillowField 0 ∪
        unstableClasses (isLocalFrameOn_torusFrame (d := 3)) pillowField 0))
    exact LinearEquiv.ofSubsingleton _ _

end Pillow

end MonopoleFloer.IntegralHomology.Sanity

end
