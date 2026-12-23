/-
Tests for the differential of a homomorphism to the points of an affine group scheme.
-/
import Canon.ClassicalLanglands.AdjointRepresentation
import Canon.Lemmas.Lie.ComplexificationDifferential.GeneralLinear
import Canon.Lie.ComplexificationDifferential
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Tests for differentials at the identity

* The units of `ℂ`, a real Lie group of dimension two, map to the points of the multiplicative
  group.  The differential takes the tangent vector `c` to the derivation with value `n c` at `tⁿ`.
  After conjugation or inversion it takes `c` to the one of `conj c` or `-c`.
* The invertible matrices are the points of `GL_n`.  The differential takes a matrix to the
  derivation with its entries as values at the coordinates, and a bracket to the commutator.
* Existence and uniqueness, the chain rule for homomorphisms of Lie groups before and of affine
  groups after `ι`, and compatibility with brackets.
-/

noncomputable section

namespace ComplexificationDifferentialSanity

open scoped Manifold ContDiff ComplexConjugate
open MultiplicativeGroup

/-- The differential of `u ↦ (tⁿ ↦ uⁿ)` takes `c` to `tⁿ ↦ n c`. -/
theorem isDifferential_units : HopfAlgebra.IsDifferential 𝓘(ℝ, ℂ) pointHom tangentMap :=
  hasMFDerivAt_pointHom

/-- A homomorphism has at most one differential. -/
theorem isDifferential_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*}
    [TopologicalSpace M] {I : ModelWithCorners ℝ E M} {G : Type*} [TopologicalSpace G]
    [ChartedSpace M G] [Group G] {H : Type*} [CommRing H] [HopfAlgebra ℂ H]
    {ι : G →* WithConv (H →ₐ[ℂ] ℂ)}
    {δ δ' : GroupLieAlgebra I G →ₗ[ℝ] HopfAlgebra.PointDerivation ℂ H}
    (h : HopfAlgebra.IsDifferential I ι δ) (h' : HopfAlgebra.IsDifferential I ι δ') : δ = δ' :=
  LinearMap.ext fun Z => HopfAlgebra.PointDerivation.ext fun f => by
    obtain ⟨D, hD, e⟩ := h f
    obtain ⟨D', hD', e'⟩ := h' f
    rw [e Z, e' Z, hasMFDerivAt_unique hD hD']

/-- Every homomorphism along which all functions pull back to functions differentiable at the
identity has a differential: the derivative satisfies the Leibniz rule, as `ι 1` is the counit. -/
theorem exists_isDifferential {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*}
    [TopologicalSpace M] {I : ModelWithCorners ℝ E M} {G : Type*} [TopologicalSpace G]
    [ChartedSpace M G] [Group G] {H : Type*} [CommRing H] [HopfAlgebra ℂ H]
    (ι : G →* WithConv (H →ₐ[ℂ] ℂ))
    (hι : ∀ f : H, MDifferentiableAt I 𝓘(ℝ, ℂ) (fun h : G => (ι h).ofConv f) 1) :
    ∃ δ, HopfAlgebra.IsDifferential I ι δ := by
  let D : H → (E →L[ℝ] ℂ) := fun f => mfderiv I 𝓘(ℝ, ℂ) (fun h : G => (ι h).ofConv f) 1
  have hD : ∀ f, HasMFDerivAt I 𝓘(ℝ, ℂ) (fun h : G => (ι h).ofConv f) 1 (D f) :=
    fun f => (hι f).hasMFDerivAt
  have hone : ∀ f : H, (ι 1).ofConv f = Coalgebra.counit (R := ℂ) f := fun f => by
    rw [map_one, AlgHom.convOne_apply]
    rfl
  have hadd : ∀ a b, D (a + b) = D a + D b := fun a b => by
    refine hasMFDerivAt_unique (hD (a + b)) ?_
    have e : (fun h : G => (ι h).ofConv (a + b)) =
        (fun h : G => (ι h).ofConv a) + fun h : G => (ι h).ofConv b :=
      funext fun h => map_add _ a b
    rw [e]
    exact (hD a).add (hD b)
  have hmul : ∀ (a b : H) (Z : E),
      D (a * b) Z = (ι 1).ofConv a * D b Z + (ι 1).ofConv b * D a Z := fun a b Z => by
    have e : (fun h : G => (ι h).ofConv (a * b)) =
        (fun h : G => (ι h).ofConv a) * fun h : G => (ι h).ofConv b :=
      funext fun h => map_mul _ a b
    have h1 := hD (a * b)
    rw [e] at h1
    have h2 := hasMFDerivAt_unique h1 ((hD a).mul (hD b))
    exact congrArg (fun L : E →L[ℝ] ℂ => L Z) h2
  have hsmul : ∀ (c : ℂ) (a : H) (Z : E), D (c • a) Z = c * D a Z := fun c a Z => by
    have h0 : D (algebraMap ℂ H c) Z = 0 := by
      have e : (fun h : G => (ι h).ofConv (algebraMap ℂ H c)) = fun _ : G => c :=
        funext fun h => (ι h).ofConv.commutes c
      have h1 := hD (algebraMap ℂ H c)
      rw [e] at h1
      rw [hasMFDerivAt_unique h1 (hasMFDerivAt_const c 1)]
      rfl
    rw [Algebra.smul_def, hmul, h0, mul_zero, add_zero]
    exact congrArg (· * D a Z) ((ι 1).ofConv.commutes c)
  refine ⟨{
    toFun := fun Z => HopfAlgebra.PointDerivation.mk
      { toFun := fun f => D f Z
        map_add' := fun a b => by rw [hadd]; rfl
        map_smul' := fun c a => hsmul c a Z } fun a b => by
          refine (hmul a b Z).trans ?_
          rw [hone, hone]
          exact congrArg _ (mul_comm _ _)
    map_add' := fun Z W => HopfAlgebra.PointDerivation.ext fun f => by
      rw [map_add]
      exact (D f).map_add Z W
    map_smul' := fun r Z => HopfAlgebra.PointDerivation.ext fun f => by
      exact (D f).map_smul r Z }, fun f => ⟨D f, hD f, fun Z => rfl⟩⟩

section Properties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  {I : ModelWithCorners ℝ E M} {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G]
  {H : Type*} [CommRing H] [HopfAlgebra ℂ H] {ι : G →* WithConv (H →ₐ[ℂ] ℂ)}
  {δ : GroupLieAlgebra I G →ₗ[ℝ] HopfAlgebra.PointDerivation ℂ H}

/-- **Chain rule.**  If `κ` is `ι` followed by the homomorphism of affine groups given by the map
`φ` of Hopf algebras, then its differential is that of `ι` followed by that of the homomorphism. -/
theorem isDifferential_comp_bialgHom {H' : Type*} [CommRing H'] [HopfAlgebra ℂ H']
    (h : HopfAlgebra.IsDifferential I ι δ) (φ : H' →ₐc[ℂ] H) {κ : G →* WithConv (H' →ₐ[ℂ] ℂ)}
    (hκ : ∀ g f, (κ g).ofConv f = (ι g).ofConv (φ f)) :
    HopfAlgebra.IsDifferential I κ
      ((HopfAlgebra.PointDerivation.map φ).toLinearMap.restrictScalars ℝ ∘ₗ δ) := fun f => by
  obtain ⟨D, hD, e⟩ := h (φ f)
  exact ⟨D, hD.congr_of_eventuallyEq (.of_forall fun g => hκ g f), e⟩

/-- **Chain rule.**  The differential of `ι` after a homomorphism `f` of Lie groups is that of `ι`
after the derivative of `f`. -/
theorem isDifferential_comp_monoidHom {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {M' : Type*} [TopologicalSpace M'] {I' : ModelWithCorners ℝ E' M'} {G' : Type*}
    [TopologicalSpace G'] [ChartedSpace M' G'] [Group G'] (h : HopfAlgebra.IsDifferential I ι δ)
    {f : G' →* G} {L : GroupLieAlgebra I' G' →L[ℝ] GroupLieAlgebra I G}
    (hf : HasMFDerivAt I' I f 1 L) :
    HopfAlgebra.IsDifferential I' (ι.comp f) (δ ∘ₗ L.toLinearMap) := fun p => by
  obtain ⟨D, hD, e⟩ := h p
  have hD' : HasMFDerivAt I 𝓘(ℝ, ℂ) (fun g : G => (ι g).ofConv p) (f 1) D := by
    rw [map_one]
    exact hD
  exact ⟨_, hD'.comp (1 : G') hf, fun Z => e (L Z)⟩

/-- The differential of a smooth homomorphism preserves brackets. -/
theorem isDifferential_lie [FiniteDimensional ℝ E] [BoundarylessManifold I G] [LieGroup I ∞ G]
    (h : HopfAlgebra.IsDifferential I ι δ)
    (hι : ∀ f : H, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun g : G => (ι g).ofConv f)
    (Z W : GroupLieAlgebra I G) : δ ⁅Z, W⁆ = ⁅δ Z, δ W⁆ :=
  h.map_lie hι Z W

end Properties

section GeneralLinear

open GeneralLinearPoints SatakeTheory.RankOne.HopfAlgebra SatakeTheory.RankOne.Module.GeneralLinearBasis
open SatakeTheory.RankOne.HopfAlgebra.GeneralLinearQuotient (entry)
open scoped Matrix.Norms.L2Operator

/-- The invertible matrices, mapped to the points of `GL_n`, have a differential. -/
theorem exists_isDifferential_generalLinear (n : ℕ) :
    ∃ δ, HopfAlgebra.IsDifferential 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)
      (GeneralLinearPoints.pointHom n) δ :=
  exists_isDifferential _ fun f => (contMDiff_pointHom f).mdifferentiableAt (by simp)

variable {n : ℕ} {δ : GroupLieAlgebra 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)
    (Matrix (Fin n) (Fin n) ℂ)ˣ →ₗ[ℝ] HopfAlgebra.PointDerivation ℂ (CoordRing ℂ n)}
  (h : HopfAlgebra.IsDifferential 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)
    (GeneralLinearPoints.pointHom n) δ)

include h

/-- The values of the differential at the coordinates of `GL_n` are the entries of the matrix. -/
theorem isDifferential_generalLinear_entry
    (Z : GroupLieAlgebra 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (i j : Fin n) : HopfAlgebra.PointDerivation.toForm ℂ (CoordRing ℂ n) (δ Z) (entry ℂ n i j) =
      (show Matrix (Fin n) (Fin n) ℂ from Z) i j :=
  toForm_entry h Z i j

/-- The bracket of the Lie group `GL(n, ℂ)` goes to the commutator `ZW - WZ` of matrices. -/
theorem isDifferential_generalLinear_lie
    (Z W : GroupLieAlgebra 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (i j : Fin n) :
    HopfAlgebra.PointDerivation.toForm ℂ (CoordRing ℂ n) (δ ⁅Z, W⁆) (entry ℂ n i j) =
      ((show Matrix (Fin n) (Fin n) ℂ from Z) * (show Matrix (Fin n) (Fin n) ℂ from W) -
        (show Matrix (Fin n) (Fin n) ℂ from W) * show Matrix (Fin n) (Fin n) ℂ from Z) i j :=
  toForm_lie_entry h Z W i j

omit h in
/-- The differential takes the determinant of `GL_2` to the trace. -/
theorem isDifferential_generalLinear_det
    {δ : GroupLieAlgebra 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (Matrix (Fin 2) (Fin 2) ℂ)ˣ →ₗ[ℝ]
      HopfAlgebra.PointDerivation ℂ (CoordRing ℂ 2)}
    (h : HopfAlgebra.IsDifferential 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
      (GeneralLinearPoints.pointHom 2) δ)
    (Z : GroupLieAlgebra 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (Matrix (Fin 2) (Fin 2) ℂ)ˣ) :
    HopfAlgebra.PointDerivation.toForm ℂ (CoordRing ℂ 2) (δ Z)
      (entry ℂ 2 0 0 * entry ℂ 2 1 1 - entry ℂ 2 0 1 * entry ℂ 2 1 0) =
        Matrix.trace (show Matrix (Fin 2) (Fin 2) ℂ from Z) := by
  rw [map_sub, HopfAlgebra.PointDerivation.toForm_mul, HopfAlgebra.PointDerivation.toForm_mul,
    toForm_entry h, toForm_entry h, toForm_entry h, toForm_entry h, counit_entry, counit_entry,
    counit_entry, counit_entry, Matrix.trace_fin_two]
  simp
  ring

end GeneralLinear

/-- The trivial homomorphism has differential zero. -/
theorem isDifferential_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*}
    [TopologicalSpace M] {I : ModelWithCorners ℝ E M} {G : Type*} [TopologicalSpace G]
    [ChartedSpace M G] [Group G] {H : Type*} [CommRing H] [HopfAlgebra ℂ H] :
    HopfAlgebra.IsDifferential I (1 : G →* WithConv (H →ₐ[ℂ] ℂ)) 0 := by
  intro f
  exact ⟨0, hasMFDerivAt_const _ _, fun Z => by simp only [LinearMap.zero_apply, map_zero]; rfl⟩

/-- Zero is not the differential of the inclusion of the units. -/
theorem not_isDifferential_zero : ¬ HopfAlgebra.IsDifferential 𝓘(ℝ, ℂ) pointHom 0 := fun h => by
  have h1 := congrArg (fun δ => HopfAlgebra.PointDerivation.toForm ℂ (AddMonoidAlgebra ℂ ℤ)
    (δ (show GroupLieAlgebra 𝓘(ℝ, ℂ) ℂˣ from (1 : ℂ))) (AddMonoidAlgebra.single 1 1))
    (isDifferential_unique isDifferential_units h)
  change HamiltonianWitness.derivativeForm 1 (AddMonoidAlgebra.single 1 1) = 0 at h1
  rw [HamiltonianWitness.derivativeForm_single] at h1
  simp at h1

/-- The inclusion followed by complex conjugation. -/
def conjHom : ℂˣ →* WithConv (AddMonoidAlgebra ℂ ℤ →ₐ[ℂ] ℂ) :=
  pointHom.comp (Units.map (starRingEnd ℂ).toMonoidHom)

/-- The tangent vector `c` taken to the derivation of its conjugate. -/
def conjTangentMap : GroupLieAlgebra 𝓘(ℝ, ℂ) ℂˣ →ₗ[ℝ]
    HopfAlgebra.PointDerivation ℂ (AddMonoidAlgebra ℂ ℤ) :=
  tangentMap ∘ₗ (Complex.conjLIE.toLinearEquiv.toLinearMap : ℂ →ₗ[ℝ] ℂ)

/-- The differential of `u ↦ conj u` is conjugate linear in the tangent vector. -/
theorem isDifferential_conj : HopfAlgebra.IsDifferential 𝓘(ℝ, ℂ) conjHom conjTangentMap := by
  intro p
  obtain ⟨g, hg, hg'⟩ := hasFDerivAt_pointHom p
  have hg'' : HasFDerivAt (fun z : ℂ => g (conj z))
      ((HamiltonianWitness.derivativeForm 1 p • ContinuousLinearMap.id ℝ ℂ).comp
        (Complex.conjCLE : ℂ →L[ℝ] ℂ)) 1 :=
    (show HasFDerivAt g _ (Complex.conjCLE (1 : ℂ)) by
      rw [show Complex.conjCLE (1 : ℂ) = 1 from map_one (starRingEnd ℂ)]; exact hg').comp 1
      Complex.conjCLE.hasFDerivAt
  have e : (fun u : ℂˣ => (conjHom u).ofConv p) = fun u : ℂˣ => g (conj (u : ℂ)) :=
    funext fun u => congrFun hg (Units.map (starRingEnd ℂ).toMonoidHom u)
  rw [e]
  refine ⟨_, hasMFDerivAt_units hg'', fun c => ?_⟩
  show HamiltonianWitness.derivativeForm (conj (show ℂ from c)) p =
    HamiltonianWitness.derivativeForm 1 p * conj (show ℂ from c)
  exact derivativeForm_eq_mul _ p

/-- The differential tells the inclusion from its conjugate: at `i` they differ. -/
theorem not_isDifferential_conj : ¬ HopfAlgebra.IsDifferential 𝓘(ℝ, ℂ) conjHom tangentMap :=
  fun h => by
    have h1 := congrArg (fun δ => HopfAlgebra.PointDerivation.toForm ℂ (AddMonoidAlgebra ℂ ℤ)
      (δ (show GroupLieAlgebra 𝓘(ℝ, ℂ) ℂˣ from Complex.I)) (AddMonoidAlgebra.single 1 1))
      (isDifferential_unique h isDifferential_conj)
    change HamiltonianWitness.derivativeForm Complex.I _ =
      HamiltonianWitness.derivativeForm (conj Complex.I) _ at h1
    rw [HamiltonianWitness.derivativeForm_single, HamiltonianWitness.derivativeForm_single,
      Complex.conj_I] at h1
    simp at h1
    exact Complex.I_ne_zero (by linear_combination h1 / 2)

/-- The differential of `u ↦ u⁻¹` is the negative. -/
theorem isDifferential_inv :
    HopfAlgebra.IsDifferential 𝓘(ℝ, ℂ) (pointHom.comp invMonoidHom) (-tangentMap) := by
  intro p
  obtain ⟨g, hg, hg'⟩ := hasFDerivAt_pointHom p
  have hinv : HasFDerivAt (fun z : ℂ => z⁻¹) (-ContinuousLinearMap.id ℝ ℂ) 1 :=
    ((hasDerivAt_inv (one_ne_zero (α := ℂ))).hasFDerivAt.restrictScalars ℝ).congr_fderiv
      (by ext z; simp)
  have hg'' := (show HasFDerivAt g _ ((1 : ℂ)⁻¹) by rw [inv_one]; exact hg').comp 1 hinv
  have e : (fun u : ℂˣ => ((pointHom.comp invMonoidHom) u).ofConv p) =
      fun u : ℂˣ => (g ∘ fun z : ℂ => z⁻¹) (u : ℂ) :=
    funext fun u => (congrFun hg u⁻¹).trans (by simp)
  rw [e]
  refine ⟨_, hasMFDerivAt_units hg'', fun c => ?_⟩
  rw [LinearMap.neg_apply, map_neg, LinearMap.neg_apply]
  show -HamiltonianWitness.derivativeForm (show ℂ from c) p =
    HamiltonianWitness.derivativeForm 1 p * -(show ℂ from c)
  rw [derivativeForm_eq_mul, mul_neg]

end ComplexificationDifferentialSanity

end
