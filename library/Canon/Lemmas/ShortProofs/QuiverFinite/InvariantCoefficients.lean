/-
Semi-invariant coefficients over O(M_fr(Q, d)°) of the semi-invariants of D_q(Mat(Q, d))°.
-/
import Canon.Lemmas.ShortProofs.QuiverFinite.DerivationSymmetry
import Canon.Lemmas.ShortProofs.QuiverReduction.SemiInvariantImage
import Canon.Lemmas.ShortProofs.QuiverSections.DegreeFractions

/-!
# Semi-invariant coefficients

The combinations `∑ Fr (z i) r i` of homogeneous semi-invariants are equivariant in `z` modulo the
moment ideal: the divided powers `E^(ℓ)`, `F^(ℓ)` act through quantum Frobenius on the coefficients
and the degree at a vertex is `ℓ` times their Euler derivation, shifted.  So if a semi-invariant
is such a combination then, after multiplying by a power of a semi-invariant `f` to make the
weights positive, it is one with semi-invariant coefficients.

## Main results

* `ShortProofs.QuiverFinite.act_frobenius_mul_sub_mem`: equivariance of the product.
* `ShortProofs.QuiverFinite.vertexEuler_frobenius_mul`: the degree of the product.
* `ShortProofs.QuiverFinite.exists_semiInvariant_coefficients`: the coefficients.
-/

noncomputable section

open QuantumGroup SourceTargetQuiver QuiverFrobenius ReductiveDatum
open scoped TensorProduct Coalgebra

namespace ShortProofs.QuiverFinite

attribute [local instance 100] LieRing.ofAssociativeRing

open ShortProofs.QuiverReduction (IsGrading degreeScale totalCoweight euler)

variable {q : ℂˣ} {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [LinearOrder Q.I₁]
  [Fintype Q.I₁] {d : Q.I₀ → ℕ} {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
  (hq : IsPrimitiveRoot (q : ℂ) ℓ) {ξ : Q.I₀ → ℂˣ} {θ : Q.I₀ → ℤ}
  {Φ : DetLocalizedQuantumQuiverAlgebra q Q d →ₐ[ℂ]
    AddMonoidAlgebra (DetLocalizedQuantumQuiverAlgebra q Q d) (Q.I₀ → ℤ)}

/-- The operator multiplying each homogeneous element by its degree at the vertex `v`. -/
def vertexEuler (Φ : DetLocalizedQuantumQuiverAlgebra q Q d →ₐ[ℂ]
    AddMonoidAlgebra (DetLocalizedQuantumQuiverAlgebra q Q d) (Q.I₀ → ℤ)) (v : Q.I₀) :
    Module.End ℂ (DetLocalizedQuantumQuiverAlgebra q Q d) :=
  Finsupp.lsum ℂ (fun _ => LinearMap.id) ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap ∘ₗ
    degreeScale (Pi.evalAddMonoidHom (fun _ : Q.I₀ => ℤ) v) ∘ₗ Φ.toLinearMap

omit [Fintype Q.I₁] in
/-- It is the sum of the scaled components. -/
theorem vertexEuler_apply (v : Q.I₀) (a : DetLocalizedQuantumQuiverAlgebra q Q d) :
    vertexEuler Φ v a =
      (degreeScale (Pi.evalAddMonoidHom (fun _ : Q.I₀ => ℤ) v) (Φ a)).coeff.sum fun _ b => b :=
  rfl

/-- It preserves the moment ideal. -/
theorem vertexEuler_mem (hΦ : IsGrading Φ) (v : Q.I₀)
    {a : DetLocalizedQuantumQuiverAlgebra q Q d} (ha : a ∈ reductionIdeal q ξ) :
    vertexEuler Φ v a ∈ reductionIdeal q ξ := by
  rw [vertexEuler_apply]
  refine sum_mem fun δ _ => ?_
  simp only [QuiverReduction.coeff_degreeScale]
  exact Submodule.smul_of_tower_mem _ _ (QuiverReduction.coeff_mem_momentIdeal hΦ _ ha δ)

omit [Fintype Q.I₁] in
/-- Its value on a homogeneous element. -/
theorem vertexEuler_of_mem (hΦ : IsGrading Φ) (v : Q.I₀) {δ : Q.I₀ → ℤ}
    {a : DetLocalizedQuantumQuiverAlgebra q Q d}
    (ha : a ∈ DetLocalizedQuantumQuiverAlgebra.degreePart Q d q δ) :
    vertexEuler Φ v a = (δ v : ℂ) • a := by
  rw [vertexEuler_apply, hΦ δ a ha, QuiverReduction.degreeScale_single,
    AddMonoidAlgebra.smul_single, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index rfl]
  simp

/-- **The degree of a product with an image of quantum Frobenius.** -/
theorem vertexEuler_frobenius_mul (hΦ : IsGrading Φ) (v : Q.I₀) {δ : Q.I₀ → ℤ}
    {r : DetLocalizedQuantumQuiverAlgebra q Q d}
    (hr : r ∈ DetLocalizedQuantumQuiverAlgebra.degreePart Q d q δ)
    (z : FramedCoordinateRing ℂ Q d) :
    vertexEuler Φ v (frobeniusEmbedding Q d hℓ hℓ1 hq z * r) =
      (ℓ : ℂ) • (frobeniusEmbedding Q d hℓ hℓ1 hq (euler v z) * r) +
        (δ v : ℂ) • (frobeniusEmbedding Q d hℓ hℓ1 hq z * r) := by
  have e : degreeScale (Pi.evalAddMonoidHom (fun _ : Q.I₀ => ℤ) v)
      (Φ (frobeniusEmbedding Q d hℓ hℓ1 hq z * r)) =
      Φ ((ℓ : ℂ) • (frobeniusEmbedding Q d hℓ hℓ1 hq (euler v z) * r) +
        (δ v : ℂ) • (frobeniusEmbedding Q d hℓ hℓ1 hq z * r)) := by
    simp only [map_mul, map_add, map_smul, hΦ δ r hr, QuiverReduction.degreeScale_mul,
      QuiverReduction.degreeScale_frobenius hΦ hℓ hℓ1 hq, QuiverReduction.degreeScale_single,
      mul_smul_comm, smul_mul_assoc, Pi.evalAddMonoidHom_apply]
  rw [vertexEuler_apply, e]
  exact QuiverReduction.sum_coeff hΦ _

section Equivariance

variable [Fintype Q.I₀]
  (hgl : ∀ w, (gl (d w)).IsQuantumFrobenius q ((gl (d w)).quantumFrobenius q))

include hgl in
set_option backward.isDefEq.respectTransparency false in
/-- **Equivariance of the product with a semi-invariant**: modulo the moment ideal the quantum
group acts on `Fr z * r` through quantum Frobenius on `z`. -/
theorem act_frobenius_mul_sub_mem {n : ℕ} {r : DetLocalizedQuantumQuiverAlgebra q Q d}
    (hr : r ∈ QuantumGlModuleAlgebra.semiInvariants
      (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ n)
    (v : Q.I₀) (h : VertexUq d q v) (z : FramedCoordinateRing ℂ Q d) :
    ((DetLocalizedQuantumQuiverAlgebra.action Q d q).atVertex v).act h
        (frobeniusEmbedding Q d hℓ hℓ1 hq z * r) -
      frobeniusEmbedding Q d hℓ hℓ1 hq (((FramedCoordinateRing.action Q d).atVertex v).act
        ((gl (d v)).quantumFrobenius q h) z) * r ∈ reductionIdeal q ξ := by
  rw [← QuiverReduction.isFrobeniusEquivariant_frobeniusEmbedding hℓ hℓ1 hq hgl v h z]
  set a := frobeniusEmbedding Q d hℓ hℓ1 hq z
  set ρ := (DetLocalizedQuantumQuiverAlgebra.action Q d q).atVertex v
  have e := act_mul_eq_sum ρ h a 1
  rw [mul_one] at e
  convert sum_mem (t := (ℛ ℂ h).index) fun i _ => Submodule.smul_mem (reductionIdeal q ξ)
    (ρ.act ((ℛ ℂ h).left i) a) (act_sub_counit_mem hr v ((ℛ ℂ h).right i)) using 1
  rw [act_mul_eq_sum, e]
  simp [ρ, Finset.sum_mul, Finset.sum_sub_distrib, mul_sub, ρ.act_one]

end Equivariance

/-- A semi-invariant is congruent to a homogeneous one. -/
theorem exists_homogeneous_congruent {n : ℕ} {r : DetLocalizedQuantumQuiverAlgebra q Q d}
    (hr : r ∈ QuantumGlModuleAlgebra.semiInvariants
      (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ n) :
    ∃ r' ∈ QuantumGlModuleAlgebra.semiInvariants
        (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ n,
      r - r' ∈ reductionIdeal q ξ ∧ r' ∈ DetLocalizedQuantumQuiverAlgebra.degreePart Q d q
        fun v => (ℓ : ℤ) * n * θ v * d v := by
  obtain ⟨b, hb, hrb⟩ := hr.1
  have hρ := DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q
  have hact : ∀ v h, ((DetLocalizedQuantumQuiverAlgebra.action Q d q).atVertex v).act h r -
      ((DetLocalizedQuantumQuiverAlgebra.action Q d q).atVertex v).act h b ∈
        reductionIdeal q ξ := fun v h => by
    rw [← map_sub]
    exact act_mem_momentIdeal hρ v _ hrb h
  refine ⟨b, ⟨⟨b, hb, by rw [sub_self]; exact zero_mem _⟩, fun v => ⟨fun μ => ?_,
    fun p k hk => ⟨?_, ?_⟩⟩⟩, hrb, hb⟩
  · convert add_mem (sub_mem ((hr.2 v).1 μ) (hact v (RestrictedUq.K _ ℂ q μ))) hrb using 1
    abel
  · convert sub_mem ((hr.2 v).2 p k hk).1 (hact v (RestrictedUq.E _ ℂ q p k)) using 1
    abel
  · convert sub_mem ((hr.2 v).2 p k hk).2 (hact v (RestrictedUq.F _ ℂ q p k)) using 1
    abel

/-- The matrices at a vertex whose operators are used: `e_p`, `f_p` and the identity. -/
def vertexGenerators (v : Q.I₀) : Set (Matrix (Fin (d v)) (Fin (d v)) ℂ) :=
  insert 1 (Set.range (fun p => Matrix.single (lowIndex (d v) p) (highIndex (d v) p) 1) ∪
    Set.range (fun p => Matrix.single (highIndex (d v) p) (lowIndex (d v) p) 1))

omit [DecidableEq Q.I₀] [LinearOrder Q.I₁] [Fintype Q.I₁] in
/-- They are closed under conjugate transposition. -/
theorem conjTranspose_mem_vertexGenerators {v : Q.I₀} {A : Matrix (Fin (d v)) (Fin (d v)) ℂ}
    (hA : A ∈ vertexGenerators v) : A.conjTranspose ∈ vertexGenerators v := by
  rcases hA with rfl | ⟨p, rfl⟩ | ⟨p, rfl⟩
  · exact Or.inl Matrix.conjTranspose_one
  · exact Or.inr (Or.inr ⟨p, by simp⟩)
  · exact Or.inr (Or.inl ⟨p, by simp⟩)

omit [LinearOrder Q.I₁] [Fintype Q.I₁] in
/-- An eigenvector of the generators for a multiple of the trace is one of the diagonal matrices.
-/
theorem familyDerivation_coweight (v : Q.I₀) (c : ℂ) {x : MvPolynomial (Q.Entry d) ℂ}
    (hx : ∀ A ∈ vertexGenerators v, familyDerivation (actingFamily v A) x = (c * A.trace) • x)
    (μ : (Fin (d v) → ℤ) →+ ℤ) :
    familyDerivation (actingFamily v (coweightMatrix (d v) μ)) x =
      (c * (coweightMatrix (d v) μ).trace) • x := by
  classical
  let T : Matrix (Fin (d v)) (Fin (d v)) ℂ →ₗ[ℂ] MvPolynomial (Q.Entry d) ℂ :=
    { toFun := fun A => familyDerivation (actingFamily v A) x - (c * A.trace) • x
      map_add' := fun A B => by
        have e : familyDerivation (actingFamily v (A + B)) =
            familyDerivation (actingFamily v A) + familyDerivation (actingFamily v B) :=
          (congrArg familyDerivationHom (map_add (actingFamily v) A B)).trans
            (map_add familyDerivationHom _ _)
        rw [e, Derivation.add_apply, Matrix.trace_add, mul_add, add_smul]
        abel
      map_smul' := fun a A => by
        have e : familyDerivation (actingFamily v (a • A)) =
            a • familyDerivation (actingFamily v A) :=
          (congrArg familyDerivationHom (map_smul (actingFamily v) a A)).trans
            (map_smul familyDerivationHom _ _)
        rw [e, Derivation.smul_apply, Matrix.trace_smul, RingHom.id_apply, smul_sub, smul_smul,
          smul_eq_mul, mul_left_comm] }
  have hker : ∀ A ∈ vertexGenerators v, T A = 0 := fun A hA => sub_eq_zero.2 (hx A hA)
  have hstep : ∀ p : Fin (d v - 1),
      T (Matrix.single (lowIndex (d v) p) (lowIndex (d v) p) 1) =
        T (Matrix.single (highIndex (d v) p) (highIndex (d v) p) 1) := by
    intro p
    have hne : lowIndex (d v) p ≠ highIndex (d v) p := by
      simp [lowIndex, highIndex, Fin.ext_iff]
    have he := hx _ (Or.inr (Or.inl ⟨p, rfl⟩))
    have hf := hx _ (Or.inr (Or.inr ⟨p, rfl⟩))
    rw [Matrix.trace_single_eq_of_ne _ _ _ hne, mul_zero, zero_smul] at he
    rw [Matrix.trace_single_eq_of_ne _ _ _ hne.symm, mul_zero, zero_smul] at hf
    rw [← sub_eq_zero, ← map_sub]
    change familyDerivation _ x - _ = 0
    have e : Matrix.single (lowIndex (d v) p) (lowIndex (d v) p) (1 : ℂ) -
        Matrix.single (highIndex (d v) p) (highIndex (d v) p) 1 =
          ⁅Matrix.single (lowIndex (d v) p) (highIndex (d v) p) (1 : ℂ),
            Matrix.single (highIndex (d v) p) (lowIndex (d v) p) 1⁆ := by
      simp [Ring.lie_def]
    have e' : familyDerivation (actingFamily v (Matrix.single (lowIndex (d v) p)
        (lowIndex (d v) p) (1 : ℂ) - Matrix.single (highIndex (d v) p) (highIndex (d v) p) 1)) x =
          0 := by
      rw [e, LieHom.map_lie]
      refine (DFunLike.congr_fun (LieHom.map_lie familyDerivationHom _ _) x).trans ?_
      change ⁅familyDerivation _, familyDerivation _⁆ x = 0
      rw [Derivation.commutator_apply, he, hf, map_zero, map_zero, sub_zero]
    rw [e', Matrix.trace_sub, Matrix.trace_single_eq_same, Matrix.trace_single_eq_same, sub_self,
      mul_zero, zero_smul, sub_zero]
  have hall : ∀ i : Fin (d v), T (Matrix.single i i 1) = 0 := by
    intro i
    have hsame : ∀ j : Fin (d v), T (Matrix.single j j 1) =
        T (Matrix.single ⟨0, i.pos⟩ ⟨0, i.pos⟩ 1) := by
      rintro ⟨j, hj⟩
      induction j with
      | zero => rfl
      | succ j ih => exact (hstep ⟨j, by omega⟩).symm.trans (ih (by omega))
    have h1 : T 1 = 0 := hker _ (Or.inl rfl)
    rw [← Matrix.diagonal_one, ← Matrix.sum_single_eq_diagonal, map_sum,
      Finset.sum_congr rfl fun j _ => hsame j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_zero] at h1
    rw [hsame i]
    exact h1.resolve_left (Nat.cast_ne_zero.2 i.pos.ne')
  refine sub_eq_zero.1 (?_ : T (coweightMatrix (d v) μ) = 0)
  change T (Matrix.diagonal fun i => (μ (Pi.single i 1) : ℂ)) = 0
  rw [← Matrix.sum_single_eq_diagonal, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← mul_one (μ (Pi.single i 1) : ℂ), ← smul_eq_mul, ← Matrix.smul_single, map_smul, hall,
    smul_zero]

/-- The map from the polynomials to the coordinate ring. -/
def polyToFramed : MvPolynomial (Q.Entry d) ℂ →ₐ[ℂ] FramedCoordinateRing ℂ Q d :=
  toFramed

omit [LinearOrder Q.I₁] in
/-- The action on a lifted polynomial times an invariant is that of the derivation. -/
theorem action_toFramed_mul {ζ : FramedCoordinateRing ℂ Q d} (v : Q.I₀)
    (X' : (gl (d v)).lieAlgebra ℂ)
    (hζ : ((FramedCoordinateRing.action Q d).atVertex v).act
      (envelopingAlgebra.ι _ ℂ X') ζ = 0) (p : MvPolynomial (Q.Entry d) ℂ) :
    ((FramedCoordinateRing.action Q d).atVertex v).act (envelopingAlgebra.ι _ ℂ X')
        (polyToFramed p * ζ) =
      polyToFramed (familyDerivation (actingFamily v (lieVectorRep (d v) X')) p) * ζ := by
  rw [GlModuleAlgebra.atVertex_act_ι_mul, hζ, mul_zero, add_zero]
  refine congrArg (· * ζ) ((framedAction_toFramed v _ p).trans (congrArg polyToFramed ?_))
  exact derivationAct_ι (A := MvPolynomial (Q.Entry d) ℂ) _ (naturalDerivation v) X' p

/-- The derivation of a matrix at `v`, twisted by `c` times the trace, on each coordinate. -/
def twistedDerivation {ι : Type} (c : Q.I₀ → ι → ℂ) (v : Q.I₀)
    (A : Matrix (Fin (d v)) (Fin (d v)) ℂ) : Module.End ℂ (ι → MvPolynomial (Q.Entry d) ℂ) :=
  LinearMap.pi fun i => ((familyDerivation (actingFamily v A)).toLinearMap -
    (c v i * A.trace) • LinearMap.id) ∘ₗ LinearMap.proj i

omit [LinearOrder Q.I₁] [Fintype Q.I₁] in
/-- Its values. -/
theorem twistedDerivation_apply {ι : Type} (c : Q.I₀ → ι → ℂ) (v : Q.I₀)
    (A : Matrix (Fin (d v)) (Fin (d v)) ℂ) (x : ι → MvPolynomial (Q.Entry d) ℂ) (i : ι) :
    twistedDerivation c v A x i =
      familyDerivation (actingFamily v A) (x i) - (c v i * A.trace) • x i :=
  rfl

omit [LinearOrder Q.I₁] in
/-- **A common preimage killed by all twisted derivations of the generators.** -/
theorem exists_twisted_killed {ι : Type} [Fintype ι] {M : Type*} [AddCommGroup M] [Module ℂ M]
    (c : Q.I₀ → ι → ℂ) (hc : ∀ v i, starRingEnd ℂ (c v i) = c v i)
    (L : (ι → MvPolynomial (Q.Entry d) ℂ) →ₗ[ℂ] M) (p : ι → MvPolynomial (Q.Entry d) ℂ)
    (hL : ∀ v, ∀ A ∈ vertexGenerators v, ∀ (x : ι → MvPolynomial (Q.Entry d) ℂ) (t : ℂ),
      L x = t • L p → L (twistedDerivation c v A x) = 0) :
    ∃ x, L x = L p ∧ ∀ v, ∀ A ∈ vertexGenerators v, ∀ i,
      familyDerivation (actingFamily v A) (x i) = (c v i * A.trace) • x i := by
  let S : Set (Module.End ℂ (ι → MvPolynomial (Q.Entry d) ℂ)) :=
    {T | ∃ v, ∃ A ∈ vertexGenerators v, twistedDerivation c v A = T}
  obtain ⟨x, hxL, hx⟩ := exists_killed_preimage (fischerCore (Q.Entry d) ι) S (by
    rintro _ ⟨v, A, hA, rfl⟩
    refine ⟨_, ⟨v, _, conjTranspose_mem_vertexGenerators hA, rfl⟩, fun x y => ?_⟩
    change ∑ i, fischerInner (twistedDerivation c v A x i) (y i) =
      ∑ i, fischerInner (x i) (twistedDerivation c v A.conjTranspose y i)
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : (fun w => (actingFamily v A w).conjTranspose) = actingFamily v A.conjTranspose := by
      funext w
      by_cases hw : w = v
      · subst hw; simp [actingFamily, vertexMatrix_self]
      · simp [actingFamily, vertexMatrix_of_ne hw]
    simp only [twistedDerivation_apply, fischerInner, map_sub, LinearMap.sub_apply, map_conj_smul,
      map_smul, LinearMap.smul_apply, smul_eq_mul]
    refine congrArg₂ (· - ·) ?_ (congrArg (· * _) ?_)
    · exact (fischerInner_familyDerivation _ _ _).trans (by rw [e]; rfl)
    · rw [map_mul, hc, Matrix.trace_conjTranspose]
      rfl) L p (by
    obtain ⟨V, hV, hpV, hstab⟩ := exists_finite_stable p
    refine ⟨V, hV, hpV, ?_⟩
    rintro _ ⟨v, A, -, rfl⟩ y hy
    exact hstab (familyDerivation (actingFamily v A)) (familyDerivation_X_mem _)
      (fun i => c v i * A.trace) y hy) (by
    rintro _ ⟨v, A, hA, rfl⟩ x t hxt
    exact hL v A hA x t hxt)
  exact ⟨x, hxL, fun v A hA i => sub_eq_zero.1 (congrFun (hx _ ⟨v, A, hA, rfl⟩) i)⟩

omit [LinearOrder Q.I₁] in
/-- The inverse powers of the denominator are invariant. -/
theorem exists_invariant_denominator {ι : Type} [Fintype ι]
    (z : ι → FramedCoordinateRing ℂ Q d) :
    ∃ ζ : FramedCoordinateRing ℂ Q d,
      (∀ v X', ((FramedCoordinateRing.action Q d).atVertex v).act
        (envelopingAlgebra.ι _ ℂ X') ζ = 0) ∧
      ∃ p : ι → MvPolynomial (Q.Entry d) ℂ, ∀ i, z i = polyToFramed (p i) * ζ := by
  obtain ⟨⟨_, j, rfl⟩, hs⟩ := IsLocalization.exist_integer_multiples_of_finite
    (Submonoid.powers (framedDeterminant ℂ Q d))
    (S := Localization.Away (framedDeterminant ℂ Q d)) z
  choose p hp using hs
  obtain ⟨u, hu⟩ : IsUnit (polyToFramed (framedDeterminant ℂ Q d) ^ j :
      FramedCoordinateRing ℂ Q d) :=
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (framedDeterminant ℂ Q d))
      (framedDeterminant ℂ Q d)).pow j
  refine ⟨↑u⁻¹, fun v X' => ?_, p, fun i => ?_⟩
  · set D : Module.End ℂ (FramedCoordinateRing ℂ Q d) :=
      ((FramedCoordinateRing.action Q d).atVertex v).act (envelopingAlgebra.ι _ ℂ X')
    have hmul : ∀ a b, D (a * b) = D a * b + a * D b :=
      GlModuleAlgebra.atVertex_act_ι_mul _ v X'
    have h1 : D 1 = 0 := by simpa using hmul 1 1
    have hD : D (polyToFramed (framedDeterminant ℂ Q d)) = 0 := by
      refine (framedAction_toFramed v _ _).trans (Eq.trans (congrArg polyToFramed ?_) (map_zero _))
      exact (derivationAct_ι (A := MvPolynomial (Q.Entry d) ℂ) _ (naturalDerivation v) X' _).trans
        (familyDerivation_framedDeterminant _)
    have hpow : D (u : FramedCoordinateRing ℂ Q d) = 0 := by
      rw [hu]
      clear hu hp
      induction j with
      | zero => rw [pow_zero, h1]
      | succ j ih => rw [pow_succ, hmul, ih, hD, zero_mul, mul_zero, add_zero]
    have e := hmul ↑u⁻¹ u
    rw [Units.inv_mul, h1, hpow, mul_zero, add_zero] at e
    exact (Units.mul_left_eq_zero u).1 e.symm
  · refine (Units.eq_mul_inv_iff_mul_eq u).2 ?_
    rw [hu, mul_comm]
    exact (congrArg (· * z i) (map_pow polyToFramed (framedDeterminant ℂ Q d) j).symm).trans
      ((hp i).trans (Algebra.smul_def (A := Localization.Away (framedDeterminant ℂ Q d)) _ _)).symm

/-- The combination `x ↦ ∑ Fr (x i ζ) r i` of the given elements. -/
def frobeniusCombination {ι : Type} [Fintype ι]
    (r : ι → DetLocalizedQuantumQuiverAlgebra q Q d) (ζ : FramedCoordinateRing ℂ Q d) :
    (ι → MvPolynomial (Q.Entry d) ℂ) →ₗ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d :=
  ∑ i, LinearMap.mulRight ℂ (r i) ∘ₗ (frobeniusEmbedding Q d hℓ hℓ1 hq).toLinearMap ∘ₗ
    LinearMap.mulRight ℂ ζ ∘ₗ polyToFramed.toLinearMap ∘ₗ LinearMap.proj i

/-- Its values. -/
theorem frobeniusCombination_apply {ι : Type} [Fintype ι]
    (r : ι → DetLocalizedQuantumQuiverAlgebra q Q d) (ζ : FramedCoordinateRing ℂ Q d)
    (x : ι → MvPolynomial (Q.Entry d) ℂ) :
    frobeniusCombination hℓ hℓ1 hq r ζ x =
      ∑ i, frobeniusEmbedding Q d hℓ hℓ1 hq (polyToFramed (x i) * ζ) * r i := by
  simp only [frobeniusCombination, LinearMap.sum_apply]
  rfl

/-- An eigenvector of the generators times an invariant times a semi-invariant is a
semi-invariant. -/
theorem mul_mem_semiInvariants_of_eigen {ℓ : ℕ} {M N m' : ℕ} {a : ℤ}
    (hM : (M : ℤ) = a + N) {ζ g : FramedCoordinateRing ℂ Q d}
    (hζ : ∀ v X', ((FramedCoordinateRing.action Q d).atVertex v).act
      (envelopingAlgebra.ι _ ℂ X') ζ = 0)
    {x : MvPolynomial (Q.Entry d) ℂ}
    (hx : ∀ v, ∀ A ∈ vertexGenerators v,
      familyDerivation (actingFamily v A) x = (((a * θ v : ℤ) : ℂ) * A.trace) • x)
    (hm : m' = N)
    (hg : g ∈ (FramedCoordinateRing.action Q d).semiInvariants (reductionFibre ℓ ξ) θ m') :
    polyToFramed x * ζ * g ∈
      (FramedCoordinateRing.action Q d).semiInvariants (reductionFibre ℓ ξ) θ M := by
  subst hm
  intro v
  have hact : ∀ X', ((FramedCoordinateRing.action Q d).atVertex v).act
      (envelopingAlgebra.ι _ ℂ X') (polyToFramed x * ζ * g) =
        polyToFramed (familyDerivation (actingFamily v (lieVectorRep (d v) X')) x) * ζ * g +
          polyToFramed x * ζ * ((FramedCoordinateRing.action Q d).atVertex v).act
            (envelopingAlgebra.ι _ ℂ X') g := fun X' => by
    rw [GlModuleAlgebra.atVertex_act_ι_mul, action_toFramed_mul v X' (hζ v X')]
  have hne : ∀ p : Fin (d v - 1), lowIndex (d v) p ≠ highIndex (d v) p := fun p => by
    simp [lowIndex, highIndex, Fin.ext_iff]
  refine ⟨fun μ => ?_, fun p => ⟨?_, ?_⟩⟩
  · have hw : familyDerivation (actingFamily v
        (lieVectorRep (d v) (lieAlgebra.h (gl (d v)) ℂ μ))) x =
        ((a : ℂ) * (μ (fun _ => θ v) : ℂ)) • x := by
      have hμ : (μ fun _ => θ v) = θ v * ∑ i, μ (Pi.single i 1) := by
        rw [← map_sum, Finset.univ_sum_single, ← smul_eq_mul, ← map_zsmul]
        simp [Pi.smul_def]
      rw [lieVectorRep_h, familyDerivation_coweight v ((a * θ v : ℤ) : ℂ) (hx v) μ]
      refine congrArg (· • x) ?_
      simp [coweightMatrix, hμ, mul_assoc]
    have hM' : (M : ℂ) = (a : ℂ) + (m' : ℂ) := by exact_mod_cast congrArg (Int.cast (R := ℂ)) hM
    convert (reductionFibre ℓ ξ).mul_mem_left (polyToFramed x * ζ) ((hg v).1 μ) using 1
    rw [hact, hw, map_smul, hM']
    simp only [smul_mul_assoc, mul_sub, mul_smul_comm]
    module
  · rw [hact, lieVectorRep_e, hx v _ (Or.inr (Or.inl ⟨p, rfl⟩)),
      Matrix.trace_single_eq_of_ne _ _ _ (hne p), mul_zero, zero_smul, map_zero, zero_mul, zero_mul,
      zero_add]
    exact (reductionFibre ℓ ξ).mul_mem_left _ ((hg v).2 p).1
  · rw [hact, lieVectorRep_f, hx v _ (Or.inr (Or.inr ⟨p, rfl⟩)),
      Matrix.trace_single_eq_of_ne _ _ _ (hne p).symm, mul_zero, zero_smul, map_zero, zero_mul,
      zero_mul, zero_add]
    exact (reductionFibre ℓ ξ).mul_mem_left _ ((hg v).2 p).2

variable [Fintype Q.I₀]
  (hgl : ∀ w, (gl (d w)).IsQuantumFrobenius q ((gl (d w)).quantumFrobenius q))

include hgl in
set_option backward.isDefEq.respectTransparency false in
/-- A twisted derivation of a generator takes preimages of the multiples of a homogeneous
semi-invariant into the preimage of the moment ideal. -/
theorem twistedDerivation_mem {m k : ℕ} {ι : Type} [Fintype ι] (K : ι → ℕ)
    {r : ι → DetLocalizedQuantumQuiverAlgebra q Q d}
    (hr : ∀ i, r i ∈ QuantumGlModuleAlgebra.semiInvariants
      (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ (m * K i))
    (hrdeg : ∀ i, r i ∈ DetLocalizedQuantumQuiverAlgebra.degreePart Q d q
      fun v => (ℓ : ℤ) * (m * K i : ℕ) * θ v * d v)
    {n : DetLocalizedQuantumQuiverAlgebra q Q d}
    (hn : n ∈ QuantumGlModuleAlgebra.semiInvariants
      (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ (m * k))
    (hndeg : n ∈ DetLocalizedQuantumQuiverAlgebra.degreePart Q d q
      fun v => (ℓ : ℤ) * (m * k : ℕ) * θ v * d v)
    {ζ : FramedCoordinateRing ℂ Q d}
    (hζ : ∀ v X', ((FramedCoordinateRing.action Q d).atVertex v).act
      (envelopingAlgebra.ι _ ℂ X') ζ = 0)
    (v : Q.I₀) {A : Matrix (Fin (d v)) (Fin (d v)) ℂ} (hA : A ∈ vertexGenerators v)
    {x : ι → MvPolynomial (Q.Entry d) ℂ} {t : ℂ}
    (h0 : frobeniusCombination hℓ hℓ1 hq r ζ x - t • n ∈ reductionIdeal q ξ) :
    frobeniusCombination hℓ hℓ1 hq r ζ (twistedDerivation
      (fun v i => (((m : ℤ) * ((k : ℤ) - K i) * θ v : ℤ) : ℂ)) v A x) ∈ reductionIdeal q ξ := by
  let Fr := frobeniusEmbedding Q d hℓ hℓ1 hq
  have hρ := DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q
  simp only [frobeniusCombination_apply, twistedDerivation_apply,
    map_sub, map_smul, sub_mul, smul_mul_assoc, Finset.sum_sub_distrib] at h0 ⊢
  have key : ∀ (g : (gl (d v)).lieAlgebra ℂ) (U : VertexUq d q v),
      (gl (d v)).quantumFrobenius q U = envelopingAlgebra.ι _ ℂ g →
      ((DetLocalizedQuantumQuiverAlgebra.action Q d q).atVertex v).act U n ∈
        reductionIdeal q ξ →
      ∑ i, Fr (polyToFramed (familyDerivation (actingFamily v (lieVectorRep (d v) g)) (x i)) * ζ) *
        r i ∈ reductionIdeal q ξ := by
    intro g U hU hUn
    have h1 := act_mem_momentIdeal hρ v _ h0 U
    have h2 := sum_mem (t := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
      act_frobenius_mul_sub_mem hℓ hℓ1 hq hgl (hr i) v U (polyToFramed (x i) * ζ)
    simp only [hU, action_toFramed_mul v g (hζ v g), Finset.sum_sub_distrib] at h2
    rw [map_sub, map_sum, map_smul] at h1
    convert add_mem (sub_mem h1 h2) (Submodule.smul_of_tower_mem _ t hUn) using 1
    abel
  have hord : orderOf q = ℓ := (IsPrimitiveRoot.coe_units_iff.1 hq).eq_orderOf.symm
  have hl : ℓ ≠ 0 := by omega
  rcases hA with rfl | ⟨p, rfl⟩ | ⟨p, rfl⟩
  · obtain ⟨Φ, hΦ⟩ := QuiverReduction.exists_isGrading (Q := Q) (d := d) (q := q)
    have hE : lieVectorRep (d v) (lieAlgebra.h (gl (d v)) ℂ (totalCoweight d v)) = 1 := by
      rw [lieVectorRep_h, ← Matrix.diagonal_one]
      refine congrArg Matrix.diagonal (funext fun i => ?_)
      simp [totalCoweight, AddMonoidHom.finsetSum_apply]
    have h1 := vertexEuler_mem hΦ v h0
    simp only [map_sub, map_sum, map_smul, vertexEuler_frobenius_mul hℓ hℓ1 hq hΦ v (hrdeg _),
      vertexEuler_of_mem hΦ v hndeg, euler, action_toFramed_mul v _ (hζ v _), hE] at h1
    have h2 := sub_mem h1 (Submodule.smul_of_tower_mem _
      (((ℓ : ℤ) * (m * k : ℕ) * θ v * d v : ℤ) : ℂ) h0)
    have h3 := Submodule.smul_of_tower_mem _ (ℓ : ℂ)⁻¹ h2
    convert h3 using 1
    have hl' : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hl
    simp only [Matrix.trace_one, Fintype.card_fin, Finset.sum_add_distrib, Finset.smul_sum,
      smul_sub, smul_add, smul_smul]
    push_cast
    simp only [mul_sub, sub_mul, sub_smul, Finset.sum_sub_distrib, ← mul_assoc,
      inv_mul_cancel₀ hl', one_smul, one_mul]
    match_scalars <;> field_simp
    ring
  · have h1 := key (lieAlgebra.e (gl (d v)) ℂ p) (RestrictedUq.E _ ℂ q p ℓ) (by
      rw [(hgl v).map_E, hord, if_pos dvd_rfl, Nat.div_self (by omega)]
      simp [envelopingAlgebra.E]) ((hn.2 v).2 p ℓ hl).1
    rw [lieVectorRep_e] at h1
    simpa [Matrix.trace_single_eq_of_ne _ _ _ (show lowIndex (d v) p ≠ highIndex (d v) p by
      simp [lowIndex, highIndex, Fin.ext_iff])] using h1
  · have h1 := key (lieAlgebra.f (gl (d v)) ℂ p) (RestrictedUq.F _ ℂ q p ℓ) (by
      rw [(hgl v).map_F, hord, if_pos dvd_rfl, Nat.div_self (by omega)]
      simp [envelopingAlgebra.F]) ((hn.2 v).2 p ℓ hl).2
    rw [lieVectorRep_f] at h1
    simpa [Matrix.trace_single_eq_of_ne _ _ _ (show highIndex (d v) p ≠ lowIndex (d v) p by
      simp [lowIndex, highIndex, Fin.ext_iff])] using h1

include hgl in
set_option backward.isDefEq.respectTransparency false in
/-- **Semi-invariant coefficients.**  A homogeneous semi-invariant that is a combination of
homogeneous semi-invariants `r i` over `O(M_fr(Q, d)°)` modulo the moment ideal is, after
multiplying by `f ^ N`, one with semi-invariant coefficients. -/
theorem exists_semiInvariant_coefficients {m : ℕ}
    (f : (FramedCoordinateRing.action Q d).semiInvariants (reductionFibre ℓ ξ) θ m)
    {ι : Type} [Fintype ι] (K : ι → ℕ) (r : ι → DetLocalizedQuantumQuiverAlgebra q Q d)
    (hr : ∀ i, r i ∈ QuantumGlModuleAlgebra.semiInvariants
      (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ (m * K i))
    (hrdeg : ∀ i, r i ∈ DetLocalizedQuantumQuiverAlgebra.degreePart Q d q
      fun v => (ℓ : ℤ) * (m * K i : ℕ) * θ v * d v)
    (N : ℕ) (hN : ∀ i, K i ≤ N) {k : ℕ} {n : DetLocalizedQuantumQuiverAlgebra q Q d}
    (hn : n ∈ QuantumGlModuleAlgebra.semiInvariants
      (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ (m * k))
    (hndeg : n ∈ DetLocalizedQuantumQuiverAlgebra.degreePart Q d q
      fun v => (ℓ : ℤ) * (m * k : ℕ) * θ v * d v)
    (z : ι → FramedCoordinateRing ℂ Q d)
    (hz : ∑ i, frobeniusEmbedding Q d hℓ hℓ1 hq (z i) * r i - n ∈ reductionIdeal q ξ) :
    ∃ b : ι → FramedCoordinateRing ℂ Q d,
      (∀ i, b i ∈ (FramedCoordinateRing.action Q d).semiInvariants (reductionFibre ℓ ξ) θ
        (m * (k + N - K i))) ∧
      ∑ i, frobeniusEmbedding Q d hℓ hℓ1 hq (b i) * r i -
        frobeniusEmbedding Q d hℓ hℓ1 hq (f : FramedCoordinateRing ℂ Q d) ^ N * n ∈
          reductionIdeal q ξ := by
  obtain ⟨ζ, hζ, p, hp⟩ := exists_invariant_denominator z
  let J := (reductionIdeal (Q := Q) (d := d) q ξ).restrictScalars ℂ
  let φ := frobeniusCombination hℓ hℓ1 hq r ζ
  have hLn : (J.mkQ ∘ₗ φ) p = J.mkQ n := by
    refine (Submodule.Quotient.eq J).2 ?_
    change φ p - n ∈ reductionIdeal q ξ
    simpa only [φ, frobeniusCombination_apply, ← hp] using hz
  obtain ⟨x, hxL, hx⟩ := exists_twisted_killed
    (fun v i => (((m : ℤ) * ((k : ℤ) - K i) * θ v : ℤ) : ℂ)) (fun v i => map_intCast _ _)
    (J.mkQ ∘ₗ φ) p (fun v A hA x t hxt => by
      rw [hLn, ← map_smul] at hxt
      exact (Submodule.Quotient.mk_eq_zero J).2 (twistedDerivation_mem hℓ hℓ1 hq hgl K hr hrdeg hn
        hndeg hζ v hA ((Submodule.Quotient.eq J).1 hxt)))
  refine ⟨fun i => polyToFramed (x i) * ζ * (f : FramedCoordinateRing ℂ Q d) ^ N, fun i => ?_, ?_⟩
  · refine mul_mem_semiInvariants_of_eigen (a := (m : ℤ) * ((k : ℤ) - K i)) (N := m * N) ?_ hζ
      (fun v A hA => hx v A hA i) rfl (QuiverSections.pow_semiInvariant _ θ _ f.2 N)
    rw [Nat.cast_mul, Nat.cast_sub (show K i ≤ k + N by have := hN i; omega), Nat.cast_add,
      Nat.cast_mul]
    ring
  · have h0 : φ x - n ∈ reductionIdeal q ξ := (Submodule.Quotient.eq J).1 (hxL.trans hLn)
    convert Submodule.smul_mem _ (frobeniusEmbedding Q d hℓ hℓ1 hq
      ((f : FramedCoordinateRing ℂ Q d) ^ N)) h0 using 1
    simp only [φ, frobeniusCombination_apply, smul_eq_mul, mul_sub,
      Finset.mul_sum, map_pow, ← mul_assoc]
    refine congrArg (· - _) (Finset.sum_congr rfl fun i _ => ?_)
    rw [← map_pow, ← map_mul, mul_comm ((f : FramedCoordinateRing ℂ Q d) ^ N)]

end ShortProofs.QuiverFinite

end
