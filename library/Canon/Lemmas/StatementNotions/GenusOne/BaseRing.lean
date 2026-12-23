import Canon.Lemmas.QuantumGroup.DCK.LatticeRank
import Canon.Lemmas.RingTheory.EtaleIdempotent
import Canon.Lemmas.StatementNotions.GenusOne.CentralTraces
import Canon.Lemmas.StatementNotions.GenusOne.ClassicalCharacters
import Canon.Lemmas.StatementNotions.GenusOne.CommonBase
import Canon.Lemmas.StatementNotions.GenusOne.CoveringWeights
import Canon.Lemmas.StatementNotions.GenusOne.EtaleCentre
import Canon.Lemmas.StatementNotions.GenusOne.FixedFunctional
import Canon.Lemmas.StatementNotions.GenusOne.HalfRMatrixLaws
import Canon.Lemmas.StatementNotions.GenusOne.PowerCentre
import Canon.Lemmas.StatementNotions.GenusOne.StableClassFunctions
import Canon.Lemmas.StatementNotions.SurfaceRelations.ReductiveGroup

/-!
# The base ring of the quantum groups at two roots of unity

Near a point of the torus, the functions on a reductive group `G` have a regular local étale
neighbourhood `R`, to which the `l`-centres of the quantum groups of `G` at two roots of unity map.
For an element `x` of each quantum group it may be chosen such that a polynomial in `x` with
coefficients in `R` is an idempotent with the eigenvalues of `x`, where these are `0` and `1`.

## Main results

* `StatementNotions.GenusOne.exists_etale_isIdempotentElem`: an idempotent in an étale neighbourhood.
* `StatementNotions.GenusOne.HalfRMatrix.HasBase`: the properties of `R` for one root of unity.
* `StatementNotions.GenusOne.exists_hasBase`: the ring `R` for two roots of unity.
-/

noncomputable section

open AddMonoidAlgebra ChainFactorization HopfAlgebra IsLocalRing Multiplicative QuantumGroup
open SatakeCategory TensorProduct Uq
open FurtherNotions.QuantumGroup.ReductiveDatum ShortProofs.GoodLocus
open StatementNotions.SmallHopf (quantumTrace)
open scoped Polynomial

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q q' : ℂˣ} {w : List I}

namespace IsWeightTorus

variable {φ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ} (hφ : IsWeightTorus G φ)

include hφ

/-- **The class functions of a classical group** are the invariant functions on its torus. -/
theorem map_classFunctions {W : Subgroup (Λ ≃ₗ[ℤ] Λ)}
    (hW : W = Subgroup.closure (Set.range (rootDatum G).reflection)) :
    (classFunctions ℂ (ClassicalFunctions G)).map
      (φ : ClassicalFunctions G →ₐ[ℂ] AddMonoidAlgebra ℂ Λ) = torusInvariants ℂ W := by
  have := finiteType_classicalFunctions G
  have := isDomain_classicalFunctions G
  have : Finite G.cartan.roots := G.isFiniteType.finite_roots
  obtain ⟨F⟩ := hφ.nonempty_rootDecomposition
  have : (F.cellDatum (base G)).P.IsReduced := inferInstanceAs (rootDatum G).IsReduced
  exact GenusOne.map_classFunctions (F.cellDatum (base G)) F (base G) hW

/-- A class function of a classical group that vanishes on the torus is zero. -/
theorem eq_zero_of_mem_classFunctions {a : ClassicalFunctions G}
    (ha : a ∈ classFunctions ℂ (ClassicalFunctions G)) (h : φ a = 0) : a = 0 := by
  have := finiteType_classicalFunctions G
  have := isDomain_classicalFunctions G
  have : Finite G.cartan.roots := G.isFiniteType.finite_roots
  obtain ⟨F⟩ := hφ.nonempty_rootDecomposition
  have : (F.cellDatum (base G)).P.IsReduced := inferInstanceAs (rootDatum G).IsReduced
  obtain ⟨e, he⟩ := exists_classFunctions_equiv (F.cellDatum (base G)) F (base G) rfl
    (SurfaceRelations.isActSemisimple_of_hasStableComplements
      (hasStableComplements_classicalFunctions G))
  exact congrArg Subtype.val
    ((map_eq_zero_iff e e.injective).1 (Subtype.ext ((he ⟨a, ha⟩).trans h)))

end IsWeightTorus

/-- **An étale neighbourhood with an idempotent**: over an étale algebra `A` with a point over the
given point `p` of `Z`, a polynomial in the element `x` is idempotent. -/
theorem exists_etale_isIdempotentElem {H Z U : Type} [CommRing H] [Algebra ℂ H] [CommRing Z]
    [Algebra ℂ Z] {i : H →ₐ[ℂ] Z} (hi : i.toRingHom.FormallyEtale ∧ i.toRingHom.EssFiniteType)
    (p : Z →ₐ[ℂ] ℂ) [Ring U] [Algebra Z U] [Module.Finite Z U] (x : U) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (_ : Algebra Z A) (_ : IsScalarTower ℂ Z A)
      (i' : H →ₐ[ℂ] A) (p' : A →ₐ[ℂ] ℂ) (g : A[X]), Algebra.Etale Z A ∧
      (i'.toRingHom.FormallyEtale ∧ i'.toRingHom.EssFiniteType) ∧
      (∀ a, i' a = algebraMap Z A (i a)) ∧ (∀ z, p' (algebraMap Z A z) = p z) ∧
      IsIdempotentElem (Polynomial.aeval ((1 : A) ⊗ₜ[Z] x) g) ∧ p' (g.eval 0) = 0 ∧
      p' (g.eval 1) = 1 := by
  let _ : Algebra Z ℂ := p.toRingHom.toAlgebra
  obtain ⟨A, _, _, p', g, hA, h1, h2, h3⟩ :=
    Algebra.exists_etale_isIdempotentElem_aeval (A := Z) (k := ℂ) x
  let _ : Algebra ℂ A := ((algebraMap Z A).comp (algebraMap ℂ Z)).toAlgebra
  have : IsScalarTower ℂ Z A := .of_algebraMap_eq fun _ => rfl
  let _ : Algebra H Z := i.toRingHom.toAlgebra
  let _ : Algebra H A := ((algebraMap Z A).comp i.toRingHom).toAlgebra
  have : IsScalarTower H Z A := .of_algebraMap_eq fun _ => rfl
  have h4 : Algebra.FormallyEtale H Z := hi.1
  have h5 : Algebra.EssFiniteType H Z := hi.2
  exact ⟨A, inferInstance, inferInstance, inferInstance, inferInstance,
    (IsScalarTower.toAlgHom ℂ Z A).comp i,
    { (p' : A →+* ℂ) with commutes' := fun r => (p'.commutes _).trans (p.commutes r) }, g, hA,
    ⟨Algebra.FormallyEtale.comp H Z A, Algebra.EssFiniteType.comp H Z A⟩, fun _ => rfl, p'.commutes,
    h1, h2, h3⟩

/-- **A base ring for the quantum group** `U` at a root of unity `q` of order `l`: the `l`-centre
`Z` of `U` maps to the local ring `R`, compatibly with the functions on the group.  The invariant
functions `f` on the torus are central elements `h f` of `U`; at the `l`-th powers these lie in `Z`,
and in `R` they are germs at the point `s`.  Over `R` a polynomial in the element `x` of `U` is
idempotent. -/
def HalfRMatrix.HasBase (P : HalfRMatrix G q)
    (j : ClassicalFunctions G →ₐ[ℂ] latticeSpecialization ℂ G.weightDatum q)
    (hw : G.cartan.IsLongestWord w) (hg : IsGoodValue G.cartan q) (W : Subgroup (Λ ≃ₗ[ℤ] Λ)) (m : ℕ)
    (s t : Multiplicative Λ →* ℂˣ) (x : latticeSpecialization ℂ G.weightDatum q) {R : Type}
    [CommRing R] [IsLocalRing R] [Algebra ℂ R] [Algebra (ClassicalFunctions G) R]
    [Algebra (stableGerms W s) R] (ε : R →ₐ[ℂ] ℂ) : Prop :=
  ∃ (Z : Type) (_ : CommRing Z) (_ : Algebra ℂ Z)
    (_ : Algebra Z (latticeSpecialization ℂ G.weightDatum q))
    (_ : IsScalarTower ℂ Z (latticeSpecialization ℂ G.weightDatum q)) (_ : Algebra Z R)
    (_ : IsScalarTower ℂ Z R) (χ : torusInvariants ℂ W →ₐ[ℂ] Z)
    (h : torusInvariants ℂ W →ₐ[ℂ] latticeSpecialization ℂ G.weightDatum q),
    (Module.Flat Z R ∧ Algebra.FormallyUnramified Z R ∧ Algebra.EssFiniteType Z R) ∧
    -- the `l`-centre
    Function.Injective (algebraMap Z (latticeSpecialization ℂ G.weightDatum q)) ∧
    (∀ x, x ∈ (algebraMap Z (latticeSpecialization ℂ G.weightDatum q)).range ↔
      x ∈ Submodule.span ℂ (Set.range fun p =>
        latticeSpecialization.monomial G.weightDatum G.isFiniteType hg hw (orderOf q • p))) ∧
    -- the Harish-Chandra centre
    (∀ f u, h f * u = u * h f) ∧
    (∀ V (f : torusInvariants ℂ W), (f : AddMonoidAlgebra ℂ Λ) = repCharacter V →
      h f = entriesOf (P.matrix V) (quantumTrace G.twoRhoCoweight V)) ∧
    (∀ f, h (powerInvariants W (orderOf q) f) = algebraMap Z _ (χ f)) ∧
    (∀ f, algebraMap (stableGerms W s) R (expandInvariants W s (orderOf q * m) f) =
      algebraMap Z R (χ f)) ∧
    -- the values of the `l`-centre
    (∀ z a, algebraMap Z (latticeSpecialization ℂ G.weightDatum q) z = j a →
      algebraMap Z R z = algebraMap (ClassicalFunctions G) R a) ∧
    (∀ z x, algebraMap Z (latticeSpecialization ℂ G.weightDatum q) z =
      latticeSpecialization.K ℂ _ q (orderOf q • x) → ε (algebraMap Z R z) = t (ofAdd x)) ∧
    (∀ z r, algebraMap Z (latticeSpecialization ℂ G.weightDatum q) z =
      latticeSpecialization.ofRootLattice _
        (deConciniKacSpecialization.posRootVector ℂ G.cartan q w r) ^ orderOf q →
      algebraMap Z R z ∈ maximalIdeal R) ∧
    (∀ z r, algebraMap Z (latticeSpecialization ℂ G.weightDatum q) z =
      latticeSpecialization.ofRootLattice _
        (deConciniKacSpecialization.negRootVector ℂ G.cartan q w r) ^ orderOf q →
      algebraMap Z R z ∈ maximalIdeal R) ∧
    -- the idempotent
    ∃ g : R[X], IsIdempotentElem (Polynomial.aeval ((1 : R) ⊗ₜ[Z] x) g) ∧ ε (g.eval 0) = 0 ∧
      ε (g.eval 1) = 1

variable [hq : Fact (G.IsFrobeniusOrder q)] [hq' : Fact (G.IsFrobeniusOrder q')]
  {φ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ} {P : HalfRMatrix G q}
  {P' : HalfRMatrix G q'}
  {j : ClassicalFunctions G →ₐ[ℂ] latticeSpecialization ℂ G.weightDatum q}
  {j' : ClassicalFunctions G →ₐ[ℂ] latticeSpecialization ℂ G.weightDatum q'}

omit hq' in
/-- The properties of the base ring for one root of unity. -/
theorem HalfRMatrix.IsQuasi.hasBase (hP : P.IsQuasi) (hφ : IsWeightTorus G φ)
    {W : Subgroup (Λ ≃ₗ[ℤ] Λ)} (hW : W = Subgroup.closure (Set.range (rootDatum G).reflection))
    (hw : G.cartan.IsLongestWord w) (hg : IsGoodValue G.cartan q) {D : RibbonDatum G ℂ q}
    (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1) (hj : P.IsClassicalMap hq.1 j)
    (hinj : Function.Injective j)
    -- the `l`-centre
    {Z : Type} [CommRing Z] [Algebra ℂ Z] [Algebra Z (latticeSpecialization ℂ G.weightDatum q)]
    [IsScalarTower ℂ Z (latticeSpecialization ℂ G.weightDatum q)]
    (hZ : Function.Injective (algebraMap Z (latticeSpecialization ℂ G.weightDatum q)))
    (hZ' : ∀ x, x ∈ (algebraMap Z (latticeSpecialization ℂ G.weightDatum q)).range ↔
      x ∈ Submodule.span ℂ (Set.range fun p =>
        latticeSpecialization.monomial G.weightDatum G.isFiniteType hg hw (orderOf q • p)))
    {i : ClassicalFunctions G →ₐ[ℂ] Z} {π : Z →ₐ[ℂ] AddMonoidAlgebra ℂ Λ}
    (hi : ∀ a, algebraMap Z _ (i a) = j a)
    (hK : ∀ y z, algebraMap Z _ z = latticeSpecialization.K ℂ G.weightDatum q (orderOf q • y) →
      π z = single y 1)
    (hEF : ∀ p z, p.1 ≠ 0 ∨ p.2.2 ≠ 0 → algebraMap Z _ z =
      latticeSpecialization.monomial G.weightDatum G.isFiniteType hg hw (orderOf q • p) → π z = 0)
    -- the base ring
    {m : ℕ} {s t : Multiplicative Λ →* ℂˣ} {R : Type} [CommRing R] [IsLocalRing R] [Algebra ℂ R]
    [Algebra (ClassicalFunctions G) R] [Algebra (stableGerms W s) R] {ε : R →ₐ[ℂ] ℂ} [IsLocalHom ε]
    (hκ : ∀ f : torusInvariants ℂ W, ∀ a ∈ classFunctions ℂ (ClassicalFunctions G), φ a = f →
      algebraMap (stableGerms W s) R (expandInvariants W s (orderOf q * m) f) =
        algebraMap (ClassicalFunctions G) R a)
    -- the étale neighbourhood with the idempotent
    {A : Type} [CommRing A] [Algebra ℂ A] [Algebra Z A] [IsScalarTower ℂ Z A] [Algebra.Etale Z A]
    [Algebra A R] [IsScalarTower ℂ A R]
    (hR : Module.Flat A R ∧ Algebra.FormallyUnramified A R ∧ Algebra.EssFiniteType A R)
    (hiR : ∀ a, algebraMap A R (algebraMap Z A (i a)) = algebraMap (ClassicalFunctions G) R a)
    (hε : ∀ z, ε (algebraMap A R (algebraMap Z A z)) = torusValue t (π z))
    {x : latticeSpecialization ℂ G.weightDatum q} {g : A[X]}
    (hgx : IsIdempotentElem (Polynomial.aeval ((1 : A) ⊗ₜ[Z] x) g))
    (hg0 : ε (algebraMap A R (g.eval 0)) = 0) (hg1 : ε (algebraMap A R (g.eval 1)) = 1) :
    P.HasBase j hw hg W m s t x ε := by
  subst hW
  let _ : Algebra Z R := ((algebraMap A R).comp (algebraMap Z A)).toAlgebra
  have : IsScalarTower Z A R := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower ℂ Z R := .of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply ℂ A R, IsScalarTower.algebraMap_apply ℂ Z A]
    rfl
  obtain ⟨_, _, _⟩ := hR
  replace hiR (a) : algebraMap Z R (i a) = algebraMap (ClassicalFunctions G) R a := hiR a
  replace hε (z) : ε (algebraMap Z R z) = torusValue t (π z) := hε z
  let ψ : A ⊗[Z] latticeSpecialization ℂ G.weightDatum q →ₐ[Z]
      R ⊗[Z] latticeSpecialization ℂ G.weightDatum q :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom Z A R) (.id Z _)
  have hψ : ψ (Polynomial.aeval ((1 : A) ⊗ₜ[Z] x) g) =
      Polynomial.aeval ((1 : R) ⊗ₜ[Z] x) (g.map (algebraMap A R)) := by
    have h1 : ψ ((1 : A) ⊗ₜ x) = (1 : R) ⊗ₜ[Z] x :=
      (Algebra.TensorProduct.map_tmul _ _ 1 x).trans (by rw [map_one]; rfl)
    rw [← h1]
    refine Polynomial.map_aeval_eq_aeval_map (φ := algebraMap A R) (ψ := ψ.toRingHom)
      (RingHom.ext fun a => ?_) g _
    exact (Algebra.TensorProduct.map_tmul (IsScalarTower.toAlgHom Z A R) (.id Z _) a 1).symm
  obtain ⟨h, hh, hh'⟩ := hP.isRMatrix.exists_centralTrace (hP.isRMatrixLeg D).isRMatrixOn hD
  obtain ⟨χ, hχ⟩ := hj.exists_classFunctionHom hφ hh' hinj
  have hmax (z : Z) (hz : π z = 0) : algebraMap Z R z ∈ maximalIdeal R := by
    refine (mem_maximalIdeal _).2 fun hu => ?_
    have h1 := (hu.map ε).ne_zero
    rw [hε, hz, map_zero] at h1
    exact h1 rfl
  refine ⟨Z, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, i.comp χ, h, ⟨.trans Z A R, .comp Z A R, .comp Z A R⟩, hZ, hZ', hh,
    fun V f hf => ?_, fun f => ?_, fun f => ?_, fun z a hz => ?_, fun z x hz => ?_,
    fun z r hz => hmax z ?_, fun z r hz => hmax z ?_, g.map (algebraMap A R), hψ ▸ hgx.map ψ,
    (congrArg ε (Polynomial.eval_zero_map _ _)).trans hg0,
    (congrArg ε (Polynomial.eval_one_map _ _)).trans hg1⟩
  · rw [← hh' V]
    exact congrArg h (Subtype.ext hf)
  · rw [← (hχ f).2.2]
    exact (hi _).symm
  · rw [hκ f (χ f) (hχ f).1 (hχ f).2.1]
    exact (hiR _).symm
  · rw [← hiR, hZ (hz.trans (hi a).symm)]
  · rw [hε, hK x z hz, torusValue_single, one_mul]
  · refine hEF (0, 0, Pi.single r 1) z (.inr fun h => ?_) ?_
    · simpa using congrFun h r
    · rw [hz, ← map_pow, ← specMonomial_single_pos G.isFiniteType hg hw,
        latticeSpecialization.ofRootLattice_specMonomial, map_zero]
      simp [← Pi.single_smul]
  · obtain ⟨c, hc, hc'⟩ := exists_negRootVector_eq_smul (k := ℂ) G.isFiniteType hg w r
    have h0 : π (c⁻¹ ^ orderOf q • z) = 0 := by
      refine hEF (Pi.single r 1, 0, 0) _ (.inl fun h => ?_) ?_
      · simpa using congrFun h r
      · rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def, hz,
          ← smul_pow, hc', map_smul, inv_smul_smul₀ hc, ← map_pow,
          ← specMonomial_single_neg G.isFiniteType hg hw,
          latticeSpecialization.ofRootLattice_specMonomial, map_zero]
        simp [← Pi.single_smul]
    rwa [map_smul, smul_eq_zero_iff_right (pow_ne_zero _ (inv_ne_zero hc))] at h0

/-- **The base ring of the quantum groups at two roots of unity**, near a point `s` of the torus
with a square root `t⁻¹`, for an element of each quantum group. -/
theorem exists_hasBase (hφ : IsWeightTorus G φ) {W : Subgroup (Λ ≃ₗ[ℤ] Λ)}
    (hW : W = Subgroup.closure (Set.range (rootDatum G).reflection))
    (hw : G.cartan.IsLongestWord w) (hg : IsGoodValue G.cartan q) (hg' : IsGoodValue G.cartan q')
    -- the R-matrices
    {D : RibbonDatum G ℂ q} (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    {D' : RibbonDatum G ℂ q'} (hD' : ∀ x y : Λ, D'.bicharacter (orderOf q' • x) y = 1)
    (hP : P.IsQuasi) (hP' : P'.IsQuasi)
    (hj : P.IsClassicalMap hq.1 j) (hj' : P'.IsClassicalMap hq'.1 j')
    (hinj : Function.Injective j) (hinj' : Function.Injective j')
    -- the point
    {s t : Multiplicative Λ →* ℂˣ} (ht : ∀ x, (t x ^ 2)⁻¹ = s x)
    (x : latticeSpecialization ℂ G.weightDatum q) (x' : latticeSpecialization ℂ G.weightDatum q') :
    ∃ (R : Type) (_ : CommRing R) (_ : IsRegularLocalRing R) (_ : IsDomain R)
      (_ : IsIntegrallyClosed R) (_ : Algebra ℂ R) (_ : Algebra (ClassicalFunctions G) R)
      (_ : IsScalarTower ℂ (ClassicalFunctions G) R)
      (_ : Algebra.FormallyEtale (ClassicalFunctions G) R)
      (_ : Algebra.EssFiniteType (ClassicalFunctions G) R) (_ : Algebra (stableGerms W s) R)
      (ε : R →ₐ[ℂ] ℂ), IsLocalHom ε ∧ IsLocalHom (algebraMap (stableGerms W s) R) ∧
      (∀ a, ε (algebraMap (ClassicalFunctions G) R a) = torusValue s (φ a)) ∧
      (∀ f : torusInvariants ℂ W, ∀ a ∈ classFunctions ℂ (ClassicalFunctions G), φ a = f →
        algebraMap (stableGerms W s) R (expandInvariants W s (orderOf q * orderOf q') f) =
          algebraMap (ClassicalFunctions G) R a) ∧
      P.HasBase j hw hg W (orderOf q') s t x ε ∧ P'.HasBase j' hw hg' W (orderOf q) s t x' ε := by
  have := finiteType_classicalFunctions G
  have : Finite G.cartan.roots := G.isFiniteType.finite_roots
  have : Finite W := hW ▸ finite_closure_reflection (P := rootDatum G)
  have hid (q : ℂˣ) (u : latticeSpecialization ℂ G.weightDatum q) : latticeSpecialization.map
      (AddMonoidHom.id Λ) (fun _ => rfl) (fun _ _ => rfl) u = u := by
    refine DFunLike.congr_fun (g := AlgHom.id ℂ _) (AlgHom.ext_of_adjoin_eq_top
      latticeSpecialization.adjoin_eq_top ?_) u
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨x, rfl⟩) <;> simp
  have hN (y : Λ) : 1 • y ∈ (AddMonoidHom.id Λ).range := ⟨y, (one_smul ℕ y).symm⟩
  have hζ (q : ℂˣ) : IsPrimitiveRoot (q : ℂ) (orderOf q) :=
    IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf q)
  obtain ⟨Z, _, _, _, _, hZ, hZ'⟩ := latticeSpecialization.exists_powerCentre G.isFiniteType
    hq.1.one_lt hq.1.odd hq.1.coprime (hζ q) hg hw (injective_rootSum_weightDatum G)
  obtain ⟨Z', _, _, _, _, hZ₁, hZ₁'⟩ := latticeSpecialization.exists_powerCentre G.isFiniteType
    hq'.1.one_lt hq'.1.odd hq'.1.coprime (hζ q') hg' hw (injective_rootSum_weightDatum G)
  obtain ⟨i, π, h1, h2, h3, h4, h5⟩ := exists_formallyEtale_powerCentre (AddMonoidHom.id Λ)
    (fun _ => rfl) (fun _ _ => rfl) hq.1 hw Function.injective_id one_pos hN hg hj hinj hP.isRMatrix
    hφ hZ hZ'
  obtain ⟨i', π', h1', h2', h3', h4', h5'⟩ := exists_formallyEtale_powerCentre (AddMonoidHom.id Λ)
    (fun _ => rfl) (fun _ _ => rfl) hq'.1 hw Function.injective_id one_pos hN hg' hj' hinj'
    hP'.isRMatrix hφ hZ₁ hZ₁'
  simp only [hid] at h1 h1'
  have h6 (x : Λ) : t (ofAdd (-(2 • x))) = s (ofAdd x) := by
    rw [ofAdd_neg, map_inv, ofAdd_nsmul, map_pow, ht]
  -- étale neighbourhoods with idempotents
  obtain ⟨-, _, -⟩ := latticeSpecialization.free_and_finite_and_finrank G.isFiniteType hq.1.one_lt
    hq.1.odd hq.1.coprime (hζ q) hg hw (injective_rootSum_weightDatum G) hZ hZ'
  obtain ⟨-, _, -⟩ := latticeSpecialization.free_and_finite_and_finrank G.isFiniteType hq'.1.one_lt
    hq'.1.odd hq'.1.coprime (hζ q') hg' hw (injective_rootSum_weightDatum G) hZ₁ hZ₁'
  obtain ⟨A, _, _, _, _, i₁, p, g, _, hi₁, hi, hp, hgx, hg0, hg1⟩ :=
    exists_etale_isIdempotentElem h5 ((torusValue t).comp π) x
  obtain ⟨A', _, _, _, _, i₁', p', g', _, hi₁', hi', hp', hgx', hg0', hg1'⟩ :=
    exists_etale_isIdempotentElem h5' ((torusValue t).comp π') x'
  obtain ⟨R, r1, r2, r3, r4, r5, r6, r7, r8, r9, ε, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h17⟩ := exists_commonBase_of_torus (fun _ => hφ.eq_zero_of_mem_classFunctions)
      (hφ.map_classFunctions hW) hi₁ hi₁' (s := s) (p := p) (p' := p')
      (fun a => by rw [hi, hp, AlgHom.comp_apply, h2]; exact torusValue_mapDomain h6 _)
      (fun a => by rw [hi', hp', AlgHom.comp_apply, h2']; exact torusValue_mapDomain h6 _)
      (mul_ne_zero (zero_lt_one.trans hq.1.one_lt).ne' (zero_lt_one.trans hq'.1.one_lt).ne')
  have := h7.1
  have := h7.2.2.2
  refine ⟨R, r1, h7.1, h7.2.1, h7.2.2.1, r2, r3, r7, h8.1, h8.2, r6, ε, h7.2.2.2, h10, h13, h9,
    hP.hasBase hφ hW hw hg hD hj hinj hZ hZ' h1 h3 h4 h9 h16 (fun a => by rw [← hi, h11])
      (fun z => (h14 _).trans (hp z)) hgx ((h14 _).trans hg0) ((h14 _).trans hg1),
    hP'.hasBase hφ hW hw hg' hD' hj' hinj' hZ₁ hZ₁' h1' h3' h4' ?_ h17
      (fun a => by rw [← hi', h12]) (fun z => (h15 _).trans (hp' z)) hgx' ((h15 _).trans hg0')
      ((h15 _).trans hg1')⟩
  rwa [mul_comm]

end StatementNotions.GenusOne
