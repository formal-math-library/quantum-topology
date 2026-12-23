import Canon.Other.Proofs.CharacterVariety.CurveLift
import Canon.Other.Proofs.Lemmas.CharacterVariety.CoordinatePoints
import Canon.Other.Proofs.Lemmas.CharacterVariety.SmoothModelPoint
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.RingHom.FiniteType
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Every ideal point of a curve of characters has a lift

For a finitely generated group every complex point of a curve of characters comes from a
representation, so some prime of the representation algebra lies over the curve. A closed point
of the fibre over the generic point cuts out a curve of representations mapping densely, and a
valuation subring dominating the local ring of the ideal point gives the point above.
-/

open Polynomial
open scoped MatrixGroups TensorProduct

namespace Canon.CharacterVariety

universe u

/-- An affine domain over `ℂ` with a non-constant function and transcendence degree at most one
has dimension one. -/
theorem ringKrullDim_eq_one_of_transcendental {A : Type u} [CommRing A] [IsDomain A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] (htr : Algebra.trdeg ℂ A ≤ 1) {a : A} (ha : Transcendental ℂ a) :
    ringKrullDim A = 1 := by
  refine le_antisymm ?_ (not_lt.mp fun hlt => ?_)
  · obtain ⟨s, g, hg, hint⟩ := exists_integral_inj_algHom_of_fg ℂ A
    algebraize [g.toRingHom]
    have : Algebra.IsIntegral (MvPolynomial (Fin s) ℂ) A := ⟨hint⟩
    have : IsScalarTower ℂ (MvPolynomial (Fin s) ℂ) A :=
      IsScalarTower.of_algebraMap_eq fun c => (g.commutes c).symm
    have hg' : Function.Injective (algebraMap (MvPolynomial (Fin s) ℂ) A) := hg
    have : FaithfulSMul (MvPolynomial (Fin s) ℂ) A :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr hg'
    have hs := lift_trdeg_add_eq ℂ (MvPolynomial (Fin s) ℂ) (A := A)
    rw [MvPolynomial.trdeg_of_isDomain, trdeg_eq_zero] at hs
    simp only [Cardinal.lift_natCast, Cardinal.lift_zero, add_zero, Cardinal.mk_fin] at hs
    have hs1 : s ≤ 1 := by
      have h := Cardinal.lift_le.{0}.mpr htr
      rw [← hs, Cardinal.lift_one] at h
      exact_mod_cast h
    refine le_trans (Order.krullDim_le_of_strictMono
      (fun q : PrimeSpectrum A => q.comap (algebraMap (MvPolynomial (Fin s) ℂ) A))
      fun q q' h => Ideal.IsIntegral.comap_lt_comap h) ?_
    rw [← ringKrullDim, MvPolynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_field, Nat.card_fin, zero_add]
    exact_mod_cast hs1
  · have : Ring.KrullDimLE 0 A := Ring.krullDimLE_iff.mpr (Order.le_of_lt_succ hlt)
    have hA : IsField A := Ring.isField_iff_maximal_bot.mpr (Ideal.isMaximal_of_isPrime ⊥)
    let := hA.toField
    have : Module.Finite ℂ A := finite_of_finite_type_of_isJacobsonRing ℂ A
    exact ha (Algebra.IsAlgebraic.of_finite ℂ A |>.isAlgebraic a)

/-- In an affine algebra over `ℂ`, a prime modulo which `t` is transcendental lies in one whose
quotient has dimension one and in which `t` is still transcendental. -/
theorem exists_prime_curve_ge {R : Type u} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    (Q₀ : Ideal R) [Q₀.IsPrime] (t : R) (ht : Transcendental ℂ (Ideal.Quotient.mk Q₀ t)) :
    ∃ Q : Ideal R, Q.IsPrime ∧ Q₀ ≤ Q ∧ ringKrullDim (R ⧸ Q) = 1 ∧
      Transcendental ℂ (Ideal.Quotient.mk Q t) := by
  let τ := Polynomial.aeval (R := ℂ) t
  let : Algebra ℂ[X] R := τ.toRingHom.toAlgebra
  have : IsScalarTower ℂ ℂ[X] R := IsScalarTower.of_algebraMap_eq fun c => (τ.commutes c).symm
  have : Algebra.FiniteType ℂ[X] R := Algebra.FiniteType.of_restrictScalars_finiteType ℂ ℂ[X] R
  let F := FractionRing (R ⧸ Q₀)
  have hinj : Function.Injective (algebraMap ℂ[X] F) := by
    refine (injective_iff_map_eq_zero _).mpr fun p hp => transcendental_iff.mp ht p ?_
    rw [IsScalarTower.algebraMap_apply ℂ[X] (R ⧸ Q₀)] at hp
    rw [← Ideal.Quotient.mkₐ_eq_mk ℂ, Polynomial.aeval_algHom_apply]
    exact (map_eq_zero_iff _ (IsFractionRing.injective (R ⧸ Q₀) F)).mp hp
  let e : RatFunc ℂ →ₐ[ℂ[X]] F := IsFractionRing.liftAlgHom (g := Algebra.ofId ℂ[X] F) hinj
  let Φ : RatFunc ℂ ⊗[ℂ[X]] R →ₐ[ℂ[X]] F :=
    Algebra.TensorProduct.lift e (IsScalarTower.toAlgHom ℂ[X] R F) fun _ _ => Commute.all _ _
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (RingHom.ker Φ) (RingHom.ker_ne_top Φ)
  let r : R →ₐ[ℂ[X]] (RatFunc ℂ ⊗[ℂ[X]] R) ⧸ M :=
    (Ideal.Quotient.mkₐ ℂ[X] M).comp Algebra.TensorProduct.includeRight
  let := Ideal.Quotient.field M
  have : Algebra.FiniteType (RatFunc ℂ) ((RatFunc ℂ ⊗[ℂ[X]] R) ⧸ M) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ (RatFunc ℂ) M)
      Ideal.Quotient.mk_surjective
  have : Module.Finite (RatFunc ℂ) ((RatFunc ℂ ⊗[ℂ[X]] R) ⧸ M) :=
    finite_of_finite_type_of_isJacobsonRing (RatFunc ℂ) _
  have hQ : (RingHom.ker r).IsPrime := RingHom.ker_isPrime r
  have htrans : Transcendental ℂ (Ideal.Quotient.mk (RingHom.ker r) t) := by
    refine transcendental_iff.mpr fun p hp => ?_
    rw [← Ideal.Quotient.mkₐ_eq_mk ℂ, Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker] at hp
    have : algebraMap ℂ[X] ((RatFunc ℂ ⊗[ℂ[X]] R) ⧸ M) p = 0 := (r.commutes p).symm.trans hp
    rw [IsScalarTower.algebraMap_apply ℂ[X] (RatFunc ℂ)] at this
    exact (map_eq_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mp
      ((map_eq_zero_iff _ (algebraMap (RatFunc ℂ) _).injective).mp this)
  refine ⟨RingHom.ker r, hQ, fun z hz => RingHom.mem_ker.mpr
    (Ideal.Quotient.eq_zero_iff_mem.mpr (hle (RingHom.mem_ker.mpr ?_))), ?_, htrans⟩
  · show Φ (1 ⊗ₜ z) = 0
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, IsScalarTower.toAlgHom_apply,
      IsScalarTower.algebraMap_apply R (R ⧸ Q₀) F, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.mpr hz, map_zero]
  · refine ringKrullDim_eq_one_of_transcendental ?_ htrans
    have : Algebra.IsAlgebraic ℂ[X] (RatFunc ℂ) :=
      IsLocalization.isAlgebraic _ (nonZeroDivisors _)
    have : Algebra.IsAlgebraic ℂ[X] ((RatFunc ℂ ⊗[ℂ[X]] R) ⧸ M) :=
      Algebra.IsAlgebraic.trans _ (RatFunc ℂ) _
    have : FaithfulSMul ℂ[X] ((RatFunc ℂ ⊗[ℂ[X]] R) ⧸ M) := by
      refine (faithfulSMul_iff_algebraMap_injective _ _).mpr ?_
      rw [IsScalarTower.algebraMap_eq ℂ[X] (RatFunc ℂ)]
      exact (algebraMap (RatFunc ℂ) _).injective.comp (IsFractionRing.injective ℂ[X] (RatFunc ℂ))
    have hT := lift_trdeg_add_eq ℂ ℂ[X] (A := (RatFunc ℂ ⊗[ℂ[X]] R) ⧸ M)
    rw [trdeg_eq_zero (R := ℂ[X]), Polynomial.trdeg_of_isDomain] at hT
    refine (trdeg_le_of_injective (Ideal.kerLiftAlg (r.restrictScalars ℂ))
      (Ideal.kerLiftAlg_injective _)).trans ?_
    rw [← Cardinal.lift_le.{0}, Cardinal.lift_one]
    simpa using hT.ge

/-- A prime over the ideal of a curve in which some function stays non-constant is that ideal. -/
theorem eq_comap_of_transcendental {S A : Type*} [CommRing S] [Algebra ℂ S] [CommRing A]
    [Algebra ℂ A] {φ : S →ₐ[ℂ] A} (hφ : Function.Surjective φ) {P : Ideal A} [P.IsPrime]
    (hP : IsCurve P) {Q : Ideal S} [Q.IsPrime] (hle : P.comap φ ≤ Q) {f : S}
    (hf : Transcendental ℂ (Ideal.Quotient.mk Q f)) : P.comap φ = Q := by
  refine le_antisymm hle fun p hp => ?_
  have := hP.finiteType
  let π : S →ₐ[ℂ] A ⧸ P := (Ideal.Quotient.mkₐ ℂ P).comp φ
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective.comp hφ
  have hk : RingHom.ker π ≤ Q := fun z hz =>
    hle (Ideal.mem_comap.mpr (Ideal.Quotient.eq_zero_iff_mem.mp
      (show Ideal.Quotient.mk P (φ z) = 0 from RingHom.mem_ker.mp hz)))
  by_contra hpP
  have hqp : (Q.map π).IsPrime := Ideal.map_isPrime_of_surjective hπ hk
  have hq0 : Q.map π ≠ ⊥ := fun h0 => hpP (Ideal.mem_comap.mpr
    (Ideal.Quotient.eq_zero_iff_mem.mp (Ideal.mem_bot.mp (h0 ▸ Ideal.mem_map_of_mem π hp))))
  have : Ring.KrullDimLE 1 (A ⧸ P) := Ring.krullDimLE_iff.mpr hP.dim_eq_one.le
  have hqm := hqp.isMaximal_of_ne_bot hq0
  obtain ⟨ψ, hψ⟩ := exists_algHom_le_ker hqm.ne_top (k := ℂ)
  have hker : RingHom.ker ψ = Q.map π := (hqm.eq_of_le (RingHom.ker_ne_top ψ) hψ).symm
  have hc : f - algebraMap ℂ S (ψ (π f)) ∈ Q := by
    have h : f - algebraMap ℂ S (ψ (π f)) ∈ (Q.map π).comap π := by
      rw [Ideal.mem_comap, ← hker, RingHom.mem_ker]
      simp
    rw [Ideal.comap_map_of_surjective' π hπ, sup_eq_left.mpr hk] at h
    exact h
  refine X_sub_C_ne_zero (ψ (π f)) (transcendental_iff.mp hf _ ?_)
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub] at hc
  simpa using hc

/-- Primes with one contraction to an algebra mapping onto the first algebra give an
embedding of residue fields. -/
theorem exists_residueField_algHom {S A B : Type*} [CommRing S] [Algebra ℂ S] [CommRing A]
    [Algebra ℂ A] [CommRing B] [Algebra ℂ B] {φ : S →ₐ[ℂ] A} (hφ : Function.Surjective φ)
    (ψ : S →ₐ[ℂ] B) {P : Ideal A} [P.IsPrime] {Q : Ideal B} [Q.IsPrime]
    (h : P.comap φ = Q.comap ψ) : ∃ i : P.ResidueField →ₐ[ℂ] Q.ResidueField,
      ∀ z, i (algebraMap A P.ResidueField (φ z)) = algebraMap B Q.ResidueField (ψ z) := by
  let j : A →ₐ[ℂ] B ⧸ Q :=
    AlgHom.liftOfSurjective φ hφ ((Ideal.Quotient.mkₐ ℂ Q).comp ψ) fun z hz =>
      RingHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_comap.mp
        (h.le (Ideal.mem_comap.mpr ((RingHom.mem_ker.mp hz : φ z = 0) ▸ zero_mem P)))))
  have hj : ∀ z, j (φ z) = Ideal.Quotient.mk Q (ψ z) := fun z =>
    AlgHom.liftOfSurjective_apply _ _ _ _ z
  have hjP : ∀ z, j z = 0 ↔ z ∈ P := fun z => by
    obtain ⟨z, rfl⟩ := hφ z
    rw [hj, Ideal.Quotient.eq_zero_iff_mem]
    exact (SetLike.ext_iff.mp h z).symm
  let jP : A ⧸ P →ₐ[ℂ] Q.ResidueField :=
    (IsScalarTower.toAlgHom ℂ (B ⧸ Q) Q.ResidueField).comp
      (Ideal.Quotient.liftₐ P j fun z hz => (hjP z).mpr hz)
  have hjinj : Function.Injective jP := by
    refine (IsFractionRing.injective (B ⧸ Q) Q.ResidueField).comp
      ((injective_iff_map_eq_zero _).mpr fun z hz => ?_)
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hjP z).mp hz)
  refine ⟨IsFractionRing.liftAlgHom (g := jP) hjinj, fun z => ?_⟩
  rw [IsScalarTower.algebraMap_apply A (A ⧸ P) P.ResidueField,
    IsScalarTower.algebraMap_apply B (B ⧸ Q) Q.ResidueField]
  show IsFractionRing.lift hjinj (algebraMap (A ⧸ P) P.ResidueField (Ideal.Quotient.mk P (φ z))) = _
  rw [IsFractionRing.lift_algebraMap]
  exact congrArg (algebraMap (B ⧸ Q) Q.ResidueField) (hj z)

/-- A valuation subring of a field is the contraction of one of every extension field. -/
theorem exists_valuationSubring_mem_iff {K L : Type*} [Field K] [Field L] (i : K →+* L)
    (x : ValuationSubring K) : ∃ y : ValuationSubring L, ∀ z, i z ∈ y ↔ z ∈ x := by
  obtain ⟨y, hxy, hloc⟩ := IsLocalRing.exists_factor_valuationRing (i.comp x.subtype)
  refine ⟨y, fun z => ⟨fun hz => by_contra fun hzx => ?_, fun hz => hxy ⟨z, hz⟩⟩⟩
  have hz' : z⁻¹ ∈ x := (x.mem_or_inv_mem z).resolve_left hzx
  have hz0 : z ≠ 0 := fun h0 => hzx (h0 ▸ zero_mem x)
  have hu := hloc.map_nonunit ⟨z⁻¹, hz'⟩ (isUnit_iff_exists_inv.mpr ⟨⟨i z, hz⟩, Subtype.ext ?_⟩)
  · obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hu
    exact hzx (inv_inv z ▸ inv_eq_of_mul_eq_one_right (congrArg Subtype.val hw) ▸ w.2)
  · show i z⁻¹ * i z = 1
    rw [← map_mul, inv_mul_cancel₀ hz0, map_one]

variable {G : Type u} [Group G]

/-- A finitely generated group has a representation algebra of finite type. -/
theorem finiteType_representationRing_of_fg [Group.FG G] :
    Algebra.FiniteType ℂ (representationRing G) := by
  obtain ⟨S, hS⟩ := Group.fg_iff.1 ‹Group.FG G›
  obtain ⟨n, a, rfl⟩ := Set.Finite.fin_embedding hS.2
  exact finiteType_representationRing hS.1

/-- Polynomials in symbols for the group elements give every regular function of characters. -/
theorem characterPolynomialMap_range : (characterPolynomialMap G).range = ⊤ := by
  refine top_le_iff.mp ?_
  rintro ⟨f, hf⟩ -
  induction hf using Algebra.adjoin_induction with
  | mem f hm => obtain ⟨g, rfl⟩ := hm; exact ⟨MvPolynomial.X g, MvPolynomial.aeval_X _ _⟩
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add a b _ _ iha ihb => exact add_mem iha ihb
  | mul a b _ _ iha ihb => exact mul_mem iha ihb

/-- A polynomial in traces has one value at a representation, read on the character or on the
representation. -/
theorem characterPolynomialMap_evalRepresentation (p : MvPolynomial G ℂ) (ρ : G →* SL(2, ℂ)) :
    (characterPolynomialMap G p).1 ⟨character ρ, Set.mem_range_self ρ⟩ =
      evalRepresentation ρ (representationPolynomialMap G p) := by
  refine DFunLike.congr_fun (MvPolynomial.algHom_ext (f := ((Pi.evalAlgHom ℂ (fun _ => ℂ)
    ⟨character ρ, Set.mem_range_self ρ⟩).comp (coordinateRing G).val).comp
      (characterPolynomialMap G))
    (g := (evalRepresentation ρ).comp (representationPolynomialMap G)) fun g => ?_) p
  simp [characterPolynomialMap, representationPolynomialMap, regularTraceFunction, traceFunction,
    traceElement, evalRepresentation_trace, character]

/-- A polynomial in traces that lies in the extension of a curve's ideal to the representations
vanishes on the curve. -/
theorem comap_map_comap_le [Group.FG G] (P : Ideal (coordinateRing G)) [P.IsPrime]
    [Algebra.FiniteType ℂ (coordinateRing G ⧸ P)] :
    ((P.comap (characterPolynomialMap G)).map (representationPolynomialMap G)).comap
      (representationPolynomialMap G) ≤ P.comap (characterPolynomialMap G) := by
  intro p hp
  rw [Ideal.mem_comap] at hp ⊢
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  by_contra hne
  have : IsJacobsonRing (coordinateRing G ⧸ P) := isJacobsonRing_of_finiteType (A := ℂ)
  obtain ⟨N, hN, hpN⟩ : ∃ N : Ideal (coordinateRing G ⧸ P), N.IsMaximal ∧
      Ideal.Quotient.mk P (characterPolynomialMap G p) ∉ N := by
    by_contra! hall
    refine hne ?_
    have hj : Ideal.jacobson (⊥ : Ideal (coordinateRing G ⧸ P)) = ⊥ :=
      IsJacobsonRing.out ‹_› Ideal.isPrime_bot.isRadical
    rw [← Ideal.mem_bot, ← hj, Ideal.jacobson, Ideal.mem_sInf]
    exact fun {J} hJ => hall J hJ.2
  obtain ⟨φ, hφ⟩ :=
    exists_algHom_le_ker (A := coordinateRing G ⧸ P) (k := ℂ) (I := N) hN.ne_top
  have hker : RingHom.ker φ = N := (hN.eq_of_le (RingHom.ker_ne_top φ) hφ).symm
  obtain ⟨⟨-, ρ, rfl⟩, hρ⟩ := exists_character_of_algHom (φ.comp (Ideal.Quotient.mkₐ ℂ P))
  have hle : (P.comap (characterPolynomialMap G)).map (representationPolynomialMap G) ≤
      RingHom.ker (evalRepresentation ρ) := by
    refine Ideal.map_le_iff_le_comap.mpr fun q hq => ?_
    rw [Ideal.mem_comap, RingHom.mem_ker, ← characterPolynomialMap_evalRepresentation, ← hρ]
    simp [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_comap.mp hq)]
  refine hpN (hker ▸ RingHom.mem_ker.mpr ?_)
  exact ((hρ _).trans (characterPolynomialMap_evalRepresentation p ρ)).trans (hle hp)

/-- Over every curve of characters of a finitely generated group lies a curve of representations
that maps densely onto it. -/
theorem exists_dominant_curve [Group.FG G] (P : Ideal (coordinateRing G)) [P.IsPrime]
    (hP : IsCurve P) : ∃ Q : Ideal (representationRing G), IsCurve Q ∧
      P.comap (characterPolynomialMap G) = Q.comap (representationPolynomialMap G) := by
  have := hP.finiteType
  have hfin : Algebra.FiniteType ℂ (representationRing G) := finiteType_representationRing_of_fg
  obtain ⟨Q₀, hQ₀, hQ₀P⟩ := (Ideal.comap_map_eq_self_iff_of_isPrime
    (f := (representationPolynomialMap G).toRingHom) (P.comap (characterPolynomialMap G))).mp
      (le_antisymm (comap_map_comap_le P) Ideal.le_comap_map)
  have hQ₀P : Q₀.comap (representationPolynomialMap G) = P.comap (characterPolynomialMap G) :=
    hQ₀P
  obtain ⟨a, ha⟩ : ∃ a : coordinateRing G ⧸ P, Transcendental ℂ a := by
    by_contra! hall
    have : Algebra.IsAlgebraic ℂ (coordinateRing G ⧸ P) :=
      ⟨fun a => not_not.mp (hall a)⟩
    have hf : IsField (coordinateRing G ⧸ P) := by
      have := isField_of_isIntegral_of_isField' (R := ℂ) (S := coordinateRing G ⧸ P)
        (Field.toIsField ℂ)
      exact this
    have h0 : ringKrullDim (coordinateRing G ⧸ P) = 0 :=
      ringKrullDim_eq_zero_of_isField (F := coordinateRing G ⧸ P) hf
    exact zero_ne_one (h0.symm.trans hP.dim_eq_one)
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨f, rfl⟩ := (AlgHom.range_eq_top _).mp (characterPolynomialMap_range (G := G)) f
  have htr : Transcendental ℂ (Ideal.Quotient.mk Q₀ (representationPolynomialMap G f)) := by
    refine transcendental_iff.mpr fun p hp => transcendental_iff.mp ha p ?_
    rw [← Ideal.Quotient.mkₐ_eq_mk ℂ, Polynomial.aeval_algHom_apply,
      Polynomial.aeval_algHom_apply] at hp ⊢
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap] at hp ⊢
    exact hQ₀P ▸ hp
  obtain ⟨Q, hQ, hQ₀le, hdim, htQ⟩ := exists_prime_curve_ge Q₀ _ htr
  refine ⟨Q, ⟨hQ, ?_, hdim⟩, ?_⟩
  · exact Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ Q) Ideal.Quotient.mk_surjective
  have hsurj : Function.Surjective (characterPolynomialMap G) :=
    (AlgHom.range_eq_top _).mp characterPolynomialMap_range
  refine eq_comap_of_transcendental hsurj hP (hQ₀P ▸ Ideal.comap_mono hQ₀le) (f := f) ?_
  refine transcendental_iff.mpr fun p hp => transcendental_iff.mp htQ p ?_
  rw [← Ideal.Quotient.mkₐ_eq_mk ℂ, Polynomial.aeval_algHom_apply,
    Polynomial.aeval_algHom_apply] at *
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at *
  exact hp

/-- On every curve of representations that maps densely onto a curve of characters, each ideal
point of the latter has an ideal point over it. -/
theorem exists_isLift_of_dominant {P : Ideal (coordinateRing G)} [P.IsPrime]
    {x : ValuationSubring P.ResidueField} (hx : IsIdealPoint P x)
    {Q : Ideal (representationRing G)} [Q.IsPrime] (hQ : IsCurve Q)
    (hPQ : P.comap (characterPolynomialMap G) = Q.comap (representationPolynomialMap G)) :
    ∃ y : ValuationSubring Q.ResidueField, IsLift P x Q y := by
  let φ := characterPolynomialMap G
  have hφ : Function.Surjective φ := (AlgHom.range_eq_top _).mp characterPolynomialMap_range
  obtain ⟨i, hi⟩ := exists_residueField_algHom hφ (representationPolynomialMap G) hPQ
  obtain ⟨y, hmem⟩ := exists_valuationSubring_mem_iff (i : P.ResidueField →+* Q.ResidueField) x
  refine ⟨y, hx, ⟨⟨hQ, fun c => ?_, fun htop => ?_⟩, ?_⟩, hPQ, fun p q hq => ?_⟩
  · rw [← i.commutes]
    exact (hmem _).mpr (hx.algebraMap_mem c)
  · exact hx.ne_top (SetLike.ext fun z => ⟨fun _ => trivial, fun _ =>
      (hmem z).mp (htop ▸ trivial)⟩)
  · obtain ⟨f, hf⟩ := hx.exists_pole
    obtain ⟨f, rfl⟩ := hφ f
    exact ⟨representationPolynomialMap G f, fun h => hf ((hmem _).mp (hi f ▸ h))⟩
  · rw [← hmem, map_div₀]
    show i _ / i _ ∈ y ↔ _
    rw [hi, hi]

/-- Every ideal point of a curve of characters of a finitely generated group has a lift. -/
theorem exists_isLift [Group.FG G] (P : Ideal (coordinateRing G)) [P.IsPrime]
    {x : ValuationSubring P.ResidueField} (hx : IsIdealPoint P x) :
    ∃ (Q : Ideal (representationRing G)) (_ : Q.IsPrime)
      (y : ValuationSubring Q.ResidueField), IsLift P x Q y := by
  obtain ⟨Q, hQ, hPQ⟩ := exists_dominant_curve P hx.isCurve
  have := hQ.isPrime
  exact ⟨Q, this, exists_isLift_of_dominant hx hQ hPQ⟩

end Canon.CharacterVariety
