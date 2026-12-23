/-
Étale algebras over a line and their generic fibres.
-/
import Canon.Lemmas.StatementNotions.EtaleCohomology.Covers.BaseChange
import Canon.Lemmas.StatementNotions.EtaleCohomology.Kummer
import Canon.Lemmas.StatementNotions.EtaleCohomology.LineEquiv
import Canon.Lemmas.StatementNotions.EtaleCohomology.LocalEquiv
import Canon.Lemmas.StatementNotions.EtaleCohomology.Tube.GenericFibre

/-!
# Generic fibres of étale algebras over a line

Let `V` be an integrally closed domain with algebraically closed field of fractions `K`. An étale
algebra over `V[X]` and its base change to `K[X]` have the same cohomology of roots of unity.

## Main results

* `EtaleCohomology.UnitsResolution.isTorsionEquiv_includeRight`: the same for strict localisations
  of étale algebras over `V[X]` at maximal ideals.
* `EtaleCohomology.UnitsResolution.isTorsionEquiv_of_etale_polynomial`: the result.
-/

universe u v

open Polynomial TensorProduct

namespace StatementNotions

/-- Let `V` be an integrally closed domain with algebraically closed field of fractions and `m` a
maximal ideal of a `V`-algebra of finite type. Modulo `m` every element is a fraction of elements of
`V`. -/
theorem IsIntegrallyClosed.exists_smul_sub_mem_of_isMaximal (V K : Type*) [CommRing V] [IsDomain V]
    [Field K] [Algebra V K] [IsFractionRing V K] [IsIntegrallyClosed V] [IsAlgClosed K]
    {E : Type*} [CommRing E] [Algebra V E] [Algebra.FiniteType V E] (m : Ideal E) [m.IsMaximal]
    (t : E) : ∃ a b : V, algebraMap V E b ∉ m ∧ b • t - algebraMap V E a ∈ m := by
  let : Field (E ⧸ m) := Ideal.Quotient.field m
  let R : Subalgebra V (E ⧸ m) := ⊥
  have : Algebra.IsIntegral V R := ⟨fun ⟨x, hx⟩ => by
    obtain ⟨y, rfl⟩ := Algebra.mem_bot.1 hx
    exact isIntegral_algebraMap (R := V) (A := R)⟩
  let := FractionRing.liftAlgebra R (E ⧸ m)
  have : Algebra.FiniteType (FractionRing R) (E ⧸ m) :=
    .of_restrictScalars_finiteType V (FractionRing R) (E ⧸ m)
  have := finite_of_finite_type_of_isJacobsonRing (FractionRing R) (E ⧸ m)
  have : Algebra.IsAlgebraic R (E ⧸ m) :=
    IsFractionRing.comap_isAlgebraic_iff (K := FractionRing R).2 inferInstance
  obtain ⟨⟨y, hy⟩, hy0, hyt⟩ :=
    (Algebra.IsAlgebraic.isAlgebraic (R := R) (Ideal.Quotient.mk m t)).exists_integral_multiple
  obtain ⟨b, rfl⟩ := Algebra.mem_bot.1 hy
  obtain ⟨f, hf, hft⟩ := isIntegral_trans (R := V) _ hyt
  obtain ⟨a, -, ha⟩ := exists_isRoot_algebraMap_eq V K hf hft
  refine ⟨a, b, fun h => hy0 (Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.2 h)), ?_⟩
  rw [← Ideal.Quotient.eq, Algebra.smul_def, map_mul]
  exact ha.symm

namespace EtaleCohomology

open CategoryTheory

/-- A strict localisation of an étale algebra is a strict localisation of the base ring. -/
theorem IsStrictLocalization.of_etale (A : Type u) {E C : Type u} [CommRing A] [CommRing E]
    [CommRing C] [Algebra A E] [Algebra.Etale A E] [Algebra E C] [Algebra A C] [IsScalarTower A E C]
    (hC : IsStrictLocalization E C) : IsStrictLocalization A C where
  isLocalRing := hC.isLocalRing
  hasEtaleSections := hC.hasEtaleSections
  ind_etaleAlgebras := by
    obtain ⟨I, _, _, D, hD⟩ := hC.ind_etaleAlgebras
    refine ⟨I, inferInstance, inferInstance,
      (D.map (restrictScalars A E)).ofIso (restrictScalarsIso E C), fun i => ?_⟩
    have : Algebra.Etale E (D.diag.obj i) := hD i
    let := ((algebraMap E (D.diag.obj i)).comp (algebraMap A E)).toAlgebra
    have : IsScalarTower A E (D.diag.obj i) := .of_algebraMap_eq' rfl
    exact Algebra.Etale.comp A E (D.diag.obj i)

variable {k : Type u} [CommRing k] (J : UnitsResolution.{u, v} k)
  {V K : Type u} [CommRing V] [Field K] [Algebra V K] [IsAlgClosed K] [Algebra k K] {N : ℕ}

attribute [local instance] Polynomial.algebra

/-- The generic fibre of a filtered colimit of étale algebras over a line has no torsion cohomology
in degrees at least two. -/
theorem UnitsResolution.isTorsionBoundary_of_ind (hN : (N : K) ≠ 0) {C : Type u} [CommRing C]
    [Algebra V[X] C] (hC : ObjectProperty.ind.{u} (etaleAlgebras V[X]) (.of V[X] C)) {n : ℕ}
    {x : J.obj (n + 2) (K[X] ⊗[V[X]] C)} (hNx : N • x = 0) (hx : J.d (n + 2) _ x = 0) :
    J.IsTorsionBoundary N (n + 2) x := by
  obtain ⟨E, f, y, hE, hNy, hy, rfl⟩ := J.exists_torsion_cocycle_of_ind hC hNx hx
  have : Algebra.Etale V[X] E := hE
  exact (J.isTorsionBoundary_of_etale_polynomial hN hNy hy).map _

section Local

open Algebra.TensorProduct nonZeroDivisors

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable [IsDomain V] [IsIntegrallyClosed V] [IsFractionRing V K] [Algebra k V]
  [IsScalarTower k V K] {C : Type u} [CommRing C] [Algebra V[X] C] [Algebra k C]
  [IsScalarTower k V[X] C] (hC : IsStrictLocalization V[X] C)

include hC

/-- A strict localisation of the line over `V` and its generic fibre have the same cohomology, if
fractions of the generic fibre that are powers on a cover are powers. -/
theorem UnitsResolution.isTorsionEquiv_includeRight (hN0 : N ≠ 0) (hN : IsUnit (N : V))
    (hT : ∀ (F : Type u) [Field F] [Algebra (K[X] ⊗[V[X]] C) F]
      [IsFractionRing (K[X] ⊗[V[X]] C) F] (f : F), f ≠ 0 →
      ∀ (S : Type u) [CommRing S] [Algebra (K[X] ⊗[V[X]] C) S]
      [Algebra.Etale (K[X] ⊗[V[X]] C) S]
      [Module.FaithfullyFlat (K[X] ⊗[V[X]] C) S] (w : F ⊗[K[X] ⊗[V[X]] C] S), w ^ N = f ⊗ₜ 1 →
      ∃ g, g ^ N = f) :
    J.IsTorsionEquiv N
      ((includeRight : C →ₐ[V[X]] K[X] ⊗[V[X]] C).restrictScalars k) := by
  let T := K[X] ⊗[V[X]] C
  have := hC.isDomain
  have := hC.isIntegrallyClosed
  have := hC.hasEtaleSections
  have := Polynomial.isLocalization V⁰ K
  let M := Algebra.algebraMapSubmonoid C (V⁰.map Polynomial.C)
  have hM : M ≤ C⁰ := by
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    refine mem_nonZeroDivisors_of_ne_zero ((map_ne_zero_iff _ hC.algebraMap_injective).2 ?_)
    simpa using nonZeroDivisors.ne_zero ha
  have : IsLocalization M T := inferInstance
  have : IsDomain T := IsLocalization.isDomain_of_le_nonZeroDivisors T hM
  have : IsIntegrallyClosed T := isIntegrallyClosed_of_isLocalization T M hM
  have hinj : Function.Injective (algebraMap C T) := IsLocalization.injective T hM
  have hNC : IsUnit (N : C) := by simpa using (hN.map Polynomial.C).map (algebraMap V[X] C)
  have hNK : (N : K) ≠ 0 := by simpa using (hN.map (algebraMap V K)).ne_zero
  refine isTorsionEquiv_of_isTorsionAcyclic hN0 (J.isTorsionAcyclic_of_hasEtaleSections hN0 hNC)
    (fun n x hNx hx => ?_) (fun x _ h => hinj (h.trans (map_one _).symm)) fun y hy => ?_
  · cases n with
    | zero =>
      have : Module.Flat V[X] K[X] := IsLocalization.flat K[X] (V⁰.map Polynomial.C)
      have : FaithfulSMul K[X] T := (faithfulSMul_iff_algebraMap_injective _ _).2
        (includeLeft_injective (S := K[X]) hC.algebraMap_injective)
      have := hC.isAlgebraic
      have : Algebra.IsAlgebraic C T := IsLocalization.isAlgebraic T M
      have : Algebra.IsAlgebraic V[X] T := .trans V[X] C T
      have : Algebra.IsAlgebraic K[X] T := .extendScalars (R := V[X])
        (Polynomial.map_injective _ (IsFractionRing.injective V K))
      exact J.exists_torsion_d_eq_of_pow (F := FractionRing T)
        (fun _ => J.exists_d_eq_fractionRing K) hN0 (by simpa using hNC.map (algebraMap C T))
        (hT (FractionRing T)) hNx hx
    | succ n => exact J.isTorsionBoundary_of_ind hNK hC.ind_etaleAlgebras hNx hx
  · obtain ⟨⟨c, m⟩, h⟩ := IsLocalization.surj M y
    obtain ⟨z, hz⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff hN0).1 (Dvd.intro 1 (hinj (by
      rw [mul_one, map_pow, map_pow, ← h, mul_pow, hy, one_mul])) : (m : C) ^ N ∣ c ^ N)
    have hzy : algebraMap C T z = y := by
      refine (IsLocalization.map_units T m).mul_left_cancel ?_
      rw [← map_mul, ← hz, ← h, mul_comm]
    exact ⟨z, hinj (by rw [map_pow, hzy, hy, map_one]), hzy⟩

end Local

section Global

open nonZeroDivisors

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable [IsDomain V] [IsIntegrallyClosed V] [IsAlgClosed (FractionRing V)] [Algebra k V]
  (E E' : Type u) [CommRing E] [CommRing E'] [Algebra V[X] E] [Algebra.Etale V[X] E] [Algebra V E]
  [IsScalarTower V V[X] E] [Algebra k E] [IsScalarTower k V[X] E] [Algebra E E'] [Algebra k E']
  [IsScalarTower k E E'] [IsLocalization (Algebra.algebraMapSubmonoid E V⁰) E']

/-- An étale algebra over the line over `V` and its generic fibre have the same cohomology. -/
theorem UnitsResolution.isTorsionEquiv_of_etale_polynomial (k₀ : Type*) [Field k₀] [PerfectField k₀]
    [Algebra k₀ V] (hN0 : N ≠ 0) (hN : IsUnit (N : V)) :
    J.IsTorsionEquiv N (IsScalarTower.toAlgHom k E E') := by
  refine FlasqueComplex.isTorsionEquiv_of_isStrictLocalization
    fun E₁ C _ _ _ _ _ _ _ _ _ hC m hm hCm => ?_
  let : Algebra V[X] C := ((algebraMap E C).comp (algebraMap V[X] E)).toAlgebra
  have : IsScalarTower V[X] E C := .of_algebraMap_eq' rfl
  have hC' : IsStrictLocalization V[X] C := (hC.of_etale E).of_etale V[X]
  have : IsScalarTower k V[X] C := .of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply k E C, IsScalarTower.algebraMap_apply k V[X] E]
    rfl
  let K := FractionRing V
  let : Algebra V[X] E₁ := ((algebraMap E E₁).comp (algebraMap V[X] E)).toAlgebra
  have : IsScalarTower V[X] E E₁ := .of_algebraMap_eq' rfl
  have : IsScalarTower V[X] E₁ C := .of_algebraMap_eq fun p => by
    rw [IsScalarTower.algebraMap_apply V[X] E C, IsScalarTower.algebraMap_apply E E₁ C]
    rfl
  let : Algebra V E₁ := ((algebraMap V[X] E₁).comp Polynomial.C).toAlgebra
  have : IsScalarTower V V[X] E₁ := .of_algebraMap_eq' rfl
  have : Algebra.FiniteType V[X] E₁ := .trans (S := E) inferInstance inferInstance
  have : Algebra.FiniteType V E₁ := .trans (S := V[X]) inferInstance inferInstance
  obtain ⟨a, b, hb, hab⟩ := IsIntegrallyClosed.exists_smul_sub_mem_of_isMaximal V K m
    (algebraMap V[X] E₁ X)
  let : Algebra V C := ((algebraMap V[X] C).comp Polynomial.C).toAlgebra
  have : IsScalarTower V V[X] C := .of_algebraMap_eq' rfl
  have := Polynomial.isLocalization V⁰ K
  have hMC : Algebra.algebraMapSubmonoid C V⁰ =
      Algebra.algebraMapSubmonoid C (V⁰.map (Polynomial.C : V →+* V[X])) :=
    (Submonoid.map_map V⁰ _ _).symm
  have : IsLocalization (Algebra.algebraMapSubmonoid C V⁰) (K[X] ⊗[V[X]] C) := hMC ▸ inferInstance
  have h := J.isTorsionEquiv_includeRight (K := K) hC' hN0 hN
    fun F _ _ _ f hf S _ _ _ _ w hw => StatementNotions.EtaleTube.exists_pow_eq_of_cover k₀ K hC'
      (a := a) (b := b) (by rwa [IsScalarTower.algebraMap_apply V V[X] C,
        IsScalarTower.algebraMap_apply V[X] E₁ C, hCm]) (by
        rw [IsScalarTower.algebraMap_apply V[X] E₁ C, hCm, not_not, map_sub, map_mul]
        rwa [Algebra.smul_def] at hab)
      (fun h => hN.ne_zero (by rw [← map_natCast (algebraMap k₀ V), h, map_zero])) hf hw
  let M := Algebra.algebraMapSubmonoid C (V⁰.map Polynomial.C)
  have : IsLocalization M (K[X] ⊗[V[X]] C) := inferInstance
  have hM : Algebra.algebraMapSubmonoid C (Algebra.algebraMapSubmonoid E V⁰) = M := by
    refine (Submonoid.map_map _ _ _).trans (Eq.trans ?_ (Submonoid.map_map _ _ _).symm)
    refine congr_arg (Submonoid.map · V⁰) (MonoidHom.ext fun a => ?_)
    exact congr_arg (algebraMap E C) (IsScalarTower.algebraMap_apply V V[X] E a)
  have : IsLocalization M (C ⊗[E] E') := hM ▸ inferInstance
  let e := IsLocalization.algEquiv M (K[X] ⊗[V[X]] C) (C ⊗[E] E')
  have : IsScalarTower k C (K[X] ⊗[V[X]] C) := .of_algebraMap_eq fun r => by
    refine (congr_arg (· ⊗ₜ[V[X]] (1 : C)) (IsScalarTower.algebraMap_apply k V[X] K[X] r)).trans ?_
    rw [IsScalarTower.algebraMap_apply k V[X] C]
    exact Algebra.TensorProduct.tmul_one_eq_one_tmul _
  convert (FlasqueComplex.isTorsionEquiv_algEquiv (e.restrictScalars k)).comp h
  exact AlgHom.ext fun c => (e.commutes c).symm

end Global

end EtaleCohomology

end StatementNotions
