import Canon.Lemmas.FurtherNotions.CoadjointNilpotents
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.TraceForm
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.TangentSpan
import Mathlib.RingTheory.Nullstellensatz

/-!
# Tangent vectors with nilpotent matrices

By the trace form of a representation, a tangent vector over a field gives a coadjoint vector.  The
latter is nilpotent exactly if the matrix of the former is: this holds over the ground field, hence
over every field by the Nullstellensatz.

## Main definitions

* `HopfAlgebra.traceDual`: the linear form of a tangent vector.
* `HopfAlgebra.universalTangent`: the universal tangent vector.

## Main results

* `HopfAlgebra.IsReductive.isNilpotentCoadjoint_iff`
-/

noncomputable section

universe u

open Matrix TensorProduct

namespace HopfAlgebra

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

variable (k H) in
/-- Point derivations as tangent vectors. -/
def pointTangent : PointDerivation k H ≃ₗ[k] tangentSpace k H k where
  toFun ξ := ⟨PointDerivation.toForm k H ξ, fun a b ↦ PointDerivation.toForm_mul ξ a b⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := PointDerivation.mk (v : H →ₗ[k] k) v.2
  left_inv _ := rfl
  right_inv _ := rfl

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {n : ℕ}
  {V : WeightRep D.torus n} [Finite ι] [Module.Finite ℤ X]

section

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FDComod.lieActionLieRingModule FDComod.lieActionLieModule

omit [Finite ι] [Module.Finite ℤ X] in
/-- Over the ground field, invariants vanish exactly at the vectors with nilpotent matrices. -/
theorem IsReductive.forall_lift_eq_zero_iff (hG : IsReductive k H)
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
    {v : tangentSpace k H k} {θ : Module.Dual k (PointDerivation k H)}
    (hθ : ∀ ξ, θ ξ = (V.tangentMat v * V.tangentMat (pointTangent k H ξ)).trace) :
    (∀ d, 0 < d → ∀ f ∈ LinearMap.range (SymmetricAlgebra.ι k (PointDerivation k H)) ^ d,
      (∀ g : WithConv (H →ₐ[k] k), adjointOnPolynomials g f = f) →
        SymmetricAlgebra.lift θ f = 0) ↔ IsNilpotent (V.tangentMat v) := by
  obtain ⟨M, b, hM⟩ := FDComod.exists_coeff_eq V.isComatrix
  have htop : Algebra.adjoin k (FDComod.coeffSpan M : Set H) = ⊤ := by
    rw [FDComod.coeffSpan_eq_span_of_basis M b _ (FDComod.coact_basis M b), hM,
        Algebra.adjoin_span, hV]
  obtain ⟨X', _, _, _, φ, hφ, hmax⟩ := exists_minimal_isTorus_ker (k := k) (H := H)
  have : FiniteDimensional k (PointDerivation k H) :=
    FiniteDimensional.of_injective M.lieAction.toLinearMap (FDComod.lieAction_injective htop)
  have hinj : Function.Injective (LieModule.traceForm k (PointDerivation k H) M) :=
    (injective_iff_map_eq_zero _).2 fun ξ hξ =>
      hG.eq_zero_of_forall_traceForm hφ htop
        (fun ξ ↦ hG.mem_range_torusLieHom_of_forall_lie_eq_zero hφ hmax) (LinearMap.congr_fun hξ)
  let κ : PointDerivation k H ≃ₗ[k] Module.Dual k (PointDerivation k H) :=
    .ofBijective _ ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).1 hinj⟩
  have hκ : κ ((pointTangent k H).symm v) = θ := LinearMap.ext fun ξ ↦ by
    rw [hθ]
    refine (traceForm_eq_trace M b _ _).trans ?_
    rw [hM]
    rfl
  have hnil : IsNilpotent (PointDerivation.differential M ((pointTangent k H).symm v)) ↔
      IsNilpotent (V.tangentMat v) := by
    rw [← LinearMap.isNilpotent_toMatrix_iff b]
    have h := FDComod.toMatrix_act M b (v : H →ₗ[k] k)
    rw [hM] at h
    exact iff_of_eq (congrArg IsNilpotent h)
  rw [← hnil, ← mem_nilpotentCone_iff_isNilpotent_action htop,
    ← FurtherNotions.isNilpotentCoadjoint_iff_mem_nilpotentCone hG κ
      (traceForm_lieAdjointRepresentation M), isNilpotentCoadjoint_iff_points,
    show coadjointValue ((1 : k) ⊗ₜ[k] κ ((pointTangent k H).symm v)) = θ from
      LinearMap.ext fun η => (mul_one _).trans (LinearMap.congr_fun hκ η)]

end

section

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Finite ι] [Module.Finite ℤ X]

/-- The linear form of a tangent vector by the trace form. -/
def traceDual (V : WeightRep D.torus n) {R : Type*} [CommRing R] [Algebra k R]
    (v : tangentSpace k H R) : PointDerivation k H →ₗ[k] R where
  toFun ξ := (V.tangentMat v * V.tangentMat
    (tangentBaseChange (Algebra.ofId k R) (pointTangent k H ξ))).trace
  map_add' ξ η := by rw [map_add, tangentBaseChange_add, map_add, mul_add, trace_add]
  map_smul' a ξ := by
    rw [map_smul, tangentBaseChange_smul, map_smul, Matrix.mul_smul, trace_smul, RingHom.id_apply,
      Algebra.smul_def a, smul_eq_mul]
    rfl

/-- The linear form is natural. -/
theorem comp_traceDual {R S : Type*} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (φ : R →ₐ[k] S) (v : tangentSpace k H R) :
    φ.toLinearMap ∘ₗ traceDual V v = traceDual V (tangentBaseChange φ v) :=
  LinearMap.ext fun ξ ↦ by
    refine (V.trace_tangentBaseChange φ v _).symm.trans ?_
    rw [tangentBaseChange_comp, Subsingleton.elim (φ.comp (Algebra.ofId k R)) (Algebra.ofId k S)]
    rfl

/-- Powers of the matrix of a tangent vector are natural. -/
theorem WeightRep.pow_tangentMat_apply {R S : Type*} [CommRing R] [Algebra k R] [CommRing S]
    [Algebra k S] (φ : R →ₐ[k] S) (v : tangentSpace k H R) (r : ℕ) (i j : Fin n) :
    (V.tangentMat (tangentBaseChange φ v) ^ r) i j = φ ((V.tangentMat v ^ r) i j) :=
  congrFun (congrFun (Matrix.map_pow _ (φ : R →+* S) r).symm i) j

/-- Polynomials in the linear form are natural. -/
theorem apply_lift_traceDual {R S : Type*} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (φ : R →ₐ[k] S) (v : tangentSpace k H R) (f : SymmetricAlgebra k (PointDerivation k H)) :
    φ (SymmetricAlgebra.lift (traceDual V v) f) =
      SymmetricAlgebra.lift (traceDual V (tangentBaseChange φ v)) f := by
  have h : φ.comp (SymmetricAlgebra.lift (traceDual V v)) =
      SymmetricAlgebra.lift (traceDual V (tangentBaseChange φ v)) :=
    SymmetricAlgebra.algHom_ext (by
      rw [← comp_traceDual]
      ext ξ
      simp)
  exact AlgHom.congr_fun h f

end

variable (k H) in
/-- The universal tangent vector, with values in the polynomials on the tangent space. -/
def universalTangent :
    tangentSpace k H (MvPolynomial (Fin (Module.finrank k (PointDerivation k H))) k) :=
  ∑ i, (MvPolynomial.X i : MvPolynomial _ k) • tangentBaseChange (Algebra.ofId k _)
    (pointTangent k H (Module.finBasis k (PointDerivation k H) i))

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Every tangent vector is a value of the universal one. -/
theorem CellDatum.exists_tangentBaseChange_universalTangent {K : Type*} [CommRing K] [Algebra k K]
    (D : CellDatum k H ι X Y) (v : tangentSpace k H K) :
    ∃ c, tangentBaseChange (MvPolynomial.aeval c) (universalTangent k H) = v := by
  obtain ⟨c, hc⟩ := D.exists_eq_sum_smul
    ((Module.finBasis k (PointDerivation k H)).map (pointTangent k H)) v
  refine ⟨c, ?_⟩
  rw [← hc, Finsupp.sum_fintype]
  on_goal 2 => exact fun i ↦ zero_smul _ _
  refine Subtype.ext (LinearMap.ext fun x ↦ ?_)
  simp only [tangentBaseChange, universalTangent, LinearMap.comp_apply,
    AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine (map_mul (MvPolynomial.aeval c) _ _).trans
    (congrArg₂ (· * ·) (MvPolynomial.aeval_X _ _) ?_)
  exact AlgHom.commutes _ _

/-- **A coadjoint vector is nilpotent exactly if its matrix is.** -/
theorem IsReductive.isNilpotentCoadjoint_iff (hG : IsReductive k H)
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
    {K : Type*} [Field K] [Algebra k K] {v : tangentSpace k H K}
    {s : K ⊗[k] Module.Dual k (PointDerivation k H)} (hs : coadjointValue s = traceDual V v) :
    IsNilpotentCoadjoint s ↔ IsNilpotent (V.tangentMat v) := by
  set u := universalTangent k H with hu
  obtain ⟨c, hc⟩ := D.exists_tangentBaseChange_universalTangent v
  refine isNilpotentCoadjoint_iff_points.trans
    ⟨fun h ↦ ⟨n, ?_⟩, fun ⟨r, hr⟩ d hd f hf hinv ↦ ?_⟩
  · let J := Ideal.span {p | ∃ d, 0 < d ∧
      ∃ f ∈ LinearMap.range (SymmetricAlgebra.ι k (PointDerivation k H)) ^ d,
        (∀ g : WithConv (H →ₐ[k] k), adjointOnPolynomials g f = f) ∧
          SymmetricAlgebra.lift (traceDual V u) f = p}
    have hP (i j : Fin n) : (V.tangentMat u ^ n) i j ∈ J.radical := by
      rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := k)]
      intro t ht
      have h1 : IsNilpotent (V.tangentMat (tangentBaseChange (MvPolynomial.aeval t) u)) :=
        (hG.forall_lift_eq_zero_iff hV fun ξ ↦ rfl).1 fun d hd f hf hinv ↦
          (apply_lift_traceDual (V := V) (MvPolynomial.aeval t) u f).symm.trans
            (ht _ (Ideal.subset_span ⟨d, hd, f, hf, hinv, rfl⟩))
      have h2 := V.pow_tangentMat_apply (MvPolynomial.aeval t) u n i j
      have h3 := Matrix.aeval_self_charpoly
        (V.tangentMat (tangentBaseChange (MvPolynomial.aeval t) u))
      rw [sub_eq_zero.1 (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h1).eq_zero, map_pow,
        Polynomial.aeval_X, Fintype.card_fin] at h3
      exact h2.symm.trans (congrFun (congrFun h3 i) j)
    have hJ : J ≤ RingHom.ker (MvPolynomial.aeval c : _ →ₐ[k] K) := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨d, hd, f, hf, hinv, rfl⟩
      refine (apply_lift_traceDual (V := V) (MvPolynomial.aeval c) u f).trans ?_
      rw [hc, ← hs]
      exact h d hd f hf hinv
    ext i j
    obtain ⟨q, hq⟩ := hP i j
    refine eq_zero_of_pow_eq_zero (n := q) ?_
    rw [← hc, V.pow_tangentMat_apply, ← map_pow]
    exact hJ hq
  · let J : Ideal (MvPolynomial (Fin (Module.finrank k (PointDerivation k H))) k) :=
      Ideal.span (Set.range fun p : Fin n × Fin n ↦ (V.tangentMat u ^ r) p.1 p.2)
    have hP : SymmetricAlgebra.lift (traceDual V u) f ∈ J.radical := by
      rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := k)]
      intro t ht
      rw [apply_lift_traceDual]
      refine (hG.forall_lift_eq_zero_iff hV (v := tangentBaseChange (MvPolynomial.aeval t) u)
        fun ξ ↦ rfl).2 ⟨r, Matrix.ext fun i j ↦ ?_⟩ d hd f hf hinv
      rw [V.pow_tangentMat_apply]
      exact ht _ (Ideal.subset_span ⟨(i, j), rfl⟩)
    obtain ⟨q, hq⟩ := hP
    rw [hs, ← hc, ← apply_lift_traceDual]
    refine eq_zero_of_pow_eq_zero (n := q) ?_
    rw [← map_pow]
    have hJ : J ≤ RingHom.ker (MvPolynomial.aeval c : _ →ₐ[k] K) := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨⟨i, j⟩, rfl⟩
      refine (V.pow_tangentMat_apply (MvPolynomial.aeval c) u r i j).symm.trans ?_
      rw [hc, hr]
      rfl
    exact hJ hq

end HopfAlgebra
