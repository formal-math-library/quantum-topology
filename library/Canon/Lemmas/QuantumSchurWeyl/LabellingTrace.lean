/-
Traces of the Specht representations are Laurent polynomials in the parameter.
-/
import Canon.Lemmas.Hecke.Seminormal.UniversalRing
import Canon.Lemmas.QuantumSchurWeyl.LabellingModule
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-!
# The traces of products of generators on the Specht representations

The trace of an element on a seminormal module is the trace of its block in the seminormal
matrix (`HeckeAlgebraB.Seminormal.trace_yrep`). For a product of generators it is a polynomial
with integer coefficients in the parameter: it is integral over `ℤ[X]`, which is integrally
closed (`HeckeAlgebraB.Seminormal.exists_polynomial_trace_yrep`). So the traces on
`HeckeAlgebraB.spechtRep` are given by integer Laurent polynomials in the parameter
(`HeckeAlgebraB.exists_laurent_trace_spechtRep`), and they tell the diagram
(`HeckeAlgebraB.eq_of_trace_spechtRep_eq`).
-/

universe u

/-- The trace of a matrix over a field that is integral over a subring is integral. -/
theorem Matrix.isIntegral_trace {R K : Type*} [CommRing R] [Field K] [Algebra R K] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {M : Matrix ι ι K} (h : IsIntegral R M) :
    IsIntegral R M.trace := by
  refine (isIntegral_algebraMap_iff (algebraMap K (AlgebraicClosure K)).injective).1 ?_
  have hM : IsIntegral R (M.map (algebraMap K (AlgebraicClosure K))) :=
    h.map ((IsScalarTower.toAlgHom R K (AlgebraicClosure K)).mapMatrix (m := ι))
  rw [show algebraMap K (AlgebraicClosure K) M.trace =
      (M.map (algebraMap K (AlgebraicClosure K))).trace from map_sum _ _ _,
    Matrix.trace_eq_sum_roots_charpoly]
  refine IsIntegral.multiset_sum fun r hr => ?_
  obtain ⟨p, hp, hp0⟩ := hM
  refine ⟨p, hp, ?_⟩
  have hr' := Matrix.mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots hr)
  have h1 := spectrum.subset_polynomial_aeval _
    (p.map (algebraMap R (AlgebraicClosure K))) ⟨r, hr', rfl⟩
  simp only [Polynomial.aeval_map_algebraMap, Polynomial.eval_map] at h1
  rw [Polynomial.aeval_def] at h1
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp at hr'
  · rw [hp0, spectrum.zero_eq] at h1
    exact h1

namespace HeckeAlgebraB

namespace Seminormal

variable {k : Type u} [Field k] {m : ℕ}

/-- The trace of an element on the seminormal module of a diagram is the sum of the diagonal
entries of its seminormal matrix over the tableaux of that shape. -/
theorem trace_yrep {t : kˣ} (ht : ContentRep.Admissible t) (hq : IsGeneric (t : k)) (μ : YD m)
    (x : HeckeAlgebraB k ((t : k) - 1) t m) :
    LinearMap.trace k _ (yrep hq μ x) = ∑ s : Std μ.1.cells m,
      ContentRep.seminormalRep ht m x (stdEquiv μ.1 m s).1 (stdEquiv μ.1 m s).1 := by
  classical
  rw [LinearMap.trace_eq_matrix_trace k Finsupp.basisSingleOne, Matrix.trace]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Finsupp.coe_basisSingleOne,
    Finsupp.basisSingleOne_repr, LinearEquiv.refl_apply]
  have h1 := LinearMap.congr_fun
    (congrArg (yrep hq μ) (matUnit_mul_mul_matUnit ht (rfl : _ = (stdEquiv μ.1 m s).1.shape) x))
    (Finsupp.single s 1)
  simp only [map_mul, map_smul, Module.End.mul_apply, LinearMap.smul_apply] at h1
  rw [yrep_matUnit_single_of_eq ht hq _ μ s rfl, yrep_matUnit_apply ht hq _ μ s rfl] at h1
  simpa using congrArg (fun y : Std μ.1.cells m →₀ k => y s) h1

open ContentRep in
/-- The trace of a product of generators on a seminormal module is the value at the parameter of
the block trace of the universal seminormal matrix. -/
theorem trace_yrep_prod_map_T {t : kˣ} (ht : Admissible t) (hq : IsGeneric (t : k)) (μ : YD m)
    (w : List (Fin (m - 1))) :
    LinearMap.trace k _ (yrep hq μ (w.map (T ((t : k) - 1) (t : k))).prod) =
      UAdm.lift ht (∑ s : Std μ.1.cells m, seminormalRep UAdm.admissible_tau m
        (w.map (T ((UAdm.tau : UAdm) - 1) (UAdm.tau : UAdm))).prod
        (stdEquiv μ.1 m s).1 (stdEquiv μ.1 m s).1) := by
  have hw : UAdm.specialize ht m (w.map (T ((UAdm.tau : UAdm) - 1) (UAdm.tau : UAdm))).prod =
      (w.map (T ((t : k) - 1) (t : k))).prod := by
    rw [map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i _ => UAdm.specialize_T ht i)
  rw [trace_yrep ht, ← hw, UAdm.seminormalRep_specialize, map_sum]
  rfl

open ContentRep in
/-- **The traces of products of generators are polynomials.** For a diagram and a product of
generators there is a polynomial with integer coefficients whose value at every generic
parameter is the trace of the product on the seminormal module. -/
theorem exists_polynomial_trace_yrep (μ : YD m) (w : List (Fin (m - 1))) :
    ∃ Q : Polynomial ℤ, ∀ {k : Type u} [Field k] (t : kˣ) (hq : IsGeneric (t : k)),
      LinearMap.trace k _ (yrep hq μ (w.map (T ((t : k) - 1) (t : k))).prod) =
        Q.eval₂ (Int.castRingHom k) (t : k) := by
  classical
  let S : UAdm := ∑ s : Std μ.1.cells m, seminormalRep UAdm.admissible_tau m
    (w.map (T ((UAdm.tau : UAdm) - 1) (UAdm.tau : UAdm))).prod
    (stdEquiv μ.1 m s).1 (stdEquiv μ.1 m s).1
  -- the trace at the fraction field of `ℤ[X]` is integral
  let K := FractionRing (Polynomial ℤ)
  have hX : algebraMap (Polynomial ℤ) K Polynomial.X ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial ℤ) K)).2 Polynomial.X_ne_zero
  let x : Kˣ := Units.mk0 _ hX
  have hA : Admissible x := by
    refine admissible_of_pow_ne_one x fun j hj h => ?_
    have h1 : (Polynomial.X : Polynomial ℤ) ^ j = 1 :=
      IsFractionRing.injective (Polynomial ℤ) K (by rw [map_pow, map_one]; exact h)
    have h2 := congrArg Polynomial.natDegree h1
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at h2
    omega
  have hGK : IsGeneric (x : K) := (isGeneric_iff_admissible x).2 hA
  have hfin := finite (Polynomial ℤ) (Polynomial.X - 1) Polynomial.X m
  have hint : IsIntegral (Polynomial ℤ) (UAdm.lift hA S) := by
    have ha : algebraMap (Polynomial ℤ) K (Polynomial.X - 1) = (x : K) - 1 := by
      simp [x]
    have hb : algebraMap (Polynomial ℤ) K Polynomial.X = (x : K) := rfl
    let ψ : HeckeAlgebraB (Polynomial ℤ) (Polynomial.X - 1) Polynomial.X m →ₐ[Polynomial ℤ]
        Module.End K (Std μ.1.cells m →₀ K) :=
      { (yrep hGK μ).toRingHom.comp
          ((congrParam m ha hb).toAlgHom.toRingHom.comp
            (mapRingHom (algebraMap (Polynomial ℤ) K) (Polynomial.X - 1) Polynomial.X m)) with
        commutes' := fun r => by
          change yrep hGK μ (congrParam m _ _ (mapRingHom _ _ _ m (algebraMap _ _ r))) = _
          rw [show algebraMap (Polynomial ℤ) (HeckeAlgebraB (Polynomial ℤ) (Polynomial.X - 1)
              Polynomial.X m) r = r • 1 from Algebra.algebraMap_eq_smul_one r, mapRingHom_smul,
            map_smul, map_smul]
          simp only [map_one]
          rw [← Algebra.algebraMap_eq_smul_one, ← IsScalarTower.algebraMap_apply] }
    have hψ : ∀ l : List (Fin (m - 1)), ψ (l.map (T (Polynomial.X - 1) Polynomial.X)).prod =
        yrep hGK μ (l.map (T ((x : K) - 1) (x : K))).prod := by
      intro l
      induction l with
      | nil => simp
      | cons i w ih =>
        simp only [List.map_cons, List.prod_cons, map_mul]
        refine congrArg₂ (· * ·) ?_ ih
        change yrep hGK μ (congrParam m _ _ (mapRingHom _ _ _ m (T _ _ i))) = _
        rw [mapRingHom_T, congrParam_apply_T]
    have h1 := (IsIntegral.of_finite (Polynomial ℤ)
      (w.map (T (Polynomial.X - 1) (Polynomial.X : Polynomial ℤ) (n := m))).prod).map ψ
    rw [hψ w] at h1
    have h2 := h1.map
      ((LinearMap.toMatrixAlgEquiv (Finsupp.basisSingleOne (R := K) (ι := Std μ.1.cells m))
        ).toAlgHom.restrictScalars (Polynomial ℤ))
    rw [← trace_yrep_prod_map_T hA hGK μ w, LinearMap.trace_eq_matrix_trace K Finsupp.basisSingleOne]
    exact Matrix.isIntegral_trace h2
  obtain ⟨Q, hQ⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
  refine ⟨Q, fun {k} _ t hq => ?_⟩
  have ht := (isGeneric_iff_admissible t).1 hq
  obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj UAdm.submonoid S
  have hSQ : S = algebraMap (Polynomial ℤ) UAdm Q := by
    have hlift : ∀ p : Polynomial ℤ, UAdm.lift hA (algebraMap (Polynomial ℤ) UAdm p) =
        algebraMap (Polynomial ℤ) K p := fun p => by
      refine congrFun (congrArg DFunLike.coe (?_ : (UAdm.lift hA).comp (algebraMap _ _) = _)) p
      refine Polynomial.ringHom_ext (fun c => by simp) ?_
      rw [RingHom.comp_apply, ← UAdm.coe_tau, UAdm.lift_tau]
      rfl
    have h1 := congrArg (UAdm.lift hA) has
    rw [map_mul, hlift, hlift, ← hQ, ← map_mul] at h1
    refine (IsLocalization.map_units UAdm s).mul_left_injective ?_
    simp only
    rw [has, ← map_mul, IsFractionRing.injective (Polynomial ℤ) K h1]
  rw [trace_yrep_prod_map_T ht hq μ w]
  change UAdm.lift ht S = _
  rw [hSQ, UAdm.lift_algebraMap]

end Seminormal

open Seminormal

variable {n : ℕ}

/-- The traces of a product of generators on the Specht representations of one diagram are
given by one Laurent polynomial with integer coefficients in the parameter. -/
theorem exists_laurent_trace_spechtRep (μ : YoungDiagram) (hμ : μ.card = n)
    (w : List (Fin (n - 1))) :
    ∃ P : LaurentPolynomial ℤ, ∀ {k : Type u} [Field k] (v : kˣ) (hv : IsGeneric ((v : k) * v)),
      LinearMap.trace k (spechtRep v hv μ hμ).V ((spechtRep v hv μ hμ).ρ (w.map (T _ _)).prod) =
        LaurentPolynomial.eval₂ (Int.castRingHom k) v P := by
  obtain ⟨Q, hQ⟩ := exists_polynomial_trace_yrep.{u} (⟨μ, hμ⟩ : YD n) w
  refine ⟨LaurentPolynomial.T (-(w.length : ℤ)) *
    Q.eval₂ LaurentPolynomial.C (LaurentPolynomial.T 2), fun {k} _ v hv => ?_⟩
  have h2 := hQ (v * v) hv
  simp only [Units.val_mul] at h2
  change LinearMap.trace k (Std μ.cells n →₀ k)
    (yrep hv (⟨μ, hμ⟩ : YD n) (sqEquiv v (w.map (T _ _)).prod)) = _
  rw [sqEquiv_prod_map_T, map_smul, map_smul, map_mul, LaurentPolynomial.eval₂_T_neg_n,
    smul_eq_mul]
  refine congrArg₂ (· * ·) (Units.val_pow_eq_pow_val _ _).symm (h2.trans ?_)
  rw [Polynomial.hom_eval₂]
  refine congrArg₂ (Polynomial.eval₂ · · Q) (RingHom.ext_int _ _) ?_
  rw [LaurentPolynomial.eval₂_T, zpow_two, Units.val_mul]

/-- The traces of the products of generators tell the Specht representations apart. -/
theorem eq_of_trace_spechtRep_eq {k : Type u} [Field k] {v : kˣ} (hv : IsGeneric ((v : k) * v))
    {μ ν : YoungDiagram} (hμ : μ.card = n) (hν : ν.card = n)
    (h : ∀ w : List (Fin (n - 1)),
      LinearMap.trace k _ ((spechtRep v hv μ hμ).ρ (w.map (T _ _)).prod) =
        LinearMap.trace k _ ((spechtRep v hv ν hν).ρ (w.map (T _ _)).prod)) : μ = ν := by
  classical
  have hspan : ∀ x, x ∈ Submodule.span k (Set.range fun w : List (Fin (n - 1)) =>
      (w.map (T ((v : k) - ((v⁻¹ : kˣ) : k)) 1 (n := n))).prod) := by
    intro x
    induction x using HeckeAlgebraB.induction_on with
    | scalar r =>
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], rfl⟩)
    | gen i => exact Submodule.subset_span ⟨[i], List.prod_singleton⟩
    | add a b ha hb => exact add_mem ha hb
    | mul a b ha hb =>
      have h' := Submodule.mul_mem_mul ha hb
      rw [Submodule.span_mul_span] at h'
      refine Submodule.span_mono ?_ h'
      rintro _ ⟨_, ⟨w, rfl⟩, _, ⟨w', rfl⟩, rfl⟩
      exact ⟨w ++ w', by simp [List.map_append, List.prod_append]⟩
  have hall : (LinearMap.trace k _).comp (spechtRep v hv μ hμ).ρ.toLinearMap =
      (LinearMap.trace k _).comp (spechtRep v hv ν hν).ρ.toLinearMap := by
    refine LinearMap.ext fun x => ?_
    induction hspan x using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, rfl⟩ := hy
      exact h w
    | zero => simp
    | add a b _ _ ha hb => simp only [map_add, ha, hb]
    | smul c a _ ha => simp only [map_smul, ha]
  obtain ⟨s₀⟩ : Nonempty (Std μ.cells n) := nonempty_std_yd (⟨μ, hμ⟩ : YD n)
  obtain ⟨U, hU⟩ := stdEquiv μ n s₀
  have hadm : ContentRep.Admissible (v * v) := (isGeneric_iff_admissible (v * v)).1 hv
  have hU' := LinearMap.congr_fun hall ((sqEquiv v).symm (ContentRep.matUnit hadm U U))
  have key : ∀ (ξ : YoungDiagram) (hξ : ξ.card = n),
      LinearMap.trace k _ ((spechtRep v hv ξ hξ).ρ ((sqEquiv v).symm
        (ContentRep.matUnit hadm U U))) = if U.shape = ξ then 1 else 0 := by
    intro ξ hξ
    change LinearMap.trace k (Std ξ.cells n →₀ k)
      (yrep hv (⟨ξ, hξ⟩ : YD n) (sqEquiv v ((sqEquiv v).symm _))) = _
    rw [AlgEquiv.apply_symm_apply]
    refine (trace_yrep hadm hv (⟨ξ, hξ⟩ : YD n) _).trans ?_
    simp only [ContentRep.seminormalRep_matUnit hadm (rfl : U.shape = U.shape),
      Matrix.single_apply, and_self]
    split_ifs with hs
    · rw [Finset.sum_eq_single ((stdEquiv ξ n).symm ⟨U, hs⟩)]
      · rw [Equiv.apply_symm_apply, if_pos rfl]
      · intro s _ hne
        refine if_neg fun e => hne ((stdEquiv ξ n).injective ?_)
        rw [Equiv.apply_symm_apply]
        exact Subtype.ext e.symm
      · exact fun h' => absurd (Finset.mem_univ _) h'
    · refine Finset.sum_eq_zero fun s _ => if_neg fun e => hs ?_
      exact (congrArg YoungDiagram.Std.shape e).trans (stdEquiv ξ n s).2
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hU'
  rw [key μ hμ, key ν hν, if_pos hU] at hU'
  by_contra hne
  rw [if_neg (fun e => hne (hU.symm.trans e))] at hU'
  exact one_ne_zero hU'

end HeckeAlgebraB
