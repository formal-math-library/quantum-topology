import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicative

/-!
# The trace is determined by the kernels of the polynomials in an endomorphism

In characteristic zero two endomorphisms, perhaps of different spaces, have the same trace as soon
as the kernels of `p(A)` and `p(B)` have the same dimension for every polynomial `p`.
-/

open Module Polynomial

namespace LinearMap

variable {k : Type*} [Field k] {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W]

/-- An endomorphism preserves the kernel of each polynomial in it. -/
theorem mapsTo_ker_aeval (A : End k V) (p : k[X]) :
    ∀ x ∈ ker (aeval A p), A x ∈ ker (aeval A p) := fun x hx => by
  have h : aeval A p * A = A * aeval A p := by
    simpa using (Commute.all p X).map (aeval A) |>.eq
  rw [mem_ker] at hx ⊢
  rw [← End.mul_apply, h, End.mul_apply, hx, map_zero]

/-- A polynomial in the restriction of an endomorphism is the restriction of the polynomial. -/
theorem coe_aeval_restrict (A : End k V) {S : Submodule k V} (hS : ∀ x ∈ S, A x ∈ S) (p : k[X])
    (x : S) : ((aeval (A.restrict hS) p x : S) : V) = aeval A p x := by
  induction p using Polynomial.induction_on generalizing x with
  | C a => simp [Module.algebraMap_end_apply]
  | add p q hp hq => simp [hp, hq]
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul (aeval (A.restrict hS)), map_mul (aeval A) (C a * X ^ n),
      aeval_X, aeval_X, End.mul_apply, End.mul_apply, h]
    rfl

variable [FiniteDimensional k V] [FiniteDimensional k W]

/-- The trace on the sum of two disjoint invariant subspaces is the sum of the traces. -/
theorem trace_restrict_of_sup_eq (g : End k V) {S T U : Submodule k V} (hd : Disjoint S T)
    (hU : S ⊔ T = U) (hS : ∀ x ∈ S, g x ∈ S) (hT : ∀ x ∈ T, g x ∈ T) (hgU : ∀ x ∈ U, g x ∈ U) :
    LinearMap.trace k U (g.restrict hgU) =
      LinearMap.trace k S (g.restrict hS) + LinearMap.trace k T (g.restrict hT) := by
  subst hU
  let f : (S × T) →ₗ[k] ↥(S ⊔ T) :=
    (S.subtype.coprod T.subtype).codRestrict _ fun x =>
      add_mem (Submodule.mem_sup_left x.1.2) (Submodule.mem_sup_right x.2.2)
  have hf : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero f).2 fun x hx => ?_, fun y => ?_⟩
    · have h0 : (x.1 : V) + x.2 = 0 := congrArg Subtype.val hx
      have h1 : (x.1 : V) = 0 := Submodule.disjoint_def.1 hd _ x.1.2
        (by rw [eq_neg_of_add_eq_zero_left h0]; exact neg_mem x.2.2)
      exact Prod.ext (Subtype.ext h1) (Subtype.ext (by rwa [h1, zero_add] at h0))
    · obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 y.2
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext hab⟩
  have hconj : g.restrict hgU =
      (LinearEquiv.ofBijective f hf).conj ((g.restrict hS).prodMap (g.restrict hT)) := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := hf.2 y
    rw [LinearEquiv.conj_apply, coe_comp, coe_comp, Function.comp_apply, Function.comp_apply,
      show f x = LinearEquiv.ofBijective f hf x from rfl, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    exact Subtype.ext (map_add g _ _)
  rw [hconj, trace_conj', trace_prodMap']

/-- If a power of the monic irreducible `p` annihilates `g`, the trace of `g` is proportional to
the dimension, by minus the second coefficient of `p`. -/
theorem natDegree_mul_trace_of_aeval_pow_eq_zero (g : End k V) {p : k[X]} (hp : p.Monic)
    (hirr : Irreducible p) {N : ℕ} (hg : aeval g (p ^ N) = 0) :
    (p.natDegree : k) * LinearMap.trace k V g = -((finrank k V : k) * p.nextCoeff) := by
  classical
  let b := Module.finBasis k V
  let M := toMatrix b b g
  have hM : aeval M (p ^ N) = 0 := by
    rw [show M = toMatrixAlgEquiv b g from rfl, aeval_algHom_apply, hg, map_zero]
  -- every irreducible factor of the characteristic polynomial is associated to `p`
  have key : ∀ q : k[X], Irreducible q → q ∣ M.charpoly → Associated q p := by
    intro q hq hdvd
    let K := AlgebraicClosure k
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_aeval_eq_zero K q (degree_pos_of_irreducible hq).ne'
    have hroot : (M.map (algebraMap k K)).charpoly.IsRoot μ := by
      rw [IsRoot.def, Matrix.charpoly_map, eval_map, ← aeval_def]
      exact aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hμ
    have hspec : μ ∈ spectrum K (M.map (algebraMap k K)) :=
      Matrix.mem_spectrum_iff_isRoot_charpoly.2 hroot
    have h0 : aeval (M.map (algebraMap k K)) ((p ^ N).map (algebraMap k K)) = 0 := by
      rw [aeval_map_algebraMap, show M.map (algebraMap k K) = (Algebra.ofId k K).mapMatrix M
        from rfl, aeval_algHom_apply, hM, map_zero]
    have hp0 : eval μ ((p ^ N).map (algebraMap k K)) = 0 := by
      have h := spectrum.subset_polynomial_aeval (M.map (algebraMap k K))
        ((p ^ N).map (algebraMap k K)) ⟨μ, hspec, rfl⟩
      rw [h0] at h
      rcases subsingleton_or_nontrivial (Matrix (Fin (finrank k V)) (Fin (finrank k V)) K) with
        _ | _
      · simp [spectrum.of_subsingleton] at hspec
      rwa [spectrum.zero_eq, Set.mem_singleton_iff] at h
    rw [Polynomial.map_pow, eval_pow, eval_map, ← aeval_def] at hp0
    have hμp : aeval μ p = 0 := eq_zero_of_pow_eq_zero hp0
    have h1 := minpoly.eq_of_irreducible hq hμ
    have h2 := minpoly.eq_of_irreducible_of_monic hirr hμp hp
    rw [h2, ← h1]
    exact associated_mul_unit_left _ _
      (isUnit_C.2 (isUnit_iff_ne_zero.2 (inv_ne_zero (leadingCoeff_ne_zero.2 hq.ne_zero)))) |>.symm
  obtain ⟨m, hm⟩ : ∃ m, M.charpoly = p ^ m := by
    refine ⟨Multiset.card (UniqueFactorizationMonoid.normalizedFactors M.charpoly), ?_⟩
    have hall : ∀ q ∈ UniqueFactorizationMonoid.normalizedFactors M.charpoly, q = p := by
      intro q hq
      rw [← UniqueFactorizationMonoid.normalize_normalized_factor q hq, ← hp.normalize_eq_self]
      exact normalize_eq_normalize_iff.2 ⟨(key q
        (UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq)
        (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq)).dvd, (key q
        (UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq)
        (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq)).symm.dvd⟩
    have h := UniqueFactorizationMonoid.prod_normalizedFactors_eq M.charpoly_monic.ne_zero
    rw [Multiset.eq_replicate_card.2 hall, Multiset.prod_replicate,
      M.charpoly_monic.normalize_eq_self] at h
    exact h.symm
  have hdim : finrank k V = m * p.natDegree := by
    rw [← natDegree_pow, ← hm, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  rw [trace_eq_matrix_trace k b, Matrix.trace_eq_neg_charpoly_nextCoeff, hm, hp.nextCoeff_pow,
    hdim, nsmul_eq_mul, Nat.cast_mul]
  ring

/-- If `p(A)` and `p(B)` have kernels of the same dimension for every polynomial `p`, then `A` and
`B` have the same trace. -/
theorem trace_eq_of_finrank_ker_aeval_eq [CharZero k] (A : End k V) (B : End k W)
    (h : ∀ p : k[X], finrank k (ker (aeval A p)) = finrank k (ker (aeval B p))) :
    LinearMap.trace k V A = LinearMap.trace k W B := by
  let P : k[X] → Prop := fun m => m ≠ 0 →
    LinearMap.trace k _ (A.restrict (mapsTo_ker_aeval A m)) =
      LinearMap.trace k _ (B.restrict (mapsTo_ker_aeval B m))
  have key : ∀ m, P m := fun m => by
    induction m using UniqueFactorizationMonoid.induction_on_coprime with
    | h0 => exact fun h0 => absurd rfl h0
    | @h1 x hx =>
      intro _
      obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.1 hx
      have hA : Subsingleton (ker (aeval A (C c))) := by
        rw [Submodule.subsingleton_iff_eq_bot, ker_eq_bot']
        exact fun v hv => by simpa [hc.ne_zero] using hv
      have hB : Subsingleton (ker (aeval B (C c))) := by
        rw [Submodule.subsingleton_iff_eq_bot, ker_eq_bot']
        exact fun v hv => by simpa [hc.ne_zero] using hv
      rw [Subsingleton.elim (A.restrict (mapsTo_ker_aeval A (C c))) 0,
        Subsingleton.elim (B.restrict (mapsTo_ker_aeval B (C c))) 0, map_zero, map_zero]
    | @hpr q i hq =>
      intro _
      obtain ⟨p, hp, hirr, r, hr⟩ :
          ∃ p : k[X], p.Monic ∧ Irreducible p ∧ ∃ r, p ^ i = r * q ^ i :=
        ⟨q * C q.leadingCoeff⁻¹, monic_mul_leadingCoeff_inv hq.ne_zero,
          irreducible_mul_leadingCoeff_inv.2 hq.irreducible, C q.leadingCoeff⁻¹ ^ i,
          by rw [mul_pow, mul_comm]⟩
      have hd : (p.natDegree : k) ≠ 0 := Nat.cast_ne_zero.2 hirr.natDegree_pos.ne'
      have zA : aeval (A.restrict (mapsTo_ker_aeval A (q ^ i))) (p ^ i) = 0 := by
        refine LinearMap.ext fun x => Subtype.ext ?_
        show _ = (0 : _)
        rw [coe_aeval_restrict, hr, map_mul, End.mul_apply, mem_ker.1 x.2, map_zero]
      have zB : aeval (B.restrict (mapsTo_ker_aeval B (q ^ i))) (p ^ i) = 0 := by
        refine LinearMap.ext fun x => Subtype.ext ?_
        show _ = (0 : _)
        rw [coe_aeval_restrict, hr, map_mul, End.mul_apply, mem_ker.1 x.2, map_zero]
      have e := natDegree_mul_trace_of_aeval_pow_eq_zero _ hp hirr zA
      rw [h (q ^ i), ← natDegree_mul_trace_of_aeval_pow_eq_zero _ hp hirr zB] at e
      exact mul_left_cancel₀ hd e
    | @hcp x y hxy hx hy =>
      intro h0
      have hc : IsCoprime x y := hxy.isCoprime
      rw [trace_restrict_of_sup_eq A (disjoint_ker_aeval_of_isCoprime A hc)
          (sup_ker_aeval_eq_ker_aeval_mul_of_coprime A hc) (mapsTo_ker_aeval A x)
          (mapsTo_ker_aeval A y),
        trace_restrict_of_sup_eq B (disjoint_ker_aeval_of_isCoprime B hc)
          (sup_ker_aeval_eq_ker_aeval_mul_of_coprime B hc) (mapsTo_ker_aeval B x)
          (mapsTo_ker_aeval B y), hx (left_ne_zero_of_mul h0), hy (right_ne_zero_of_mul h0)]
  let m := minpoly k A * minpoly k B
  have hm0 : m ≠ 0 := mul_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral A))
    (minpoly.ne_zero (Algebra.IsIntegral.isIntegral B))
  have hA : ker (aeval A m) = ⊤ := by simp [m]
  have hB : ker (aeval B m) = ⊤ := by simp [m]
  have eA : LinearMap.trace k _ (A.restrict (mapsTo_ker_aeval A m)) = LinearMap.trace k V A := by
    rw [← trace_conj' (A.restrict (mapsTo_ker_aeval A m)) (LinearEquiv.ofTop _ hA)]
    rfl
  have eB : LinearMap.trace k _ (B.restrict (mapsTo_ker_aeval B m)) = LinearMap.trace k W B := by
    rw [← trace_conj' (B.restrict (mapsTo_ker_aeval B m)) (LinearEquiv.ofTop _ hB)]
    rfl
  rw [← eA, ← eB]
  exact key m hm0

end LinearMap
