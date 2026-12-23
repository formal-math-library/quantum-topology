/-
Cyclotomic polynomials over a number field with an unramified place over every prime.
-/
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

/-!
# Irreducibility of cyclotomic polynomials over fields with unramified places

If a field embeds, for each prime `p`, into the fractions of the Witt vectors of an algebraically
closed field of characteristic `p`, then every cyclotomic polynomial is irreducible over it: at
`p` the roots of unity of order prime to `p` are present and `Φ_{p^a}` is an Eisenstein polynomial.
For the field of a root of a monic integral polynomial such an embedding exists as soon as the
polynomial has a simple root modulo `p`.

## Main results

* `Polynomial.irreducible_cyclotomic_mul`: the step from `Φ_m` to `Φ_{qm}`, `q` prime to `m`.
* `WittVector.exists_isRoot_of_simpleRoot`, `WittVector.exists_root_of_simpleRoot`: Hensel lifting
  of a simple root to Witt vectors.
* `Polynomial.irreducible_cyclotomic_of_simpleRoots`: the criterion for the field of a root.
-/

open Polynomial IntermediateField

namespace Polynomial

/-- If `Φ_m` is irreducible over `K` and `K` embeds into a field with a primitive `m`-th root of
unity over which `Φ_q` is irreducible, `q` prime to `m`, then `Φ_{qm}` is irreducible over `K`. -/
theorem irreducible_cyclotomic_mul {K E : Type*} [Field K] [CharZero K] [Field E] [Algebra K E]
    {q m : ℕ} (hqm : q.Coprime m) (hm : Irreducible (cyclotomic m K)) {μ : E}
    (hμ : IsPrimitiveRoot μ m) (hq : Irreducible (cyclotomic q E)) :
    Irreducible (cyclotomic (q * m) K) := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => by
    subst h; simp [cyclotomic_zero] at hm
  have hq0 : 0 < q := Nat.pos_of_ne_zero fun h => by
    subst h; simp [cyclotomic_zero] at hq
  have := Fact.mk hm
  let M := AdjoinRoot (cyclotomic m K)
  have hroot : eval₂ (algebraMap K E) μ (cyclotomic m K) = 0 := by
    rw [← aeval_def, aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact (hμ.isRoot_cyclotomic hm0).eq_zero
  have hM : Irreducible (cyclotomic q M) :=
    Polynomial.Monic.irreducible_of_irreducible_map (AdjoinRoot.lift (algebraMap K E) μ hroot) _
      (cyclotomic.monic q M) (by rwa [map_cyclotomic])
  let L := AlgebraicClosure M
  let ζ : L := algebraMap M L (AdjoinRoot.root _)
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap K M).injective
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap M L).injective
  have hζ : IsPrimitiveRoot ζ m := by
    have : NeZero (m : L) := ⟨Nat.cast_ne_zero.2 hm0.ne'⟩
    rw [← isRoot_cyclotomic_iff, ← map_cyclotomic m (algebraMap K L), IsRoot,
      eval_map, IsScalarTower.algebraMap_eq K M L, ← hom_eval₂]
    rw [show eval₂ (algebraMap K M) (AdjoinRoot.root (cyclotomic m K)) (cyclotomic m K) = 0 from
      AdjoinRoot.eval₂_root _, map_zero]
  obtain ⟨ω, hω⟩ : ∃ ω : L, IsPrimitiveRoot ω q := by
    obtain ⟨ω, hω⟩ := IsAlgClosed.exists_root (cyclotomic q L)
      (by rw [degree_cyclotomic]; exact_mod_cast (Nat.totient_pos.2 hq0).ne')
    have : NeZero (q : L) := ⟨Nat.cast_ne_zero.2 hq0.ne'⟩
    exact ⟨ω, isRoot_cyclotomic_iff.1 hω⟩
  let η : L := ω * ζ
  have hη : IsPrimitiveRoot η (q * m) := by
    have h := (Commute.all ω ζ).orderOf_mul_eq_mul_orderOf_of_coprime
      (by rwa [← hω.eq_orderOf, ← hζ.eq_orderOf])
    rw [IsPrimitiveRoot.iff_orderOf]
    simpa [η, ← hω.eq_orderOf, ← hζ.eq_orderOf] using h
  have hqm0 : 0 < q * m := Nat.mul_pos hq0 hm0
  have hηint : IsIntegral K η := (hη.isIntegral hqm0).tower_top
  have : NeZero (q * m) := ⟨hqm0.ne'⟩
  have hζpow : ∃ i, ζ = η ^ i := by
    obtain ⟨i, -, h⟩ := hη.eq_pow_of_pow_eq_one (ξ := ζ)
      (by rw [mul_comm, pow_mul, hζ.pow_eq_one, one_pow])
    exact ⟨i, h.symm⟩
  have hωpow : ∃ i, ω = η ^ i := by
    obtain ⟨i, -, h⟩ := hη.eq_pow_of_pow_eq_one (ξ := ω)
      (by rw [pow_mul, hω.pow_eq_one, one_pow])
    exact ⟨i, h.symm⟩
  -- the tower `K ⊆ M ⊆ M(ω) = K(η)`
  have : FiniteDimensional K M := (AdjoinRoot.powerBasis hm.ne_zero).finite
  have hωmin : minpoly M ω = cyclotomic q M := by
    refine (minpoly.eq_of_irreducible_of_monic hM ?_ (cyclotomic.monic q M)).symm
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact (hω.isRoot_cyclotomic hq0).eq_zero
  have hωint : IsIntegral M ω := (hω.isIntegral hq0).tower_top
  have hfin : Module.finrank K M = m.totient := by
    rw [(AdjoinRoot.powerBasis hm.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      natDegree_cyclotomic]
  have hle : q.totient * m.totient ≤ (minpoly K η).natDegree := by
    rw [← adjoin.finrank hηint]
    have hωdeg : Module.finrank M M⟮ω⟯ = q.totient := by
      rw [adjoin.finrank hωint, hωmin, natDegree_cyclotomic]
    have : FiniteDimensional M M⟮ω⟯ := adjoin.finiteDimensional hωint
    have htower : Module.finrank K (M⟮ω⟯.restrictScalars K) = q.totient * m.totient := by
      rw [show Module.finrank K (M⟮ω⟯.restrictScalars K) = Module.finrank K M⟮ω⟯ from rfl,
        ← Module.finrank_mul_finrank K M M⟮ω⟯, hfin, hωdeg, mul_comm]
    rw [← htower]
    have : FiniteDimensional K K⟮η⟯ := adjoin.finiteDimensional hηint
    refine finrank_le_of_le_right ?_
    -- `M(ω) ⊆ K(η)`
    have hζmem : ζ ∈ K⟮η⟯ := by
      obtain ⟨i, hi⟩ := hζpow
      rw [hi]; exact pow_mem (mem_adjoin_simple_self K η) i
    have hωmem : ω ∈ K⟮η⟯ := by
      obtain ⟨i, hi⟩ := hωpow
      rw [hi]; exact pow_mem (mem_adjoin_simple_self K η) i
    have hMmem : ∀ x : M, algebraMap M L x ∈ K⟮η⟯ := by
      intro x
      induction x using AdjoinRoot.induction_on with
      | ih p =>
        rw [← AdjoinRoot.aeval_eq, ← aeval_algebraMap_apply]
        rw [show algebraMap M L (AdjoinRoot.root _) = K⟮η⟯.val ⟨ζ, hζmem⟩ from rfl,
          aeval_algHom_apply]
        exact Subtype.prop _
    intro x hx
    rw [mem_restrictScalars] at hx
    induction hx using adjoin_induction with
    | mem x hx => simp only [Set.mem_singleton_iff] at hx; exact hx ▸ hωmem
    | algebraMap x => exact hMmem x
    | add x y _ _ hx hy => exact add_mem hx hy
    | inv x _ hx => exact inv_mem hx
    | mul x y _ _ hx hy => exact mul_mem hx hy
  have hdvd : minpoly K η ∣ cyclotomic (q * m) K := by
    refine minpoly.dvd K η ?_
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact (hη.isRoot_cyclotomic hqm0).eq_zero
  have heq : cyclotomic (q * m) K = minpoly K η :=
    (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hηint) (cyclotomic.monic _ _) hdvd
      (by rw [natDegree_cyclotomic, Nat.totient_mul hqm]; exact hle))
  rw [heq]
  exact minpoly.irreducible hηint

end Polynomial

namespace WittVector

variable {p : ℕ} [hp : Fact p.Prime] {k : Type*} [Field k] [CharP k p] [IsAlgClosed k]

/-- A simple root of the reduction of a monic polynomial over the Witt vectors lifts. -/
theorem exists_isRoot_of_simpleRoot {g : (WittVector p k)[X]} (hg : g.Monic) {r : k}
    (hr : (g.map constantCoeff).IsRoot r) (hr' : ¬(derivative (g.map constantCoeff)).IsRoot r) :
    ∃ x : WittVector p k, g.IsRoot x ∧ constantCoeff x = r := by
  let I : Ideal (WittVector p k) := Ideal.span {(p : WittVector p k)}
  have : IsAdicComplete I (WittVector p k) := isAdicCompleteIdealSpanP
  have hI : I = RingHom.ker (constantCoeff : WittVector p k →+* k) := ker_constantCoeff.symm
  have hmap : ∀ h : (WittVector p k)[X],
      constantCoeff (h.eval (teichmuller p r)) = (h.map constantCoeff).eval r := fun h => by
    conv_rhs => rw [show r = constantCoeff (teichmuller p r) from (teichmuller_coeff_zero p r).symm,
      eval_map_apply]
  obtain ⟨x, hx, hxr⟩ := HenselianRing.is_henselian (R := WittVector p k) (I := I)
    g hg (teichmuller p r)
    (by rw [hI, RingHom.mem_ker, hmap]; exact hr)
    (by
      refine IsUnit.map _ (isUnit_of_coeff_zero_ne_zero _ ?_)
      change constantCoeff (g.derivative.eval (teichmuller p r)) ≠ 0
      rw [hmap, ← derivative_map]
      exact hr')
  refine ⟨x, hx, ?_⟩
  rw [hI, RingHom.mem_ker, map_sub, sub_eq_zero] at hxr
  exact hxr.trans (teichmuller_coeff_zero p r)

/-- A simple root of the reduction of a monic integral polynomial lifts to the Witt vectors. -/
theorem exists_root_of_simpleRoot {f : ℤ[X]} (hf : f.Monic) {r : k} (hr : aeval r f = 0)
    (hr' : aeval r (derivative f) ≠ 0) :
    ∃ x : WittVector p k, aeval x f = 0 ∧ constantCoeff x = r := by
  have hmap : ∀ h : ℤ[X],
      ((h.map (algebraMap ℤ (WittVector p k))).map constantCoeff).eval r = aeval r h := fun h => by
    rw [Polynomial.map_map, eval_map, aeval_def]
    congr 1
    exact RingHom.ext_int _ _
  obtain ⟨x, hx, hxr⟩ := exists_isRoot_of_simpleRoot (p := p) (hf.map (algebraMap ℤ _))
    (r := r) (by rw [IsRoot, hmap, hr])
    (by rw [IsRoot, derivative_map, derivative_map, hmap]; exact hr')
  exact ⟨x, by rwa [IsRoot, eval_map, ← aeval_def] at hx, hxr⟩

/-- The Witt vectors have the roots of unity of order prime to `p`. -/
theorem exists_isPrimitiveRoot {m : ℕ} (hm : ¬p ∣ m) :
    ∃ μ : WittVector p k, IsPrimitiveRoot μ m := by
  have : NeZero (m : k) := ⟨fun h => hm ((CharP.cast_eq_zero_iff k p m).1 h)⟩
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => hm (h ▸ dvd_zero p)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (cyclotomic m k)
    (by rw [degree_cyclotomic]; exact_mod_cast (Nat.totient_pos.2 hm0).ne')
  have hr' : IsPrimitiveRoot r m := isRoot_cyclotomic_iff.1 hr
  refine ⟨teichmuller p r, hr'.map_of_injective ?_⟩
  exact Function.LeftInverse.injective (g := fun x : WittVector p k => x.coeff 0) fun y =>
    teichmuller_coeff_zero p y

omit [IsAlgClosed k] in
/-- The Witt vectors have characteristic zero. -/
theorem charZero : CharZero (WittVector p k) := by
  refine charZero_of_inj_zero fun n hn => ?_
  by_contra h0
  obtain ⟨e, m, hpm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd h0 p hp.out.ne_one
  rw [Nat.cast_mul, Nat.cast_pow] at hn
  refine mul_ne_zero (pow_ne_zero e (irreducible p).ne_zero) ?_ hn
  intro hm
  have h := congrArg constantCoeff hm
  rw [map_natCast, map_zero, CharP.cast_eq_zero_iff k p] at h
  exact hpm h

/-- Over the fractions of the Witt vectors `Φ_{p^(a+1)}` is irreducible. -/
theorem irreducible_cyclotomic_primePow (a : ℕ) :
    Irreducible (cyclotomic (p ^ (a + 1)) (FractionRing (WittVector p k))) := by
  have h := cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt p a
  let P : Ideal (WittVector p k) := Ideal.span {(p : WittVector p k)}
  have hprime : P.IsPrime := by
    rw [Ideal.span_singleton_prime (irreducible p).ne_zero]
    exact (irreducible p).prime
  let g : (WittVector p k)[X] := (cyclotomic (p ^ (a + 1)) (WittVector p k)).comp (X + 1)
  have hg : g = ((cyclotomic (p ^ (a + 1)) ℤ).comp (X + 1)).map (Int.castRingHom (WittVector p k)) := by
    simp [g, Polynomial.map_comp]
  have hmonic : g.Monic := (cyclotomic.monic _ _).comp (monic_X_add_C 1)
    (by rw [← C_1, natDegree_X_add_C]; exact one_ne_zero)
  have hcast : ∀ n : ℤ, n ∈ (Submodule.span ℤ {(p : ℤ)} : Ideal ℤ) →
      (n : WittVector p k) ∈ P := fun n hn => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hn
    exact Ideal.mem_span_singleton.2 ⟨c, by simp⟩
  have hE : g.IsEisensteinAt P := by
    refine hmonic.isEisensteinAt_of_mem_of_notMem hprime.ne_top (fun {n} hn => ?_) ?_
    · rw [hg] at hn ⊢
      rw [coeff_map]
      exact hcast _ (h.mem (hn.trans_le natDegree_map_le))
    · have h0 : g.coeff 0 = p := by
        rw [coeff_zero_eq_eval_zero]
        simp [g, cyclotomic_prime_pow_eq_geom_sum hp.out, eval_finsetSum]
      rw [h0, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      rintro ⟨c, hc⟩
      refine (irreducible p).not_isUnit (IsUnit.of_mul_eq_one c ?_)
      exact mul_left_cancel₀ (irreducible p).ne_zero (b := (p : WittVector p k) * c) (c := 1)
        (by rw [mul_one, ← mul_assoc, ← pow_two]; exact hc.symm)
  have hdeg : 0 < g.natDegree := by
    rw [natDegree_comp, natDegree_cyclotomic, show (X + 1 : (WittVector p k)[X]) = X + C 1 by simp,
      natDegree_X_add_C, mul_one]
    exact Nat.totient_pos.2 (pow_pos hp.out.pos _)
  have hirr : Irreducible g := hE.irreducible hprime hmonic.isPrimitive hdeg
  have hirr' : Irreducible (cyclotomic (p ^ (a + 1)) (WittVector p k)) := by
    refine (MulEquiv.irreducible_iff (algEquivAevalXAddC (1 : WittVector p k))).1 ?_
    simpa [algEquivAevalXAddC, g, comp_eq_aeval] using hirr
  rw [← map_cyclotomic _ (algebraMap (WittVector p k) (FractionRing (WittVector p k)))]
  exact ((cyclotomic.monic _ _).irreducible_iff_irreducible_map_fraction_map).1 hirr'

end WittVector

namespace Polynomial

/-- If a monic irreducible integral polynomial has a simple root modulo every prime, then every
cyclotomic polynomial is irreducible over a field generated by one of its roots. -/
theorem irreducible_cyclotomic_of_simpleRoots {K : Type*} [Field K] [Algebra ℚ K] {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible f) {α : K} (hα : aeval α f = 0) (hgen : ℚ⟮α⟯ = ⊤)
    (hp : ∀ p : ℕ, ∀ _ : Fact p.Prime, ∃ r : AlgebraicClosure (ZMod p),
      aeval r f = 0 ∧ aeval r (derivative f) ≠ 0)
    {c : ℕ} (hc : 0 < c) : Irreducible (cyclotomic c K) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  induction c using Nat.strong_induction_on with | _ c ih => ?_
  rcases eq_or_ne c 1 with rfl | hc1
  · rw [cyclotomic_one, ← map_one C]
    exact irreducible_X_sub_C 1
  obtain ⟨p, hpp, hpc⟩ := Nat.exists_prime_and_dvd hc1
  obtain ⟨e, m, hpm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hc.ne' p hpp.ne_one
  obtain ⟨a, rfl⟩ : ∃ a, e = a + 1 :=
    ⟨e - 1, (Nat.sub_add_cancel (Nat.pos_of_ne_zero fun h => hpm (by simpa [h] using hpc))).symm⟩
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => hpm (h ▸ dvd_zero p)
  have hlt : m < p ^ (a + 1) * m :=
    lt_mul_of_one_lt_left hm0 (Nat.one_lt_pow (Nat.succ_ne_zero a) hpp.one_lt)
  have hfact : Fact p.Prime := ⟨hpp⟩
  obtain ⟨r, hr, hr'⟩ := hp p hfact
  obtain ⟨x, hx, -⟩ := WittVector.exists_root_of_simpleRoot hf hr hr'
  have : CharZero (WittVector p (AlgebraicClosure (ZMod p))) := WittVector.charZero
  let E := FractionRing (WittVector p (AlgebraicClosure (ZMod p)))
  have hmin : minpoly ℚ α = f.map (algebraMap ℤ ℚ) := by
    refine (minpoly.eq_of_irreducible_of_monic ?_ (by rwa [aeval_map_algebraMap])
      (hf.map _)).symm
    exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hf.isPrimitive).1 hirr
  have hint : IsIntegral ℚ α :=
    ⟨f.map (algebraMap ℤ ℚ), hf.map _, by rwa [← aeval_def, aeval_map_algebraMap]⟩
  let y : E := algebraMap (WittVector p (AlgebraicClosure (ZMod p))) E x
  have hy : aeval y f = 0 := by
    rw [aeval_algebraMap_apply, hx, map_zero]
  let pb : PowerBasis ℚ K := PowerBasis.ofAdjoinEqTop' hint (by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, hgen, top_toSubalgebra])
  let j : K →ₐ[ℚ] E := pb.lift y (by
    rw [PowerBasis.ofAdjoinEqTop'_gen, hmin, aeval_def, eval₂_map,
      RingHom.ext_int ((algebraMap ℚ E).comp _) (algebraMap ℤ E), ← aeval_def, hy])
  let algKE : Algebra K E := j.toRingHom.toAlgebra
  obtain ⟨μ, hμ⟩ := WittVector.exists_isPrimitiveRoot (p := p)
    (k := AlgebraicClosure (ZMod p)) hpm
  exact irreducible_cyclotomic_mul (E := E)
    ((hpp.coprime_iff_not_dvd.2 hpm).pow_left _) (ih m hlt hm0)
    (hμ.map_of_injective (IsFractionRing.injective _ E))
    (WittVector.irreducible_cyclotomic_primePow a)

end Polynomial
