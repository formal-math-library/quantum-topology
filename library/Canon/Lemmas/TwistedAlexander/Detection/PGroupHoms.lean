/-
Push-offs that are isomorphisms on homology are bijective on homomorphisms to finite p-groups.
-/
import Canon.Lemmas.TwistedAlexander.Detection.Prosolvable
import Canon.Lemmas.TwistedAlexander.Detection.RelatorMap
import Canon.Lemmas.TwistedAlexander.Detection.Retraction
import Canon.Lemmas.TwistedAlexander.Detection.Splitting
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Push-offs and finite p-groups

Let a group `π` with one relator less than generators split along `p, m : A → B`, both of which
induce bijections on the homomorphisms to abelian groups.  Then both induce bijections on the
homomorphisms to finite `p`-groups.  A homomorphism to `P / Z`, `Z` central of order `p`, has a
periodic family of companions, so it gives one of `π` to a shift extension; the obstruction to
lifting it dies in the quotient of the rational functions by the Laurent polynomials, on which the
linearised relations are onto because the rational functions have no derivations but principal
ones.

## Main results

* `TwistedAlexanderB.Detection.surjective_relatorMap_fractionRing`: rational functions.
* `TwistedAlexanderB.Detection.IsSplitting.bijective_comp_of_isPGroup`: the bijections.
* `TwistedAlexanderB.Detection.IsSplitting.injective_pushOffs`: push-offs of a free group are
  injective.
-/

open scoped LaurentPolynomial
open LaurentPolynomial

namespace TwistedAlexanderB.Detection

variable {π A B : Type} [Group π] [Group A] [Group B] {φ : π →* Multiplicative ℤ}
  {p m : A →* B} {j : B →* π} {t : π} {n : ℕ} {q : FreeGroup (Fin (n + 1)) →* π}
  {r : Fin n → FreeGroup (Fin (n + 1))}

/-- The rational functions over `F`, a group acting on them by powers of the variable. -/
noncomputable def laurentFractionRep (F : Type) [Field F] (φ : π →* Multiplicative ℤ) :
    Representation (FractionRing F[T;T⁻¹]) π (FractionRing F[T;T⁻¹]) where
  toFun g := LinearMap.mulLeft (FractionRing F[T;T⁻¹])
    (algebraMap F[T;T⁻¹] (FractionRing F[T;T⁻¹]) (T (φ g).toAdd))
  map_one' := LinearMap.ext fun x => by simp
  map_mul' g g' := LinearMap.ext fun x => by
    rw [map_mul, toAdd_mul, T_add, map_mul, LinearMap.mulLeft_apply, Module.End.mul_apply,
      LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, mul_assoc]

theorem laurentFractionRep_apply (F : Type) [Field F] (φ : π →* Multiplicative ℤ) (g : π)
    (x : FractionRing F[T;T⁻¹]) :
    laurentFractionRep F φ g x =
      algebraMap F[T;T⁻¹] (FractionRing F[T;T⁻¹]) (T (φ g).toAdd) * x :=
  rfl

/-- With push-offs bijective on homomorphisms to `F`, every derivation into the rational
functions is principal, so the linearised relations are onto. -/
theorem surjective_relatorMap_fractionRing (F : Type) [Field F]
    (h : IsSplitting φ p m j t) [Group.FG A]
    (hp : Function.Injective fun β : B →* Multiplicative F => β.comp p)
    (hq : Function.Surjective q) (hrel : ∀ i, q (r i) = 1)
    (hker : q.ker ≤ Subgroup.normalClosure (Set.range r)) :
    Function.Surjective (relatorMap (laurentFractionRep F φ) q r) := by
  classical
  let K := FractionRing F[T;T⁻¹]
  refine surjective_relatorMap _ hq hrel hker (by simp) fun d hd => ?_
  let u : K := algebraMap F[T;T⁻¹] K (T 1)
  have hdj : ∀ a b, d (j a * b) = d (j a) + d b := fun a b => by
    rw [hd, laurentFractionRep_apply, h.map_base, toAdd_one, T_zero, map_one, one_mul]
  -- the derivation on the base
  let δ : B →* Multiplicative K := MonoidHom.mk' (fun b => Multiplicative.ofAdd (d (j b)))
    fun a b => by rw [map_mul, hdj, ofAdd_add]
  have hrel' : ∀ a, d (j (m a)) = u * d (j (p a)) := by
    intro a
    have h1 : t * j (p a) = j (m a) * t := by rw [← h.conj a, inv_mul_cancel_right]
    have h2 := congrArg d h1
    rw [hd, hdj, laurentFractionRep_apply, h.map_t, toAdd_ofAdd, add_comm (d t)] at h2
    exact (add_right_cancel h2).symm
  obtain ⟨U₀, hU₀⟩ := Group.fg_def.1 (inferInstance : Group.FG A)
  let U : Submodule F K := Submodule.span F ((fun a => d (j (p a))) '' (U₀ : Set A))
  have : FiniteDimensional F U := FiniteDimensional.span_of_finite F (U₀.finite_toSet.image _)
  have hpU : ∀ a, d (j (p a)) ∈ U := by
    intro a
    have ha : a ∈ Subgroup.closure (U₀ : Set A) := hU₀ ▸ Subgroup.mem_top a
    induction ha using Subgroup.closure_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | one =>
      have := congrArg Multiplicative.toAdd (map_one (δ.comp p))
      exact (show d (j (p 1)) = 0 from this) ▸ U.zero_mem
    | mul x y _ _ hx hy =>
      rw [map_mul, map_mul, hdj]
      exact U.add_mem hx hy
    | inv x _ hx =>
      have := congrArg Multiplicative.toAdd (map_inv (δ.comp p) x)
      exact (show d (j (p x⁻¹)) = -d (j (p x)) from this) ▸ U.neg_mem hx
  have hBU : ∀ b, d (j b) ∈ U := by
    intro b
    by_contra hb
    obtain ⟨c, hc, hcU⟩ := U.exists_le_ker_of_notMem hb
    refine hc ?_
    let γ : B →* Multiplicative F :=
      (AddMonoidHom.toMultiplicative c.toAddMonoidHom).comp δ
    have hγ : γ = 1 := hp (MonoidHom.ext fun a => by
      show Multiplicative.ofAdd (c (d (j (p a)))) = 1
      rw [LinearMap.mem_ker.1 (hcU (hpU a))]; rfl)
    exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hγ b)
  have hTU : ∀ x ∈ U, (LinearMap.mulLeft F u) x ∈ U := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, -, rfl⟩ := hy
      rw [LinearMap.mulLeft_apply, ← hrel']
      exact hBU _
    | zero => simp
    | add y z _ _ hy hz => rw [map_add]; exact U.add_mem hy hz
    | smul c y _ hy => rw [map_smul]; exact U.smul_mem c hy
  let g : Module.End F U := (LinearMap.mulLeft F u).restrict hTU
  have hdB : ∀ b, d (j b) = 0 := by
    intro b
    let P := minpoly F g
    have hP0 : P ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral g)
    have hg : ∀ (Q : Polynomial F) (x : U),
        ((Polynomial.aeval g Q x : U) : K) = Polynomial.aeval u Q * x := fun Q x => by
      induction Q using Polynomial.induction_on' generalizing x with
      | add Q Q' hQ hQ' => simp [map_add, hQ, hQ', add_mul]
      | monomial k c =>
        have hk : ∀ k : ℕ, (((g ^ k) x : U) : K) = u ^ k * x := by
          intro k
          induction k with
          | zero => simp
          | succ k ih => rw [pow_succ', Module.End.mul_apply, pow_succ', mul_assoc, ← ih]; rfl
        simp [Polynomial.aeval_monomial, Algebra.smul_def, hk, mul_assoc]
    have hu : Polynomial.aeval u P ≠ 0 := by
      have h1 : Polynomial.aeval u P = algebraMap F[T;T⁻¹] K (Polynomial.toLaurent P) := by
        rw [Polynomial.aeval_algebraMap_apply]
        congr 1
        induction P using Polynomial.induction_on' with
        | add Q Q' hQ hQ' => simp [hQ, hQ']
        | monomial k c => simp [Polynomial.aeval_monomial, T_pow, LaurentPolynomial.algebraMap_apply]
      rw [h1]
      exact fun h0 => hP0 (Polynomial.toLaurent_injective
        (((IsFractionRing.injective F[T;T⁻¹] K) (h0.trans (map_zero _).symm)).trans
          (map_zero _).symm))
    have h0 := hg P ⟨_, hBU b⟩
    rw [show Polynomial.aeval g P = 0 from minpoly.aeval F g, LinearMap.zero_apply, Submodule.coe_zero] at h0
    exact (mul_eq_zero.1 h0.symm).resolve_left hu
  -- so it is principal
  have hu1 : u - 1 ≠ 0 := by
    rw [sub_ne_zero, ← map_one (algebraMap F[T;T⁻¹] K)]
    exact fun h1 => absurd (IsFractionRing.injective F[T;T⁻¹] K h1) (by
      rw [← T_zero]
      intro hT
      have h2 := congrArg (fun x => AddMonoidAlgebra.coeff x 1) hT
      simp only [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single] at h2
      simp at h2)
  refine ⟨d t / (u - 1), fun x => ?_⟩
  have hd1 : d 1 = 0 := by
    have := hdB 1
    rwa [map_one] at this
  have hx : x ∈ j.range ⊔ Subgroup.zpowers t := h.range_sup_zpowers.ge (Subgroup.mem_top x)
  let S : Subgroup π :=
    { carrier := {x | d x = laurentFractionRep F φ x (d t / (u - 1)) - d t / (u - 1)}
      one_mem' := by simp [hd1]
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [hd, ha, hb, map_sub, map_mul, Module.End.mul_apply]
        abel
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        have h1 := hd a⁻¹ a
        rw [inv_mul_cancel, hd1, ha, map_sub, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel,
          map_one, Module.End.one_apply] at h1
        exact eq_neg_of_add_eq_zero_left h1.symm |>.trans (neg_sub _ _) }
  refine (sup_le ?_ (Subgroup.zpowers_le.2 ?_) : j.range ⊔ Subgroup.zpowers t ≤ S) hx
  · rintro _ ⟨b, rfl⟩
    show d (j b) = _
    simp [hdB, laurentFractionRep_apply, h.map_base]
  · show d t = algebraMap F[T;T⁻¹] K (T (φ t).toAdd) * (d t / (u - 1)) - d t / (u - 1)
    rw [h.map_t, toAdd_ofAdd, ← sub_one_mul, mul_div_cancel₀ _ hu1]

/-- Families indexed by `ℤ/N`, a group with a height shifting them. -/
noncomputable def shiftAut (N : ℕ) (φ : π →* Multiplicative ℤ) (P : Type) [Group P] :
    π →* MulAut (ZMod N → P) where
  toFun g :=
    { toFun := fun x i => x (i - ((φ g).toAdd : ZMod N))
      invFun := fun x i => x (i + ((φ g).toAdd : ZMod N))
      left_inv := fun x => funext fun i => by simp
      right_inv := fun x => funext fun i => by simp
      map_mul' := fun _ _ => rfl }
  map_one' := MulEquiv.ext fun x => funext fun i =>
    show x (i - ((φ 1).toAdd : ZMod N)) = x i by simp
  map_mul' g g' := MulEquiv.ext fun x => funext fun i =>
    show x (i - ((φ (g * g')).toAdd : ZMod N)) =
        x (i - ((φ g).toAdd : ZMod N) - ((φ g').toAdd : ZMod N)) by
      rw [map_mul, toAdd_mul, Int.cast_add, sub_sub]

theorem shiftAut_apply (N : ℕ) {P : Type} [Group P] (g : π) (x : ZMod N → P) (i : ZMod N) :
    shiftAut N φ P g x i = x (i - ((φ g).toAdd : ZMod N)) :=
  rfl

/-- Periodic families of field elements go into the rational functions modulo Laurent polynomials,
with a retraction: the family `v` goes to `∑ v i T^i / (T^N - 1)`. -/
theorem exists_embedding_quotient (F : Type) [Field F] (N : ℕ) [NeZero N] :
    ∃ (S : Submodule F (FractionRing F[T;T⁻¹]))
      (_ : ∀ (a : ℤ), ∀ x ∈ S, algebraMap F[T;T⁻¹] (FractionRing F[T;T⁻¹]) (T a) * x ∈ S)
      (f : (ZMod N → F) →ₗ[F] FractionRing F[T;T⁻¹])
      (ret : (FractionRing F[T;T⁻¹] ⧸ S) →ₗ[F] (ZMod N → F)),
      (∀ v, ret (S.mkQ (f v)) = v) ∧
      ∀ (a : ℤ) v, S.mkQ (f fun i => v (i - (a : ZMod N))) =
        S.mkQ (algebraMap F[T;T⁻¹] (FractionRing F[T;T⁻¹]) (T a) * f v) := by
  classical
  let K := FractionRing F[T;T⁻¹]
  let ι' := algebraMap F[T;T⁻¹] K
  let S : Submodule F K := LinearMap.range (IsScalarTower.toAlgHom F F[T;T⁻¹] K).toLinearMap
  have hιS : ∀ c, ι' c ∈ S := fun c => ⟨c, rfl⟩
  let den : F[T;T⁻¹] := T (N : ℤ) - 1
  let η : F[T;T⁻¹] →+* AddMonoidAlgebra F (ZMod N) :=
    AddMonoidAlgebra.mapDomainRingHom F (Int.castAddHom (ZMod N))
  have hηT : ∀ a : ℤ, η (T a) = AddMonoidAlgebra.single (a : ZMod N) 1 := fun a =>
    AddMonoidAlgebra.mapDomain_single
  have hηden : η den = 0 := by
    rw [map_sub, map_one, hηT, Int.cast_natCast, ZMod.natCast_self, AddMonoidAlgebra.one_def,
      sub_self]
  have hden : ι' den ≠ 0 := by
    intro h0
    have h1 : (T (N : ℤ) : F[T;T⁻¹]) = T 0 := by
      rw [T_zero]
      exact sub_eq_zero.1 (IsFractionRing.injective F[T;T⁻¹] K (h0.trans (map_zero _).symm))
    have h2 := congrArg (fun x => AddMonoidAlgebra.coeff x (N : ℤ)) h1
    simp only [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single] at h2
    simp [NeZero.ne N] at h2
  let num : (ZMod N → F) →ₗ[F] F[T;T⁻¹] :=
    Fintype.linearCombination F fun i : ZMod N => (T (i.val : ℤ) : F[T;T⁻¹])
  have hηnum : ∀ v, η (num v) = ∑ i, AddMonoidAlgebra.single i (v i) := by
    intro v
    simp only [num, Fintype.linearCombination_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_mul, hηT, Int.cast_natCast, ZMod.natCast_zmod_val,
      ← LaurentPolynomial.C_eq_algebraMap,
      show η (LaurentPolynomial.C (v i)) = AddMonoidAlgebra.single 0 (v i) from
        AddMonoidAlgebra.mapDomain_single.trans (by simp),
      AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  let f : (ZMod N → F) →ₗ[F] K :=
    (LinearMap.mulRight F (ι' den)⁻¹).comp
      ((IsScalarTower.toAlgHom F F[T;T⁻¹] K).toLinearMap.comp num)
  have hf : ∀ v, f v = ι' (num v) * (ι' den)⁻¹ := fun v => rfl
  -- numerators that agree modulo the denominator give the same class
  have hker : ∀ c : F[T;T⁻¹], ι' c * (ι' den)⁻¹ ∈ S ↔ den ∣ c := fun c => by
    constructor
    · rintro ⟨e, he⟩
      refine ⟨e, IsFractionRing.injective F[T;T⁻¹] K ?_⟩
      rw [map_mul, show algebraMap F[T;T⁻¹] K e = ι' c * (ι' den)⁻¹ from he, mul_left_comm,
        mul_inv_cancel₀ hden, mul_one]
    · rintro ⟨e, rfl⟩
      rw [map_mul, mul_comm (ι' den), mul_inv_cancel_right₀ hden]
      exact hιS e
  have hinj : Function.Injective (S.mkQ.comp f) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hf, hker] at hv
    obtain ⟨e, he⟩ := hv
    have h1 := congrArg η he
    rw [map_mul, hηden, zero_mul, hηnum] at h1
    funext i
    have h2 := congrArg (fun x => AddMonoidAlgebra.coeff x i) h1
    simpa [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finsupp.single_apply] using h2
  obtain ⟨ret, hret⟩ := (S.mkQ.comp f).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hinj)
  refine ⟨S, fun a x ⟨c, hc⟩ => ⟨T a * c, ?_⟩, f, ret,
    fun v => LinearMap.congr_fun hret v, fun a v => ?_⟩
  · rw [← hc]
    exact map_mul ι' _ _
  · suffices h : den ∣ num (fun i => v (i - (a : ZMod N))) - T a * num v by
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, hf, hf, ← mul_assoc,
        ← map_mul, ← sub_mul, ← map_sub, hker]
      exact h
    have hmod : ∀ b c : ℤ, (b : ZMod N) = (c : ZMod N) →
        den ∣ (T b : F[T;T⁻¹]) - T c := by
      intro b c hbc
      obtain ⟨l, hl⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub c b N).1 hbc.symm
      have hb : b = c + N * l := by omega
      have hnat : ∀ k : ℕ, den ∣ (T (N * (k : ℤ)) : F[T;T⁻¹]) - 1 := fun k => by
        have := sub_one_dvd_pow_sub_one (T (N : ℤ) : F[T;T⁻¹]) k
        rwa [T_pow, mul_comm (k : ℤ)] at this
      have hint : den ∣ (T (N * l) : F[T;T⁻¹]) - 1 := by
        obtain ⟨k, rfl | rfl⟩ := l.eq_nat_or_neg
        · exact hnat k
        · have h1 : (T (N * -(k : ℤ)) : F[T;T⁻¹]) - 1 =
              -(T (N * -(k : ℤ))) * (T (N * (k : ℤ)) - 1) := by
            rw [mul_sub, mul_one, neg_mul, ← T_add, mul_neg, neg_add_cancel, T_zero]
            ring
          rw [h1]
          exact (hnat k).mul_left _
      rw [hb, T_add, ← mul_sub_one]
      exact hint.mul_left _
    simp only [num, Fintype.linearCombination_apply, Finset.mul_sum]
    rw [← Equiv.sum_comp (Equiv.addRight (a : ZMod N)), ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ => ?_
    rw [Equiv.coe_addRight, add_sub_cancel_right, mul_smul_comm, ← T_add, ← smul_sub]
    rw [Algebra.smul_def]
    refine (hmod _ _ ?_).mul_left _
    push_cast [ZMod.natCast_zmod_val]
    rw [add_comm]

/-- Coefficients on which the linearised relations are onto and that receive the periodic
families equivariantly with a retraction for the kernel of the height. -/
theorem IsSplitting.exists_coefficients (h : IsSplitting φ p m j t) [Group.FG A]
    (hq : Function.Surjective q) (hrel : ∀ i, q (r i) = 1)
    (hker : q.ker ≤ Subgroup.normalClosure (Set.range r)) (F : Type) [Field F]
    (hF : Function.Injective fun β : B →* Multiplicative F => β.comp p) (N : ℕ) [NeZero N] :
    ∃ (V : Type) (_ : AddCommGroup V) (ρ : Representation ℤ π V) (f : (ZMod N → F) →+ V)
      (ret : V →+ (ZMod N → F)),
      Function.Surjective (relatorMap ρ q r) ∧
      (∀ g x, f (fun i => x (i - ((φ g).toAdd : ZMod N))) = ρ g (f x)) ∧
      (∀ x, ret (f x) = x) ∧ ∀ g, φ g = 1 → ∀ v, ρ g v = v := by
  obtain ⟨S, hS, f, ret, hret, hshift⟩ := exists_embedding_quotient F N
  let L : π → Module.End F (FractionRing F[T;T⁻¹] ⧸ S) := fun g =>
    S.mapQ S (LinearMap.mulLeft F
      (algebraMap F[T;T⁻¹] (FractionRing F[T;T⁻¹]) (T (φ g).toAdd))) fun x hx => hS _ x hx
  have hL : ∀ g x, L g (S.mkQ x) =
      S.mkQ (algebraMap F[T;T⁻¹] (FractionRing F[T;T⁻¹]) (T (φ g).toAdd) * x) := fun _ _ => rfl
  let ρ : Representation ℤ π (FractionRing F[T;T⁻¹] ⧸ S) :=
    { toFun := fun g => (L g).toAddMonoidHom.toIntLinearMap
      map_one' := LinearMap.ext fun x => by
        obtain ⟨x, rfl⟩ := S.mkQ_surjective x
        show L 1 (S.mkQ x) = S.mkQ x
        rw [hL, map_one, toAdd_one, T_zero, map_one, one_mul]
      map_mul' := fun g g' => LinearMap.ext fun x => by
        obtain ⟨x, rfl⟩ := S.mkQ_surjective x
        show L (g * g') (S.mkQ x) = L g (L g' (S.mkQ x))
        rw [hL, hL, hL, map_mul φ g g', toAdd_mul, T_add, map_mul (algebraMap _ _), mul_assoc] }
  refine ⟨_, inferInstance, ρ, (S.mkQ.comp f).toAddMonoidHom, ret.toAddMonoidHom,
    surjective_relatorMap_of_surjective (laurentFractionRep F φ) q r ρ S.mkQ.toAddMonoidHom
      (fun g x => (hL g x).symm) S.mkQ_surjective
      (surjective_relatorMap_fractionRing F h hF hq hrel hker),
    fun g x => (hshift (φ g).toAdd x).trans (hL g (f x)).symm, hret, fun g hg v => ?_⟩
  obtain ⟨v, rfl⟩ := S.mkQ_surjective v
  show L g (S.mkQ v) = S.mkQ v
  rw [hL, hg, toAdd_one, T_zero, map_one, one_mul]

/-- A homomorphism to a quotient of a finite group by a central cyclic subgroup of prime order
lifts, when composition with each push-off is bijective on the homomorphisms to the quotient and
injective on those to the field of that order. -/
theorem IsSplitting.exists_lift_central (h : IsSplitting φ p m j t) [Group.FG A]
    (hq : Function.Surjective q) (hrel : ∀ i, q (r i) = 1)
    (hker : q.ker ≤ Subgroup.normalClosure (Set.range r))
    {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : Function.Injective fun β : B →* Multiplicative (ZMod ℓ) => β.comp p)
    {P P' : Type} [Group P] [Group P'] [Finite P'] (q₀ : P →* P') (hq₀ : Function.Surjective q₀)
    (ζ : Multiplicative (ZMod ℓ) →* P) (hζ : q₀.ker = ζ.range)
    (hcen : ∀ z y, y * ζ z = ζ z * y)
    (hp : Function.Bijective fun β : B →* P' => β.comp p)
    (hm : Function.Bijective fun β : B →* P' => β.comp m) (β₀ : B →* P') :
    ∃ β : B →* P, q₀.comp β = β₀ := by
  classical
  have hfin : Finite (A →* P') := finite_monoidHom A P'
  have : Finite (B →* P') := Finite.of_injective _ hp.injective
  let σ : Equiv.Perm (B →* P') := (Equiv.ofBijective _ hp).trans (Equiv.ofBijective _ hm).symm
  have hσ : ∀ β, (σ β).comp m = β.comp p := fun β =>
    (Equiv.ofBijective _ hm).apply_symm_apply (β.comp p)
  let N := orderOf σ
  have : NeZero N := ⟨(orderOf_pos σ).ne'⟩
  let γ : ZMod N → (B →* P') := fun i => (σ ^ (i.val : ℤ)) β₀
  have hγ : ∀ a : ℤ, γ (a : ZMod N) = (σ ^ a) β₀ := fun a => by
    simp only [γ, ZMod.val_intCast, N]
    rw [zpow_mod_orderOf]
  have hγp : ∀ i, (γ i).comp m = (γ (i - 1)).comp p := by
    intro i
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective i
    rw [show (a : ZMod N) - 1 = ((a - 1 : ℤ) : ZMod N) by push_cast; rfl, hγ, hγ,
      ← hσ ((σ ^ (a - 1)) β₀), ← Equiv.Perm.mul_apply, ← zpow_one_add, add_sub_cancel]
  -- the homomorphism of `π` to the shift extension of the quotient
  let β' : B →* ((ZMod N → P') ⋊[shiftAut N φ P'] π) := MonoidHom.mk' (fun b => ⟨fun i => γ i b, j b⟩) fun b c => by
    refine SemidirectProduct.ext (funext fun i => ?_) (map_mul j b c)
    show γ i (b * c) = γ i b * shiftAut N φ P' (j b) (fun i => γ i c) i
    rw [shiftAut_apply, h.map_base, map_mul]
    simp
  obtain ⟨Ψ, ⟨hΨj, hΨt⟩, -⟩ := h.lift β' (SemidirectProduct.inr t) fun a => by
    refine SemidirectProduct.ext ?_ ?_
    · funext i
      show _ = γ i (m a)
      rw [show γ i (m a) = γ (i - 1) (p a) from DFunLike.congr_fun (hγp i) a]
      simp [β', shiftAut_apply, h.map_t]
    · simp [β', h.conj]
  have hΨr : ∀ g, (Ψ g).right = g := fun g =>
    DFunLike.congr_fun (h.hom_ext (Ψ₁ := SemidirectProduct.rightHom.comp Ψ)
      (Ψ₂ := MonoidHom.id π) (MonoidHom.ext fun b => by
        rw [MonoidHom.comp_apply, MonoidHom.comp_apply,
          show Ψ (j b) = β' b from DFunLike.congr_fun hΨj b]
        rfl) (by simp [hΨt])) g
  -- the extension it pulls back
  let μ : ((ZMod N → P) ⋊[shiftAut N φ P] π) →* ((ZMod N → P') ⋊[shiftAut N φ P'] π) := SemidirectProduct.map (MonoidHom.compLeft q₀ (ZMod N)) (MonoidHom.id π)
    fun g => MonoidHom.ext fun x => funext fun i => rfl
  let E : Subgroup ((ZMod N → P) ⋊[shiftAut N φ P] π) := Ψ.range.comap μ
  let Pr : E →* π := SemidirectProduct.rightHom.comp E.subtype
  have hPr : Function.Surjective Pr := fun g => by
    choose x hx using fun i => hq₀ ((Ψ g).left i)
    exact ⟨⟨⟨x, g⟩, g, SemidirectProduct.ext (funext fun i => (hx i).symm) (hΨr g)⟩, rfl⟩
  have hmem : ∀ v : Multiplicative (ZMod N → ZMod ℓ),
      (SemidirectProduct.inl fun i => ζ (Multiplicative.ofAdd (v.toAdd i)) : ((ZMod N → P) ⋊[shiftAut N φ P] π)) ∈ E := fun v =>
    ⟨1, by
      rw [map_one]
      refine SemidirectProduct.ext (funext fun i => (MonoidHom.mem_ker.1
        (hζ.ge ⟨_, rfl⟩)).symm) rfl⟩
  let ι₀ : Multiplicative (ZMod N → ZMod ℓ) →* E :=
    MonoidHom.mk' (fun v => ⟨_, hmem v⟩) fun v v' => by
      refine Subtype.ext ?_
      show SemidirectProduct.inl _ = SemidirectProduct.inl _ * SemidirectProduct.inl _
      rw [← map_mul]
      congr 1
      funext i
      show ζ _ = ζ _ * ζ _
      rw [← map_mul]
      rfl
  have hι₀ : Pr.ker ≤ ι₀.range := by
    rintro ⟨w, g, hg⟩ hw
    have hwr : w.right = 1 := hw
    have hg1 : g = 1 := by rw [← hΨr g, hg]; exact hwr
    rw [hg1, map_one] at hg
    have hker' : ∀ i, w.left i ∈ ζ.range := fun i => hζ.le
      (congrFun (congrArg SemidirectProduct.left hg) i).symm
    choose v hv using hker'
    exact ⟨Multiplicative.ofAdd fun i => (v i).toAdd,
      Subtype.ext (SemidirectProduct.ext (funext hv) hwr.symm)⟩
  obtain ⟨V', _, ρ', f, ret, hsurj, hf, hret, hρ'⟩ :=
    h.exists_coefficients hq hrel hker (ZMod ℓ) hℓ N
  let ρ : Representation ℤ π (ZMod N → ZMod ℓ) :=
    { toFun := fun g => (LinearMap.funLeft (ZMod ℓ) (ZMod ℓ)
        fun i : ZMod N => i - ((φ g).toAdd : ZMod N)).restrictScalars ℤ
      map_one' := LinearMap.ext fun x => funext fun i => by simp [LinearMap.funLeft_apply]
      map_mul' := fun g g' => LinearMap.ext fun x => funext fun i => by
        simp [LinearMap.funLeft_apply, sub_sub] }
  have hρ : ∀ g x i, ρ g x i = x (i - ((φ g).toAdd : ZMod N)) := fun g x i => rfl
  have hconj : ∀ e x, e * ι₀ (Multiplicative.ofAdd x) * e⁻¹ =
      ι₀ (Multiplicative.ofAdd (ρ (Pr e) x)) := by
    intro e x
    refine Subtype.ext (SemidirectProduct.ext (funext fun i => ?_) (by simp [ι₀]))
    simp [ι₀, Pr, hρ, shiftAut_apply]
    rw [hcen, mul_inv_cancel_right]
  obtain ⟨s, hs⟩ := exists_lift_of_surjective_relatorMap hq hrel hker Pr hPr ι₀ hι₀
    (fun v => rfl) ρ hconj
    ρ' hsurj f hf φ.ker ret (fun g hg x => by
      rw [hρ' g hg]
      funext i
      rw [hρ, MonoidHom.mem_ker.1 hg, toAdd_one, Int.cast_zero, sub_zero]) hret
  · let z : B →* E := s.comp (j.codRestrict φ.ker fun b => h.map_base b)
    have hz : ∀ b, (z b : ((ZMod N → P) ⋊[shiftAut N φ P] π)).right = j b := fun b => hs _
    refine ⟨MonoidHom.mk' (fun b => (z b : ((ZMod N → P) ⋊[shiftAut N φ P] π)).left 0) fun a b => ?_, MonoidHom.ext fun b => ?_⟩
    · rw [map_mul, Subgroup.coe_mul, SemidirectProduct.mul_left, Pi.mul_apply, shiftAut_apply,
        hz a, h.map_base]
      simp
    · obtain ⟨g, hg⟩ := (z b).2
      have hgb : g = j b := by rw [← hΨr g, hg]; exact hz b
      rw [hgb, show Ψ (j b) = β' b from DFunLike.congr_fun hΨj b] at hg
      have := congrFun (congrArg SemidirectProduct.left hg) 0
      refine this.symm.trans ?_
      show (σ ^ (((0 : ZMod N).val : ℕ) : ℤ)) β₀ b = β₀ b
      simp

/-- **Push-offs on finite `p`-groups.**  If both push-offs are bijective on homomorphisms to
abelian groups, they are bijective on homomorphisms to finite `p`-groups. -/
theorem IsSplitting.bijective_comp_of_isPGroup (h : IsSplitting φ p m j t) [Group.FG A]
    (hq : Function.Surjective q) (hrel : ∀ i, q (r i) = 1)
    (hker : q.ker ≤ Subgroup.normalClosure (Set.range r))
    (hab : ∀ (C : Type) [CommGroup C], (Function.Bijective fun β : B →* C => β.comp p) ∧
      Function.Bijective fun β : B →* C => β.comp m)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (P : Type) [Group P] [Finite P] (hP : IsPGroup ℓ P) :
    (Function.Bijective fun β : B →* P => β.comp p) ∧
      Function.Bijective fun β : B →* P => β.comp m := by
  have := Fact.mk hℓ
  induction hn : Nat.card P using Nat.strong_induction_on generalizing P with
  | _ k ih =>
    subst hn
    rcases subsingleton_or_nontrivial P with hs | hnt
    · have hsub : ∀ G' : Type, [Group G'] → Subsingleton (G' →* P) :=
        fun G' _ => ⟨fun a b => MonoidHom.ext fun x => Subsingleton.elim _ _⟩
      have := hsub A
      have := hsub B
      exact ⟨⟨fun _ _ _ => Subsingleton.elim _ _, fun α => ⟨1, Subsingleton.elim _ _⟩⟩,
        fun _ _ _ => Subsingleton.elim _ _, fun α => ⟨1, Subsingleton.elim _ _⟩⟩
    have := hP.center_nontrivial
    have hdvd : ℓ ∣ Nat.card (Subgroup.center P) := by
      rcases (hP.to_subgroup (Subgroup.center P)).card_eq_or_dvd with h1 | h1
      · exact absurd h1 (Finite.one_lt_card (α := Subgroup.center P)).ne'
      · exact h1
    obtain ⟨⟨c, hc⟩, hcord⟩ := exists_prime_orderOf_dvd_card' ℓ hdvd
    rw [← Subgroup.orderOf_coe] at hcord
    simp only at hcord
    have : (Subgroup.zpowers c).Normal := ⟨fun x hx g => by
      rwa [Subgroup.mem_center_iff.1 ((Subgroup.zpowers_le.2 hc) hx) g, mul_inv_cancel_right]⟩
    let q₀ := QuotientGroup.mk' (Subgroup.zpowers c)
    have hlt : Nat.card (P ⧸ Subgroup.zpowers c) < Nat.card P := by
      conv_rhs => rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers c),
        Nat.card_zpowers, hcord]
      exact lt_mul_of_one_lt_right Nat.card_pos hℓ.one_lt
    obtain ⟨hpq, hmq⟩ := ih _ hlt (P ⧸ Subgroup.zpowers c) (hP.to_quotient _) rfl
    let ζ : Multiplicative (ZMod ℓ) →* P := AddMonoidHom.toMultiplicativeLeft
      (ZMod.lift ℓ ⟨(zmultiplesHom (Additive P)) (Additive.ofMul c), by
        rw [zmultiplesHom_apply, natCast_zsmul, ← hcord, ← ofMul_pow, pow_orderOf_eq_one]
        rfl⟩)
    have hζ : ∀ a : ℤ, ζ (Multiplicative.ofAdd (a : ZMod ℓ)) = c ^ a := fun a => by
      show Additive.toMul (ZMod.lift ℓ _ (a : ZMod ℓ)) = _
      rw [ZMod.lift_coe]
      rfl
    have hker₀ : q₀.ker = ζ.range := by
      rw [QuotientGroup.ker_mk']
      refine le_antisymm (Subgroup.zpowers_le.2 ⟨Multiplicative.ofAdd 1, ?_⟩) ?_
      · simpa using hζ 1
      · rintro _ ⟨z, rfl⟩
        obtain ⟨a, ha⟩ := ZMod.intCast_surjective z.toAdd
        rw [show z = Multiplicative.ofAdd (a : ZMod ℓ) by rw [ha]; rfl, hζ]
        exact Subgroup.zpow_mem_zpowers c a
    have hζinj : Function.Injective ζ := by
      refine (injective_iff_map_eq_one ζ).2 fun z hz => ?_
      obtain ⟨a, ha⟩ := ZMod.intCast_surjective z.toAdd
      rw [show z = Multiplicative.ofAdd (a : ZMod ℓ) by rw [ha]; rfl, hζ,
        ← orderOf_dvd_iff_zpow_eq_one, hcord, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ha] at hz
      exact Multiplicative.toAdd.injective hz
    have hcen : ∀ z y, y * ζ z = ζ z * y := fun z y =>
      Subgroup.mem_center_iff.1 ((Subgroup.zpowers_le.2 hc) (by
        rw [← QuotientGroup.ker_mk' (Subgroup.zpowers c)]
        exact hker₀.ge ⟨z, rfl⟩)) y
    obtain ⟨hCp, hCm⟩ := hab (Multiplicative (ZMod ℓ))
    have hlift := h.exists_lift_central hq hrel hker hCp.injective q₀
      (QuotientGroup.mk'_surjective _) ζ hker₀ hcen hpq hmq
    -- two homomorphisms with the same image in the quotient differ by one to the centre
    have hdiff : ∀ {G' : Type} [Group G'] (α α' : G' →* P), q₀.comp α = q₀.comp α' →
        ∃ δ : G' →* Multiplicative (ZMod ℓ), ∀ x, α x = ζ (δ x) * α' x := by
      intro G' _ α α' hαα
      have hmemζ : ∀ x, α x * (α' x)⁻¹ ∈ ζ.range := fun x => by
        rw [← hker₀, MonoidHom.mem_ker, map_mul, map_inv,
          show q₀ (α x) = q₀ (α' x) from DFunLike.congr_fun hαα x, mul_inv_cancel]
      choose δ hδ using hmemζ
      refine ⟨MonoidHom.mk' δ fun x y => hζinj ?_, fun x => by simp [hδ]⟩
      rw [map_mul ζ, hδ (x * y), hδ x, map_mul α, map_mul α', mul_inv_rev, mul_assoc (α x),
        ← mul_assoc (α y), ← hδ y, ← hcen (δ y), ← mul_assoc]
    have key : ∀ u : A →* B,
        (Function.Bijective fun β : B →* P ⧸ Subgroup.zpowers c => β.comp u) →
        (Function.Bijective fun β : B →* Multiplicative (ZMod ℓ) => β.comp u) →
        Function.Bijective fun β : B →* P => β.comp u := by
      intro u hu hCu
      refine ⟨fun β β' hββ => ?_, fun α => ?_⟩
      · obtain ⟨δ, hδ⟩ := hdiff β β' (hu.injective
          (show (q₀.comp β).comp u = (q₀.comp β').comp u by
            rw [MonoidHom.comp_assoc, MonoidHom.comp_assoc, show β.comp u = β'.comp u from hββ]))
        have h1 : δ = 1 := hCu.injective (MonoidHom.ext fun x => hζinj <| by
          show ζ (δ (u x)) = ζ 1
          have h2 : β (u x) = β' (u x) := DFunLike.congr_fun hββ x
          rw [hδ, mul_eq_right] at h2
          rw [map_one, h2])
        exact MonoidHom.ext fun x => by rw [hδ, h1, MonoidHom.one_apply, map_one, one_mul]
      · obtain ⟨β₀, hβ₀⟩ := hu.surjective (q₀.comp α)
        obtain ⟨β, hβ⟩ := hlift β₀
        obtain ⟨δ, hδ⟩ := hdiff α (β.comp u) (by rw [← MonoidHom.comp_assoc, hβ]; exact hβ₀.symm)
        obtain ⟨ε, hε⟩ := hCu.surjective δ
        refine ⟨MonoidHom.mk' (fun b => ζ (ε b) * β b) fun b b' => ?_, MonoidHom.ext fun x => ?_⟩
        · rw [map_mul, map_mul, map_mul, mul_assoc, mul_assoc (ζ (ε b)),
            ← mul_assoc (ζ (ε b')), ← hcen (ε b') (β b), mul_assoc (β b)]
        · show ζ (ε (u x)) * β (u x) = α x
          rw [hδ, ← show ε.comp u = δ from hε]
          rfl
    exact ⟨key p hpq hCp, key m hmq hCm⟩

/-- **Push-offs of a free group are injective**, when they are bijective on homomorphisms to
abelian groups. -/
theorem IsSplitting.injective_pushOffs (h : IsSplitting φ p m j t) [Group.FG A] {α : Type*}
    (e : A ≃* FreeGroup α) (hq : Function.Surjective q) (hrel : ∀ i, q (r i) = 1)
    (hker : q.ker ≤ Subgroup.normalClosure (Set.range r))
    (hab : ∀ (C : Type) [CommGroup C], (Function.Bijective fun β : B →* C => β.comp p) ∧
      Function.Bijective fun β : B →* C => β.comp m) :
    Function.Injective p ∧ Function.Injective m := by
  have key : ∀ u : A →* B, (∀ (ℓ : ℕ) (P : Type) [Group P] [Finite P], ℓ.Prime → IsPGroup ℓ P →
      Function.Surjective fun β : B →* P => β.comp u) → Function.Injective u := by
    intro u hu
    refine (injective_iff_map_eq_one u).2 fun a ha => ?_
    by_contra hne
    have : IsFreeGroup A := IsFreeGroup.ofMulEquiv e.symm
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨P, _, _, f, hP, hf⟩ := exists_isPGroup_apply_ne_one 2 hne
    obtain ⟨β, hβ⟩ := hu 2 P Nat.prime_two hP f
    refine hf ?_
    rw [show f a = β (u a) from (DFunLike.congr_fun hβ a).symm, ha, map_one]
  exact ⟨key p fun ℓ P _ _ hℓ hP =>
      (h.bijective_comp_of_isPGroup hq hrel hker hab hℓ P hP).1.surjective,
    key m fun ℓ P _ _ hℓ hP =>
      (h.bijective_comp_of_isPGroup hq hrel hker hab hℓ P hP).2.surjective⟩

end TwistedAlexanderB.Detection
