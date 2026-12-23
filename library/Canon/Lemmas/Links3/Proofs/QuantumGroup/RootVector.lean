import Canon.Bridge.Proofs.QuantumGroup.Generic
import Canon.Bridge.Proofs.QuantumLie.Datum
import Canon.Lemmas.QuantumGroup.CartanProduct
import Canon.Lemmas.QuantumGroup.RootVectorMap
import Canon.Other.Proofs.QuantumGroup.PBW
import Canon.QuantumGroup.PBWDividedElement

/-!
# Root vectors and their ordered monomials: two versions that agree

A proof in the library has its own quantum groups `Canon.QuantumGroup R q`, with root vectors
computed in the free algebra on the symbols `E_i`, `F_i`, `K_γ`.  For the root lattice of a Cartan
datum the algebra is the official one (`QuantumGroup.Uq`), by the isomorphism
`QuantumGroup.Uq.otherEquiv` that matches the generators.  This isomorphism carries the official
root vectors of a word to those of the proof, and so the ordered monomials in their divided powers.

## Main results

In the namespace `Published3.Links.RootVector`:

* `otherEquiv_posRootVector`, `otherEquiv_negRootVector`: the root vectors `E_γ` and `F_γ`.
* `otherEquiv_posDividedMonomial`, `otherEquiv_negDividedMonomial`: the ordered monomials in their
  divided powers.
* `rootVectorE_eq`, `rootVectorF_eq`: the root vectors for a root datum with any lattice.
* `otherEquiv_pbwDividedElement`, `otherEquiv_pbwDividedElementEv`: the official elements `e(n, δ)`
  and `e^ev(n)` as combinations of the proof's monomials `F^(m) K_m K_γ E^(n)` and
  `F^(m) K_m K_γ² E^(n)`.
-/

noncomputable section

open FreeAlgebra (ι)
open QuantumGroup (CartanDatum braidSubst Uq)

namespace Published3.Links.RootVector

section Lattice

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X]
  (R : Canon.RootDatum C.toOther X) {k : Type*} [Field k] (q : kˣ) {B : Type*} [Ring B]
  [Algebra k B]

variable (k) in
/-- The map of free algebras that reads the four symbols `E_i`, `F_i`, `K_i`, `K_i⁻¹` of a letter
`i` as the symbols `E_i`, `F_i`, `K_α`, `K_{-α}`, where `α` is the simple root of `i`. -/
def symbols : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I) →ₐ[k] R.QuantumGroupFree k :=
  FreeAlgebra.lift k <| Sum.elim (fun i => ι k (.inl i)) <|
    Sum.elim (fun i => ι k (.inr (.inl i))) <|
    Sum.elim (fun i => ι k (.inr (.inr (R.root i)))) fun i => ι k (.inr (.inr (-R.root i)))

/-- An algebra map out of the free algebra on the symbols `E_i`, `F_i`, `K_γ` is toral if it
respects the relations among the symbols `K_γ`. -/
structure IsToral (φ : R.QuantumGroupFree k →ₐ[k] B) : Prop where
  /-- The symbol `K_0` goes to `1`. -/
  map_zero : φ (ι k (.inr (.inr 0))) = 1
  /-- The symbol of a sum goes to the product. -/
  map_add (γ δ : X) : φ (ι k (.inr (.inr (γ + δ)))) =
    φ (ι k (.inr (.inr γ))) * φ (ι k (.inr (.inr δ)))

/-- The quotient map onto the quantum group is toral. -/
theorem isToral_mk : IsToral R (Canon.QuantumGroup.mk R q) :=
  ⟨Canon.QuantumGroup.K_zero, fun γ δ => (Canon.QuantumGroup.K_mul_K γ δ).symm⟩

variable {R}

/-- A toral map carries the symbol of a multiple to a power. -/
theorem IsToral.map_nsmul {φ : R.QuantumGroupFree k →ₐ[k] B} (h : IsToral R φ) (n : ℕ) (γ : X) :
    φ (ι k (.inr (.inr (n • γ)))) = φ (ι k (.inr (.inr γ))) ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero, h.map_zero]
  | succ n ih => rw [succ_nsmul, h.map_add, ih, pow_succ]

/-- A toral map stays toral after the braid operator of a letter. -/
theorem IsToral.comp_braidLift {φ : R.QuantumGroupFree k →ₐ[k] B} (h : IsToral R φ) (i : I) :
    IsToral R (φ.comp (R.braidLift q i)) where
  map_zero := by simp [Canon.RootDatum.braidLift, h.map_zero]
  map_add γ δ := by simp [Canon.RootDatum.braidLift, h.map_add]

variable [DecidableEq I]

/-- A toral map sees no difference between the two forms of the braid operator of a letter: the
substitution on the symbols of the letters, and the endomorphism of the free algebra with a symbol
`K_γ` for each element of the lattice. -/
theorem IsToral.comp_braidSubst {φ : R.QuantumGroupFree k →ₐ[k] B} (h : IsToral R φ) (i : I) :
    (φ.comp (symbols R k)).comp (braidSubst k q C i) =
      (φ.comp (R.braidLift q i)).comp (symbols R k) := by
  have hdp (v : kˣ) (x : B) (n : ℕ) :
      QuantumGroup.dividedPowerB v x n = (Canon.qFactorial v n)⁻¹ • x ^ n := by
    rw [QuantumGroup.dividedPowerB, Ring.inverse_eq_inv', QuantumGroup.otherQFactorial_eq]
  refine FreeAlgebra.hom_ext (funext fun x => ?_)
  rcases x with j | j | j | j
  · by_cases hj : j = i
    · simp [symbols, braidSubst, Canon.RootDatum.braidLift, hj]
    · simp only [braidSubst, Canon.RootDatum.braidLift, hj, symbols, Function.comp_apply,
        AlgHom.comp_apply, FreeAlgebra.lift_ι_apply, Sum.elim_inl, if_false, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [map_smul, map_mul, QuantumGroup.map_dividedPower_of_commRing, hdp, map_pow,
        FreeAlgebra.lift_ι_apply, Sum.elim_inl, smul_mul_assoc, mul_smul_comm, smul_smul,
        QuantumGroup.CartanDatum.toOther_a, QuantumGroup.CartanDatum.toOther_d]
      congr 1
      rw [div_eq_mul_inv, mul_inv]
      ring
  · by_cases hj : j = i
    · simp [symbols, braidSubst, Canon.RootDatum.braidLift, hj]
    · simp only [braidSubst, Canon.RootDatum.braidLift, hj, symbols, Function.comp_apply,
        AlgHom.comp_apply, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr, if_false, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [map_smul, map_mul, QuantumGroup.map_dividedPower_of_commRing, hdp, map_pow,
        FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr, smul_mul_assoc, mul_smul_comm,
        smul_smul, QuantumGroup.CartanDatum.toOther_a, QuantumGroup.CartanDatum.toOther_d]
      congr 1
      rw [div_eq_mul_inv, mul_inv]
      ring
  all_goals
    simp only [braidSubst, Canon.RootDatum.braidLift, symbols, Function.comp_apply,
      AlgHom.comp_apply, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr, map_mul, map_pow,
      ← h.map_nsmul, ← h.map_add, R.reflection_apply, map_neg, R.coroot_root,
      QuantumGroup.CartanDatum.toOther_a]
    congr 4
    simp only [← natCast_zsmul]
    rcases le_total (C.cartan i j) 0 with hc | hc
    · rw [Int.toNat_of_nonneg (neg_nonneg.2 hc), Int.toNat_of_nonpos hc]
      module
    · rw [Int.toNat_of_nonneg hc, Int.toNat_of_nonpos (neg_nonpos.2 hc)]
      module

/-- A toral map sees no difference between the substitutions along a word and the composite of the
braid operators of the word. -/
theorem IsToral.apply_foldr {φ : R.QuantumGroupFree k →ₐ[k] B} (h : IsToral R φ) (w : List I)
    (x : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)) :
    φ (symbols R k (w.foldr (fun i x => braidSubst k q C i x) x)) =
      φ (R.braidWord q w (symbols R k x)) := by
  induction w generalizing φ with
  | nil => rfl
  | cons i w ih =>
    exact (DFunLike.congr_fun (h.comp_braidSubst q i) _).trans (ih (h.comp_braidLift q i))

variable (R)

omit [DecidableEq I] in
/-- The quotient map after `symbols` evaluates the symbols at the generators of the quantum
group. -/
theorem mk_comp_symbols :
    (Canon.QuantumGroup.mk R q).comp (symbols R k) =
      FreeAlgebra.lift k (Sum.elim Canon.QuantumGroup.E (Sum.elim Canon.QuantumGroup.F
        (Sum.elim (fun i => Canon.QuantumGroup.K (R.root i))
          fun i => Canon.QuantumGroup.K (-R.root i)))) := by
  refine FreeAlgebra.hom_ext (funext fun x => ?_)
  rcases x with j | j | j | j <;>
    simp [symbols, Canon.QuantumGroup.E, Canon.QuantumGroup.F, Canon.QuantumGroup.K]

/-- For a root datum with any lattice, the proof's root vector `E_γ` is the official one for the
generators `E_i`, `F_i`, `K_α`, `K_{-α}` of the quantum group, `α` being the simple root of `i`. -/
theorem rootVectorE_eq (w : List I) (r : Fin w.length) :
    Canon.QuantumGroup.rootVectorE R q w r =
      QuantumGroup.rootVectorE q C Canon.QuantumGroup.E Canon.QuantumGroup.F
        (fun i => Canon.QuantumGroup.K (R.root i)) (fun i => Canon.QuantumGroup.K (-R.root i))
        w r := by
  rw [QuantumGroup.rootVectorE, ← mk_comp_symbols, AlgHom.comp_apply,
    (isToral_mk R q).apply_foldr q, Canon.QuantumGroup.rootVectorE]
  simp [symbols]

/-- For a root datum with any lattice, the proof's root vector `F_γ` is the official one for the
generators `E_i`, `F_i`, `K_α`, `K_{-α}` of the quantum group, `α` being the simple root of `i`. -/
theorem rootVectorF_eq (w : List I) (r : Fin w.length) :
    Canon.QuantumGroup.rootVectorF R q w r =
      QuantumGroup.rootVectorF q C Canon.QuantumGroup.E Canon.QuantumGroup.F
        (fun i => Canon.QuantumGroup.K (R.root i)) (fun i => Canon.QuantumGroup.K (-R.root i))
        w r := by
  rw [QuantumGroup.rootVectorF, ← mk_comp_symbols, AlgHom.comp_apply,
    (isToral_mk R q).apply_foldr q, Canon.QuantumGroup.rootVectorF]
  simp [symbols]

end Lattice

section RootLattice

variable {I : Type*} (C : CartanDatum I) {k : Type*} [Field k] (q : kˣ)

/-- The isomorphism of the two quantum groups of the root lattice carries the official element
`K_n` of a word to the proof's one. -/
theorem otherEquiv_pbwCartan (w : List I) (n : Fin w.length → ℕ) :
    Uq.otherEquiv C q (Uq.pbwCartan k q C w n) =
      Canon.QuantumGroup.pbwCartan C.toOther.rootLattice q w n := by
  have hroot (μ : I →₀ ℤ) : C.toOther.rootLattice.rootHom μ = μ := by
    simp [Canon.RootDatum.rootHom, Canon.CartanDatum.rootLattice, Finsupp.linearCombination_apply]
  rw [Uq.pbwCartan, Uq.prod_ofFn_K_pow, Uq.otherEquiv_K, Canon.QuantumGroup.pbwCartan]
  refine congrArg _ (Finset.sum_congr rfl fun r _ => ?_)
  rw [hroot, Canon.CartanDatum.wordRoot, CartanDatum.wordRoot, CartanDatum.wordProd_toOther_apply]

variable [DecidableEq I]

/-- The isomorphism of the two quantum groups of the root lattice carries the official root vector
`E_γ` of a position of a word to the proof's one. -/
theorem otherEquiv_posRootVector (w : List I) (r : Fin w.length) :
    Uq.otherEquiv C q (Uq.posRootVector k q C w r) =
      Canon.QuantumGroup.rootVectorE C.toOther.rootLattice q w r := by
  rw [rootVectorE_eq, Uq.posRootVector]
  refine (QuantumGroup.map_rootVectorE (Uq.toOther C q) q C _ _ _ _ w r).trans ?_
  simp only [Uq.toOther_E, Uq.toOther_F, Uq.toOther_K, Finsupp.single_neg]
  rfl

/-- The isomorphism of the two quantum groups of the root lattice carries the official root vector
`F_γ` of a position of a word to the proof's one. -/
theorem otherEquiv_negRootVector (w : List I) (r : Fin w.length) :
    Uq.otherEquiv C q (Uq.negRootVector k q C w r) =
      Canon.QuantumGroup.rootVectorF C.toOther.rootLattice q w r := by
  rw [rootVectorF_eq, Uq.negRootVector]
  refine (QuantumGroup.map_rootVectorF (Uq.toOther C q) q C _ _ _ _ w r).trans ?_
  simp only [Uq.toOther_E, Uq.toOther_F, Uq.toOther_K, Finsupp.single_neg]
  rfl

omit [DecidableEq I] in
/-- The isomorphism of the two quantum groups of the root lattice carries a quantum divided power to
the power divided by the proof's quantum factorial. -/
theorem otherEquiv_dividedPower (v : kˣ) (x : Uq k q (QuantumGroup.RootDatum.rootLattice C))
    (n : ℕ) :
    Uq.otherEquiv C q (QuantumGroup.dividedPowerB v x n) =
      (Canon.qFactorial v n)⁻¹ • Uq.otherEquiv C q x ^ n := by
  rw [QuantumGroup.dividedPowerB, map_smul, map_pow, Ring.inverse_eq_inv',
    QuantumGroup.otherQFactorial_eq]

/-- The isomorphism of the two quantum groups of the root lattice carries the official ordered
monomial `E^(n)` in the divided powers of the root vectors of a word to the proof's one. -/
theorem otherEquiv_posDividedMonomial (w : List I) (n : Fin w.length → ℕ) :
    Uq.otherEquiv C q (Uq.posDividedMonomial k q C w n) =
      Canon.QuantumGroup.pbwDividedE C.toOther.rootLattice q w n := by
  rw [Uq.posDividedMonomial, map_list_prod, List.map_reverse, List.map_ofFn,
    Canon.QuantumGroup.pbwDividedE]
  congr 3
  funext r
  rw [Function.comp_apply, otherEquiv_dividedPower, otherEquiv_posRootVector]
  rfl

/-- The isomorphism of the two quantum groups of the root lattice carries the official ordered
monomial `F^(n)` in the divided powers of the root vectors of a word to the proof's one. -/
theorem otherEquiv_negDividedMonomial (w : List I) (n : Fin w.length → ℕ) :
    Uq.otherEquiv C q (Uq.negDividedMonomial k q C w n) =
      Canon.QuantumGroup.pbwDividedF C.toOther.rootLattice q w n := by
  rw [Uq.negDividedMonomial, map_list_prod, List.map_reverse, List.map_ofFn,
    Canon.QuantumGroup.pbwDividedF]
  congr 3
  funext r
  rw [Function.comp_apply, otherEquiv_dividedPower, otherEquiv_negRootVector]
  rfl

end RootLattice

section DividedElement

open AddMonoidAlgebra

variable {I : Type*} [Fintype I] (k : Type*) [Field k] (C : CartanDatum I)

/-- The isomorphism of the two quantum groups of the root lattice, on a Laurent polynomial in the
generators `K_j`. -/
theorem otherEquiv_ofLaurent {k : Type*} [Field k] (q : kˣ) (f : AddMonoidAlgebra k (I → ℤ)) :
    Uq.otherEquiv C q (Uq.ofLaurent k q C f) = f.coeff.sum fun μ c =>
      c • Canon.QuantumGroup.K ((Finsupp.linearEquivFunOnFinite ℤ ℤ I).symm μ) := by
  rw [Uq.ofLaurent, AddMonoidAlgebra.lift_apply, Finsupp.sum, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_smul]
  exact congrArg _ (Uq.otherEquiv_K C q _)

variable [DecidableEq I]

/-- The official element `e(n, δ) = F^(n₁) K_(n₁) Q(n₂, δ) E^(n₃)` is the combination of the proof's
monomials `F^(n₁) K_(n₁) K_μ E^(n₃)` with the coefficients of the Laurent polynomial `Q(n₂, δ)`. -/
theorem otherEquiv_pbwDividedElement (w : List I)
    (n : (Fin w.length → ℕ) × (I → ℕ) × (Fin w.length → ℕ)) (δ : I → Fin 2) :
    Uq.otherEquiv C (QuantumGroup.genericParameter k) (Uq.pbwDividedElement k C w n δ) =
      (HabiroLe.cartanQ k C.d n.2.1 δ).coeff.sum fun μ c =>
        c • Canon.QuantumGroup.pbwDividedMonomial C.toOther.rootLattice
          (QuantumGroup.genericParameter k) w n.1
          ((Finsupp.linearEquivFunOnFinite ℤ ℤ I).symm μ) n.2.2 := by
  rw [Uq.pbwDividedElement, map_mul, map_mul, map_mul, otherEquiv_negDividedMonomial,
    otherEquiv_pbwCartan, otherEquiv_posDividedMonomial, otherEquiv_ofLaurent, Finsupp.sum,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [mul_smul_comm, smul_mul_assoc]
  rfl

/-- The Laurent polynomial `Q^ev(n)` is a polynomial in the squares of the generators and their
inverses. -/
theorem exists_mapDomain_eq_cartanQEv {ι : Type*} [Fintype ι] [DecidableEq ι] (d n : ι → ℕ) :
    ∃ f : AddMonoidAlgebra (RatFunc k) (ι → ℤ),
      mapDomainRingHom (RatFunc k) (nsmulAddMonoidHom 2) f = HabiroLe.cartanQEv k d n := by
  have hs (j : ι) (z : ℤ) (c : RatFunc k) : single (Pi.single j (2 * z)) c ∈
      (mapDomainRingHom (RatFunc k) (nsmulAddMonoidHom (α := ι → ℤ) 2)).range :=
    ⟨single (Pi.single j z) c, by simp [← Pi.single_smul]⟩
  rw [← RingHom.mem_range]
  refine Subring.prod_mem _ fun j _ => Subring.mul_mem _ (Subring.mul_mem _ ?_ ?_) ?_
  · rw [← mul_neg]
    exact hs j _ _
  · exact Subring.prod_mem _ fun i _ => Subring.sub_mem _ (Subring.one_mem _) (hs j 1 _)
  · have h := hs j 0 ((∏ i ∈ Finset.range (n j),
      (1 - RatFunc.X ^ (2 * d j) * (RatFunc.X ^ (2 * d j)) ^ i))⁻¹)
    rwa [mul_zero, Pi.single_zero] at h

/-- The official element `e^ev(n) = F^(n₁) K_(n₁) Q^ev(n₂) E^(n₃)` is the combination of the proof's
monomials `F^(n₁) K_(n₁) K_μ² E^(n₃)`, each with the coefficient of `K_μ²` in the Laurent polynomial
`Q^ev(n₂)`. -/
theorem otherEquiv_pbwDividedElementEv (w : List I)
    (n : (Fin w.length → ℕ) × (I → ℕ) × (Fin w.length → ℕ)) :
    Uq.otherEquiv C (QuantumGroup.genericParameter k) (Uq.pbwDividedElementEv k C w n) =
      ∑ᶠ μ : I →₀ ℤ, (HabiroLe.cartanQEv k C.d n.2.1).coeff (2 • ⇑μ) •
        Canon.QuantumGroup.pbwEvenMonomial C.toOther.rootLattice
          (QuantumGroup.genericParameter k) w n.1 μ n.2.2 := by
  obtain ⟨f, hf⟩ := exists_mapDomain_eq_cartanQEv k C.d n.2.1
  have hinj : Function.Injective (nsmulAddMonoidHom (α := I → ℤ) 2) :=
    fun a b h => smul_right_injective (I → ℤ) two_ne_zero h
  have hcoeff (μ : I → ℤ) : (HabiroLe.cartanQEv k C.d n.2.1).coeff (2 • μ) = f.coeff μ := by
    rw [← hf]
    exact Finsupp.mapDomain_apply hinj _ _
  have hK : Uq.otherEquiv C (QuantumGroup.genericParameter k)
      (Uq.ofLaurent (RatFunc k) (QuantumGroup.genericParameter k) C
        (HabiroLe.cartanQEv k C.d n.2.1)) = f.coeff.sum fun μ c =>
          c • Canon.QuantumGroup.K ((Finsupp.linearEquivFunOnFinite ℤ ℤ I).symm μ) ^ 2 := by
    rw [otherEquiv_ofLaurent, ← hf]
    refine (Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])).trans ?_
    refine Finsupp.sum_congr fun μ _ => ?_
    rw [pow_two, Canon.QuantumGroup.K_mul_K, ← map_add, ← two_nsmul]
    rfl
  rw [Uq.pbwDividedElementEv, map_mul, map_mul, map_mul, otherEquiv_negDividedMonomial,
    otherEquiv_pbwCartan, otherEquiv_posDividedMonomial, hK, Finsupp.sum, Finset.mul_sum,
    Finset.sum_mul, ← finsum_comp_equiv (Finsupp.linearEquivFunOnFinite ℤ ℤ I).symm.toEquiv,
    finsum_eq_sum_of_support_subset (s := f.coeff.support)]
  · refine Finset.sum_congr rfl fun μ _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, ← hcoeff]
    rfl
  · intro μ hμ
    rw [Finset.mem_coe, Finsupp.mem_support_iff, ← hcoeff]
    exact fun h => hμ ((congrArg (· • _) h).trans (zero_smul _ _))

end DividedElement

end Published3.Links.RootVector
