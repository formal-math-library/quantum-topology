/-
The matrix of a `q`-holonomic operator of the quantum group over `ℚ(v)`.
-/
import Canon.Lemmas.QHolonomic.MixedDomain
import Canon.Lemmas.QHolonomic.Proper
import Canon.Lemmas.QuantumGroup.PBWMatrix

/-!
# The matrix of a `q`-holonomic operator

Facts about `QuantumGroup.Uq.IsQHolonomicOperator`, the `q`-holonomic operators of the quantum
group over `ℚ(v)` for a word:

* `QuantumGroup.Uq.pbwCoordinates_injective`, `QuantumGroup.Uq.pbwCoordinates_surjective`: the
  pairs of triples correspond to the points of coordinates;
* `QuantumGroup.Uq.isQHolonomicOperator_iff_of_basis`: when the elements `x_σ` are the members of
  a basis, the operator is `q`-holonomic exactly when its matrix entries in this basis are the
  values of a `q`-holonomic function at the coordinates;
* `QuantumGroup.Uq.isQHolonomicOperator_of_forall_apply_eq`: an operator that sends `x_σ` to a
  power of `v`, with exponent an affine form in the coordinates, times `x_(σ + d)` is
  `q`-holonomic;
* `QuantumGroup.Uq.not_isQHolonomicOperator_of_apply_eq_indicator`: in type `A₁` the diagonal
  operator whose entries are the values of the indicator function of the powers of two at the
  first coordinate is not `q`-holonomic.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

namespace QHolonomic

variable {R : Type*} [CommRing R] {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
  [DecidableEq κ] {M : Type*} [AddCommMonoid M] [Module R M]

/-- The powers of `v ^ 2` in `ℚ(v)` are pairwise distinct. -/
theorem injective_pow_mk0_X_mul_self :
    Function.Injective fun k : ℕ => (((Units.mk0 RatFunc.X RatFunc.X_ne_zero *
      Units.mk0 RatFunc.X RatFunc.X_ne_zero : (RatFunc ℚ)ˣ) : RatFunc ℚ)) ^ k := by
  have h1 : ¬ IsOfFinOrder (Units.mk0 RatFunc.X RatFunc.X_ne_zero *
      Units.mk0 RatFunc.X RatFunc.X_ne_zero : (RatFunc ℚ)ˣ) := fun h => by
    obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    rw [← pow_two, ← pow_mul] at h1
    exact QuantumGroup.IntegrableModule.mk0_X_pow_ne_one (2 * n) (by omega) h1
  intro a b hab
  exact injective_pow_iff_not_isOfFinOrder.2 h1 (Units.ext (by simpa using hab))

/-- The zero function is `q`-holonomic. -/
theorem isQHolonomicMixed_zero [IsDomain R] (q : Rˣ)
    (hq : Function.Injective fun k : ℕ => (q : R) ^ k) :
    IsQHolonomicMixed q (0 : (ι → ℕ) × (κ → ℤ) → M) := by
  refine ⟨inferInstance, hq, 1, fun m => ?_⟩
  have h : Submodule.map ((QWeylAlgebra.mixedToEnd M q).toLinearMap.flip
      (0 : (ι → ℕ) × (κ → ℤ) → M)) (QWeylAlgebra.degreeLE (q : R) (ι ⊕ κ) m) = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨P, -, rfl⟩
    simp
  rw [h]
  have h1 : Module.rank R ↥(⊥ : Submodule R ((ι → ℕ) × (κ → ℤ) → M)) ≤ 1 := by
    rcases subsingleton_or_nontrivial R with hR | hR
    · rw [rank_subsingleton]
    · rw [rank_bot]
      exact zero_le_one
  refine h1.trans ?_
  exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)

end QHolonomic

namespace QuantumGroup

namespace Uq

open QHolonomic QHolonomic.QWeylAlgebra

variable {I : Type*} {t : ℕ}

/-- The values of the variables at the coordinates of a pair of triples. -/
theorem mixedCoord_pbwCoordinates (σ σ' : (Fin t → ℕ) × (I →₀ ℤ) × (Fin t → ℕ)) :
    mixedCoord (pbwCoordinates σ σ') =
      Sum.elim (Sum.elim (Sum.elim (fun r => (σ.1 r : ℤ)) fun r => (σ.2.2 r : ℤ))
        (Sum.elim (fun r => (σ'.1 r : ℤ)) fun r => (σ'.2.2 r : ℤ))) (Sum.elim σ.2.1 σ'.2.1) := by
  funext s
  rcases s with ((r | r) | (r | r)) | (i | i) <;> rfl

/-- Two pairs of triples with the same coordinates are equal. -/
theorem pbwCoordinates_injective {σ σ' τ τ' : (Fin t → ℕ) × (I →₀ ℤ) × (Fin t → ℕ)}
    (h : pbwCoordinates σ σ' = pbwCoordinates τ τ') : σ = τ ∧ σ' = τ' := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  refine ⟨Prod.ext (funext fun r => ?_) (Prod.ext (Finsupp.ext fun i => ?_) (funext fun r => ?_)),
    Prod.ext (funext fun r => ?_) (Prod.ext (Finsupp.ext fun i => ?_) (funext fun r => ?_))⟩
  · exact congrFun h1 (Sum.inl (Sum.inl r))
  · exact congrFun h2 (Sum.inl i)
  · exact congrFun h1 (Sum.inl (Sum.inr r))
  · exact congrFun h1 (Sum.inr (Sum.inl r))
  · exact congrFun h2 (Sum.inr i)
  · exact congrFun h1 (Sum.inr (Sum.inr r))

/-- Every point of `ℕ^(4 t) × ℤ^(2 ℓ)` is the point of coordinates of a pair of triples. -/
theorem pbwCoordinates_surjective [Finite I]
    (x : ((Fin t ⊕ Fin t) ⊕ (Fin t ⊕ Fin t) → ℕ) × (I ⊕ I → ℤ)) :
    ∃ σ σ' : (Fin t → ℕ) × (I →₀ ℤ) × (Fin t → ℕ), pbwCoordinates σ σ' = x := by
  refine ⟨(fun r => x.1 (Sum.inl (Sum.inl r)),
      Finsupp.equivFunOnFinite.symm fun i => x.2 (Sum.inl i), fun r => x.1 (Sum.inl (Sum.inr r))),
    (fun r => x.1 (Sum.inr (Sum.inl r)),
      Finsupp.equivFunOnFinite.symm fun i => x.2 (Sum.inr i), fun r => x.1 (Sum.inr (Sum.inr r))),
    Prod.ext (funext fun s => ?_) (funext fun s => ?_)⟩
  · rcases s with (r | r) | (r | r) <;> rfl
  · rcases s with i | i <;> rfl

section Basis

variable [Fintype I] [DecidableEq I] {C : CartanDatum I} {w : List I}

/-- When the elements `x_σ` of a word are the members of a basis, an operator is `q`-holonomic
exactly when its matrix entries in this basis are the values of a `q`-holonomic function at the
coordinates. -/
theorem isQHolonomicOperator_iff_of_basis
    (b : Module.Basis ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) (RatFunc ℚ)
      (Uq (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (RootDatum.rootLattice C)))
    (hb : ∀ σ, b σ = pbwElement C w σ)
    (A : Module.End (RatFunc ℚ)
      (Uq (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (RootDatum.rootLattice C))) :
    IsQHolonomicOperator C w A ↔
      ∃ f : ((Fin w.length ⊕ Fin w.length) ⊕ (Fin w.length ⊕ Fin w.length) → ℕ) × (I ⊕ I → ℤ) →
          RatFunc ℚ,
        IsQHolonomicMixed (Units.mk0 RatFunc.X RatFunc.X_ne_zero *
          Units.mk0 RatFunc.X RatFunc.X_ne_zero : (RatFunc ℚ)ˣ) f ∧
        ∀ σ σ', b.repr (A (b σ)) σ' = f (pbwCoordinates σ σ') := by
  constructor
  · rintro ⟨f, hf, h⟩
    refine ⟨f, hf, fun σ σ' => ?_⟩
    obtain ⟨hfin, hA⟩ := h σ
    rw [hb σ, hA]
    simp_rw [← hb]
    exact repr_finsum_smul b _ hfin σ'
  · rintro ⟨f, hf, h⟩
    refine ⟨f, hf, fun σ => ?_⟩
    have hfin : (Function.support fun σ' => f (pbwCoordinates σ σ')).Finite := by
      have h1 : (fun σ' => f (pbwCoordinates σ σ')) = ⇑(b.repr (A (b σ))) :=
        funext fun σ' => (h σ σ').symm
      rw [h1]
      exact (b.repr (A (b σ))).hasFiniteSupport
    refine ⟨hfin, ?_⟩
    apply b.repr.injective
    ext σ'
    simp_rw [← hb]
    rw [repr_finsum_smul b _ hfin σ', h]

end Basis

section Monomial

variable [Fintype I] [DecidableEq I] {t : ℕ}

/-- The function on the lattice of the coordinates of pairs `(σ, σ')` of triples that is `1` at
the pairs with `σ' = σ + d` and `0` elsewhere. -/
def shiftDelta (d : (Fin t → ℕ) × (I →₀ ℤ) × (Fin t → ℕ))
    (y : ((Fin t ⊕ Fin t) ⊕ (Fin t ⊕ Fin t)) ⊕ (I ⊕ I) → ℤ) : RatFunc ℚ :=
  (∏ r, kron (RatFunc ℚ) (y (Sum.inl (Sum.inr (Sum.inl r))) - y (Sum.inl (Sum.inl (Sum.inl r))) -
      d.1 r)) *
    (∏ r, kron (RatFunc ℚ) (y (Sum.inl (Sum.inr (Sum.inr r))) -
      y (Sum.inl (Sum.inl (Sum.inr r))) - d.2.2 r)) *
    ∏ i, kron (RatFunc ℚ) (y (Sum.inr (Sum.inr i)) - y (Sum.inr (Sum.inl i)) - d.2.1 i)

/-- The function `shiftDelta d` is `q`-proper. -/
theorem isQProper_shiftDelta (d : (Fin t → ℕ) × (I →₀ ℤ) × (Fin t → ℕ)) :
    IsQProper (Units.mk0 RatFunc.X RatFunc.X_ne_zero : (RatFunc ℚ)ˣ) (shiftDelta d) := by
  have hk := isQProperOne_kron (K := RatFunc ℚ) _ mk0_X_zpow_ne_one
  have h1 := isQProper_prod (v := (Units.mk0 RatFunc.X RatFunc.X_ne_zero : (RatFunc ℚ)ˣ))
    Finset.univ
    (fun (r : Fin t) (y : ((Fin t ⊕ Fin t) ⊕ (Fin t ⊕ Fin t)) ⊕ (I ⊕ I) → ℤ) =>
      kron (RatFunc ℚ) (y (Sum.inl (Sum.inr (Sum.inl r))) - y (Sum.inl (Sum.inl (Sum.inl r))) -
        d.1 r))
    (fun r _ => hk.comp_aff (((isAff_coord _).sub (isAff_coord _)).sub (isAff_const _)))
  have h2 := isQProper_prod (v := (Units.mk0 RatFunc.X RatFunc.X_ne_zero : (RatFunc ℚ)ˣ))
    Finset.univ
    (fun (r : Fin t) (y : ((Fin t ⊕ Fin t) ⊕ (Fin t ⊕ Fin t)) ⊕ (I ⊕ I) → ℤ) =>
      kron (RatFunc ℚ) (y (Sum.inl (Sum.inr (Sum.inr r))) - y (Sum.inl (Sum.inl (Sum.inr r))) -
        d.2.2 r))
    (fun r _ => hk.comp_aff (((isAff_coord _).sub (isAff_coord _)).sub (isAff_const _)))
  have h3 := isQProper_prod (v := (Units.mk0 RatFunc.X RatFunc.X_ne_zero : (RatFunc ℚ)ˣ))
    Finset.univ
    (fun (i : I) (y : ((Fin t ⊕ Fin t) ⊕ (Fin t ⊕ Fin t)) ⊕ (I ⊕ I) → ℤ) =>
      kron (RatFunc ℚ) (y (Sum.inr (Sum.inr i)) - y (Sum.inr (Sum.inl i)) - d.2.1 i))
    (fun i _ => hk.comp_aff (((isAff_coord _).sub (isAff_coord _)).sub (isAff_const _)))
  convert (h1.mul h2).mul h3 using 1
  funext y
  simp only [shiftDelta, Pi.mul_apply, Finset.prod_apply]

/-- The value of `shiftDelta d` at the coordinates of a pair of triples. -/
theorem shiftDelta_pbwCoordinates (d σ σ' : (Fin t → ℕ) × (I →₀ ℤ) × (Fin t → ℕ)) :
    shiftDelta d (mixedCoord (pbwCoordinates σ σ')) = if σ' = σ + d then 1 else 0 := by
  rw [mixedCoord_pbwCoordinates]
  simp only [shiftDelta, Sum.elim_inl, Sum.elim_inr]
  have hk0 : ∀ x : ℤ, x = 0 → kron (RatFunc ℚ) x = 1 := fun x hx => if_pos hx
  have hk1 : ∀ x : ℤ, x ≠ 0 → kron (RatFunc ℚ) x = 0 := fun x hx => if_neg hx
  by_cases h : σ' = σ + d
  · subst h
    rw [if_pos rfl, Finset.prod_eq_one fun r _ => hk0 _ (by simp),
      Finset.prod_eq_one fun r _ => hk0 _ (by simp),
      Finset.prod_eq_one fun i _ => hk0 _ (by simp), one_mul, one_mul]
  · rw [if_neg h]
    by_contra hne
    apply h
    have h1 : ∀ r, (σ'.1 r : ℤ) - σ.1 r - d.1 r = 0 := by
      by_contra h1
      obtain ⟨r, hr⟩ := not_forall.1 h1
      exact hne (by rw [Finset.prod_eq_zero (Finset.mem_univ r) (hk1 _ hr), zero_mul, zero_mul])
    have h2 : ∀ r, (σ'.2.2 r : ℤ) - σ.2.2 r - d.2.2 r = 0 := by
      by_contra h2
      obtain ⟨r, hr⟩ := not_forall.1 h2
      exact hne (by
        rw [Finset.prod_eq_zero (s := Finset.univ)
          (f := fun r => kron (RatFunc ℚ) ((σ'.2.2 r : ℤ) - σ.2.2 r - d.2.2 r))
          (Finset.mem_univ r) (hk1 _ hr), mul_zero, zero_mul])
    have h3 : ∀ i, σ'.2.1 i - σ.2.1 i - d.2.1 i = 0 := by
      by_contra h3
      obtain ⟨i, hi⟩ := not_forall.1 h3
      exact hne (by
        rw [Finset.prod_eq_zero (s := Finset.univ)
          (f := fun i => kron (RatFunc ℚ) (σ'.2.1 i - σ.2.1 i - d.2.1 i))
          (Finset.mem_univ i) (hk1 _ hi), mul_zero])
    refine Prod.ext (funext fun r => ?_) (Prod.ext (Finsupp.ext fun i => ?_) (funext fun r => ?_))
    · have := h1 r
      simp only [Prod.fst_add, Pi.add_apply]
      omega
    · have := h3 i
      simp only [Prod.snd_add, Prod.fst_add, Finsupp.add_apply]
      omega
    · have := h2 r
      simp only [Prod.snd_add, Pi.add_apply]
      omega

variable {C : CartanDatum I} {w : List I}

/-- An operator that sends every `x_σ` to the multiple of `x_(σ + d)` by a power of `v` whose
exponent is an affine form in the coordinates is `q`-holonomic. -/
theorem isQHolonomicOperator_of_forall_apply_eq
    (d : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))
    {g : (((Fin w.length ⊕ Fin w.length) ⊕ (Fin w.length ⊕ Fin w.length)) ⊕ (I ⊕ I) → ℤ) → ℤ}
    (hg : IsAff g)
    {A : Module.End (RatFunc ℚ)
      (Uq (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (RootDatum.rootLattice C))}
    (hA : ∀ σ, A (pbwElement C w σ) =
      (((Units.mk0 RatFunc.X RatFunc.X_ne_zero : (RatFunc ℚ)ˣ) ^
        g (mixedCoord (pbwCoordinates σ (σ + d))) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
          pbwElement C w (σ + d)) :
    IsQHolonomicOperator C w A := by
  have hgrowth := ((isQProper_exp_aff (Units.mk0 RatFunc.X RatFunc.X_ne_zero : (RatFunc ℚ)ˣ)
    hg).mul (isQProper_shiftDelta d)).hasGrowth
  rw [Fintype.card_sum] at hgrowth
  refine ⟨_, isQHolonomicMixed_of_hasGrowth (e := 2) (pow_two _).symm
    injective_pow_mk0_X_mul_self hgrowth, fun σ => ?_⟩
  have hval : ∀ σ', ((fun y => (((Units.mk0 RatFunc.X RatFunc.X_ne_zero : (RatFunc ℚ)ˣ) ^
      g y : (RatFunc ℚ)ˣ) : RatFunc ℚ)) * shiftDelta d) (mixedCoord (pbwCoordinates σ σ')) =
        if σ' = σ + d then (((Units.mk0 RatFunc.X RatFunc.X_ne_zero : (RatFunc ℚ)ˣ) ^
          g (mixedCoord (pbwCoordinates σ (σ + d))) : (RatFunc ℚ)ˣ) : RatFunc ℚ) else 0 := by
    intro σ'
    rw [Pi.mul_apply, shiftDelta_pbwCoordinates]
    by_cases h : σ' = σ + d
    · rw [if_pos h, if_pos h, mul_one, h]
    · rw [if_neg h, if_neg h, mul_zero]
  constructor
  · refine (Set.finite_singleton (σ + d)).subset fun σ' h => ?_
    by_contra hne
    exact h ((hval σ').trans (if_neg fun h' => hne (Set.mem_singleton_iff.2 h')))
  · rw [hA, finsum_eq_single _ (σ + d) (fun σ' hne => by rw [hval, if_neg hne, zero_smul]), hval,
      if_pos rfl]

end Monomial

section Diagonal

open Classical in
/-- The function on the lattice of the six coordinates of a pair of triples `(n, j, m)`,
`(n', j', m')` of one-letter words that is `1` when `n` is a power of two and `n' = n`,
`m' = m`, `j' = j`, and `0` otherwise. -/
def diagIndicator (y : ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) ⊕ (Fin 1 ⊕ Fin 1) → ℤ) : RatFunc ℚ :=
  if (∃ e : ℕ, y (Sum.inl (Sum.inl (Sum.inl 0))) = 2 ^ e) ∧
      y (Sum.inl (Sum.inr (Sum.inl 0))) = y (Sum.inl (Sum.inl (Sum.inl 0))) ∧
      y (Sum.inl (Sum.inr (Sum.inr 0))) = y (Sum.inl (Sum.inl (Sum.inr 0))) ∧
      y (Sum.inr (Sum.inr 0)) = y (Sum.inr (Sum.inl 0)) then 1 else 0

/-- The operator `Q_n ^ p₀ Q_m ^ p₁ Q_j ^ p₂ E_n ^ p₃ E_n' ^ (p₃ + p₄) E_m' ^ p₅ E_j' ^ p₆` of
the `q`-Weyl algebra of the six coordinates. -/
def diagMonomial (q : RatFunc ℚ) (p : Fin 7 → ℕ) :
    QWeylAlgebra (RatFunc ℚ) q (((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) ⊕ (Fin 1 ⊕ Fin 1)) :=
  QWeylAlgebra.Q q (Sum.inl (Sum.inl (Sum.inl 0))) ^ p 0 *
    (QWeylAlgebra.Q q (Sum.inl (Sum.inl (Sum.inr 0))) ^ p 1 *
      (QWeylAlgebra.Q q (Sum.inr (Sum.inl 0)) ^ p 2 *
        (QWeylAlgebra.E q (Sum.inl (Sum.inl (Sum.inl 0))) ^ p 3 *
          (QWeylAlgebra.E q (Sum.inl (Sum.inr (Sum.inl 0))) ^ (p 3 + p 4) *
            (QWeylAlgebra.E q (Sum.inl (Sum.inr (Sum.inr 0))) ^ p 5 *
              QWeylAlgebra.E q (Sum.inr (Sum.inr 0)) ^ p 6)))))

/-- The degree of the operator `diagMonomial q p`. -/
theorem diagMonomial_mem_degreeLE (q : RatFunc ℚ) (p : Fin 7 → ℕ) :
    diagMonomial q p ∈ degreeLE q (((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) ⊕ (Fin 1 ⊕ Fin 1))
      (p 0 + (p 1 + (p 2 + (p 3 + (p 3 + p 4 + (p 5 + p 6)))))) :=
  mul_mem_degreeLE (Q_pow_mem_degreeLE _ _) (mul_mem_degreeLE (Q_pow_mem_degreeLE _ _)
    (mul_mem_degreeLE (Q_pow_mem_degreeLE _ _) (mul_mem_degreeLE (E_pow_mem_degreeLE _ _)
      (mul_mem_degreeLE (E_pow_mem_degreeLE _ _) (mul_mem_degreeLE (E_pow_mem_degreeLE _ _)
        (E_pow_mem_degreeLE _ _))))))

/-- The action of the operator `diagMonomial q p` on a function of the coordinates. -/
theorem mixedToEnd_diagMonomial (q : (RatFunc ℚ)ˣ) (p : Fin 7 → ℕ)
    (G : (((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) ⊕ (Fin 1 ⊕ Fin 1) → ℤ) → RatFunc ℚ)
    (x : ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1) → ℕ) × (Fin 1 ⊕ Fin 1 → ℤ)) :
    mixedToEnd (RatFunc ℚ) q (diagMonomial (q : RatFunc ℚ) p) (fun x => G (mixedCoord x)) x =
      ((q ^ ((p 0 : ℤ) * mixedCoord x (Sum.inl (Sum.inl (Sum.inl 0)))) : (RatFunc ℚ)ˣ) :
          RatFunc ℚ) *
        (((q ^ ((p 1 : ℤ) * mixedCoord x (Sum.inl (Sum.inl (Sum.inr 0)))) : (RatFunc ℚ)ˣ) :
            RatFunc ℚ) *
          (((q ^ ((p 2 : ℤ) * mixedCoord x (Sum.inr (Sum.inl 0))) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
            G (mixedCoord x + Pi.single (Sum.inl (Sum.inl (Sum.inl 0))) (p 3 : ℤ) +
              Pi.single (Sum.inl (Sum.inr (Sum.inl 0))) ((p 3 + p 4 : ℕ) : ℤ) +
              Pi.single (Sum.inl (Sum.inr (Sum.inr 0))) (p 5 : ℤ) +
              Pi.single (Sum.inr (Sum.inr 0)) (p 6 : ℤ)))) := by
  have e1 := mixedToEnd_E_pow_comp (q := q) (Sum.inr (Sum.inr 0)) (p 6) G
  have e2 := mixedToEnd_E_pow_comp (q := q) (Sum.inl (Sum.inr (Sum.inr 0))) (p 5)
    (fun y => G (y + Pi.single (Sum.inr (Sum.inr 0)) (p 6 : ℤ)))
  have e3 := mixedToEnd_E_pow_comp (q := q) (Sum.inl (Sum.inr (Sum.inl 0))) (p 3 + p 4)
    (fun y => G (y + Pi.single (Sum.inl (Sum.inr (Sum.inr 0))) (p 5 : ℤ) +
      Pi.single (Sum.inr (Sum.inr 0)) (p 6 : ℤ)))
  have e4 := mixedToEnd_E_pow_comp (q := q) (Sum.inl (Sum.inl (Sum.inl 0))) (p 3)
    (fun y => G (y + Pi.single (Sum.inl (Sum.inr (Sum.inl 0))) ((p 3 + p 4 : ℕ) : ℤ) +
      Pi.single (Sum.inl (Sum.inr (Sum.inr 0))) (p 5 : ℤ) +
      Pi.single (Sum.inr (Sum.inr 0)) (p 6 : ℤ)))
  simp only [diagMonomial, map_mul, Module.End.mul_apply]
  rw [e1, e2, e3, e4, mixedToEnd_Q_pow_apply, mixedToEnd_Q_pow_apply, mixedToEnd_Q_pow_apply]
  simp only [smul_eq_mul]

/-- The pair of triples `(z₀ + z₃, z₂ + z₅, z₁ + z₄)`, `(z₀, z₂, z₁)` of one-letter words, as a
point of coordinates. -/
def diagPoint (z : Fin 6 → ℕ) : ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1) → ℕ) × (Fin 1 ⊕ Fin 1 → ℤ) :=
  pbwCoordinates (t := 1) (I := Fin 1)
    (fun _ => z 0 + z 3, Finsupp.single 0 ((z 2 + z 5 : ℕ) : ℤ), fun _ => z 1 + z 4)
    (fun _ => z 0, Finsupp.single 0 ((z 2 : ℕ) : ℤ), fun _ => z 1)

/-- The value at the point `diagPoint z` of the image of the function `diagIndicator` of the
coordinates under the operator `diagMonomial q p`. -/
theorem mixedToEnd_diagMonomial_diagIndicator (q : (RatFunc ℚ)ˣ) (p : Fin 7 → ℕ)
    (z : Fin 6 → ℕ) :
    mixedToEnd (RatFunc ℚ) q (diagMonomial (q : RatFunc ℚ) p)
        (fun x => diagIndicator (mixedCoord x)) (diagPoint z) =
      if p 4 = z 3 ∧ p 5 = z 4 ∧ p 6 = z 5 then
        (q : RatFunc ℚ) ^ (p 0 * (z 0 + z 3)) * ((q : RatFunc ℚ) ^ (p 1 * (z 1 + z 4)) *
          ((q : RatFunc ℚ) ^ (p 2 * (z 2 + z 5)) *
            Set.indicator {N : ℕ | ∃ k : ℕ, N = 2 ^ k} (fun _ => (1 : RatFunc ℚ))
              (z 0 + z 3 + p 3)))
      else 0 := by
  classical
  rw [mixedToEnd_diagMonomial]
  have hc : mixedCoord (diagPoint z) =
      Sum.elim (Sum.elim (Sum.elim (fun _ => ((z 0 + z 3 : ℕ) : ℤ)) fun _ => ((z 1 + z 4 : ℕ) : ℤ))
        (Sum.elim (fun _ => ((z 0 : ℕ) : ℤ)) fun _ => ((z 1 : ℕ) : ℤ)))
        (Sum.elim (Finsupp.single (0 : Fin 1) ((z 2 + z 5 : ℕ) : ℤ))
          (Finsupp.single (0 : Fin 1) ((z 2 : ℕ) : ℤ))) := by
    rw [diagPoint, mixedCoord_pbwCoordinates]
  rw [hc]
  simp only [Sum.elim_inl, Sum.elim_inr, Finsupp.single_eq_same, diagIndicator, Pi.add_apply,
    Pi.single_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_true, if_false, add_zero,
    ← Nat.cast_mul, zpow_natCast, Units.val_pow_eq_pow_val]
  by_cases hp : p 4 = z 3 ∧ p 5 = z 4 ∧ p 6 = z 5
  · obtain ⟨h4, h5, h6⟩ := hp
    have hiff : (∃ e : ℕ, ((z 0 + z 3 : ℕ) : ℤ) + (p 3 : ℤ) = 2 ^ e) ↔
        ∃ k : ℕ, z 0 + z 3 + p 3 = 2 ^ k := by
      constructor
      · rintro ⟨e, he⟩
        exact ⟨e, by exact_mod_cast he⟩
      · rintro ⟨k, hk⟩
        exact ⟨k, by exact_mod_cast hk⟩
    by_cases hex : ∃ k : ℕ, z 0 + z 3 + p 3 = 2 ^ k
    · rw [if_pos ⟨hiff.2 hex, by push_cast; omega, by push_cast; omega, by push_cast; omega⟩,
        if_pos ⟨h4, h5, h6⟩, Set.indicator_of_mem
          (show z 0 + z 3 + p 3 ∈ {N : ℕ | ∃ k : ℕ, N = 2 ^ k} from hex)]
    · rw [if_neg fun h => hex (hiff.1 h.1), if_pos ⟨h4, h5, h6⟩, Set.indicator_of_notMem
        (show z 0 + z 3 + p 3 ∉ {N : ℕ | ∃ k : ℕ, N = 2 ^ k} from hex)]
  · rw [if_neg hp, if_neg]
    · simp
    · rintro ⟨-, h1, h2, h3⟩
      apply hp
      refine ⟨?_, ?_, ?_⟩ <;> push_cast at h1 h2 h3 <;> omega

/-- The function `diagIndicator` of the coordinates is not `q`-holonomic when `q` is not a root
of unity: the operators `diagMonomial q p` with `p` bounded by `M` have degree at most `8 * M`
and send it to `(M + 1) ^ 7` linearly independent functions, more than a constant times
`(8 * M + 1) ^ 6`. -/
theorem not_isQHolonomicMixed_diagIndicator {q : (RatFunc ℚ)ˣ}
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    ¬ IsQHolonomicMixed q
      fun x : ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1) → ℕ) × (Fin 1 ⊕ Fin 1 → ℤ) =>
        diagIndicator (mixedCoord x) := by
  rintro ⟨-, -, C, hC⟩
  have hqinj : Function.Injective fun n : ℕ => (q : RatFunc ℚ) ^ n := by
    have h1 : ¬ IsOfFinOrder q := fun h => by
      obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
      exact hq n hn.ne' h1
    have h2 := injective_pow_iff_not_isOfFinOrder.2 h1
    intro a b hab
    exact h2 (Units.ext (by simpa using hab))
  set M := C * 8 ^ 6 with hM
  have hC' := hC (8 * M)
  set f : ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1) → ℕ) × (Fin 1 ⊕ Fin 1 → ℤ) → RatFunc ℚ :=
    fun x => diagIndicator (mixedCoord x) with hf
  set ev := (mixedToEnd (RatFunc ℚ) q).toLinearMap.flip f with hev
  let w : (Fin 7 → Fin (M + 1)) →
      QWeylAlgebra (RatFunc ℚ) (q : RatFunc ℚ)
        (((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) ⊕ (Fin 1 ⊕ Fin 1)) :=
    fun p => diagMonomial (q : RatFunc ℚ) fun i => (p i : ℕ)
  have hind : LinearIndependent (RatFunc ℚ) fun p => ev (w p) := by
    refine LinearIndependent.of_comp (LinearMap.funLeft (RatFunc ℚ) (RatFunc ℚ) diagPoint) ?_
    have h1 := (linearIndependent_diagonal_shifts_indicator hqinj).comp
      (fun (p : Fin 7 → Fin (M + 1)) (i : Fin 7) => (p i : ℕ))
      (fun p p' hpp => funext fun i => Fin.ext (congrFun hpp i))
    have h2 : (⇑(LinearMap.funLeft (RatFunc ℚ) (RatFunc ℚ) diagPoint) ∘ fun p => ev (w p)) =
        fun (p : Fin 7 → Fin (M + 1)) (z : Fin 6 → ℕ) => _ :=
      funext fun p => funext fun z =>
        mixedToEnd_diagMonomial_diagIndicator q (fun i => (p i : ℕ)) z
    rw [h2]
    exact h1
  have hmem : ∀ p, ev (w p) ∈ Submodule.map ev
      (degreeLE (q : RatFunc ℚ) (((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) ⊕ (Fin 1 ⊕ Fin 1))
        (8 * M)) := by
    intro p
    refine Submodule.mem_map_of_mem (degreeLE_mono ?_ (diagMonomial_mem_degreeLE _ _))
    have h0 := (p 0).isLt
    have h1 := (p 1).isLt
    have h2 := (p 2).isLt
    have h3 := (p 3).isLt
    have h4 := (p 4).isLt
    have h5 := (p 5).isLt
    have h6 := (p 6).isLt
    omega
  have hind' : LinearIndependent (RatFunc ℚ) fun p => (⟨ev (w p), hmem p⟩ :
      ↥(Submodule.map ev (degreeLE (q : RatFunc ℚ)
        (((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) ⊕ (Fin 1 ⊕ Fin 1)) (8 * M)))) :=
    LinearIndependent.of_comp (Submodule.subtype _) hind
  have h1 := hind'.cardinal_lift_le_rank
  rw [Cardinal.mk_fintype, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Cardinal.lift_natCast, Cardinal.lift_id'] at h1
  have h2 := h1.trans hC'
  have h3 : (M + 1) ^ 7 ≤ C * (1 + 8 * M) ^ 6 := by
    have h4 : Fintype.card ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) + Fintype.card (Fin 1 ⊕ Fin 1) =
        6 := by
      simp
    rw [h4] at h2
    exact_mod_cast h2
  have h5 : (1 + 8 * M) ^ 6 ≤ 8 ^ 6 * (M + 1) ^ 6 := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by omega) 6
  have h6 : (M + 1) ^ 7 ≤ M * (M + 1) ^ 6 := by
    calc (M + 1) ^ 7 ≤ C * (1 + 8 * M) ^ 6 := h3
      _ ≤ C * (8 ^ 6 * (M + 1) ^ 6) := Nat.mul_le_mul_left _ h5
      _ = M * (M + 1) ^ 6 := by rw [hM, mul_assoc]
  have h7 : 0 < (M + 1) ^ 6 := by positivity
  have h8 : (M + 1) ^ 7 = (M + 1) ^ 6 * (M + 1) := pow_succ _ _
  nlinarith

/-- In type `A₁` an operator that multiplies the basis vector `x_(n, j, m)` of the one-letter
word by `1` when `n` is a power of two and by `0` otherwise is not `q`-holonomic. -/
theorem not_isQHolonomicOperator_of_apply_eq_indicator
    (b : Module.Basis ((Fin 1 → ℕ) × (Fin 1 →₀ ℤ) × (Fin 1 → ℕ)) (RatFunc ℚ)
      (Uq (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
        (RootDatum.rootLattice (CartanDatum.typeA 1))))
    (hb : ∀ σ, b σ = pbwElement (CartanDatum.typeA 1) [0] σ)
    {A : Module.End (RatFunc ℚ) (Uq (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
      (RootDatum.rootLattice (CartanDatum.typeA 1)))}
    (hA : ∀ σ, A (b σ) = Set.indicator {N : ℕ | ∃ k : ℕ, N = 2 ^ k} (fun _ => (1 : RatFunc ℚ))
      (σ.1 0) • b σ) :
    ¬ IsQHolonomicOperator (CartanDatum.typeA 1) [0] A := by
  classical
  intro hol
  obtain ⟨f, hf, hrepr⟩ := (isQHolonomicOperator_iff_of_basis (w := [0]) b hb A).1 hol
  have hfeq : f = fun x => diagIndicator (mixedCoord x) := by
    funext x
    obtain ⟨σ, σ', rfl⟩ := pbwCoordinates_surjective (t := 1) x
    rw [← hrepr, hA, map_smul, Finsupp.smul_apply, b.repr_self, Finsupp.single_apply, smul_eq_mul,
      mixedCoord_pbwCoordinates]
    by_cases h : σ = σ'
    · subst h
      by_cases hex : ∃ k : ℕ, σ.1 0 = 2 ^ k
      · rw [if_pos rfl, mul_one, Set.indicator_of_mem
          (show σ.1 0 ∈ {N : ℕ | ∃ k : ℕ, N = 2 ^ k} from hex)]
        obtain ⟨k, hk⟩ := hex
        refine (if_pos ⟨⟨k, ?_⟩, rfl, rfl, rfl⟩).symm
        change ((σ.1 0 : ℕ) : ℤ) = 2 ^ k
        exact_mod_cast hk
      · rw [if_pos rfl, mul_one, Set.indicator_of_notMem
          (show σ.1 0 ∉ {N : ℕ | ∃ k : ℕ, N = 2 ^ k} from hex)]
        refine (if_neg ?_).symm
        rintro ⟨⟨e, he⟩, -⟩
        change ((σ.1 0 : ℕ) : ℤ) = 2 ^ e at he
        exact hex ⟨e, by exact_mod_cast he⟩
    · rw [if_neg h, mul_zero]
      refine (if_neg ?_).symm
      rintro ⟨-, h1, h2, h3⟩
      change ((σ'.1 0 : ℕ) : ℤ) = ((σ.1 0 : ℕ) : ℤ) at h1
      change ((σ'.2.2 0 : ℕ) : ℤ) = ((σ.2.2 0 : ℕ) : ℤ) at h2
      change σ'.2.1 0 = σ.2.1 0 at h3
      apply h
      refine Prod.ext (funext fun r => ?_)
        (Prod.ext (Finsupp.ext fun i => ?_) (funext fun r => ?_))
      · rw [Subsingleton.elim r 0]
        exact_mod_cast h1.symm
      · rw [Subsingleton.elim i 0]
        exact h3.symm
      · rw [Subsingleton.elim r 0]
        exact_mod_cast h2.symm
  rw [hfeq] at hf
  refine not_isQHolonomicMixed_diagIndicator (fun n hn => ?_) hf
  rw [← pow_two, ← pow_mul]
  exact IntegrableModule.mk0_X_pow_ne_one (2 * n) (by omega)

end Diagonal

end Uq

end QuantumGroup

end
