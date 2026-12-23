import Canon.ClassicalLanglands.LieRinehartDeRham
import Mathlib.Algebra.BigOperators.Fin

/-!
# Exactness of the Chevalley–Eilenberg complex by an invariant pairing

Let `e i` be elements of a Lie–Rinehart ring `L` and `T i` linear operators on a module `N` with
flat connection, such that the pairing `∑ i, T i ⊗ e i` is invariant under `L`.  Contraction with
this pairing is a homotopy from zero to the operator `∑ i, T i ∘ e i`, which acts on the values of
forms only.  So the Chevalley–Eilenberg complex is exact if that operator is bijective on `N`.
Central elements and Casimir elements are of this kind.

## Main results

* `SatakeTheory.CoarseFunctor.Fibres.diff_contract_add`: the homotopy formula.
* `SatakeTheory.CoarseFunctor.Fibres.exists_diff_eq`: closed forms are exact.
-/

universe u v w

open ClassicalLanglands ClassicalLanglands.DeRhamForm

namespace SatakeTheory.CoarseFunctor.Fibres

variable {A : Type u} [CommRing A] {L : Type v} [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] {N : Type w} [AddCommGroup N] [Module A N] [LieRingModule L N]
  [IsFlatConnection A L N] {ι : Type*} [Fintype ι]

/-- The pairing `∑ i, T i ⊗ e i` of operators on the values with elements of `L` is invariant:
each `x` in `L` acts on the `T i` and on the `e i` by matrices which are minus the transposes of
one another. -/
def IsInvariantPairing (T : ι → N →ₗ[A] N) (e : ι → L) : Prop :=
  ∀ x : L, ∃ c : ι → ι → A, (∀ i n, ⁅x, T i n⁆ = T i ⁅x, n⁆ + ∑ j, c i j • T j n) ∧
    ∀ j, ⁅x, e j⁆ = -∑ i, c i j • e i

/-- The Lie derivative of a form whose values are moved by a linear operator. -/
theorem lieDeriv_compAlternatingMap {T S : N →ₗ[A] N} {x : L}
    (h : ∀ n, ⁅x, T n⁆ = T ⁅x, n⁆ + S n) : ∀ (p : ℕ) (θ : L [⋀^Fin p]→ₗ[A] N),
    lieDeriv p x (T.compAlternatingMap θ) =
      T.compAlternatingMap (lieDeriv p x θ) + S.compAlternatingMap θ
  | 0, θ => ext_zero (by
      simp only [lieDeriv_zero_apply, AlternatingMap.add_apply,
        LinearMap.compAlternatingMap_apply, h])
  | p + 1, θ => AlternatingMap.ext_curryLeft fun y => by
      simp only [curryLeft_lieDeriv, AlternatingMap.curryLeft_add, LinearMap.add_apply,
        AlternatingMap.curryLeft_compAlternatingMap, lieDeriv_compAlternatingMap h p]
      ext v
      simp only [AlternatingMap.sub_apply, AlternatingMap.add_apply,
        LinearMap.compAlternatingMap_apply, map_sub]
      abel

omit [LieRingModule L A] [LieRinehartRing A L] [LieRingModule L N] [IsFlatConnection A L N] in
theorem sum_form_apply {p : ℕ} (θ : ι → L [⋀^Fin p]→ₗ[A] N) (v : Fin p → L) :
    (∑ i, θ i) v = ∑ i, θ i v :=
  map_sum (AddMonoidHom.mk' (fun θ : L [⋀^Fin p]→ₗ[A] N => θ v) fun _ _ => rfl) _ _

/-- Contraction of forms with a pairing. -/
noncomputable def contract (T : ι → N →ₗ[A] N) (e : ι → L) (p : ℕ) :
    (L [⋀^Fin (p + 1)]→ₗ[A] N) →+ (L [⋀^Fin p]→ₗ[A] N) :=
  AddMonoidHom.mk' (fun θ => ∑ i, (T i).compAlternatingMap (θ.curryLeft (e i))) fun θ θ' => by
    simp only [AlternatingMap.curryLeft_add, LinearMap.add_apply,
      LinearMap.compAlternatingMap_add, Finset.sum_add_distrib]

omit [LieRingModule L A] [LieRinehartRing A L] [LieRingModule L N] [IsFlatConnection A L N] in
theorem contract_apply (T : ι → N →ₗ[A] N) (e : ι → L) (p : ℕ) (θ : L [⋀^Fin (p + 1)]→ₗ[A] N)
    (v : Fin p → L) : contract T e p θ v = ∑ i, T i (θ (Matrix.vecCons (e i) v)) :=
  sum_form_apply _ v

omit [LieRingModule L A] [LieRinehartRing A L] [LieRingModule L N] [IsFlatConnection A L N] in
theorem curryLeft_contract (T : ι → N →ₗ[A] N) (e : ι → L) (p : ℕ)
    (θ : L [⋀^Fin (p + 2)]→ₗ[A] N) (x : L) :
    (contract T e (p + 1) θ).curryLeft x = -contract T e p (θ.curryLeft x) := by
  ext v
  rw [AlternatingMap.curryLeft_apply_apply, contract_apply, AlternatingMap.neg_apply,
    contract_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_neg]
  congr 1
  have := θ.curryLeft_same (x + e i)
  simp only [map_add, AlternatingMap.curryLeft_add, LinearMap.add_apply,
    AlternatingMap.curryLeft_same, zero_add, add_zero] at this
  exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using DFunLike.congr_fun this v)

/-- Contraction with an invariant pairing commutes with Lie derivatives. -/
theorem lieDeriv_contract {T : ι → N →ₗ[A] N} {e : ι → L} (h : IsInvariantPairing T e) (p : ℕ)
    (x : L) (θ : L [⋀^Fin (p + 1)]→ₗ[A] N) :
    lieDeriv p x (contract T e p θ) = contract T e p (lieDeriv (p + 1) x θ) := by
  obtain ⟨c, hT, he⟩ := h x
  have hT' : ∀ i n, ⁅x, T i n⁆ = T i ⁅x, n⁆ + (∑ j, c i j • T j) n := fun i n => by
    simp [hT, LinearMap.sum_apply]
  simp only [contract, AddMonoidHom.mk'_apply, map_sum, lieDeriv_compAlternatingMap (hT' _),
    curryLeft_lieDeriv, he]
  ext v
  simp only [sum_form_apply, AlternatingMap.add_apply, LinearMap.compAlternatingMap_apply,
    map_add, Finset.sum_add_distrib, map_neg, sub_neg_eq_add, map_sum,
    map_smul, LinearMap.sum_apply, LinearMap.smul_apply, AlternatingMap.smul_apply]
  rw [Finset.sum_comm]

/-- **The homotopy formula in degree zero.** -/
theorem contract_diff_zero {T : ι → N →ₗ[A] N} {e : ι → L} {Ω : N →ₗ[A] N}
    (hΩ : ∀ n, Ω n = ∑ i, T i ⁅e i, n⁆) (θ : L [⋀^Fin 0]→ₗ[A] N) :
    contract T e 0 (diff 0 θ) = Ω.compAlternatingMap θ := by
  refine ext_zero ?_
  simp only [contract, AddMonoidHom.mk'_apply, curryLeft_diff_zero, sum_form_apply,
    LinearMap.compAlternatingMap_apply, lieDeriv_zero_apply, hΩ]

/-- **The homotopy formula.** Contraction with an invariant pairing is a homotopy from zero to the
operator `Ω = ∑ i, T i ∘ e i` on the values. -/
theorem diff_contract_add {T : ι → N →ₗ[A] N} {e : ι → L} (h : IsInvariantPairing T e)
    {Ω : N →ₗ[A] N} (hΩ : ∀ n, Ω n = ∑ i, T i ⁅e i, n⁆) : ∀ (p : ℕ) (θ : L [⋀^Fin (p + 1)]→ₗ[A] N),
    diff p (contract T e p θ) + contract T e (p + 1) (diff (p + 1) θ) = Ω.compAlternatingMap θ
  | 0, θ => AlternatingMap.ext_curryLeft fun x => by
      rw [AlternatingMap.curryLeft_add, LinearMap.add_apply, curryLeft_diff_zero,
        lieDeriv_contract h, curryLeft_contract, curryLeft_diff, map_sub, neg_sub,
        add_sub_cancel, contract_diff_zero hΩ, AlternatingMap.curryLeft_compAlternatingMap]
  | p + 1, θ => AlternatingMap.ext_curryLeft fun x => by
      rw [AlternatingMap.curryLeft_add, LinearMap.add_apply, curryLeft_diff,
        lieDeriv_contract h, curryLeft_contract, curryLeft_contract, curryLeft_diff, map_sub,
        map_neg, AlternatingMap.curryLeft_compAlternatingMap, ← diff_contract_add h hΩ p]
      abel

/-- **Closed forms are exact** if the operator of an invariant pairing is bijective on the
values. -/
theorem exists_diff_eq {T : ι → N →ₗ[A] N} {e : ι → L} (h : IsInvariantPairing T e)
    {Ω : N →ₗ[A] N} (hΩ : ∀ n, Ω n = ∑ i, T i ⁅e i, n⁆) (hb : Function.Bijective Ω) {p : ℕ}
    {θ : L [⋀^Fin (p + 1)]→ₗ[A] N} (hd : diff (p + 1) θ = 0) : ∃ θ', diff p θ' = θ := by
  obtain ⟨η, rfl⟩ : ∃ η : L [⋀^Fin (p + 1)]→ₗ[A] N, Ω.compAlternatingMap η = θ :=
    ⟨(LinearEquiv.ofBijective Ω hb).symm.toLinearMap.compAlternatingMap θ,
      AlternatingMap.ext fun v => (LinearEquiv.ofBijective Ω hb).apply_symm_apply (θ v)⟩
  have hη : diff (p + 1) η = 0 := by
    have h₁ := congrArg (diff (p + 1)) (diff_contract_add h hΩ p η)
    have h₂ := diff_contract_add h hΩ (p + 1) (diff (p + 1) η)
    rw [map_add, diff_diff, zero_add, hd] at h₁
    rw [h₁, diff_diff, map_zero, add_zero] at h₂
    exact AlternatingMap.ext fun v =>
      hb.1 ((DFunLike.congr_fun h₂ v).symm.trans (map_zero Ω).symm)
  exact ⟨contract T e p η, by rw [← diff_contract_add h hΩ p η, hη, map_zero, add_zero]⟩

/-- **Closed forms of degree zero vanish** if the operator of a pairing is injective on the
values. -/
theorem eq_zero_of_diff_eq_zero {T : ι → N →ₗ[A] N} {e : ι → L} {Ω : N →ₗ[A] N}
    (hΩ : ∀ n, Ω n = ∑ i, T i ⁅e i, n⁆) (hi : Function.Injective Ω) {θ : L [⋀^Fin 0]→ₗ[A] N}
    (hd : diff 0 θ = 0) : θ = 0 := by
  have h := contract_diff_zero hΩ θ
  rw [hd, map_zero] at h
  exact AlternatingMap.ext fun v => hi ((DFunLike.congr_fun h v).symm.trans (map_zero Ω).symm)

omit [LieRingModule L A] [LieRinehartRing A L] [IsFlatConnection A L N] in
/-- An element which commutes with `L`, together with the identity of the values, is an invariant
pairing. -/
theorem isInvariantPairing_of_forall_lie_eq_zero {z : L} (hz : ∀ x : L, ⁅x, z⁆ = 0) :
    IsInvariantPairing (N := N) (fun _ : Unit => LinearMap.id (R := A)) fun _ => z :=
  fun x => ⟨0, fun _ n => by simp, fun _ => by simp [hz]⟩

end SatakeTheory.CoarseFunctor.Fibres
