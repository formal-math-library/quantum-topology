import Canon.Comodule.Monoidal
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# The antisymmetriser of a power of a comodule

An endomorphism of `V ⊗ V` that exchanges the factors and changes the sign makes the sum of all
permutations of the factors of a power of `V` the antisymmetriser, which is zero on powers larger
than the dimension.  So no element is fixed by all permutations there.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Lemma 5.3.6; Deligne and Milne, *Tannakian categories*, Section 1.

## Main definitions

* `SatakeTheory.Powers.power V n`: the `n + 1`-st power of a comodule.
* `SatakeTheory.Powers.sumPermutations c n`: the sum of the permutations of its factors.

## Main results

* `SatakeTheory.Powers.sumPermutations_eq_zero`: it is zero on large powers.
* `SatakeTheory.Powers.eq_zero_of_fixed`: no element is fixed by all permutations.
-/

open scoped TensorProduct
open CategoryTheory MonoidalCategory FDComod

universe u v

noncomputable section

namespace SatakeTheory.Powers

variable {k : Type u} {A : Type v} [Field k] [Semiring A] [Bialgebra k A] (V : FDComod k A)

/-- The powers of a comodule, from the first one on, bracketed from the left. -/
def power : ℕ → FDComod k A
  | 0 => V
  | n + 1 => power n ⊗ V

variable {V} (c : V ⊗ V ⟶ V ⊗ V)

/-- An endomorphism of the last two factors of a power. -/
def onLastFactors : ∀ n, power V (n + 1) ⟶ power V (n + 1)
  | 0 => c
  | n + 1 => (α_ (power V n) V V).hom ≫ power V n ◁ c ≫ (α_ (power V n) V V).inv

/-- The sum of the maps that bring one factor of a power to the last place. -/
def sumLast : ∀ n, power V (n + 1) ⟶ power V (n + 1)
  | 0 => 𝟙 _ + onLastFactors c 0
  | n + 1 => 𝟙 _ + sumLast n ▷ V ≫ onLastFactors c (n + 1)

/-- The sum of the permutations of the factors of a power. -/
def sumPermutations : ∀ n, power V n ⟶ power V n
  | 0 => 𝟙 _
  | n + 1 => sumLast c n ≫ sumPermutations n ▷ V

variable (V) in
/-- The tensor product of a family of vectors. -/
def pureTensor : ∀ n, (Fin (n + 1) → V) → power V n
  | 0, v => v 0
  | n + 1, v => (pureTensor n (Fin.init v) ⊗ₜ[k] v (Fin.last _) : power V n ⊗[k] V)

theorem pureTensor_succ (n : ℕ) (v : Fin (n + 2) → V) : pureTensor V (n + 1) v =
    (pureTensor V n (Fin.init v) ⊗ₜ[k] v (Fin.last _) : power V n ⊗[k] V) := rfl

/-- Maps out of a power are determined by their values at tensor products of vectors. -/
theorem power_hom_ext (n : ℕ) {W : Type u} [AddCommGroup W] [Module k W]
    {f g : power V n →ₗ[k] W} (h : ∀ v, f (pureTensor V n v) = g (pureTensor V n v)) : f = g := by
  induction n generalizing W with
  | zero => exact LinearMap.ext fun x => h fun _ => x
  | succ n ih =>
    refine TensorProduct.ext (M := power V n) (N := V) ?_
    refine ih fun v => LinearMap.ext fun w => ?_
    have := h (Fin.snoc (α := fun _ => V) v w)
    rw [pureTensor_succ, Fin.init_snoc, Fin.snoc_last] at this
    exact this

/-- An exchange of the last two factors with a sign, at a sum of tensor products. -/
theorem map_sum_tmul {M N : Type u} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    {E : (M ⊗[k] N) ⊗[k] N →ₗ[k] (M ⊗[k] N) ⊗[k] N}
    (hE : ∀ x v w, E ((x ⊗ₜ[k] v) ⊗ₜ[k] w) = -((x ⊗ₜ[k] w) ⊗ₜ[k] v)) {ι : Type*} (s : Finset ι)
    (a : ι → k) (x : ι → M) (v : ι → N) (w : N) :
    E ((∑ i ∈ s, a i • (x i ⊗ₜ[k] v i)) ⊗ₜ[k] w) =
      ∑ i ∈ s, (-a i) • ((x i ⊗ₜ[k] w) ⊗ₜ[k] v i) := by
  rw [TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← TensorProduct.smul_tmul', map_smul, hE, smul_neg]
  exact (neg_smul _ _).symm

/-- The alternating map to a tensor product with one more factor. -/
def alternatingTmul {M N : Type u} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    {n : ℕ} (a : N [⋀^Fin n]→ₗ[k] M) : N [⋀^Fin (n + 1)]→ₗ[k] M ⊗[k] N :=
  AlternatingMap.alternatizeUncurryFin
    { toFun w := ((TensorProduct.mk k M N).flip w).compAlternatingMap a
      map_add' _ _ := AlternatingMap.ext fun _ => TensorProduct.tmul_add _ _ _
      map_smul' _ _ := AlternatingMap.ext fun _ => TensorProduct.tmul_smul _ _ _ }

variable (hc : ∀ v w : V, Hom.toLinearMap (M := V ⊗ V) (N := V ⊗ V) c (v ⊗ₜ[k] w) = -(w ⊗ₜ[k] v))
include hc

/-- An exchange with a sign exchanges the last two factors of a power with this sign. -/
theorem toLinearMap_onLastFactors (n : ℕ) (x : power V n) (v w : V) :
    Hom.toLinearMap (onLastFactors c (n + 1)) ((x ⊗ₜ[k] v : power V n ⊗[k] V) ⊗ₜ[k] w :
      (power V n ⊗[k] V) ⊗[k] V) = -((x ⊗ₜ[k] w : power V n ⊗[k] V) ⊗ₜ[k] v :
      (power V n ⊗[k] V) ⊗[k] V) := by
  refine (congrArg (fun t => (TensorProduct.assoc k (power V n) V V).symm (x ⊗ₜ[k] t))
    (hc v w)).trans ?_
  rw [TensorProduct.tmul_neg, map_neg]
  rfl

/-- The sum of the maps that bring one factor to the last place, at tensor products of vectors. -/
theorem toLinearMap_sumLast (n : ℕ) (v : Fin (n + 2) → V) :
    (Hom.toLinearMap (sumLast c n) (pureTensor V (n + 1) v) : power V n ⊗[k] V) =
      ∑ j : Fin (n + 2), (-1 : k) ^ (n + 1 + (j : ℕ)) •
        (pureTensor V n (j.removeNth v) ⊗ₜ[k] v j : power V n ⊗[k] V) := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_two]
    refine (congrArg (fun t => v 0 ⊗ₜ[k] v 1 + t) (hc (v 0) (v 1))).trans ?_
    rw [add_comm]
    refine congrArg₂ _ ?_ ?_
    · exact (neg_one_smul k _).symm.trans (by simp; rfl)
    · exact (one_smul k _).symm.trans (by simp; rfl)
  | succ n ih =>
    have key := (congrArg (fun t : power V n ⊗[k] V => (pureTensor V (n + 2) v +
      Hom.toLinearMap (onLastFactors c (n + 1)) (t ⊗ₜ[k] v (Fin.last _) :
        (power V n ⊗[k] V) ⊗[k] V) : (power V n ⊗[k] V) ⊗[k] V)) (ih (Fin.init v))).trans
      (congrArg (pureTensor V (n + 2) v + ·)
        (map_sum_tmul (toLinearMap_onLastFactors c hc n) _ _ _ _ _))
    refine key.trans (Eq.trans (add_comm _ _) (Eq.trans ?_ (Fin.sum_univ_castSucc _).symm))
    refine congrArg₂ _ (Finset.sum_congr rfl fun j _ => ?_) ?_
    · refine congrArg₂ _ ?_ ?_
      · simp [pow_succ, pow_add]
      · have e₁ : Fin.init (j.castSucc.removeNth v) = j.removeNth (Fin.init v) :=
          funext fun i => congrArg v Fin.castSucc_succAbove_castSucc
        have e₂ : j.castSucc.removeNth v (Fin.last _) = v (Fin.last _) :=
          congrArg v (Fin.succAbove_ne_last_last (Fin.castSucc_ne_last j))
        rw [pureTensor_succ, e₁, e₂]
        rfl
    · refine (one_smul k _).symm.trans (congrArg₂ _ ?_ ?_)
      · simp [← two_mul, pow_mul]
      · rw [Fin.removeNth_last]
        rfl

/-- **The sum of the permutations is alternating.** -/
theorem exists_sumPermutations_eq (n : ℕ) : ∃ a : V [⋀^Fin (n + 1)]→ₗ[k] power V n,
    ∀ v, Hom.toLinearMap (sumPermutations c n) (pureTensor V n v) = a v := by
  induction n with
  | zero => exact ⟨(AlternatingMap.ofSubsingleton k V V (0 : Fin 1) LinearMap.id :), fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨((-1 : k) ^ (n + 1) • alternatingTmul a : V [⋀^Fin (n + 2)]→ₗ[k] power V n ⊗[k] V),
      fun v => ?_⟩
    refine (congrArg (fun t : power V n ⊗[k] V =>
      (Hom.toLinearMap (sumPermutations c n)).rTensor V t) (toLinearMap_sumLast c hc n v)).trans ?_
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) ((congrArg (((-1 : k) ^ (n + 1)) • ·)
      (AlternatingMap.alternatizeUncurryFin_apply _ v)).trans Finset.smul_sum).symm
    rw [map_smul, LinearMap.rTensor_tmul, ha, pow_add, mul_smul]
    refine congrArg _ ?_
    obtain h | h := neg_one_pow_eq_or ℤ (j : ℕ)
    · have h' : (-1 : k) ^ (j : ℕ) = 1 := by exact_mod_cast congrArg (Int.cast (R := k)) h
      rw [h, h', one_smul, one_smul]
      rfl
    · have h' : (-1 : k) ^ (j : ℕ) = -1 := by exact_mod_cast congrArg (Int.cast (R := k)) h
      rw [h, h', neg_one_smul, neg_one_smul]
      rfl

/-- **The sum of the permutations is zero on large powers.** -/
theorem sumPermutations_eq_zero {n : ℕ} (hn : Module.finrank k V ≤ n) :
    sumPermutations c n = 0 := by
  obtain ⟨a, ha⟩ := exists_sumPermutations_eq c hc n
  refine hom_ext (power_hom_ext n fun v => (ha v).trans ?_)
  refine a.map_linearDependent v fun h => ?_
  have := h.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  omega

/-- **No element is fixed by all permutations of a large power**: let classes of endomorphisms of
the powers be closed under composition and tensor products with `V` and contain the exchanges of
the last two factors.  An additive map with one value on the class of a large power is zero
there. -/
theorem eq_zero_of_fixed {S : ∀ n, (power V n ⟶ power V n) → Prop} (hid : ∀ n, S n (𝟙 _))
    (hcomp : ∀ {n f g}, S n f → S n g → S n (f ≫ g))
    (htensor : ∀ {n f}, S n f → S (n + 1) (f ▷ V)) (hlast : ∀ n, S (n + 1) (onLastFactors c n))
    {n : ℕ} (hn : Module.finrank k V ≤ n) {M : Type*} [AddCommGroup M] [IsAddTorsionFree M]
    (ψ : (power V n ⟶ power V n) →+ M) {y : M} (hψ : ∀ f, S n f → ψ f = y) : y = 0 := by
  let R (n : ℕ) : AddSubmonoid ((power V n ⟶ power V n) × ℕ) :=
    AddSubmonoid.closure {x | S n x.1 ∧ x.2 = 1}
  have hR {n f} (h : S n f) : (f, 1) ∈ R n := AddSubmonoid.subset_closure ⟨h, rfl⟩
  have hRc {n x y} (hx : x ∈ R n) (hy : y ∈ R n) : (x.1 ≫ y.1, x.2 * y.2) ∈ R n := by
    induction hx, hy using AddSubmonoid.closure_induction₂ with
    | mem x y hx hy =>
      rw [hx.2, hy.2]
      exact hR (hcomp hx.1 hy.1)
    | zero_left x hx =>
      rw [Prod.fst_zero, Prod.snd_zero, Limits.zero_comp, zero_mul]
      exact zero_mem (R n)
    | zero_right x hx =>
      rw [Prod.fst_zero, Prod.snd_zero, Limits.comp_zero, mul_zero]
      exact zero_mem (R n)
    | add_left x y z hx hy hz h h' => simpa [add_mul] using add_mem h h'
    | add_right x y z hx hy hz h h' => simpa [mul_add] using add_mem h h'
  have hRt {n x} (hx : x ∈ R n) : (x.1 ▷ V, x.2) ∈ R (n + 1) := by
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      rw [hx.2]
      exact hR (htensor hx.1)
    | zero =>
      rw [Prod.fst_zero, MonoidalPreadditive.zero_whiskerRight]
      exact zero_mem (R (n + 1))
    | add x y hx hy h h' =>
      rw [Prod.fst_add, MonoidalPreadditive.add_whiskerRight]
      exact add_mem h h'
  have h₁ : ∀ n, (sumLast c n, n + 2) ∈ R (n + 1) := fun n => by
    induction n with
    | zero => exact add_mem (hR (hid _)) (hR (hlast 0))
    | succ n ih =>
      have := add_mem (hR (hid _)) (hRc (hRt ih) (hR (hlast (n + 1))))
      rwa [Prod.mk_add_mk, mul_one, add_comm 1] at this
  have h₂ : ∀ n, (sumPermutations c n, (n + 1).factorial) ∈ R n := fun n => by
    induction n with
    | zero => exact hR (hid _)
    | succ n ih => exact hRc (h₁ n) (hRt ih)
  have h₃ : ∀ x ∈ R n, ψ x.1 = x.2 • y := fun x hx => by
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx => rw [hx.2, one_smul, hψ _ hx.1]
    | zero => simp
    | add x y hx hy h h' => simp [add_smul, h, h']
  have h₄ := h₃ _ (h₂ n)
  rw [sumPermutations_eq_zero c hc hn, map_zero] at h₄
  exact (smul_eq_zero.1 h₄.symm).resolve_left (Nat.factorial_ne_zero _)

end SatakeTheory.Powers
