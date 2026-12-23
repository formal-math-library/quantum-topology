import Canon.Other.Proofs.Lemmas.FiniteType.Series.Free

/-!
# Group-like series at central shifts of their arguments

The value of a group-like series at a sum of two commuting families of arguments is the
convolution of its values at each. Without linear terms it has no term of positive degree at
commuting arguments, so it does not notice a shift of its arguments by central ones.

## Main results

* `Canon.FreeSeries.IsGroupLike.lift_component_eq_zero`
* `Canon.FreeSeries.IsGroupLike.lift_component_add`
-/

noncomputable section

namespace Canon.FreeSeries

open GradedCompletion
open scoped TensorProduct

variable {R : Type*} [CommRing R] {X : Type*} {A : Type*} [Ring A] [Algebra R A]

/-- What commutes with the value of each variable commutes with the value of every element of the
free algebra. -/
theorem commute_lift_of_forall {a : X → A} {y : A} (h : ∀ x, Commute (a x) y)
    (p : FreeAlgebra R X) : Commute (FreeAlgebra.lift R a p) y := by
  induction p using FreeAlgebra.induction with
  | grade0 r => simpa using Algebra.commute_algebraMap_left r y
  | grade1 x => simpa using h x
  | mul p q hp hq => simpa using hp.mul_left hq
  | add p q hp hq => simpa using hp.add_left hq

/-- Elements of the free algebra at two families that commute with each other commute. -/
theorem commute_lift_lift {a b : X → A} (h : ∀ x y, Commute (a x) (b y))
    (p q : FreeAlgebra R X) :
    Commute (FreeAlgebra.lift R a p) (FreeAlgebra.lift R b q) :=
  commute_lift_of_forall (fun x => (commute_lift_of_forall (fun y => (h x y).symm) q).symm) p

/-- A group-like series at the sum of two families that commute with each other is the
convolution of its values at the two. -/
theorem IsGroupLike.lift_component_sum {Φ : FreeSeries R X} (hΦ : IsGroupLike Φ) {a b : X → A}
    (h : ∀ x y, Commute (a x) (b y)) (n : ℕ) :
    FreeAlgebra.lift R (fun x => a x + b x) (component n Φ) =
      ∑ p ∈ Finset.antidiagonal n,
        FreeAlgebra.lift R a (component p.1 Φ) * FreeAlgebra.lift R b (component p.2 Φ) := by
  let ψ : FreeAlgebra R X ⊗[R] FreeAlgebra R X →ₐ[R] A :=
    Algebra.TensorProduct.lift (FreeAlgebra.lift R a) (FreeAlgebra.lift R b)
      fun p q => commute_lift_lift h p q
  have hψ : ψ.comp freeCoproduct = FreeAlgebra.lift R fun x => a x + b x :=
    FreeAlgebra.hom_ext (funext fun x => by simp [ψ, freeCoproduct])
  rw [← hψ, AlgHom.comp_apply, hΦ.2, map_sum]
  simp [ψ]

variable [Algebra ℚ R]

/-- At commuting arguments a group-like series without linear terms has no term of positive
degree. -/
theorem IsGroupLike.lift_component_eq_zero [Fintype X] {Φ : FreeSeries R X} (hΦ : IsGroupLike Φ)
    (h1 : ∀ x, coeff [x] Φ = 0) {c : X → A} (hc : ∀ x y, Commute (c x) (c y)) :
    ∀ {n : ℕ}, n ≠ 0 → FreeAlgebra.lift R c (component n Φ) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    obtain rfl | h2 : n = 1 ∨ 2 ≤ n := by omega
    · rw [component_eq_sum, map_sum]
      refine Finset.sum_eq_zero fun f _ => ?_
      rw [show List.ofFn f = [f 0] by simp, h1, zero_smul, map_zero]
    set y := FreeAlgebra.lift R c (component n Φ) with hy
    have hdouble : FreeAlgebra.lift R (fun x => c x + c x) (component n Φ) = (2 : R) ^ n • y := by
      rw [hy, component_eq_sum, map_sum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [map_smul, map_smul, smul_comm]
      congr 1
      simp only [wordProd, map_list_prod, List.map_map, Function.comp_def,
        FreeAlgebra.lift_ι_apply, ← two_smul R]
      have key : ∀ l : List X, (l.map fun x => (2 : R) • c x).prod =
          (2 : R) ^ l.length • (l.map c).prod := fun l => by
        induction l with
        | nil => simp
        | cons x l ih => simp [ih, pow_succ, smul_smul]
      simpa using key (List.ofFn f)
    have hsum := hΦ.lift_component_sum hc n
    rw [hdouble, Finset.sum_eq_add ((0 : ℕ), n) (n, 0) (fun e => hn (congrArg Prod.snd e))]
      at hsum
    · rw [hΦ.1, map_one, one_mul, mul_one, ← two_smul R] at hsum
      have hu : IsUnit ((2 : R) ^ n - 2) := by
        have hq : ((2 : ℚ) ^ n - 2) ≠ 0 := by
          have : (4 : ℚ) ≤ 2 ^ n := by
            calc (4 : ℚ) = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) h2
          linarith
        simpa [map_ofNat] using (isUnit_iff_ne_zero.2 hq).map (algebraMap ℚ R)
      exact hu.smul_eq_zero.1 (by rw [sub_smul, hsum, sub_self])
    · intro p hp hne
      rw [Finset.mem_antidiagonal] at hp
      have h01 : p.1 ≠ 0 := fun e => hne.1 (Prod.ext e (by simpa [e] using hp))
      have h02 : p.2 ≠ 0 := fun e => hne.2 (Prod.ext (by simpa [e] using hp) e)
      rw [ih p.1 (by omega) h01, zero_mul]
    · simp
    · simp

/-- A group-like series without linear terms does not change when its arguments are shifted by
elements that commute with them and with each other. -/
theorem IsGroupLike.lift_component_add [Fintype X] {Φ : FreeSeries R X} (hΦ : IsGroupLike Φ)
    (h1 : ∀ x, coeff [x] Φ = 0) {a c : X → A} (hac : ∀ x y, Commute (a x) (c y))
    (hc : ∀ x y, Commute (c x) (c y)) (n : ℕ) :
    FreeAlgebra.lift R (fun x => a x + c x) (component n Φ) =
      FreeAlgebra.lift R a (component n Φ) := by
  rw [hΦ.lift_component_sum hac, Finset.sum_eq_single (n, 0)]
  · simp [hΦ.1]
  · intro p hp hne
    have h02 : p.2 ≠ 0 := fun e =>
      hne (Prod.ext (by simpa [e] using Finset.mem_antidiagonal.1 hp) e)
    rw [hΦ.lift_component_eq_zero h1 hc h02, mul_zero]
  · simp

end Canon.FreeSeries

end
