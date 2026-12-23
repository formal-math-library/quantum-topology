import Canon.Models.SingularCupReversal


universe u

noncomputable section

open CategoryTheory Opposite TopPair AlgebraicTopology Simplicial SingularExcision
  SingularCohomology

namespace SingularCup

namespace Prism

open Reversal

def dv (n j : ℕ) : Fin (n + 1) → Fin (n + 2) := fun k =>
  ⟨if (k : ℕ) < j then k else k + 1, by have := k.isLt; split <;> omega⟩

def pv (n i : ℕ) : Fin (n + 2) → Fin (n + 1) := fun k =>
  ⟨if (k : ℕ) ≤ i then min k n else n + i + 1 - k, by have := k.isLt; split <;> omega⟩

theorem negOnePow_eq {R : Type*} [Ring R] {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : R) ^ a = (-1) ^ b := by
  rw [neg_one_pow_eq_pow_mod_two, h, ← neg_one_pow_eq_pow_mod_two]

theorem sum_pattern {R : Type*} [CommRing R] (m : ℕ) (a b : ℕ → ℕ → R)
    (hA : ∀ i j, j ≤ i → i ≤ m → a (i + 1) j + b j i = 0)
    (hC : ∀ i j, i + 1 ≤ j → j ≤ m + 1 → a i j + b (m + i + 2 - j) i = 0)
    (hT : ∀ i, i ≤ m → a (i + 1) (i + 1) + a i (m + 2) = 0) :
    (∑ j ∈ Finset.range (m + 2), ∑ i ∈ Finset.range (m + 1), b j i) +
      ∑ i ∈ Finset.range (m + 2), ∑ j ∈ Finset.range (m + 3), a i j =
      a 0 0 + a (m + 1) (m + 2) := by
  have hsplit : ∀ i ∈ Finset.range (m + 2), ∑ j ∈ Finset.range (m + 3), a i j =
      ∑ j ∈ Finset.range i, a i j + (a i i + a i (m + 2)) +
        ∑ j ∈ Finset.Ico (i + 1) (m + 2), a i j := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [← Finset.sum_range_add_sum_Ico _ (show i ≤ m + 3 by omega),
      Finset.sum_eq_sum_Ico_succ_bot (show i < m + 3 by omega),
      Finset.sum_Ico_succ_top (show i + 1 ≤ m + 2 by omega)]
    ring
  have h1 : ∑ i ∈ Finset.range (m + 2), ∑ j ∈ Finset.range i, a i j =
      -∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (i + 1), b j i := by
    rw [Finset.sum_range_succ', Finset.range_zero, Finset.sum_empty, add_zero,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hi hj
    exact eq_neg_of_add_eq_zero_left (hA i j (by omega) (by omega))
  have h3 : ∑ i ∈ Finset.range (m + 2), ∑ j ∈ Finset.Ico (i + 1) (m + 2), a i j =
      -∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.Ico (i + 1) (m + 2), b j i := by
    rw [Finset.sum_range_succ, Finset.Ico_self, Finset.sum_empty, add_zero,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_neg_distrib]
    rw [Finset.mem_range] at hi
    refine Finset.sum_nbij' (fun j => m + i + 2 - j) (fun j => m + i + 2 - j) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Ico] at hj ⊢
      omega
    · intro j hj
      simp only [Finset.mem_Ico] at hj ⊢
      omega
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      omega
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      omega
    · intro j hj
      rw [Finset.mem_Ico] at hj
      exact eq_neg_of_add_eq_zero_left (hC i j (by omega) (by omega))
  have hB : ∑ j ∈ Finset.range (m + 2), ∑ i ∈ Finset.range (m + 1), b j i =
      ∑ i ∈ Finset.range (m + 1), (∑ j ∈ Finset.range (i + 1), b j i +
        ∑ j ∈ Finset.Ico (i + 1) (m + 2), b j i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [Finset.sum_range_add_sum_Ico _ (by omega)]
  have hT2 : ∑ i ∈ Finset.range (m + 2), (a i i + a i (m + 2)) =
      a 0 0 + a (m + 1) (m + 2) := by
    have h0 : ∑ i ∈ Finset.range (m + 1), (a (i + 1) (i + 1) + a i (m + 2)) = 0 :=
      Finset.sum_eq_zero fun i hi => hT i (by rw [Finset.mem_range] at hi; omega)
    rw [Finset.sum_add_distrib] at h0
    rw [Finset.sum_add_distrib, Finset.sum_range_succ' (fun i => a i i),
      Finset.sum_range_succ (fun i => a i (m + 2))]
    linear_combination h0
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h3, hB,
    hT2, Finset.sum_add_distrib]
  ring

theorem vert_A (m i j : ℕ) (hj : j ≤ i) (hi : i ≤ m) :
    pv (m + 1) (i + 1) ∘ dv (m + 1) j = dv m j ∘ pv m i := by
  funext k
  apply Fin.ext
  simp only [Function.comp_apply, pv, dv, Fin.val_mk]
  have := k.isLt
  split_ifs <;> omega

theorem vert_C (m i j : ℕ) (hij : i + 1 ≤ j) (hj : j ≤ m + 1) :
    pv (m + 1) i ∘ dv (m + 1) j = dv m (m + i + 2 - j) ∘ pv m i := by
  funext k
  apply Fin.ext
  simp only [Function.comp_apply, pv, dv, Fin.val_mk]
  have := k.isLt
  split_ifs <;> omega

theorem vert_T (m i : ℕ) :
    pv (m + 1) (i + 1) ∘ dv (m + 1) (i + 1) = pv (m + 1) i ∘ dv (m + 1) (m + 2) := by
  funext k
  apply Fin.ext
  simp only [Function.comp_apply, pv, dv, Fin.val_mk]
  have := k.isLt
  split_ifs <;> omega

theorem vert_rev (m : ℕ) : pv (m + 1) 0 ∘ dv (m + 1) 0 = Fin.rev := by
  funext k
  apply Fin.ext
  simp only [Function.comp_apply, pv, dv, Fin.val_mk, Fin.val_rev]
  have := k.isLt
  split_ifs <;> omega

theorem vert_id (m : ℕ) : pv (m + 1) (m + 1) ∘ dv (m + 1) (m + 2) = id := by
  funext k
  apply Fin.ext
  simp only [Function.comp_apply, pv, dv, Fin.val_mk, id]
  have := k.isLt
  split_ifs <;> omega

theorem prism {R : Type*} [CommRing R] (m : ℕ) (F : (Fin (m + 2) → Fin (m + 2)) → R) :
    (∑ j ∈ Finset.range (m + 2), ∑ i ∈ Finset.range (m + 1),
        (-1 : R) ^ (j + i) * eps R (m - i) * F (dv m j ∘ pv m i)) +
      ∑ i ∈ Finset.range (m + 2), ∑ j ∈ Finset.range (m + 3),
        (-1 : R) ^ (i + j) * eps R (m + 1 - i) * F (pv (m + 1) i ∘ dv (m + 1) j) =
      eps R (m + 1) * F Fin.rev - F id := by
  have hA : ∀ i j, j ≤ i → i ≤ m →
      (-1 : R) ^ (i + 1 + j) * eps R (m + 1 - (i + 1)) * F (pv (m + 1) (i + 1) ∘ dv (m + 1) j) +
        (-1) ^ (j + i) * eps R (m - i) * F (dv m j ∘ pv m i) = 0 := by
    intro i j hj hi
    rw [vert_A m i j hj hi, show m + 1 - (i + 1) = m - i by omega,
      show i + 1 + j = j + i + 1 by omega, pow_succ]
    ring
  have hC : ∀ i j, i + 1 ≤ j → j ≤ m + 1 →
      (-1 : R) ^ (i + j) * eps R (m + 1 - i) * F (pv (m + 1) i ∘ dv (m + 1) j) +
        (-1) ^ (m + i + 2 - j + i) * eps R (m - i) * F (dv m (m + i + 2 - j) ∘ pv m i) = 0 := by
    intro i j hij hj
    rw [vert_C m i j hij hj, show m + 1 - i = m - i + 1 by omega, eps_succ, ← mul_assoc,
      ← pow_add, negOnePow_eq (show (i + j + (m - i + 1)) % 2 = (m + i + 2 - j + i + 1) % 2 by
        omega), pow_succ]
    ring
  have hT : ∀ i, i ≤ m →
      (-1 : R) ^ (i + 1 + (i + 1)) * eps R (m + 1 - (i + 1)) *
          F (pv (m + 1) (i + 1) ∘ dv (m + 1) (i + 1)) +
        (-1) ^ (i + (m + 2)) * eps R (m + 1 - i) * F (pv (m + 1) i ∘ dv (m + 1) (m + 2)) = 0 := by
    intro i hi
    rw [vert_T m i, show m + 1 - (i + 1) = m - i by omega,
      show m + 1 - i = m - i + 1 by omega, eps_succ, ← mul_assoc ((-1 : R) ^ (i + (m + 2))),
      ← pow_add, negOnePow_eq (show (i + 1 + (i + 1)) % 2 = 0 % 2 by omega),
      negOnePow_eq (show (i + (m + 2) + (m - i + 1)) % 2 = 1 % 2 by omega)]
    ring
  have hE : (-1 : R) ^ (0 + 0) * eps R (m + 1 - 0) * F (pv (m + 1) 0 ∘ dv (m + 1) 0) +
      (-1) ^ (m + 1 + (m + 2)) * eps R (m + 1 - (m + 1)) *
        F (pv (m + 1) (m + 1) ∘ dv (m + 1) (m + 2)) = eps R (m + 1) * F Fin.rev - F id := by
    rw [vert_rev, vert_id, Nat.sub_self, Nat.sub_zero,
      negOnePow_eq (show (m + 1 + (m + 2)) % 2 = 1 % 2 by omega), eps_zero]
    ring
  exact (sum_pattern m
    (fun i j => (-1 : R) ^ (i + j) * eps R (m + 1 - i) * F (pv (m + 1) i ∘ dv (m + 1) j))
    (fun j i => (-1 : R) ^ (j + i) * eps R (m - i) * F (dv m j ∘ pv m i)) hA hC hT).trans hE

variable (R : Type u) [CommRing R]

theorem face_eq (X : TopCat.{u}) {n : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n + 1⦌)
    (i : Fin (n + 2)) :
    (TopCat.toSSet.obj X).map (SimplexCategory.δ i).op σ = act X σ (dv n i) := by
  conv_lhs => rw [← act_id X σ]
  rw [map_act]
  congr 1
  funext k
  apply Fin.ext
  show ((Fin.succAbove i k : Fin (n + 2)) : ℕ) = _
  simp only [dv, Fin.succAbove]
  split_ifs with h1 h2 h2 <;> simp [Fin.lt_def] at * <;> omega

theorem cob_apply (X : TopCat.{u}) (n : ℕ) (c : (TopCat.toSSet.obj X) _⦋n⦌ → R)
    (σ : (TopCat.toSSet.obj X) _⦋n + 1⦌) :
    singularCochainCoboundary R R X n c σ =
      (-1 : R) ^ n * ∑ j ∈ Finset.range (n + 2), (-1 : R) ^ j * c (act X σ (dv n j)) := by
  simp only [singularCochainCoboundary, LinearMap.smul_apply, LinearMap.sum_apply,
    Finset.sum_apply, Pi.smul_apply, LinearMap.funLeft_apply, zsmul_eq_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply]
  rw [← Fin.sum_univ_eq_sum_range (fun j => (-1 : R) ^ j * c (act X σ (dv n j)))]
  simp only [face_eq]

def hom (X : TopCat.{u}) (k : ℕ) (c : (TopCat.toSSet.obj X) _⦋k + 1⦌ → R) :
    (TopCat.toSSet.obj X) _⦋k⦌ → R := fun τ =>
  ∑ i ∈ Finset.range (k + 1), (-1 : R) ^ i * eps R (k - i) * c (act X τ (pv k i))

theorem hom_mem (X : TopCat.{u}) (A : Set X) (k : ℕ) (c : (TopCat.toSSet.obj X) _⦋k + 1⦌ → R)
    (hc : c ∈ relativeSingularCochains R R X {A} (k + 1)) :
    hom R X k c ∈ relativeSingularCochains R R X {A} k := by
  simp only [relativeSingularCochains, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.proj_apply, Set.mem_singleton_iff, exists_eq_left] at hc ⊢
  intro τ hτ
  simp only [hom]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hc _ ((range_act X τ _).trans hτ), mul_zero]

theorem cob_hom (X : TopCat.{u}) (m : ℕ) (c : (TopCat.toSSet.obj X) _⦋m + 1⦌ → R)
    (hc : singularCochainCoboundary R R X (m + 1) c = 0) :
    singularCochainCoboundary R R X m ((-1 : R) ^ m • hom R X m c) =
      revCochain R X (m + 1) c - c := by
  funext σ
  have hz : ∀ i ∈ Finset.range (m + 2), ∑ j ∈ Finset.range (m + 3),
      (-1 : R) ^ j * c (act X σ (pv (m + 1) i ∘ dv (m + 1) j)) = 0 := by
    intro i _
    have h := congrFun hc (act X σ (pv (m + 1) i))
    rw [cob_apply] at h
    simp only [act_act, Pi.zero_apply] at h
    exact ((isUnit_one.neg).pow _).mul_right_eq_zero.1 h
  have hA0 : ∑ i ∈ Finset.range (m + 2), ∑ j ∈ Finset.range (m + 3),
      (-1 : R) ^ (i + j) * eps R (m + 1 - i) * c (act X σ (pv (m + 1) i ∘ dv (m + 1) j)) =
      0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have h := congrArg (fun t => (-1 : R) ^ i * eps R (m + 1 - i) * t) (hz i hi)
    simp only [mul_zero, Finset.mul_sum] at h
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hP := prism m (fun g => c (act X σ g))
  rw [hA0, add_zero] at hP
  have hr : revCochain R X (m + 1) c σ - c σ =
      eps R (m + 1) * c (act X σ Fin.rev) - c (act X σ id) := by
    rw [act_id]
    rfl
  have hs : (-1 : R) ^ m * (-1) ^ m = 1 := by
    rw [← mul_pow]
    simp
  rw [Pi.sub_apply, hr, ← hP, cob_apply]
  simp only [Pi.smul_apply, smul_eq_mul, hom, act_act, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  linear_combination ((-1 : R) ^ (j + i) * eps R (m - i) * c (act X σ (dv m j ∘ pv m i))) * hs

end Prism

open Reversal

variable (R : Type u) [CommRing R]

theorem revCochain_sub_mem (X : TopCat.{u}) (A : Set X) (n : ℕ)
    (z : (TopCat.toSSet.obj X) _⦋n⦌ → R) (hz : z ∈ relativeSingularCocycles R R X {A} n) :
    revCochain R X n z - z ∈ relativeSingularCoboundaries R R X {A} n := by
  obtain ⟨hz1, hz2⟩ := Submodule.mem_inf.1 hz
  cases n with
  | zero =>
    have h0 : revCochain R X 0 z - z = 0 := by
      funext σ
      have hr : (Fin.rev : Fin (0 + 1) → Fin (0 + 1)) = id :=
        funext fun k => Subsingleton.elim (α := Fin 1) _ _
      simp only [Pi.sub_apply, Pi.zero_apply, revCochain, revSimplex_eq_act, hr, act_id,
        eps_zero, one_mul, sub_self]
    rw [h0]
    exact zero_mem _
  | succ m =>
    show _ ∈ (relativeSingularCochains R R X {A} m).map (singularCochainCoboundary R R X m)
    exact Submodule.mem_map.2 ⟨(-1 : R) ^ m • Prism.hom R X m z,
      Submodule.smul_mem _ _ (Prism.hom_mem R X A m z hz1), Prism.cob_hom R X m z hz2⟩

theorem cupRel_comm (X : TopCat.{u}) (A : Set X) (p q : ℕ)
    (x : relativeSingularCohomology R R X {A} p) (y : relativeSingularCohomology R R X {A} q) :
    cupRel R X A A p q x y =
      (-1 : R) ^ (p * q) • relCast R X A (Nat.add_comm q p) (cupRel R X A A q p y x) := by
  induction x using Submodule.Quotient.induction_on with | _ z => ?_
  induction y using Submodule.Quotient.induction_on with | _ w => ?_
  have hzw := cup_mem_cocycles R X A A p q z.1 z.2 w.1 w.2
  have hwz := cup_mem_cocycles R X A A q p w.1 w.2 z.1 z.2
  rw [cupRel_mk, cupRel_mk]
  have h1 := revCochain_mem R X A (p + q) _ hzw
  have h2 := revCochain_sub_mem R X A (p + q) _ hzw
  have hw1 := revCochain_mem R X A q w.1 w.2
  have hw2 := revCochain_sub_mem R X A q w.1 w.2
  have hz1 := revCochain_mem R X A p z.1 z.2
  have hz2 := revCochain_sub_mem R X A p z.1 z.2
  have hwz' := cup_mem_cocycles R X A A q p _ hw1 _ hz1
  have hc := revCochain_cup R X p q z.1 w.1
  have hS : swapCup R X p q (revCochain R X q w.1) (revCochain R X p z.1) =
      (-1 : R) ^ (p * q) • revCochain R X (p + q) (singularCupProduct X z.1 w.1) := by
    rw [hc, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
  have hSm : swapCup R X p q (revCochain R X q w.1) (revCochain R X p z.1) ∈
      relativeSingularCocycles R R X {A} (p + q) := by
    rw [hS]
    exact Submodule.smul_mem _ _ h1
  have hA := cup_mem_coboundaries_of_left R X A A q p _ hw2 _ hz1
  have hB := cup_mem_coboundaries_of_right R X A A q p _ w.2 _ hz2
  have hdiff : singularCupProduct X (revCochain R X q w.1) (revCochain R X p z.1) -
      singularCupProduct X w.1 z.1 =
      singularCupProduct X (revCochain R X q w.1 - w.1) (revCochain R X p z.1) +
        singularCupProduct X w.1 (revCochain R X p z.1 - z.1) := by
    funext σ
    simp only [singularCupProduct, Pi.sub_apply, Pi.add_apply]
    ring
  calc (Submodule.Quotient.mk ⟨singularCupProduct X z.1 w.1, hzw⟩ :
        relativeSingularCohomology R R X {A} (p + q))
      = Submodule.Quotient.mk ⟨revCochain R X (p + q) (singularCupProduct X z.1 w.1), h1⟩ :=
        (mk_eq_of_sub R X A _ ⟨_, h1⟩ ⟨_, hzw⟩ h2).symm
    _ = (-1 : R) ^ (p * q) • Submodule.Quotient.mk ⟨_, hSm⟩ := by
        rw [← Submodule.Quotient.mk_smul]
        congr 1
        exact Subtype.ext hc
    _ = (-1 : R) ^ (p * q) • relCast R X A (Nat.add_comm q p)
          (Submodule.Quotient.mk ⟨_, hwz'⟩) := by
        rw [relCast_mk R X A (Nat.add_comm q p) ⟨_, hwz'⟩ ⟨_, hSm⟩
          (fun σ => swapCup_eq R X p q _ _ σ)]
    _ = _ := by
        rw [mk_eq_of_sub R X A _ ⟨_, hwz'⟩ ⟨_, hwz⟩ (by rw [hdiff]; exact add_mem hA hB)]

theorem mulZ_comm (X : TopCat.{u}) {n m k : ℤ} (h : n + m = k) (h' : m + n = k)
    (x : (incl.op ⋙ SingularCohomology.cohomology R (ModuleCat.of R R) n).obj (op X))
    (y : (incl.op ⋙ SingularCohomology.cohomology R (ModuleCat.of R R) m).obj (op X)) :
    mulZ R X h x y = ((n * m).negOnePow : ℤ) • mulZ R X h' y x := by
  rcases n with a | a <;> rcases m with b | b
  · change castDeg R (incl.obj X) h ((pairEquiv R (incl.obj X) (a + b)).symm
        (cupRel R (incl.obj X).fst (Set.range (incl.obj X).map) (Set.range (incl.obj X).map) a b
          (pairEquiv R (incl.obj X) a x) (pairEquiv R (incl.obj X) b y))) =
      ((Int.ofNat a * Int.ofNat b).negOnePow : ℤ) • castDeg R (incl.obj X) h'
        ((pairEquiv R (incl.obj X) (b + a)).symm
          (cupRel R (incl.obj X).fst (Set.range (incl.obj X).map) (Set.range (incl.obj X).map)
            b a (pairEquiv R (incl.obj X) b y) (pairEquiv R (incl.obj X) a x)))
    rw [Reversal.castDeg_symm R (incl.obj X) (Nat.add_comm b a) h' h,
      cupRel_comm R, ← map_zsmul, ← map_zsmul, negOnePow_smul R a b]
  all_goals exact (smul_zero _).symm

end SingularCup
