import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Set series

Functions on the finite subsets of a type `κ` with the product
`(F * G) C = ∑ S ⊆ C, F S * G (C \ S)`: the power series in commuting variables `ε c` of
square zero, the function `F` standing for `∑ C, F C * ∏ c ∈ C, ε c`. A power series in one
variable `X` gives a set series by putting `X = ∑ c, ε c`; the coefficient of a set `C` is
then `C.card !` times the coefficient of `X ^ C.card`.
-/

open Finset

/-- Set series over `κ` with coefficients in `A`: functions on the finite subsets of `κ`. -/
def SetSeries (κ A : Type*) : Type _ :=
  Finset κ → A

namespace SetSeries

variable {κ A : Type*} [DecidableEq κ] [CommRing A]

/-- Set series are added coefficient by coefficient. -/
instance : AddCommGroup (SetSeries κ A) :=
  inferInstanceAs (AddCommGroup (Finset κ → A))

/-- Set series are multiplied by scalars coefficient by coefficient. -/
instance : Module A (SetSeries κ A) :=
  inferInstanceAs (Module A (Finset κ → A))

/-- The product of set series: a set is split into two parts in all ways. -/
instance : Mul (SetSeries κ A) :=
  ⟨fun F G C => ∑ S ∈ C.powerset, F S * G (C \ S)⟩

/-- The set series `1`: the empty set has the coefficient `1`, all other sets have `0`. -/
instance : One (SetSeries κ A) :=
  ⟨fun C => if C = ∅ then 1 else 0⟩

/-- The coefficients of a product of set series. -/
theorem mul_apply (F G : SetSeries κ A) (C : Finset κ) :
    (F * G) C = ∑ S ∈ C.powerset, F S * G (C \ S) :=
  rfl

/-- The coefficients of the set series `1`. -/
theorem one_apply (C : Finset κ) : (1 : SetSeries κ A) C = if C = ∅ then 1 else 0 :=
  rfl

omit [DecidableEq κ] in
/-- The coefficients of a sum of two set series. -/
theorem add_apply (F G : SetSeries κ A) (C : Finset κ) : (F + G) C = F C + G C :=
  rfl

omit [DecidableEq κ] in
/-- The coefficients of the set series `0`. -/
theorem zero_apply (C : Finset κ) : (0 : SetSeries κ A) C = 0 :=
  rfl

omit [DecidableEq κ] in
/-- The coefficients of the negative of a set series. -/
theorem neg_apply (F : SetSeries κ A) (C : Finset κ) : (-F) C = -F C :=
  rfl

omit [DecidableEq κ] in
/-- The coefficients of a difference of set series. -/
theorem sub_apply (F G : SetSeries κ A) (C : Finset κ) : (F - G) C = F C - G C :=
  rfl

omit [DecidableEq κ] in
/-- The coefficients of a scalar multiple of a set series. -/
theorem smul_apply (a : A) (F : SetSeries κ A) (C : Finset κ) : (a • F) C = a * F C :=
  rfl

omit [DecidableEq κ] in
/-- The coefficients of a finite sum of set series. -/
theorem sum_apply {ι : Type*} (s : Finset ι) (F : ι → SetSeries κ A) (C : Finset κ) :
    (∑ i ∈ s, F i) C = ∑ i ∈ s, F i C :=
  Finset.sum_apply C s F

omit [DecidableEq κ] [CommRing A] in
/-- Set series are equal when their coefficients are. -/
theorem ext {F G : SetSeries κ A} (h : ∀ C, F C = G C) : F = G :=
  funext h

/-- The product of set series is associative: a set is split into three parts. -/
protected theorem mul_assoc (F G H : SetSeries κ A) : F * G * H = F * (G * H) := by
  refine ext fun C => ?_
  simp only [mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨x.2, x.1 \ x.2⟩) (fun x _ => ⟨x.1 ∪ x.2, x.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S, T⟩ h
    simp only [mem_sigma, mem_powerset] at h ⊢
    exact ⟨h.2.trans h.1, sdiff_subset_sdiff h.1 subset_rfl⟩
  · rintro ⟨T, U⟩ h
    simp only [mem_sigma, mem_powerset] at h ⊢
    exact ⟨union_subset h.1 (h.2.trans sdiff_subset), subset_union_left⟩
  · rintro ⟨S, T⟩ h
    simp only [mem_sigma, mem_powerset] at h
    simp only [union_sdiff_of_subset h.2]
  · rintro ⟨T, U⟩ h
    simp only [mem_sigma, mem_powerset] at h
    have hd : Disjoint T U := (disjoint_sdiff_self_right.mono_right h.2)
    simp only [union_sdiff_cancel_left hd]
  · rintro ⟨S, T⟩ h
    simp only [mem_sigma, mem_powerset] at h
    simp only [sdiff_sdiff_sdiff_cancel_right (show T ≤ S from h.2), mul_assoc]

/-- The product of set series is commutative: the two parts of a set are exchanged. -/
protected theorem mul_comm (F G : SetSeries κ A) : F * G = G * F := by
  refine ext fun C => ?_
  rw [mul_apply, mul_apply]
  refine Finset.sum_bij' (fun S _ => C \ S) (fun S _ => C \ S) ?_ ?_ ?_ ?_ ?_
  · intro S _
    exact mem_powerset.2 sdiff_subset
  · intro S _
    exact mem_powerset.2 sdiff_subset
  · intro S hS
    exact Finset.sdiff_sdiff_eq_self (mem_powerset.1 hS)
  · intro S hS
    exact Finset.sdiff_sdiff_eq_self (mem_powerset.1 hS)
  · intro S hS
    rw [Finset.sdiff_sdiff_eq_self (mem_powerset.1 hS), mul_comm]

/-- The set series `1` is a left unit: only the empty part contributes. -/
protected theorem one_mul (F : SetSeries κ A) : 1 * F = F := by
  refine ext fun C => ?_
  simp [mul_apply, one_apply]

/-- Set series form a commutative ring. -/
instance : CommRing (SetSeries κ A) :=
  { (inferInstance : AddCommGroup (SetSeries κ A)), (inferInstance : Mul (SetSeries κ A)),
    (inferInstance : One (SetSeries κ A)) with
    mul_assoc := SetSeries.mul_assoc
    mul_comm := SetSeries.mul_comm
    one_mul := SetSeries.one_mul
    mul_one := fun F => (SetSeries.mul_comm F 1).trans (SetSeries.one_mul F)
    left_distrib := fun F G H => ext fun C => by
      simp only [mul_apply, add_apply, mul_add, Finset.sum_add_distrib]
    right_distrib := fun F G H => ext fun C => by
      simp only [mul_apply, add_apply, add_mul, Finset.sum_add_distrib]
    zero_mul := fun F => ext fun C => by
      simp only [mul_apply, zero_apply, zero_mul, Finset.sum_const_zero]
    mul_zero := fun F => ext fun C => by
      simp only [mul_apply, zero_apply, mul_zero, Finset.sum_const_zero] }

/-- Set series form an algebra over the ring of coefficients: a scalar `a` is the set series
`a • 1`. -/
instance : Algebra A (SetSeries κ A) :=
  Algebra.ofModule
    (fun a F G => ext fun C => by
      simp only [mul_apply, smul_apply, Finset.mul_sum, mul_assoc])
    (fun a F G => ext fun C => by
      simp only [mul_apply, smul_apply, Finset.mul_sum, mul_left_comm])

/-- The coefficients of a scalar: the empty set has the scalar, all other sets have `0`. -/
theorem algebraMap_apply (a : A) (C : Finset κ) :
    algebraMap A (SetSeries κ A) a C = if C = ∅ then a else 0 := by
  rw [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply, mul_ite, mul_one, mul_zero]

/-- The coefficients of a multiple of a set series by a natural number. -/
theorem natCast_smul_apply (n : ℕ) (F : SetSeries κ A) (C : Finset κ) : (n • F) C = n • F C :=
  rfl

/-- The coefficients of the product with a scalar, taken as a constant set series. -/
theorem mul_algebraMap_apply (F : SetSeries κ A) (a : A) (C : Finset κ) :
    (F * algebraMap A (SetSeries κ A) a) C = F C * a := by
  rw [← Algebra.commutes, ← Algebra.smul_def, smul_apply, mul_comm]

/-- The variable `ε c`. -/
def eps (c : κ) : SetSeries κ A :=
  fun C => if C = {c} then 1 else 0

/-- The square of a variable is zero. -/
theorem eps_mul_eps (c : κ) : (eps c * eps c : SetSeries κ A) = 0 := by
  refine ext fun C => ?_
  rw [mul_apply, zero_apply]
  refine Finset.sum_eq_zero fun S _ => ?_
  simp only [eps]
  split_ifs with h1 h2
  · exfalso
    subst h1
    have hc : c ∈ C \ {c} := by
      rw [h2]
      exact mem_singleton_self c
    simp at hc
  all_goals simp

/-- The coefficients of the product of a multiple of a variable and a set series: the variable
is taken out of the set. -/
theorem smul_eps_mul_apply (a : A) (c : κ) (G : SetSeries κ A) (C : Finset κ) :
    (a • eps c * G : SetSeries κ A) C = if c ∈ C then a * G (C.erase c) else 0 := by
  rw [mul_apply]
  simp only [smul_apply, eps, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' C.powerset {c} fun S => a * G (C \ S)]
  simp only [mem_powerset, singleton_subset_iff, sdiff_singleton_eq_erase]

/-- The coefficients of a product of multiples of the variables, one for each element of a
set `V` of pairs: the pairs must have different second components, and these must make up
the set `C`. -/
theorem prod_smul_eps_apply {ι : Type*} [DecidableEq ι] (s : ι → A) (V : Finset (ι × κ))
    (C : Finset κ) :
    (∏ p ∈ V, s p.1 • eps p.2 : SetSeries κ A) C =
      if Set.InjOn Prod.snd (V : Set (ι × κ)) ∧ V.image Prod.snd = C then ∏ p ∈ V, s p.1
      else 0 := by
  induction V using Finset.induction_on generalizing C with
  | empty =>
    simp [one_apply, eq_comm]
  | insert p V hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp, smul_eps_mul_apply, ih]
    have key : (p.2 ∈ C ∧ Set.InjOn Prod.snd (V : Set (ι × κ)) ∧
        V.image Prod.snd = C.erase p.2) ↔
        (Set.InjOn Prod.snd ((insert p V : Finset (ι × κ)) : Set (ι × κ)) ∧
          (insert p V).image Prod.snd = C) := by
      rw [Finset.coe_insert, Set.injOn_insert (by simpa using hp), Finset.image_insert]
      constructor
      · rintro ⟨hc, hinj, himg⟩
        refine ⟨⟨hinj, ?_⟩, ?_⟩
        · rw [← Finset.coe_image, himg]
          simp
        · rw [himg, Finset.insert_erase hc]
      · rintro ⟨⟨hinj, hnot⟩, himg⟩
        rw [← Finset.coe_image, Finset.mem_coe] at hnot
        refine ⟨?_, hinj, ?_⟩
        · rw [← himg]
          exact mem_insert_self _ _
        · rw [← himg, Finset.erase_insert hnot]
    by_cases h : Set.InjOn Prod.snd ((insert p V : Finset (ι × κ)) : Set (ι × κ)) ∧
        (insert p V).image Prod.snd = C
    · obtain ⟨hc, hinj, himg⟩ := key.2 h
      rw [if_pos hc, if_pos ⟨hinj, himg⟩, if_pos h]
    · rw [if_neg h]
      by_cases hc : p.2 ∈ C
      · rw [if_pos hc, if_neg fun h' => h (key.1 ⟨hc, h'⟩), mul_zero]
      · rw [if_neg hc]

/-- The product of the series `1 + t * ε c` over a set `D`. -/
theorem prod_one_add_smul_eps_apply (t : A) (D C : Finset κ) :
    (∏ c ∈ D, (1 + t • eps c) : SetSeries κ A) C = if C ⊆ D then t ^ C.card else 0 := by
  induction D using Finset.induction_on generalizing C with
  | empty =>
    rw [Finset.prod_empty, one_apply]
    by_cases hC : C = ∅
    · subst hC
      simp
    · rw [if_neg hC, if_neg fun h => hC (subset_empty.1 h)]
  | insert c D hc ih =>
    rw [Finset.prod_insert hc, add_mul, one_mul, add_apply, smul_eps_mul_apply, ih, ih]
    by_cases hcC : c ∈ C
    · have h1 : ¬C ⊆ D := fun h => hc (h hcC)
      rw [if_neg h1, if_pos hcC, zero_add]
      by_cases h2 : C ⊆ insert c D
      · rw [if_pos h2, if_pos (subset_insert_iff.1 h2), ← card_erase_add_one hcC, pow_succ,
          mul_comm]
      · rw [if_neg h2, if_neg fun h => h2 (subset_insert_iff.2 h), mul_zero]
    · rw [if_neg hcC, add_zero]
      by_cases h2 : C ⊆ D
      · rw [if_pos h2, if_pos ((subset_insert_iff_of_notMem hcC).2 h2)]
      · rw [if_neg h2, if_neg fun h => h2 ((subset_insert_iff_of_notMem hcC).1 h)]

/-- The coefficient of the full set in a sum, over the sets `V` of pairs, of products of
multiples of the variables: only the graphs of functions `a : κ → ι` contribute. -/
theorem sum_prod_smul_eps_mul_apply_univ [Fintype κ] {ι : Type*} [DecidableEq ι] (s : ι → A)
    (I : Finset ι) (g : Finset (ι × κ) → A) :
    (∑ V ∈ (I ×ˢ (univ : Finset κ)).powerset,
        (∏ p ∈ V, s p.1 • eps p.2) * algebraMap A (SetSeries κ A) (g V) : SetSeries κ A) univ =
      ∑ a ∈ Fintype.piFinset fun _ : κ => I,
        (∏ c, s (a c)) * g (univ.image fun c => (a c, c)) := by
  classical
  rw [sum_apply]
  simp only [mul_algebraMap_apply, prod_smul_eps_apply, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  symm
  have hgraph : ∀ a : κ → ι, Function.Injective fun c => (a c, c) := fun a c c' h =>
    (Prod.ext_iff.1 h).2
  refine Finset.sum_bij (fun a _ => univ.image fun c => (a c, c)) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Fintype.mem_piFinset] at ha
    rw [mem_filter, mem_powerset]
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨c, -, rfl⟩ := mem_image.1 hp
      exact mem_product.2 ⟨ha c, mem_univ c⟩
    · intro p hp q hq hpq
      rw [mem_coe] at hp hq
      obtain ⟨c, -, rfl⟩ := mem_image.1 hp
      obtain ⟨c', -, rfl⟩ := mem_image.1 hq
      have hcc : c = c' := hpq
      rw [hcc]
    · rw [image_image]
      exact image_id
  · intro a _ b _ hab
    funext c
    have hmem : (a c, c) ∈ univ.image fun c => (b c, c) := by
      rw [← hab]
      exact mem_image_of_mem _ (mem_univ c)
    obtain ⟨c', -, hc'⟩ := mem_image.1 hmem
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hc'
    simp only at h1 h2
    rw [← h1, h2]
  · intro V hV
    rw [mem_filter, mem_powerset] at hV
    obtain ⟨hVI, hinj, himg⟩ := hV
    have hex : ∀ c : κ, ∃ p ∈ V, p.2 = c := fun c => by
      have hc : c ∈ V.image Prod.snd := by
        rw [himg]
        exact mem_univ c
      obtain ⟨p, hp, hpc⟩ := mem_image.1 hc
      exact ⟨p, hp, hpc⟩
    choose f hfV hf using hex
    refine ⟨fun c => (f c).1, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro c
      exact (mem_product.1 (hVI (hfV c))).1
    · refine Finset.ext fun p => ⟨fun hp => ?_, fun hp => ?_⟩
      · obtain ⟨c, -, rfl⟩ := mem_image.1 hp
        have hfc : ((f c).1, c) = f c := Prod.ext rfl (hf c).symm
        rw [hfc]
        exact hfV c
      · have hfp : f p.2 = p := hinj (mem_coe.2 (hfV p.2)) (mem_coe.2 hp) (hf p.2)
        refine mem_image.2 ⟨p.2, mem_univ _, ?_⟩
        change ((f p.2).1, p.2) = p
        rw [hfp]
  · intro a _
    rw [Finset.prod_image fun c _ c' _ h => hgraph a h]

/-- The coefficients of the set series of the power series `1`. -/
theorem polar_one_aux (C : Finset κ) :
    (C.card.factorial : A) * PowerSeries.coeff C.card (1 : PowerSeries A) =
      if C = ∅ then 1 else 0 := by
  rw [PowerSeries.coeff_one]
  by_cases hC : C = ∅
  · subst hC
    simp
  · rw [if_neg hC, if_neg fun h => hC (card_eq_zero.1 h), mul_zero]

/-- The coefficients of the set series of a product of power series: the subsets of a set
are counted by their numbers of elements. -/
theorem polar_mul_aux (f g : PowerSeries A) (C : Finset κ) :
    (C.card.factorial : A) * PowerSeries.coeff C.card (f * g) =
      ∑ S ∈ C.powerset, ((S.card.factorial : A) * PowerSeries.coeff S.card f) *
        (((C \ S).card.factorial : A) * PowerSeries.coeff (C \ S).card g) := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g) C.card]
  have hterm : ∀ S ∈ C.powerset,
      ((S.card.factorial : A) * PowerSeries.coeff S.card f) *
          (((C \ S).card.factorial : A) * PowerSeries.coeff (C \ S).card g) =
        ((S.card.factorial : A) * PowerSeries.coeff S.card f) *
          (((C.card - S.card).factorial : A) * PowerSeries.coeff (C.card - S.card) g) := by
    intro S hS
    rw [card_sdiff_of_subset (mem_powerset.1 hS)]
  have hsum := Finset.sum_powerset_apply_card (x := C) fun m : ℕ =>
    ((m.factorial : A) * PowerSeries.coeff m f) *
      (((C.card - m).factorial : A) * PowerSeries.coeff (C.card - m) g)
  rw [Finset.sum_congr rfl hterm, hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : m ≤ C.card := Nat.lt_succ_iff.1 (mem_range.1 hm)
  rw [← Nat.choose_mul_factorial_mul_factorial hm', nsmul_eq_mul]
  push_cast
  ring

/-- The set series of a power series in one variable `X`, obtained by putting
`X = ∑ c, ε c`. -/
noncomputable def polar : PowerSeries A →+* SetSeries κ A where
  toFun f C := (C.card.factorial : A) * PowerSeries.coeff C.card f
  map_one' := funext fun C => polar_one_aux C
  map_mul' f g := funext fun C => polar_mul_aux f g C
  map_zero' := funext fun C => by
    rw [map_zero, mul_zero]
    rfl
  map_add' f g := funext fun C => by
    rw [map_add, mul_add]
    rfl

/-- The coefficients of the set series of a power series. -/
theorem polar_apply (f : PowerSeries A) (C : Finset κ) :
    polar f C = (C.card.factorial : A) * PowerSeries.coeff C.card f :=
  rfl

/-- The derivation of set series that multiplies the coefficient of a set by the number of
its elements. -/
def deg : SetSeries κ A →ₗ[A] SetSeries κ A where
  toFun F C := (C.card : A) * F C
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

/-- The coefficients of the derivative `deg F`. -/
theorem deg_apply (F : SetSeries κ A) (C : Finset κ) : deg F C = (C.card : A) * F C :=
  rfl

/-- The rule of Leibniz for `deg`. -/
theorem deg_mul (F G : SetSeries κ A) : deg (F * G) = deg F * G + F * deg G := by
  refine ext fun C => ?_
  rw [deg_apply, add_apply, mul_apply, mul_apply, mul_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [deg_apply, deg_apply, ← card_sdiff_add_card_eq_card (mem_powerset.1 hS)]
  push_cast
  ring

/-- On the set series of a power series `f`, the derivation `deg` is `X * f'`. -/
theorem deg_polar (f : PowerSeries A) :
    deg (polar f : SetSeries κ A) = polar (PowerSeries.X * PowerSeries.derivative A f) := by
  refine ext fun C => ?_
  rw [deg_apply, polar_apply, polar_apply]
  rcases Nat.eq_zero_or_pos C.card with h | h
  · rw [h, PowerSeries.coeff_zero_X_mul, Nat.cast_zero, zero_mul, mul_zero]
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    rw [hn, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast
    ring

/-- A set series is determined by its constant term and its logarithmic derivative. -/
theorem eq_of_deg_eq_mul [Algebra ℚ A] {F H L : SetSeries κ A} (hL : L ∅ = 0)
    (hF : deg F = L * F) (hH : deg H = L * H) (h0 : F ∅ = H ∅) : F = H := by
  refine ext fun C => ?_
  induction C using Finset.strongInduction with
  | H C ih =>
    rcases C.eq_empty_or_nonempty with rfl | hC
    · exact h0
    · have hsum : (L * F) C = (L * H) C := by
        rw [mul_apply, mul_apply]
        refine Finset.sum_congr rfl fun S hS => ?_
        rcases S.eq_empty_or_nonempty with rfl | hS'
        · rw [hL, zero_mul, zero_mul]
        · rw [ih _ (sdiff_ssubset (mem_powerset.1 hS) hS')]
      have hcard : (C.card : A) * F C = (C.card : A) * H C := by
        rw [← deg_apply, ← deg_apply, hF, hH, hsum]
      have hne : (C.card : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hC.card_ne_zero
      have hinv : algebraMap ℚ A (C.card : ℚ)⁻¹ * (C.card : A) = 1 := by
        rw [← map_natCast (algebraMap ℚ A), ← map_mul, inv_mul_cancel₀ hne, map_one]
      calc F C = algebraMap ℚ A (C.card : ℚ)⁻¹ * ((C.card : A) * F C) := by
            rw [← mul_assoc, hinv, one_mul]
        _ = algebraMap ℚ A (C.card : ℚ)⁻¹ * ((C.card : A) * H C) := by rw [hcard]
        _ = H C := by rw [← mul_assoc, hinv, one_mul]

/-- A set series with constant term `1` may be cancelled. -/
theorem eq_of_mul_eq_mul {L₁ L₂ D : SetSeries κ A} (hD : D ∅ = 1) (h : L₁ * D = L₂ * D) :
    L₁ = L₂ := by
  refine ext fun C => ?_
  induction C using Finset.strongInduction with
  | H C ih =>
    have h1 := congrFun h C
    rw [mul_apply, mul_apply, ← Finset.add_sum_erase _ _ (mem_powerset_self C),
      ← Finset.add_sum_erase _ _ (mem_powerset_self C), sdiff_self, Finset.bot_eq_empty, hD,
      mul_one, mul_one] at h1
    have h2 : ∑ S ∈ C.powerset.erase C, L₁ S * D (C \ S) =
        ∑ S ∈ C.powerset.erase C, L₂ S * D (C \ S) := by
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [mem_erase, mem_powerset] at hS
      rw [ih S (Finset.ssubset_iff_subset_ne.2 ⟨hS.2, hS.1⟩)]
    rw [h2] at h1
    exact add_right_cancel h1

end SetSeries
