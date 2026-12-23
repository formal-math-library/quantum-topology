/-
Two criteria for a combination of functions to vanish only trivially: weights and leading
exponents.
-/
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Weights and leading exponents

A vanishing sum of functions that change by powers of `2` under an action of `ℤ ^ V` vanishes
weight by weight.  In an algebra with a basis whose products have exponents at most the sum, and
squares exactly the double, a combination `∑ z_i f_i` with all `f_i f_j P` in the span and the
`f_i² P` of distinct leading exponents vanishes only trivially.

## Main statements

* `Skein.RogerYang.sum_filter_eq_zero_of_weights`: separation by weights.
* `Skein.RogerYang.eq_zero_of_sum_eq_zero_of_leading`: independence by leading exponents of
  squares.
-/

open Submodule

noncomputable section

namespace Skein.RogerYang

open Classical in
/-- **Separation by weights.**  If the function `φ j` is multiplied by `2 ^ ⟨w j, k⟩` when the
argument is moved by `k`, then the terms of each weight of a vanishing sum sum to zero. -/
theorem sum_filter_eq_zero_of_weights {V : Type*} [Fintype V] {X : Type*}
    (σ : (V → ℤ) → X → X) {J : Type*} (s : Finset J) (w : J → V → ℤ) (φ : J → X → ℂ)
    (hφ : ∀ j ∈ s, ∀ k x, φ j (σ k x) = (∏ v, (2 : ℂ) ^ (w j v * k v)) * φ j x)
    (h0 : ∀ x, ∑ j ∈ s, φ j x = 0) (w₀ : V → ℤ) (x : X) :
    ∑ j ∈ s.filter (fun j => w j = w₀), φ j x = 0 := by
  let ch : (V → ℤ) → Multiplicative (V → ℤ) →* ℂ := fun a =>
    { toFun := fun k => ∏ v, (2 : ℂ) ^ (a v * k.toAdd v)
      map_one' := by simp
      map_mul' := fun k k' => by
        simp [mul_add, zpow_add₀ (two_ne_zero' ℂ), Finset.prod_mul_distrib] }
  have hch : Function.Injective ch := by
    intro a b e
    funext v
    have e1 := DFunLike.congr_fun e (Multiplicative.ofAdd (Pi.single v (1 : ℤ)))
    simp only [ch, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Pi.single_apply, mul_ite,
      mul_one, mul_zero] at e1
    rw [Finset.prod_eq_single v (fun u _ hu => by simp [hu]) (by simp),
      Finset.prod_eq_single v (fun u _ hu => by simp [hu]) (by simp), if_pos rfl, if_pos rfl] at e1
    have e2 : ((2 : ℝ) : ℂ) ^ a v = ((2 : ℝ) : ℂ) ^ b v := by simpa using e1
    rw [← Complex.ofReal_zpow, ← Complex.ofReal_zpow, Complex.ofReal_inj] at e2
    exact zpow_right_injective₀ two_pos (by norm_num) e2
  have hli := (linearIndependent_monoidHom (Multiplicative (V → ℤ)) ℂ).comp ch hch
  have hz : ∑ a ∈ s.image w, (∑ j ∈ s.filter (fun j => w j = a), φ j x) •
      (ch a : Multiplicative (V → ℤ) → ℂ) = 0 := by
    funext k
    rw [Finset.sum_apply, Pi.zero_apply, ← h0 (σ k.toAdd x)]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j hj => ?_,
      Finset.sum_fiberwise_of_maps_to (fun j hj => Finset.mem_image_of_mem w hj)]
    obtain ⟨hjs, rfl⟩ := Finset.mem_filter.1 hj
    rw [hφ j hjs, mul_comm]
    rfl
  by_cases hw : w₀ ∈ s.image w
  · exact linearIndependent_iff'.1 hli _ _ hz w₀ hw
  · rw [Finset.filter_false_of_mem fun j hj e => hw (Finset.mem_image.2 ⟨j, hj, e⟩),
      Finset.sum_empty]

variable {Exp : Type*} [AddCommMonoid Exp] [LinearOrder Exp] {S : Set Exp} {A : Type*}
  [CommRing A] [Algebra ℂ A] {F : S → A}

/-- Products of elements with bounded exponents have bounded exponents. -/
theorem mul_mem_span_image
    (hmul : ∀ e e' : S, F e * F e' ∈ span ℂ (F '' {d | (d : Exp) ≤ (e : Exp) + (e' : Exp)}))
    {X Y T : Set S} (hT : ∀ a ∈ X, ∀ b ∈ Y, ∀ d : S, (d : Exp) ≤ (a : Exp) + (b : Exp) → d ∈ T)
    {x y : A} (hx : x ∈ span ℂ (F '' X)) (hy : y ∈ span ℂ (F '' Y)) :
    x * y ∈ span ℂ (F '' T) := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact span_mono (Set.image_mono fun d hd => hT a ha b hb d hd) (hmul a b)
  | zero_left y _ => rw [zero_mul]; exact zero_mem _
  | zero_right x _ => rw [mul_zero]; exact zero_mem _
  | add_left x y z _ _ _ h h' => rw [add_mul]; exact add_mem h h'
  | add_right x y z _ _ _ h h' => rw [mul_add]; exact add_mem h h'
  | smul_left r x y _ _ h => rw [smul_mul_assoc]; exact smul_mem _ r h
  | smul_right r x y _ _ h => rw [mul_smul_comm]; exact smul_mem _ r h

variable [IsOrderedCancelAddMonoid Exp]

/-- An element whose square has exponents below `K + K` has exponents below `K`. -/
theorem mem_span_lt_of_mul_self (hF : LinearIndependent ℂ F)
    (hmul : ∀ e e' : S, F e * F e' ∈ span ℂ (F '' {d | (d : Exp) ≤ (e : Exp) + (e' : Exp)}))
    (hsq : ∀ e : S, ∃ d : S, (d : Exp) = (e : Exp) + (e : Exp) ∧ ∃ u : ℂ, u ≠ 0 ∧
      F e * F e - u • F d ∈ span ℂ (F '' {t | (t : Exp) < (d : Exp)}))
    {w : A} (hw : w ∈ span ℂ (Set.range F)) {K M : Exp} (hM : M < K + K)
    (hww : w * w ∈ span ℂ (F '' {d | (d : Exp) ≤ M})) :
    w ∈ span ℂ (F '' {d | (d : Exp) < K}) := by
  classical
  obtain ⟨l, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hw
  by_contra hc
  obtain ⟨d', hd', hd'K⟩ : ∃ d ∈ l.support, K ≤ (d : Exp) := by
    by_contra hall
    push Not at hall
    exact hc (Submodule.sum_mem _ fun d hd =>
      smul_mem _ _ (subset_span ⟨d, hall d hd, rfl⟩))
  obtain ⟨e, he, hmax⟩ := Finset.exists_max_image l.support (fun d : S => (d : Exp)) ⟨d', hd'⟩
  have heK : K ≤ (e : Exp) := hd'K.trans (hmax d' hd')
  rw [Finsupp.sum, ← Finset.add_sum_erase _ _ he] at hww
  set r := ∑ x ∈ l.support.erase e, l x • F x with hr
  have hrest : r ∈ span ℂ (F '' {d | (d : Exp) < (e : Exp)}) :=
    Submodule.sum_mem _ fun d hd => smul_mem _ _ (subset_span ⟨d,
      lt_of_le_of_ne (hmax d (Finset.mem_of_mem_erase hd))
        (fun h => Finset.ne_of_mem_erase hd (Subtype.ext h)), rfl⟩)
  obtain ⟨d, hd, u, hu, hdu⟩ := hsq e
  set Lo := span ℂ (F '' {t | (t : Exp) < (d : Exp)}) with hLo
  have hMd : M < (d : Exp) := hM.trans_le (hd ▸ add_le_add heK heK)
  have hsub : {t : S | (t : Exp) ≤ M} ⊆ {t : S | (t : Exp) < (d : Exp)} :=
    fun t ht => lt_of_le_of_lt (Set.mem_ofPred.1 ht) hMd
  have hwwlo : (l e • F e + r) * (l e • F e + r) ∈ Lo :=
    span_mono (Set.image_mono hsub) hww
  have hcross : l e • F e * r ∈ Lo := by
    rw [smul_mul_assoc]
    refine smul_mem _ _ (mul_mem_span_image hmul (X := {e}) ?_
      (subset_span ⟨e, rfl, rfl⟩) hrest)
    rintro a (rfl : a = e) b hb t ht
    exact lt_of_le_of_lt ht (by rw [hd]; exact add_lt_add_right hb _)
  have hrr : r * r ∈ Lo := mul_mem_span_image hmul
    (fun a ha b hb t ht => lt_of_le_of_lt ht (by rw [hd]; exact add_lt_add ha hb)) hrest hrest
  have hee : (l e * l e) • (F e * F e) ∈ Lo := by
    have h1 : (l e * l e) • (F e * F e) = (l e • F e + r) * (l e • F e + r)
        - l e • F e * r - l e • F e * r - r * r := by
      simp only [Algebra.smul_def, map_mul]
      ring
    rw [h1]
    exact sub_mem (sub_mem (sub_mem hwwlo hcross) hcross) hrr
  have hne : l e * l e ≠ 0 := mul_self_ne_zero.2 (Finsupp.mem_support_iff.1 he)
  rw [smul_mem_iff _ hne] at hee
  have hFd : u • F d ∈ Lo := by simpa using sub_mem hee hdu
  rw [smul_mem_iff _ hu] at hFd
  have hnot : d ∉ {t : S | (t : Exp) < (d : Exp)} := fun h => lt_irrefl _ (Set.mem_ofPred.1 h)
  exact hF.notMem_span_image hnot hFd

/-- **Independence by leading exponents of squares.** -/
theorem eq_zero_of_sum_eq_zero_of_leading (hF : LinearIndependent ℂ F)
    (hmul : ∀ e e' : S, F e * F e' ∈ span ℂ (F '' {d | (d : Exp) ≤ (e : Exp) + (e' : Exp)}))
    (hsq : ∀ e : S, ∃ d : S, (d : Exp) = (e : Exp) + (e : Exp) ∧ ∃ u : ℂ, u ≠ 0 ∧
      F e * F e - u • F d ∈ span ℂ (F '' {t | (t : Exp) < (d : Exp)}))
    {J : Type*} [Fintype J] (f : J → A) (P : A)
    (hspan : ∀ i j, f i * f j * P ∈ span ℂ (Set.range F)) (K : J → S)
    (hK : Function.Injective K)
    (hlead : ∀ i, ∃ u : ℂ, u ≠ 0 ∧
      f i * f i * P - u • F (K i) ∈ span ℂ (F '' {t | (t : Exp) < (K i : Exp)}))
    (z : J → ℂ) (h0 : ∑ i, z i • f i = 0) : z = 0 := by
  classical
  by_contra hz
  obtain ⟨j', hj'⟩ : ∃ j, z j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hz (funext hall)
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun i => z i ≠ 0)
    (fun i => (K i : Exp)) ⟨j', by simp [hj']⟩
  rw [Finset.mem_filter] at hi₀
  set Lo := span ℂ (F '' {t | (t : Exp) < (K i₀ : Exp)}) with hLo
  have hle : ∀ i, f i * f i * P ∈ span ℂ (F '' {t | (t : Exp) ≤ (K i : Exp)}) := fun i => by
    obtain ⟨u, -, h⟩ := hlead i
    have hsub : {t : S | (t : Exp) < (K i : Exp)} ⊆ {t : S | (t : Exp) ≤ (K i : Exp)} :=
      fun t ht => Set.mem_ofPred.2 (Set.mem_ofPred.1 ht).le
    have hmem : F (K i) ∈ F '' {t : S | (t : Exp) ≤ (K i : Exp)} :=
      Set.mem_image_of_mem F (Set.mem_ofPred.2 le_rfl)
    rw [← sub_add_cancel (f i * f i * P) (u • F (K i))]
    exact add_mem (span_mono (Set.image_mono hsub) h) (smul_mem _ _ (subset_span hmem))
  have hoff : ∀ i j, (i, j) ≠ (i₀, i₀) → (z i * z j) • (f i * f j * P) ∈ Lo := by
    intro i j hij
    by_cases hi : z i = 0
    · simp [hi]
    by_cases hj : z j = 0
    · simp [hj]
    refine smul_mem _ _ (mem_span_lt_of_mul_self hF hmul hsq (hspan i j)
      (M := (K i : Exp) + (K j : Exp)) ?_ ?_)
    · have h1 := hmax i (by simp [hi])
      have h2 := hmax j (by simp [hj])
      rcases h1.lt_or_eq with h | h
      · exact add_lt_add_of_lt_of_le h h2
      rcases h2.lt_or_eq with h' | h'
      · exact add_lt_add_of_le_of_lt h1 h'
      exact absurd (Prod.ext (hK (Subtype.ext h)) (hK (Subtype.ext h'))) hij
    · rw [show f i * f j * P * (f i * f j * P) = f i * f i * P * (f j * f j * P) by ring]
      exact mul_mem_span_image hmul
        (fun a (ha : (a : Exp) ≤ _) b (hb : (b : Exp) ≤ _) t ht => ht.trans (add_le_add ha hb))
        (hle i) (hle j)
  have hdiag : (z i₀ * z i₀) • (f i₀ * f i₀ * P) ∈ Lo := by
    have hsum : ∑ q : J × J, (z q.1 * z q.2) • (f q.1 * f q.2 * P) = 0 := by
      rw [Fintype.sum_prod_type, ← zero_mul P, ← zero_mul (0 : A), ← h0, Finset.sum_mul_sum]
      simp only [Finset.sum_mul, Algebra.smul_def, map_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (i₀, i₀))] at hsum
    rw [eq_neg_of_add_eq_zero_left hsum]
    exact neg_mem (Submodule.sum_mem _ fun q hq => hoff q.1 q.2 (Finset.ne_of_mem_erase hq))
  rw [smul_mem_iff _ (mul_self_ne_zero.2 hi₀.2)] at hdiag
  obtain ⟨u, hu, h⟩ := hlead i₀
  have hFK : u • F (K i₀) ∈ Lo := by simpa using sub_mem hdiag h
  rw [smul_mem_iff _ hu] at hFK
  have hnot : K i₀ ∉ {t : S | (t : Exp) < (K i₀ : Exp)} :=
    fun h => lt_irrefl _ (Set.mem_ofPred.1 h)
  exact hF.notMem_span_image hnot hFK

end Skein.RogerYang
