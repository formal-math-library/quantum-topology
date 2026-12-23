/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.Tactic.NoncommRing

/-!
# Kernels by absorption

An abstract form of the localisation argument which identifies the kernel of a homomorphism with
a two-sided ideal.  Let `A` be an algebra, `I` a two-sided ideal of `A`, and `cls T` the classes
in `A` of the objects `T` of some kind, each with a *profile* `m T`, a family of natural numbers
indexed by a finite type.  Suppose that

* the class of every object is a combination of classes of *normal* objects whose profiles are
  at most its own;
* for every index `b` and every finite family of objects there is an *absorber* `u`, an element
  of a set `U`, such that the product of the class of an object of the family with `u` is the
  class of an object with the same profile, and for a normal object with `m Y b > 0` this
  product is, modulo `I`, a multiple of the class of an object whose profile has a smaller sum.

Then for every finite family of objects there is a product `M` of absorbers such that all the
products `cls T * M` lie in the sum of `I` and the span `P` of the classes with profile zero.
If moreover the absorbers are invertible on the right modulo `I`, the classes span `A`, and a
homomorphism on the opposite algebra kills `I` and is injective on `P`, its kernel is `I`.

## Main statements

* `TwoSidedIdeal.exists_mul_sub_one_mem_of_mem_closure`: products of elements invertible on the
  right modulo a two-sided ideal are invertible on the right modulo the ideal.
* `TwoSidedIdeal.exists_mem_closure_forall_mul_mem`: the absorption of the profiles.
* `TwoSidedIdeal.mem_of_apply_op_eq_zero_of_absorb`: the kernel is the ideal.
-/

namespace TwoSidedIdeal

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- A product of elements which are invertible on the right modulo a two-sided ideal is
invertible on the right modulo the ideal. -/
theorem exists_mul_sub_one_mem_of_mem_closure (I : TwoSidedIdeal A) {U : Set A}
    (hU : ∀ u ∈ U, ∃ v, u * v - 1 ∈ I) {M : A} (hM : M ∈ Submonoid.closure U) :
    ∃ N, M * N - 1 ∈ I := by
  induction hM using Submonoid.closure_induction with
  | mem u hu => exact hU u hu
  | one => exact ⟨1, by simp [I.zero_mem]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨vx, hvx⟩ := hx
    obtain ⟨vy, hvy⟩ := hy
    refine ⟨vy * vx, ?_⟩
    have e : x * y * (vy * vx) - 1 = x * (y * vy - 1) * vx + (x * vx - 1) := by noncomm_ring
    rw [e]
    exact I.add_mem (I.mul_mem_right _ _ (I.mul_mem_left _ _ hvy)) hvx

/-- **The absorption of the profiles.**  Let the class of every object be a combination of
classes of normal objects with profiles at most its own, and let every index `b` and every
finite family of objects have an absorber `u` in `U`: multiplication by `u` on the right keeps
the profiles of the objects of the family, and sends a normal object `Y` of the family with
`m Y b > 0` into `I` plus a multiple of an object whose profile has a smaller sum.  Then for
every finite family of objects there is a product `M` of absorbers such that every `cls T * M`
is the sum of an element of `I` and an element of `P`, a submodule which contains the classes
with profile zero. -/
theorem exists_mem_closure_forall_mul_mem {𝒯 B : Type*} [Fintype B] (I : TwoSidedIdeal A)
    (P : Submodule R A) (cls : 𝒯 → A) (m : 𝒯 → B → ℕ) (N : Set 𝒯) (U : Set A)
    (hP : ∀ T, (∀ b, m T b = 0) → cls T ∈ P)
    (hspan : ∀ T, cls T ∈ Submodule.span R (cls '' {Y | Y ∈ N ∧ ∀ b, m Y b ≤ m T b}))
    (habs : ∀ (b : B) (Ys : Finset 𝒯), ∃ u ∈ U,
      (∀ Y ∈ Ys, ∃ Y', cls Y * u = cls Y' ∧ ∀ b', m Y' b' = m Y b') ∧
      ∀ Y ∈ Ys, Y ∈ N → 0 < m Y b →
        ∃ (c : R) (J : 𝒯), ∑ b', m J b' < ∑ b', m Y b' ∧ cls Y * u - c • cls J ∈ I)
    (Ts : Finset 𝒯) :
    ∃ M ∈ Submonoid.closure U, ∀ T ∈ Ts, ∃ i ∈ I, ∃ p ∈ P, cls T * M = i + p := by
  classical
  -- the sum of `I` and `P` as a submodule
  set Q : Submodule R A := (TwoSidedIdeal.asIdeal I).restrictScalars R ⊔ P with hQ
  have hQiff : ∀ x : A, x ∈ Q ↔ ∃ i ∈ I, ∃ p ∈ P, x = i + p := by
    intro x
    rw [hQ, Submodule.mem_sup]
    constructor
    · rintro ⟨i, hi, p, hp, rfl⟩
      exact ⟨i, (TwoSidedIdeal.mem_asIdeal).1 hi, p, hp, rfl⟩
    · rintro ⟨i, hi, p, hp, rfl⟩
      exact ⟨i, (TwoSidedIdeal.mem_asIdeal).2 hi, p, hp, rfl⟩
  have hIQ : ∀ x ∈ I, x ∈ Q := fun x hx => (hQiff x).2 ⟨x, hx, 0, P.zero_mem, (add_zero x).symm⟩
  have hPQ : ∀ x ∈ P, x ∈ Q := fun x hx => (hQiff x).2 ⟨0, I.zero_mem, x, hx, (zero_add x).symm⟩
  suffices key : ∀ (μ k : ℕ) (Ts : Finset 𝒯), (∀ T ∈ Ts, ∑ b, m T b ≤ μ) →
      (Finset.univ.filter fun b => ∃ T ∈ Ts, ∑ b', m T b' = μ ∧ 0 < m T b).card ≤ k →
      ∃ M ∈ Submonoid.closure U, ∀ T ∈ Ts, cls T * M ∈ Q by
    obtain ⟨M, hM, h⟩ := key (Ts.sup fun T => ∑ b, m T b) (Fintype.card B).succ Ts
      (fun T hT => Finset.le_sup (f := fun T => ∑ b, m T b) hT)
      ((Finset.card_le_univ _).trans (Nat.le_succ _))
    exact ⟨M, hM, fun T hT => (hQiff _).1 (h T hT)⟩
  -- the expansion into normal objects
  choose l hl hlx using fun T =>
    (Finsupp.mem_span_image_iff_linearCombination R).1 (hspan T)
  intro μ
  induction μ using Nat.strong_induction_on with
  | _ μ ihμ =>
  intro k
  induction k with
  | zero =>
    intro Ts hTs hcard
    -- no member of the top total has a positive entry: all totals are smaller, or zero
    have hempty : ∀ T ∈ Ts, ∑ b, m T b = μ → ∀ b, m T b = 0 := by
      intro T hT hμ b
      by_contra hb
      have : b ∈ Finset.univ.filter fun b => ∃ T ∈ Ts, ∑ b', m T b' = μ ∧ 0 < m T b :=
        Finset.mem_filter.2 ⟨Finset.mem_univ b, T, hT, hμ, Nat.pos_of_ne_zero hb⟩
      rw [Nat.le_zero, Finset.card_eq_zero] at hcard
      rw [hcard] at this
      exact Finset.notMem_empty b this
    rcases Nat.eq_zero_or_pos μ with rfl | hμpos
    · refine ⟨1, Submonoid.one_mem _, fun T hT => ?_⟩
      rw [mul_one]
      exact hPQ _ (hP T (hempty T hT (Nat.le_zero.1 (hTs T hT))))
    · refine ihμ (μ - 1) (by omega) (Fintype.card B) Ts (fun T hT => ?_)
        (Finset.card_le_univ _)
      have h1 := hTs T hT
      by_contra hlt
      have hμ : ∑ b, m T b = μ := by omega
      have h0 : ∑ b, m T b = 0 := Finset.sum_eq_zero fun b _ => hempty T hT hμ b
      omega
  | succ k ihk =>
    intro Ts hTs hcard
    -- the normal objects of the expansions of the family
    set Ys : Finset 𝒯 := Ts.biUnion fun T => (l T).support with hYs
    have hYsN : ∀ Y ∈ Ys, Y ∈ N ∧ ∃ T ∈ Ts, ∀ b, m Y b ≤ m T b := by
      intro Y hY
      obtain ⟨T, hT, hYT⟩ := Finset.mem_biUnion.1 hY
      have := hl T hYT
      exact ⟨this.1, T, hT, this.2⟩
    have hYsμ : ∀ Y ∈ Ys, ∑ b, m Y b ≤ μ := by
      intro Y hY
      obtain ⟨-, T, hT, hle⟩ := hYsN Y hY
      exact (Finset.sum_le_sum fun b _ => hle b).trans (hTs T hT)
    -- a multiplier for the normal objects is a multiplier for the family
    have hback : ∀ M : A, (∀ Y ∈ Ys, cls Y * M ∈ Q) → ∀ T ∈ Ts, cls T * M ∈ Q := by
      intro M hM T hT
      rw [← hlx T, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul]
      refine Q.sum_mem fun Y hY => ?_
      rw [smul_mul_assoc]
      exact Q.smul_mem _ (hM Y (Finset.mem_biUnion.2 ⟨T, hT, hY⟩))
    -- the indices with a positive entry of a top normal object are such indices of the family
    have htop : ∀ b, (∃ Y ∈ Ys, ∑ b', m Y b' = μ ∧ 0 < m Y b) →
        ∃ T ∈ Ts, ∑ b', m T b' = μ ∧ 0 < m T b := by
      rintro b ⟨Y, hY, hμ, hb⟩
      obtain ⟨-, T, hT, hle⟩ := hYsN Y hY
      have h1 : ∑ b', m Y b' ≤ ∑ b', m T b' := Finset.sum_le_sum fun b' _ => hle b'
      exact ⟨T, hT, le_antisymm (hTs T hT) (hμ ▸ h1), hb.trans_le (hle b)⟩
    by_cases hex : ∃ b, ∃ Y ∈ Ys, ∑ b', m Y b' = μ ∧ 0 < m Y b
    · obtain ⟨b, hb⟩ := hex
      obtain ⟨u, hu, hkeep, hdrop⟩ := habs b Ys
      choose! Y' hY'cls hY'm using hkeep
      choose! c J hJlt hJmem using hdrop
      -- the new family
      set Zs : Finset 𝒯 := (Ys.filter fun Y => 0 < m Y b).image J ∪
        (Ys.filter fun Y => ¬ 0 < m Y b).image Y' with hZs
      have hZsμ : ∀ Z ∈ Zs, ∑ b', m Z b' ≤ μ := by
        intro Z hZ
        rcases Finset.mem_union.1 hZ with hZ | hZ
        · obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 hZ
          obtain ⟨hY, hYb⟩ := Finset.mem_filter.1 hY
          exact (hJlt Y hY (hYsN Y hY).1 hYb).le.trans (hYsμ Y hY)
        · obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 hZ
          obtain ⟨hY, -⟩ := Finset.mem_filter.1 hY
          rw [Finset.sum_congr rfl fun b' _ => hY'm Y hY b']
          exact hYsμ Y hY
      have hZscard : (Finset.univ.filter fun b' =>
          ∃ Z ∈ Zs, ∑ b'', m Z b'' = μ ∧ 0 < m Z b').card ≤ k := by
        have hsub : (Finset.univ.filter fun b' =>
            ∃ Z ∈ Zs, ∑ b'', m Z b'' = μ ∧ 0 < m Z b') ⊆
            (Finset.univ.filter fun b' =>
              ∃ T ∈ Ts, ∑ b'', m T b'' = μ ∧ 0 < m T b').erase b := by
          intro b' hb'
          obtain ⟨-, Z, hZ, hμ, hpos⟩ := Finset.mem_filter.1 hb'
          rcases Finset.mem_union.1 hZ with hZ | hZ
          · obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 hZ
            obtain ⟨hY, hYb⟩ := Finset.mem_filter.1 hY
            have h1 := hJlt Y hY (hYsN Y hY).1 hYb
            have h2 := hYsμ Y hY
            omega
          · obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 hZ
            obtain ⟨hY, hYb⟩ := Finset.mem_filter.1 hY
            rw [Finset.sum_congr rfl fun b'' _ => hY'm Y hY b''] at hμ
            rw [hY'm Y hY b'] at hpos
            refine Finset.mem_erase.2 ⟨?_, Finset.mem_filter.2
              ⟨Finset.mem_univ _, htop b' ⟨Y, hY, hμ, hpos⟩⟩⟩
            rintro rfl
            exact hYb hpos
        have hbmem : b ∈ Finset.univ.filter fun b' =>
            ∃ T ∈ Ts, ∑ b'', m T b'' = μ ∧ 0 < m T b' :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, htop b hb⟩
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hbmem] at h1
        omega
      obtain ⟨M₂, hM₂, hgood⟩ := ihk Zs hZsμ hZscard
      refine ⟨u * M₂, Submonoid.mul_mem _ (Submonoid.subset_closure hu) hM₂,
        hback _ fun Y hY => ?_⟩
      by_cases hYb : 0 < m Y b
      · have hJ : J Y ∈ Zs := Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hY, hYb⟩))
        have e : cls Y * (u * M₂) = (cls Y * u - c Y • cls (J Y)) * M₂ +
            c Y • (cls (J Y) * M₂) := by
          rw [sub_mul, smul_mul_assoc, sub_add_cancel, mul_assoc]
        rw [e]
        exact Q.add_mem (hIQ _ (I.mul_mem_right _ _ (hJmem Y hY (hYsN Y hY).1 hYb)))
          (Q.smul_mem _ (hgood _ hJ))
      · have hZ : Y' Y ∈ Zs := Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hY, hYb⟩))
        rw [← mul_assoc, hY'cls Y hY]
        exact hgood _ hZ
    · -- no top normal object has a positive entry
      obtain ⟨M, hM, hgood⟩ := ihk Ys hYsμ (by
        have : (Finset.univ.filter fun b =>
            ∃ Y ∈ Ys, ∑ b', m Y b' = μ ∧ 0 < m Y b) = ∅ :=
          Finset.filter_eq_empty_iff.2 fun b _ hb => hex ⟨b, hb⟩
        rw [this]
        exact Nat.zero_le _)
      exact ⟨M, hM, hback M hgood⟩

/-- **The kernel is the ideal.**  In the situation of
`TwoSidedIdeal.exists_mem_closure_forall_mul_mem`, let the absorbers be invertible on the right
modulo `I`, let the classes span `A`, and let `φ` be a homomorphism of algebras on the opposite
algebra of `A` which vanishes on `I` and is injective on `P`.  Then every element of the kernel
of `φ` lies in `I`. -/
theorem mem_of_apply_op_eq_zero_of_absorb {𝒯 B C : Type*} [Fintype B] [Ring C] [Algebra R C]
    (I : TwoSidedIdeal A) (P : Submodule R A) (cls : 𝒯 → A) (m : 𝒯 → B → ℕ) (N : Set 𝒯)
    (U : Set A) (φ : Aᵐᵒᵖ →ₐ[R] C)
    (hP : ∀ T, (∀ b, m T b = 0) → cls T ∈ P)
    (hspan : ∀ T, cls T ∈ Submodule.span R (cls '' {Y | Y ∈ N ∧ ∀ b, m Y b ≤ m T b}))
    (habs : ∀ (b : B) (Ys : Finset 𝒯), ∃ u ∈ U,
      (∀ Y ∈ Ys, ∃ Y', cls Y * u = cls Y' ∧ ∀ b', m Y' b' = m Y b') ∧
      ∀ Y ∈ Ys, Y ∈ N → 0 < m Y b →
        ∃ (c : R) (J : 𝒯), ∑ b', m J b' < ∑ b', m Y b' ∧ cls Y * u - c • cls J ∈ I)
    (hU : ∀ u ∈ U, ∃ v, u * v - 1 ∈ I) (hcls : Submodule.span R (Set.range cls) = ⊤)
    (hI : ∀ x ∈ I, φ (MulOpposite.op x) = 0)
    (hinj : ∀ p ∈ P, φ (MulOpposite.op p) = 0 → p = 0) {x : A}
    (hx : φ (MulOpposite.op x) = 0) : x ∈ I := by
  classical
  have hx' : x ∈ Submodule.span R (cls '' Set.univ) := by
    rw [Set.image_univ, hcls]
    trivial
  obtain ⟨l, -, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination R).1 hx'
  obtain ⟨M, hM, hgood⟩ :=
    exists_mem_closure_forall_mul_mem I P cls m N U hP hspan habs l.support
  -- the product with the multiplier is the sum of an element of `I` and an element of `P`
  have hsum : ∃ i ∈ I, ∃ p ∈ P, Finsupp.linearCombination R cls l * M = i + p := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul]
    have : ∀ s : Finset 𝒯, s ⊆ l.support →
        ∃ i ∈ I, ∃ p ∈ P, ∑ T ∈ s, l T • cls T * M = i + p := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact fun _ => ⟨0, I.zero_mem, 0, P.zero_mem, by simp⟩
      | insert T s hT ih =>
        intro hs
        obtain ⟨i, hi, p, hp, e⟩ := ih ((Finset.subset_insert T s).trans hs)
        obtain ⟨i', hi', p', hp', e'⟩ := hgood T (hs (Finset.mem_insert_self T s))
        refine ⟨l T • i' + i, I.add_mem ?_ hi, l T • p' + p,
          P.add_mem (P.smul_mem _ hp') hp, ?_⟩
        · rw [Algebra.smul_def]
          exact I.mul_mem_left _ _ hi'
        · rw [Finset.sum_insert hT, e, smul_mul_assoc, e', smul_add]
          abel
    exact this l.support subset_rfl
  obtain ⟨i, hi, p, hp, e⟩ := hsum
  have hp0 : p = 0 := by
    refine hinj p hp ?_
    have h1 : φ (MulOpposite.op (Finsupp.linearCombination R cls l * M)) = 0 := by
      rw [MulOpposite.op_mul, map_mul, hx, mul_zero]
    rw [e, MulOpposite.op_add, map_add, hI i hi, zero_add] at h1
    exact h1
  rw [hp0, add_zero] at e
  obtain ⟨N', hN'⟩ := exists_mul_sub_one_mem_of_mem_closure I hU hM
  have e2 : Finsupp.linearCombination R cls l =
      Finsupp.linearCombination R cls l * M * N' -
        Finsupp.linearCombination R cls l * (M * N' - 1) := by
    noncomm_ring
  rw [e2]
  exact I.sub_mem (I.mul_mem_right _ _ (e ▸ hi)) (I.mul_mem_left _ _ hN')

end TwoSidedIdeal
