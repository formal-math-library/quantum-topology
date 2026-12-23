import Canon.Other.Proofs.Lemmas.Combinatorics.Farey
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The free product acting on the Farey tessellation

The free product of groups of order two and three acts faithfully on cusps: the first generator
turns the edge from infinity to zero round, the second rotates the triangle `∞, 0, 1`. Oriented
Farey edges are permuted simply transitively, so anything with such a pair of permutations is
developed along the tessellation.
-/

namespace Canon

open FareyCusp Matrix
open scoped MatrixGroups

/-- The orders of the two factors. -/
def modularOrder (b : Bool) : ℕ := cond b 3 2

/-- The free product of groups of orders three and two. -/
abbrev ModularWord : Type := Monoid.CoprodI fun b : Bool => Multiplicative (ZMod (modularOrder b))

/-- The homomorphism out of a cyclic group given by an element of the same exponent. -/
def cyclicHom {G : Type*} [Group G] (n : ℕ) (g : G) (h : g ^ n = 1) :
    Multiplicative (ZMod n) →* G :=
  AddMonoidHom.toMultiplicativeLeft (ZMod.lift n ⟨zmultiplesHom (Additive G) (Additive.ofMul g), by
    show (n : ℤ) • Additive.ofMul g = 0
    rw [natCast_zsmul, ← ofMul_pow, h, ofMul_one]⟩)

/-- The homomorphism out of a cyclic group sends the generator to the given element. -/
lemma cyclicHom_ofAdd {G : Type*} [Group G] {n : ℕ} {g : G} (h : g ^ n = 1) (k : ℕ) :
    cyclicHom n g h (Multiplicative.ofAdd (k : ZMod n)) = g ^ k := by
  simp only [cyclicHom, AddMonoidHom.coe_toMultiplicativeLeft, Function.comp_apply, toAdd_ofAdd]
  rw [← Int.cast_natCast (R := ZMod n), ZMod.lift_coe]
  simp [zmultiplesHom_apply]

namespace ModularWord

/-- The generator of order two, turning the base edge round. -/
def flipGen : ModularWord :=
  Monoid.CoprodI.of (M := fun b => Multiplicative (ZMod (modularOrder b))) (i := false)
    (Multiplicative.ofAdd 1)

/-- The generator of order three, rotating the base triangle. -/
def rotGen : ModularWord :=
  Monoid.CoprodI.of (M := fun b => Multiplicative (ZMod (modularOrder b))) (i := true)
    (Multiplicative.ofAdd 1)

/-- The homomorphism given by an involution and an element of order dividing three. -/
def lift {G : Type*} [Group G] (s r : G) (hs : s ^ 2 = 1) (hr : r ^ 3 = 1) : ModularWord →* G :=
  Monoid.CoprodI.lift fun b => match b with
    | true => cyclicHom 3 r hr
    | false => cyclicHom 2 s hs

variable {G : Type*} [Group G] {s r : G} (hs : s ^ 2 = 1) (hr : r ^ 3 = 1)

/-- The value of a lift at the generator of order two. -/
@[simp] lemma lift_flipGen : lift s r hs hr flipGen = s := by
  erw [Monoid.CoprodI.lift_of]
  exact (congrArg _ (by rw [Nat.cast_one]; rfl)).trans ((cyclicHom_ofAdd hs 1).trans (pow_one s))

/-- The value of a lift at the generator of order three. -/
@[simp] lemma lift_rotGen : lift s r hs hr rotGen = r := by
  erw [Monoid.CoprodI.lift_of]
  exact (congrArg _ (by rw [Nat.cast_one]; rfl)).trans ((cyclicHom_ofAdd hr 1).trans (pow_one r))

/-- The matrix of `x ↦ -1 / x`. -/
def flipMatrix : SL(2, ℤ) := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

/-- The matrix of `x ↦ 1 / (1 - x)`, which takes `∞, 0, 1` to `0, 1, ∞`. -/
def rotMatrix : SL(2, ℤ) := ⟨!![0, 1; -1, 1], by simp [Matrix.det_fin_two]⟩

@[simp] lemma coe_flipMatrix :
    (flipMatrix : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, 0] := rfl

@[simp] lemma coe_rotMatrix : (rotMatrix : Matrix (Fin 2) (Fin 2) ℤ) = !![0, 1; -1, 1] := rfl

lemma toPerm_flipMatrix_sq :
    MulAction.toPermHom SL(2, ℤ) FareyCusp flipMatrix ^ 2 = 1 := by
  rw [← map_pow]
  ext1 a
  show flipMatrix ^ 2 • a = a
  rw [smul_eq_iff, pow_two]
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  ring

lemma toPerm_rotMatrix_cube :
    MulAction.toPermHom SL(2, ℤ) FareyCusp rotMatrix ^ 3 = 1 := by
  rw [← map_pow]
  ext1 a
  show rotMatrix ^ 3 • a = a
  rw [smul_eq_iff, pow_three]
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The action of a word on cusps. -/
def cuspHom : ModularWord →* Equiv.Perm FareyCusp :=
  lift _ _ toPerm_flipMatrix_sq toPerm_rotMatrix_cube

instance : MulAction ModularWord FareyCusp := MulAction.compHom FareyCusp cuspHom

@[simp] lemma flipGen_smul (a : FareyCusp) : flipGen • a = flipMatrix • a := by
  show cuspHom flipGen a = _
  rw [cuspHom, lift_flipGen]; rfl

@[simp] lemma rotGen_smul (a : FareyCusp) : rotGen • a = rotMatrix • a := by
  show cuspHom rotGen a = _
  rw [cuspHom, lift_rotGen]; rfl

/-- Every word acts as a unimodular matrix. -/
lemma exists_matrix (w : ModularWord) : ∃ g : SL(2, ℤ), ∀ a : FareyCusp, w • a = g • a := by
  refine Monoid.CoprodI.induction_on
    (motive := fun w : ModularWord => ∃ g : SL(2, ℤ), ∀ a : FareyCusp, w • a = g • a) w ?_ ?_ ?_
  · exact ⟨1, fun a => by rw [one_smul, one_smul]⟩
  · intro i m
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective (Multiplicative.toAdd m)
    cases i with
    | true =>
      refine ⟨rotMatrix ^ k, fun a => ?_⟩
      have hm : (Monoid.CoprodI.of m : ModularWord) = rotGen ^ k := by
        rw [rotGen, ← map_zpow, ← ofAdd_zsmul]
        congr 1
        rw [zsmul_one, hk, ofAdd_toAdd]
      show cuspHom _ a = _
      rw [hm, map_zpow, cuspHom, lift_rotGen, ← map_zpow]
      rfl
    | false =>
      refine ⟨flipMatrix ^ k, fun a => ?_⟩
      have hm : (Monoid.CoprodI.of m : ModularWord) = flipGen ^ k := by
        rw [flipGen, ← map_zpow, ← ofAdd_zsmul]
        congr 1
        rw [zsmul_one, hk, ofAdd_toAdd]
      show cuspHom _ a = _
      rw [hm, map_zpow, cuspHom, lift_flipGen, ← map_zpow]
      rfl
  · rintro v w ⟨g, hg⟩ ⟨h, hh⟩
    exact ⟨g * h, fun a => by rw [mul_smul, hh, hg, mul_smul]⟩

/-- Every unimodular matrix acts as a word. -/
lemma exists_word (g : SL(2, ℤ)) : ∃ w : ModularWord, ∀ a : FareyCusp, w • a = g • a := by
  have hg : g ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]; exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · refine ⟨flipGen, fun a => ?_⟩
      rw [flipGen_smul]
      congr 1
    · refine ⟨(flipGen * rotGen)⁻¹, fun a => ?_⟩
      rw [inv_smul_eq_iff, mul_smul, rotGen_smul, flipGen_smul, ← mul_smul, ← mul_smul]
      conv_lhs => rw [← one_smul SL(2, ℤ) a]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [ModularGroup.coe_T, Matrix.mul_apply, Fin.sum_univ_two]
  | one => exact ⟨1, fun a => by rw [one_smul, one_smul]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨v, hv⟩ := hx
    obtain ⟨w, hw⟩ := hy
    exact ⟨v * w, fun a => by rw [mul_smul, hw, hv, mul_smul]⟩
  | inv x _ hx =>
    obtain ⟨v, hv⟩ := hx
    exact ⟨v⁻¹, fun a => by rw [inv_smul_eq_iff, hv, smul_inv_smul]⟩

/-- The action on cusps is faithful (ping-pong between negative and positive cusps). -/
theorem cuspHom_injective : Function.Injective cuspHom := by
  refine Monoid.CoprodI.lift_injective_of_ping_pong _ (Or.inr ⟨true, ?_⟩)
    (fun b : Bool => {a : FareyCusp | if b then 0 < a.num * a.den else a.num * a.den < 0})
    ?_ ?_ ?_
  · simp only [modularOrder]
    show 3 ≤ Cardinal.mk (Multiplicative (ZMod 3))
    rw [Cardinal.mk_fintype]
    simp
  · rintro (_ | _)
    · exact ⟨ofInt (-1), by simp [ofInt]⟩
    · exact ⟨ofInt 1, by simp [ofInt]⟩
  · rintro (_ | _) (_ | _) hne <;> simp only [ne_eq, not_true_eq_false] at hne <;>
      (rw [Function.onFun, Set.disjoint_left]; intro a h₁ h₂; simp at h₁ h₂; omega)
  · rintro (_ | _) (_ | _) hne <;> simp only [ne_eq, not_true_eq_false] at hne
    · intro h hh
      have h₁ : h = Multiplicative.ofAdd ((1 : ℕ) : ZMod 2) := by
        rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (Multiplicative.toAdd h) with e | e
        · exact absurd (Multiplicative.toAdd.injective e) hh
        · exact Multiplicative.toAdd.injective (e.trans Nat.cast_one.symm)
      subst h₁
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨e, he, hn, hd⟩ := exists_smul flipMatrix a
      show (cyclicHom 2 _ _ _ • a).num * (cyclicHom 2 _ _ _ • a).den < 0
      rw [cyclicHom_ofAdd, pow_one]
      show (flipMatrix • a).num * (flipMatrix • a).den < 0
      rw [hn, hd]
      simp at ha ⊢
      nlinarith
    · intro h hh
      have h₁ : h = Multiplicative.ofAdd ((1 : ℕ) : ZMod 3) ∨
          h = Multiplicative.ofAdd ((2 : ℕ) : ZMod 3) := by
        rcases (by decide : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2) (Multiplicative.toAdd h) with
          e | e | e
        · exact absurd (Multiplicative.toAdd.injective e) hh
        · exact Or.inl (Multiplicative.toAdd.injective (e.trans Nat.cast_one.symm))
        · exact Or.inr (Multiplicative.toAdd.injective e)
      rintro _ ⟨a, ha, rfl⟩
      simp at ha
      show 0 < (cyclicHom 3 _ _ _ • a).num * (cyclicHom 3 _ _ _ • a).den
      rcases h₁ with rfl | rfl <;> rw [cyclicHom_ofAdd, ← map_pow]
      · show 0 < ((rotMatrix ^ 1) • a).num * ((rotMatrix ^ 1) • a).den
        obtain ⟨e, he, hn, hd⟩ := exists_smul (rotMatrix ^ 1) a
        rw [hn, hd]
        simp at *
        nlinarith [mul_self_nonneg a.den]
      · show 0 < ((rotMatrix ^ 2) • a).num * ((rotMatrix ^ 2) • a).den
        obtain ⟨e, he, hn, hd⟩ := exists_smul (rotMatrix ^ 2) a
        rw [hn, hd]
        simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two] at *
        nlinarith [mul_self_nonneg a.num]

/-- Words preserve the circular order. -/
lemma sbtw_smul (w : ModularWord) {a b c : FareyCusp} :
    sbtw (w • a) (w • b) (w • c) ↔ sbtw a b c := by
  obtain ⟨g, hg⟩ := exists_matrix w
  simp only [hg, FareyCusp.sbtw_smul]

/-- Words preserve Farey edges. -/
lemma isEdge_smul (w : ModularWord) {a b : FareyCusp} :
    IsEdge (w • a) (w • b) ↔ IsEdge a b := by
  obtain ⟨g, hg⟩ := exists_matrix w
  simp only [hg, FareyCusp.isEdge_smul]

/-- Words preserve crossing. -/
lemma crosses_smul (w : ModularWord) {a b c d : FareyCusp} :
    Crosses (w • a) (w • b) (w • c) (w • d) ↔ Crosses a b c d := by
  obtain ⟨g, hg⟩ := exists_matrix w
  simp only [hg, FareyCusp.crosses_smul]

/-- Words are determined by the oriented Farey edge to which they send the base edge. -/
theorem eq_of_smul_eq {v w : ModularWord} (hi : v • FareyCusp.infty = w • FareyCusp.infty)
    (h₀ : v • ofInt 0 = w • ofInt 0) : v = w := by
  refine eq_of_inv_mul_eq_one (cuspHom_injective ?_)
  obtain ⟨g, hg⟩ := exists_matrix (v⁻¹ * w)
  have e₁ : g • FareyCusp.infty = FareyCusp.infty := by rw [← hg, mul_smul, ← hi, inv_smul_smul]
  have e₂ : g • ofInt 0 = ofInt 0 := by rw [← hg, mul_smul, ← h₀, inv_smul_smul]
  rw [smul_eq_iff] at e₁ e₂
  simp [FareyCusp.infty, ofInt] at e₁ e₂
  have hdet : g 0 0 * g 1 1 = 1 := by
    have h₂ : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact g.2
    rw [e₂, zero_mul, sub_zero] at h₂
    exact h₂
  rw [map_one]
  ext1 a
  show (v⁻¹ * w) • a = a
  rw [hg, smul_eq_iff, e₂, ← e₁]
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 hdet with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] <;> ring

/-- Every oriented Farey edge is the image of the base edge by exactly one word. -/
theorem existsUnique_smul_eq {a b : FareyCusp} (h : IsEdge a b) :
    ∃! w : ModularWord, w • FareyCusp.infty = a ∧ w • ofInt 0 = b := by
  obtain ⟨g, hg₁, hg₂⟩ : ∃ g : SL(2, ℤ), g • FareyCusp.infty = a ∧ g • ofInt 0 = b := by
    obtain ⟨e, he⟩ : ∃ e, e = a.num * b.den - a.den * b.num := ⟨_, rfl⟩
    have hee : e * e = 1 := by
      rw [he]
      rcases h with h | h <;> simp [FareyCusp.det] at h <;> simp [h]
    have hM : (!![a.num, e * b.num; a.den, e * b.den] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
      rw [Matrix.det_fin_two_of, ← hee]
      nth_rewrite 4 [he]
      ring
    obtain ⟨g, hg⟩ : ∃ g : SL(2, ℤ), (g : Matrix (Fin 2) (Fin 2) ℤ) =
        !![a.num, e * b.num; a.den, e * b.den] := ⟨⟨_, hM⟩, rfl⟩
    refine ⟨g, ?_, ?_⟩
    · rw [smul_eq_iff, hg]; simp [FareyCusp.infty]; ring
    · rw [smul_eq_iff, hg]; simp [ofInt]; ring
  obtain ⟨w, hw⟩ := exists_word g
  exact ⟨w, ⟨(hw _).trans hg₁, (hw _).trans hg₂⟩, fun v hv =>
    eq_of_smul_eq (hv.1.trans ((hw _).trans hg₁).symm) (hv.2.trans ((hw _).trans hg₂).symm)⟩

/-- The first generator is an involution. -/
@[simp] lemma flipGen_mul_self : flipGen * flipGen = 1 := cuspHom_injective (by
  rw [map_mul, ← pow_two, cuspHom, lift_flipGen, toPerm_flipMatrix_sq, map_one])

/-- The second generator has order three. -/
@[simp] lemma rotGen_pow_three : rotGen ^ 3 = 1 := cuspHom_injective (by
  rw [map_pow, cuspHom, lift_rotGen, toPerm_rotMatrix_cube, map_one])

/-- The first generator takes `∞` to `0`. -/
lemma flipGen_smul_infty : flipGen • FareyCusp.infty = ofInt 0 := by
  rw [flipGen_smul, smul_eq_iff]; simp [FareyCusp.infty, ofInt]

/-- The first generator takes `0` to `∞`. -/
lemma flipGen_smul_zero : flipGen • ofInt 0 = FareyCusp.infty := by
  rw [flipGen_smul, smul_eq_iff]; simp [FareyCusp.infty, ofInt]

/-- The second generator takes `∞` to `0`. -/
lemma rotGen_smul_infty : rotGen • FareyCusp.infty = ofInt 0 := by
  rw [rotGen_smul, smul_eq_iff]; simp [FareyCusp.infty, ofInt]

/-- The second generator takes `0` to `1`. -/
lemma rotGen_smul_zero : rotGen • ofInt 0 = ofInt 1 := by
  rw [rotGen_smul, smul_eq_iff]; simp [ofInt]

end ModularWord

end Canon
