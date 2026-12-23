/-
The levels of the tower: truncated units of power series in non-commuting variables.
-/
import Canon.Lemmas.GroupTheory.MagnusExpansion
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Algebra.Module.Rat
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Center

/-!
# The levels of the tower

The level `n` over a set of variables is the group of units of the power series in these
non-commuting variables, modulo those that are `1` up to degree `n`.  Each level is a central
extension of the one below by the rational space of the next degree, and together they detect
every free group on the variables, whatever terms of higher degree are added to the generators.

## Main definitions

* `Manifold3.CyclicSurgery.Tower.Level`, `levelMap`, `levelKappa`, `variableOne`.

## Main results

* `Manifold3.CyclicSurgery.Tower.levelMap_eq_one_iff`, `levelKappa_commute`: the extension.
* `Manifold3.CyclicSurgery.Tower.exists_forall_ne_one`: detection of free groups.

This file contains lemmas and auxiliary definitions only.
-/

open GradedCompletion

namespace Manifold3.CyclicSurgery.Tower

universe u v

variable (Λ : Type u)

/-- The power series in the variables `Λ`. -/
abbrev Series : Type u := GradedCompletion (FreeAlgebra.gradedPart ℚ Λ)

variable {Λ}

/-- The series of degree at least `n` form a left ideal. -/
theorem mul_mem_degreeGE_left {n : ℕ} (a : Series Λ) {x : Series Λ}
    (hx : x ∈ degreeGE (FreeAlgebra.gradedPart ℚ Λ) n) :
    a * x ∈ degreeGE (FreeAlgebra.gradedPart ℚ Λ) n := by
  have ha : a ∈ degreeGE (FreeAlgebra.gradedPart ℚ Λ) 0 := by
    rw [degreeGE_zero]; exact Submodule.mem_top
  simpa only [zero_add] using mul_mem_degreeGE ha hx

/-- The series of degree at least `n` form a right ideal. -/
theorem mul_mem_degreeGE_right {n : ℕ} {x : Series Λ}
    (hx : x ∈ degreeGE (FreeAlgebra.gradedPart ℚ Λ) n) (a : Series Λ) :
    x * a ∈ degreeGE (FreeAlgebra.gradedPart ℚ Λ) n := by
  have ha : a ∈ degreeGE (FreeAlgebra.gradedPart ℚ Λ) 0 := by
    rw [degreeGE_zero]; exact Submodule.mem_top
  simpa only [add_zero] using mul_mem_degreeGE hx ha

variable (Λ) in
/-- The units that are `1` up to degree `n`. -/
noncomputable def truncKer (n : ℕ) : Subgroup (Series Λ)ˣ where
  carrier := {u | (u : Series Λ) - 1 ∈ degreeGE (FreeAlgebra.gradedPart ℚ Λ) (n + 1)}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    have e : ((a * b : (Series Λ)ˣ) : Series Λ) - 1 =
        ((a : Series Λ) - 1) * b + ((b : Series Λ) - 1) := by
      rw [Units.val_mul, sub_mul, one_mul, sub_add_sub_cancel]
    rw [Set.mem_ofPred_eq, e]
    exact add_mem (mul_mem_degreeGE_right ha _) hb
  inv_mem' {a} ha := by
    have e : ((a⁻¹ : (Series Λ)ˣ) : Series Λ) - 1 =
        -(((a : Series Λ) - 1) * (a⁻¹ : (Series Λ)ˣ)) := by
      rw [sub_mul, Units.mul_inv, one_mul, neg_sub]
    rw [Set.mem_ofPred_eq, e]
    exact neg_mem (mul_mem_degreeGE_right ha _)

theorem mem_truncKer {n : ℕ} {u : (Series Λ)ˣ} :
    u ∈ truncKer Λ n ↔
      (u : Series Λ) - 1 ∈ degreeGE (FreeAlgebra.gradedPart ℚ Λ) (n + 1) := Iff.rfl

instance (n : ℕ) : (truncKer Λ n).Normal where
  conj_mem u hu g := by
    rw [mem_truncKer] at hu ⊢
    have e : ((g * u * g⁻¹ : (Series Λ)ˣ) : Series Λ) - 1 =
        (g : Series Λ) * ((u : Series Λ) - 1) * (g⁻¹ : (Series Λ)ˣ) := by
      rw [Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]
    rw [e]
    exact mul_mem_degreeGE_right (mul_mem_degreeGE_left _ hu) _

theorem truncKer_antitone {m n : ℕ} (h : m ≤ n) : truncKer Λ n ≤ truncKer Λ m := fun _ hu =>
  degreeGE_antitone _ (show m + 1 ≤ n + 1 by omega) hu

variable (Λ) in
/-- The level `n` of the tower. -/
abbrev Level (n : ℕ) : Type u := (Series Λ)ˣ ⧸ truncKer Λ n

/-- The map to a lower level. -/
noncomputable def levelMap {m n : ℕ} (h : m ≤ n) : Level Λ n →* Level Λ m :=
  QuotientGroup.map _ _ (MonoidHom.id _) fun _ hu => truncKer_antitone h hu

theorem levelMap_mk {m n : ℕ} (h : m ≤ n) (u : (Series Λ)ˣ) :
    levelMap h (QuotientGroup.mk u) = QuotientGroup.mk u := rfl

theorem levelMap_surjective {m n : ℕ} (h : m ≤ n) :
    Function.Surjective (levelMap (Λ := Λ) h) := fun x => by
  induction x using QuotientGroup.induction_on with
  | _ u => exact ⟨QuotientGroup.mk u, rfl⟩

theorem levelMap_self {n : ℕ} (x : Level Λ n) : levelMap le_rfl x = x := by
  induction x using QuotientGroup.induction_on with
  | _ u => rfl

theorem levelMap_trans {l m n : ℕ} (h₁ : l ≤ m) (h₂ : m ≤ n) (x : Level Λ n) :
    levelMap h₁ (levelMap h₂ x) = levelMap (h₁.trans h₂) x := by
  induction x using QuotientGroup.induction_on with
  | _ u => rw [levelMap_mk, levelMap_mk, levelMap_mk]

/-- The unit `1 + v` for a series `v` of degree `n + 1`. -/
noncomputable def oneAdd (n : ℕ) (v : FreeAlgebra.gradedPart ℚ Λ (n + 1)) : (Series Λ)ˣ :=
  (isUnit_of_component_zero_eq_one (1 + ofHomogeneous (FreeAlgebra.gradedPart ℚ Λ) (n + 1) v) (by
    rw [map_add, component_zero_one, component_ofHomogeneous, if_neg (by omega), add_zero])).unit

theorem coe_oneAdd (n : ℕ) (v : FreeAlgebra.gradedPart ℚ Λ (n + 1)) :
    (oneAdd n v : Series Λ) = 1 + ofHomogeneous (FreeAlgebra.gradedPart ℚ Λ) (n + 1) v :=
  IsUnit.unit_spec _

/-- Two units with one class differ in high degree only. -/
theorem mk_eq_mk_iff {n : ℕ} {a b : (Series Λ)ˣ} :
    (QuotientGroup.mk a : Level Λ n) = QuotientGroup.mk b ↔
      (a : Series Λ) - b ∈ degreeGE (FreeAlgebra.gradedPart ℚ Λ) (n + 1) := by
  rw [QuotientGroup.eq, mem_truncKer, Units.val_mul]
  constructor <;> intro h
  · have h' := neg_mem (mul_mem_degreeGE_left (a : Series Λ) h)
    rwa [mul_sub, mul_one, Units.mul_inv_cancel_left, neg_sub] at h'
  · have h' := neg_mem (mul_mem_degreeGE_left ((a⁻¹ : (Series Λ)ˣ) : Series Λ) h)
    rwa [mul_sub, Units.inv_mul, neg_sub] at h'

/-- The space of degree `n + 1` in the level `n + 1`. -/
noncomputable def levelKappa (n : ℕ) :
    Multiplicative (FreeAlgebra.gradedPart ℚ Λ (n + 1)) →* Level Λ (n + 1) :=
  MonoidHom.mk' (fun v => QuotientGroup.mk (oneAdd n v.toAdd)) fun v w => by
    rw [← QuotientGroup.mk_mul, mk_eq_mk_iff, Units.val_mul, coe_oneAdd, coe_oneAdd, coe_oneAdd,
      toAdd_mul, map_add]
    have h := neg_mem (degreeGE_antitone (FreeAlgebra.gradedPart ℚ Λ)
      (show n + 1 + 1 ≤ n + 1 + (n + 1) by omega) (mul_mem_degreeGE
        (ofHomogeneous_mem_degreeGE (n + 1) v.toAdd)
        (ofHomogeneous_mem_degreeGE (n + 1) w.toAdd)))
    convert h using 1
    rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one]
    abel

theorem levelKappa_apply (n : ℕ) (v : FreeAlgebra.gradedPart ℚ Λ (n + 1)) :
    levelKappa n (.ofAdd v) = QuotientGroup.mk (oneAdd n v) := rfl

theorem levelKappa_injective (n : ℕ) : Function.Injective (levelKappa (Λ := Λ) n) := fun v w h => by
  have h' := (mk_eq_mk_iff.1 h)
  rw [coe_oneAdd, coe_oneAdd, add_sub_add_left_eq_sub, ← map_sub, mem_degreeGE] at h'
  have h'' := h' (n + 1) (Nat.lt_succ_self _)
  rw [component_ofHomogeneous_self] at h''
  exact Multiplicative.toAdd.injective (sub_eq_zero.1 (Subtype.ext h''))

/-- **The kernel** of the map from one level to the one below. -/
theorem levelMap_eq_one_iff (n : ℕ) (x : Level Λ (n + 1)) :
    levelMap n.le_succ x = 1 ↔ x ∈ (levelKappa n).range := by
  induction x using QuotientGroup.induction_on with
  | _ u =>
    rw [levelMap_mk, ← QuotientGroup.mk_one, mk_eq_mk_iff, Units.val_one, MonoidHom.mem_range]
    constructor
    · intro h
      let c : FreeAlgebra.gradedPart ℚ Λ (n + 1) :=
        ⟨component _ (n + 1) ((u : Series Λ) - 1), component_mem _ _⟩
      refine ⟨.ofAdd c, ?_⟩
      rw [levelKappa_apply, mk_eq_mk_iff, coe_oneAdd, mem_degreeGE]
      intro d hd
      rw [show (1 : Series Λ) + ofHomogeneous _ (n + 1) c - u =
        ofHomogeneous _ (n + 1) c - ((u : Series Λ) - 1) by abel, map_sub,
        component_ofHomogeneous]
      rcases eq_or_ne d (n + 1) with rfl | hne
      · rw [if_pos rfl, sub_self]
      · rw [if_neg hne, mem_degreeGE.1 h d (by omega), sub_zero]
    · rintro ⟨v, hv⟩
      change QuotientGroup.mk (oneAdd n v.toAdd) = _ at hv
      have h1 := degreeGE_antitone _ (show n + 1 ≤ n + 1 + 1 by omega) (mk_eq_mk_iff.1 hv)
      rw [coe_oneAdd] at h1
      have h2 := sub_mem (ofHomogeneous_mem_degreeGE (n + 1) v.toAdd)
        h1
      convert h2 using 1
      abel

/-- The space of the next degree is central. -/
theorem levelKappa_commute (n : ℕ) (v : Multiplicative (FreeAlgebra.gradedPart ℚ Λ (n + 1)))
    (x : Level Λ (n + 1)) : Commute (levelKappa n v) x := by
  induction x using QuotientGroup.induction_on with
  | _ u =>
    show QuotientGroup.mk (oneAdd n v.toAdd) * QuotientGroup.mk u =
      QuotientGroup.mk u * QuotientGroup.mk (oneAdd n v.toAdd)
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, mk_eq_mk_iff, Units.val_mul,
      Units.val_mul, coe_oneAdd]
    set a := ofHomogeneous (FreeAlgebra.gradedPart ℚ Λ) (n + 1) v.toAdd
    obtain ⟨r, hr⟩ : ∃ r : ℚ, algebraMap ℚ (FreeAlgebra ℚ Λ) r =
        component (FreeAlgebra.gradedPart ℚ Λ) 0 (u : Series Λ) := by
      have h := component_mem 0 (u : Series Λ)
      rw [FreeAlgebra.gradedPart, pow_zero, Submodule.mem_one] at h
      exact h
    set u' : Series Λ := (u : Series Λ) - algebraMap ℚ (Series Λ) r
    have hu' : u' ∈ degreeGE (FreeAlgebra.gradedPart ℚ Λ) 1 := by
      rw [mem_degreeGE]
      intro d hd
      obtain rfl : d = 0 := by omega
      rw [map_sub, component_algebraMap, if_pos rfl, hr, sub_self]
    have e : (1 + a) * (u : Series Λ) - u * (1 + a) = a * u' - u' * a := by
      have hc := Algebra.commutes r a
      simp only [u', mul_sub, sub_mul, mul_add, add_mul, one_mul, mul_one, hc]
      abel
    rw [e]
    refine sub_mem ?_ ?_
    · exact mul_mem_degreeGE (ofHomogeneous_mem_degreeGE _ _) hu'
    · have h := mul_mem_degreeGE hu' (ofHomogeneous_mem_degreeGE (n + 1) v.toAdd)
      rwa [add_comm 1] at h

variable (Λ) in
/-- A variable, in the space of degree `1`. -/
noncomputable def variableOne (l : Λ) : FreeAlgebra.gradedPart ℚ Λ 1 :=
  ⟨FreeAlgebra.ι ℚ l, FreeGroup.ι_mem_gradedPart_one ℚ Λ l⟩

theorem linearIndependent_variableOne : LinearIndependent ℚ (variableOne Λ) := by
  classical
  refine linearIndependent_iff.2 fun c hc => Finsupp.ext fun l => ?_
  have h := congrArg (FreeAlgebra.lift ℚ fun m => if m = l then (1 : ℚ) else 0)
    (congrArg Subtype.val hc)
  simpa [variableOne, Finsupp.linearCombination_apply, Finsupp.sum, eq_comm] using h

section Detection

variable {X : Type v} (φ : FreeGroup X →* (Series Λ)ˣ)

/-- The extension of a homomorphism into the units to the group algebra. -/
noncomputable def extend : MonoidAlgebra ℚ (FreeGroup X) →ₐ[ℚ] Series Λ :=
  MonoidAlgebra.lift ℚ (Series Λ) (FreeGroup X) ((Units.coeHom (Series Λ)).comp φ)

theorem extend_single (g : FreeGroup X) :
    extend φ (MonoidAlgebra.single g 1) = (φ g : Series Λ) := by
  simp [extend, MonoidAlgebra.lift_single]

variable (hgen : ∀ x, (φ (FreeGroup.of x) : Series Λ) - 1 ∈
  degreeGE (FreeAlgebra.gradedPart ℚ Λ) 1)
include hgen

/-- The values have constant term `1`. -/
theorem component_zero_eq_one (g : FreeGroup X) :
    component (FreeAlgebra.gradedPart ℚ Λ) 0 (φ g : Series Λ) = 1 := by
  induction g using FreeGroup.induction_on with
  | C1 => rw [map_one, Units.val_one, component_zero_one]
  | of x =>
    have h := mem_degreeGE.1 (hgen x) 0 Nat.one_pos
    rwa [map_sub, component_zero_one, sub_eq_zero] at h
  | inv_of x ih =>
    have h := component_zero_mul ((φ (FreeGroup.of x))⁻¹ : (Series Λ)ˣ)
      (φ (FreeGroup.of x) : Series Λ)
    rw [Units.inv_mul, component_zero_one, ih, mul_one] at h
    rw [map_inv, ← h]
  | mul a b iha ihb =>
    rw [map_mul, Units.val_mul, component_zero_mul, iha, ihb, one_mul]

/-- The powers of the augmentation ideal go into the terms of high degree. -/
theorem extend_mem_degreeGE (i : ℕ) (y : MonoidAlgebra ℚ (FreeGroup X))
    (hy : y ∈ GroupAlgebra.augPow ℚ (FreeGroup X) i) :
    extend φ y ∈ degreeGE (FreeAlgebra.gradedPart ℚ Λ) i := by
  have hlin : ∀ y, component (FreeAlgebra.gradedPart ℚ Λ) 0 (extend φ y) =
      algebraMap ℚ (FreeAlgebra ℚ Λ) (GroupAlgebra.aug ℚ (FreeGroup X) y) := fun y => by
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
    | single g r =>
      rw [GroupAlgebra.aug_single, show MonoidAlgebra.single g r =
        r • MonoidAlgebra.single g (1 : ℚ) by simp, map_smul, extend_single, map_smul,
        component_zero_eq_one φ hgen, Algebra.algebraMap_eq_smul_one]
  induction i generalizing y with
  | zero => rw [degreeGE_zero]; exact Submodule.mem_top
  | succ i ih =>
    rw [GroupAlgebra.augPow_succ] at hy
    refine Submodule.mul_induction_on hy (fun a ha b hb => ?_) fun a b ha hb => ?_
    · rw [map_mul, add_comm i 1]
      refine mul_mem_degreeGE ?_ (ih b hb)
      rw [mem_degreeGE]
      intro j hj
      obtain rfl : j = 0 := by omega
      rw [hlin, GroupAlgebra.mem_augSub.1 ha, map_zero]
    · rw [map_add]; exact add_mem ha hb

variable {f : X → FreeAlgebra ℚ Λ} (hone : ∀ x, component (FreeAlgebra.gradedPart ℚ Λ) 1
  (φ (FreeGroup.of x) : Series Λ) = f x)
include hone

/-- In the lowest degree the extension is the substitution of the variables. -/
theorem extend_taylor (i : ℕ) (a : FreeAlgebra ℚ X) (ha : a ∈ FreeAlgebra.gradedPart ℚ X i) :
    extend φ (FreeGroup.taylor ℚ X a) ∈ degreeGE (FreeAlgebra.gradedPart ℚ Λ) i ∧
      component (FreeAlgebra.gradedPart ℚ Λ) i (extend φ (FreeGroup.taylor ℚ X a)) =
        FreeAlgebra.lift ℚ f a := by
  induction i generalizing a with
  | zero =>
    rw [FreeAlgebra.gradedPart, pow_zero, Submodule.mem_one] at ha
    obtain ⟨r, rfl⟩ := ha
    refine ⟨by rw [degreeGE_zero]; exact Submodule.mem_top, ?_⟩
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, component_algebraMap, if_pos rfl]
  | succ i ih =>
    rw [FreeAlgebra.gradedPart, pow_succ'] at ha
    refine Submodule.mul_induction_on ha (fun p hp b hb => ?_) fun p b hp hb => ?_
    · have hp' : extend φ (FreeGroup.taylor ℚ X p) ∈ degreeGE (FreeAlgebra.gradedPart ℚ Λ) 1 ∧
          component (FreeAlgebra.gradedPart ℚ Λ) 1 (extend φ (FreeGroup.taylor ℚ X p)) =
            FreeAlgebra.lift ℚ f p := by
        induction hp using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨x, rfl⟩ := hy
          rw [FreeGroup.taylor_ι, map_sub, extend_single, map_one]
          refine ⟨hgen x, ?_⟩
          rw [map_sub, hone x, component_one, if_neg one_ne_zero, sub_zero,
            FreeAlgebra.lift_ι_apply]
        | zero => simp only [map_zero, zero_mem, true_and]
        | add y y' _ _ hy hy' =>
          exact ⟨by rw [map_add, map_add]; exact add_mem hy.1 hy'.1,
            by rw [map_add, map_add, map_add, map_add, hy.2, hy'.2]⟩
        | smul r y _ hy =>
          exact ⟨by rw [map_smul, map_smul]; exact Submodule.smul_mem _ r hy.1,
            by rw [map_smul, map_smul, map_smul, map_smul, hy.2]⟩
      obtain ⟨hb1, hb2⟩ := ih b hb
      refine ⟨by rw [map_mul, map_mul, add_comm i 1]; exact mul_mem_degreeGE hp'.1 hb1, ?_⟩
      rw [map_mul (FreeGroup.taylor ℚ X), map_mul (extend φ), component_mul,
        Finset.sum_eq_single (1, i)]
      · rw [hp'.2, hb2, map_mul]
      · rintro ⟨j, l⟩ hjl hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hjl
        change j + l = i + 1 at hjl
        rcases Nat.lt_or_ge j 1 with hj | hj
        · rw [mem_degreeGE.1 hp'.1 j hj, zero_mul]
        · have : l < i := by
            rcases Nat.lt_or_ge 1 j with h | h
            · omega
            · exact absurd (Prod.ext (by omega) (by omega) : (j, l) = (1, i)) hne
          rw [mem_degreeGE.1 hb1 l this, mul_zero]
      · intro h
        exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (add_comm 1 i)) h
    · exact ⟨by rw [map_add, map_add]; exact add_mem hp.1 hb.1,
        by rw [map_add, map_add, map_add, map_add, hp.2, hb.2]⟩

end Detection

/-- Substituting independent combinations of the variables is injective. -/
theorem substitute_injective {X : Type v} {f : X → FreeAlgebra.gradedPart ℚ Λ 1}
    (hf : LinearIndependent ℚ f) :
    Function.Injective (FreeAlgebra.lift ℚ fun x => (f x : FreeAlgebra ℚ Λ)) := by
  obtain ⟨G, hG⟩ := LinearMap.exists_extend
    ((Finsupp.linearCombination ℚ (FreeAlgebra.ι ℚ : X → FreeAlgebra ℚ X)).comp hf.repr)
  set Φ := FreeAlgebra.lift ℚ fun l => G (variableOne Λ l)
  have hΦ : ∀ y : FreeAlgebra.gradedPart ℚ Λ 1, Φ (y : FreeAlgebra ℚ Λ) = G y := fun ⟨y, hy⟩ => by
    have hy' := hy
    rw [FreeAlgebra.gradedPart, pow_one] at hy'
    induction hy' using Submodule.span_induction with
    | mem z hz => obtain ⟨l, rfl⟩ := hz; exact FreeAlgebra.lift_ι_apply _ _
    | zero => exact (map_zero Φ).trans (map_zero G).symm
    | add z z' hz hz' ihz ihz' =>
      rw [← pow_one (Submodule.span ℚ _)] at hz hz'
      exact (map_add Φ z z').trans ((congrArg₂ (· + ·) (ihz hz) (ihz' hz')).trans
        (map_add G ⟨z, hz⟩ ⟨z', hz'⟩).symm)
    | smul r z hz ihz =>
      rw [← pow_one (Submodule.span ℚ _)] at hz
      exact (map_smul Φ r z).trans ((congrArg (r • ·) (ihz hz)).trans
        (map_smul G r ⟨z, hz⟩).symm)
  refine Function.LeftInverse.injective (g := Φ) fun a => ?_
  have h : Φ.comp (FreeAlgebra.lift ℚ fun x => (f x : FreeAlgebra ℚ Λ)) = AlgHom.id ℚ _ :=
    FreeAlgebra.hom_ext (funext fun x => by
      have h' := DFunLike.congr_fun hG ⟨f x, Submodule.subset_span ⟨x, rfl⟩⟩
      rw [Function.comp_apply, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply, hΦ]
      refine h'.trans ?_
      rw [LinearMap.comp_apply, hf.repr_eq_single x _ rfl, Finsupp.linearCombination_single,
        one_smul]
      rfl)
  exact DFunLike.congr_fun h a

/-- **Detection.**  An element of a free group is seen at some level by every homomorphism that
sends the generators to independent combinations of the variables up to higher terms. -/
theorem exists_forall_ne_one {X : Type v} {k : FreeGroup X} (hk : k ≠ 1)
    {f : X → FreeAlgebra.gradedPart ℚ Λ 1} (hf : LinearIndependent ℚ f) :
    ∃ (n : ℕ) (hn : 1 ≤ n), ∀ ψ : FreeGroup X →* Level Λ n,
      (∀ x, levelMap hn (ψ (FreeGroup.of x)) = levelKappa 0 (.ofAdd (f x))) → ψ k ≠ 1 := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · exact absurd (Subsingleton.elim k 1) hk
  set z : MonoidAlgebra ℚ (FreeGroup X) := MonoidAlgebra.single k 1 - 1 with hzdef
  have hz : FreeGroup.magnusAlg ℚ X z ≠ 0 := fun h => hk <| FreeGroup.magnus_injective ℚ X <| by
    refine Units.ext ?_
    rw [hzdef, map_sub, FreeGroup.magnusAlg_single, one_smul, map_one, sub_eq_zero] at h
    rw [h, map_one, Units.val_one]
  have hex : ∃ d, component (FreeAlgebra.gradedPart ℚ X) d (FreeGroup.magnusAlg ℚ X z) ≠ 0 := by
    by_contra! h
    exact hz (GradedCompletion.ext fun d => by rw [h, map_zero])
  set d := Nat.find hex
  set c := component (FreeAlgebra.gradedPart ℚ X) d (FreeGroup.magnusAlg ℚ X z) with hcdef
  have hc : c ≠ 0 := Nat.find_spec hex
  have hlow : ∀ i < d, component (FreeAlgebra.gradedPart ℚ X) i (FreeGroup.magnusAlg ℚ X z) = 0 :=
    fun i hi => not_not.1 (Nat.find_min hex hi)
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.2 fun h0 => hc <| by
    rw [hcdef, h0, FreeGroup.component_zero_magnusAlg, hzdef, map_sub, GroupAlgebra.aug_single,
      map_one, sub_self, map_zero]
  refine ⟨d, hd, fun ψ hψ hone => ?_⟩
  obtain ⟨u, hu⟩ : ∃ u : X → (Series Λ)ˣ, ∀ x, QuotientGroup.mk (u x) = ψ (FreeGroup.of x) :=
    Classical.skolem.1 fun x => QuotientGroup.mk_surjective (ψ (FreeGroup.of x))
  set φ := FreeGroup.lift u
  have hφψ : (QuotientGroup.mk' (truncKer Λ d)).comp φ = ψ := FreeGroup.ext_hom _ _ fun x => by
    simp [φ, hu]
  have hgen : ∀ x, (φ (FreeGroup.of x) : Series Λ) - 1 ∈
      degreeGE (FreeAlgebra.gradedPart ℚ Λ) 1 ∧
      component (FreeAlgebra.gradedPart ℚ Λ) 1 (φ (FreeGroup.of x) : Series Λ) =
        f x := fun x => by
    have h := hψ x
    rw [← hu, levelMap_mk, levelKappa_apply, mk_eq_mk_iff, coe_oneAdd, mem_degreeGE] at h
    rw [show φ (FreeGroup.of x) = u x from FreeGroup.lift_apply_of]
    constructor
    · rw [mem_degreeGE]
      intro i hi
      obtain rfl : i = 0 := by omega
      have h0 := h 0 (by omega)
      rw [map_sub, map_add, component_ofHomogeneous, if_neg (by omega), add_zero] at h0
      rw [map_sub, h0]
    · have h1 := h 1 (by omega)
      rw [map_sub, map_add, component_ofHomogeneous, if_pos rfl, sub_eq_zero] at h1
      rw [h1, component_one, if_neg one_ne_zero, zero_add]
  have hy : z - FreeGroup.taylor ℚ X c ∈ GroupAlgebra.augPow ℚ (FreeGroup X) (d + 1) := by
    have h := FreeGroup.truncTaylor_magnusAlg ℚ X (d + 1) z
    rw [FreeGroup.truncTaylor, GradedCompletion.truncEval_apply, Finset.sum_range_succ,
      Finset.sum_eq_zero fun i hi => by rw [hlow i (Finset.mem_range.1 hi), map_zero],
      zero_add, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq] at h
    rw [← MonoidAlgebra.augmentationIdeal_pow_restrictScalars]
    have h' := neg_mem h
    rwa [neg_sub] at h'
  have h1 := mem_degreeGE.1 (extend_mem_degreeGE φ (fun x => (hgen x).1) (d + 1) _ hy) d
    (Nat.lt_succ_self _)
  rw [map_sub, map_sub, (extend_taylor φ (fun x => (hgen x).1) (fun x => (hgen x).2) d c
    (component_mem _ _)).2, sub_eq_zero] at h1
  have h2 : component (FreeAlgebra.gradedPart ℚ Λ) d (extend φ z) = 0 := by
    rw [← hφψ, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
      mem_truncKer] at hone
    rw [hzdef, map_sub (extend φ), extend_single, map_one]
    exact mem_degreeGE.1 hone d (Nat.lt_succ_self _)
  rw [h2] at h1
  exact hc (substitute_injective hf (h1.symm.trans (map_zero _).symm))

end Manifold3.CyclicSurgery.Tower
