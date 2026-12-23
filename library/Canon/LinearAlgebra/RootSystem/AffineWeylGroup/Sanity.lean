import Canon.LinearAlgebra.RootSystem.AffineWeylGroup

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

/-- The defining formula: `s_{β,m}(λ) = λ - (⟨λ, β^∨⟩ - m) β`. -/
theorem affineReflection_apply_eq_sub (i : ι) (m : ℤ) (x : M) :
    P.affineReflection i m x = x - (P.coroot' i x - m) • P.root i := by
  rw [affineReflection_apply, reflection_apply, sub_smul, Int.cast_smul_eq_zsmul]
  abel

/-- `s_{β,m}` fixes every point of the hyperplane `⟨λ, β^∨⟩ = m`. -/
theorem affineReflection_apply_of_coroot'_eq (i : ι) (m : ℤ) (x : M) (h : P.coroot' i x = m) :
    P.affineReflection i m x = x := by
  rw [affineReflection_apply_eq_sub, h, sub_self, zero_smul, sub_zero]

/-- `s_{β,m}` is an involution. -/
theorem affineReflection_mul_self (i : ι) (m : ℤ) :
    P.affineReflection i m * P.affineReflection i m = 1 := by
  ext x
  simp only [AffineEquiv.coe_mul, Function.comp_apply, AffineEquiv.coe_one, id_eq,
    affineReflection_apply, map_add, map_zsmul, reflection_apply_self, reflection_same]
  rw [smul_neg]
  abel

/-- `s_{β,0}` is the linear reflection `s_β` of Mathlib. -/
theorem affineReflection_zero (i : ι) :
    P.affineReflection i 0 = (P.reflection i).toAffineEquiv := by
  ext x
  simp

/-- `s_{β,m} s_{β,0}` is the translation by `m β`. -/
private theorem affineReflection_mul_affineReflection_zero (i : ι) (m : ℤ) :
    P.affineReflection i m * P.affineReflection i 0 = AffineEquiv.constVAdd R M (m • P.root i) := by
  ext x
  simp [reflection_same, vadd_eq_add]

/-- The translation by `m β` (`β` a root, `m ∈ ℤ`) lies in the affine Weyl group `W_a`. -/
theorem constVAdd_mem_affineWeylGroup (i : ι) (m : ℤ) :
    AffineEquiv.constVAdd R M (m • P.root i) ∈ P.affineWeylGroup := by
  rw [← affineReflection_mul_affineReflection_zero]
  exact mul_mem (Subgroup.subset_closure ⟨(i, m), rfl⟩) (Subgroup.subset_closure ⟨(i, 0), rfl⟩)

/-- Every linear reflection `s_β` lies in the affine Weyl group `W_a`. -/
theorem reflection_mem_affineWeylGroup (i : ι) :
    (P.reflection i).toAffineEquiv ∈ P.affineWeylGroup := by
  rw [← affineReflection_zero]
  exact Subgroup.subset_closure ⟨(i, 0), rfl⟩

/-- `W_1 = W_a`. -/
theorem affineWeylGroupLevel_one : P.affineWeylGroupLevel 1 = P.affineWeylGroup := by
  simp [affineWeylGroupLevel, affineWeylGroup]

/-- The translation by `m p β` lies in `W_p`. -/
theorem constVAdd_mem_affineWeylGroupLevel (p : ℤ) (i : ι) (m : ℤ) :
    AffineEquiv.constVAdd R M ((m * p) • P.root i) ∈ P.affineWeylGroupLevel p := by
  rw [← affineReflection_mul_affineReflection_zero]
  refine mul_mem (Subgroup.subset_closure ⟨(i, m), rfl⟩) ?_
  exact Subgroup.subset_closure (Set.mem_range.mpr ⟨(i, 0), by simp⟩)

/-- The linear reflections preserve the lattice `p ℤR` spanned by the `p β`. -/
private theorem reflection_mem_closure (p : ℤ) (i : ι) {x : M}
    (hx : x ∈ AddSubgroup.closure (Set.range fun j ↦ p • P.root j)) :
    P.reflection i x ∈ AddSubgroup.closure (Set.range fun j ↦ p • P.root j) := by
  induction hx using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    rw [map_zsmul, ← root_reflectionPerm]
    exact AddSubgroup.subset_closure ⟨_, rfl⟩
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | neg y _ hy => rw [map_neg]; exact neg_mem hy

/-- Every element of `W_p` maps the lattice `p ℤR` into itself. -/
private theorem affineWeylGroupLevel_apply_mem (p : ℤ) {w : M ≃ᵃ[R] M}
    (hw : w ∈ P.affineWeylGroupLevel p) {x : M}
    (hx : x ∈ AddSubgroup.closure (Set.range fun j ↦ p • P.root j)) :
    w x ∈ AddSubgroup.closure (Set.range fun j ↦ p • P.root j) := by
  have gen : ∀ (i : ι) (m : ℤ) (y : M),
      y ∈ AddSubgroup.closure (Set.range fun j ↦ p • P.root j) →
      P.affineReflection i (m * p) y ∈ AddSubgroup.closure (Set.range fun j ↦ p • P.root j) := by
    intro i m y hy
    rw [affineReflection_apply, mul_zsmul]
    exact add_mem
      (zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self (f := fun j ↦ p • P.root j) i)) _)
      (P.reflection_mem_closure p i hy)
  induction hw using Subgroup.closure_induction'' generalizing x with
  | mem g hg => obtain ⟨⟨i, m⟩, rfl⟩ := hg; exact gen i m x hx
  | inv_mem g hg =>
    obtain ⟨⟨i, m⟩, rfl⟩ := hg
    rw [inv_eq_of_mul_eq_one_right (P.affineReflection_mul_self i (m * p))]
    exact gen i m x hx
  | one => exact hx
  | mul g h _ _ hg hh => exact hg (hh hx)

/-- Every element of `W_p` maps `0` into the lattice `p ℤR` spanned by the `p β`. -/
theorem affineWeylGroupLevel_apply_zero_mem (p : ℤ) (w : M ≃ᵃ[R] M)
    (hw : w ∈ P.affineWeylGroupLevel p) :
    w 0 ∈ AddSubgroup.closure (Set.range fun j ↦ p • P.root j) :=
  P.affineWeylGroupLevel_apply_mem p hw (zero_mem _)

/-- Every element of `W_a` maps `0` into the root lattice `ℤR`. -/
theorem affineWeylGroup_apply_zero_mem (w : M ≃ᵃ[R] M) (hw : w ∈ P.affineWeylGroup) :
    w 0 ∈ AddSubgroup.closure (Set.range P.root) := by
  rw [← affineWeylGroupLevel_one] at hw
  simpa using P.affineWeylGroupLevel_apply_zero_mem 1 w hw

/-- `W_p` is the set of all finite products of the generators `s_{β,mp}`: an affine automorphism
lies in `P.affineWeylGroupLevel p` exactly when it is the product of a list of them (the empty
list giving `1`). No inverses are needed, each `s_{β,mp}` being an involution. So Mathlib's
`Subgroup.closure` (the least subgroup containing the set) in the body of `affineWeylGroupLevel`
is the source's ⸤generated by⸥.
Catalogue: rt-not-affine-weyl-group. -/
theorem mem_affineWeylGroupLevel_iff_exists_list_prod (p : ℤ) (w : M ≃ᵃ[R] M) :
    w ∈ P.affineWeylGroupLevel p ↔
      ∃ l : List (ι × ℤ), w = (l.map fun im ↦ P.affineReflection im.1 (im.2 * p)).prod := by
  constructor
  · intro hw
    induction hw using Subgroup.closure_induction'' with
    | mem g hg =>
      obtain ⟨⟨i, m⟩, rfl⟩ := hg
      exact ⟨[(i, m)], by simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one]⟩
    | inv_mem g hg =>
      obtain ⟨⟨i, m⟩, rfl⟩ := hg
      refine ⟨[(i, m)], ?_⟩
      rw [inv_eq_of_mul_eq_one_right (P.affineReflection_mul_self i (m * p))]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    | one => exact ⟨[], by simp only [List.map_nil, List.prod_nil]⟩
    | mul g h _ _ hg hh =>
      obtain ⟨l₁, rfl⟩ := hg
      obtain ⟨l₂, rfl⟩ := hh
      exact ⟨l₁ ++ l₂, by rw [List.map_append, List.prod_append]⟩
  · rintro ⟨l, rfl⟩
    refine list_prod_mem fun g hg ↦ ?_
    obtain ⟨im, -, rfl⟩ := List.mem_map.mp hg
    exact Subgroup.subset_closure ⟨im, rfl⟩

/-- `W_a` is the set of all finite products of affine reflections `s_{β,m}`, `β` a root, `m ∈ ℤ`:
an affine automorphism lies in `P.affineWeylGroup` exactly when it is the product of a list of
them (the empty list giving `1`). This matches the source's description of `W_a` in terms of
these reflections (AJS, Basic Notations, p. 11), so Mathlib's `Subgroup.closure` in the body of
`affineWeylGroup` has the source's meaning.
Catalogue: rt-def-affine-weyl-group-4. -/
theorem mem_affineWeylGroup_iff_exists_list_prod (w : M ≃ᵃ[R] M) :
    w ∈ P.affineWeylGroup ↔
      ∃ l : List (ι × ℤ), w = (l.map fun im ↦ P.affineReflection im.1 im.2).prod := by
  rw [← affineWeylGroupLevel_one, mem_affineWeylGroupLevel_iff_exists_list_prod]
  simp only [mul_one]

end RootPairing

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- A set containing the simple reflections and stable under conjugation by them contains every
reflection. -/
private theorem mem_of_isReflection {X : Set W} (hs : ∀ i, cs.simple i ∈ X)
    (hc : ∀ i, ∀ t ∈ X, cs.simple i * t * cs.simple i ∈ X) {t : W} (ht : cs.IsReflection t) :
    t ∈ X := by
  obtain ⟨w, i, rfl⟩ := ht
  induction w using cs.simple_induction_left with
  | one => simpa using hs i
  | mul_simple_left w j h =>
    have e : cs.simple j * w * cs.simple i * (cs.simple j * w)⁻¹ =
        cs.simple j * (w * cs.simple i * w⁻¹) * cs.simple j := by
      simp only [mul_inv_rev, inv_simple, mul_assoc]
    rw [e]
    exact hc j _ h

end CoxeterSystem

section reflectionRatio

open CoxeterSystem

/-- Type `A₂` (`W ≅ S₃`): three reflections, two simple reflections, `n(W) = 2·3/2² = 3/2`. -/
theorem CoxeterSystem.reflectionRatio_A_two {W : Type*} [Group W] [Finite W]
    (cs : CoxeterSystem (CoxeterMatrix.A 2) W) : cs.reflectionRatio = 3 / 2 := by
  set a := cs.simple 0
  set b := cs.simple 1
  have ha : ∀ x, a * (a * x) = x := fun x ↦ cs.simple_mul_simple_cancel_left 0
  have ha' : a * a = 1 := cs.simple_mul_simple_self 0
  have hb' : b * b = 1 := cs.simple_mul_simple_self 1
  have h' : b * a * b = a * b * a := by
    have h3 : (a * b) ^ 3 = 1 := cs.simple_mul_simple_pow 0 1
    have h : a * b * a * (b * a * b) = 1 := by rw [← h3]; simp [pow_succ, mul_assoc]
    rw [eq_inv_of_mul_eq_one_right h]
    simp [a, b, mul_inv_rev, inv_simple, mul_assoc]
  have hbr : ∀ x, b * (a * (b * x)) = a * (b * (a * x)) := fun x ↦ by
    simpa [mul_assoc] using congrArg (· * x) h'
  have e1 : a * a * a = a := by rw [ha', one_mul]
  have e3 : a * (a * b * a) * a = b := by simp only [mul_assoc, ha, ha', mul_one]
  have e5 : b * b * b = b := by rw [hb', one_mul]
  have e6 : b * (a * b * a) * b = a := by simp only [mul_assoc, hbr, ha, hb', mul_one]
  let f : Fin 2 → Equiv.Perm (Fin 3) := ![Equiv.swap 0 1, Equiv.swap 1 2]
  have hf : (CoxeterMatrix.A 2).IsLiftable f := by
    unfold CoxeterMatrix.IsLiftable
    decide
  let φ := cs.lift ⟨f, hf⟩
  have φa : φ a = Equiv.swap 0 1 := cs.lift_apply_simple hf 0
  have φb : φ b = Equiv.swap 1 2 := cs.lift_apply_simple hf 1
  have hab : a ≠ b := fun h ↦ by have := congrArg φ h; rw [φa, φb] at this; revert this; decide
  have haaba : a ≠ a * b * a := fun h ↦ by
    have := congrArg φ h; rw [map_mul, map_mul, φa, φb] at this; revert this; decide
  have hbaba : b ≠ a * b * a := fun h ↦ by
    have := congrArg φ h; rw [map_mul, map_mul, φa, φb] at this; revert this; decide
  have hX : ∀ i, ∀ t ∈ ({a, b, a * b * a} : Set W),
      cs.simple i * t * cs.simple i ∈ ({a, b, a * b * a} : Set W) := by
    rw [Fin.forall_fin_two]
    constructor
    · intro t ht
      change a * t * a ∈ _
      rcases ht with rfl | rfl | rfl
      · rw [e1]; simp
      · simp
      · rw [e3]; simp
    · intro t ht
      change b * t * b ∈ _
      rcases ht with rfl | rfl | rfl
      · rw [h']; simp
      · rw [e5]; simp
      · rw [e6]; simp
  have hT : {t : W | cs.IsReflection t} = {a, b, a * b * a} := by
    ext t
    constructor
    · intro ht
      exact cs.mem_of_isReflection (X := {a, b, a * b * a})
        (Fin.forall_fin_two.mpr ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩) hX ht
    · rintro (rfl | rfl | rfl)
      · exact cs.isReflection_simple 0
      · exact cs.isReflection_simple 1
      · exact ⟨cs.simple 0, 1, by rw [inv_simple]⟩
  have hS : Set.range cs.simple = {a, b} := by
    ext t
    simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact or_congr eq_comm eq_comm
  have cT : Nat.card {t : W // cs.IsReflection t} = 3 := by
    change Nat.card {t : W | cs.IsReflection t} = 3
    rw [hT, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem (by simp [hab, haaba]),
      Set.ncard_pair hbaba]
  have cS : Nat.card (Set.range cs.simple) = 2 := by
    rw [hS, Nat.card_coe_set_eq, Set.ncard_pair hab]
  rw [reflectionRatio, cT, cS]
  norm_num

/-- Type `A₁` (`W ≅ ℤ/2`): one reflection, one simple reflection, `n(W) = 2`. -/
theorem CoxeterSystem.reflectionRatio_A_one {W : Type*} [Group W] [Finite W]
    (cs : CoxeterSystem (CoxeterMatrix.A 1) W) : cs.reflectionRatio = 2 := by
  have hT : {t : W | cs.IsReflection t} = {cs.simple 0} := by
    ext t
    constructor
    · intro ht
      refine cs.mem_of_isReflection (X := {cs.simple 0}) (fun i ↦ ?_) (fun i t ht ↦ ?_) ht
      · fin_cases i; simp
      · fin_cases i; rw [Set.mem_singleton_iff.mp ht]; simp
    · rintro rfl; exact cs.isReflection_simple 0
  have hS : Set.range cs.simple = {cs.simple 0} := by
    ext t
    simp only [Set.mem_range, Fin.exists_fin_one, Set.mem_singleton_iff]
    exact eq_comm
  have cT : Nat.card {t : W // cs.IsReflection t} = 1 := by
    change Nat.card {t : W | cs.IsReflection t} = 1
    rw [hT, Nat.card_coe_set_eq, Set.ncard_singleton]
  have cS : Nat.card (Set.range cs.simple) = 1 := by
    rw [hS, Nat.card_coe_set_eq, Set.ncard_singleton]
  rw [reflectionRatio, cT, cS]
  norm_num

/-- The empty Coxeter system (`#S = 0`, `W` trivial) has `n(W) = 0`, the value decided in the
module (division by `0` in `ℚ`). -/
theorem CoxeterSystem.reflectionRatio_of_isEmpty {B W : Type*} [IsEmpty B] [Group W] [Finite W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) : cs.reflectionRatio = 0 := by
  simp [reflectionRatio, Set.range_eq_empty]

end reflectionRatio

namespace RootPairing

/-- Sanity check on a root pairing with `ι = Bool`, `M = ℤ`, `N = ℤ^*`:
`s_{β,1}(0) = 0 - (0 - 1) β = β`. This detects a sign flip of `m` (translation by `-mβ`, which
sends `0` to `-β`). The detection relies on `β ≠ -β`, which the statement does not contain
(informally: `⟨β, β^∨⟩ = 2` gives `β ≠ 0`, and `ℤ` has no 2-torsion; at
`AffineWeylGroupSanity.a1`, `β = 1`).
Catalogue: rt-def-affine-reflection. -/
theorem affineReflection_true_one_zero (P : RootPairing Bool ℤ ℤ (Module.Dual ℤ ℤ)) :
    P.affineReflection true 1 0 = P.root true := by
  simp

/-- The translation by the root `β` lies in `W_a` (for a root pairing with `ι = Bool`, `M = ℤ`).
Catches an affine Weyl group generated by the linear reflections only (every element fixing `0`).
The catch rests on `β ≠ 0`, which the statement does not contain (it holds since
`⟨β, β^∨⟩ = 2`).
Catalogue: rt-def-affine-weyl-group-4. -/
theorem constVAdd_root_true_mem_affineWeylGroup (P : RootPairing Bool ℤ ℤ (Module.Dual ℤ ℤ)) :
    AffineEquiv.constVAdd ℤ ℤ (P.root true) ∈ P.affineWeylGroup := by
  simpa using P.constVAdd_mem_affineWeylGroup true 1

/-- Non-instance: `s_{β,1}` is not in `W_0` (for a root pairing with `ι = Bool`, `M = ℤ`), since
`W_0` fixes `0` and `s_{β,1}(0) = β ≠ 0`. Catches a level `p` that is ignored (`W_p = W_a`).
Catalogue: rt-not-affine-weyl-group. -/
theorem affineReflection_true_one_notMem_affineWeylGroupLevel_zero
    (P : RootPairing Bool ℤ ℤ (Module.Dual ℤ ℤ)) :
    P.affineReflection true 1 ∉ P.affineWeylGroupLevel 0 := by
  intro h
  have h0 := P.affineWeylGroupLevel_apply_zero_mem 0 _ h
  have h2 := P.root_coroot_two true
  simp_all [AddSubgroup.closure_singleton_zero]

end RootPairing

namespace CoxeterSystem

/-- `n(A₂) = 3/2` for every Coxeter system of type `A₂` in `Type`. Catches dividing by
`#S` instead of `#S²` (value `#T ≠ 3/2`) and counting `S` in place of `T` (value `2/#S ≠ 3/2`).
Catalogue: rt-def-invariant-n-weyl-group. -/
theorem reflectionRatio_A_two_of_type :
    ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A 2) W),
      cs.reflectionRatio = 3 / 2 :=
  fun _ _ _ cs ↦ cs.reflectionRatio_A_two

end CoxeterSystem

namespace AffineWeylGroupSanity

/-- The root pairing of type `A₁` on `M = ℤ`, `N = ℤ^*` (paired by evaluation): roots `±1`,
coroots `±2` (twice the identity), each reflection exchanging the two roots. -/
def a1 : RootPairing Bool ℤ ℤ (Module.Dual ℤ ℤ) where
  toLinearMap := Module.Dual.eval ℤ ℤ
  root := ⟨fun b ↦ if b then 1 else -1, by decide⟩
  coroot := ⟨fun b ↦ if b then (2 : ℤ) • LinearMap.id else (-2 : ℤ) • LinearMap.id, by
    intro a b h
    have h1 := LinearMap.congr_fun h 1
    cases a <;> cases b <;> first | rfl | (revert h1; decide)⟩
  root_coroot_two i := by
    cases i <;>
    simp only [Int.reduceNeg, Function.Embedding.coeFn_mk, Bool.false_eq_true, ↓reduceIte, map_neg,
      zsmul_eq_mul, Int.cast_ofNat, neg_smul, LinearMap.neg_apply, Module.Dual.eval_apply,
      Module.End.mul_apply, LinearMap.id_coe, id_eq, Module.End.ofNat_apply, Int.nsmul_eq_mul,
      Nat.cast_ofNat, mul_one, neg_neg]
  reflectionPerm _ := Equiv.swap true false
  reflectionPerm_root i j := by
    cases i <;> cases j <;>
    simp only [Int.reduceNeg, Function.Embedding.coeFn_mk, Bool.false_eq_true, ↓reduceIte, map_neg,
      zsmul_eq_mul, Int.cast_ofNat, neg_smul, LinearMap.neg_apply, Module.Dual.eval_apply,
      Module.End.mul_apply, LinearMap.id_coe, id_eq, Module.End.ofNat_apply, Int.nsmul_eq_mul,
      Nat.cast_ofNat, mul_one, neg_neg, mul_neg, sub_neg_eq_add, Int.reduceAdd,
      Int.reduceSub, Equiv.swap_apply_right, Equiv.swap_apply_left]
  reflectionPerm_coroot i j := by
    cases i <;> cases j <;> ext <;>
    simp only [zsmul_eq_mul, Int.cast_ofNat, Int.reduceNeg, neg_smul, Function.Embedding.coeFn_mk,
      Bool.false_eq_true, ↓reduceIte, map_neg, LinearMap.neg_apply, Module.Dual.eval_apply,
      Module.End.mul_apply, LinearMap.id_coe, id_eq, Module.End.ofNat_apply, Int.nsmul_eq_mul,
      Nat.cast_ofNat, mul_one, neg_neg, smul_neg, sub_neg_eq_add, LinearMap.add_apply,
      LinearMap.sub_apply, Int.reduceMul, Int.reduceAdd, Int.reduceSub, Equiv.swap_apply_right,
      Equiv.swap_apply_left]

example : a1.root true = 1 := rfl

example : a1.root false = -1 := rfl

example : a1.coroot true = (2 : ℤ) • (LinearMap.id : Module.Dual ℤ ℤ) := rfl

example : a1.coroot false = (-2 : ℤ) • (LinearMap.id : Module.Dual ℤ ℤ) := rfl

/-- Non-instance at `A₁`: `W_0 ≠ W_a`, since `s_{β,1}` lies in `W_a` and not in `W_0`.
Catalogue: rt-not-affine-weyl-group. -/
theorem a1_affineWeylGroupLevel_zero_ne : a1.affineWeylGroupLevel 0 ≠ a1.affineWeylGroup := by
  intro h
  apply a1.affineReflection_true_one_notMem_affineWeylGroupLevel_zero
  rw [h]
  exact Subgroup.subset_closure ⟨(true, 1), rfl⟩

/-- The transpositions `s₀ = (0 1)`, `s₁ = (1 2)` of `Fin 3` satisfy the relations of type `A₂`. -/
theorem a2_isLiftable :
    (CoxeterMatrix.A 2).IsLiftable ![Equiv.swap (0 : Fin 3) 1, Equiv.swap 1 2] := by
  unfold CoxeterMatrix.IsLiftable
  decide

end AffineWeylGroupSanity

namespace AffineWeylGroupSanity

/-- Every element of the Coxeter group of type `A₂` is one of `1, a, b, ab, ba, aba`.
It is cited by `a2_lift_injective`, hence by the construction of the model `a2Perm`
(`S₃` as a Coxeter system of type `A₂`), which the propositions `a2Perm_reflectionRatio` and
`AffineWeylGroupFallback.reflectionRatio_ne_fallback` are about. -/
theorem a2_mem_six(w : (CoxeterMatrix.A 2).Group) :
    w ∈ ({1, (CoxeterMatrix.A 2).simple 0, (CoxeterMatrix.A 2).simple 1,
      (CoxeterMatrix.A 2).simple 0 * (CoxeterMatrix.A 2).simple 1,
      (CoxeterMatrix.A 2).simple 1 * (CoxeterMatrix.A 2).simple 0,
      (CoxeterMatrix.A 2).simple 0 * ((CoxeterMatrix.A 2).simple 1 *
        (CoxeterMatrix.A 2).simple 0)} : Set (CoxeterMatrix.A 2).Group) := by
  set cs := (CoxeterMatrix.A 2).toCoxeterSystem
  change w ∈ ({1, cs.simple 0, cs.simple 1, cs.simple 0 * cs.simple 1,
    cs.simple 1 * cs.simple 0, cs.simple 0 * (cs.simple 1 * cs.simple 0)} : Set _)
  set a := cs.simple 0
  set b := cs.simple 1
  have ha : ∀ x, a * (a * x) = x := fun x ↦ cs.simple_mul_simple_cancel_left 0
  have hb : ∀ x, b * (b * x) = x := fun x ↦ cs.simple_mul_simple_cancel_left 1
  have ha' : a * a = 1 := cs.simple_mul_simple_self 0
  have hb' : b * b = 1 := cs.simple_mul_simple_self 1
  have h' : b * (a * b) = a * (b * a) := by
    have h3 : (a * b) ^ 3 = 1 := cs.simple_mul_simple_pow 0 1
    have h : a * b * a * (b * a * b) = 1 := by
      rw [← h3]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    have e := eq_inv_of_mul_eq_one_right h
    simp only [mul_inv_rev, CoxeterSystem.inv_simple, mul_assoc, a, b] at e
    exact e
  have hbr : ∀ x, b * (a * (b * x)) = a * (b * (a * x)) := fun x ↦ by
    simpa only [mul_assoc] using congrArg (· * x) h'
  induction w using cs.simple_induction_left with
  | one => exact Or.inl rfl
  | mul_simple_left w i hw =>
    fin_cases i
    · change a * w ∈ _
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [mul_one, Set.mem_insert_iff, true_or, or_true]
      · simp only [ha', Set.mem_insert_iff, true_or]
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]
      · simp only [ha, Set.mem_insert_iff, true_or, or_true]
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_true]
      · simp only [ha, Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]
    · change b * w ∈ _
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [mul_one, Set.mem_insert_iff, true_or, or_true]
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]
      · simp only [hb', Set.mem_insert_iff, true_or]
      · simp only [h', Set.mem_insert_iff, Set.mem_singleton_iff, or_true]
      · simp only [hb, Set.mem_insert_iff, true_or, or_true]
      · simp only [hbr, ha', mul_one, Set.mem_insert_iff, true_or, or_true]

end AffineWeylGroupSanity

namespace AffineWeylGroupSanity

/-- The map `s₀ ↦ (0 1)`, `s₁ ↦ (1 2)` from the Coxeter group of type `A₂` to `S₃` is injective. -/
theorem a2_lift_injective :
    Function.Injective ((CoxeterMatrix.A 2).toCoxeterSystem.lift ⟨_, a2_isLiftable⟩) := by
  have φa : (CoxeterMatrix.A 2).toCoxeterSystem.lift ⟨_, a2_isLiftable⟩
      ((CoxeterMatrix.A 2).simple 0) = Equiv.swap 0 1 :=
    (CoxeterMatrix.A 2).toCoxeterSystem.lift_apply_simple a2_isLiftable 0
  have φb : (CoxeterMatrix.A 2).toCoxeterSystem.lift ⟨_, a2_isLiftable⟩
      ((CoxeterMatrix.A 2).simple 1) = Equiv.swap 1 2 :=
    (CoxeterMatrix.A 2).toCoxeterSystem.lift_apply_simple a2_isLiftable 1
  refine (injective_iff_map_eq_one _).mpr fun w hw ↦ ?_
  rcases a2_mem_six w with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  all_goals
    exfalso
    simp only [map_mul, φa, φb] at hw
    revert hw
    decide

/-- The map `s₀ ↦ (0 1)`, `s₁ ↦ (1 2)` from the Coxeter group of type `A₂` to `S₃` is
surjective. -/
theorem a2_lift_surjective :
    Function.Surjective ((CoxeterMatrix.A 2).toCoxeterSystem.lift ⟨_, a2_isLiftable⟩) := by
  set cs := (CoxeterMatrix.A 2).toCoxeterSystem
  have φa : cs.lift ⟨_, a2_isLiftable⟩ (cs.simple 0) = Equiv.swap 0 1 :=
    cs.lift_apply_simple a2_isLiftable 0
  have φb : cs.lift ⟨_, a2_isLiftable⟩ (cs.simple 1) = Equiv.swap 1 2 :=
    cs.lift_apply_simple a2_isLiftable 1
  have key : ∀ σ : Equiv.Perm (Fin 3), σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 1 2 ∨
      σ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ σ = Equiv.swap 1 2 * Equiv.swap 0 1 ∨
      σ = Equiv.swap 0 1 * (Equiv.swap 1 2 * Equiv.swap 0 1) := by
    decide
  intro σ
  rcases key σ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, map_one _⟩
  · exact ⟨cs.simple 0, φa⟩
  · exact ⟨cs.simple 1, φb⟩
  · exact ⟨cs.simple 0 * cs.simple 1, by rw [map_mul, φa, φb]⟩
  · exact ⟨cs.simple 1 * cs.simple 0, by rw [map_mul, φa, φb]⟩
  · exact ⟨cs.simple 0 * (cs.simple 1 * cs.simple 0), by rw [map_mul, map_mul, φa, φb]⟩

/-- The symmetric group `S₃ = Equiv.Perm (Fin 3)` as a Coxeter system of type `A₂`, with simple
reflections the transpositions `(0 1)` and `(1 2)`. -/
noncomputable def a2Perm : CoxeterSystem (CoxeterMatrix.A 2) (Equiv.Perm (Fin 3)) :=
  ⟨(MulEquiv.ofBijective _ ⟨a2_lift_injective, a2_lift_surjective⟩).symm⟩

/-- The value `n(A₂) = 3/2` of Lusztig's printed formula, at the Coxeter system `S₃`. The table
of §1.20, p. 19, prints `n(W) = 1 + 1/(n-1)` for type `A_{n-1}`; this is the case `n = 3`.
Catalogue: rt-def-invariant-n-weyl-group. -/
theorem a2Perm_reflectionRatio : a2Perm.reflectionRatio = 3 / 2 :=
  a2Perm.reflectionRatio_A_two

end AffineWeylGroupSanity

namespace AffineWeylGroupFallback

open AffineWeylGroupSanity

/-- Test for `reflectionRatio`: at the Coxeter system `S₃` of type `A₂`
(`AffineWeylGroupSanity.a2Perm`) the guard `(#S : ℚ) ^ 2 ≠ 0` of the division holds (`S` is the
nonempty finite set of the two transpositions `(0 1)`, `(1 2)`) and `n(W) = 3/2`, which is not the
fallback `0` that Lean returns at the empty system.
Catalogue: rt-def-invariant-n-weyl-group. -/
theorem reflectionRatio_ne_fallback :
    (Nat.card (Set.range a2Perm.simple) : ℚ) ^ 2 ≠ 0 ∧ a2Perm.reflectionRatio ≠ 0 := by
  refine ⟨pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨?_, inferInstance⟩)), ?_⟩
  · exact ⟨⟨a2Perm.simple 0, Set.mem_range_self 0⟩⟩
  · rw [a2Perm_reflectionRatio]
    norm_num

end AffineWeylGroupFallback

namespace AffineWeylGroupSanity

/-- On the root lattice of `A₁` (roots `±1`, coroots `±2`) the reflection is `s_{β,m}(x) = m - x`. -/
theorem a1_affineReflection_apply (m x : ℤ) : a1.affineReflection true m x = m - x := by
  simp [RootPairing.affineReflection_apply, RootPairing.reflection_apply, a1]
  ring

/-- On the root lattice of `A₁` the hyperplane of `s_{β,1}` has no lattice point: `s_{β,1}` moves
every element. -/
theorem a1_affineReflection_one_ne (x : ℤ) : a1.affineReflection true 1 x ≠ x := by
  rw [a1_affineReflection_apply]
  omega

/-- The roots of `GL₃` are indexed by the ordered pairs of distinct indices. -/
abbrev GLIndex : Type := {p : Fin 3 × Fin 3 // p.1 ≠ p.2}

/-- The root `ε_i - ε_j` of `GL₃`, a vector of its weight lattice `ℤ³`. -/
def glRoot (p : GLIndex) : Fin 3 → ℤ := Pi.single p.1.1 1 - Pi.single p.1.2 1

/-- The coroot of `ε_i - ε_j`: the functional `λ ↦ λ_i - λ_j` on the weight lattice. -/
def glCoroot (p : GLIndex) : Module.Dual ℤ (Fin 3 → ℤ) :=
  LinearMap.proj (R := ℤ) (φ := fun _ : Fin 3 => ℤ) p.1.1 -
    LinearMap.proj (R := ℤ) (φ := fun _ : Fin 3 => ℤ) p.1.2

theorem glCoroot_apply (p : GLIndex) (x : Fin 3 → ℤ) : glCoroot p x = x p.1.1 - x p.1.2 := rfl

theorem glRoot_apply (p : GLIndex) (k : Fin 3) :
    glRoot p k = (if k = p.1.1 then 1 else 0) - (if k = p.1.2 then 1 else 0) := by
  simp [glRoot, Pi.single_apply]

theorem glRoot_injective : Function.Injective glRoot := by
  intro p q h
  have h' : ∀ k, glRoot p k = glRoot q k := fun k => congrFun h k
  simp only [glRoot_apply] at h'
  obtain ⟨⟨i, j⟩, hp⟩ := p
  obtain ⟨⟨k, l⟩, hq⟩ := q
  simp only [ne_eq] at hp hq h' ⊢
  revert i j k l
  decide

theorem glCoroot_injective : Function.Injective glCoroot := by
  intro p q h
  apply glRoot_injective
  funext k
  have h1 := LinearMap.congr_fun h (Pi.single k 1)
  simp only [glCoroot_apply, Pi.single_apply] at h1
  simp only [glRoot_apply]
  simpa [eq_comm] using h1

/-- The permutation of the roots of `GL₃` induced by the transposition of `i` and `j`. -/
def glPerm (p : GLIndex) : GLIndex ≃ GLIndex :=
  (Equiv.prodCongr (Equiv.swap p.1.1 p.1.2) (Equiv.swap p.1.1 p.1.2)).subtypeEquiv (by simp)

/-- The root datum of `GL₃`: weight lattice `X = ℤ³`, the six roots `ε_i - ε_j`, coroots
`λ ↦ λ_i - λ_j`, paired by evaluation. -/
def gl3 : RootPairing GLIndex ℤ (Fin 3 → ℤ) (Module.Dual ℤ (Fin 3 → ℤ)) where
  toLinearMap := Module.Dual.eval ℤ (Fin 3 → ℤ)
  root := ⟨glRoot, glRoot_injective⟩
  coroot := ⟨glCoroot, glCoroot_injective⟩
  root_coroot_two p := by
    obtain ⟨⟨i, j⟩, hp⟩ := p
    simp only [Function.Embedding.coeFn_mk, Module.Dual.eval_apply, glCoroot_apply, glRoot_apply]
    revert i j
    decide
  reflectionPerm := glPerm
  reflectionPerm_root p q := by
    obtain ⟨⟨i, j⟩, hp⟩ := p
    obtain ⟨⟨k, l⟩, hq⟩ := q
    funext a
    simp only [Function.Embedding.coeFn_mk, Module.Dual.eval_apply, glCoroot_apply, glRoot_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, glPerm, Equiv.subtypeEquiv_apply,
      Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd]
    revert i j k l a
    decide
  reflectionPerm_coroot p q := by
    obtain ⟨⟨i, j⟩, hp⟩ := p
    obtain ⟨⟨k, l⟩, hq⟩ := q
    refine LinearMap.ext fun x => ?_
    simp only [Function.Embedding.coeFn_mk, Module.Dual.eval_apply, glCoroot_apply, glRoot_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, glPerm, Equiv.subtypeEquiv_apply,
      Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd]
    simp only [Equiv.swap_apply_def]
    split_ifs <;> subst_vars <;> ring

/-- The root `α = ε₀ - ε₁` of `GL₃`. -/
def glAlpha : GLIndex := ⟨(0, 1), by decide⟩

/-- On the weight lattice of `GL₃` the affine reflection at `β = ε_i - ε_j` is the source's
`s_{β,m}(λ) = λ - ((λ, β^∨) - m) β`, with `(λ, β^∨) = λ_i - λ_j`. -/
theorem gl3_affineReflection_apply (p : GLIndex) (m : ℤ) (x : Fin 3 → ℤ) :
    gl3.affineReflection p m x = x - (x p.1.1 - x p.1.2 - m) • glRoot p := by
  rw [RootPairing.affineReflection_apply_eq_sub]
  rfl

/-- The affine reflections of `GL₃` fix exactly the points of the hyperplane `λ_i - λ_j = m`. -/
theorem gl3_affineReflection_eq_self_iff (p : GLIndex) (m : ℤ) (x : Fin 3 → ℤ) :
    gl3.affineReflection p m x = x ↔ x p.1.1 - x p.1.2 = m := by
  rw [gl3_affineReflection_apply, sub_eq_self]
  constructor
  · intro h
    have h1 := congrFun h p.1.1
    have hne : p.1.2 ≠ p.1.1 := fun e => p.2 e.symm
    simp only [Pi.smul_apply, glRoot_apply, if_true, hne.symm, if_false, smul_eq_mul, sub_zero,
      mul_one, Pi.zero_apply] at h1
    omega
  · intro h
    rw [h, sub_self, zero_smul]

/-- Values: `s_{α,1}` sends the weight `0` to `α = (1, -1, 0)`. -/
theorem gl3_affineReflection_alpha_one_zero : gl3.affineReflection glAlpha 1 0 = ![1, -1, 0] := by
  rw [gl3_affineReflection_apply]
  funext k
  fin_cases k <;> simp [glRoot_apply, glAlpha]

/-- Values: `s_{α,0}` is the linear reflection, which exchanges the first two coordinates:
`(2, 1, 0) ↦ (1, 2, 0)`. -/
theorem gl3_affineReflection_alpha_zero_rho :
    gl3.affineReflection glAlpha 0 ![2, 1, 0] = ![1, 2, 0] := by
  rw [gl3_affineReflection_apply]
  funext k
  fin_cases k <;> simp [glRoot_apply, glAlpha]

/-- Values: `(2, 1, 0)` lies on the hyperplane `λ₀ - λ₁ = 1`, and `s_{α,1}` fixes it. -/
theorem gl3_affineReflection_alpha_one_rho :
    gl3.affineReflection glAlpha 1 ![2, 1, 0] = ![2, 1, 0] :=
  (gl3_affineReflection_eq_self_iff glAlpha 1 _).2 (by simp [glAlpha])

/-- Values: `s_{α,3}(2, 1, 0) = (2, 1, 0) - (1 - 3) α = (4, -1, 0)`. -/
theorem gl3_affineReflection_alpha_three_rho :
    gl3.affineReflection glAlpha 3 ![2, 1, 0] = ![4, -1, 0] := by
  rw [gl3_affineReflection_apply]
  funext k
  fin_cases k <;> simp [glRoot_apply, glAlpha]

/-- Non-instance: for `m ≠ 0` the affine reflection `s_{α,m}` of `GL₃` is not linear; it moves
the origin. -/
theorem gl3_affineReflection_alpha_zero_ne {m : ℤ} (hm : m ≠ 0) :
    gl3.affineReflection glAlpha m 0 ≠ 0 := by
  intro h
  have h1 := (gl3_affineReflection_eq_self_iff glAlpha m 0).1 h
  simp at h1
  exact hm h1.symm

end AffineWeylGroupSanity
