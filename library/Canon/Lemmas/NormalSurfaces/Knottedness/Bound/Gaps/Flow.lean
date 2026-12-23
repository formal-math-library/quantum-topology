/-
Numbers on the gaps of a complex of gaps that agree across the gluing.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.EdgeClasses
import Canon.Lemmas.Combinatorics.FlagSurface
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Agreeing numbers on gaps

Gaps are corners of a complex: `a` changes the side of a gap at its segment, `b` crosses its strip
and fixes a gap without one, and `c` changes the tetrahedron, fixing the gaps of lakes.  The
segments are the classes of `a` and `c`, the strips those of `b` and `c`, and the product cells
those of `a` and `b` without a fixed gap of `b`.  Numbers are prescribed in each cell up to a
number for each product cell.  When the complex is connected, has a gap without strip, has Euler
characteristic at least one and its part in the lakes Euler characteristic at most one, there is
a choice that agrees across the gluing.

* `NormalSurfaces.Knottedness.Gaps.exists_forced`: the numbers exist.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv StateCircles FlagSurface

namespace NormalSurfaces.Knottedness.Gaps

variable {X : Type*} (a b c : Perm X)

/-- The classes of segments, strips or cells among the gaps with a property. -/
abbrev Classes (p q : Perm X) (P : X → Prop) : Type _ :=
  Quotient ((circleSetoid p q).comap (Subtype.val : {x // P x} → X))

/-- Functions that change their sign across segments and strips: numbers of product cells. -/
def cellFun : Submodule ℚ (X → ℚ) where
  carrier := {u | ∀ x, u (a x) = -u x ∧ u (b x) = -u x}
  add_mem' {u v} hu hv x := by simp [hu x, hv x, add_comm]
  zero_mem' := by simp
  smul_mem' r u hu x := by simp [hu x]

/-- Functions on the glued strips. -/
def stripFun : Submodule ℚ (X → ℚ) where
  carrier := {d | ∀ x, d (c x) = d x ∧ d (b x) = -d x ∧ (c x = x → d x = 0)}
  add_mem' {u v} hu hv x := ⟨by simp [(hu x).1, (hv x).1],
    by simp [(hu x).2.1, (hv x).2.1, add_comm],
    fun h => by simp [(hu x).2.2 h, (hv x).2.2 h]⟩
  zero_mem' := by simp
  smul_mem' r u hu x := ⟨by simp [(hu x).1], by simp [(hu x).2.1],
    fun h => by simp [(hu x).2.2 h]⟩

/-- Functions on the segments off the lakes. -/
def segmentFun : Submodule ℚ (X → ℚ) where
  carrier := {H | ∀ x, H (a x) = H x ∧ H (c x) = H x ∧ (c x = x → H x = 0)}
  add_mem' {u v} hu hv x := ⟨by simp [(hu x).1, (hv x).1], by simp [(hu x).2.1, (hv x).2.1],
    fun h => by simp [(hu x).2.2 h, (hv x).2.2 h]⟩
  zero_mem' := by simp
  smul_mem' r u hu x := ⟨by simp [(hu x).1], by simp [(hu x).2.1],
    fun h => by simp [(hu x).2.2 h]⟩

variable {a b c}

/-- A property kept by the three moves holds everywhere on a connected set of gaps. -/
theorem forall_of_connected (hconn : ∀ x y, flagSetoid a b c x y) {P : X → Prop}
    (ha : ∀ x, P (a x) ↔ P x) (hb : ∀ x, P (b x) ↔ P x) (hc : ∀ x, P (c x) ↔ P x) {x₀ : X}
    (h₀ : P x₀) (x : X) : P x :=
  ((flagSetoid_le (r := Setoid.ker P) (fun x => propext (ha x).symm) (fun x => propext (hb x).symm)
    (fun x => propext (hc x).symm)) (hconn x₀ x) : P x₀ = P x) ▸ h₀

section Dimension

variable [Finite X] (ha : ∀ x, a (a x) = x) (hb : ∀ x, b (b x) = x)

include ha hb in
/-- There is a number for every product cell. -/
theorem card_classes_le_finrank_cellFun (haf : ∀ x, a x ≠ x) :
    Nat.card (Classes a b fun x => ∀ y, circleSetoid a b x y → b y ≠ y) ≤
      Module.finrank ℚ (cellFun a b) := by
  classical
  obtain ⟨ε, hεa, hεb⟩ := exists_alternating ha haf hb
  let good : X → Prop := fun x => ∀ y, circleSetoid a b x y → b y ≠ y
  have hgood : ∀ {x z}, circleSetoid a b x z → (good x ↔ good z) := fun h =>
    ⟨fun hg y hy => hg y (Setoid.trans' _ h hy),
      fun hg y hy => hg y (Setoid.trans' _ (Setoid.symm' _ h) hy)⟩
  let ext : (Classes a b good → ℚ) → X → ℚ := fun h x =>
    if hx : good x then (if ε x then 1 else -1) * h (Quotient.mk _ ⟨x, hx⟩) else 0
  have hstep : ∀ (h : Classes a b good → ℚ) {x z}, circleSetoid a b x z →
      (good x → ε z = !ε x) → ext h z = -ext h x := by
    intro h x z hxz hε
    by_cases hx : good x
    · simp only [ext, dif_pos hx, dif_pos ((hgood hxz).1 hx)]
      rw [show (Quotient.mk _ ⟨z, (hgood hxz).1 hx⟩ : Classes a b good) = Quotient.mk _ ⟨x, hx⟩
        from Quotient.sound (Setoid.symm' _ hxz), hε hx]
      cases ε x <;> simp
    · simp only [ext, dif_neg hx, dif_neg (fun e => hx ((hgood hxz).2 e)), neg_zero]
  let L : (Classes a b good → ℚ) →ₗ[ℚ] cellFun a b :=
    { toFun := fun h => ⟨ext h, fun x => ⟨hstep h (circleSetoid_left a b x) fun _ => hεa x,
        hstep h (circleSetoid_right a b x) fun hx => hεb x (hx x (Setoid.refl' _ x))⟩⟩
      map_add' := fun h h' => Subtype.ext <| funext fun x => by
        by_cases hx : good x
        · simp only [ext, dif_pos hx, Submodule.coe_add, Pi.add_apply]
          ring
        · simp [ext, hx]
      map_smul' := fun r h => Subtype.ext <| funext fun x => by
        by_cases hx : good x <;> simp [ext, hx] }
  have hL : Function.Injective L := fun h h' e => funext fun q => by
    induction q using Quotient.inductionOn with
    | _ x =>
      have h₁ := congrFun (congrArg Subtype.val e) x.1
      have hne : (if ε x.1 then (1 : ℚ) else -1) ≠ 0 := by split_ifs <;> norm_num
      exact mul_left_cancel₀ hne (by simpa [L, ext, x.2] using h₁)
  have hle := LinearMap.finrank_le_finrank_of_injective hL
  let _ := Fintype.ofFinite (Classes a b good)
  rw [Module.finrank_fintype_fun_eq_card] at hle
  rwa [Nat.card_eq_fintype_card]

/-- A function on the glued strips is given by one value on each of them. -/
theorem finrank_stripFun_le :
    Module.finrank ℚ (stripFun b c) ≤
      Nat.card (Classes b c fun x => b x ≠ x ∧ c x ≠ x) := by
  classical
  let Q := Classes b c fun x => b x ≠ x ∧ c x ≠ x
  let L : stripFun b c →ₗ[ℚ] (Q → ℚ) :=
    { toFun := fun d q => d.1 q.out.1
      map_add' := fun d d' => rfl
      map_smul' := fun r d => rfl }
  have hL : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    refine Subtype.ext (funext fun x => ?_)
    by_cases hx : b x ≠ x ∧ c x ≠ x
    · have hrel : circleSetoid b c (Quotient.mk _ ⟨x, hx⟩ : Q).out.1 x :=
        (Setoid.comap_rel _ _ _ _).1
          (Quotient.exact (Quotient.out_eq (Quotient.mk _ ⟨x, hx⟩ : Q)))
      have h := (circleSetoid_le (r := Setoid.ker fun y => d.1 y = 0)
        (fun y => propext (by simp [(d.2 y).2.1]))
        (fun y => propext (by simp [(d.2 y).1]))) hrel
      exact (show (d.1 _ = 0) = (d.1 x = 0) from h).mp (congrFun hd (Quotient.mk _ ⟨x, hx⟩))
    · by_cases hcx : c x = x
      · exact (d.2 x).2.2 hcx
      · have hbx : b x = x := not_not.1 fun h => hx ⟨h, hcx⟩
        have := (d.2 x).2.1
        rw [hbx] at this
        show d.1 x = 0
        linarith
  have hle := LinearMap.finrank_le_finrank_of_injective hL
  let _ := Fintype.ofFinite Q
  rw [Module.finrank_fintype_fun_eq_card] at hle
  rwa [Nat.card_eq_fintype_card]

/-- There is a number for every segment off the lakes. -/
theorem card_classes_le_finrank_segmentFun :
    Nat.card (Classes a c fun x => ∀ y, circleSetoid a c x y → c y ≠ y) ≤
      Module.finrank ℚ (segmentFun a c) := by
  classical
  let good : X → Prop := fun x => ∀ y, circleSetoid a c x y → c y ≠ y
  let ext : (Classes a c good → ℚ) → X → ℚ := fun h x =>
    if hx : good x then h (Quotient.mk _ ⟨x, hx⟩) else 0
  have hstep : ∀ (h : Classes a c good → ℚ) {x z}, circleSetoid a c x z → ext h z = ext h x := by
    intro h x z hxz
    by_cases hx : good x
    · have hz : good z := fun y hy => hx y (Setoid.trans' _ hxz hy)
      simp only [ext, dif_pos hx, dif_pos hz]
      exact congrArg h (Quotient.sound (Setoid.symm' _ hxz))
    · have hz : ¬ good z := fun e => hx fun y hy => e y (Setoid.trans' _ (Setoid.symm' _ hxz) hy)
      simp only [ext, dif_neg hx, dif_neg hz]
  let L : (Classes a c good → ℚ) →ₗ[ℚ] segmentFun a c :=
    { toFun := fun h => ⟨ext h, fun x => ⟨hstep h (circleSetoid_left a c x),
        hstep h (circleSetoid_right a c x),
        fun hcx => dif_neg fun hx => hx x (Setoid.refl' _ x) hcx⟩⟩
      map_add' := fun h h' => Subtype.ext <| funext fun x => by
        by_cases hx : good x <;> simp [ext, hx]
      map_smul' := fun r h => Subtype.ext <| funext fun x => by
        by_cases hx : good x <;> simp [ext, hx] }
  have hL : Function.Injective L := fun h h' e => funext fun q => by
    induction q using Quotient.inductionOn with
    | _ x => simpa [L, ext, x.2] using congrFun (congrArg Subtype.val e) x.1
  have hle := LinearMap.finrank_le_finrank_of_injective hL
  let _ := Fintype.ofFinite (Classes a c good)
  rw [Module.finrank_fintype_fun_eq_card] at hle
  rwa [Nat.card_eq_fintype_card]

end Dimension

section Forced

variable [Fintype X] (ha : ∀ x, a (a x) = x) (hb : ∀ x, b (b x) = x) (hc : ∀ x, c (c x) = x)
  (hbc : ∀ x, b (c x) = c (b x)) (hconn : ∀ x y, flagSetoid a b c x y) (hfix : ∃ x, b x = x)

omit [Fintype X] in
include hconn hfix in
/-- A change of the numbers that is invisible across the gluing is none. -/
theorem cellFun_eq_zero {u : X → ℚ} (hu : u ∈ cellFun a b)
    (hg : ∀ x, c x ≠ x → u x + u (c x) = 0) (x : X) : u x = 0 := by
  obtain ⟨x₀, h₀⟩ := hfix
  refine forall_of_connected hconn (P := fun x => u x = 0) (fun x => by simp [(hu x).1])
    (fun x => by simp [(hu x).2]) (fun x => ?_) (x₀ := x₀) ?_ x
  · by_cases hx : c x = x
    · rw [hx]
    · have := hg x hx
      constructor <;> intro h <;> linarith
  · have := (hu x₀).2
    rw [h₀] at this
    linarith

/-- The pairing of the numbers on strips with those on segments. -/
private def pairing (a b c : Perm X) : stripFun b c →ₗ[ℚ] Module.Dual ℚ (segmentFun a c) :=
  LinearMap.mk₂ ℚ (fun d H => ∑ x, H.1 x * d.1 x)
    (fun d d' H => by simp [mul_add, Finset.sum_add_distrib])
    (fun r d H => by simp [Finset.mul_sum, mul_left_comm])
    (fun d H H' => by simp [add_mul, Finset.sum_add_distrib])
    (fun r d H => by simp [Finset.mul_sum, mul_assoc])

include hb hc hbc hconn in
/-- Numbers on segments orthogonal to all strips are constant. -/
private theorem eq_of_pairing_eq_zero (H : segmentFun a c) (hH' : ∀ d, pairing a b c d H = 0)
    (x y : X) : H.1 x = H.1 y := by
  classical
  have hcb : ∀ x, c (b x) = b x ↔ c x = x := fun x => by
    rw [← hbc]
    exact b.injective.eq_iff
  refine forall_of_connected hconn (P := fun y => H.1 x = H.1 y)
    (fun z => by rw [(H.2 z).1]) (fun z => ?_) (fun z => by rw [(H.2 z).2.1]) rfl y
  suffices H.1 (b z) = H.1 z by rw [this]
  by_cases hz : c z = z
  · rw [(H.2 z).2.2 hz, (H.2 (b z)).2.2 ((hcb z).2 hz)]
  let q : X → ℚ := fun y => (if y = z then 1 else 0) + (if y = c z then 1 else 0) -
    (if y = b z then 1 else 0) - (if y = c (b z) then 1 else 0)
  have hq : q ∈ stripFun b c := fun y => by
    have e₁ : ∀ w, c y = w ↔ y = c w := fun w => ⟨fun h => h ▸ (hc y).symm, fun h => h ▸ hc w⟩
    have e₂ : ∀ w, b y = w ↔ y = b w := fun w => ⟨fun h => h ▸ (hb y).symm, fun h => h ▸ hb w⟩
    refine ⟨?_, ?_, fun hy => ?_⟩
    · simp only [q, e₁, hc]; ring
    · simp only [q, e₂, hb, hbc]; ring
    · have : ∀ w, c w ≠ w → y ≠ w ∧ y ≠ c w := fun w hw =>
        ⟨fun h => hw (h ▸ hy), fun h => hw (by rw [h, hc] at hy; exact hy.symm)⟩
      simp [q, (this z hz).1, (this z hz).2, (this (b z) fun h => hz ((hcb z).1 h)).1,
        (this (b z) fun h => hz ((hcb z).1 h)).2]
  have := hH' ⟨q, hq⟩
  simp only [pairing, LinearMap.mk₂_apply, q, mul_sub, mul_add, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, (H.2 z).2.1, (H.2 (b z)).2.1] at this
  linarith

include hconn hfix in
omit [Fintype X] in
/-- A change that makes integral numbers agree across the gluing is integral. -/
private theorem exists_int_numbers {u : X → ℚ} (hu : u ∈ cellFun a b) (α Y₀ : X → ℤ)
    (hY₀ : ∀ x, Y₀ x + Y₀ (a x) = α x)
    (hu' : ∀ x, c x ≠ x → u x + u (c x) = ((α x - Y₀ x - Y₀ (c x) : ℤ) : ℚ)) :
    ∃ Y : X → ℤ, (∀ x, Y x + Y (a x) = α x) ∧ (∀ x, Y x + Y (b x) = Y₀ x + Y₀ (b x)) ∧
      ∀ x, c x ≠ x → Y x + Y (c x) = α x := by
  have hint : ∀ x, ∃ k : ℤ, u x = k := by
    obtain ⟨x₁, hx₁⟩ := hfix
    refine forall_of_connected hconn (fun x => ?_) (fun x => ?_) (fun x => ?_) (x₀ := x₁) ⟨0, ?_⟩
    · rw [(hu x).1]
      exact ⟨fun ⟨k, h⟩ => ⟨-k, by push_cast; linarith⟩, fun ⟨k, h⟩ => ⟨-k, by push_cast; linarith⟩⟩
    · rw [(hu x).2]
      exact ⟨fun ⟨k, h⟩ => ⟨-k, by push_cast; linarith⟩, fun ⟨k, h⟩ => ⟨-k, by push_cast; linarith⟩⟩
    · by_cases hx : c x = x
      · rw [hx]
      · have := hu' x hx
        exact ⟨fun ⟨k, h⟩ => ⟨α x - Y₀ x - Y₀ (c x) - k, by push_cast at this ⊢; linarith⟩,
          fun ⟨k, h⟩ => ⟨α x - Y₀ x - Y₀ (c x) - k, by push_cast at this ⊢; linarith⟩⟩
    · have := (hu x₁).2
      rw [hx₁] at this
      push_cast
      linarith
  choose k hk using hint
  refine ⟨fun x => Y₀ x + k x, fun x => ?_, fun x => ?_, fun x hx => ?_⟩
  · have := (hu x).1
    rw [hk, hk] at this
    have : k (a x) = -k x := by exact_mod_cast this
    linarith [hY₀ x]
  · have := (hu x).2
    rw [hk, hk] at this
    have : k (b x) = -k x := by exact_mod_cast this
    linarith
  · have := hu' x hx
    rw [hk, hk] at this
    have : k x + k (c x) = α x - Y₀ x - Y₀ (c x) := by exact_mod_cast this
    linarith

include ha hb hc hbc hconn hfix in
/-- **Agreeing numbers exist**: with Euler characteristic at least one, and at most one in the
lakes, numbers prescribed in every cell up to a number on each product cell can be chosen so that
they agree across the gluing. -/
theorem exists_forced (haf : ∀ x, a x ≠ x)
    (hchi : Nat.card (Classes b c fun x => b x ≠ x ∧ c x ≠ x) +
        Nat.card (Classes b c fun x => b x ≠ x ∧ c x = x) + 1 ≤
      Nat.card (Classes a c fun x => ∀ y, circleSetoid a c x y → c y ≠ y) +
        Nat.card (Classes a c fun x => ∃ y, circleSetoid a c x y ∧ c y = y) +
        Nat.card (Classes a b fun x => ∀ y, circleSetoid a b x y → b y ≠ y))
    (hlake : Nat.card (Classes a c fun x => ∃ y, circleSetoid a c x y ∧ c y = y) ≤
      Nat.card (Classes b c fun x => b x ≠ x ∧ c x = x) + 1)
    (α Y₀ : X → ℤ) (hY₀ : ∀ x, Y₀ x + Y₀ (a x) = α x) (hα : ∀ x, α (c x) = α x)
    (hstrip : ∀ x, c x ≠ x →
      α x - Y₀ x - Y₀ (c x) + (α (b x) - Y₀ (b x) - Y₀ (c (b x))) = 0) :
    ∃ Y : X → ℤ, (∀ x, Y x + Y (a x) = α x) ∧ (∀ x, Y x + Y (b x) = Y₀ x + Y₀ (b x)) ∧
      ∀ x, c x ≠ x → Y x + Y (c x) = α x := by
  classical
  -- the defect
  let e : X → ℚ := fun x => if c x = x then 0 else ((α x - Y₀ x - Y₀ (c x) : ℤ) : ℚ)
  have hcb : ∀ x, c (b x) = b x ↔ c x = x := fun x => by
    rw [← hbc]
    exact b.injective.eq_iff
  have he : e ∈ stripFun b c := by
    intro x
    by_cases hx : c x = x
    · simp [e, hx, (hcb x).2 hx]
    · have hx' : c (c x) ≠ c x := fun h => hx (c.injective h)
      have hx'' : c (b x) ≠ b x := fun h => hx ((hcb x).1 h)
      simp only [e, if_neg hx, if_neg hx', if_neg hx'']
      refine ⟨by rw [hc, hα]; push_cast; ring, ?_, fun h => absurd h hx⟩
      have := hstrip x hx
      exact_mod_cast (by linarith : α (b x) - Y₀ (b x) - Y₀ (c (b x)) = -(α x - Y₀ x - Y₀ (c x)))
  -- the pairing with the segments
  let P := pairing a b c
  -- the numbers of product cells across the gluing
  let D : cellFun a b →ₗ[ℚ] stripFun b c :=
    { toFun := fun u => ⟨fun x => if c x = x then 0 else u.1 x + u.1 (c x), fun x => by
        by_cases hx : c x = x
        · simp [hx, (hcb x).2 hx]
        · have hx' : c (c x) ≠ c x := fun h => hx (c.injective h)
          have hx'' : c (b x) ≠ b x := fun h => hx ((hcb x).1 h)
          simp only [if_neg hx, if_neg hx', if_neg hx'']
          refine ⟨by rw [hc]; ring, ?_, fun h => absurd h hx⟩
          rw [← hbc, (u.2 x).2, (u.2 (c x)).2]
          ring⟩
      map_add' := fun u v => Subtype.ext <| funext fun x => by
        by_cases hx : c x = x <;> simp [hx]; ring
      map_smul' := fun r u => Subtype.ext <| funext fun x => by
        by_cases hx : c x = x <;> simp [hx]; ring }
  have hDinj : Function.Injective D := by
    rw [injective_iff_map_eq_zero]
    exact fun u hu => Subtype.ext <| funext <| cellFun_eq_zero hconn hfix u.2 fun x hx => by
      simpa [D, hx] using congrFun (congrArg Subtype.val hu) x
  have hHa : ∀ (H : segmentFun a c) (v : X → ℚ),
      ∑ x, H.1 x * v (a x) = ∑ x, H.1 x * v x := fun H v => by
    rw [← Equiv.sum_comp a fun x => H.1 x * v x]
    exact Finset.sum_congr rfl fun x _ => by rw [(H.2 x).1]
  have hHc : ∀ (H : segmentFun a c) (v : X → ℚ),
      ∑ x, H.1 x * v (c x) = ∑ x, H.1 x * v x := fun H v => by
    rw [← Equiv.sum_comp c fun x => H.1 x * v x]
    exact Finset.sum_congr rfl fun x _ => by rw [(H.2 x).2.1]
  have hPD : ∀ u, P (D u) = 0 := fun u => LinearMap.ext fun H => by
    have h₁ : ∀ x, H.1 x * (D u).1 x = H.1 x * (u.1 x + u.1 (c x)) := fun x => by
      by_cases hx : c x = x <;> simp [D, hx, (H.2 x).2.2]
    have h₂ : ∑ x, H.1 x * u.1 (a x) = -∑ x, H.1 x * u.1 x := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ => by rw [(u.2 x).1]; ring
    rw [hHa] at h₂
    simp only [P, pairing, LinearMap.mk₂_apply, LinearMap.zero_apply, h₁, mul_add,
      Finset.sum_add_distrib, hHc]
    linarith
  have hPe : P ⟨e, he⟩ = 0 := LinearMap.ext fun H => by
    have h₁ : ∀ x, H.1 x * e x = H.1 x * (α x : ℚ) - H.1 x * (Y₀ x : ℚ) -
        H.1 x * (Y₀ (c x) : ℚ) := fun x => by
      by_cases hx : c x = x
      · simp [(H.2 x).2.2 hx]
      · simp [e, hx, mul_sub]
    have h₂ : ∑ x, H.1 x * (α x : ℚ) =
        ∑ x, H.1 x * (Y₀ x : ℚ) + ∑ x, H.1 x * (Y₀ (a x) : ℚ) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by rw [← hY₀]; push_cast; ring
    simp only [P, pairing, LinearMap.mk₂_apply, LinearMap.zero_apply, h₁, Finset.sum_sub_distrib,
      h₂, hHa H fun x => (Y₀ x : ℚ), hHc H fun x => (Y₀ x : ℚ)]
    ring
  -- functions orthogonal to all strips are constant, and zero with a lake
  set K := (LinearMap.range P).dualCoannihilator
  have hconst : ∀ H ∈ K, ∀ x y, H.1 x = H.1 y := fun H hH =>
    eq_of_pairing_eq_zero hb hc hbc hconn H fun d =>
      (Submodule.mem_dualCoannihilator _).1 hH _ ⟨d, rfl⟩
  obtain ⟨x₀, -⟩ := id hfix
  have hK1 : Module.finrank ℚ K ≤ 1 := by
    let ev : K →ₗ[ℚ] ℚ :=
      { toFun := fun H => H.1.1 x₀, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have := LinearMap.finrank_le_finrank_of_injective (f := ev) fun H H' h =>
      Subtype.ext (Subtype.ext (funext fun x => by
        rw [hconst _ H.2 x x₀, hconst _ H'.2 x x₀]; exact h))
    rwa [Module.finrank_self] at this
  have hK0 : ∀ z, c z = z → Module.finrank ℚ K = 0 := fun z hz =>
    Submodule.finrank_eq_zero.2 <| (Submodule.eq_bot_iff _).2 fun H hH =>
      Subtype.ext (funext fun x => (hconst H hH x z).trans ((H.2 z).2.2 hz))
  -- the dimensions
  have hrank := LinearMap.finrank_range_add_finrank_ker P
  have hdual : Module.finrank ℚ (LinearMap.range P) + Module.finrank ℚ K =
      Module.finrank ℚ (segmentFun a c) :=
    Subspace.finrank_add_finrank_dualCoannihilator_eq (LinearMap.range P)
  have hI := card_classes_le_finrank_segmentFun (a := a) (c := c)
  have hD := finrank_stripFun_le (b := b) (c := c)
  have hU := card_classes_le_finrank_cellFun ha hb haf
  have hDrank := LinearMap.finrank_range_of_inj hDinj
  have hle : LinearMap.range D ≤ LinearMap.ker P := by
    rintro _ ⟨u, rfl⟩
    exact hPD u
  have hker : Module.finrank ℚ (LinearMap.ker P) ≤ Module.finrank ℚ (LinearMap.range D) := by
    by_cases hl : ∃ z, c z = z
    · obtain ⟨z, hz⟩ := hl
      have := hK0 z hz
      omega
    · have h₁ : IsEmpty {x : X // ∃ y, circleSetoid a c x y ∧ c y = y} :=
        ⟨fun x => hl ⟨_, x.2.choose_spec.2⟩⟩
      have h₂ : IsEmpty {x : X // b x ≠ x ∧ c x = x} := ⟨fun x => hl ⟨_, x.2.2⟩⟩
      have e₁ : Nat.card (Classes a c fun x => ∃ y, circleSetoid a c x y ∧ c y = y) = 0 :=
        Nat.card_eq_zero.2 (Or.inl ⟨Quotient.ind fun x => h₁.false x⟩)
      have e₂ : Nat.card (Classes b c fun x => b x ≠ x ∧ c x = x) = 0 :=
        Nat.card_eq_zero.2 (Or.inl ⟨Quotient.ind fun x => h₂.false x⟩)
      omega
  obtain ⟨u, hu⟩ : ⟨e, he⟩ ∈ LinearMap.range D :=
    Submodule.eq_of_le_of_finrank_le hle hker ▸ hPe
  have hu' : ∀ x, c x ≠ x → u.1 x + u.1 (c x) = ((α x - Y₀ x - Y₀ (c x) : ℤ) : ℚ) :=
    fun x hx => by simpa [D, e, hx] using congrFun (congrArg Subtype.val hu) x
  exact exists_int_numbers hconn hfix u.2 α Y₀ hY₀ hu'

end Forced

end NormalSurfaces.Knottedness.Gaps
