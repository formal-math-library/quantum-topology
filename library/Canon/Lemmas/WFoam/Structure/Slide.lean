import Canon.Lemmas.WFoam.Structure.WordAlgebra
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.LinearCombination

/-!
# Brackets of arrow heads sliding past arrow tails

A bracket of arrow heads on a strand, a multilinear Lie element in the labels of the arrows,
slides past the tail of another arrow at the price of being grafted at the head of that arrow:
this is 4T, iterated. From it follow the rules for the wheels: the pair `[X, t_a]` of a bracket
`X` of heads containing the head of `a` with the tail of `a` may be cut at any other tail of
its arrows, and it commutes with every tail.

## Main results

* `WFoamB.StrandWords.cls_slide`, `cls_slide'`: a bracket slides past a tail.
* `WFoamB.StrandWords.cls_slide_lie`, `cls_slide_lie'`: the same, the head inside a bracket.
* `WFoamB.StrandWords.cls_recut`, `cls_recut'`: the cut of a wheel moves to another tail.
* `WFoamB.StrandWords.LieOn.mem_span_comb`: right combs with a given last letter span.
* `WFoamB.StrandWords.cls_wheel_tail`: a wheel commutes with every tail.
-/

namespace WFoamB

namespace StrandWords

variable {n : ℕ} {K : Type*} [Field K]

/-- The commutator of two elements of an associative ring. -/
def br {A : Type*} [Ring A] (x y : A) : A := x * y - y * x

theorem br_swap {A : Type*} [Ring A] (x y : A) : br y x = -br x y := by
  unfold br
  rw [neg_sub]

theorem br_br {A : Type*} [Ring A] (x y z : A) :
    br (br x y) z = br x (br y z) - br y (br x z) := by
  unfold br
  noncomm_ring

theorem br_br_right {A : Type*} [Ring A] (x y z : A) :
    br (br x y) z = br (br x z) y + br x (br y z) := by
  unfold br
  noncomm_ring

theorem map_br {A B F : Type*} [Ring A] [Ring B] [FunLike F A B] [RingHomClass F A B] (f : F)
    (x y : A) : f (br x y) = br (f x) (f y) := by
  unfold br
  rw [map_sub, map_mul, map_mul]

variable (K) in
/-- The algebra of formal combinations of words in the labels of arrow heads. -/
abbrev HeadAlg : Type _ := MonoidAlgebra K (FreeMonoid ℕ)

variable (K) in
/-- The word with the single label `a`. -/
noncomputable def gen (a : ℕ) : HeadAlg K := MonoidAlgebra.single (FreeMonoid.of a) 1

variable (K) in
/-- Heads in the order of a word, standing on strand `i`. -/
noncomputable def heads (i : Fin n) : HeadAlg K →ₐ[K] WordAlg K n :=
  MonoidAlgebra.mapDomainAlgHom K K (FreeMonoid.lift fun a => point i (Sum.inr a))

theorem heads_gen (i : Fin n) (a : ℕ) : heads K i (gen K a) = head K i a := by
  unfold heads gen head
  rw [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single, FreeMonoid.lift_eval_of]

/-- The multilinear Lie elements in the labels of a finite set. -/
inductive LieOn : Finset ℕ → HeadAlg K → Prop
  | gen (a : ℕ) : LieOn {a} (StrandWords.gen K a)
  | br {S T : Finset ℕ} {X Y : HeadAlg K} (h : Disjoint S T) (hX : LieOn S X) (hY : LieOn T Y) :
      LieOn (S ∪ T) (StrandWords.br X Y)
  | zero (S : Finset ℕ) : LieOn S 0
  | add {S : Finset ℕ} {X Y : HeadAlg K} (hX : LieOn S X) (hY : LieOn S Y) : LieOn S (X + Y)
  | smul {S : Finset ℕ} {X : HeadAlg K} (c : K) (hX : LieOn S X) : LieOn S (c • X)

theorem LieOn.neg {S : Finset ℕ} {X : HeadAlg K} (h : LieOn S X) : LieOn S (-X) := by
  simpa using h.smul (-1)

theorem LieOn.sub {S : Finset ℕ} {X Y : HeadAlg K} (hX : LieOn S X) (hY : LieOn S Y) :
    LieOn S (X - Y) := by
  rw [sub_eq_add_neg]
  exact hX.add hY.neg

/-! ### A bracket slides past a tail -/

/-- A bracket of heads slides past the tail of an arrow whose head stands above, at the price
of being grafted at this head. -/
theorem cls_slide {S : Finset ℕ} {X : HeadAlg K} (hX : LieOn S X) {b : ℕ} (hb : b ∉ S)
    (i j : Fin n) (P Q R : WordAlg K n) :
    cls K (P * br (heads K i X) (tail K i b) * Q * head K j b * R) =
      -cls K (P * tail K i b * Q * br (heads K j X) (head K j b) * R) := by
  induction hX generalizing P Q R with
  | gen a =>
    rw [heads_gen, heads_gen]
    exact eq_neg_of_add_eq_zero_left (cls_fourT P Q R i j fun e => hb (by simp [e]))
  | zero S => simp [br]
  | add _ _ ihX ihY =>
    have hX := ihX hb P Q R
    have hY := ihY hb P Q R
    simp only [br, map_add, add_mul, mul_add, mul_sub, sub_mul, map_sub] at hX hY ⊢
    linear_combination (norm := abel) hX + hY
  | smul c _ ih =>
    have h := congrArg (c • ·) (ih hb P Q R)
    simp only [br, map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub, ← smul_neg] at h ⊢
    exact h
  | @br S T Y Z hST _ _ ihY ihZ =>
    simp only [Finset.mem_union, not_or] at hb
    have hY := ihY hb.1
    have hZ := ihZ hb.2
    have a1 := hY (P * heads K i Z) Q R
    have a2 := hY P (heads K i Z * Q) R
    have b1 := hZ (P * heads K i Y) Q R
    have b2 := hZ P (heads K i Y * Q) R
    have c1 := hY P (Q * heads K j Z) R
    have c2 := hY P Q (heads K j Z * R)
    have d1 := hZ P (Q * heads K j Y) R
    have d2 := hZ P Q (heads K j Y * R)
    simp only [br, map_sub, map_mul, mul_sub, sub_mul, mul_assoc, neg_sub]
      at a1 a2 b1 b2 c1 c2 d1 d2 ⊢
    linear_combination (norm := abel) b1 - b2 - a1 + a2 - c1 + c2 + d1 - d2

/-- A bracket of heads slides past the tail of an arrow whose head stands below. -/
theorem cls_slide' {S : Finset ℕ} {X : HeadAlg K} (hX : LieOn S X) {b : ℕ} (hb : b ∉ S)
    (i j : Fin n) (P Q R : WordAlg K n) :
    cls K (P * head K j b * Q * br (heads K i X) (tail K i b) * R) =
      -cls K (P * br (heads K j X) (head K j b) * Q * tail K i b * R) := by
  induction hX generalizing P Q R with
  | gen a =>
    rw [heads_gen, heads_gen]
    exact eq_neg_of_add_eq_zero_left (cls_fourT' P Q R i j fun e => hb (by simp [e]))
  | zero S => simp [br]
  | add _ _ ihX ihY =>
    have hX := ihX hb P Q R
    have hY := ihY hb P Q R
    simp only [br, map_add, add_mul, mul_add, mul_sub, sub_mul, map_sub] at hX hY ⊢
    linear_combination (norm := abel) hX + hY
  | smul c _ ih =>
    have h := congrArg (c • ·) (ih hb P Q R)
    simp only [br, map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub, ← smul_neg] at h ⊢
    exact h
  | @br S T Y Z hST _ _ ihY ihZ =>
    simp only [Finset.mem_union, not_or] at hb
    have hY := ihY hb.1
    have hZ := ihZ hb.2
    have a1 := hY P (Q * heads K i Z) R
    have a2 := hY P Q (heads K i Z * R)
    have b1 := hZ P (Q * heads K i Y) R
    have b2 := hZ P Q (heads K i Y * R)
    have c1 := hY (P * heads K j Z) Q R
    have c2 := hY P (heads K j Z * Q) R
    have d1 := hZ (P * heads K j Y) Q R
    have d2 := hZ P (heads K j Y * Q) R
    simp only [br, map_sub, map_mul, mul_sub, sub_mul, mul_assoc, neg_sub]
      at a1 a2 b1 b2 c1 c2 d1 d2 ⊢
    linear_combination (norm := abel) b1 - b2 - a1 + a2 - c1 + c2 + d1 - d2

/-! ### Grafting at a head inside a bracket -/

/-- The substitution of an element for the label `a`. -/
noncomputable def substHead (a : ℕ) (Y : HeadAlg K) : HeadAlg K →ₐ[K] HeadAlg K :=
  MonoidAlgebra.lift K (HeadAlg K) (FreeMonoid ℕ)
    (FreeMonoid.lift fun x => if x = a then Y else gen K x)

theorem substHead_gen (a : ℕ) (Y : HeadAlg K) (x : ℕ) :
    substHead a Y (gen K x) = if x = a then Y else gen K x := by
  unfold substHead gen
  rw [MonoidAlgebra.lift_single, one_smul, FreeMonoid.lift_eval_of]

theorem LieOn.substHead_of_not_mem {S : Finset ℕ} {X : HeadAlg K} (hX : LieOn S X) {a : ℕ}
    (ha : a ∉ S) (Y : HeadAlg K) : substHead a Y X = X := by
  induction hX with
  | gen x => rw [substHead_gen, if_neg fun e => ha (by simp [e])]
  | br _ _ _ ihX ihY =>
    rw [Finset.mem_union, not_or] at ha
    rw [map_br, ihX ha.1, ihY ha.2]
  | zero S => exact map_zero _
  | add _ _ ihX ihY => rw [map_add, ihX ha, ihY ha]
  | smul c _ ih => rw [map_smul, ih ha]

/-- The substitution of a bracket for a label gives a bracket. -/
theorem LieOn.substHead {S T : Finset ℕ} {X Y : HeadAlg K} (hX : LieOn S X) (hY : LieOn T Y)
    {a : ℕ} (ha : a ∈ S) (h : Disjoint (S.erase a) T) :
    LieOn (S.erase a ∪ T) (StrandWords.substHead a Y X) := by
  induction hX with
  | gen x =>
    rw [Finset.mem_singleton] at ha
    subst ha
    rw [substHead_gen, if_pos rfl]
    simpa using hY
  | @br S₁ S₂ X₁ X₂ hd h₁ h₂ ih₁ ih₂ =>
    rw [map_br]
    rcases Finset.mem_union.1 ha with ha' | ha'
    · have hn : a ∉ S₂ := Finset.disjoint_left.1 hd ha'
      rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hn, Finset.union_right_comm,
        h₂.substHead_of_not_mem hn]
      rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hn, Finset.disjoint_union_left] at h
      refine LieOn.br ?_ (ih₁ ha' h.1) h₂
      exact Finset.disjoint_union_left.2 ⟨hd.mono_left (Finset.erase_subset _ _), h.2.symm⟩
    · have hn : a ∉ S₁ := Finset.disjoint_right.1 hd ha'
      rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hn, Finset.union_assoc,
        h₁.substHead_of_not_mem hn]
      rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hn, Finset.disjoint_union_left] at h
      refine LieOn.br ?_ h₁ (ih₂ ha' h.2)
      exact Finset.disjoint_union_right.2 ⟨hd.mono_right (Finset.erase_subset _ _), h.1⟩
  | zero S => rw [map_zero]; exact LieOn.zero _
  | add _ _ ihX ihY => rw [map_add]; exact (ihX ha h).add (ihY ha h)
  | smul c _ ih => rw [map_smul]; exact (ih ha h).smul c

/-- Graft the bracket `X` at the head of the arrow `a`. -/
noncomputable def graft (X : HeadAlg K) (a : ℕ) : HeadAlg K →ₐ[K] HeadAlg K :=
  substHead a (br X (gen K a))

theorem LieOn.graft {S T : Finset ℕ} {Z X : HeadAlg K} (hZ : LieOn S Z) (hX : LieOn T X)
    {a : ℕ} (ha : a ∈ S) (h : Disjoint S T) : LieOn (S ∪ T) (StrandWords.graft X a Z) := by
  have hY : LieOn (T ∪ {a}) (StrandWords.br X (StrandWords.gen K a)) :=
    LieOn.br (Finset.disjoint_singleton_right.2 (Finset.disjoint_left.1 h ha)) hX (LieOn.gen a)
  have e : S.erase a ∪ (T ∪ {a}) = S ∪ T := by
    ext x
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
    by_cases hx : x = a <;> simp [hx, ha]
  rw [← e]
  refine hZ.substHead hY ha ?_
  exact Finset.disjoint_union_right.2 ⟨h.mono_left (Finset.erase_subset _ _),
    Finset.disjoint_singleton_right.2 (Finset.notMem_erase a S)⟩

/-- A bracket slides past a tail, the head of the arrow inside another bracket above. -/
theorem cls_slide_lie {S T : Finset ℕ} {Z X : HeadAlg K} (hZ : LieOn S Z) (hX : LieOn T X)
    {a : ℕ} (ha : a ∈ S) (h : a ∉ T) (i j : Fin n) (P Q R : WordAlg K n) :
    cls K (P * br (heads K i X) (tail K i a) * Q * heads K j Z * R) =
      -cls K (P * tail K i a * Q * heads K j (graft X a Z) * R) := by
  induction hZ generalizing P Q R with
  | gen x =>
    rw [Finset.mem_singleton] at ha
    subst ha
    rw [graft, substHead_gen, if_pos rfl, map_br, heads_gen]
    exact cls_slide hX h i j P Q R
  | zero S => simp
  | add _ _ ihX ihY =>
    simp only [map_add, mul_add, add_mul, ihX ha, ihY ha]
    abel
  | smul c _ ih => simp only [map_smul, mul_smul_comm, smul_mul_assoc, ih ha, smul_neg]
  | @br S₁ S₂ X₁ X₂ hd h₁ h₂ ih₁ ih₂ =>
    rcases Finset.mem_union.1 ha with ha' | ha'
    · have hg : graft X a X₂ = X₂ := h₂.substHead_of_not_mem (Finset.disjoint_left.1 hd ha') _
      have e1 := ih₁ ha' P Q (heads K j X₂ * R)
      have e2 := ih₁ ha' P (Q * heads K j X₂) R
      simp only [br, map_sub, map_mul, hg, mul_sub, sub_mul, mul_assoc] at e1 e2 ⊢
      linear_combination (norm := abel) e1 - e2
    · have hg : graft X a X₁ = X₁ := h₁.substHead_of_not_mem (Finset.disjoint_right.1 hd ha') _
      have e1 := ih₂ ha' P (Q * heads K j X₁) R
      have e2 := ih₂ ha' P Q (heads K j X₁ * R)
      simp only [br, map_sub, map_mul, hg, mul_sub, sub_mul, mul_assoc] at e1 e2 ⊢
      linear_combination (norm := abel) e1 - e2

/-- A bracket slides past a tail, the head of the arrow inside another bracket below. -/
theorem cls_slide_lie' {S T : Finset ℕ} {Z X : HeadAlg K} (hZ : LieOn S Z) (hX : LieOn T X)
    {a : ℕ} (ha : a ∈ S) (h : a ∉ T) (i j : Fin n) (P Q R : WordAlg K n) :
    cls K (P * heads K j Z * Q * br (heads K i X) (tail K i a) * R) =
      -cls K (P * heads K j (graft X a Z) * Q * tail K i a * R) := by
  induction hZ generalizing P Q R with
  | gen x =>
    rw [Finset.mem_singleton] at ha
    subst ha
    rw [graft, substHead_gen, if_pos rfl, map_br, heads_gen]
    exact cls_slide' hX h i j P Q R
  | zero S => simp
  | add _ _ ihX ihY =>
    simp only [map_add, mul_add, add_mul, ihX ha, ihY ha]
    abel
  | smul c _ ih => simp only [map_smul, mul_smul_comm, smul_mul_assoc, ih ha, smul_neg]
  | @br S₁ S₂ X₁ X₂ hd h₁ h₂ ih₁ ih₂ =>
    rcases Finset.mem_union.1 ha with ha' | ha'
    · have hg : graft X a X₂ = X₂ := h₂.substHead_of_not_mem (Finset.disjoint_left.1 hd ha') _
      have e1 := ih₁ ha' P (heads K j X₂ * Q) R
      have e2 := ih₁ ha' (P * heads K j X₂) Q R
      simp only [br, map_sub, map_mul, hg, mul_sub, sub_mul, mul_assoc] at e1 e2 ⊢
      linear_combination (norm := abel) e1 - e2
    · have hg : graft X a X₁ = X₁ := h₁.substHead_of_not_mem (Finset.disjoint_right.1 hd ha') _
      have e1 := ih₂ ha' (P * heads K j X₁) Q R
      have e2 := ih₂ ha' P (heads K j X₁ * Q) R
      simp only [br, map_sub, map_mul, hg, mul_sub, sub_mul, mul_assoc] at e1 e2 ⊢
      linear_combination (norm := abel) e1 - e2

/-! ### Moving the cut of a wheel -/

/-- A wheel cut at `a` is the wheel cut at another of its tails `b`, standing above. -/
theorem cls_recut {S : Finset ℕ} {Z : HeadAlg K} (hZ : LieOn S Z) {a b : ℕ} (ha : a ∈ S)
    (hb : b ∉ S) (i j : Fin n) (P Q R : WordAlg K n) :
    cls K (P * br (heads K i (br Z (gen K b))) (tail K i a) * Q * tail K j b * R) =
      cls K (P * tail K i a * Q * br (heads K j (graft (gen K b) a Z)) (tail K j b) * R) := by
  have hab : a ≠ b := fun e => hb (e ▸ ha)
  have s1 := cls_slide' hZ hb j i P (tail K i a * Q) R
  have s2 := cls_slide' hZ hb j i (P * tail K i a) Q R
  have g1 := cls_slide_lie hZ (LieOn.gen b) ha (by simpa using hab) i j P Q (tail K j b * R)
  have g2 := cls_slide_lie hZ (LieOn.gen b) ha (by simpa using hab) i j P (Q * tail K j b) R
  simp only [br, map_sub, map_mul, heads_gen, mul_sub, sub_mul, mul_assoc, neg_sub]
    at s1 s2 g1 g2 ⊢
  linear_combination (norm := abel) s1 - s2 - g1 + g2

/-- A wheel cut at `a` is the wheel cut at another of its tails `b`, standing below. -/
theorem cls_recut' {S : Finset ℕ} {Z : HeadAlg K} (hZ : LieOn S Z) {a b : ℕ} (ha : a ∈ S)
    (hb : b ∉ S) (i j : Fin n) (P Q R : WordAlg K n) :
    cls K (P * tail K j b * Q * br (heads K i (br Z (gen K b))) (tail K i a) * R) =
      cls K (P * br (heads K j (graft (gen K b) a Z)) (tail K j b) * Q * tail K i a * R) := by
  have hab : a ≠ b := fun e => hb (e ▸ ha)
  have s1 := cls_slide hZ hb j i P Q (tail K i a * R)
  have s2 := cls_slide hZ hb j i P (Q * tail K i a) R
  have g1 := cls_slide_lie' hZ (LieOn.gen b) ha (by simpa using hab) i j (P * tail K j b) Q R
  have g2 := cls_slide_lie' hZ (LieOn.gen b) ha (by simpa using hab) i j P (tail K j b * Q) R
  simp only [br, map_sub, map_mul, heads_gen, mul_sub, sub_mul, mul_assoc, neg_sub]
    at s1 s2 g1 g2 ⊢
  linear_combination (norm := abel) s1 - s2 + g1 - g2

end StrandWords

end WFoamB
