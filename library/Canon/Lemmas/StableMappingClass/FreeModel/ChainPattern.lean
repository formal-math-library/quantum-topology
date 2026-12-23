/-
The standard chain as a loop system of the free model.
-/
import Canon.Lemmas.StableMappingClass.Tower.ChainBraid
import Canon.Lemmas.StableMappingClass.FreeModel.Intersection
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The pattern of the standard chain

Braids fix the relator, hence preserve the order of the ends at the base point and linking, and
they move any two loops of the chain to the last two, `a b` and `a`, keeping their order.  So the
loops of the chain are disjoint, simple and pairwise interleaved: the ends leaving `1` come first,
in the order of the chain, then the arriving ends in the same order.  Protected loops `a j` of
handles below a suffix of the chain come before all ends of that suffix.

## Main definitions

* `markedFamily`: protected loops followed by a suffix of the chain.

## Main results

* `chainLoop_pattern`, `isLoopSystem_chainLoop`.
* `genA_lt_genA`, `genA_lt_chainLoop`, `isLoopSystem_markedFamily`,
  `linearIndependent_homClass_markedFamily`.
-/

namespace StableMappingClass.FreeModel

open Surface Surface.Johnson Chord
open StableMappingClass.Tower

noncomputable section

variable {g p m : ℕ}

attribute [local instance] ribbonLinearOrder

/-- An automorphism fixing the relator preserves the order seen from the base point. -/
theorem map_lt_map_iff {α : MulAut (FreeGroup (Fin g ⊕ Fin g))} (hα : α ∈ wordStabilizer g)
    {u v : FreeGroup (Fin g ⊕ Fin g)} :
    α u < α v ↔ u < v := by
  rcases eq_or_ne u 1 with rfl | hu
  · rw [map_one]
    exact iff_of_false (not_lt.2 (le_one_key _)) (not_lt.2 (le_one_key _))
  rcases eq_or_ne v 1 with rfl | hv
  · rw [map_one]
    exact iff_of_true (lt_one_key fun h => hu (α.injective (h.trans (map_one α).symm)))
      (lt_one_key hu)
  have := ribbonBtw_map hα 1 u v
  simpa [ribbonBtw_one_left, hu, hv, lt_iff_ribbonKey] using this

/-- An automorphism fixing the relator preserves linking of lifts. -/
theorem not_linked_map {α : MulAut (FreeGroup (Fin g ⊕ Fin g))} (hα : α ∈ wordStabilizer g)
    {x y : FreeGroup (Fin g ⊕ Fin g)} :
    (∀ h, ¬Linked 1 (α x) h (h * α y)) ↔ ∀ h, ¬Linked 1 x h (h * y) := by
  have key : ∀ a b c d : FreeGroup (Fin g ⊕ Fin g), Linked (α a) (α b) (α c) (α d) ↔ Linked a b c d
      := fun a b c d => by
    simp only [Linked, between_map hα]
  constructor
  · intro hl h hlink
    refine hl (α h) ?_
    rwa [← map_mul, ← map_one α, key]
  · intro hl h hlink
    obtain ⟨h, rfl⟩ := α.surjective h
    rw [← map_mul, ← map_one α, key] at hlink
    exact hl h hlink

/-- Linking of lifts in the other order. -/
theorem not_linked_symm {x y : FreeGroup (Fin g ⊕ Fin g)} (hl : ∀ h, ¬Linked 1 x h (h * y))
    (h : FreeGroup (Fin g ⊕ Fin g)) :
    ¬Linked 1 y h (h * x) := fun hlink => hl h⁻¹ (by
  rw [← linked_mul_left h⁻¹, linked_comm] at hlink
  simpa using hlink)

/-- Braids move a loop of the chain up, fixing the loops and handles outside. -/
theorem exists_moveUp : ∀ (d : ℕ) (i : Fin (2 * g)) (hd : i.1 + d < 2 * g),
    ∃ α ∈ wordStabilizer g, α (chainLoop g i) = chainLoop g ⟨i + d, hd⟩ ∧
      (∀ l : Fin (2 * g), l.1 < i ∨ i.1 + d < l → α (chainLoop g l) = chainLoop g l) ∧
      ∀ j : Fin g, 2 * j.1 + 1 < i.1 → α (genA j) = genA j := by
  intro d
  induction d with
  | zero => exact fun i _ => ⟨1, one_mem _, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | succ d ih =>
    intro i hd
    obtain ⟨α, hα, hval, hfix, hlow⟩ := ih i (by omega)
    obtain ⟨β, hβ, hβval, hβfix, hβlow, -⟩ :=
      exists_chainBraid (⟨i + d, by omega⟩ : Fin (2 * g)) (by simp only; omega)
    refine ⟨β * α, mul_mem hβ hα, ?_, fun l hl => ?_, fun j hj => ?_⟩
    · rw [MulAut.mul_apply, hval, hβval]
      rfl
    · rw [MulAut.mul_apply, hfix l (by omega), hβfix l (by simp only; omega)]
    · rw [MulAut.mul_apply, hlow j hj, (hβlow j (by simp only; omega)).1]

/-- Braids move two loops of the chain, in their order, to the last two. -/
theorem exists_toLastPair {n : ℕ} {i j : Fin (2 * (n + 1))} (hij : i < j) :
    ∃ α ∈ wordStabilizer (n + 1),
      α (chainLoop (n + 1) i) = genA (Fin.last n) * genB (Fin.last n) ∧
        α (chainLoop (n + 1) j) = genA (Fin.last n) := by
  have hij' : (i : ℕ) < j := hij
  obtain ⟨α, hα, hval, hfix, -⟩ := exists_moveUp (2 * n + 1 - j) j (by omega)
  obtain ⟨β, hβ, hβval, hβfix, -⟩ := exists_moveUp (2 * n - i) i (by omega)
  refine ⟨β * α, mul_mem hβ hα, ?_, ?_⟩
  · rw [MulAut.mul_apply, hfix i (by omega), hβval, show (⟨i + (2 * n - i), _⟩ :
      Fin (2 * (n + 1))) = ⟨2 * (Fin.last n : ℕ), by simp⟩ from Fin.ext (by simp; omega),
      chainLoop_two_mul, chainTail_of_le (by simp), mul_one]
  · rw [MulAut.mul_apply, hval, hβfix _ (by simp only; omega), show (⟨j + (2 * n + 1 - j), _⟩ :
      Fin (2 * (n + 1))) = ⟨2 * (Fin.last n : ℕ) + 1, by simp; omega⟩ from Fin.ext (by simp; omega),
      chainLoop_two_mul_add_one, chainTail_of_le (by simp), mul_one]

/-- Braids move a loop of the chain to the last one, fixing the handles well below it. -/
theorem exists_toLast {n : ℕ} (i : Fin (2 * (n + 1))) :
    ∃ α ∈ wordStabilizer (n + 1), α (chainLoop (n + 1) i) = genA (Fin.last n) ∧
      ∀ j : Fin (n + 1), 2 * j.1 + 1 < i.1 → α (genA j) = genA j := by
  obtain ⟨α, hα, hval, -, hlow⟩ := exists_moveUp (2 * n + 1 - i) i (by omega)
  refine ⟨α, hα, ?_, hlow⟩
  rw [hval, show (⟨i + (2 * n + 1 - i), _⟩ : Fin (2 * (n + 1))) =
    ⟨2 * (Fin.last n : ℕ) + 1, by simp; omega⟩ from Fin.ext (by simp; omega),
    chainLoop_two_mul_add_one, chainTail_of_le (by simp), mul_one]

/-- The keys of the loops `a j` and their inverses. -/
theorem ribbonKey_genA (j : Fin g) :
    ribbonKey (genA j) = [4 * (j : ℕ), 4 * g] ∧
      ribbonKey (genA j)⁻¹ = [4 * (j : ℕ) + 2, 4 * g] :=
  ⟨ribbonKey_mk_singleton (Sum.inl j, true),
    ribbonKey_mk_singleton (Sum.inl j, false)⟩

/-- The keys of `a j b j` and its inverse. -/
theorem ribbonKey_genA_mul_genB (j : Fin g) :
    ribbonKey (genA j * genB j) = [4 * (j : ℕ), 4 * (j : ℕ) + 3, 4 * g] ∧
      ∃ t, ribbonKey (genA j * genB j)⁻¹ = [4 * (j : ℕ) + 1, t, 4 * g] := by
  refine ⟨?_, ⟨turn g (4 * (j : ℕ) + 3) (4 * (j : ℕ) + 2), ?_⟩⟩
  · have := Boundaries.ribbonKey_mk_pair (g := g) (s := (Sum.inl j, true))
      (t := (Sum.inr j, true)) (by simp)
    simp only [letterRank, Bool.not_true, turn, Nat.not_lt.2 (Nat.le_succ _), if_false] at this
    exact this
  · rw [mul_inv_rev]
    exact Boundaries.ribbonKey_mk_pair (g := g) (s := (Sum.inr j, false))
      (t := (Sum.inl j, false)) (by simp)

/-- The last two loops are not linked. -/
theorem not_linked_genA_genA_mul_genB (j : Fin g) (h : FreeGroup (Fin g ⊕ Fin g)) :
    ¬Linked 1 (genA j) h (h * (genA j * genB j)) := by
  intro hl
  have ha : (FreeGroup.mk [(Sum.inl j, true)] : FreeGroup (Fin g ⊕ Fin g)) = genA j := rfl
  have hb : (FreeGroup.mk [(Sum.inr j, true)] : FreeGroup (Fin g ⊕ Fin g)) = genB j := rfl
  by_cases hmid : h * genA j = 1 ∨ h * genA j = genA j
  · rcases hmid with e | e
    · obtain rfl : h = (genA j)⁻¹ := eq_inv_of_mul_eq_one_left e
      rw [inv_mul_cancel_left] at hl
      have kb : ribbonKey (genB j) = [4 * (j : ℕ) + 3, 4 * g] :=
        ribbonKey_mk_singleton (Sum.inr j, true)
      have := j.isLt
      simp only [Linked, Between, lt_iff_ribbonKey, (ribbonKey_genA j).1, (ribbonKey_genA j).2,
        kb, ribbonKey_one, List.cons_lt_cons_iff, List.not_lt_nil, and_false, or_false] at hl
      omega
    · obtain rfl : h = 1 := mul_eq_right.1 e
      rcases hl with ⟨h₁, -⟩ | ⟨-, h₂⟩
      exacts [h₁.ne_left rfl, h₂.ne_right rfl]
  · push Not at hmid
    have key : ∀ {c}, Between 1 c (genA j) → c ≠ 1 ∧ c ≠ genA j := fun hb =>
      ⟨hb.ne_left.symm, hb.ne_right⟩
    have key' : ∀ {c}, Between (genA j) c 1 → c ≠ 1 ∧ c ≠ genA j := fun hb =>
      ⟨hb.ne_right, hb.ne_left.symm⟩
    have side : ∀ {c d}, c ≠ 1 → c ≠ genA j → d ≠ 1 → d ≠ genA j →
        (d = c * genA j ∨ d = c * genB j) → (Between 1 c (genA j) ↔ Between 1 d (genA j)) := by
      intro c d c₁ c₂ d₁ d₂ hd
      rcases hd with rfl | rfl
      · have := ribbonBtw_edge_iff 1 (Sum.inl j, true) (Sum.inl j, true) (r := c) c₁
          (by rwa [one_mul]) d₁ (by rwa [one_mul])
        rwa [one_mul] at this
      · have := ribbonBtw_edge_iff 1 (Sum.inl j, true) (Sum.inr j, true) (r := c) c₁
          (by rwa [one_mul]) d₁ (by rwa [one_mul])
        rwa [one_mul] at this
    have hiff : ∀ {c d}, Between 1 c (genA j) → Between (genA j) d 1 →
        (c = h ∧ d = h * (genA j * genB j) ∨ c = h * (genA j * genB j) ∧ d = h) → False := by
      intro c d hc hd he
      obtain ⟨c₁, c₂⟩ := key hc
      obtain ⟨d₁, d₂⟩ := key' hd
      have hcd : Between 1 c (genA j) ↔ Between 1 d (genA j) := by
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (side c₁ c₂ hmid.1 hmid.2 (Or.inl rfl)).trans
            (side hmid.1 hmid.2 d₁ d₂ (Or.inr (mul_assoc _ _ _).symm))
        · exact ((side d₁ d₂ hmid.1 hmid.2 (Or.inl rfl)).trans
            (side hmid.1 hmid.2 c₁ c₂ (Or.inr (mul_assoc _ _ _).symm))).symm
      exact hd.asymm (hcd.1 hc)
    rcases hl with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    exacts [hiff h₁ h₂ (Or.inl ⟨rfl, rfl⟩), hiff h₁ h₂ (Or.inr ⟨rfl, rfl⟩)]

/-- A loop of the chain is simple, and its leaving end comes before its arriving one. -/
theorem chainLoop_self (i : Fin (2 * g)) :
    chainLoop g i ≠ 1 ∧ chainLoop g i < (chainLoop g i)⁻¹ ∧
      ∀ h, ¬Linked 1 (chainLoop g i) h (h * chainLoop g i) := by
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by have := i.isLt; omega⟩
  obtain ⟨α, hα, hval, -⟩ := exists_toLast i
  refine ⟨fun h => ?_, ?_, (not_linked_map hα).1 fun h => ?_⟩
  · rw [h, map_one] at hval
    exact FreeGroup.of_ne_one _ hval.symm
  · rw [← map_lt_map_iff hα, map_inv, hval, lt_iff_ribbonKey, (ribbonKey_genA _).1,
      (ribbonKey_genA _).2]
    exact List.cons_lt_cons_iff.2 (Or.inl (by omega))
  · rw [hval]
    have := not_linked_edges 1 h (Sum.inl (Fin.last n), true) (Sum.inl (Fin.last n), true)
    rwa [one_mul] at this

/-- **The chain is interleaved.** For `i < j` the ends come in the order `c i`, `c j`, `(c i)⁻¹`,
`(c j)⁻¹`, and no lifts of the two loops are linked. -/
theorem chainLoop_pattern {i j : Fin (2 * g)} (hij : i < j) :
    chainLoop g i < chainLoop g j ∧ chainLoop g j < (chainLoop g i)⁻¹ ∧
      (chainLoop g i)⁻¹ < (chainLoop g j)⁻¹ ∧
      ∀ h, ¬Linked 1 (chainLoop g i) h (h * chainLoop g j) := by
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
  obtain ⟨α, hα, hi, hj⟩ := exists_toLastPair hij
  obtain ⟨hka, hka'⟩ := ribbonKey_genA (Fin.last n)
  obtain ⟨hkab, t, hkab'⟩ := ribbonKey_genA_mul_genB (Fin.last n)
  refine ⟨?_, ?_, ?_, (not_linked_map hα).1 ?_⟩
  · rw [← map_lt_map_iff hα, hi, hj, lt_iff_ribbonKey, hka, hkab]
    exact List.cons_lt_cons_iff.2
      (Or.inr ⟨rfl, List.cons_lt_cons_iff.2 (Or.inl (by simp only [Fin.val_last]; omega))⟩)
  · rw [← map_lt_map_iff hα, map_inv, hi, hj, lt_iff_ribbonKey, hka, hkab']
    exact List.cons_lt_cons_iff.2 (Or.inl (by omega))
  · rw [← map_lt_map_iff hα, map_inv, map_inv, hi, hj, lt_iff_ribbonKey, hka', hkab']
    exact List.cons_lt_cons_iff.2 (Or.inl (by omega))
  · rw [hi, hj]
    exact not_linked_symm (not_linked_genA_genA_mul_genB _)

/-- Two protected loops are not linked. -/
theorem not_linked_genA (i j : Fin g) (h : FreeGroup (Fin g ⊕ Fin g)) : ¬Linked 1 (genA i) h
    (h * genA j) := by
  have := not_linked_edges 1 h (Sum.inl i, true) (Sum.inl j, true)
  rwa [one_mul] at this

/-- The ends of two protected loops. -/
theorem genA_lt_genA {i j : Fin g} (hij : i < j) :
    genA i < (genA i)⁻¹ ∧ (genA i)⁻¹ < genA j := by
  have : (i : ℕ) < j := hij
  rw [lt_iff_ribbonKey, lt_iff_ribbonKey, (ribbonKey_genA i).1, (ribbonKey_genA i).2,
    (ribbonKey_genA j).1]
  exact ⟨List.cons_lt_cons_iff.2 (Or.inl (by omega)), List.cons_lt_cons_iff.2 (Or.inl (by omega))⟩

/-- A protected loop comes before, and misses, the loops of the chain after it. -/
theorem genA_lt_chainLoop {j : Fin g} {i : Fin (2 * g)} (hji : 2 * j.1 + 1 < i.1) :
    (genA j)⁻¹ < chainLoop g i ∧ ∀ h, ¬Linked 1 (genA j) h (h * chainLoop g i) := by
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
  obtain ⟨α, hα, hval, hlow⟩ := exists_toLast i
  refine ⟨?_, (not_linked_map hα).1 ?_⟩
  · rw [← map_lt_map_iff hα, map_inv, hlow j hji, hval]
    exact (genA_lt_genA (Fin.lt_def.2 (by simp; omega))).2
  · rw [hlow j hji, hval]
    exact not_linked_genA _ _

/-- The chain is a loop system. -/
theorem isLoopSystem_chainLoop : IsLoopSystem (chainLoop g) where
  ne_one i := (chainLoop_self i).1
  germ_injective := by
    have hself := fun i : Fin (2 * g) => (chainLoop_self i).2.1
    have hpat := fun {i j : Fin (2 * g)} (h : i < j) => chainLoop_pattern h
    have key : ∀ {i j : Fin (2 * g)}, i < j → ∀ a b,
        germ (chainLoop g) (i, a) ≠ germ (chainLoop g) (j, b) := by
      intro i j h a b e
      obtain ⟨h₁, h₂, h₃, -⟩ := hpat h
      rcases a <;> rcases b <;> simp only [germ_true, germ_false] at e
      · exact h₃.ne e
      · exact h₂.ne e.symm
      · exact ((h₁.trans h₂).trans h₃).ne e
      · exact h₁.ne e
    rintro ⟨i, a⟩ ⟨j, b⟩ e
    rcases lt_trichotomy i j with h | rfl | h
    · exact absurd e (key h a b)
    · rcases a <;> rcases b <;> simp only [germ_true, germ_false] at e
      · rfl
      · exact absurd e (hself i).ne'
      · exact absurd e (hself i).ne
      · rfl
    · exact absurd e.symm (key h b a)
  not_linked i j h := by
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact (chainLoop_pattern hij).2.2.2 h
    · exact (chainLoop_self i).2.2 h
    · exact not_linked_symm (chainLoop_pattern hij).2.2.2 h

/-- Protected loops followed by a suffix of the chain. -/
def markedFamily (g p m : ℕ) :
    {j : Fin g // j.1 < p} ⊕ {i : Fin (2 * g) // m ≤ i.1} → FreeGroup (Fin g ⊕ Fin g) :=
  Sum.elim (fun j => genA j.1) fun i => chainLoop g i.1

/-- Protected loops with a suffix of the chain above them form a loop system. -/
theorem isLoopSystem_markedFamily (h2p : 2 * p ≤ m) : IsLoopSystem (markedFamily g p m) where
  ne_one := Sum.rec (fun j => FreeGroup.of_ne_one _) fun i => (chainLoop_self i.1).1
  germ_injective := by
    have hlow : ∀ (j : {j : Fin g // j.1 < p}) a (i : {i : Fin (2 * g) // m ≤ i.1}) b,
        germ (markedFamily g p m) (Sum.inl j, a) < germ (markedFamily g p m) (Sum.inr i, b) := by
      intro j a i b
      have h₁ := (genA_lt_chainLoop (j := j.1) (i := i.1)
        (by have := j.2; have := i.2; omega)).1
      have h₂ : genA j.1 < (genA j.1 : FreeGroup (Fin g ⊕ Fin g))⁻¹ := by
        rw [lt_iff_ribbonKey, (ribbonKey_genA j.1).1, (ribbonKey_genA j.1).2]
        exact List.cons_lt_cons_iff.2 (Or.inl (by omega))
      have h₃ := (chainLoop_self i.1).2.1
      rcases a <;> rcases b <;>
        simp only [germ_true, germ_false, markedFamily, Sum.elim_inl, Sum.elim_inr]
      exacts [h₁.trans h₃, h₁, h₂.trans (h₁.trans h₃), h₂.trans h₁]
    rintro ⟨x | x, a⟩ ⟨y | y, b⟩ e
    · have := congrArg ribbonKey e
      rcases a <;> rcases b <;>
        simp only [germ_true, germ_false, markedFamily, Sum.elim_inl, (ribbonKey_genA _).1,
          (ribbonKey_genA _).2, List.cons.injEq, and_true] at this
      all_goals
        first
          | omega
          | (obtain rfl : x = y := Subtype.ext (Fin.ext (by omega))
             rfl)
    · exact absurd e (hlow x a y b).ne
    · exact absurd e (hlow y b x a).ne'
    · have := isLoopSystem_chainLoop.germ_injective (a₁ := (x.1, a)) (a₂ := (y.1, b))
        (by rcases a <;> rcases b <;> exact e)
      simp only [Prod.mk.injEq] at this
      rw [Subtype.ext this.1, this.2]
  not_linked := by
    rintro (x | x) (y | y) h
    · exact not_linked_genA x.1 y.1 h
    · exact (genA_lt_chainLoop (by have := x.2; have := y.2; omega)).2 h
    · exact not_linked_symm (genA_lt_chainLoop (by have := x.2; have := y.2; omega)).2 h
    · exact isLoopSystem_chainLoop.not_linked x.1 y.1 h

/-- The chain with the odd loops below `m` replaced by their `a j`. -/
private def mixedFamily (g m : ℕ) (i : Fin (2 * g)) : FreeGroup (Fin g ⊕ Fin g) :=
  if i.1 < m ∧ i.1 % 2 = 1 then genA ⟨i.1 / 2, by omega⟩ else chainLoop g i

/-- The mixed family has independent classes. -/
private theorem linearIndependent_homClass_mixedFamily (m : ℕ) :
    LinearIndependent ℚ fun i : Fin (2 * g) => homClass (mixedFamily g m i) := by
  refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ ?_
  swap
  · rw [Fintype.card_fin, Module.finrank_pi, Fintype.card_sum, Fintype.card_fin]
    omega
  set V := Submodule.span ℚ (Set.range fun i : Fin (2 * g) => homClass (mixedFamily g m i))
  have hv : ∀ i, homClass (mixedFamily g m i) ∈ V := fun i => Submodule.subset_span ⟨i, rfl⟩
  have key : ∀ d k, k + d = g → homClass (chainTail g k) ∈ V ∧ ∀ j : Fin g, k ≤ j.1 →
      homClass (genA j) ∈ V ∧ homClass (genB j) ∈ V := by
    intro d
    induction d with
    | zero =>
      intro k hk
      refine ⟨?_, fun j hj => absurd j.isLt (by omega)⟩
      rw [chainTail_of_le (by omega), homClass_one]
      exact V.zero_mem
    | succ d ih =>
      intro k hk
      obtain ⟨j, rfl⟩ : ∃ j : Fin g, j.1 = k := ⟨⟨k, by omega⟩, rfl⟩
      obtain ⟨hT, hrest⟩ := ih (j.1 + 1) (by omega)
      have hA : homClass (genA j) ∈ V := by
        have := hv ⟨2 * j.1 + 1, by omega⟩
        simp only [mixedFamily] at this
        split_ifs at this
        · rwa [show (⟨(2 * j.1 + 1) / 2, _⟩ : Fin g) = j from Fin.ext (by simp only; omega)] at this
        · rw [chainLoop_two_mul_add_one, homClass_mul] at this
          simpa using V.sub_mem this hT
      have hB : homClass (genB j) ∈ V := by
        have := hv ⟨2 * j.1, by omega⟩
        simp only [mixedFamily, show (2 * j.1) % 2 ≠ 1 by omega, and_false, if_false,
          chainLoop_two_mul, homClass_mul] at this
        have h' := V.sub_mem (V.sub_mem this hT) hA
        simpa using h'
      refine ⟨?_, fun i hi => ?_⟩
      · rw [chainTail_eq]
        simp only [homClass_mul, homClass_inv]
        exact V.add_mem (V.add_mem (V.add_mem hA hB) (V.neg_mem hA)) hT
      · rcases Nat.eq_or_lt_of_le hi with h | h
        · obtain rfl : i = j := Fin.ext h.symm
          exact ⟨hA, hB⟩
        · exact hrest i h
  rw [← (Pi.basisFun ℚ (Fin g ⊕ Fin g)).span_eq]
  refine Submodule.span_le.2 (Set.range_subset_iff.2 fun x => ?_)
  rw [SetLike.mem_coe, Pi.basisFun_apply, ← homClass_of]
  rcases x with j | j
  exacts [((key g 0 (by omega)).2 j (Nat.zero_le _)).1,
    ((key g 0 (by omega)).2 j (Nat.zero_le _)).2]

/-- The classes of protected loops and of a suffix of the chain above them are independent. -/
theorem linearIndependent_homClass_markedFamily (h2p : 2 * p ≤ m) :
    LinearIndependent ℚ fun i => homClass (markedFamily g p m i) := by
  let f : {j : Fin g // j.1 < p} ⊕ {i : Fin (2 * g) // m ≤ i.1} → Fin (2 * g) :=
    Sum.elim (fun j => ⟨2 * j.1.1 + 1, by omega⟩) fun i => i.1
  have hf : Function.Injective f := by
    rintro (x | x) (y | y) e <;> have := congrArg Fin.val e <;>
      simp only [f, Sum.elim_inl, Sum.elim_inr] at this
    · exact congrArg Sum.inl (Subtype.ext (Fin.ext (by omega)))
    · exact absurd this (by have := x.2; have := y.2; omega)
    · exact absurd this (by have := x.2; have := y.2; omega)
    · exact congrArg Sum.inr (Subtype.ext (Fin.ext this))
  convert (linearIndependent_homClass_mixedFamily m).comp f hf using 1
  funext x
  rcases x with x | x
  · have := x.2
    change homClass (genA x.1) = homClass (mixedFamily g m ⟨2 * x.1.1 + 1, by omega⟩)
    rw [mixedFamily, if_pos (show 2 * x.1.1 + 1 < m ∧ (2 * x.1.1 + 1) % 2 = 1 by omega)]
    congr 2
    exact Fin.ext (show x.1.1 = (2 * x.1.1 + 1) / 2 by omega)
  · have := x.2
    change homClass (chainLoop g x.1) = homClass (mixedFamily g m x.1)
    rw [mixedFamily, if_neg (by omega)]

end

end StableMappingClass.FreeModel
