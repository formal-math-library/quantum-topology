/-
The lantern relation for the twists about curves cutting off blocks of handles.
-/
import Canon.Lemmas.StableMappingClass.TorelliAbelianisation.HandleTwist

/-!
# The lantern relation of three blocks of handles

The handles of a surface with one boundary circle are cut into the first `n`, the handle `n` and
the last one `n + 1`.  The three twists about curves cutting off two of the blocks multiply to the
product of the twists about the three blocks and the boundary.

## Main results

* `StableMappingClass.Handles.lantern`
-/

open scoped commutatorElement
open Surface Surface.Johnson
open StableMappingClass.Johnson

noncomputable section

namespace StableMappingClass.Handles

variable {k g n : ℕ}

/-- The handle of a generator. -/
abbrev handleOf (x : Fin g ⊕ Fin g) : Fin g :=
  Sum.elim id id x

/-- An automorphism that conjugates the first `m` handles by `c` does so to their product. -/
theorem map_prefixWord {φ : MulAut (FreeGroup (Fin g ⊕ Fin g))} {c : FreeGroup (Fin g ⊕ Fin g)}
    {m : ℕ} (h : ∀ x : Fin g ⊕ Fin g, (handleOf x : ℕ) < m →
      φ (FreeGroup.of x) = MulAut.conj c (FreeGroup.of x)) :
    φ (prefixWord g m) = MulAut.conj c (prefixWord g m) := by
  induction m with
  | zero => simp [prefixWord]
  | succ m ih =>
    rw [prefixWord, map_mul, map_mul, ih (fun x hx => h x (hx.trans (Nat.lt_succ_self m)))]
    congr 1
    split_ifs with hm
    · rw [map_commutatorElement, map_commutatorElement, h (.inl ⟨m, hm⟩) (Nat.lt_succ_self m),
        h (.inr ⟨m, hm⟩) (Nat.lt_succ_self m)]
    · simp

/-- The handle before the last. -/
abbrev beforeLast (n : ℕ) : Fin (n + 2) := (Fin.last n).castSucc

/-- The choice of the last two handles. -/
def lastPair (n : ℕ) : Fin 2 ↪o Fin (n + 2) :=
  OrderEmbedding.ofStrictMono ![beforeLast n, Fin.last (n + 1)] (by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [Fin.lt_def])

/-- The choice of one handle. -/
def single (i : Fin g) : Fin 1 ↪o Fin g :=
  OrderEmbedding.ofStrictMono ![i] fun a b hab => absurd hab (by rw [Subsingleton.elim a b]; simp)

/-- The range of a single handle. -/
@[simp] theorem mem_range_single {i j : Fin g} : j ∈ Set.range (single i) ↔ j = i := by
  constructor
  · rintro ⟨a, rfl⟩
    rw [Subsingleton.elim a 0]
    rfl
  · rintro rfl
    exact ⟨0, rfl⟩

/-- The range of the last two handles. -/
@[simp] theorem mem_range_lastPair {j : Fin (n + 2)} :
    j ∈ Set.range (lastPair n) ↔ j = beforeLast n ∨ j = Fin.last (n + 1) := by
  constructor
  · rintro ⟨a, rfl⟩
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- A twist fixes the other handles. -/
theorem twist_of_notMem (T : Fin k ↪o Fin g) {x : Fin g ⊕ Fin g}
    (hx : handleOf x ∉ Set.range T) : twist T (FreeGroup.of x) = FreeGroup.of x :=
  ext_of_notMem T _ hx

/-- A twist on the generators of a chosen handle, by the two products passed over. -/
theorem twist_apply_eq (T : Fin k ↪o Fin g) {x : Fin g ⊕ Fin g}
    {s t : FreeGroup (Fin g ⊕ Fin g)} (hx : handleOf x ∈ Set.range T)
    (hs : skip T (handleOf x : ℕ) = s) (ht : skip T g = t) :
    twist T (FreeGroup.of x) = MulAut.conj (s⁻¹ * surfaceRelator g * t⁻¹ * s) (FreeGroup.of x) := by
  obtain ⟨i, hi⟩ := hx
  rw [twist_apply T hi.symm, hi, hs, ht]

/-- A handle is among the first `n`, or is one of the last two. -/
theorem first_or_last (x : Fin (n + 2) ⊕ Fin (n + 2)) :
    (handleOf x : ℕ) < n ∨ handleOf x = beforeLast n ∨
      handleOf x = Fin.last (n + 1) := by
  rcases lt_trichotomy (handleOf x : ℕ) n with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (Fin.ext (h.trans rfl)))
  · refine Or.inr (Or.inr (Fin.ext ?_))
    have := (handleOf x).isLt
    simp only [Fin.val_last]
    omega

/-- The word as the product of the three blocks. -/
theorem surfaceRelator_eq_blocks (n : ℕ) : surfaceRelator (n + 2) =
    prefixWord (n + 2) n * comm (beforeLast n) * comm (Fin.last (n + 1)) := by
  rw [← prefixWord_self]
  conv_lhs => rw [prefixWord, prefixWord, dif_pos (show n + 1 < n + 2 by omega),
    dif_pos (show n < n + 2 by omega)]
  rfl

/-- **The lantern relation.** -/
theorem lantern (n : ℕ) :
    twist (Fin.castSuccOrderEmb (n := n + 1)) * twist (Fin.succAboveOrderEmb (beforeLast n)) *
        twist (lastPair n) =
      twist ((Fin.castSuccOrderEmb (n := n)).trans Fin.castSuccOrderEmb) *
        twist (single (beforeLast n)) * twist (single (Fin.last (n + 1))) *
        MulAut.conj (surfaceRelator (n + 2)) := by
  set P := prefixWord (n + 2) n with hP
  set u := comm (beforeLast n) with hu
  set v := comm (Fin.last (n + 1)) with hv
  set z₁ := twist (Fin.castSuccOrderEmb (n := n + 1)) with hz₁
  set z₂ := twist (Fin.succAboveOrderEmb (beforeLast n)) with hz₂
  set z₃ := twist (lastPair n) with hz₃
  set y₁ := twist ((Fin.castSuccOrderEmb (n := n)).trans Fin.castSuccOrderEmb) with hy₁
  set y₂ := twist (single (beforeLast n)) with hy₂
  set y₃ := twist (single (Fin.last (n + 1))) with hy₃
  have hR : surfaceRelator (n + 2) = P * u * v := surfaceRelator_eq_blocks n
  have hmem₁ : ∀ i : Fin (n + 2), i ∈ Set.range (Fin.castSuccOrderEmb (n := n + 1)) ↔
      (i : ℕ) < n + 1 := fun i => by
    constructor
    · rintro ⟨a, rfl⟩; exact a.isLt
    · exact fun h => ⟨⟨i, h⟩, Fin.ext rfl⟩
  have hmem₂ : ∀ i : Fin (n + 2), i ∈ Set.range (Fin.succAboveOrderEmb (beforeLast n)) ↔
      (i : ℕ) ≠ n := fun i => by
    rw [show Set.range (Fin.succAboveOrderEmb (beforeLast n)) = {beforeLast n}ᶜ from
      Fin.range_succAbove _]
    simp [Fin.ext_iff]
  have hmem₄ : ∀ i : Fin (n + 2),
      i ∈ Set.range ((Fin.castSuccOrderEmb (n := n)).trans Fin.castSuccOrderEmb) ↔
      (i : ℕ) < n := fun i => by
    constructor
    · rintro ⟨a, rfl⟩; exact a.isLt
    · exact fun h => ⟨⟨i, h⟩, Fin.ext rfl⟩
  have s₁ : ∀ m ≤ n + 1, skip (Fin.castSuccOrderEmb (n := n + 1)) m = 1 := fun m hm =>
    skip_eq_one _ fun i hi => (hmem₁ i).2 (by omega)
  have t₁ : skip (Fin.castSuccOrderEmb (n := n + 1)) (n + 2) = v :=
    (skip_succ_of_notMem _ (m := Fin.last (n + 1)) (by rw [hmem₁]; simp)).trans
      (by rw [Fin.val_last, s₁ _ le_rfl, one_mul])
  have s₂ : ∀ m ≤ n, skip (Fin.succAboveOrderEmb (beforeLast n)) m = 1 := fun m hm =>
    skip_eq_one _ fun i hi => (hmem₂ i).2 (by omega)
  have s₂' : skip (Fin.succAboveOrderEmb (beforeLast n)) (n + 1) = u :=
    (skip_succ_of_notMem _ (m := beforeLast n) (by rw [hmem₂]; simp)).trans
      (by rw [show (beforeLast n : ℕ) = n from rfl, s₂ _ le_rfl, one_mul])
  have t₂ : skip (Fin.succAboveOrderEmb (beforeLast n)) (n + 2) = u :=
    (skip_succ_of_mem _ (m := Fin.last (n + 1)) ((hmem₂ _).2 (by simp))).trans s₂'
  have s₃ : skip (lastPair n) n = P :=
    skip_eq_prefixWord _ fun i hi => by
        simp only [mem_range_lastPair, Fin.ext_iff, Fin.val_castSucc,
          Fin.val_last] at *
        omega
  have s₃' : skip (lastPair n) (n + 1) = P :=
    (skip_succ_of_mem _ (m := beforeLast n) (mem_range_lastPair.2 (Or.inl rfl))).trans s₃
  have t₃ : skip (lastPair n) (n + 2) = P :=
    (skip_succ_of_mem _ (m := Fin.last (n + 1)) (mem_range_lastPair.2 (Or.inr rfl))).trans s₃'
  have s₄ : ∀ m ≤ n, skip ((Fin.castSuccOrderEmb (n := n)).trans Fin.castSuccOrderEmb) m = 1 :=
    fun m hm => skip_eq_one _ fun i hi => (hmem₄ i).2 (by omega)
  have t₄ : skip ((Fin.castSuccOrderEmb (n := n)).trans Fin.castSuccOrderEmb) (n + 2) = u * v :=
    (skip_succ_of_notMem _ (m := Fin.last (n + 1)) (by rw [hmem₄]; simp)).trans (by
      rw [Fin.val_last]
      congr 1
      exact (skip_succ_of_notMem _ (m := beforeLast n) (by rw [hmem₄]; simp)).trans
        (by rw [show (beforeLast n : ℕ) = n from rfl, s₄ _ le_rfl, one_mul]))
  have s₅ : skip (single (beforeLast n)) n = P :=
    skip_eq_prefixWord _ fun i hi => by
        simp only [mem_range_single, Fin.ext_iff, Fin.val_castSucc,
          Fin.val_last] at *
        omega
  have t₅ : skip (single (beforeLast n)) (n + 2) = P * v :=
    (skip_succ_of_notMem _ (m := Fin.last (n + 1)) (by
        simp only [mem_range_single, Fin.ext_iff, Fin.val_castSucc,
          Fin.val_last] at *
        omega)).trans (by
      rw [Fin.val_last]
      congr 1
      exact (skip_succ_of_mem _ (m := beforeLast n) (mem_range_single.2 rfl)).trans s₅)
  have s₆ : skip (single (Fin.last (n + 1))) (n + 1) = P * u :=
    (skip_succ_of_notMem _ (m := beforeLast n) (by
        simp only [mem_range_single, Fin.ext_iff, Fin.val_castSucc,
          Fin.val_last] at *
        omega)).trans (by
      rw [show (beforeLast n : ℕ) = n from rfl]
      congr 1
      exact skip_eq_prefixWord _ fun i hi => by
          simp only [mem_range_single, Fin.ext_iff,
            Fin.val_last] at *
          omega)
  have t₆ : skip (single (Fin.last (n + 1))) (n + 2) = P * u :=
    (skip_succ_of_mem _ (m := Fin.last (n + 1)) (mem_range_single.2 rfl)).trans s₆
  -- the images of the generators in the three blocks
  have hA : ∀ x : Fin (n + 2) ⊕ Fin (n + 2), (handleOf x : ℕ) < n →
      z₁ (FreeGroup.of x) = MulAut.conj (P * u) (FreeGroup.of x) ∧
      z₂ (FreeGroup.of x) = MulAut.conj (P * u * v * u⁻¹) (FreeGroup.of x) ∧
      z₃ (FreeGroup.of x) = FreeGroup.of x ∧
      y₁ (FreeGroup.of x) = MulAut.conj P (FreeGroup.of x) ∧
      y₂ (FreeGroup.of x) = FreeGroup.of x ∧ y₃ (FreeGroup.of x) = FreeGroup.of x := by
    intro x hx
    refine ⟨?_, ?_, twist_of_notMem _ (by
        simp only [mem_range_lastPair, Fin.ext_iff, Fin.val_castSucc,
          Fin.val_last] at *
        omega), ?_,
      twist_of_notMem _ (by
          simp only [mem_range_single, Fin.ext_iff, Fin.val_castSucc,
            Fin.val_last] at *
          omega),
      twist_of_notMem _ (by
          simp only [mem_range_single, Fin.ext_iff,
            Fin.val_last] at *
          omega)⟩
    · rw [hz₁, twist_apply_eq _ ((hmem₁ _).2 (by omega)) (s₁ _ (by omega)) t₁, hR]
      exact congrArg (fun c => MulAut.conj c (FreeGroup.of x)) (by group)
    · rw [hz₂, twist_apply_eq _ ((hmem₂ _).2 (by omega)) (s₂ _ (by omega)) t₂, hR]
      exact congrArg (fun c => MulAut.conj c (FreeGroup.of x)) (by group)
    · rw [hy₁, twist_apply_eq _ ((hmem₄ _).2 hx) (s₄ _ hx.le) t₄, hR]
      exact congrArg (fun c => MulAut.conj c (FreeGroup.of x)) (by group)
  have hM : ∀ x : Fin (n + 2) ⊕ Fin (n + 2), handleOf x = beforeLast n →
      z₁ (FreeGroup.of x) = MulAut.conj (P * u) (FreeGroup.of x) ∧
      z₂ (FreeGroup.of x) = FreeGroup.of x ∧
      z₃ (FreeGroup.of x) = MulAut.conj (u * v) (FreeGroup.of x) ∧
      y₁ (FreeGroup.of x) = FreeGroup.of x ∧
      y₂ (FreeGroup.of x) = MulAut.conj u (FreeGroup.of x) ∧
      y₃ (FreeGroup.of x) = FreeGroup.of x := by
    intro x hx
    have hxn : (handleOf x : ℕ) = n := by rw [hx]; rfl
    refine ⟨?_, twist_of_notMem _ (by rw [hmem₂]; simpa using hxn), ?_,
      twist_of_notMem _ (by rw [hmem₄]; omega), ?_,
      twist_of_notMem _ (by
          simp only [mem_range_single, Fin.ext_iff, Fin.val_castSucc,
            Fin.val_last] at *
          omega)⟩
    · rw [hz₁, twist_apply_eq _ ((hmem₁ _).2 (by omega)) (s₁ _ (by omega)) t₁, hR]
      exact congrArg (fun c => MulAut.conj c (FreeGroup.of x)) (by group)
    · rw [hz₃, twist_apply_eq _ (mem_range_lastPair.2 (Or.inl hx))
        ((congrArg (skip _) hxn).trans s₃) t₃, hR]
      exact congrArg (fun c => MulAut.conj c (FreeGroup.of x)) (by group)
    · rw [hy₂, twist_apply_eq _ (mem_range_single.2 hx) ((congrArg (skip _) hxn).trans s₅) t₅,
        hR]
      exact congrArg (fun c => MulAut.conj c (FreeGroup.of x)) (by group)
  have hB : ∀ x : Fin (n + 2) ⊕ Fin (n + 2), handleOf x = Fin.last (n + 1) →
      z₁ (FreeGroup.of x) = FreeGroup.of x ∧
      z₂ (FreeGroup.of x) = MulAut.conj (u⁻¹ * P * u * v) (FreeGroup.of x) ∧
      z₃ (FreeGroup.of x) = MulAut.conj (u * v) (FreeGroup.of x) ∧
      y₁ (FreeGroup.of x) = FreeGroup.of x ∧ y₂ (FreeGroup.of x) = FreeGroup.of x ∧
      y₃ (FreeGroup.of x) = MulAut.conj v (FreeGroup.of x) := by
    intro x hx
    have hxn : (handleOf x : ℕ) = n + 1 := by rw [hx]; rfl
    refine ⟨twist_of_notMem _ (by rw [hmem₁]; omega), ?_, ?_,
      twist_of_notMem _ (by rw [hmem₄]; omega), twist_of_notMem _ (by
          simp only [mem_range_single, Fin.ext_iff, Fin.val_castSucc,
            Fin.val_last] at *
          omega),
      ?_⟩
    · rw [hz₂, twist_apply_eq _ ((hmem₂ _).2 (by omega)) ((congrArg (skip _) hxn).trans s₂') t₂,
        hR]
      exact congrArg (fun c => MulAut.conj c (FreeGroup.of x)) (by group)
    · rw [hz₃, twist_apply_eq _ (mem_range_lastPair.2 (Or.inr hx))
        ((congrArg (skip _) hxn).trans s₃') t₃, hR]
      exact congrArg (fun c => MulAut.conj c (FreeGroup.of x)) (by group)
    · rw [hy₃, twist_apply_eq _ (mem_range_single.2 hx) ((congrArg (skip _) hxn).trans s₆) t₆,
        hR]
      exact congrArg (fun c => MulAut.conj c (FreeGroup.of x)) (by group)
  -- the images of the three blocks
  have hu' : ∀ φ : MulAut (FreeGroup (Fin (n + 2) ⊕ Fin (n + 2))), φ u =
      ⁅φ (genA (beforeLast n)), φ (genB (beforeLast n))⁆ := fun φ => map_commutatorElement φ _ _
  have hv' : ∀ φ : MulAut (FreeGroup (Fin (n + 2) ⊕ Fin (n + 2))), φ v =
      ⁅φ (genA (Fin.last (n + 1))), φ (genB (Fin.last (n + 1)))⁆ :=
    fun φ => map_commutatorElement φ _ _
  have fix1 : ∀ φ : MulAut (FreeGroup (Fin (n + 2) ⊕ Fin (n + 2))),
      (∀ x : Fin (n + 2) ⊕ Fin (n + 2), (handleOf x : ℕ) < n →
        φ (FreeGroup.of x) = FreeGroup.of x) → φ P = P := fun φ h => by
    rw [hP, map_prefixWord (c := 1) (fun x hx => by rw [h x hx]; simp)]
    simp
  have hPs : z₁ P = MulAut.conj (P * u) P ∧ z₂ P = MulAut.conj (P * u * v * u⁻¹) P ∧ z₃ P = P ∧
      y₁ P = MulAut.conj P P ∧ y₂ P = P ∧ y₃ P = P :=
    ⟨map_prefixWord fun x hx => (hA x hx).1, map_prefixWord fun x hx => (hA x hx).2.1,
      fix1 _ fun x hx => (hA x hx).2.2.1, map_prefixWord fun x hx => (hA x hx).2.2.2.1,
      fix1 _ fun x hx => (hA x hx).2.2.2.2.1, fix1 _ fun x hx => (hA x hx).2.2.2.2.2⟩
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := hM (.inl (beforeLast n)) rfl
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := hM (.inr (beforeLast n)) rfl
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆⟩ := hB (.inl (Fin.last (n + 1))) rfl
  obtain ⟨d₁, d₂, d₃, d₄, d₅, d₆⟩ := hB (.inr (Fin.last (n + 1))) rfl
  have hus : z₁ u = MulAut.conj (P * u) u ∧ z₂ u = u ∧ z₃ u = MulAut.conj (u * v) u ∧
      y₁ u = u ∧ y₂ u = MulAut.conj u u ∧ y₃ u = u := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [hu', genA, genB, a₁, a₂, a₃, a₄, a₅, a₆, b₁, b₂, b₃, b₄, b₅, b₆,
        ← map_commutatorElement] <;> rfl
  have hvs : z₁ v = v ∧ z₂ v = MulAut.conj (u⁻¹ * P * u * v) v ∧ z₃ v = MulAut.conj (u * v) v ∧
      y₁ v = v ∧ y₂ v = v ∧ y₃ v = MulAut.conj v v := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [hv', genA, genB, c₁, c₂, c₃, c₄, c₅, c₆, d₁, d₂, d₃, d₄, d₅, d₆,
        ← map_commutatorElement] <;> rfl
  obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆⟩ := hPs
  obtain ⟨u₁, u₂, u₃, u₄, u₅, u₆⟩ := hus
  obtain ⟨v₁, v₂, v₃, v₄, v₅, v₆⟩ := hvs
  simp only [MulAut.conj_apply] at hA hM hB p₁ p₂ p₃ p₄ p₅ p₆ u₁ u₂ u₃ u₄ u₅ u₆ v₁ v₂ v₃ v₄ v₅ v₆
  refine MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun x => ?_)
  simp only [MulEquiv.coe_toMonoidHom, MulAut.mul_apply, MulAut.conj_apply, hR, map_mul, map_inv]
  rcases first_or_last x with h | h | h
  · obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := hA x h
    simp only [map_mul, map_inv, e₁, e₂, e₃, e₄, e₅, e₆, p₁, p₄, p₅, p₆,
      u₁, u₄, u₅, u₆, v₁, v₄, v₅, v₆]
    group
  · obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := hM x h
    simp only [map_mul, map_inv, e₁, e₂, e₃, e₄, e₅, e₆, p₁, p₄, p₅, p₆,
      u₁, u₂, u₄, u₅, u₆, v₁, v₂, v₄, v₅, v₆]
    group
  · obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := hB x h
    simp only [map_mul, map_inv, e₁, e₂, e₃, e₄, e₅, e₆, p₁, p₄, p₅, p₆,
      u₁, u₂, u₄, u₅, u₆, v₁, v₂, v₄, v₅, v₆]
    group

end StableMappingClass.Handles
