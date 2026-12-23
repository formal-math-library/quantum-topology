/-
The incidences of the sides of a core and of a prism.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.Cells

/-!
# The corners of cores and prisms

A core has a corner for every rim label `e`: there the side in the face `e 0`, the one at the
corner `e 1` and the one along the edge on which `e 0` and `e 2` vanish meet.  A prism read from
the face `c` has one for each end and each label with `e 0 = c`.  Sides that meet two by two meet
at a corner.

## Main definitions and results

* `NormalSurfaces.coreCorner`, `NormalSurfaces.prismCorner`.
* `NormalSurfaces.exists_coreCorner`, `NormalSurfaces.exists_prismCorner`.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv

namespace NormalSurfaces

/-- The pair of the coordinates that are small on the strip at a corner. -/
def stripPair (e : Perm (Fin 4)) : {P : Finset (Fin 4) // P.card = 2} :=
  ⟨{e 0, e 2}, Finset.card_pair (e.injective.ne (by decide))⟩

/-- The sides that meet at a corner of a core. -/
def coreCorner (e : Perm (Fin 4)) : Finset CoreSide :=
  {.inl (e 0), .inr (.inl (e 1)), .inr (.inr (stripPair e))}

/-- The labels of the corners of a prism read from the face `c`. -/
abbrev PrismLabel (c : Fin 4) : Type := Bool × {e : Perm (Fin 4) // e 0 = c}

/-- The sides that meet at a corner of a prism. -/
def prismCorner (c : Fin 4) (j : PrismLabel c) : Finset PrismSide :=
  {.inl j.1, .inr (.inl (j.2.1 1)), .inr (.inr (j.2.1 2))}

/-- Two sides of a core which meet. -/
def CoreMeets : CoreSide → CoreSide → Prop
  | .inl a, .inr (.inl b) | .inr (.inl b), .inl a => a ≠ b
  | .inl a, .inr (.inr P) | .inr (.inr P), .inl a => a ∈ P.1
  | .inr (.inl b), .inr (.inr P) | .inr (.inr P), .inr (.inl b) => b ∉ P.1
  | .inl _, .inl _ | .inr (.inl _), .inr (.inl _) | .inr (.inr _), .inr (.inr _) => False

/-- Two sides of a prism read from `c` which meet. -/
def PrismMeets (c : Fin 4) : PrismSide → PrismSide → Prop
  | .inl _, .inr (.inl b) | .inr (.inl b), .inl _ => b ≠ c
  | .inl _, .inr (.inr b) | .inr (.inr b), .inl _ => b ≠ c
  | .inr (.inl b), .inr (.inr b') | .inr (.inr b'), .inr (.inl b) => b ≠ b' ∧ b ≠ c ∧ b' ≠ c
  | .inl _, .inl _ | .inr (.inl _), .inr (.inl _) | .inr (.inr _), .inr (.inr _) => False

/-- If every side at a corner can be avoided at a neighbouring corner, the sets of sides of the
corners are patterns. -/
theorem pattern_of_neighbours {I J : Type*} [DecidableEq I] {T : J → Finset I}
    (h : ∀ j, ∀ i ∈ T j, ∃ j', (T j).erase i ⊆ T j' ∧ i ∉ T j') :
    ∀ j, ∀ S ⊆ T j, ∀ i ∉ S, ∃ j', S ⊆ T j' ∧ i ∉ T j' := by
  intro j S hS i hi
  by_cases hij : i ∈ T j
  · obtain ⟨j', h1, h2⟩ := h j i hij
    exact ⟨j', fun a ha => h1 (Finset.mem_erase.2 ⟨fun e => hi (e ▸ ha), hS ha⟩), h2⟩
  · exact ⟨j, hS, hij⟩

/-- The patterns of the corners of a core. -/
theorem coreCorner_pattern :
    ∀ e, ∀ S ⊆ coreCorner e, ∀ i ∉ S, ∃ e', S ⊆ coreCorner e' ∧ i ∉ coreCorner e' := by
  refine pattern_of_neighbours fun e i hi => ?_
  simp only [coreCorner, Finset.mem_insert, Finset.mem_singleton] at hi
  have ne : ∀ i j, i ≠ j → e i ≠ e j := fun i j => e.injective.ne
  have hp : ∀ a b c : Fin 4, b ≠ c → a ≠ c → ({a, b} : Finset (Fin 4)) ≠ {a, c} := by decide
  rcases hi with rfl | rfl | rfl
  · refine ⟨e * swap 0 2, fun a ha => ?_, by simp [coreCorner, ne 0 2 (by decide)]⟩
    simp only [coreCorner, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    simpa [stripPair, swap_apply_of_ne_of_ne, Finset.pair_comm (e 0)] using
      Or.inr (ha.2.resolve_left ha.1)
  · refine ⟨e * swap 1 3, fun a ha => ?_,
      by simp [coreCorner, swap_apply_of_ne_of_ne, ne 1 3 (by decide)]⟩
    simp only [coreCorner, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    simpa [stripPair, swap_apply_of_ne_of_ne] using
      ha.2.imp_right fun h => (Or.inr (h.resolve_left ha.1) : a = Sum.inr (Sum.inl (e 3)) ∨ _)
  · refine ⟨e * swap 2 3, fun a ha => ?_, by simp [coreCorner, stripPair,
      swap_apply_of_ne_of_ne, hp _ _ _ (ne 2 3 (by decide)) (ne 0 3 (by decide))]⟩
    simp only [coreCorner, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    rcases ha.2 with h | h | h
    exacts [Or.inl (by simpa [swap_apply_of_ne_of_ne] using h),
      Or.inr (.inl (by simpa [swap_apply_of_ne_of_ne] using h)), (ha.1 h).elim]

/-- The patterns of the corners of a prism. -/
theorem prismCorner_pattern (c : Fin 4) :
    ∀ j, ∀ S ⊆ prismCorner c j, ∀ i ∉ S, ∃ j', S ⊆ prismCorner c j' ∧ i ∉ prismCorner c j' := by
  refine pattern_of_neighbours fun j i hi => ?_
  obtain ⟨b, e, he⟩ := j
  simp only [prismCorner, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · refine ⟨(!b, ⟨e, he⟩), fun a ha => ?_, by simp [prismCorner]⟩
    simp only [prismCorner, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    exact Or.inr (ha.2.resolve_left ha.1)
  · refine ⟨(b, ⟨e * swap 1 3, by simpa [swap_apply_of_ne_of_ne] using he⟩), fun a ha => ?_,
      by simp [prismCorner, swap_apply_of_ne_of_ne]⟩
    simp only [prismCorner, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    simpa [swap_apply_of_ne_of_ne] using
      ha.2.imp_right fun h => (Or.inr (h.resolve_left ha.1) : a = Sum.inr (Sum.inl (e 3)) ∨ _)
  · refine ⟨(b, ⟨e * swap 2 3, by simpa [swap_apply_of_ne_of_ne] using he⟩), fun a ha => ?_,
      by simp [prismCorner, swap_apply_of_ne_of_ne]⟩
    simp only [prismCorner, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    simpa [swap_apply_of_ne_of_ne] using
      ha.2.imp_right fun h => (Or.inl (h.resolve_right ha.1) : _ ∨ a = Sum.inr (Sum.inr (e 3)))

/-- To find a corner for sets of sides which meet two by two it is enough to do so for one side
of each kind at most. -/
theorem exists_subset_of_meets {α β γ J : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {T : J → Finset (α ⊕ β ⊕ γ)} {M : α ⊕ β ⊕ γ → α ⊕ β ⊕ γ → Prop} {S : Finset (α ⊕ β ⊕ γ)}
    (hα : ∀ a a', ¬M (.inl a) (.inl a')) (hβ : ∀ a a', ¬M (.inr (.inl a)) (.inr (.inl a')))
    (hγ : ∀ a a', ¬M (.inr (.inr a)) (.inr (.inr a')))
    (hS : ∀ i ∈ S, ∀ i' ∈ S, i ≠ i' → M i i')
    (key : ∀ (oa : Option α) (ob : Option β) (oc : Option γ),
      (∀ a ∈ oa, Sum.inl a ∈ S) → (∀ b ∈ ob, Sum.inr (Sum.inl b) ∈ S) →
      (∀ c ∈ oc, Sum.inr (Sum.inr c) ∈ S) → ∃ j, (∀ a ∈ oa, Sum.inl a ∈ T j) ∧
        (∀ b ∈ ob, Sum.inr (Sum.inl b) ∈ T j) ∧ ∀ c ∈ oc, Sum.inr (Sum.inr c) ∈ T j) :
    ∃ j, S ⊆ T j := by
  classical
  have pick : ∀ {δ : Type} (f : δ → α ⊕ β ⊕ γ), Function.Injective f →
      (∀ a a', ¬M (f a) (f a')) → ∃ o : Option δ, ∀ a, a ∈ o ↔ f a ∈ S := by
    intro δ f hf hM
    by_cases h : ∃ a, f a ∈ S
    · obtain ⟨a, ha⟩ := h
      exact ⟨some a, fun a' => ⟨fun e => (Option.some.inj e) ▸ ha, fun ha' =>
        congrArg some (hf (by_contra fun hne => hM a a' (hS _ ha _ ha' hne)))⟩⟩
    · exact ⟨none, fun a => ⟨fun e => (Option.not_mem_none a e).elim, fun ha => (h ⟨a, ha⟩).elim⟩⟩
  obtain ⟨oa, hoa⟩ := pick Sum.inl Sum.inl_injective hα
  obtain ⟨ob, hob⟩ := pick (fun b : β => Sum.inr (Sum.inl b))
    (fun _ _ h => Sum.inl_injective (Sum.inr_injective h)) hβ
  obtain ⟨oc, hoc⟩ := pick (fun c : γ => Sum.inr (Sum.inr c))
    (fun _ _ h => Sum.inr_injective (Sum.inr_injective h)) hγ
  obtain ⟨j, hja, hjb, hjc⟩ := key oa ob oc (fun a => (hoa a).1) (fun b => (hob b).1)
    fun c => (hoc c).1
  refine ⟨j, fun i hi => ?_⟩
  rcases i with a | b | c
  exacts [hja a ((hoa a).2 hi), hjb b ((hob b).2 hi), hjc c ((hoc c).2 hi)]

/-- Three different corners extend to a renaming of all. -/
theorem exists_perm_of_triple {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ e : Perm (Fin 4), e 0 = a ∧ e 1 = b ∧ e 2 = c := by
  have h : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c → ∃ d, Function.Bijective ![a, b, c, d] := by
    decide
  obtain ⟨d, hd⟩ := h a b c hab hac hbc
  exact ⟨Equiv.ofBijective _ hd, rfl, rfl, rfl⟩

set_option synthInstance.maxSize 1024 in
/-- Sides of a core which meet two by two lie at one corner. -/
theorem exists_coreCorner {S : Finset CoreSide}
    (hS : ∀ i ∈ S, ∀ i' ∈ S, i ≠ i' → CoreMeets i i') : ∃ e, S ⊆ coreCorner e := by
  refine exists_subset_of_meets (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) hS
    fun oa ob oc ha hb hc => ?_
  have key : ∀ (oa ob : Option (Fin 4)) (oc : Option {P : Finset (Fin 4) // P.card = 2}),
      (∀ a b, oa = some a → ob = some b → a ≠ b) →
      (∀ a P, oa = some a → oc = some P → a ∈ P.1) →
      (∀ b P, ob = some b → oc = some P → b ∉ P.1) →
      ∃ a b c : Fin 4, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (∀ a', oa = some a' → a' = a) ∧
        (∀ b', ob = some b' → b' = b) ∧ ∀ P, oc = some P → P.1 = {a, c} := by decide +kernel
  obtain ⟨a, b, c, hab, hac, hbc, h₁, h₂, h₃⟩ := key oa ob oc
    (fun a b h h' => hS _ (ha a h) _ (hb b h') (by simp))
    (fun a P h h' => hS _ (ha a h) _ (hc P h') (by simp))
    (fun b P h h' => hS _ (hb b h) _ (hc P h') (by simp))
  obtain ⟨e, rfl, rfl, rfl⟩ := exists_perm_of_triple hab hac hbc
  exact ⟨e, fun a' h => by simp [coreCorner, h₁ a' h], fun b' h => by simp [coreCorner, h₂ b' h],
    fun P h => by simp [coreCorner, stripPair, Subtype.ext_iff, h₃ P h]⟩

/-- A side of a prism read from `c` which occurs. -/
def IsPrismSide (c : Fin 4) : PrismSide → Prop
  | .inl _ => True
  | .inr (.inl b) | .inr (.inr b) => b ≠ c

/-- Sides of a prism which meet two by two lie at one corner. -/
theorem exists_prismCorner (c : Fin 4) {S : Finset PrismSide} (hok : ∀ i ∈ S, IsPrismSide c i)
    (hS : ∀ i ∈ S, ∀ i' ∈ S, i ≠ i' → PrismMeets c i i') : ∃ j, S ⊆ prismCorner c j := by
  refine exists_subset_of_meets (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) hS
    fun oa ob oc ha hb hc => ?_
  have key : ∀ (c : Fin 4) (ob oc : Option (Fin 4)),
      (∀ b, ob = some b → b ≠ c) → (∀ d, oc = some d → d ≠ c) →
      (∀ b d, ob = some b → oc = some d → b ≠ d) →
      ∃ b d : Fin 4, c ≠ b ∧ c ≠ d ∧ b ≠ d ∧ (∀ b', ob = some b' → b' = b) ∧
        ∀ d', oc = some d' → d' = d := by decide +kernel
  obtain ⟨b, d, hcb, hcd, hbd, h₂, h₃⟩ := key c ob oc (fun b h => hok _ (hb b h))
    (fun d h => hok _ (hc d h)) fun b d h h' => (hS _ (hb b h) _ (hc d h') (by simp)).1
  obtain ⟨e, he, rfl, rfl⟩ := exists_perm_of_triple hcb hcd hbd
  refine ⟨(oa.getD false, ⟨e, he⟩), fun a h => ?_, fun b' h => by simp [prismCorner, h₂ b' h],
    fun d' h => by simp [prismCorner, h₃ d' h]⟩
  simp [prismCorner, Option.mem_def.1 h]

/-- The renaming of the sides between the two readings of a prism. -/
def swapSide (c m : Fin 4) : PrismSide → PrismSide :=
  Sum.map Bool.not (Sum.map (swap c m) (swap c m))

end NormalSurfaces
