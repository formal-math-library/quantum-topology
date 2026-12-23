import Mathlib.Data.Finset.Image
import Mathlib.Data.Sym.Sym2

/-!
# Partners in a set of disjoint pairs

In a finite set of disjoint pairs every element has a partner, the other element of its pair; an
element in no pair is its own partner.

## Main definitions

* `SharedLemmasB.StrandFourTerm.IsPairing`: finite sets of disjoint pairs.
* `SharedLemmasB.StrandFourTerm.partner`: the partner of an element.
-/

namespace SharedLemmasB.StrandFourTerm

variable {α β : Type*} {C : Finset (Sym2 α)}

/-- A finite set of pairs of different elements, no element in two of them. -/
def IsPairing (C : Finset (Sym2 α)) : Prop :=
  (∀ e, s(e, e) ∉ C) ∧ ∀ e f g, s(e, f) ∈ C → s(e, g) ∈ C → f = g

open Classical in
/-- The partner of an element; an element in no pair is its own partner. -/
noncomputable def partner (C : Finset (Sym2 α)) (e : α) : α :=
  if h : ∃ f, s(e, f) ∈ C then h.choose else e

/-- The two elements of a pair are partners. -/
theorem partner_of_mem (hC : IsPairing C) {e f : α} (h : s(e, f) ∈ C) : partner C e = f := by
  have h' : ∃ f, s(e, f) ∈ C := ⟨f, h⟩
  rw [partner, dif_pos h']
  exact hC.2 _ _ _ h'.choose_spec h

/-- An element in no pair is its own partner. -/
theorem partner_of_forall {e : α} (h : ∀ f, s(e, f) ∉ C) : partner C e = e :=
  dif_neg fun ⟨f, hf⟩ => h f hf

/-- Different partners form a pair. -/
theorem mem_of_partner_eq {e f : α} (h : partner C e = f) (hef : e ≠ f) : s(e, f) ∈ C := by
  by_cases h' : ∃ f, s(e, f) ∈ C
  · rw [partner, dif_pos h'] at h
    exact h ▸ h'.choose_spec
  · exact absurd (partner_of_forall (not_exists.1 h') ▸ h) hef

/-- An element has the same partner in two sets with the same pairs at this element. -/
theorem partner_congr {C' : Finset (Sym2 α)} (hC : IsPairing C) (hC' : IsPairing C') {e : α}
    (h : ∀ f, s(e, f) ∈ C ↔ s(e, f) ∈ C') : partner C e = partner C' e := by
  by_cases he : ∃ f, s(e, f) ∈ C
  · obtain ⟨f, hf⟩ := he
    rw [partner_of_mem hC hf, partner_of_mem hC' ((h f).1 hf)]
  · push Not at he
    rw [partner_of_forall he, partner_of_forall fun f hf => he f ((h f).2 hf)]

/-- The partner of the partner of an element is the element. -/
theorem partner_partner (hC : IsPairing C) (e : α) : partner C (partner C e) = e := by
  by_cases h : ∃ f, s(e, f) ∈ C
  · obtain ⟨f, hf⟩ := h
    rw [partner_of_mem hC hf, partner_of_mem hC (Sym2.eq_swap ▸ hf)]
  · push Not at h
    rw [partner_of_forall h, partner_of_forall h]

/-- An element is its own partner exactly when it is in no pair. -/
theorem partner_eq_self (hC : IsPairing C) {e : α} : partner C e = e ↔ ∀ f, s(e, f) ∉ C := by
  refine ⟨fun h f hf => ?_, partner_of_forall⟩
  rw [partner_of_mem hC hf] at h
  exact hC.1 e (h ▸ hf)

/-- A pair of two new elements may be added. -/
theorem IsPairing.insert [DecidableEq α] (hC : IsPairing C) {e f : α} (hef : e ≠ f)
    (he : ∀ g, s(e, g) ∉ C) (hf : ∀ g, s(f, g) ∉ C) : IsPairing (insert s(e, f) C) := by
  refine ⟨fun g hg => ?_, fun x y z hy hz => ?_⟩
  · rcases Finset.mem_insert.1 hg with h | h
    · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hef rfl
    · exact hC.1 g h
  · rcases Finset.mem_insert.1 hy with h | h <;> rcases Finset.mem_insert.1 hz with h' | h'
    · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (Sym2.congr_right.1 h').symm
      · exact (Sym2.congr_right.1 (h'.trans Sym2.eq_swap)).symm
    · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd h' (he z)
      · exact absurd h' (hf z)
    · rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd h (he y)
      · exact absurd h (hf y)
    · exact hC.2 x y z h h'

variable [DecidableEq β] {f : α → β}

/-- The pairs of the image of an element are the images of its pairs. -/
theorem mem_image_map (hf : Function.Injective f) {x : α} {e : β} :
    s(f x, e) ∈ C.image (Sym2.map f) ↔ ∃ y, e = f y ∧ s(x, y) ∈ C := by
  constructor
  · intro h
    obtain ⟨c, hc, h⟩ := Finset.mem_image.1 h
    induction c using Sym2.ind with
    | _ u v =>
      rw [Sym2.map_mk, Sym2.eq_iff] at h
      rcases h with ⟨h1, rfl⟩ | ⟨rfl, h1⟩
      · exact ⟨v, rfl, hf h1 ▸ hc⟩
      · exact ⟨u, rfl, by rw [← hf h1, Sym2.eq_swap]; exact hc⟩
  · rintro ⟨y, rfl, h⟩
    exact Finset.mem_image_of_mem (Sym2.map f) h

/-- An element of a pair of the image is the image of an element. -/
theorem exists_eq_of_mem_image {e g : β} (h : s(e, g) ∈ C.image (Sym2.map f)) : ∃ x, f x = e := by
  obtain ⟨c, -, h⟩ := Finset.mem_image.1 h
  obtain ⟨x, -, hx⟩ := Sym2.mem_map.1 (h ▸ Sym2.mem_mk_left e g)
  exact ⟨x, hx⟩

/-- The image under a one-to-one map of a set of disjoint pairs. -/
theorem IsPairing.image (hC : IsPairing C) (hf : Function.Injective f) :
    IsPairing (C.image (Sym2.map f)) := by
  refine ⟨fun e he => ?_, fun e g k hg hk => ?_⟩
  · obtain ⟨x, rfl⟩ := exists_eq_of_mem_image he
    obtain ⟨y, hy, h⟩ := (mem_image_map hf).1 he
    exact hC.1 x (hf hy ▸ h)
  · obtain ⟨x, rfl⟩ := exists_eq_of_mem_image hg
    obtain ⟨y, rfl, h⟩ := (mem_image_map hf).1 hg
    obtain ⟨z, rfl, h'⟩ := (mem_image_map hf).1 hk
    rw [hC.2 _ _ _ h h']

end SharedLemmasB.StrandFourTerm
