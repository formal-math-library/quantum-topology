import Canon.Bridge.Proofs.SmithConjecture.Core.CellCount
import Canon.Published3.Surface.Pseudosurface

/-!
# Incidences of the cells of a surface

The proof of the Smith conjecture counts the cells of incidence systems of dimension two, given by
finite sets of cells with their sides.  Those in which every face has a side and every edge is the
side of a face are the official pseudosurfaces with finitely many cells.

## Main results

* `Published3.Links.Pseudosurface.isPseudosurface_iff`: incidence systems.
* `Published3.Links.Pseudosurface.isPseudosurface_iff_of_isCellSurface`: systems of finite sets of
  points.
* `Published3.Links.Pseudosurface.sumSides_eq`: the coboundary of a function on the cells.
-/

open Finset Relation SmithConjecture.CellCount

namespace Published3.Links.Pseudosurface

variable {β : Type*} [DecidableEq β] {V Ed Fa : Finset β} {b₁ b₂ : β → Finset β}

/-- The sides of the cells of one dimension, which are cells of the dimension below. -/
def sidesIn (A B : Finset β) (b : β → Finset β) (u : B) : Finset A :=
  (b u).subtype (· ∈ A)

theorem mem_sidesIn {A B : Finset β} {b : β → Finset β} {u : B} {a : A} :
    a ∈ sidesIn A B b u ↔ a.1 ∈ b u :=
  mem_subtype

theorem card_filter_sidesIn {A B : Finset β} {b : β → Finset β} {u : B} (hb : b u ⊆ A)
    (P : β → Prop) [DecidablePred P] [DecidablePred fun a : A => P a] :
    ((sidesIn A B b u).filter fun a : A => P a).card = ((b u).filter P).card := by
  rw [← card_map (Function.Embedding.subtype (· ∈ A))]
  congr 1
  ext a
  simp only [mem_map, mem_filter, mem_sidesIn, Function.Embedding.subtype_apply]
  exact ⟨fun ⟨a, h, e⟩ => e ▸ h, fun h => ⟨⟨a, hb h.1⟩, h, rfl⟩⟩

omit [DecidableEq β] in
/-- A chain of elements with a property is one in the subtype. -/
theorem reflTransGen_subtype {r : β → β → Prop} {P : β → Prop} (hr : ∀ a c, r a c → P a ∧ P c)
    {v w : β} (h : ReflTransGen r v w) (hv : P v) (hw : P w) :
    ReflTransGen (fun a c : Subtype P => r a c) ⟨v, hv⟩ ⟨w, hw⟩ := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact (ih (hr _ _ h).1).tail h

/-- **Incidence systems.**  An incidence system is a pseudosurface if every face has a side and
every edge is the side of a face, and every finite pseudosurface is such a system. -/
theorem isPseudosurface_iff (h₁ : ∀ e ∈ Ed, b₁ e ⊆ V) (h₂ : ∀ u ∈ Fa, b₂ u ⊆ Ed) :
    IsPseudosurfaceWithBoundary (sidesIn V Ed b₁) (sidesIn Ed Fa b₂) ↔
      IsIncidence V Ed Fa b₁ b₂ ∧ (∀ u ∈ Fa, (b₂ u).Nonempty) ∧ ∀ e ∈ Ed, ∃ u ∈ Fa, e ∈ b₂ u := by
  classical
  have hcard : ∀ e : Ed, (sidesIn V Ed b₁ e).card = (b₁ e).card := fun e => by
    simpa using card_filter_sidesIn (u := e) (h₁ e e.2) fun _ => True
  have hdeg : ∀ e : Ed, {u : Fa | e ∈ sidesIn Ed Fa b₂ u}.encard =
      (Fa.filter (e.1 ∈ b₂ ·)).card := fun e => by
    rw [← Subtype.val_injective.encard_image, ← Set.encard_coe_eq_coe_finsetCard]
    congr 1
    ext u
    simp only [Set.mem_image, Set.mem_ofPred_eq, mem_sidesIn, coe_filter]
    exact ⟨fun ⟨u, h, e⟩ => e ▸ ⟨u.2, h⟩, fun h => ⟨⟨u, h.1⟩, h.2, rfl⟩⟩
  constructor
  · intro h
    refine ⟨⟨h.nonempty.elim fun u => ⟨u, u.2⟩, h₁, fun e he => ?_, h₂, fun u hu v => ?_,
      fun e he => ?_, fun v hv w hw => ?_, fun u hu w hw => ?_⟩, fun u hu => ?_, fun e he => ?_⟩
    · rw [← hcard ⟨e, he⟩]
      exact h.card_ends _
    · by_cases hv : v ∈ V
      · have h0 := h.even_card ⟨u, hu⟩ ⟨v, hv⟩
        simp only [mem_sidesIn] at h0
        rwa [card_filter_sidesIn (h₂ u hu) (v ∈ b₁ ·)] at h0
      · rw [filter_eq_empty_iff.2 fun e he hve => hv (h₁ e (h₂ u hu he) hve)]
        simp
    · have h0 := h.encard_le ⟨e, he⟩
      rw [hdeg] at h0
      exact_mod_cast h0
    · exact (h.vertices_joined ⟨v, hv⟩ ⟨w, hw⟩).lift Subtype.val fun a c ⟨e, ha, hc⟩ =>
        ⟨e, e.2, mem_sidesIn.1 ha, mem_sidesIn.1 hc⟩
    · exact (h.faces_joined ⟨u, hu⟩ ⟨w, hw⟩).lift Subtype.val fun a c ⟨e, ha, hc⟩ =>
        ⟨e, e.2, ⟨a.2, mem_sidesIn.1 ha⟩, c.2, mem_sidesIn.1 hc⟩
    · obtain ⟨e, he⟩ := h.sides_nonempty ⟨u, hu⟩
      exact ⟨e, mem_sidesIn.1 he⟩
    · obtain ⟨u, hu⟩ := h.exists_mem_sides ⟨e, he⟩
      exact ⟨u, u.2, mem_sidesIn.1 hu⟩
  · rintro ⟨h, hF, hE⟩
    refine ⟨h.nonempty.elim fun u hu => ⟨⟨u, hu⟩⟩, fun u => ?_, fun e => ?_, fun e => ?_,
      fun u v => ?_, fun e => ?_, fun v w => ?_, fun u w => ?_⟩
    · obtain ⟨e, he⟩ := hF u u.2
      exact ⟨⟨e, h₂ u u.2 he⟩, mem_sidesIn.2 he⟩
    · obtain ⟨u, hu, he⟩ := hE e e.2
      exact ⟨⟨u, hu⟩, mem_sidesIn.2 he⟩
    · rw [hcard]
      exact h.card₁ e e.2
    · simp only [mem_sidesIn]
      rw [card_filter_sidesIn (h₂ u u.2) (v.1 ∈ b₁ ·)]
      exact h.even u u.2 v
    · rw [hdeg]
      exact_mod_cast h.degree_le e e.2
    · exact ReflTransGen.mono (fun a c ⟨e, he, ha, hc⟩ =>
        ⟨⟨e, he⟩, mem_sidesIn.2 ha, mem_sidesIn.2 hc⟩) _ _ (reflTransGen_subtype (P := (· ∈ V))
          (fun a c ⟨e, he, ha, hc⟩ => ⟨h₁ e he ha, h₁ e he hc⟩) (h.joined₀ v v.2 w w.2) v.2 w.2)
    · exact ReflTransGen.mono (fun a c ⟨e, he, ha, hc⟩ =>
        ⟨⟨e, he⟩, mem_sidesIn.2 ha.2, mem_sidesIn.2 hc.2⟩) _ _ (reflTransGen_subtype (P := (· ∈ Fa))
          (fun a c ⟨e, he, ha, hc⟩ => ⟨ha.1, hc.1⟩) (h.joined₂ u u.2 w w.2) u.2 w.2)

/-- **The coboundary.** -/
theorem sumSides_eq (A B : Finset β) (b : β → Finset β) :
    sumSides A B b = coboundaryModTwo (sidesIn A B b) := by
  refine LinearMap.ext fun ψ => funext fun u => ?_
  simp only [sumSides, coboundaryModTwo, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.pi_apply,
    LinearMap.sum_apply, LinearMap.proj_apply]
  rw [← sum_filter]
  exact sum_congr (by ext a; simp [mem_sidesIn]) fun _ _ => rfl

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {m : ℕ}

/-- **Cell surfaces.**  The sets of `m`, `m + 1` and `m + 2` points that form the cells of a surface
form a pseudosurface exactly when every edge is the side of a face. -/
theorem isPseudosurface_iff_of_isCellSurface (h : IsCellSurface F m) :
    IsPseudosurfaceWithBoundary (sidesIn (cells F m) (cells F (m + 1)) (sides F m))
      (sidesIn (cells F (m + 1)) (cells F (m + 2)) (sides F (m + 1))) ↔
      ∀ e ∈ cells F (m + 1), ∃ u ∈ cells F (m + 2), e ⊆ u := by
  have hi := h.isIncidence
  rw [isPseudosurface_iff hi.subset₁ hi.subset₂, and_iff_right hi]
  have hside : ∀ e ∈ cells F (m + 1), ∀ u, e ∈ sides F (m + 1) u ↔ e ⊆ u := fun e he u =>
    ⟨fun h => (mem_sides.1 h).2, fun h => mem_filter.2 ⟨he, h⟩⟩
  constructor
  · rintro ⟨-, hE⟩ e he
    obtain ⟨u, hu, heu⟩ := hE e he
    exact ⟨u, hu, (hside e he u).1 heu⟩
  · refine fun hE => ⟨fun u hu => ?_, fun e he => ?_⟩
    · obtain ⟨e, he, heu⟩ := h.exists_side u hu
      exact ⟨e, (hside e he u).2 heu⟩
    · obtain ⟨u, hu, heu⟩ := hE e he
      exact ⟨u, hu, (hside e he u).2 heu⟩

end Published3.Links.Pseudosurface
