/-
Removing finitely many points from a surface without boundary adds that many punctures.
-/
import Canon.Surface.Basic

/-!
# Punctures

A surface of genus `g` with `p` punctures and no boundary is, by `Surface.IsOfType`, a copy of
the standard closed surface of genus `g` with `p` points removed.  Removing a finite set `V` of
further points gives a surface of genus `g` with `p + |V|` punctures: in particular a closed
surface of genus `g` with a finite set `V` of points removed has type `(g, 0, |V|)`.

## Main results

* `Surface.IsOfType.compl_finset`: the complement of a finite set `V` in a surface of type
  `(g, 0, p)` has type `(g, 0, p + |V|)`.
* `Surface.IsOfType.compl_finset_of_closed`: the complement of a finite set `V` in a closed
  surface of genus `g` has type `(g, 0, |V|)`.
-/

open Set

namespace Surface

variable {S : Type*} [TopologicalSpace S]

/-- The complement of a finite set `V` of points in a surface of genus `g` with `p` punctures
and no boundary is a surface of genus `g` with `p + |V|` punctures. -/
theorem IsOfType.compl_finset {g p : ℕ} (h : IsOfType S g 0 p) (V : Finset S) :
    IsOfType {x : S // x ∉ V} g 0 (p + V.card) := by
  classical
  obtain ⟨D, P, hD, hpair, hdisj, hcard, ⟨e⟩⟩ := h
  have hU : ∀ x : S, ((e x : standard g)) ∉ P := fun x hx =>
    (e x).2 (Or.inr (Finset.mem_coe.2 hx))
  have hinj : Function.Injective fun x : S => (e x : standard g) :=
    Subtype.val_injective.comp e.injective
  refine ⟨D, P ∪ V.image (fun x => (e x : standard g)), hD, hpair, fun j => Fin.elim0 j, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ hinj, hcard]
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hz'
    exact hU x hz
  · have hmem : ∀ x : {x : S // x ∉ V}, ((e x.1 : standard g)) ∈
        ((⋃ j, D j '' Metric.ball 0 1) ∪
          ((P ∪ V.image (fun x => (e x : standard g)) : Finset (standard g)) :
            Set (standard g)))ᶜ := by
      rintro ⟨x, hx⟩ hmem
      rcases hmem with hmem | hmem
      · exact (e x).2 (Or.inl hmem)
      · rcases Finset.mem_union.1 (Finset.mem_coe.1 hmem) with hP | hV
        · exact hU x hP
        · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 hV
          have hyx' : y = x := hinj hyx
          exact hx (hyx' ▸ hy)
    have hback : ∀ z : ↥((⋃ j, D j '' Metric.ball 0 1) ∪
        ((P ∪ V.image (fun x => (e x : standard g)) : Finset (standard g)) :
          Set (standard g)))ᶜ,
        (z : standard g) ∈ ((⋃ j, D j '' Metric.ball 0 1) ∪ (P : Set (standard g)))ᶜ := by
      rintro ⟨z, hz⟩ hmem
      apply hz
      rcases hmem with hmem | hmem
      · exact Or.inl hmem
      · exact Or.inr (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hmem)))
    have hback' : ∀ z : ↥((⋃ j, D j '' Metric.ball 0 1) ∪
        ((P ∪ V.image (fun x => (e x : standard g)) : Finset (standard g)) :
          Set (standard g)))ᶜ, e.symm ⟨z, hback z⟩ ∉ V := by
      rintro ⟨z, hz⟩ hV
      apply hz
      refine Or.inr (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨_, hV, ?_⟩)))
      simp
    refine ⟨⟨⟨fun x => ⟨(e x.1 : standard g), hmem x⟩, fun z => ⟨e.symm ⟨z, hback z⟩, hback' z⟩,
      ?_, ?_⟩, ?_, ?_⟩⟩
    · rintro ⟨x, hx⟩
      simp
    · rintro ⟨z, hz⟩
      simp
    · exact Continuous.subtype_mk
        (continuous_subtype_val.comp (e.continuous.comp continuous_subtype_val)) _
    · exact Continuous.subtype_mk (e.symm.continuous.comp
        (Continuous.subtype_mk continuous_subtype_val _)) _

/-- The complement of a finite set `V` of points in a closed surface of genus `g` is a surface
of genus `g` with `|V|` punctures. -/
theorem IsOfType.compl_finset_of_closed {g : ℕ} (h : IsOfType S g 0 0) (V : Finset S) :
    IsOfType {x : S // x ∉ V} g 0 V.card := by
  have := h.compl_finset V
  rwa [zero_add] at this

end Surface
