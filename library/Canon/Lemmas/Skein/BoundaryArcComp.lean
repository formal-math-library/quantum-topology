/-
Laws of the composite of embeddings of marked surfaces with boundary arcs.
-/
import Canon.Skein.BoundaryArcSurface

/-!
# Laws of the composite of embeddings of marked surfaces

The composite of embeddings of marked surfaces with boundary arcs
(`Skein.BoundaryArcSurface.Embedding.comp`), which carries the lexicographic order, is
associative, and composing with an embedding of a marked surface into itself whose map is the
identity does nothing.  An embedding `e` that carries every boundary arc `a` onto a boundary
arc, in the sense that `e ∘ a` is a boundary arc, sends different arcs into different arcs, so
its order is equality of boundary arcs; composing with such an embedding does not change the
order of an embedding.

## Main statements

* `Skein.BoundaryArcSurface.Embedding.le_iff_of_toFun_eq_id`: the order of an embedding of a
  marked surface into itself whose map is the identity is equality of boundary arcs.
* `Skein.BoundaryArcSurface.Embedding.comp_eq_right_of_toFun_eq_id`,
  `Skein.BoundaryArcSurface.Embedding.comp_eq_left_of_toFun_eq_id`: composing with such an
  embedding, on the left or on the right, does nothing.
* `Skein.BoundaryArcSurface.Embedding.comp_assoc`: the composite is associative.
* `Skein.BoundaryArcSurface.Embedding.ext_of_le_iff`: two embeddings with the same map whose
  orders agree on the boundary arcs are equal.
* `Skein.BoundaryArcSurface.Embedding.le_iff_of_comp_mem`,
  `Skein.BoundaryArcSurface.Embedding.ext_of_comp_mem`: the order of an embedding that carries
  boundary arcs onto boundary arcs is equality, and such an embedding is determined by its map.
* `Skein.BoundaryArcSurface.Embedding.comp_le_iff_of_comp_mem_right`,
  `Skein.BoundaryArcSurface.Embedding.comp_le_iff_of_comp_mem_left`: the order of a composite
  with such an embedding.
-/

universe u

namespace Skein

/-- A map `f` sends every arc `a` into the arc `f ∘ a`. -/
theorem sendsInto_comp_self {S S' : Type*} (f : S → S') (a : unitInterval → S) :
    SendsInto f a (f ∘ a) :=
  ⟨id, contDiff_id, fun s => by rw [deriv_id]; exact one_pos, fun t => ⟨t, rfl, rfl⟩⟩

namespace BoundaryArcSurface

namespace Embedding

variable {M N P : BoundaryArcSurface.{u}}

/-- The order of an embedding of a marked surface into itself whose map is the identity is
equality of boundary arcs: every boundary arc is sent into itself and into no other one. -/
theorem le_iff_of_toFun_eq_id (e : Embedding M M) (he : e.toFun = id)
    {a₁ a₂ : unitInterval → M} : e.le a₁ a₂ ↔ a₁ ∈ M.arcs ∧ a₁ = a₂ := by
  constructor
  · intro h
    obtain ⟨ha₁, ha₂, b, hb, h₁, h₂⟩ := e.exists_of_le a₁ a₂ h
    rw [he] at h₁ h₂
    exact ⟨ha₁, (M.eq_of_sendsInto ha₁ hb (SendsInto.id a₁) h₁).trans
      (M.eq_of_sendsInto ha₂ hb (SendsInto.id a₂) h₂).symm⟩
  · rintro ⟨ha, rfl⟩
    exact e.le_refl _ ha

/-- Composing on the left with an embedding of a marked surface into itself whose map is the
identity does nothing. -/
theorem comp_eq_right_of_toFun_eq_id (e : Embedding M M) (he : e.toFun = id)
    (f : Embedding M N) : e.comp f = f := by
  have hs : ∀ a : unitInterval → M, SendsInto e.toFun a a := fun a => by
    rw [he]
    exact SendsInto.id a
  refine Embedding.ext (by change f.toFun ∘ e.toFun = f.toFun; rw [he]; rfl) ?_
  funext a₁ a₂
  refine propext ⟨?_, fun h => ?_⟩
  · rintro ⟨ha₁, ha₂, b₁, hb₁, b₂, hb₂, h₁, h₂, h⟩
    obtain rfl := M.eq_of_sendsInto ha₁ hb₁ (hs a₁) h₁
    obtain rfl := M.eq_of_sendsInto ha₂ hb₂ (hs a₂) h₂
    rcases h with ⟨h, -⟩ | ⟨rfl, -⟩
    · exact h
    · exact f.le_refl _ ha₁
  · obtain ⟨ha₁, ha₂, -⟩ := f.exists_of_le a₁ a₂ h
    refine ⟨ha₁, ha₂, a₁, ha₁, a₂, ha₂, hs a₁, hs a₂, ?_⟩
    by_cases h' : a₁ = a₂
    · exact Or.inr ⟨h', (e.le_iff_of_toFun_eq_id he).2 ⟨ha₁, h'⟩⟩
    · exact Or.inl ⟨h, h'⟩

/-- Composing on the right with an embedding of a marked surface into itself whose map is the
identity does nothing. -/
theorem comp_eq_left_of_toFun_eq_id (f : Embedding M N) (e : Embedding N N)
    (he : e.toFun = id) : f.comp e = f := by
  refine Embedding.ext (by change e.toFun ∘ f.toFun = f.toFun; rw [he]; rfl) ?_
  funext a₁ a₂
  refine propext ⟨?_, fun h => ?_⟩
  · rintro ⟨-, -, b₁, -, b₂, -, -, -, ⟨h, hne⟩ | ⟨-, h⟩⟩
    · exact absurd ((e.le_iff_of_toFun_eq_id he).1 h).2 hne
    · exact h
  · obtain ⟨ha₁, ha₂, b, hb, h₁, h₂⟩ := f.exists_of_le a₁ a₂ h
    exact ⟨ha₁, ha₂, b, hb, b, hb, h₁, h₂, Or.inr ⟨rfl, h⟩⟩

/-- The composite of embeddings of marked surfaces is associative. -/
theorem comp_assoc {Q : BoundaryArcSurface.{u}} (f : Embedding M N) (g : Embedding N P)
    (h : Embedding P Q) : (f.comp g).comp h = f.comp (g.comp h) := by
  refine Embedding.ext rfl ?_
  funext a₁ a₂
  by_cases ha : a₁ ∈ M.arcs ∧ a₂ ∈ M.arcs
  · obtain ⟨ha₁, ha₂⟩ := ha
    obtain ⟨b₁, hb₁, hab₁⟩ := f.exists_sendsInto a₁ ha₁
    obtain ⟨b₂, hb₂, hab₂⟩ := f.exists_sendsInto a₂ ha₂
    obtain ⟨c₁, hc₁, hbc₁⟩ := g.exists_sendsInto b₁ hb₁
    obtain ⟨c₂, hc₂, hbc₂⟩ := g.exists_sendsInto b₂ hb₂
    have key₁ := (f.comp g).comp_le_iff h ha₁ ha₂ hc₁ hc₂ (hbc₁.comp hab₁) (hbc₂.comp hab₂)
    have key₂ := f.comp_le_iff (g.comp h) ha₁ ha₂ hb₁ hb₂ hab₁ hab₂
    have key₃ := f.comp_le_iff g ha₁ ha₂ hb₁ hb₂ hab₁ hab₂
    have key₄ := g.comp_le_iff h hb₁ hb₂ hc₁ hc₂ hbc₁ hbc₂
    have hbc : b₁ = b₂ → c₁ = c₂ := by
      rintro rfl
      exact P.eq_of_sendsInto hc₁ hc₂ hbc₁ hbc₂
    refine propext (key₁.trans (Iff.trans ?_ key₂.symm))
    rw [key₃, key₄]
    constructor
    · rintro (⟨hle, hne⟩ | ⟨rfl, ⟨hle, hne⟩ | ⟨rfl, hle⟩⟩)
      · exact Or.inl ⟨Or.inl ⟨hle, hne⟩, fun e => hne (hbc e)⟩
      · exact Or.inl ⟨Or.inr ⟨rfl, hle⟩, hne⟩
      · exact Or.inr ⟨rfl, hle⟩
    · rintro (⟨⟨hle, hne⟩ | ⟨rfl, hle⟩, hne'⟩ | ⟨rfl, hle⟩)
      · exact Or.inl ⟨hle, hne⟩
      · exact Or.inr ⟨rfl, Or.inl ⟨hle, hne'⟩⟩
      · exact Or.inr ⟨hbc rfl, Or.inr ⟨rfl, hle⟩⟩
  · refine propext ⟨fun h' => absurd ?_ ha, fun h' => absurd ?_ ha⟩
    · obtain ⟨h₁, h₂, -⟩ := ((f.comp g).comp h).exists_of_le a₁ a₂ h'
      exact ⟨h₁, h₂⟩
    · obtain ⟨h₁, h₂, -⟩ := (f.comp (g.comp h)).exists_of_le a₁ a₂ h'
      exact ⟨h₁, h₂⟩

/-- Two embeddings with the same map whose orders agree on the boundary arcs are equal. -/
theorem ext_of_le_iff {f g : Embedding M N} (h : f.toFun = g.toFun)
    (h' : ∀ a₁ ∈ M.arcs, ∀ a₂ ∈ M.arcs, f.le a₁ a₂ ↔ g.le a₁ a₂) : f = g := by
  refine Embedding.ext h ?_
  funext a₁ a₂
  by_cases ha : a₁ ∈ M.arcs ∧ a₂ ∈ M.arcs
  · exact propext (h' a₁ ha.1 a₂ ha.2)
  · refine propext ⟨fun h₁ => absurd ?_ ha, fun h₁ => absurd ?_ ha⟩
    · obtain ⟨h₁, h₂, -⟩ := f.exists_of_le a₁ a₂ h₁
      exact ⟨h₁, h₂⟩
    · obtain ⟨h₁, h₂, -⟩ := g.exists_of_le a₁ a₂ h₁
      exact ⟨h₁, h₂⟩

/-- The order of an embedding `e` that carries every boundary arc `a` onto a boundary arc, in
the sense that `e ∘ a` is a boundary arc, is equality of boundary arcs: different boundary arcs
are sent into different boundary arcs. -/
theorem le_iff_of_comp_mem (e : Embedding M N) (he : ∀ a ∈ M.arcs, e.toFun ∘ a ∈ N.arcs)
    {a₁ a₂ : unitInterval → M} : e.le a₁ a₂ ↔ a₁ ∈ M.arcs ∧ a₁ = a₂ := by
  constructor
  · intro h
    obtain ⟨ha₁, ha₂, b, hb, h₁, h₂⟩ := e.exists_of_le a₁ a₂ h
    refine ⟨ha₁, e.isEmbedding.injective.comp_left ?_⟩
    exact (N.eq_of_sendsInto (he a₁ ha₁) hb (sendsInto_comp_self _ a₁) h₁).trans
      (N.eq_of_sendsInto (he a₂ ha₂) hb (sendsInto_comp_self _ a₂) h₂).symm
  · rintro ⟨ha, rfl⟩
    exact e.le_refl _ ha

/-- Two embeddings with the same map are equal if the map carries every boundary arc onto a
boundary arc. -/
theorem ext_of_comp_mem {f g : Embedding M N} (h : f.toFun = g.toFun)
    (hf : ∀ a ∈ M.arcs, f.toFun ∘ a ∈ N.arcs) : f = g :=
  ext_of_le_iff h fun a₁ _ a₂ _ => by
    rw [f.le_iff_of_comp_mem hf, g.le_iff_of_comp_mem (h ▸ hf)]

/-- If two embeddings carry every boundary arc onto a boundary arc, so does their
composite. -/
theorem comp_comp_mem {f : Embedding M N} {g : Embedding N P}
    (hf : ∀ a ∈ M.arcs, f.toFun ∘ a ∈ N.arcs) (hg : ∀ b ∈ N.arcs, g.toFun ∘ b ∈ P.arcs) :
    ∀ a ∈ M.arcs, (f.comp g).toFun ∘ a ∈ P.arcs :=
  fun a ha => hg _ (hf a ha)

/-- The order of the composite of an embedding `f` and an embedding that carries every
boundary arc onto a boundary arc is the order of `f`. -/
theorem comp_le_iff_of_comp_mem_right (f : Embedding M N) (e : Embedding N P)
    (he : ∀ b ∈ N.arcs, e.toFun ∘ b ∈ P.arcs) {a₁ a₂ : unitInterval → M} :
    (f.comp e).le a₁ a₂ ↔ f.le a₁ a₂ := by
  constructor
  · rintro ⟨-, -, b₁, -, b₂, -, -, -, ⟨h, hne⟩ | ⟨-, h⟩⟩
    · exact absurd ((e.le_iff_of_comp_mem he).1 h).2 hne
    · exact h
  · intro h
    obtain ⟨ha₁, ha₂, b, hb, h₁, h₂⟩ := f.exists_of_le a₁ a₂ h
    exact ⟨ha₁, ha₂, b, hb, b, hb, h₁, h₂, Or.inr ⟨rfl, h⟩⟩

/-- The order of the composite of an embedding `e` that carries every boundary arc onto a
boundary arc and an embedding `f` is the order of `f` on the images of the boundary arcs. -/
theorem comp_le_iff_of_comp_mem_left (e : Embedding M N) (f : Embedding N P)
    (he : ∀ a ∈ M.arcs, e.toFun ∘ a ∈ N.arcs) {a₁ a₂ : unitInterval → M}
    (ha₁ : a₁ ∈ M.arcs) (ha₂ : a₂ ∈ M.arcs) :
    (e.comp f).le a₁ a₂ ↔ f.le (e.toFun ∘ a₁) (e.toFun ∘ a₂) := by
  rw [e.comp_le_iff f ha₁ ha₂ (he a₁ ha₁) (he a₂ ha₂) (sendsInto_comp_self _ a₁)
    (sendsInto_comp_self _ a₂)]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact h
    · rw [h]
      exact f.le_refl _ (he a₂ ha₂)
  · intro h
    by_cases h' : e.toFun ∘ a₁ = e.toFun ∘ a₂
    · exact Or.inr ⟨h', (e.le_iff_of_comp_mem he).2 ⟨ha₁, e.isEmbedding.injective.comp_left h'⟩⟩
    · exact Or.inl ⟨h, h'⟩

end Embedding

end BoundaryArcSurface

end Skein
