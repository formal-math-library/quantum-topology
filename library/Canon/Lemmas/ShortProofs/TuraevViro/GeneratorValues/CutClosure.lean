/-
The triangles of a surface closed by discs along a full spine.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Bridge.ClosureUnique
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.CutDisc

/-!
# Full spines of surfaces closed by discs

In the decomposition of a surface closed by discs the triangles are known by their corners and
the edges by their ends.  So a spine is full when the three conditions on its own edges hold.

## Main results

* `isFullSpine_discClosure`: the conditions of `IsFullSpine`.
-/

noncomputable section

namespace ShortProofs.TuraevViroExtended

open PreAbstractSimplicialComplex
open ShortProofs.TuraevViro (face_triangle_side isTriangleSide_of_face)
open scoped Classical

variable {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} (S : _root_.TuraevViro.DiscClosure K P v)

/-- A dart of a triangle has its corners. -/
theorem corners_eq_of_face {d : K.Dart} {t : K.OrdTriangle} (h : S.toMap.face d = Sum.inl t) :
    corners S.toMap d = {t.1.1, t.1.2.1, t.1.2.2} ∧
      (S.toMap.rot⁻¹ * S.toMap.flip) ((S.toMap.rot⁻¹ * S.toMap.flip)
        ((S.toMap.rot⁻¹ * S.toMap.flip) d)) = d := by
  obtain ⟨t', i, rfl⟩ := isTriangleSide_of_face S h
  obtain rfl : t' = t := Sum.inl.inj ((face_triangle_side S t' i).symm.trans h)
  generalize hb : decide (![t'.1.1, t'.1.2.1, t'.1.2.2] ∈ P) = b
  have hstep : ∀ i, (S.toMap.rot⁻¹ * S.toMap.flip) (t'.side b i) = t'.side b (i + 1) := fun i => by
    have := S.next_side t' i
    rw [hb] at this
    exact this
  refine ⟨?_, by rw [hstep, hstep, hstep]; exact congrArg _ (by fin_cases i <;> rfl)⟩
  have h2 : (S.toMap.rot⁻¹ * S.toMap.flip) (S.toMap.flip (S.toMap.rot (t'.side b i))) =
      t'.side b i := next_flip_rot _ _
  have h3 : S.toMap.flip (S.toMap.rot (t'.side b i)) = t'.side b (i + 2) := by
    refine (S.toMap.rot⁻¹ * S.toMap.flip).injective (h2.trans ?_)
    rw [hstep]
    exact congrArg _ (by fin_cases i <;> rfl)
  have h4 : S.toMap.vert (S.toMap.flip (S.toMap.rot (t'.side b i))) =
      (t'.side b (i + 2)).1.1 := congrArg S.toMap.vert h3
  rw [corners, h4]
  cases b <;> fin_cases i <;>
    simp [_root_.TuraevViro.DiscClosure.toMap, OrdTriangle.side, Dart.swap, Dart.flip_apply] <;>
    ext <;> simp <;> tauto

/-- An ordered triangle is known by its set of vertices. -/
theorem ordTriangle_eq_of_corners_eq {t t' : K.OrdTriangle}
    (h : ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin n)) = {t'.1.1, t'.1.2.1, t'.1.2.2}) :
    t = t' := by
  have hx : t.1.1 ∈ ({t'.1.1, t'.1.2.1, t'.1.2.2} : Finset (Fin n)) := h ▸ by simp
  have hy : t.1.2.1 ∈ ({t'.1.1, t'.1.2.1, t'.1.2.2} : Finset (Fin n)) := h ▸ by simp
  have hz : t.1.2.2 ∈ ({t'.1.1, t'.1.2.1, t'.1.2.2} : Finset (Fin n)) := h ▸ by simp
  clear h
  obtain ⟨⟨x, y, z⟩, hxy, hyz, _⟩ := t
  obtain ⟨⟨x', y', z'⟩, hxy', hyz', _⟩ := t'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  refine Subtype.ext ?_
  simp only [Prod.mk.injEq]
  simp only at hxy hyz hxy' hyz'
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;>
    first
      | exact ⟨rfl, rfl, rfl⟩
      | exact absurd hxy (lt_irrefl _)
      | exact absurd hyz (lt_irrefl _)
      | exact absurd (hxy.trans hyz) (lt_irrefl _)
      | exact absurd (hxy.trans hxy') (lt_irrefl _)
      | exact absurd (hyz.trans hyz') (lt_irrefl _)
      | exact absurd (hxy.trans hyz') (lt_irrefl _)
      | exact absurd (hyz.trans hxy') (lt_irrefl _)
      | exact absurd (hxy.trans (hxy'.trans hyz')) (lt_irrefl _)
      | exact absurd (hyz.trans (hxy'.trans hyz')) (lt_irrefl _)

/-- **A full spine of a surface closed by discs**, the kept cells being the triangles. -/
theorem isFullSpine_discClosure {Γ : Set K.OrdEdge}
    (hmem : ∀ d : K.Dart, OnSpine S.toMap Γ d.1.1 → OnSpine S.toMap Γ d.1.2 → d.edge ∈ Γ)
    (hoff : ∀ t : K.OrdTriangle, ¬(OnSpine S.toMap Γ t.1.1 ∧ OnSpine S.toMap Γ t.1.2.1 ∧
      OnSpine S.toMap Γ t.1.2.2))
    (hne : ∀ d : K.Dart, d.edge ∈ Γ → ∃ d' : K.Dart, d' ≠ d ∧ d'.1.1 = d.1.1 ∧ d'.edge ∈ Γ) :
    IsFullSpine S.toMap (Set.range Sum.inl) Γ where
  vert_flip_ne d := d.2.1.symm
  eq_of_ends _ _ h h' := Subtype.ext (Prod.ext h h')
  next_three d hd := by
    obtain ⟨t, ht⟩ := hd
    exact (corners_eq_of_face S ht.symm).2
  eq_of_corners d d' hd hd' h := by
    obtain ⟨t, ht⟩ := hd
    obtain ⟨t', ht'⟩ := hd'
    rw [(corners_eq_of_face S ht.symm).1, (corners_eq_of_face S ht'.symm).1] at h
    rw [← ht, ← ht', ordTriangle_eq_of_corners_eq h]
  mem_of_onSpine := hmem
  exists_off d hd := by
    obtain ⟨t, ht⟩ := hd
    rw [(corners_eq_of_face S ht.symm).1]
    by_contra hc
    push Not at hc
    exact hoff t ⟨hc _ (by simp), hc _ (by simp), hc _ (by simp)⟩
  exists_ne := hne
  face_or d _ := by
    rcases hd : S.toMap.face d with t | j
    · exact Or.inl ⟨t, rfl⟩
    · obtain ⟨t, ht⟩ := S.disc_opposite d j hd
      exact Or.inr ⟨t, ht.symm⟩

end ShortProofs.TuraevViroExtended
