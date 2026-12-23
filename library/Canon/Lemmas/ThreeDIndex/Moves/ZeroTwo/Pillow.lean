/-
The sides and cusp vertices of the two sides of a 0–2 move.
-/
import Canon.Lemmas.ThreeDIndex.EdgeEnds
import Canon.Lemmas.ThreeDIndex.SideFlux
import Canon.ThreeDIndex.Moves
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# The cusp vertices across a 0–2 move

Every side after the move is a kept side, an inner side of the pillow or an outer side of it.  A
gluing of old corners holds after the move except at the two occurrences of the common edge in the
faces that are cut.  The two chosen sides see the same ends of the common edge; so every cusp
vertex after the move comes from one before it, or is an end of the new edge.
-/

noncomputable section

open Finset Equiv

namespace TuraevViro.GluedTetrahedra.ZeroTwoMove

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'} (m : ZeroTwoMove T T')

/-- The side of `T` to which the new tetrahedron `p` is glued along the face `i`. -/
def cutSide (p i : Fin 2) : T.Tet × Fin 4 :=
  if p = 0 then m.outerSide i else T.neighbourSide (m.outerSide i).1 (m.outerSide i).2

/-- The vertices of the tetrahedron of that side at the named vertices of the cavity. -/
def cutMap (p i : Fin 2) : Perm (Fin 4) :=
  if p = 0 then m.outerMap i
  else T.gluingPerm (m.outerSide i).1 (m.outerSide i).2 * m.outerMap i

/-- The named vertex off the face goes to the apex of the side. -/
theorem cutMap_apex (p i : Fin 2) : m.cutMap p i (cavityApex i) = (m.cutSide p i).2 := by
  unfold cutMap cutSide
  split_ifs with h
  · exact m.outerMap_apex i
  · rw [Perm.mul_apply, m.outerMap_apex, gluingPerm_apply_self]

/-- The two sides of a cut face are glued. -/
theorem neighbourSide_cutSide (p i : Fin 2) :
    T.neighbourSide (m.cutSide p i).1 (m.cutSide p i).2 = m.cutSide (p + 1) i := by
  fin_cases p
  · simp [cutSide]
  · simp [cutSide, neighbourSide_neighbourSide]

/-- The maps of the two sides of a cut face differ by the gluing. -/
theorem gluingPerm_cutSide (p i : Fin 2) :
    T.gluingPerm (m.cutSide p i).1 (m.cutSide p i).2 * m.cutMap p i = m.cutMap (p + 1) i := by
  fin_cases p
  · simp [cutSide, cutMap]
  · simp [cutSide, cutMap, gluingPerm_neighbourSide, ← Perm.inv_def]

/-- The cut sides are glued to the new tetrahedra. -/
theorem glue_cutSide (p i : Fin 2) :
    T'.neighbourSide (m.keep (m.cutSide p i).1).1 (m.cutSide p i).2 =
        (m.pillow p, m.label p (cavityApex i)) ∧
      T'.gluingPerm (m.keep (m.cutSide p i).1).1 (m.cutSide p i).2 =
        m.label p * (m.cutMap p i)⁻¹ := by
  fin_cases p
  · simpa [cutSide, cutMap] using m.glue_first i
  · simpa [cutSide, cutMap, mul_inv_rev, mul_assoc] using m.glue_second i

/-- The outer sides of the new tetrahedra are glued to the cut sides. -/
theorem glue_pillow_outer (p i : Fin 2) :
    T'.neighbourSide (m.pillow p) (m.label p (cavityApex i)) =
        ((m.keep (m.cutSide p i).1).1, (m.cutSide p i).2) ∧
      T'.gluingPerm (m.pillow p) (m.label p (cavityApex i)) =
        m.cutMap p i * (m.label p)⁻¹ := by
  obtain ⟨h1, h2⟩ := m.glue_cutSide p i
  have e1 := T'.neighbourSide_neighbourSide (m.keep (m.cutSide p i).1).1 (m.cutSide p i).2
  have e2 := T'.gluingPerm_neighbourSide (m.keep (m.cutSide p i).1).1 (m.cutSide p i).2
  rw [h1] at e1 e2
  refine ⟨e1, e2.trans ?_⟩
  rw [h2, ← Perm.inv_def, mul_inv_rev, inv_inv]

/-- The inner sides of the new tetrahedra are glued to each other, with equal names. -/
theorem glue_pillow_inner (p : Fin 2) (o : Fin 4) (ho : o = 0 ∨ o = 1) :
    T'.neighbourSide (m.pillow p) (m.label p o) = (m.pillow (p + 1), m.label (p + 1) o) ∧
      T'.gluingPerm (m.pillow p) (m.label p o) = m.label (p + 1) * (m.label p)⁻¹ := by
  obtain ⟨h1, h2⟩ := m.glue_inner o ho
  fin_cases p
  · exact ⟨h1, h2⟩
  · have e1 := T'.neighbourSide_neighbourSide (m.pillow 0) (m.label 0 o)
    have e2 := T'.gluingPerm_neighbourSide (m.pillow 0) (m.label 0 o)
    rw [h1] at e1 e2
    refine ⟨e1, e2.trans ?_⟩
    rw [h2, ← Perm.inv_def, mul_inv_rev, inv_inv]
    rfl

/-- A side is one of the cut sides or is glued as before. -/
theorem cut_or_glue_keep (t : T.Tet) (a : Fin 4) :
    (∃ p i, (t, a) = m.cutSide p i) ∨
      (T'.neighbourSide (m.keep t).1 a =
          ((m.keep (T.neighbourSide t a).1).1, (T.neighbourSide t a).2) ∧
        T'.gluingPerm (m.keep t).1 a = T.gluingPerm t a) := by
  by_cases h : ∃ p i, (t, a) = m.cutSide p i
  · exact Or.inl h
  · refine Or.inr (m.glue_keep t a fun i => ⟨fun e => h ⟨0, i, ?_⟩, fun e => h ⟨1, i, ?_⟩⟩) <;>
      simpa [cutSide] using e

/-- The tetrahedra after the move. -/
theorem tet_cases (t' : T'.Tet) : (∃ p, m.pillow p = t') ∨ ∃ t, (m.keep t).1 = t' := by
  by_cases h : t' ∈ Set.range m.pillow
  · exact Or.inl h
  · exact Or.inr ⟨m.keep.symm ⟨t', h⟩, by simp⟩

/-- Every named vertex off `0` and `1` is the apex of a face. -/
theorem apex_cases : ∀ o : Fin 4, (o = 0 ∨ o = 1) ∨ ∃ i, o = cavityApex i := by decide

/-- The two sides of a cut face are different from those of the other one. -/
theorem cutSide_injective {p p' i i' : Fin 2} (h : m.cutSide p i = m.cutSide p' i') :
    p = p' ∧ i = i' := by
  obtain ⟨h1, h2⟩ := m.glue_cutSide p i
  have h1' := (m.glue_cutSide p' i').1
  rw [← h, h1, Prod.mk.injEq] at h1'
  obtain rfl := m.pillow_injective h1'.1
  refine ⟨rfl, ?_⟩
  have key : ∀ i i' : Fin 2, cavityApex i = cavityApex i' → i = i' := by decide
  exact key i i' ((m.label p).injective h1'.2)

/-- The edge at the corner `(a, c)` of the side is the common edge in one of the cut faces. -/
def IsCutCorner (t : T.Tet) (b a c : Fin 4) : Prop :=
  ∃ p i, (t, b) = m.cutSide p i ∧
    ({a, c} : Finset (Fin 4)) = {m.cutMap p i 0, m.cutMap p i 1}

/-- A gluing of corners away from the common edge holds after the move. -/
theorem vertexAt_keep_gluingPerm (t : T.Tet) (b a c : Fin 4) (hab : a ≠ b) (hcb : c ≠ b)
    (hac : a ≠ c) (h : ¬m.IsCutCorner t b a c) :
    T'.vertexAt ⟨((m.keep t).1, a, c), hac⟩ =
      T'.vertexAt ⟨((m.keep (T.neighbourSide t b).1).1, T.gluingPerm t b a, T.gluingPerm t b c),
        (T.gluingPerm t b).injective.ne hac⟩ := by
  rcases m.cut_or_glue_keep t b with ⟨p, i, hpi⟩ | ⟨hn, hg⟩
  · obtain ⟨v, rfl⟩ := (m.cutMap p i).surjective a
    obtain ⟨w, rfl⟩ := (m.cutMap p i).surjective c
    obtain rfl : t = (m.cutSide p i).1 := congrArg Prod.fst hpi
    obtain rfl : b = (m.cutSide p i).2 := congrArg Prod.snd hpi
    have hvw : v ≠ w := fun e => hac (congrArg _ e)
    have hv : v ≠ cavityApex i := fun e => hab (by rw [e, cutMap_apex])
    have hw : w ≠ cavityApex i := fun e => hcb (by rw [e, cutMap_apex])
    have hnot : ¬(({v, w} : Finset (Fin 4)) = {0, 1}) := fun e => h ⟨p, i, rfl, by
      rw [← image_singleton (m.cutMap p i) w, ← image_insert, e, image_insert, image_singleton]⟩
    have hex : ∀ v w : Fin 4, v ≠ w → ({v, w} : Finset (Fin 4)) ≠ {0, 1} →
        ∃ o : Fin 4, (o = 0 ∨ o = 1) ∧ v ≠ o ∧ w ≠ o := by decide
    obtain ⟨o, ho, hvo, hwo⟩ := hex v w hvw hnot
    have s1 := vertexAt_gluingPerm (T := T') (m.keep (m.cutSide p i).1).1 (m.cutSide p i).2
      (m.cutMap p i v) (m.cutMap p i w) hab hcb hac
    have s2 := vertexAt_gluingPerm (T := T') (m.pillow p) (m.label p o) (m.label p v) (m.label p w)
      ((m.label p).injective.ne hvo) ((m.label p).injective.ne hwo) ((m.label p).injective.ne hvw)
    have s3 := vertexAt_gluingPerm (T := T') (m.pillow (p + 1))
      (m.label (p + 1) (cavityApex i)) (m.label (p + 1) v) (m.label (p + 1) w)
      ((m.label (p + 1)).injective.ne hv) ((m.label (p + 1)).injective.ne hw)
      ((m.label (p + 1)).injective.ne hvw)
    simp only [(m.glue_cutSide p i).1, (m.glue_cutSide p i).2, Perm.mul_apply,
      Perm.inv_def, Equiv.symm_apply_apply] at s1
    simp only [(m.glue_pillow_inner p o ho).1, (m.glue_pillow_inner p o ho).2, Perm.mul_apply,
      Perm.inv_def, Equiv.symm_apply_apply] at s2
    simp only [(m.glue_pillow_outer (p + 1) i).1, (m.glue_pillow_outer (p + 1) i).2,
      Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply] at s3
    refine s1.trans (s2.trans (s3.trans (congrArg T'.vertexAt (Subtype.ext ?_))))
    simp only [← m.gluingPerm_cutSide p i, m.neighbourSide_cutSide, Perm.mul_apply]
  · refine (vertexAt_gluingPerm (T := T') (m.keep t).1 b a c hab hcb hac).trans
      (congrArg T'.vertexAt (Subtype.ext ?_))
    simp only [hn, hg]

end TuraevViro.GluedTetrahedra.ZeroTwoMove

end
