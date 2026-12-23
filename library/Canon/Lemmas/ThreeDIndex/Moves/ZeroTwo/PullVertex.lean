/-
Cusp vertices after a 0–2 move as cusp vertices before it.
-/
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.Pillow

/-!
# Pulling cusp vertices back

Every vertex of a cusp triangulation after a 0–2 move comes from one before it, save the two ends of
the new edge of valence two.
-/

noncomputable section

open Finset Equiv

namespace TuraevViro.GluedTetrahedra.ZeroTwoMove

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'} (m : ZeroTwoMove T T')

/-- A face of the cavity with the named vertices `v` and `w`, unless they are `2` and `3`. -/
def faceOf (v w : Fin 4) : Fin 2 :=
  if v = 3 ∨ w = 3 then 1 else 0

/-- Two named vertices other than `2`, `3` lie on that face. -/
theorem faceOf_spec : ∀ v w : Fin 4, v ≠ w → ({v, w} : Finset (Fin 4)) ≠ {2, 3} →
    v ≠ cavityApex (faceOf v w) ∧ w ≠ cavityApex (faceOf v w) := by decide

/-- A face with two named vertices is that face, unless they are the ends of the common edge. -/
theorem eq_faceOf : ∀ (v w : Fin 4) (i : Fin 2), v ≠ w → v ≠ cavityApex i → w ≠ cavityApex i →
    ({v, w} : Finset (Fin 4)) ≠ {2, 3} ∧
      (i = faceOf v w ∨ i = 1 ∧ faceOf v w = 0 ∧ (v = 0 ∧ w = 1 ∨ v = 1 ∧ w = 0)) := by decide

/-- The vertex of `T` at the named corner `(v, w)` of the cavity. -/
def pullPillow (v w : Fin 4) (h : v ≠ w) : Option T.CuspVertex :=
  if ({v, w} : Finset (Fin 4)) = {2, 3} then none
  else some (T.vertexAt ⟨((m.outerSide (faceOf v w)).1, m.outerMap (faceOf v w) v,
    m.outerMap (faceOf v w) w), (m.outerMap (faceOf v w)).injective.ne h⟩)

/-- The named corner is read on either side of every face through it. -/
theorem pullPillow_eq (p i : Fin 2)
    {v w : Fin 4} (h : v ≠ w) (hv : v ≠ cavityApex i) (hw : w ≠ cavityApex i) :
    m.pullPillow v w h = some (T.vertexAt ⟨((m.cutSide p i).1, m.cutMap p i v, m.cutMap p i w),
      (m.cutMap p i).injective.ne h⟩) := by
  obtain ⟨h23, hi⟩ := eq_faceOf v w i h hv hw
  rw [pullPillow, if_neg h23, Option.some.injEq]
  have hp : T.vertexAt ⟨((m.cutSide p i).1, m.cutMap p i v, m.cutMap p i w),
      (m.cutMap p i).injective.ne h⟩ = T.vertexAt ⟨((m.outerSide i).1, m.outerMap i v,
        m.outerMap i w), (m.outerMap i).injective.ne h⟩ := by
    fin_cases p
    · rfl
    · exact (vertexAt_gluingPerm _ _ _ _
        (fun e => hv ((m.outerMap i).injective (e.trans (m.outerMap_apex i).symm)))
        (fun e => hw ((m.outerMap i).injective (e.trans (m.outerMap_apex i).symm)))
        ((m.outerMap i).injective.ne h)).symm
  rw [hp]
  rcases hi with hi | ⟨rfl, hf, hvw⟩
  · subst hi
    rfl
  have key := m.common_ends
  rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact key
  · exact congrArg (CuspVertex.opposite T) key

open Classical in
/-- The vertex before the move at a corner after it. -/
def pullCorner (x : T'.Corner) : Option T.CuspVertex :=
  if h : ∃ p, m.pillow p = x.1.1 then
    m.pullPillow ((m.label h.choose).symm x.1.2.1) ((m.label h.choose).symm x.1.2.2)
      ((m.label h.choose).symm.injective.ne x.2)
  else some (T.vertexAt ⟨(m.keep.symm ⟨x.1.1, fun ⟨p, hp⟩ => h ⟨p, hp⟩⟩, x.1.2.1, x.1.2.2), x.2⟩)

/-- The vertex at a kept corner. -/
theorem pullCorner_keep (t : T.Tet) {a c : Fin 4} (h : a ≠ c) :
    m.pullCorner ⟨((m.keep t).1, a, c), h⟩ = some (T.vertexAt ⟨(t, a, c), h⟩) := by
  unfold pullCorner
  rw [dif_neg]
  · congr 2
    exact Subtype.ext (Prod.ext (m.keep.symm_apply_apply t) rfl)
  · rintro ⟨p, hp⟩
    exact (m.keep t).2 ⟨p, hp⟩

/-- The vertex at a named corner of a new tetrahedron. -/
theorem pullCorner_pillow (p : Fin 2) {v w : Fin 4} (h : v ≠ w) :
    m.pullCorner ⟨(m.pillow p, m.label p v, m.label p w), (m.label p).injective.ne h⟩ =
      m.pullPillow v w h := by
  have hex : ∃ q, m.pillow q = m.pillow p := ⟨p, rfl⟩
  unfold pullCorner
  rw [dif_pos hex]
  have hp : hex.choose = p := m.pillow_injective hex.choose_spec
  congr 1 <;> rw [hp, symm_apply_apply]

/-- **Every vertex after the move comes from one before it or is an end of the new edge.** -/
theorem exists_pullVertex :
    ∃ q : T'.CuspVertex → Option T.CuspVertex,
      (∀ t a c, ∀ h : a ≠ c, q (T'.vertexAt ⟨((m.keep t).1, a, c), h⟩) =
        some (T.vertexAt ⟨(t, a, c), h⟩)) ∧
      ∀ p v w, ∀ h : v ≠ w, q (T'.vertexAt ⟨(m.pillow p, m.label p v, m.label p w),
        (m.label p).injective.ne h⟩) = m.pullPillow v w h := by
  obtain ⟨q, hq⟩ := exists_lift_cuspVertex (T := T') m.pullCorner (fun t' b a c hac hab hcb => by
    rcases m.tet_cases t' with ⟨p, rfl⟩ | ⟨t, rfl⟩
    · obtain ⟨o, rfl⟩ := (m.label p).surjective b
      obtain ⟨v, rfl⟩ := (m.label p).surjective a
      obtain ⟨w, rfl⟩ := (m.label p).surjective c
      have hvw : v ≠ w := fun e => hac (congrArg _ e)
      rw [m.pullCorner_pillow p hvw]
      rcases apex_cases o with ho | ⟨i, rfl⟩
      · obtain ⟨h1, h2⟩ := m.glue_pillow_inner p o ho
        refine (m.pullCorner_pillow (p + 1) hvw).symm.trans (congrArg m.pullCorner (Subtype.ext ?_))
        simp only [h1, h2, Perm.mul_apply, Perm.inv_def, symm_apply_apply]
      · obtain ⟨h1, h2⟩ := m.glue_pillow_outer p i
        rw [m.pullPillow_eq p i hvw (fun e => hab (congrArg _ e))
          (fun e => hcb (congrArg _ e))]
        refine (m.pullCorner_keep _ ((m.cutMap p i).injective.ne hvw)).symm.trans
          (congrArg m.pullCorner (Subtype.ext ?_))
        simp only [h1, h2, Perm.mul_apply, Perm.inv_def, symm_apply_apply]
    · rw [m.pullCorner_keep t hac]
      rcases m.cut_or_glue_keep t b with ⟨p, i, hpi⟩ | ⟨hn, hg⟩
      · obtain rfl : t = (m.cutSide p i).1 := congrArg Prod.fst hpi
        obtain rfl : b = (m.cutSide p i).2 := congrArg Prod.snd hpi
        obtain ⟨v, rfl⟩ := (m.cutMap p i).surjective a
        obtain ⟨w, rfl⟩ := (m.cutMap p i).surjective c
        have hvw : v ≠ w := fun e => hac (congrArg _ e)
        rw [← m.pullPillow_eq p i hvw (fun e => hab (by rw [e, cutMap_apex]))
          (fun e => hcb (by rw [e, cutMap_apex]))]
        refine (m.pullCorner_pillow p hvw).symm.trans (congrArg m.pullCorner (Subtype.ext ?_))
        simp only [(m.glue_cutSide p i).1, (m.glue_cutSide p i).2, Perm.mul_apply, Perm.inv_def,
          symm_apply_apply]
      · rw [vertexAt_gluingPerm t b a c hab hcb hac]
        refine (m.pullCorner_keep _ ((T.gluingPerm t b).injective.ne hac)).symm.trans
          (congrArg m.pullCorner (Subtype.ext ?_))
        simp only [hn, hg])
  exact ⟨q, fun t a c h => (hq _).trans (m.pullCorner_keep t h),
    fun p v w h => (hq _).trans (m.pullCorner_pillow p h)⟩

end TuraevViro.GluedTetrahedra.ZeroTwoMove

end
