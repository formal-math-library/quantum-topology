/-
The gluing of a closed family of four-element vertex sets.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.EndPair
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation

/-!
# Gluings of closed families

A finite family of four-element sets in which every triangle of a member lies in exactly two
members is a gluing of numbered tetrahedra: a face goes to the other one on the same vertices, the
vertices kept.  The vertices of a tetrahedron have different names, so no edge is glued to itself
reversed, and members that share a triangle are glued across it.

* `LowDimensionalTopology.Tower.IsClosedFamily.gluing`: the gluing.
* `LowDimensionalTopology.Tower.IsClosedFamily.hasNoReversedEdge_gluing`: it has no reversed edge.
* `LowDimensionalTopology.Tower.IsClosedFamily.faceStep_of_common`: common triangles are glued faces.
-/

open Finset Equiv

noncomputable section

namespace LowDimensionalTopology.Tower

variable {W : Type*} [DecidableEq W] {Q : Finset (Finset W)}

/-- A family of four-element sets in which every triangle of a member lies in exactly two
members. -/
structure IsClosedFamily (Q : Finset (Finset W)) : Prop where
  /-- Every member has four vertices. -/
  card_eq : ∀ q ∈ Q, q.card = 4
  /-- Every triangle of a member is in two of them. -/
  degree_eq : ∀ q ∈ Q, ∀ w ∈ q, (Q.filter (q.erase w ⊆ ·)).card = 2

namespace IsClosedFamily

variable (h : IsClosedFamily Q)

/-- The member with a number. -/
def member (_ : IsClosedFamily Q) (t : Fin Q.card) : Finset W := (Q.equivFin.symm t).1

theorem member_mem (t : Fin Q.card) : h.member t ∈ Q := (Q.equivFin.symm t).2

theorem member_injective : Function.Injective h.member :=
  fun _ _ e => Q.equivFin.symm.injective (Subtype.ext e)

theorem exists_member_eq {q : Finset W} (hq : q ∈ Q) : ∃ t, h.member t = q :=
  ⟨Q.equivFin ⟨q, hq⟩, by simp [member]⟩

/-- The vertex with a label. -/
def vtx (t : Fin Q.card) (i : Fin 4) : W :=
  ((h.member t).equivFinOfCardEq (h.card_eq _ (h.member_mem t))).symm i

theorem vtx_mem (t : Fin Q.card) (i : Fin 4) : h.vtx t i ∈ h.member t :=
  (((h.member t).equivFinOfCardEq (h.card_eq _ (h.member_mem t))).symm i).2

theorem vtx_injective (t : Fin Q.card) : Function.Injective (h.vtx t) := fun _ _ e =>
  ((h.member t).equivFinOfCardEq (h.card_eq _ (h.member_mem t))).symm.injective (Subtype.ext e)

theorem exists_vtx_eq {t : Fin Q.card} {w : W} (hw : w ∈ h.member t) : ∃ i, h.vtx t i = w :=
  ⟨(h.member t).equivFinOfCardEq (h.card_eq _ (h.member_mem t)) ⟨w, hw⟩, by simp [vtx]⟩

/-- The vertices of a face. -/
def faceSet (f : Fin Q.card × Fin 4) : Finset W := (h.member f.1).erase (h.vtx f.1 f.2)

theorem vtx_mem_faceSet {f : Fin Q.card × Fin 4} {i : Fin 4} :
    h.vtx f.1 i ∈ h.faceSet f ↔ i ≠ f.2 := by
  simp [faceSet, h.vtx_mem, (h.vtx_injective f.1).eq_iff]

theorem faceSet_subset (f : Fin Q.card × Fin 4) : h.faceSet f ⊆ h.member f.1 := erase_subset _ _

theorem card_faceSet (f : Fin Q.card × Fin 4) : (h.faceSet f).card = 3 := by
  rw [faceSet, card_erase_of_mem (h.vtx_mem _ _), h.card_eq _ (h.member_mem _)]

theorem eq_of_faceSet_eq {f f' : Fin Q.card × Fin 4} (h₁ : f.1 = f'.1)
    (h₂ : h.faceSet f = h.faceSet f') : f = f' := by
  obtain ⟨t, i⟩ := f
  obtain ⟨t', j⟩ := f'
  obtain rfl : t = t' := h₁
  refine Prod.ext rfl (by_contra fun hij : ¬ i = j => ?_)
  exact (h.vtx_mem_faceSet (f := (t, i))).not_left.2 rfl
    (h₂.symm ▸ (h.vtx_mem_faceSet (f := (t, j))).2 hij)

/-- Every triangle of a member is that of exactly one other face. -/
theorem existsUnique_faceSet (f : Fin Q.card × Fin 4) :
    ∃! f', f' ≠ f ∧ h.faceSet f' = h.faceSet f := by
  have hd : (Q.filter (h.faceSet f ⊆ ·)).card = 2 :=
    h.degree_eq _ (h.member_mem _) _ (h.vtx_mem f.1 f.2)
  have hf : h.member f.1 ∈ Q.filter (h.faceSet f ⊆ ·) :=
    mem_filter.2 ⟨h.member_mem _, h.faceSet_subset f⟩
  obtain ⟨q, hq⟩ := card_eq_one.1
    (show ((Q.filter (h.faceSet f ⊆ ·)).erase (h.member f.1)).card = 1 by
      rw [card_erase_of_mem hf, hd])
  have hqm := mem_erase.1 (hq.symm ▸ mem_singleton_self q :
    q ∈ (Q.filter (h.faceSet f ⊆ ·)).erase (h.member f.1))
  obtain ⟨t', rfl⟩ := h.exists_member_eq (mem_filter.1 hqm.2).1
  have hsub : h.faceSet f ⊆ h.member t' := (mem_filter.1 hqm.2).2
  obtain ⟨w, hw, hwn⟩ := exists_mem_notMem_of_card_lt_card
    (show (h.faceSet f).card < (h.member t').card by
      rw [h.card_faceSet, h.card_eq _ (h.member_mem _)]; norm_num)
  obtain ⟨i, rfl⟩ := h.exists_vtx_eq hw
  have hfs : h.faceSet (t', i) = h.faceSet f := by
    refine (eq_of_subset_of_card_le (fun z hz => mem_erase.2 ⟨?_, hsub hz⟩) ?_).symm
    · rintro rfl
      exact hwn hz
    · show (h.faceSet (t', i)).card ≤ _
      rw [h.card_faceSet, h.card_faceSet]
  refine ⟨(t', i), ⟨fun e => hqm.1 (congrArg (fun p => h.member p.1) e), hfs⟩, fun g hg => ?_⟩
  have hgne : h.member g.1 ≠ h.member f.1 :=
    fun e => hg.1 (h.eq_of_faceSet_eq (h.member_injective e) hg.2)
  have hg1 : h.member g.1 ∈ (Q.filter (h.faceSet f ⊆ ·)).erase (h.member f.1) :=
    mem_erase.2 ⟨hgne, mem_filter.2 ⟨h.member_mem _, hg.2 ▸ h.faceSet_subset g⟩⟩
  rw [hq, mem_singleton] at hg1
  exact h.eq_of_faceSet_eq (h.member_injective hg1) (hg.2.trans hfs.symm)

/-- The face glued to a face. -/
def mate (f : Fin Q.card × Fin 4) : Fin Q.card × Fin 4 := (h.existsUnique_faceSet f).choose

theorem mate_ne (f : Fin Q.card × Fin 4) : h.mate f ≠ f :=
  (h.existsUnique_faceSet f).choose_spec.1.1

theorem faceSet_mate (f : Fin Q.card × Fin 4) : h.faceSet (h.mate f) = h.faceSet f :=
  (h.existsUnique_faceSet f).choose_spec.1.2

theorem mate_eq {f f' : Fin Q.card × Fin 4} (hne : f' ≠ f) (he : h.faceSet f' = h.faceSet f) :
    h.mate f = f' :=
  ((h.existsUnique_faceSet f).choose_spec.2 f' ⟨hne, he⟩).symm

theorem mate_mate (f : Fin Q.card × Fin 4) : h.mate (h.mate f) = f :=
  h.mate_eq (h.mate_ne f).symm (h.faceSet_mate f).symm

/-- The labels at the mate of the vertices of a face. -/
def mateLabel (f : Fin Q.card × Fin 4) (i : Fin 4) : Fin 4 :=
  if hi : i = f.2 then (h.mate f).2
  else (h.exists_vtx_eq (h.faceSet_subset _
    ((h.faceSet_mate f).symm ▸ h.vtx_mem_faceSet.2 hi : h.vtx f.1 i ∈ h.faceSet (h.mate f)))).choose

theorem vtx_mateLabel {f : Fin Q.card × Fin 4} {i : Fin 4} (hi : i ≠ f.2) :
    h.vtx (h.mate f).1 (h.mateLabel f i) = h.vtx f.1 i := by
  rw [mateLabel, dif_neg hi]
  exact (h.exists_vtx_eq (h.faceSet_subset _
    ((h.faceSet_mate f).symm ▸ h.vtx_mem_faceSet.2 hi))).choose_spec

theorem mateLabel_mateLabel (f : Fin Q.card × Fin 4) (i : Fin 4) :
    h.mateLabel (h.mate f) (h.mateLabel f i) = i := by
  by_cases hi : i = f.2
  · subst hi
    simp [mateLabel, h.mate_mate f]
  · have hne : h.mateLabel f i ≠ (h.mate f).2 := by
      rw [← h.vtx_mem_faceSet, h.vtx_mateLabel hi, h.faceSet_mate, h.vtx_mem_faceSet]
      exact hi
    have e := h.vtx_mateLabel hne
    rw [h.vtx_mateLabel hi, h.mate_mate f] at e
    exact h.vtx_injective _ e

/-- The labels at the mate as a permutation. -/
def mateEquiv (f : Fin Q.card × Fin 4) : Perm (Fin 4) where
  toFun := h.mateLabel f
  invFun := h.mateLabel (h.mate f)
  left_inv := h.mateLabel_mateLabel f
  right_inv i := by
    have := h.mateLabel_mateLabel (h.mate f) i
    rwa [h.mate_mate f] at this

theorem mateEquiv_mate (f : Fin Q.card × Fin 4) : h.mateEquiv (h.mate f) = (h.mateEquiv f)⁻¹ := by
  ext i
  rfl

theorem mateEquiv_self (f : Fin Q.card × Fin 4) : h.mateEquiv f f.2 = (h.mate f).2 :=
  dif_pos rfl

/-- The gluing of the numbered members. -/
def gluing : TetrahedralGluing (Fin Q.card) where
  partner := h.mate
  vertexMap := h.mateEquiv
  partner_partner := h.mate_mate
  partner_ne := h.mate_ne
  vertexMap_self := h.mateEquiv_self
  vertexMap_partner := h.mateEquiv_mate

/-- The vertices are kept across a face. -/
theorem vtx_vertexMap {f : Fin Q.card × Fin 4} {i : Fin 4} (hi : i ≠ f.2) :
    h.vtx (h.gluing.partner f).1 (h.gluing.vertexMap f i) = h.vtx f.1 i :=
  h.vtx_mateLabel hi

/-- **No edge is glued to itself reversed.** -/
theorem hasNoReversedEdge_gluing : h.gluing.HasNoReversedEdge := fun t i j hij e => by
  have key : ∀ x y, h.gluing.PairGlued x y →
      (h.vtx x.1 x.2.1, h.vtx x.1 x.2.2) = (h.vtx y.1 y.2.1, h.vtx y.1 y.2.2) := by
    rintro x _ ⟨a, ha, hb, rfl⟩
    exact Prod.ext (h.vtx_vertexMap (f := (x.1, a)) ha.symm).symm
      (h.vtx_vertexMap (f := (x.1, a)) hb.symm).symm
  let L : h.gluing.EndPair → W × W :=
    Quot.lift (fun x => (h.vtx x.1 x.2.1, h.vtx x.1 x.2.2)) key
  have e' : L (h.gluing.endPair (t, i, j)) = L (h.gluing.endPair (t, j, i)) := congrArg L e
  exact hij (h.vtx_injective t (congrArg Prod.fst e'))

/-- The members across a triangle with the given vertices. -/
def FaceStep (c : Finset W) (t t' : Fin Q.card) : Prop :=
  ∃ f : Fin Q.card × Fin 4, f.1 = t ∧ (h.gluing.partner f).1 = t' ∧ c ⊆ h.faceSet f

/-- **Different members with a common triangle are glued across it.** -/
theorem faceStep_of_common {c u : Finset W} {t t' : Fin Q.card} (hne : t ≠ t') (hu : u.card = 3)
    (hcu : c ⊆ u) (ht : u ⊆ h.member t) (ht' : u ⊆ h.member t') : h.FaceStep c t t' := by
  have key : ∀ s, u ⊆ h.member s → ∃ i, h.faceSet (s, i) = u := fun s hs => by
    obtain ⟨w, hw, hwn⟩ := exists_mem_notMem_of_card_lt_card
      (show u.card < (h.member s).card by rw [hu, h.card_eq _ (h.member_mem _)]; norm_num)
    obtain ⟨i, rfl⟩ := h.exists_vtx_eq hw
    refine ⟨i, (eq_of_subset_of_card_le (fun z hz => mem_erase.2 ⟨?_, hs hz⟩) ?_).symm⟩
    · rintro rfl
      exact hwn hz
    · show (h.faceSet (s, i)).card ≤ _
      rw [h.card_faceSet, hu]
  obtain ⟨i, hi⟩ := key t ht
  obtain ⟨j, hj⟩ := key t' ht'
  refine ⟨(t, i), rfl, ?_, hi.symm ▸ hcu⟩
  show (h.mate (t, i)).1 = t'
  rw [h.mate_eq (f' := (t', j)) (fun e => hne (congrArg Prod.fst e).symm) (hj.trans hi.symm)]

end IsClosedFamily

end LowDimensionalTopology.Tower
