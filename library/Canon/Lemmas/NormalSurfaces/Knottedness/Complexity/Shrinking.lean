/-
Stages whose core cells come one from one from those of another.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.CellMap
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.Truncation
import Canon.Lemmas.NormalSurfaces.Knottedness.Restrict
import Canon.Lemmas.NormalSurfaces.Knottedness.Unglue

/-!
# Shrinking the core

A stage shrinks another when each of its core cells comes from a core cell of the other, no two
from one, with no more weight and rank.  Such maps compose, and the potential does not rise along
one; it stays only when every core cell has a successor.  Ungluing, leaving out parts and
truncation shrink.

## Main definitions

* `PatternedComplex.IsShrinking`.

## Main results

* `PatternedComplex.IsShrinking.trans`, `PatternedComplex.IsShrinking.stagePotential_le_and`.
* `PatternedComplex.isShrinking_unglue`, `PatternedComplex.isShrinking_restrict`,
  `PatternedComplex.isShrinking_truncateSeamed`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function

open scoped Classical

variable {C C' C'' : PatternedComplex}

/-- A map of the core darts of one stage to those of another, one cell from one cell, under which
small cells gain no weight and no rank. -/
structure IsShrinking (f : {e // C'.IsCore e} → Fin C.size) : Prop where
  /-- Core darts come from core darts. -/
  core : ∀ e, C.IsCore (f e)
  /-- Small cells gain no weight and no rank. -/
  le : ∀ e, weight (cellDarts (f e)) ≤ 120 →
    weight (cellDarts e.1) ≤ weight (cellDarts (f e)) ∧ C'.cellRank e.1 ≤ C.cellRank (f e)
  /-- One cell comes from a cell. -/
  injective : ∀ e e', C.cellSetoid (f e) (f e') → C'.cellSetoid e.1 e'.1

namespace IsShrinking

variable {f : {e // C'.IsCore e} → Fin C.size} (h : IsShrinking f)
include h

/-- Shrinking twice shrinks. -/
theorem trans {g : {e // C''.IsCore e} → Fin C'.size} (hg : IsShrinking g) :
    IsShrinking (C := C) fun e => f ⟨g e, hg.core e⟩ := by
  refine ⟨fun e => h.core _, fun e hw => ?_, fun e e' he => hg.injective e e' (h.injective _ _ he)⟩
  obtain ⟨h₁, h₂⟩ := h.le ⟨g e, hg.core e⟩ hw
  obtain ⟨h₃, h₄⟩ := hg.le e (h₁.trans hw)
  exact ⟨h₃.trans h₁, h₄.trans h₂⟩

variable (hw : ∀ d, C.IsCore d → weight (cellDarts d) ≤ 120)
include hw

/-- Core cells stay small. -/
theorem weight_le (e : Fin C'.size) (he : C'.IsCore e) : weight (cellDarts e) ≤ 120 :=
  (h.le ⟨e, he⟩ (hw _ (h.core _))).1.trans (hw _ (h.core _))

/-- **The potential does not rise, and stays only if every core cell has a successor.** -/
theorem stagePotential_le_and :
    C'.stagePotential ≤ C.stagePotential ∧
      (C'.stagePotential = C.stagePotential → ∀ d, C.IsCore d → ∃ e, C.cellSetoid d (f e)) := by
  have hrep : ∀ e ∈ C'.coreCells, ∃ d ∈ C.coreCells,
      ∃ he : C'.IsCore e, C.cellSetoid (f ⟨e, he⟩) d := fun e he => by
    obtain ⟨d, hd, hfd⟩ := exists_mem_coreCells (h.core ⟨e, (Finset.mem_filter.1 he).2.1⟩)
    exact ⟨d, hd, _, hfd⟩
  choose φ hφ hcore hφd using hrep
  let ψ : C'.coreCells → Fin C.size := fun e => φ e.1 e.2
  have hinj : Injective ψ := fun a b hab => Subtype.ext <|
    eq_of_mem_coreCells a.2 b.2 (h.injective ⟨a.1, hcore a.1 a.2⟩ ⟨b.1, hcore b.1 b.2⟩ (by
      have hb' := Setoid.symm' _ (hφd b.1 b.2)
      rw [show φ b.1 b.2 = φ a.1 a.2 from hab.symm] at hb'
      exact Setoid.trans' _ (hφd a.1 a.2) hb'))
  have hb : 1 ≤ potentialBase := (Nat.le_succ 1).trans two_le_potentialBase
  have hpow : ∀ e : C'.coreCells,
      potentialBase ^ C'.cellRank e.1 ≤ potentialBase ^ C.cellRank (ψ e) := fun e =>
    Nat.pow_le_pow_right hb ((h.le ⟨e.1, hcore e.1 e.2⟩ (hw _ (h.core _))).2.trans
      (cellRank_eq_of_cellSetoid (hφd e.1 e.2)).le)
  have hsub : C'.coreCells.attach.image ψ ⊆ C.coreCells := fun d hd => by
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hd
    exact hφ e.1 e.2
  have hle : C'.stagePotential ≤
      ∑ d ∈ C'.coreCells.attach.image ψ, potentialBase ^ C.cellRank d := by
    rw [Finset.sum_image fun a _ b _ hab => hinj hab, stagePotential, ← Finset.sum_attach]
    exact Finset.sum_le_sum fun e _ => hpow e
  refine ⟨hle.trans (Finset.sum_le_sum_of_subset hsub), fun heq d hd => ?_⟩
  obtain ⟨d', hd', hdd'⟩ := exists_mem_coreCells hd
  by_contra hno
  have hnot : d' ∉ C'.coreCells.attach.image ψ := fun hm => by
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hm
    exact hno ⟨⟨e.1, hcore e.1 e.2⟩, Setoid.trans' _ hdd' (Setoid.symm' _ (hφd e.1 e.2))⟩
  have hlt : ∑ d ∈ C'.coreCells.attach.image ψ, potentialBase ^ C.cellRank d < C.stagePotential :=
    Finset.sum_lt_sum_of_subset hsub hd' hnot (Nat.pow_pos hb) fun _ _ _ => Nat.zero_le _
  omega

end IsShrinking

/-- **Ungluing shrinks**: its cells are the old ones, with some glued regions lakes. -/
theorem isShrinking_unglue {W : Finset (Fin C.size)} (hW : C.IsUngluable W) :
    IsShrinking (C := C) (C' := C.unglue hW) fun e => (e.1 : Fin C.size) := by
  have hm : ∀ d : Fin C.size, IsCellMap (C := C) (C' := C.unglue hW) (fun x => x) d := fun d => by
    refine ⟨fun _ _ _ _ h => h, fun _ _ => rfl, fun _ _ => rfl, fun x _ => ?_⟩
    by_cases hx : x ∈ W
    · exact Or.inr ⟨hW.kind x hx, kind_unglue_of_mem hW hx⟩
    · exact Or.inl (kind_unglue_of_not_mem hW hx)
  have hcore : ∀ e : Fin C.size, (C.unglue hW).IsCore e → C.IsCore e := fun e he hp =>
    he ((hm e).isPrismCell hp)
  refine ⟨fun e => hcore _ e.2, fun e hw => ⟨(hm e.1).weight_le, (hm e.1).cellRank_le hw ?_⟩,
    fun e e' h => h⟩
  intro x _ hk hc
  have hxW : x ∉ W := fun hx => by
    have := kind_unglue_of_mem hW hx
    simp [this] at hk
  rw [glue_unglue, if_neg hxW] at hc
  exact hcore _ hc

/-- **Leaving out parts shrinks.** -/
theorem isShrinking_restrict {L : List (Fin C.size)} (hL : C.IsClosedList L) :
    IsShrinking (C := C) (C' := C.restrict L hL) fun e => L.get e.1 := by
  have key : ∀ i : Fin L.length, ∃ g : Fin C.size → Fin (C.restrict L hL).size,
      g (L.get i) = i ∧ IsCellMap g (L.get i) ∧ ∀ x ∈ cellDarts (L.get i), L.get (g x) = x := by
    intro i
    let g : Fin C.size → Fin L.length := fun x =>
      if hx : x ∈ L then hL.placeEquiv ⟨x, hx⟩ else i
    have hget : ∀ x ∈ cellDarts (L.get i), L.get (g x) = x := fun x hx => by
      have hmem : x ∈ L.toFinset := cellDarts_subset_of_closed (S := L.toFinset)
        (fun e he => List.mem_toFinset.2 (hL.rot_mem e (List.mem_toFinset.1 he)))
        (fun e he => List.mem_toFinset.2 (hL.flip_mem e (List.mem_toFinset.1 he)))
        (List.mem_toFinset.2 (List.get_mem L i)) hx
      simp only [g, dif_pos (List.mem_toFinset.1 hmem)]
      rw [← hL.placeEquiv_symm, Equiv.symm_apply_apply]
    have hgi : g (L.get i) = i :=
      hL.get_injective (hget _ (mem_cellDarts.2 (Setoid.refl' _ _)))
    refine ⟨g, hgi, ⟨fun a ha b hb e => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩, hget⟩
    · rw [← hget a ha, ← hget b hb, e]
    · exact hL.get_injective (((get_restrict_rot hL _).trans (congrArg C.rot (hget x hx))).trans
        (hget _ (rot_mem_cellDarts hx)).symm).symm
    · exact hL.get_injective (((get_restrict_flip hL _).trans (congrArg C.flip (hget x hx))).trans
        (hget _ (flip_mem_cellDarts hx)).symm).symm
    · exact Or.inl (congrArg C.kind (hget x hx))
  have hcore : ∀ i, (C.restrict L hL).IsCore i → C.IsCore (L.get i) := fun i hi hp => by
    obtain ⟨g, hgi, hg, -⟩ := key i
    have := hg.isPrismCell hp
    rw [hgi] at this
    exact hi this
  refine ⟨fun e => hcore _ e.2, fun e hw => ?_, fun e e' h => ?_⟩
  · obtain ⟨g, hgi, hg, hget⟩ := key e.1
    have h₁ := hg.weight_le
    have h₂ := hg.cellRank_le hw fun x hx _ hc => by
      have := hcore _ hc
      exact ((get_restrict_glue hL _).trans (congrArg C.glue (hget x hx))) ▸ this
    rw [hgi] at h₁ h₂
    exact ⟨h₁, h₂⟩
  · obtain ⟨g, hgi, hg, hget⟩ := key e.1
    have hm : g (L.get e'.1) ∈ cellDarts (g (L.get e.1)) :=
      hg.cellDarts_eq ▸ Finset.mem_image_of_mem g (mem_cellDarts.2 h)
    rw [hgi, hL.get_injective (hget _ (mem_cellDarts.2 h))] at hm
    exact mem_cellDarts.1 hm

/-- **Truncation shrinks.** -/
theorem isShrinking_truncateSeamed (hC : C.IsSpherical) {E : Fin C.size → Bool}
    (hE : C.IsTruncatable E) :
    IsShrinking (C := C) (C' := truncateSeamed hE)
      fun e => truncOrigin ((truncEquiv E).symm e.1) := by
  have hm : ∀ d : Fin (truncate hE).size,
      IsCellMap (C := truncate hE) (C' := truncateSeamed hE) (fun x => x) d := fun d =>
    ⟨fun _ _ _ _ h => h, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => Or.inl rfl⟩
  have hcore : ∀ u : C.TruncDart E, (truncateSeamed hE).IsCore (truncEquiv E u) →
      C.IsCore (truncOrigin u) := fun u hu hp =>
    hu ((hm _).isPrismCell ((isPrismCell_truncate hE hC hp).congr
      (Setoid.symm' _ (cellSetoid_truncOrigin hE u))))
  refine ⟨fun ⟨e, he⟩ => ?_, fun ⟨e, he⟩ hw => ?_, fun ⟨e, he⟩ ⟨e', he'⟩ h => ?_⟩
  all_goals obtain ⟨u, rfl⟩ := (truncEquiv E).surjective e
  · simp only [symm_apply_apply]
    exact hcore u he
  · simp only [symm_apply_apply] at hw ⊢
    have hcell := cellSetoid_truncOrigin hE u
    have hw' : weight (cellDarts (C := truncate hE) (truncEquiv E u)) =
        weight (cellDarts (truncOrigin u)) :=
      (congrArg weight (cellDarts_eq_of_cellSetoid hcell)).trans (weight_truncate hE _)
    refine ⟨(hm _).weight_le.trans hw'.le, ?_⟩
    refine ((hm (truncEquiv E u)).cellRank_le (hw'.trans_le hw) fun x _ _ hc hp =>
      hc ((hm _).isPrismCell hp)).trans
      ((cellRank_eq_of_cellSetoid hcell).le.trans (cellRank_truncate_le hE hw ?_))
    exact fun x _ _ hc hp => hc (isPrismCell_truncate hE hC hp)
  · obtain ⟨w, rfl⟩ := (truncEquiv E).surjective e'
    simp only [symm_apply_apply] at h
    exact Setoid.trans' _ (cellSetoid_truncOrigin hE u) (Setoid.trans' _ (cellSetoid_old hE h)
      (Setoid.symm' _ (cellSetoid_truncOrigin hE w)))

end NormalSurfaces.Knottedness.PatternedComplex
