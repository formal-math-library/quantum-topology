import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LeeValue.FirstMove
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.MirrorEntries

/-!
# Colourings of mirror images

A colouring colours a state exactly when, read at the points of the mirror image, it colours the
complementary state, and the canonical colourings correspond. A surface of links turned upside
down has value zero exactly when the surface of the links has, and otherwise both are units.

## Main results

* `LinkHomology.isColoured_mirror_iff`, `LinkHomology.isCanonicalColour_mirror_iff`;
* `LinkHomology.colourEntry_mirrorEntry_eq_zero`, `LinkHomology.isUnit_colourEntry_mirrorEntry`.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory Sum
open VirtualTangleDiagram (ofLinkDiagram)

variable {D D' : LinkDiagram}

/-- A colouring of the points of a mirror image is one of the points of the diagram. -/
theorem exists_comp_mirrorPoint_eq (n : PointColouring D.mirror) :
    ∃ l : PointColouring D, l ∘ mirrorPoint D = n :=
  ⟨n ∘ (SlotMatch.ofMirror D).point.symm,
    funext fun p => congrArg n ((SlotMatch.ofMirror D).point.symm_apply_apply p)⟩

/-- The colourings of a state are those of the complementary state of the mirror image. -/
theorem isColoured_mirror_iff {B : Finset (Fin D.numCrossings)} {k : PointColouring D} :
    IsColoured D.mirror (Bᶜ : Finset (Fin D.numCrossings)) (k ∘ mirrorPoint D) ↔
      IsColoured D B k := by
  set μ := SlotMatch.ofMirror D
  have hst : μ.stateEquiv (Bᶜ : Finset (Fin D.numCrossings)) = B :=
    Finset.ext fun c => (μ.mem_stateEquiv _ c).trans <| by
      show (c ∈ (Bᶜ : Finset (Fin D.numCrossings)) ↔ true = false) ↔ c ∈ B
      simp
  have hedge : ∀ x, μ.slot (D.mirror.edge x) = D.edge (μ.slot x) := μ.edge_eq
  have hpartner : ∀ x, μ.slot (D.mirror.toUnorientedDiagram.smoothPartner
      (Bᶜ : Finset (Fin D.numCrossings)) x) = D.toUnorientedDiagram.smoothPartner B (μ.slot x) :=
    fun x => (μ.slot_smoothPartner _ x).trans (by rw [hst])
  refine ⟨fun h => ⟨fun y => ?_, fun y => ?_⟩, fun h => ⟨fun x => ?_, fun x => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := μ.slot.surjective y
    rw [← hedge]
    exact h.edge x
  · obtain ⟨x, rfl⟩ := μ.slot.surjective y
    rw [← hpartner]
    exact h.smoothPartner x
  · exact (congrArg (k ∘ inl) (hedge x)).trans (h.edge _)
  · exact (congrArg (k ∘ inl) (hpartner x)).trans (h.smoothPartner _)

/-- The canonical colourings of a diagram are those of its mirror image. -/
theorem isCanonicalColour_mirror_iff {B : Finset (Fin D.numCrossings)} {k : PointColouring D} :
    IsCanonicalColour D.mirror (Bᶜ : Finset (Fin D.numCrossings)) (k ∘ mirrorPoint D) ↔
      IsCanonicalColour D B k := by
  set μ := SlotMatch.ofMirror D
  have hopp : ∀ x, μ.slot (D.mirror.opposite x) = D.opposite (μ.slot x) := fun x =>
    Prod.ext rfl (add_right_comm x.2 2 _)
  refine ⟨fun h => ⟨isColoured_mirror_iff.1 h.toIsColoured, fun c => ?_⟩,
    fun h => ⟨isColoured_mirror_iff.2 h.toIsColoured, fun c => ?_⟩⟩
  · obtain ⟨x, hx⟩ := μ.slot.surjective (c, 0)
    have := h.ne_opposite x
    simp only [Function.comp_apply] at this
    have e : μ.slot (D.mirror.opposite x) = ((c, 2) : Fin D.numCrossings × Fin 4) := by
      rw [hopp, hx]; rfl
    exact fun h' => this ((congrArg (k ∘ inl) e).trans (h'.symm.trans
      (congrArg (k ∘ inl) hx).symm))
  · exact fun h' => h.ne_opposite (μ.slot ((c, 0) : Fin D.numCrossings × Fin 4))
      (((congrArg (k ∘ inl) (hopp (c, 0))).symm.trans h'.symm))

variable {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
  {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)} {k : PointColouring D}
  {k' : PointColouring D'}

/-- The value of a surface of links is zero exactly when some link joins different colours, and
otherwise a unit. -/
theorem colourEntry_linkEntry_eq_zero_iff (hk : IsColoured D B k) (hk' : IsColoured D' B' k')
    (l : Option (MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop)) :
    colourEntry k k' (linkEntry ℤ hD hD' B B' l) = 0 ↔
      ∀ R ∈ l, ∃ p q, R p q ∧ k p ≠ k' q := by
  rcases l with _ | R
  · simp [linkEntry]
  simp only [linkEntry, Option.elim_some, Option.mem_def, Option.some.injEq, forall_eq']
  refine ⟨fun h => ?_, fun ⟨p, q, hR, hne⟩ => colourEntry_pointSurface_eq_zero hk hk' ∅ hR hne⟩
  by_contra! hR
  exact (isUnit_colourEntry_pointSurface hk hk' ∅ hR).ne_zero h

theorem isUnit_colourEntry_linkEntry (hk : IsColoured D B k) (hk' : IsColoured D' B' k')
    {l : Option (MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop)}
    (h : colourEntry k k' (linkEntry ℤ hD hD' B B' l) ≠ 0) :
    IsUnit (colourEntry k k' (linkEntry ℤ hD hD' B B' l)) := by
  rw [ne_eq, colourEntry_linkEntry_eq_zero_iff hk hk'] at h
  rcases l with _ | R
  · simp at h
  · exact isUnit_colourEntry_pointSurface hk hk' ∅ fun p q hR => by
      by_contra hne
      exact h fun R' hR' => ⟨p, q, Option.mem_some.1 hR' ▸ hR, hne⟩

variable (hk : IsColoured D B k) (hk' : IsColoured D' B' k')
  {hDm : (ofLinkDiagram D.mirror).IsPlanar} {hDm' : (ofLinkDiagram D'.mirror).IsPlanar}
  {l : Option (MarkedPoint D'.mirror.toUnorientedDiagram →
    MarkedPoint D.mirror.toUnorientedDiagram → Prop)}

include hk hk' in
theorem colourEntry_mirrorEntry_eq_zero_iff :
    colourEntry k k' (mirrorEntry ℤ hD hD' B B' l) = 0 ↔
      colourEntry (k' ∘ mirrorPoint D') (k ∘ mirrorPoint D)
        (linkEntry ℤ hDm' hDm (B'ᶜ : Finset (Fin D'.numCrossings))
          (Bᶜ : Finset (Fin D.numCrossings)) l) = 0 := by
  rw [mirrorEntry, map_zsmul, smul_eq_zero, or_iff_right (pow_ne_zero _ (by norm_num)),
    colourEntry_linkEntry_eq_zero_iff hk hk', colourEntry_linkEntry_eq_zero_iff
      (isColoured_mirror_iff.2 hk') (isColoured_mirror_iff.2 hk)]
  rcases l with _ | R
  · simp
  simp only [Option.map_some, Option.mem_def, Option.some.injEq, forall_eq', Function.comp_apply]
  constructor
  · rintro ⟨_, _, ⟨q, p, hR, rfl, rfl⟩, hne⟩
    exact ⟨q, p, hR, hne.symm⟩
  · rintro ⟨q, p, hR, hne⟩
    exact ⟨_, _, ⟨q, p, hR, rfl, rfl⟩, hne.symm⟩

include hk hk' in
/-- An entry turned upside down has value zero where the links have. -/
theorem colourEntry_mirrorEntry_eq_zero {X : Finset (Fin D'.numCrossings)}
    (h : colourEntry (k' ∘ mirrorPoint D') (k ∘ mirrorPoint D)
      (linkEntry ℤ hDm' hDm X (Bᶜ : Finset (Fin D.numCrossings)) l) = 0)
    (hX : (B'ᶜ : Finset (Fin D'.numCrossings)) = X := by rfl) :
    colourEntry k k' (mirrorEntry ℤ hD hD' B B' l) = 0 := by
  subst hX
  exact (colourEntry_mirrorEntry_eq_zero_iff hk hk').2 h

include hk hk' in
/-- An entry turned upside down has a unit as value where the links have. -/
theorem isUnit_colourEntry_mirrorEntry {X : Finset (Fin D'.numCrossings)}
    (h : IsUnit (colourEntry (k' ∘ mirrorPoint D') (k ∘ mirrorPoint D)
      (linkEntry ℤ hDm' hDm X (Bᶜ : Finset (Fin D.numCrossings)) l)))
    (hX : (B'ᶜ : Finset (Fin D'.numCrossings)) = X := by rfl) :
    IsUnit (colourEntry k k' (mirrorEntry ℤ hD hD' B B' l)) := by
  subst hX
  have hne := mt (colourEntry_mirrorEntry_eq_zero_iff (hD := hD) (hD' := hD') hk hk').1 h.ne_zero
  rw [mirrorEntry, map_zsmul, zsmul_eq_mul] at hne ⊢
  refine IsUnit.mul ?_ (isUnit_colourEntry_linkEntry hk hk' (right_ne_zero_of_mul hne))
  push_cast
  exact isUnit_one.neg.pow _

end Canon.LinkHomology
