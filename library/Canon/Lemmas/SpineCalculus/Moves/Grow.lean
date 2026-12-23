/-
Growing the star of a marked vertex.
-/
import Canon.Lemmas.SpineCalculus.Moves.Flip.LinkedCommute
import Canon.Lemmas.SpineCalculus.Moves.GrowCarrying
import Canon.Lemmas.SpineCalculus.Moves.Red

/-!
# Growing the star of a marked vertex

A marked linked triangulation grows by a 2–3 move across a frontier side of the star of the mark,
taken up to a renaming. This lowers the number of tetrahedra outside the star. A mark that cannot
be absorbed has such a move, and any two such moves are joined by moves that commute pairwise.

## Main definitions

* `SpineCalculus.LinkedTriangulation.Marked.Grow`: growing the star of the mark.
* `SpineCalculus.LinkedTriangulation.Marked.outside`: the tetrahedra outside the star, counted.

## Main results

* `SpineCalculus.LinkedTriangulation.Marked.Grow.outside_lt`
* `SpineCalculus.LinkedTriangulation.Marked.exists_grow`
* `SpineCalculus.LinkedTriangulation.Marked.grow_grow`
-/

open Relation TuraevViro SpineCalculus.Flip

noncomputable section

namespace SpineCalculus.LinkedTriangulation

variable {M : Type*} [TopologicalSpace M] {X : LinkedTriangulation M}

/-- The site of a growing 2–3 move. -/
@[reducible]
def growSite {v : M} {S : Patch X.tri poles} (h : IsGrowPatch X.quasiRegular v S) :
    X.FlipSite poles where
  toPatch := S
  nonempty := by decide
  nonempty_compl := by decide
  apex_ne _ := h.apex_ne
  notMem e _ := S.not_removed (by decide) e

end SpineCalculus.LinkedTriangulation

namespace SpineCalculus.LinkedTriangulation.Marked

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- `Q` is got from `P` by a 2–3 move across a frontier side at the mark and a renaming. -/
def Grow (P Q : Marked M) : Prop :=
  P.mark = Q.mark ∧ ∃ (s : P.base.FlipSite poles) (ord : ↥polesᶜ → Equiv.Perm (Fin 4)),
    IsGrowPatch P.base.quasiRegular P.mark s.toPatch ∧
      Nonempty (Carrying (Homeomorph.refl M) (s.flip ord) Q.base)

/-- The number of tetrahedra outside the star of the mark. -/
def outside (P : Marked M) : ℕ :=
  Nat.card {t // t ∉ vertexStar P.base.quasiRegular P.mark}

variable {P Q Q' : Marked M}

/-- Growing lowers the number of tetrahedra outside the star. -/
theorem Grow.outside_lt (h : Grow P Q) : Q.outside < P.outside := by
  obtain ⟨hm, s, ord, hs, ⟨C⟩⟩ := h
  calc Q.outside = Nat.card {t // t ∉ vertexStar Q.base.quasiRegular P.mark} := by
        rw [outside, ← hm]
    _ = Nat.card {t // t ∉ vertexStar (s.flip ord).quasiRegular P.mark} :=
        C.card_notMem_vertexStar P.mark
    _ < P.outside := hs.card_notMem_vertexStar_flipped (hT' := s.isQuasiRegular_flipTri ord)

omit [T2Space M] in
/-- A mark that cannot be absorbed is touched at no edge of the link. -/
theorem not_isTouchedAt (h : ∀ x, ¬ P.Red x) {e : P.base.tri.Edge} (he : e ∈ P.base.linkEdges) :
    ¬ IsTouchedAt P.base.quasiRegular P.mark e := fun ht =>
  let ⟨x, hx⟩ := exists_red_iff.2 ⟨e, he, ht⟩
  h x hx

/-- The marked triangulation after a growing move. -/
def grown (P : Marked M) (s : P.base.FlipSite poles) (ord : ↥polesᶜ → Equiv.Perm (Fin 4)) :
    Marked M :=
  ⟨s.flip ord, P.mark, (s.isFree_flip_iff ord (by decide) (by decide) _).2 P.isFree⟩

/-- The growing move to the marked triangulation after it. -/
theorem grow_grown (P : Marked M) (s : P.base.FlipSite poles)
    (ord : ↥polesᶜ → Equiv.Perm (Fin 4))
    (h : IsGrowPatch P.base.quasiRegular P.mark s.toPatch) : Grow P (P.grown s ord) :=
  ⟨rfl, s, ord, h, ⟨Carrying.refl _⟩⟩

/-- A mark that cannot be absorbed can grow. -/
theorem exists_grow [PreconnectedSpace M] (h : ∀ x, ¬ P.Red x) : ∃ Q, Grow P Q := by
  obtain ⟨e, he⟩ := P.base.nonempty
  obtain ⟨S, hS⟩ := exists_isGrowPatch P.vertexStar_nonempty (P.notMem_edgeEnds he)
    (not_isTouchedAt h he)
  exact ⟨_, P.grow_grown (growSite hS) (fun _ => 1) hS⟩

/-- Two growing moves towards different tetrahedra are followed by growing moves with one end. -/
theorem exists_grow_grow {s s' : P.base.FlipSite poles}
    {ord ord' : ↥polesᶜ → Equiv.Perm (Fin 4)}
    (h : IsGrowPatch P.base.quasiRegular P.mark s.toPatch)
    (h' : IsGrowPatch P.base.quasiRegular P.mark s'.toPatch)
    (hne : s.tet farPole ≠ s'.tet farPole) (hm : P.mark = Q.mark) (hm' : P.mark = Q'.mark)
    (C : Carrying (Homeomorph.refl M) (s.flip ord) Q.base)
    (C' : Carrying (Homeomorph.refl M) (s'.flip ord') Q'.base) :
    ∃ R, Grow Q R ∧ Grow Q' R := by
  have h₁ := h.lift (hT' := s.isQuasiRegular_flipTri ord) h' hne
  have h₂ := h'.lift (hT' := s'.isQuasiRegular_flipTri ord') h hne.symm
  obtain ⟨E⟩ := s.nonempty_carrying_flip_flip s' (h.isApart h' hne) ord ord'
    (growSite (X := s.flip ord) h₁) (growSite (X := s'.flip ord') h₂) rfl rfl
  have g₁ := h₁.mapPatch C
  have g₂ := h₂.mapPatch C'
  obtain ⟨D⟩ := C.nonempty_carrying_flip (growSite (X := s.flip ord) h₁) (growSite g₁) rfl ord'
  obtain ⟨D'⟩ := C'.nonempty_carrying_flip (growSite (X := s'.flip ord') h₂) (growSite g₂) rfl ord
  obtain ⟨X, m, hX⟩ := Q
  obtain ⟨X', m', hX'⟩ := Q'
  obtain rfl : P.mark = m := hm
  obtain rfl : P.mark = m' := hm'
  exact ⟨(P.grown s ord).grown (growSite (X := s.flip ord) h₁) ord',
    ⟨rfl, growSite g₁, ord', g₁, ⟨D.symm⟩⟩, ⟨rfl, growSite g₂, ord, g₂, ⟨D'.symm.trans E.symm⟩⟩⟩

/-- Two growing moves of a mark that cannot be absorbed are joined by pairs of growing moves that
have a common growing move after them. -/
theorem grow_grow [PreconnectedSpace M] (h : ∀ x, ¬ P.Red x) {Q₁ Q₂ : Marked M} (h₁ : Grow P Q₁)
    (h₂ : Grow P Q₂) :
    ReflTransGen (fun Q Q' => Grow P Q ∧ Grow P Q' ∧ ∃ R, Grow Q R ∧ Grow Q' R) Q₁ Q₂ := by
  obtain ⟨hm₁, s₁, o₁, hs₁, ⟨C₁⟩⟩ := id h₁
  obtain ⟨hm₂, s₂, o₂, hs₂, ⟨C₂⟩⟩ := id h₂
  by_cases hne : s₁.tet farPole = s₂.tet farPole
  · obtain ⟨e, he⟩ := P.base.nonempty
    obtain ⟨S₃, hS₃, h₃⟩ := exists_isGrowPatch_far_ne P.vertexStar_nonempty (P.notMem_edgeEnds he)
      (not_isTouchedAt h he) hs₁.2
    have g₃ := P.grow_grown (growSite hS₃) o₁ hS₃
    exact (ReflTransGen.single ⟨h₁, g₃, exists_grow_grow (s' := growSite hS₃) hs₁ hS₃ h₃.symm hm₁
      rfl C₁ (Carrying.refl _)⟩).tail ⟨g₃, h₂, exists_grow_grow (s := growSite hS₃) hS₃ hs₂
        (hne ▸ h₃) rfl hm₂ (Carrying.refl _) C₂⟩
  · exact .single ⟨h₁, h₂, exists_grow_grow hs₁ hs₂ hne hm₁ hm₂ C₁ C₂⟩

end SpineCalculus.LinkedTriangulation.Marked
