import Canon.Other.Proofs.Lemmas.HigherCategory.EquivalenceEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.PathGroupoid

/-!
# Equivalence edges and triangles

In a quasicategory the equivalence edges are those whose classes are isomorphisms of the homotopy
category, so of the edges of a triangle two equivalences make the third one an equivalence.
-/

open CategoryTheory Simplicial

universe u

namespace Canon

open SSet.Truncated (HomotopyCategory₂)

variable {Z : SSet.{u}} [SSet.Quasicategory Z]

/-- In a quasicategory the equivalences are the edges whose classes are isomorphisms of the
homotopy category. -/
theorem isEquivalenceEdge_iff_isIso_homMk {x y : Z _⦋0⦌} (e : SSet.Edge x y) :
    SSet.IsEquivalenceEdge_o e ↔ IsIso (HomotopyCategory₂.homMk e.toTruncated) := by
  constructor
  · rintro ⟨I⟩
    exact ⟨HomotopyCategory₂.homMk I.inv.toTruncated,
      I.homInvId.toTruncated.homotopyCategory₂_fac, I.invHomId.toTruncated.homotopyCategory₂_fac⟩
  · intro h
    obtain ⟨g, hg⟩ := HomotopyCategory₂.homMk_surjective
      (inv (HomotopyCategory₂.homMk e.toTruncated))
    exact ⟨{ inv := .ofTruncated g
             homInvId := .ofTruncated (.ofHomotopyCategory₂Fac
               ((congrArg (HomotopyCategory₂.homMk e.toTruncated ≫ ·) hg).trans
                 (IsIso.hom_inv_id (HomotopyCategory₂.homMk e.toTruncated))))
             invHomId := .ofTruncated (.ofHomotopyCategory₂Fac
               ((congrArg (· ≫ HomotopyCategory₂.homMk e.toTruncated) hg).trans
                 (IsIso.inv_hom_id (HomotopyCategory₂.homMk e.toTruncated)))) }⟩

/-- Of the edges of a triangle, two equivalences make the third one an equivalence. -/
theorem isEquivalenceEdge_triangle (t : Z _⦋2⦌)
    (h₀ : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Z.δ 0 t))) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Z.δ 2 t)) ↔
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Z.δ 1 t)) := by
  obtain ⟨_, _, _, a, b, c, h, rfl⟩ := SSet.Edge.CompStruct.exists_of_simplex t
  have hb : SSet.IsEquivalenceEdge_o b :=
    SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) h.d₀ h₀
  rw [isEquivalenceEdge_iff_isIso_homMk] at hb
  have ha : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Z.δ 2 h.simplex)) ↔ SSet.IsEquivalenceEdge_o a :=
    ⟨SSet.isEquivalenceEdge_of_edge_eq h.d₂, SSet.isEquivalenceEdge_of_edge_eq h.d₂.symm⟩
  have hc : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Z.δ 1 h.simplex)) ↔ SSet.IsEquivalenceEdge_o c :=
    ⟨SSet.isEquivalenceEdge_of_edge_eq h.d₁, SSet.isEquivalenceEdge_of_edge_eq h.d₁.symm⟩
  rw [ha, hc, isEquivalenceEdge_iff_isIso_homMk, isEquivalenceEdge_iff_isIso_homMk,
    ← h.toTruncated.homotopyCategory₂_fac]
  exact (isIso_comp_right_iff _ _).symm

/-- With an equivalence as first edge of a triangle, the other two are equivalences together. -/
theorem isEquivalenceEdge_triangle_left (t : Z _⦋2⦌)
    (h₂ : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Z.δ 2 t))) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Z.δ 0 t)) ↔
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Z.δ 1 t)) := by
  obtain ⟨_, _, _, a, b, c, h, rfl⟩ := SSet.Edge.CompStruct.exists_of_simplex t
  have ha : SSet.IsEquivalenceEdge_o a :=
    SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) h.d₂ h₂
  rw [isEquivalenceEdge_iff_isIso_homMk] at ha
  have hb : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Z.δ 0 h.simplex)) ↔ SSet.IsEquivalenceEdge_o b :=
    ⟨SSet.isEquivalenceEdge_of_edge_eq h.d₀, SSet.isEquivalenceEdge_of_edge_eq h.d₀.symm⟩
  have hc : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Z.δ 1 h.simplex)) ↔ SSet.IsEquivalenceEdge_o c :=
    ⟨SSet.isEquivalenceEdge_of_edge_eq h.d₁, SSet.isEquivalenceEdge_of_edge_eq h.d₁.symm⟩
  rw [hb, hc, isEquivalenceEdge_iff_isIso_homMk, isEquivalenceEdge_iff_isIso_homMk,
    ← h.toTruncated.homotopyCategory₂_fac]
  exact (isIso_comp_left_iff _ _).symm

/-- Two composable triangles with equivalences as middle faces: their last edge is an
equivalence. -/
theorem isEquivalenceEdge_twoOutOfSix (t t' : Z _⦋2⦌) (e : Z.δ 0 t = Z.δ 2 t')
    (h₁ : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Z.δ 1 t)))
    (h₁' : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Z.δ 1 t'))) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Z.δ 0 t')) := by
  obtain ⟨x₀, x₁, x₂, a, b, c, h, rfl⟩ := SSet.Edge.CompStruct.exists_of_simplex t
  obtain ⟨y₀, y₁, y₂, a', b', c', h', rfl⟩ := SSet.Edge.CompStruct.exists_of_simplex t'
  have hba : b.edge = a'.edge := h.d₀.symm.trans (e.trans h'.d₂)
  obtain rfl : x₁ = y₀ := b.src_eq.symm.trans ((congrArg (Z.δ 1) hba).trans a'.src_eq)
  obtain rfl : x₂ = y₁ := b.tgt_eq.symm.trans ((congrArg (Z.δ 0) hba).trans a'.tgt_eq)
  obtain rfl : b = a' := SSet.Edge.ext hba
  have hc : SSet.IsEquivalenceEdge_o c :=
    SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) h.d₁ h₁
  have hc' : SSet.IsEquivalenceEdge_o c' :=
    SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) h'.d₁ h₁'
  rw [isEquivalenceEdge_iff_isIso_homMk] at hc hc'
  rw [← h.toTruncated.homotopyCategory₂_fac] at hc
  rw [← h'.toTruncated.homotopyCategory₂_fac] at hc'
  refine SSet.isEquivalenceEdge_of_edge_eq h'.d₀.symm ((isEquivalenceEdge_iff_isIso_homMk b').2 ?_)
  set f := HomotopyCategory₂.homMk a.toTruncated
  set g := HomotopyCategory₂.homMk b.toTruncated
  set g' := HomotopyCategory₂.homMk b'.toTruncated
  have : Mono g := mono_of_mono g g'
  have : IsSplitEpi g := IsSplitEpi.mk' ⟨inv (f ≫ g) ≫ f, by simp⟩
  have : IsIso g := isIso_of_mono_of_isSplitEpi g
  exact IsIso.of_isIso_comp_left g g'

end Canon
