/-
Rerouting commutes with flips.
-/
import Canon.Lemmas.SpineCalculus.Moves.Flip.Back
import Canon.Lemmas.SpineCalculus.Moves.RerouteCommute

/-!
# Rerouting commutes with flips

A face survives a flip if it lies in a kept tetrahedron or misses one of the names outside `P`
besides the missed name of its old tetrahedron. Rerouting at a face that survives with its three
edges commutes with the flip: the rerouted triangulation has a site with the same patch, and its
flip is the rerouting of the flipped one.

## Main definitions

* `SpineCalculus.LinkedTriangulation.FlipSite.rerouteSite`: the site after rerouting.

## Main results

* `SpineCalculus.LinkedTriangulation.FlipSite.not_removed_edgeOf`: edges of kept tetrahedra.
* `SpineCalculus.LinkedTriangulation.FlipSite.exists_flippedFace`: a surviving face.
* `SpineCalculus.LinkedTriangulation.FlipSite.exists_reroute_flip`: rerouting commutes.
-/

noncomputable section

open Finset Equiv TuraevViro SpineCalculus.Flip

namespace SpineCalculus.LinkedTriangulation.FlipSite

variable {M : Type*} [TopologicalSpace M] [T2Space M] {X : LinkedTriangulation M}
  {P : Finset (Fin 5)} (s : X.FlipSite P) (ord : ↥Pᶜ → Perm (Fin 4))

/-- An edge after the flip with the points of an old edge is the image of that edge. -/
theorem eq_flipEdge {e : X.tri.Edge} {e' : (s.flipTri ord).Edge}
    (h : (s.flipTri ord).edgeSet e' = X.tri.edgeSet e) : e' = s.flipEdge ord e := by
  refine edgeSet_injective (s.isQuasiRegular_flipTri ord).1 (h.trans ?_)
  rw [flipEdge, dif_pos ⟨e', h⟩]
  exact (Exists.choose_spec (⟨e', h⟩ : ∃ e', (s.flipTri ord).edgeSet e' = X.tri.edgeSet e)).symm

/-- The points of a removed edge are those of no edge after the flip. -/
theorem edgeSet_ne_of_removed {e : X.tri.Edge} (h : s.toPatch.Removed e)
    (e' : (s.flipTri ord).Edge) : (s.flipTri ord).edgeSet e' ≠ X.tri.edgeSet e := by
  obtain ⟨p, v, w, hvp, hwp, hvw, hsub, rfl⟩ := h
  have hp : (p : Fin 5) ∈ Pᶜᶜ := by simp
  have key := (s.backSite ord).toPatch.edgeSet_flipped_ne s.backOrder (s.flip ord).quasiRegular.1
    (s.backSite ord).nonempty (s.backSite ord).nonempty_compl ⟨p, hp⟩ hvw hvp hwp hsub e'
  refine fun he => key (Eq.trans ?_ he.symm)
  have hab : place p (s.order p) v ≠ place p (s.order p) w := fun h =>
    hvw (by rw [← name_place (s.order p) hvp, h, name_place _ hwp])
  have hab' : place p (s.backOrder ⟨p, hp⟩) v ≠ place p (s.backOrder ⟨p, hp⟩) w := hab
  rw [edgeSet_edgeOf ((s.backSite ord).toPatch.not_ideal_flipped s.backOrder _ _ _) hab',
    edgeSet_edgeOf X.quasiRegular.1 hab]
  exact Set.image_congr fun x _ => s.point_backTet ord (.inr ⟨p, hp⟩) x

/-- An edge of a kept tetrahedron is not removed. -/
theorem not_removed_edgeOf {t : X.tri.Tet}
    (ht : t ∉ Set.range s.tet) {a b : Fin 4} (hab : a ≠ b) :
    ¬ s.toPatch.Removed (edgeOf X.tri t a b) := fun h =>
  s.edgeSet_ne_of_removed (fun _ => 1) h _
    (s.toPatch.edgeSet_flipped_inl (fun _ => 1) X.quasiRegular.1 s.nonempty s.nonempty_compl
      ⟨t, ht⟩ hab)

/-- A face of a kept tetrahedron, or of an old one when it misses a name outside `P`, is a face
after the flip, with the same corners and the same edges. -/
theorem exists_flippedFace (t : X.tri.Tet) {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c)
    (h : ∀ p : ↥P, s.tet p = t → ∃ q ∈ Pᶜ, q ≠ name p (s.order p) a ∧
      q ≠ name p (s.order p) b ∧ q ≠ name p (s.order p) c) :
    ∃ (u : (s.flipTri ord).Tet) (i j k : Fin 4), i ≠ j ∧ k ≠ j ∧ i ≠ k ∧
      cornerPoint (s.isQuasiRegular_flipTri ord) u j = cornerPoint X.quasiRegular t b ∧
      edgeOf (s.flipTri ord) u i k = s.flipEdge ord (edgeOf X.tri t a c) ∧
      edgeOf (s.flipTri ord) u i j = s.flipEdge ord (edgeOf X.tri t a b) ∧
      edgeOf (s.flipTri ord) u j k = s.flipEdge ord (edgeOf X.tri t b c) := by
  by_cases ht : t ∈ Set.range s.tet
  · obtain ⟨p, rfl⟩ := ht
    obtain ⟨q, hq, hqa, hqb, hqc⟩ := h p rfl
    have key : ∀ x y : Fin 4, x ≠ y → q ≠ name p (s.order p) x → q ≠ name p (s.order p) y →
        edgeOf (s.flipTri ord) (.inr ⟨q, hq⟩) (place q (ord ⟨q, hq⟩) (name p (s.order p) x))
            (place q (ord ⟨q, hq⟩) (name p (s.order p) y)) =
          s.flipEdge ord (edgeOf X.tri (s.tet p) x y) := fun x y hxy hx hy => by
      refine s.eq_flipEdge ord ((s.toPatch.edgeSet_flipped_inr ord X.quasiRegular.1 s.nonempty
        s.nonempty_compl p ⟨q, hq⟩ ((name_injective _ _).ne hxy) (name_ne _ _ _) (name_ne _ _ _)
        hx.symm hy.symm).trans ?_)
      rw [place_name, place_name]
    have hne : ∀ x y : Fin 4, x ≠ y → q ≠ name p (s.order p) x → q ≠ name p (s.order p) y →
        place q (ord ⟨q, hq⟩) (name p (s.order p) x) ≠
          place q (ord ⟨q, hq⟩) (name p (s.order p) y) := fun x y hxy hx hy he =>
      (name_injective _ _).ne hxy (by
        rw [← name_place (ord ⟨q, hq⟩) hx.symm, he, name_place _ hy.symm])
    refine ⟨.inr ⟨q, hq⟩, _, place q (ord ⟨q, hq⟩) (name p (s.order p) b), _,
      hne a b hab hqa hqb, hne c b hbc.symm hqc hqb, hne a c hac hqa hqc, ?_, key a c hac hqa hqc,
      key a b hab hqa hqb, key b c hbc hqb hqc⟩
    rw [s.cornerPoint_inr ord _ _ p] <;> rw [name_place _ hqb.symm]
    · rw [place_name]
    · exact (name_ne _ _ _).symm
  · exact ⟨.inl ⟨t, ht⟩, a, b, c, hab, hbc.symm, hac, rfl,
      s.eq_flipEdge ord (s.toPatch.edgeSet_flipped_inl ord _ _ _ ⟨t, ht⟩ hac),
      s.eq_flipEdge ord (s.toPatch.edgeSet_flipped_inl ord _ _ _ ⟨t, ht⟩ hab),
      s.eq_flipEdge ord (s.toPatch.edgeSet_flipped_inl ord _ _ _ ⟨t, ht⟩ hbc)⟩

omit [T2Space M] in
/-- The site of the same flip after rerouting at a face whose new edges are not removed. -/
@[reducible]
def rerouteSite (c : X.Touch) (h₁ : ¬ s.toPatch.Removed c.fstEdge)
    (h₂ : ¬ s.toPatch.Removed c.sndEdge) : c.reroute.FlipSite P where
  toPatch := s.toPatch
  nonempty := s.nonempty
  nonempty_compl := s.nonempty_compl
  apex_ne := s.apex_ne
  notMem := by
    rintro e (rfl | rfl | ⟨he, -⟩)
    exacts [h₁, h₂, s.notMem e he]

/-- Rerouting commutes with a flip at which the free vertex stays and whose inner faces do not
include the touched one. -/
theorem exists_reroute_flip (c : X.Touch) (h₁ : ¬ s.toPatch.Removed c.fstEdge)
    (h₂ : ¬ s.toPatch.Removed c.sndEdge)
    (h : ∀ p : ↥P, s.tet p = c.tet → ∃ q ∈ Pᶜ, q ≠ name p (s.order p) c.fst ∧
      q ≠ name p (s.order p) c.mid ∧ q ≠ name p (s.order p) c.snd) :
    ∃ c' : (s.flip ord).Touch, c'.point = c.point ∧
      (s.rerouteSite c h₁ h₂).flip ord = c'.reroute := by
  obtain ⟨u, i, j, k, hij, hkj, hik, hp, e₀, e₁, e₂⟩ :=
    s.exists_flippedFace ord c.tet c.fst_ne_mid c.fst_ne_snd c.snd_ne_mid.symm h
  have hY : (s.flip ord).linkEdges =
      s.flipEdge ord '' (X.linkEdges \ {e | s.toPatch.Removed e}) ∪ ∅ := by
    have hd : X.linkEdges \ {e | s.toPatch.Removed e} = X.linkEdges :=
      sdiff_eq_left.2 (Set.disjoint_left.2 fun e he hr => s.notMem e he hr)
    rw [Set.union_empty, hd, s.linkEdges_flip_eq ord]
  obtain ⟨c', hc', hnew⟩ := c.exists_image (s.injOn_flipEdge ord)
    (fun e he => s.edgeEnds_flipEdge ord he) hY (fun _ _ => Set.notMem_empty _)
    (fun _ he => absurd he (Set.notMem_empty _)) (s.notMem _ c.mem) h₁ h₂ hij hkj hik hp e₀ e₁ e₂
  refine ⟨c', hc', eq_of_linkEdges rfl (heq_of_eq ?_)⟩
  have hd : c.newEdges \ {e | s.toPatch.Removed e} = c.newEdges :=
    sdiff_eq_left.2 (Set.disjoint_left.2 fun e he hr => (s.rerouteSite c h₁ h₂).notMem e he hr)
  rw [(s.rerouteSite c h₁ h₂).linkEdges_flip_eq ord]
  show _ = c'.newEdges
  rw [hnew, Set.union_empty]
  exact congrArg _ hd.symm

end SpineCalculus.LinkedTriangulation.FlipSite

end
