/-
Gluing of orientations of pairs of spaces.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.TripleProduct

/-!
# Gluing of orientations of pairs of spaces

Orientations of the pieces of a glued pair of spaces are glued by the product along the extension of
cochains by zero.

## Main statements

* `StatementNotions.OpenModuli.IsPairGluing.isGlued_toPair_iff`
-/

open AlgebraicTopology Set Function DetCohomology

universe u

namespace StatementNotions.OpenModuli.IsPairGluing

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {A : Set X} {B : Set Y} {C : Set Z} {i : C(X, Z)} {j : C(Y, Z)}

/-- The cochains relative to the second piece are extensions of those of the first. -/
theorem comp_extension (h : IsPairGluing A B C i j) :
    (relRestrict i h.mapsTo_left).comp h.extension = tripleLeft C j := by
  refine h.square_ext ?_ ?_
  · exact congrArg (Square.comp (relRestrict i h.mapsTo_left)) h.extension_left
  · refine (congrArg (Square.comp (relRestrict i h.mapsTo_left)) h.extension_right).trans ?_
    exact square_ext' (fun m => Subtype.ext (funext fun y => (m.2 _ (.inr ⟨y, rfl⟩)).symm)) fun c =>
      Subtype.ext (funext fun _ => funext fun _ => funext fun p =>
        (c.2.eq_zero _ fun t => .inr ⟨p t, rfl⟩).symm)

variable {o : Orientation (relCoboundary A)} {o' : Orientation (relCoboundary B)}
  {o'' : Orientation (relCoboundary C)}

/-- Orientations of pairs are glued as those of the complexes. -/
theorem isGlued_toPair_iff (h : IsPairGluing A B C i j) :
    PairOrientation.IsGlued i j o.toPair o'.toPair o''.toPair ↔
      IsProduct h.extension (relRestrict j h.mapsTo_right) o.toLine o'.toLine o''.toLine := by
  have hi := isQuis_of_bijective h.bijective_left₀ h.bijective_left₁
  have hj := isQuis_of_bijective h.bijective_right₀ h.bijective_right₁
  have key : ∀ (P : Orientation (relCoboundary (C ∪ range j)))
      (P' : Orientation (relCoboundary (Subtype.val ⁻¹' C))), P.map hi = o → P'.map hj = o' →
      (PairOrientation.IsProduct subset_union_left P.toPair P'.toPair o''.toPair ↔
        IsProduct h.extension (relRestrict j h.mapsTo_right) o.toLine o'.toLine o''.toLine) := by
    rintro P P' rfl rfl
    obtain ⟨a⟩ := P.nonempty_res
    obtain ⟨a'⟩ := P'.nonempty_res
    rw [isProduct_toPair_iff h.isShortExact_triple]
    have := OpenModuli.isProduct_map_iff (ω' := (P.map hi).toLine) (ω'' := (P'.map hj).toLine)
      (ω := o''.toLine) h.isShortExact_triple h.isShortExact a a' hi (Square.isQuis_id _) hj
      h.comp_extension.symm rfl
    rwa [Orientation.detLineMap_map, Orientation.detLineMap_map] at this
  have hW : Nonempty (Res (relCoboundary (C ∪ range j))) :=
    o.nonempty_res.elim (nonempty_res_of_bijective h.bijective_left₀ h.bijective_left₁)
  have hW' : Nonempty (Res (relCoboundary (Subtype.val ⁻¹' C : Set ↥(C ∪ range j)))) :=
    o'.nonempty_res.elim (nonempty_res_of_bijective h.bijective_right₀ h.bijective_right₁)
  constructor
  · rintro ⟨g, p, p', hg, ⟨hl, hl', hp⟩, ⟨hr, hr', hp'⟩, H⟩
    obtain rfl : g = toUnion C j := ContinuousMap.ext fun y => Subtype.ext (hg y)
    obtain ⟨P, rfl⟩ := Orientation.exists_toPair_eq hW.some p
    obtain ⟨P', rfl⟩ := Orientation.exists_toPair_eq hW'.some p'
    rw [Orientation.pull_toPair hl' hi] at hp
    rw [Orientation.pull_toPair hr' hj] at hp'
    exact (key P P' (Orientation.toPair_injective hp) (Orientation.toPair_injective hp')).1 H
  · intro H
    obtain ⟨P, hP⟩ := Orientation.exists_map_eq hi o
    obtain ⟨P', hP'⟩ := Orientation.exists_map_eq hj o'
    exact ⟨toUnion C j, P.toPair, P'.toPair, fun _ => rfl, ⟨h.mapsTo_left,
      bijective_map_of_isQuis hi, (Orientation.pull_toPair _ hi P).trans (congrArg _ hP)⟩,
      ⟨h.mapsTo_toUnion, bijective_map_of_isQuis hj, (Orientation.pull_toPair _ hj P').trans
        (congrArg _ hP')⟩, (key P P' hP hP').2 H⟩

end StatementNotions.OpenModuli.IsPairGluing
