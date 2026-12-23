import Canon.Lemmas.StatementNotions.PLBlobs.Summands
import Canon.Lemmas.StatementNotions.PLUnion.Values

/-!
# Boundary conditions on a union, cut open

The boundary of a union of `M` and `M'` along `Y` is glued, without corners, from the rests of the
two boundaries along two copies of the boundary of `Y`.  A boundary condition splits along the
boundary of `Y` exactly if it is glued from a field on the disjoint union of the rests, and then its
two parts form that field.

## Main results

* `FurtherNotions.CutFields.exists_gluing`: the boundary conditions that split are the glued fields.
* `FurtherNotions.CutFields.existsUnique_restricts_proj`: such a condition is glued from its two parts.
* `FurtherNotions.CutFields.exists_rest`: the rests of the boundaries in the boundary of the disjoint
  union of `M` and `M'`.
-/

open Set PLTopology PLBlob

namespace FurtherNotions.CutFields

variable {k n : ℕ} {S : SystemOfFields n} {M M' W : Manifold (k + 2)} {Y Z : Manifold (k + 1)}
  {G : GluedAlong M M' Y W} {i : G.left.rest → Z} {j : G.right.rest → Z}

/-- A boundary condition that splits is **glued from its two parts**: they form the only field to
which it restricts along the gluing. -/
theorem existsUnique_restricts_proj (h : Manifold.IsSum i j) {g : Gluing Z W.boundary}
    (hg : W.incl ∘ g.proj ∘ i = G.inl ∘ M.incl ∘ G.left.restIncl)
    (hg' : W.incl ∘ g.proj ∘ j = G.inr ∘ M'.incl ∘ G.right.restIncl) (c : S.SplitBoundaryValue G) :
    ∃! z, S.Restricts i z c.left ∧ S.Restricts j z c.right ∧ S.Restricts g.proj c.value z := by
  obtain ⟨z, hz, hz'⟩ := S.exists_sum h c.left c.right
  obtain ⟨β, hβ, hβc⟩ := c.restricts_left
  obtain ⟨β', hβ', hβc'⟩ := c.restricts_right
  obtain rfl : g.proj ∘ i = β := W.incl_injective.comp_left (hg.trans hβ.symm)
  obtain rfl : g.proj ∘ j = β' := W.incl_injective.comp_left (hg'.trans hβ'.symm)
  have hc := S.restricts_sum h hz hz' hβc hβc'
  exact ⟨z, ⟨hz, hz', hc⟩, fun w hw => S.restricts_unique hw.2.2 hc⟩

/-- The boundary of a union is **glued from the rests** of the two boundaries along two copies of
the boundary of `Y`; the boundary conditions that split are the glued fields. -/
theorem exists_gluing (S : SystemOfFields n) (h : Manifold.IsSum i j) :
    ∃ g : Gluing Z W.boundary, g.seam = Y.bdry ∧
      W.incl ∘ g.proj ∘ i = G.inl ∘ M.incl ∘ G.left.restIncl ∧
      W.incl ∘ g.proj ∘ j = G.inr ∘ M'.incl ∘ G.right.restIncl ∧
      ∀ v : S.Field W.boundary,
        (∃ c : S.SplitBoundaryValue G, c.value = v) ↔ ∃ z, S.Restricts g.proj v z := by
  obtain ⟨ι, -, -, hι⟩ := G.left.exists_corner
  obtain ⟨ι', -, -, hι'⟩ := G.right.exists_corner
  have hιY (y) : G.left.restIncl (ι y) = G.left.incl (Y.bdryIncl y) := (hι _ _).2 ⟨y, rfl, rfl⟩
  obtain ⟨β, β', e, e', hβW, hβW', rfl, rfl, hc⟩ := G.exists_isCover_rest hιY
    fun y => (hι' _ _).2 ⟨y, rfl, rfl⟩
  have hl : (gluingOfCover h hc).proj ∘ i = β := funext (gluingOfCover_proj_left h hc)
  have hr : (gluingOfCover h hc).proj ∘ j = β' := funext (gluingOfCover_proj_right h hc)
  have hlW : W.incl ∘ (gluingOfCover h hc).proj ∘ i = G.inl ∘ M.incl ∘ G.left.restIncl :=
    (congrArg (W.incl ∘ ·) hl).trans hβW
  have hrW : W.incl ∘ (gluingOfCover h hc).proj ∘ j = G.inr ∘ M'.incl ∘ G.right.restIncl :=
    (congrArg (W.incl ∘ ·) hr).trans hβW'
  refine ⟨gluingOfCover h hc, rfl, hlW, hrW, fun v => ⟨?_, ?_⟩⟩
  · rintro ⟨c, rfl⟩
    exact (existsUnique_restricts_proj h hlW hrW c).exists.imp fun _ hz => hz.2.2
  · rintro ⟨z, hz⟩
    obtain ⟨r, hr'⟩ := S.exists_restricts_summand h z
    obtain ⟨r', hr''⟩ := S.exists_restricts_summand (IsSum.symm h) z
    obtain ⟨d, hd⟩ := S.exists_restricts_seam _ v z hz
    refine ⟨⟨v, d, r, r', ⟨_, funext fun y => ?_, S.restricts_comp hz hd⟩,
      ⟨_, hlW, S.restricts_comp hz hr'⟩, ⟨_, hrW, S.restricts_comp hz hr''⟩⟩, rfl⟩
    exact (congrFun hlW _).trans (congrArg (G.inl ∘ M.incl) (hιY y))

/-- The boundary of a disjoint union without a part of the boundary of each summand is the disjoint
union of the rests. -/
theorem exists_rest {k : ℕ} {M M' Z : Manifold (k + 1)} {Y Y' : Manifold k} {i : M → Z}
    {j : M' → Z} (h : Manifold.IsSum i j) (p : BoundaryPart M Y) (p' : BoundaryPart M' Y') :
    ∃ (R : Manifold k) (r : R → Z.boundary) (a : p.rest → R) (b : p'.rest → R),
      Manifold.IsSum a b ∧ IsPL r ∧ Function.Injective r ∧
      r ∘ a = IsSum.boundaryLeft h ∘ p.restIncl ∧
      r ∘ b = IsSum.boundaryLeft (IsSum.symm h) ∘ p'.restIncl ∧
      range r = closure (range (IsSum.boundaryLeft h ∘ p.incl) ∪
        range (IsSum.boundaryLeft (IsSum.symm h) ∘ p'.incl))ᶜ := by
  obtain ⟨R, a, b, hR⟩ := exists_isSum p.rest p'.rest
  have hbd := h.boundary
  obtain ⟨r, hr, hra, hrb⟩ := IsSum.exists_desc hR (hbd.isPL_left.comp p.isPL_restIncl)
    (hbd.isPL_right.comp p'.isPL_restIncl)
  refine ⟨R, r, a, b, hR, hr, fun x y hxy => ?_, funext hra, funext hrb, ?_⟩
  · rcases IsSum.exists_left_or_right hR x with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
      rcases IsSum.exists_left_or_right hR y with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;>
      simp only [hra, hrb] at hxy
    · exact congrArg a (p.restIncl_injective (hbd.injective_left hxy))
    · exact (IsSum.left_ne_right hbd _ _ hxy).elim
    · exact (IsSum.left_ne_right hbd _ _ hxy.symm).elim
    · exact congrArg b (p'.restIncl_injective (hbd.injective_right hxy))
  · have hl := (hbd.isPL_left.continuous.isClosedEmbedding hbd.injective_left)
    have hl' := (hbd.isPL_right.continuous.isClosedEmbedding hbd.injective_right)
    have h1 : (range (IsSum.boundaryLeft h ∘ p.incl) ∪
        range (IsSum.boundaryLeft (IsSum.symm h) ∘ p'.incl))ᶜ =
        IsSum.boundaryLeft h '' (range p.incl)ᶜ ∪
          IsSum.boundaryLeft (IsSum.symm h) '' (range p'.incl)ᶜ := by
      ext z
      have hne := IsSum.left_ne_right hbd
      rcases IsSum.exists_left_or_right hbd z with ⟨z, rfl⟩ | ⟨z, rfl⟩
      · simp [hbd.injective_left.eq_iff, fun x => (hne z x).symm]
      · simp [hbd.injective_right.eq_iff, fun x => hne x z]
    rw [h1, closure_union, hl.closure_image_eq, hl'.closure_image_eq, ← p.range_restIncl,
      ← p'.range_restIncl, ← range_comp, ← range_comp, ← funext hra, ← funext hrb]
    have hab : range a ∪ range b = univ := hR.isCompl_range.sup_eq_top
    exact (image_univ.symm.trans (hab ▸ image_union ..)).trans
      (congrArg₂ _ (range_comp ..).symm (range_comp ..).symm)

end FurtherNotions.CutFields
