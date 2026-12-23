/-
Boundary conditions on two manifolds glued along a part of their boundaries.
-/
import Canon.Lemmas.StatementNotions.PLBoundaryConditions.Corners
import Canon.Lemmas.StatementNotions.PLBoundaryConditions.Existence
import Canon.Lemmas.StatementNotions.PLFields.Pieces
import Canon.Lemmas.StatementNotions.PLUnion.Boundary

/-!
# Boundary conditions on glued manifolds

A boundary condition on a manifold glued from `M` and `M'` along `Y`, if it splits along the
boundary of `Y`, is determined by its restrictions to the rests of the boundaries of `M` and `M'`.
Any fields on the rests that agree on the boundary of `Y` are such restrictions.

## Main results

* `PLBlob.SystemOfFields.SplitBoundaryValue.ext_of_eq`: uniqueness.
* `PLBlob.GluedAlong.exists_splitBoundaryValue`: existence.
-/

open Set PLTopology

namespace PLBlob

variable {k n : ℕ} {M M' W : Manifold (k + 1)} {Y : Manifold k} {S : SystemOfFields n}

open SystemOfFields

/-- The rest of the boundary of a piece lies in the boundary of the glued manifold. -/
theorem GluedAlong.exists_restIncl (G : GluedAlong M M' Y W) : ∃ β : G.left.rest → W.boundary,
    IsPL β ∧ Function.Injective β ∧ W.incl ∘ β = G.inl ∘ M.incl ∘ G.left.restIncl := by
  obtain ⟨β, hβ, h⟩ := exists_incl_comp_eq
    (G.isPL_inl.comp (M.isPL_incl.comp G.left.isPL_restIncl))
    fun y => G.mem_range_incl.2 (.inl ⟨y, rfl⟩)
  exact ⟨β, hβ, (h ▸ G.inl_injective.comp (M.incl_injective.comp G.left.restIncl_injective) :
    Function.Injective (W.incl ∘ β)).of_comp, h⟩

/-- The rests of the boundaries meet in the boundary of `Y`. -/
theorem GluedAlong.inl_rest_eq_iff (G : GluedAlong M M' Y W) (x : G.left.rest) (x' : G.right.rest) :
    G.inl (M.incl (G.left.restIncl x)) = G.inr (M'.incl (G.right.restIncl x')) ↔
      ∃ y, G.left.restIncl x = G.left.incl (Y.bdryIncl y) ∧
        G.right.restIncl x' = G.right.incl (Y.bdryIncl y) := by
  refine (G.inl_eq_inr_iff _ _).trans ⟨?_, ?_⟩
  · rintro ⟨y, h, h'⟩
    obtain ⟨ι, -, -, hι⟩ := G.left.exists_corner
    obtain ⟨z, -, rfl⟩ := (hι x y).1 (M.incl_injective h)
    exact ⟨z, M.incl_injective h, M'.incl_injective h'⟩
  · rintro ⟨y, h, h'⟩
    exact ⟨_, congrArg M.incl h, congrArg M'.incl h'⟩

/-- The rests of the boundaries cover the boundary of the glued manifold. -/
theorem GluedAlong.mem_range_or_mem_range (G : GluedAlong M M' Y W) {β : G.left.rest → W.boundary}
    {β' : G.right.rest → W.boundary} (h : W.incl ∘ β = G.inl ∘ M.incl ∘ G.left.restIncl)
    (h' : W.incl ∘ β' = G.inr ∘ M'.incl ∘ G.right.restIncl) (w : W.boundary) :
    w ∈ range β ∨ w ∈ range β' :=
  (G.mem_range_incl.1 ⟨w, rfl⟩).imp
    (fun ⟨x, hx⟩ => ⟨x, W.incl_injective ((congrFun h x).trans hx)⟩)
    fun ⟨x, hx⟩ => ⟨x, W.incl_injective ((congrFun h' x).trans hx)⟩

/-- The boundary of the glued manifold is covered by the rests of the boundaries, which meet in the
boundary of `Y`. -/
theorem GluedAlong.exists_isCover_rest {M M' W : Manifold (k + 2)} {Y : Manifold (k + 1)}
    (G : GluedAlong M M' Y W) {ι : Y.bdry → G.left.rest} {ι' : Y.bdry → G.right.rest}
    (hι : ∀ y, G.left.restIncl (ι y) = G.left.incl (Y.bdryIncl y))
    (hι' : ∀ y, G.right.restIncl (ι' y) = G.right.incl (Y.bdryIncl y)) :
    ∃ (β : G.left.rest → W.boundary) (β' : G.right.rest → W.boundary)
      (e : Y.bdry → G.left.rest.boundary) (e' : Y.bdry → G.right.rest.boundary),
      W.incl ∘ β = G.inl ∘ M.incl ∘ G.left.restIncl ∧
      W.incl ∘ β' = G.inr ∘ M'.incl ∘ G.right.restIncl ∧
      G.left.rest.incl ∘ e = ι ∧ G.right.rest.incl ∘ e' = ι' ∧ IsCover β β' e e' := by
  obtain ⟨β, hβ, hβi, hβW⟩ := G.exists_restIncl
  obtain ⟨β', hβ', hβi', hβW'⟩ : ∃ β' : G.right.rest → W.boundary, IsPL β' ∧
    Function.Injective β' ∧ W.incl ∘ β' = G.inr ∘ M'.incl ∘ G.right.restIncl :=
      G.symm.exists_restIncl
  obtain ⟨ι₀, hι₀, hιr, hιp⟩ := G.left.exists_corner
  obtain rfl : ι₀ = ι := funext fun y =>
    G.left.restIncl_injective (((hιp _ _).2 ⟨y, rfl, rfl⟩).trans (hι y).symm)
  obtain ⟨ι₀', hι₀', hιr', hιp'⟩ := G.right.exists_corner
  obtain rfl : ι₀' = ι' := funext fun y =>
    G.right.restIncl_injective (((hιp' _ _).2 ⟨y, rfl, rfl⟩).trans (hι' y).symm)
  obtain ⟨e, e', he, he', hc⟩ := exists_isCover hβ hβ' hβi hβi' (G.mem_range_or_mem_range hβW hβW')
    hι₀ hι₀'
    (fun x y h => Y.bdryIncl_injective (G.left.incl_injective ((hι x).symm.trans
      ((congrArg _ h).trans (hι y)))))
    (fun x y h => Y.bdryIncl_injective (G.right.incl_injective ((hι' x).symm.trans
      ((congrArg _ h).trans (hι' y))))) hιr hιr' fun x x' => by
        refine W.incl_injective.eq_iff.symm.trans (.trans (iff_of_eq (congrArg₂ Eq
          (congrFun hβW x) (congrFun hβW' x'))) ((G.inl_rest_eq_iff x x').trans
            (exists_congr fun y => ?_)))
        rw [← hι, ← hι', G.left.restIncl_injective.eq_iff, G.right.restIncl_injective.eq_iff]
  exact ⟨β, β', e, e', hβW, hβW', he, he', hc⟩

/-- Fields on the rests of the boundaries that agree on the boundary of `Y` form a boundary
condition on the glued manifold. -/
theorem GluedAlong.exists_splitBoundaryValue (G : GluedAlong M M' Y W) {ι : Y.bdry → G.left.rest}
    {ι' : Y.bdry → G.right.rest} (hι : ∀ y, G.left.restIncl (ι y) = G.left.incl (Y.bdryIncl y))
    (hι' : ∀ y, G.right.restIncl (ι' y) = G.right.incl (Y.bdryIncl y)) {r : S.Field G.left.rest}
    {r' : S.Field G.right.rest} {d : S.Field Y.bdry} (hr : S.Restricts ι r d)
    (hr' : S.Restricts ι' r' d) :
    ∃ c : S.SplitBoundaryValue G, c.left = r ∧ c.right = r' ∧ c.corner = d := by
  suffices ∃ β β' c, W.incl ∘ β = G.inl ∘ M.incl ∘ G.left.restIncl ∧
      W.incl ∘ β' = G.inr ∘ M'.incl ∘ G.right.restIncl ∧ S.Restricts β c r ∧
        S.Restricts β' c r' by
    obtain ⟨β, β', c, hβ, hβ', hc, hc'⟩ := this
    exact ⟨⟨c, d, r, r', ⟨β ∘ ι, funext fun y => (congrFun hβ (ι y)).trans
      (congrArg (G.inl ∘ M.incl) (hι y)), S.restricts_comp hc hr⟩, ⟨β, hβ, hc⟩, ⟨β', hβ', hc'⟩⟩,
      rfl, rfl, rfl⟩
  cases k with
  | zero =>
    obtain ⟨β, hβ, hβi, hβW⟩ := G.exists_restIncl
    obtain ⟨β', hβ', hβi', hβW'⟩ : ∃ β' : G.right.rest → W.boundary, IsPL β' ∧
      Function.Injective β' ∧ W.incl ∘ β' = G.inr ∘ M'.incl ∘ G.right.restIncl :=
        G.symm.exists_restIncl
    have h : Manifold.IsSum β β' := by
      refine ⟨hβ, hβ', hβi, hβi', disjoint_left.2 ?_, codisjoint_iff.2
        (eq_univ_of_forall (G.mem_range_or_mem_range hβW hβW'))⟩
      rintro _ ⟨x, rfl⟩ ⟨x', h⟩
      obtain ⟨y, -⟩ := (G.inl_rest_eq_iff x x').1 ((congrFun hβW x).symm.trans
        ((congrArg W.incl h.symm).trans (congrFun hβW' x')))
      exact y.2.elim fun _ h => h.1
    obtain ⟨c, hc⟩ := S.exists_sum h r r'
    exact ⟨β, β', c, hβW, hβW', hc⟩
  | succ k =>
    obtain ⟨β, β', e, e', hβ, hβ', rfl, rfl, h⟩ := G.exists_isCover_rest hι hι'
    obtain ⟨c, hc⟩ := exists_restricts_of_isCover h hr hr'
    exact ⟨β, β', c, hβ, hβ', hc⟩

/-- A split boundary condition is determined by its restrictions to the rests of the boundaries. -/
theorem SystemOfFields.SplitBoundaryValue.ext_of_eq {G : GluedAlong M M' Y W}
    {c c' : S.SplitBoundaryValue G} (h : c.left = c'.left) (h' : c.right = c'.right) : c = c' := by
  obtain ⟨v, d, r, r', hd, hr, hr'⟩ := c
  obtain ⟨v', d', _, _, hd', hs, hs'⟩ := c'
  obtain rfl : r = _ := h
  obtain rfl : r' = _ := h'
  obtain ⟨β, hβ, hvβ, hvβ'⟩ := hr.exists_common hs
  obtain ⟨β', hβ', hvγ, hvγ'⟩ := hr'.exists_common hs'
  obtain rfl := eq_of_restricts₂ (G.mem_range_or_mem_range hβ hβ') hvβ hvγ hvβ' hvγ'
  obtain ⟨g, hg, hvd⟩ := hd
  obtain ⟨g', hg', hvd'⟩ := hd'
  obtain rfl : g = g' := W.incl_injective.comp_left (hg.trans hg'.symm)
  obtain rfl := S.restricts_unique hvd hvd'
  rfl

end PLBlob
