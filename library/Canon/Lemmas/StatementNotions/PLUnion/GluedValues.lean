import Canon.Lemmas.StatementNotions.PLManifold.Maps
import Canon.Lemmas.StatementNotions.PLUnion.CutFields
import Canon.Lemmas.StatementNotions.PLUnion.ProductFields
import Canon.StatementNotions.PLBlobMaps

/-!
# Boundary values that glue to a boundary condition on a union

The union `W` of `M` and `M'` along `Y` is their disjoint union, glued to itself.  If a boundary
value on the disjoint union glues to a boundary condition on `W`, then this condition splits along
the boundary of `Y`.

## Main results

* `FurtherNotions.CutFields.gluesTo_iff`
-/

open Set PLTopology PLBlob SystemOfFields

namespace FurtherNotions.CutFields

/-- A boundary value on the disjoint union of `M` and `M'` glues to `v` exactly if its restrictions
to `Y` agree and `v` splits into its restrictions to the rests. -/
theorem gluesTo_iff {n : ℕ} {S : SystemOfFields (n + 1)} {M M' W Z : Manifold (n + 1)}
    {Y : Manifold n} (G : GluedAlong M M' Y W) {i : M → Z} {j : M' → Z} (h : Manifold.IsSum i j)
    {b : S.Field Z.boundary} {v : S.Field W.boundary} :
    S.GluesTo (gluingOfCover h G.isCover) b v ↔
      (∃ y, S.Restricts (IsSum.boundaryLeft h ∘ G.left.incl) b y ∧
        S.Restricts (IsSum.boundaryLeft (IsSum.symm h) ∘ G.right.incl) b y) ∧
        ∃ c : S.SplitBoundaryValue G, c.value = v ∧
          S.Restricts (IsSum.boundaryLeft h ∘ G.left.restIncl) b c.left ∧
            S.Restricts (IsSum.boundaryLeft (IsSum.symm h) ∘ G.right.restIncl) b c.right := by
  refine and_congr_right fun ⟨y, hy, hy'⟩ => ?_
  obtain ⟨R₀, r₀, a₀, b₀, hR, hr₀, hri, hra, hrb, -⟩ := exists_rest h G.left G.right
  obtain ⟨β, hβ, hβi, hβW⟩ := G.exists_restIncl
  obtain ⟨β', hβ', hβi', hβW'⟩ : ∃ β' : G.right.rest → W.boundary, IsPL β' ∧
    Function.Injective β' ∧ W.incl ∘ β' = G.inr ∘ M'.incl ∘ G.right.restIncl :=
      G.symm.exists_restIncl
  obtain ⟨s₀, -, hsa, hsb⟩ := IsSum.exists_desc hR hβ hβ'
  have hsa' : s₀ ∘ a₀ = β := funext hsa
  have hsb' : s₀ ∘ b₀ = β' := funext hsb
  have hs₀s : Function.Surjective s₀ := fun w => by
    rcases G.mem_range_or_mem_range hβW hβW' w with ⟨x, rfl⟩ | ⟨x, rfl⟩
    exacts [⟨a₀ x, hsa x⟩, ⟨b₀ x, hsb x⟩]
  have hs₀W (q) : W.incl (s₀ q) = (gluingOfCover h G.isCover).proj (Z.incl (r₀ q)) := by
    rcases IsSum.exists_left_or_right hR q with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rw [hsa, show r₀ (a₀ x) = _ from congrFun hra x]
      exact (congrFun hβW x).trans (gluingOfCover_proj_left h G.isCover _).symm
    · rw [hsb, show r₀ (b₀ x) = _ from congrFun hrb x]
      exact (congrFun hβW' x).trans (gluingOfCover_proj_right h G.isCover _).symm
  constructor
  · rintro ⟨R, r, s, a, hr, hri', hs, hrs, hba, hva⟩
    obtain ⟨ι, hι, hιr, hιY⟩ := G.left.exists_corner
    obtain ⟨ι', -, hιr', hιY'⟩ := G.right.exists_corner
    have hne := IsSum.left_ne_right h.boundary
    have hfst {q y} (hq : r₀ q = (gluingOfCover h G.isCover).fst y) :
        q ∈ R₀.rim ∧ ∃ q', r₀ q' = (gluingOfCover h G.isCover).snd y := by
      rcases IsSum.exists_left_or_right hR q with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · obtain ⟨z, rfl, rfl⟩ := (hιY x y).1
          (IsSum.boundaryLeft_injective h ((congrFun hra x).symm.trans hq))
        exact ⟨hR.mem_rim_left.2 (hιr z), b₀ (ι' z), (congrFun hrb _).trans
          (congrArg (IsSum.boundaryLeft (IsSum.symm h)) ((hιY' _ _).2 ⟨z, rfl, rfl⟩))⟩
      · exact (hne _ _ (hq.symm.trans (congrFun hrb x))).elim
    have hsnd {q y} (hq : r₀ q = (gluingOfCover h G.isCover).snd y) :
        q ∈ R₀.rim ∧ ∃ q', r₀ q' = (gluingOfCover h G.isCover).fst y := by
      rcases IsSum.exists_left_or_right hR q with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact (hne _ _ ((congrFun hra x).symm.trans hq)).elim
      · obtain ⟨z, rfl, rfl⟩ := (hιY' x y).1
          (IsSum.boundaryLeft_injective (IsSum.symm h) ((congrFun hrb x).symm.trans hq))
        exact ⟨(IsSum.symm hR).mem_rim_left.2 (hιr' z), a₀ (ι z), (congrFun hra _).trans
          (congrArg (IsSum.boundaryLeft h) ((hιY _ _).2 ⟨z, rfl, rfl⟩))⟩
    have hproj {p q} (hpq : s p = s₀ q) : r p = r₀ q ∨ q ∈ R₀.rim ∧ r p ∈ range r₀ := by
      rcases ((gluingOfCover h G.isCover).proj_eq_iff _ _).1 ((hrs p).symm.trans
        ((congrArg W.incl hpq).trans (hs₀W q))) with h | ⟨y, ⟨h, h'⟩ | ⟨h, h'⟩⟩
      · exact .inl (Z.incl_injective h)
      · obtain ⟨hq, q', hq'⟩ := hsnd (Z.incl_injective h')
        exact .inr ⟨hq, q', hq'.trans (Z.incl_injective h).symm⟩
      · obtain ⟨hq, q', hq'⟩ := hfst (Z.incl_injective h')
        exact .inr ⟨hq, q', hq'.trans (Z.incl_injective h).symm⟩
    have hrange : range r₀ = range r := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨q, rfl⟩
        refine (isCompact_range hr.continuous).isClosed.closure_subset (map_mem_closure
          hr₀.continuous (R₀.dense_compl_rim q) fun q hq => ?_)
        obtain ⟨p, hp⟩ := hs (s₀ q)
        exact ⟨p, (hproj hp).resolve_right fun h => hq h.1⟩
      · rintro _ ⟨p, rfl⟩
        obtain ⟨q, hq⟩ := hs₀s (s p)
        exact (hproj hq.symm).elim (fun h => ⟨q, h.symm⟩) And.right
    obtain ⟨e, he, hre⟩ := exists_lift hr hri' hr₀ fun q => hrange.subset ⟨q, rfl⟩
    have hre' : r ∘ e = r₀ := funext hre
    obtain ⟨e, rfl⟩ := exists_homeo_of_bijective he
      ⟨(hre' ▸ hri : Function.Injective (r ∘ e)).of_comp, fun p =>
        let ⟨q, hq⟩ := hrange.superset ⟨p, rfl⟩; ⟨q, hri' ((hre q).trans hq)⟩⟩
    obtain ⟨a', ha'⟩ := S.exists_restricts_homeo e a
    have hse : s ∘ e = s₀ := funext fun q => W.incl_injective
      ((hrs _).trans ((congrArg _ (congrArg Z.incl (hre q))).trans (hs₀W q).symm))
    have hb : S.Restricts r₀ b a' := hre' ▸ S.restricts_comp hba ha'
    have hv : S.Restricts s₀ v a' := hse ▸ S.restricts_comp hva ha'
    obtain ⟨l, hl⟩ := S.exists_restricts_summand hR a'
    obtain ⟨l', hl'⟩ := S.exists_restricts_summand (IsSum.symm hR) a'
    obtain ⟨d, hd⟩ := exists_restricts_bdryIncl y
    have hbd := S.restricts_comp hy hd
    have hbl : S.Restricts (IsSum.boundaryLeft h ∘ G.left.restIncl) b l :=
      hra ▸ S.restricts_comp hb hl
    have hιY'' : G.left.restIncl ∘ ι = G.left.incl ∘ Y.bdryIncl := funext fun z =>
      (hιY _ _).2 ⟨z, rfl, rfl⟩
    have hld : S.Restricts ι l d := S.restricts_of_comp hι hbl (by
      rw [Function.comp_assoc, hιY'']
      exact hbd)
    have hvl : S.Restricts β v l := hsa' ▸ S.restricts_comp hv hl
    exact ⟨⟨v, d, l, l', ⟨β ∘ ι, (congrArg (· ∘ ι) hβW).trans
      (congrArg ((G.inl ∘ M.incl) ∘ ·) hιY''), S.restricts_comp hvl hld⟩, ⟨β, hβW, hvl⟩,
      ⟨β', hβW', hsb' ▸ S.restricts_comp hv hl'⟩⟩, rfl, hbl, hrb ▸ S.restricts_comp hb hl'⟩
  · rintro ⟨c, rfl, hl, hr⟩
    obtain ⟨a, ha, ha'⟩ := S.exists_sum hR c.left c.right
    obtain ⟨γ, hγ, hγc⟩ := c.restricts_left
    obtain ⟨γ', hγ', hγc'⟩ := c.restricts_right
    obtain rfl : γ = β := W.incl_injective.comp_left (hγ.trans hβW.symm)
    obtain rfl : γ' = β' := W.incl_injective.comp_left (hγ'.trans hβW'.symm)
    exact ⟨R₀, r₀, s₀, a, hr₀, hri, hs₀s, hs₀W, S.restricts_sum hR ha ha' (hra ▸ hl) (hrb ▸ hr),
      S.restricts_sum hR ha ha' (hsa' ▸ hγc) (hsb' ▸ hγc')⟩

end FurtherNotions.CutFields
