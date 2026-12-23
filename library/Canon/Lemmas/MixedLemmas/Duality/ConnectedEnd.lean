/-
The end of the interior of a compact manifold with connected boundary.
-/
import Canon.Lemmas.SingularHomology.FirstHomologyUnion
import Canon.Lemmas.MixedLemmas.HalfSolvable.InteriorHomology
import Canon.Lemmas.TopologicalFour.SolvableAlgebraic.InteriorEnd

/-!
# Connected ends

Let `W` be a compact manifold whose boundary is path connected and carries the first homology of
`W`.  Then the complement of a large compact subset of the interior is path connected and carries
the first homology of the interior.

## Main results

* `MixedLemmas.exists_isCompact_surjective_compl`
-/

open AlgebraicTopology CategoryTheory Set SingularHomology Topology TopManifold

noncomputable section

namespace MixedLemmas

/-- **The end of the interior carries the first homology**, for a compact manifold whose boundary
is path connected and carries the first homology. -/
theorem exists_isCompact_surjective_compl {n : ℕ} [NeZero n] {V W : Type} [TopologicalSpace V]
    [TopologicalSpace W] [CompactSpace W] [PathConnectedSpace V] (hW : IsTopologicalManifold n W)
    {i : C(V, W)} (hi : IsEmbedding i) (hr : range i = boundary n W)
    (hH : Function.Surjective (integralH1.map i)) {K : Set ↥(manifoldInterior n W)}
    (hK : IsCompact K) :
    ∃ K', IsCompact K' ∧ K ⊆ K' ∧ PathConnectedSpace ↥K'ᶜ ∧
      Function.Surjective (integralH1.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥K'ᶜ, ↥(manifoldInterior n W)))) := by
  obtain ⟨β, r, C, hβ, -, hβk, hβr, hri, -, hCK, -, hβC, -⟩ :=
    TopologicalFour.SolvableAlgebraic.exists_interiorEnd hW i hi hr
      (hK.image continuous_subtype_val) (disjoint_left.2 (by rintro _ ⟨x, -, rfl⟩; exact x.2))
  refine ⟨(β '' (Iio 0 ×ˢ univ))ᶜ, hβk 0, fun x hx => ?_, ?_, fun y => ?_⟩
  · rintro ⟨p, -, rfl⟩
    exact disjoint_left.1 hCK (hβC p) ⟨_, hx, rfl⟩
  · rw [compl_compl]
    exact isPathConnected_iff_pathConnectedSpace.1
      (((convex_Iio 0).isPathConnected nonempty_Iio).prod isPathConnected_univ |>.image
        β.continuous)
  · let j : C(↥(manifoldInterior n W), W) := ⟨Subtype.val, continuous_subtype_val⟩
    let c : C(V, ↥(β '' (Iio 0 ×ˢ univ))ᶜᶜ) :=
      ⟨fun v => ⟨β (-1, v), fun h => h ⟨_, ⟨mem_Iio.2 neg_one_lt_zero, mem_univ v⟩, rfl⟩⟩,
        by fun_prop⟩
    -- the retraction to the boundary is the identity on first homology
    have hr1 : ∀ x, integralH1.map r x = x := fun x => by
      obtain ⟨v, rfl⟩ := hH x
      rw [← integralH1.map_comp_apply, show r.comp i = i from ContinuousMap.ext hri]
    obtain ⟨v, hv⟩ := hH (integralH1.map j y)
    refine ⟨integralH1.map c v, (bijective_homologyMap_manifoldInterior hW 1).1 ?_⟩
    show integralH1.map j _ = integralH1.map j y
    rw [← hv, ← hr1 (integralH1.map j _), ← integralH1.map_comp_apply, ← integralH1.map_comp_apply,
      ← integralH1.map_comp_apply]
    exact congrArg (fun f => integralH1.map f v) (ContinuousMap.ext fun x => hβr (-1, x))

end MixedLemmas
