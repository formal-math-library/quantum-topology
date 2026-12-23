/-
A half-solution of a closed 3-manifold, read on the infinite cyclic covering of its interior.
-/
import Canon.Knot.Solvable.Statements.HalfSolution
import Canon.Lemmas.MixedLemmas.HalfSolvable.CircleEnd
import Canon.Lemmas.MixedLemmas.HalfSolvable.CoverHeight
import Canon.Lemmas.MixedLemmas.HalfSolvable.CoverManifold
import Canon.Lemmas.MixedLemmas.HalfSolvable.CoverStokes
import Canon.Lemmas.MixedLemmas.HalfSolvable.InteriorCover
import Canon.Lemmas.MixedLemmas.HalfSolvable.LineCover
import Canon.Lemmas.MixedLemmas.HalfSolvable.SolutionCycles

/-!
# Half-solutions on the infinite cyclic covering of the line

Let `V → W` be a half-solution, where the first homology of `V` is infinite cyclic, and let `p` be a
map of `V` to the circle.  The interior of `W` has an end modelled on `V`, the map extends over the
interior by one that is constant along the end, and on the infinite cyclic covering it defines there
are cycles with dual cocycles as in `IsCoverLagrangian`.

## Main results

* `MixedLemmas.IsHalfSolution.exists_isCoverLagrangian`
-/

open AlgebraicTopology CategoryTheory CyclicCovering Set SingularHomology Topology TopManifold

noncomputable section

namespace MixedLemmas

open HalfSolvable

attribute [local instance] LineCover.addAction

/-- **A half-solution on the infinite cyclic covering.**  A map of the boundary to the circle
extends over the interior, constant along the end, and the covering it defines has cycles with dual
cocycles which come from half of the homology of the base. -/
theorem IsHalfSolution.exists_isCoverLagrangian {V W : Type} [TopologicalSpace V]
    [TopologicalSpace W] [ConnectedSpace V] {i : C(V, W)} (h : IsHalfSolution i)
    (p : C(V, Circle)) :
    ∃ (O : singularChain ↥(manifoldInterior 4 W) 4 → ↥(manifoldInterior 4 W) → Prop)
      (β : C(ℝ × V, ↥(manifoldInterior 4 W))) (f : C(↥(manifoldInterior 4 W), Circle)) (m : ℕ)
      (α : Fin m → singularCochain (LineCover f) ℚ 2) (l : Fin m → singularChain (LineCover f) 2),
      IsOrientation O ∧ IsOpenEmbedding β ∧ (∀ a : ℝ, IsClosed (β '' (Iic a ×ˢ univ))) ∧
        IsCompact (End.band β)ᶜ ∧ (∀ s v, f (β (s, v)) = p v) ∧
        IsCoverLagrangian (LineCover.isAddQuotientCoveringMap f) O (End.band β)ᶜ α l := by
  obtain ⟨⟨hW, hWc, -, -⟩, hconn, hie, hir, hH, ⟨e⟩, o, D, _, p₀, t, o', m, l, d, hcov, hll, hld,
    hrank⟩ := h
  have := hW.t2Space
  have := hW.pathConnectedSpace
  have := hW.locallyPathConnectedSpace
  obtain ⟨β, F, hβ, hclosed, hβc, hF⟩ := exists_end_circleMap hW hie hir hH p
  obtain ⟨u, h, n, hu, hh, hhn⟩ := exists_coverHeight e hcov F
  obtain ⟨hc, hs, hpc, hfib, hfree⟩ := hcov
  obtain ⟨x₀⟩ := (inferInstance : Nonempty D)
  have hD : IsTopologicalManifold 4 D := isTopologicalManifold_of_isCoveringMap hW hc
  let _ := t.zpowAddAction
  obtain ⟨_, hq, hact⟩ := exists_isAddQuotientCoveringMap_restrict
    (hc.isAddQuotientCoveringMap_zpow hs hfib fun k hk =>
      hfree k x₀ (by rw [hk, Homeomorph.one_apply]))
    (manifoldInterior_eq_preimage (n := 4) hc.isLocalHomeomorph)
  have := hD.t2Space
  have := pathConnectedSpace_manifoldInterior hD
  obtain ⟨O, hO, hOo⟩ := exists_isOrientation_manifoldInterior hW two_pos o
  let θ : C(↥(manifoldInterior 4 D), ℝ) := ⟨fun x => 2 * Real.pi * u x, by fun_prop⟩
  have hθ : IsTurnHeight θ := fun k x => by
    show 2 * Real.pi * u ((k +ᵥ x : ↥(manifoldInterior 4 D)) : D) = 2 * Real.pi * u x + _
    rw [hact, show k +ᵥ (x : D) = (t ^ k) x from rfl, hu]
    ring
  obtain ⟨φ, c, K, b, hφ, hc, hK, hφK, hdual, hiso, hb, hφb⟩ :=
    exists_cycles_dual_cocycles hW hD hll hld hq (fun _ => rfl) hact hθ hO hOo
  obtain ⟨a, ha⟩ := exists_subset_compl_end hβ hclosed (hK.image hq.continuous)
  -- the end beyond the cocycles
  let β' : C(ℝ × V, ↑(manifoldInterior 4 W)) := β.comp ⟨fun z => (z.1 + a, z.2), by fun_prop⟩
  have hβ' : ∀ S : Set ℝ, β' '' (S ×ˢ univ) = β '' (((· + a) '' S) ×ˢ univ) := fun S => by
    rw [← Set.image_id univ, ← Set.prodMap_image_prod, Set.image_id, Set.image_image]
    rfl
  have hband : End.band β' = β '' (Iio a ×ˢ univ) := by
    rw [End.band, hβ', Set.image_add_const_Iio, zero_add]
  let f : C(↥(manifoldInterior 4 W), Circle) := F.comp ⟨Subtype.val, continuous_subtype_val⟩
  let Φ : C(↥(manifoldInterior 4 D), LineCover f) :=
    ⟨fun x => ⟨(proj hq x, h x), hh x⟩, by fun_prop⟩
  refine ⟨O, β', f, m, fun i => pushCochain Φ (φ i), fun i => singularChainPush 2 Φ (c i), hO,
    ?_, fun b => ?_, hband ▸ hβc a, fun s v => hF _ _, ?_⟩
  · exact hβ.comp ((Homeomorph.addRight a).prodCongr (Homeomorph.refl V)).isOpenEmbedding
  · rw [hβ', Set.image_add_const_Iic]
    exact hclosed _
  · refine isCoverLagrangian_pushCochain (LineCover.isAddQuotientCoveringMap f) hq (d := n)
      (fun _ => rfl) (fun k x => ?_) hθ (LineCover.isTurnHeight_height f) hO hφ hc hK
      (hband ▸ ha) hφK hdual hiso hb hφb ?_
    · refine Subtype.ext (Prod.ext (hq.map_vadd k) ?_)
      show h ((k +ᵥ x : ↥(manifoldInterior 4 D)) : D) = h x + ((n * k : ℤ) : ℝ) * (2 * Real.pi)
      rw [hact, show k +ᵥ (x : D) = (t ^ k) x from rfl, hhn]
      push_cast
      ring
    · exact (LinearEquiv.ofBijective _
        (bijective_homologyMap_manifoldInterior hW 2)).rank_eq.trans_le hrank.le

end MixedLemmas
