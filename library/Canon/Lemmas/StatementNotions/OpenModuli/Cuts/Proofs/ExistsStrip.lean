/-
A strip between two boundary points of a connected surface.
-/
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.Proofs.ConnectHalfDiscs
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.Proofs.InteriorConnected

/-!
# Strips between boundary points

## Main results

* `StatementNotions.OpenModuli.exists_strip_of_connected`: any two boundary points of a connected
  surface are the ends of the arc of a strip.
* `StatementNotions.OpenModuli.exists_strip_of_isPreconnected`: the same in a connected open part.
-/

open Set Filter Topology Manifold
open scoped ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- **Strips between boundary points.** -/
theorem exists_strip_of_connected [PreconnectedSpace S] {p q : S} (hp : p ∈ (𝓡∂ 2).boundary S)
    (hq : q ∈ (𝓡∂ 2).boundary S) (hpq : p ≠ q) :
    ∃ c : Strip S, c.arc.1 0 = p ∧ c.arc.1 1 = q := by
  obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ := t2_separation hpq
  obtain ⟨s, rfl, hs, hsi, -⟩ := exists_halfDisc_chart hp (hU.mem_nhds hpU)
  obtain ⟨T, rfl, hT, hTi, hTV⟩ := exists_halfDisc_chart hq (hV.mem_nhds hqV)
  have hi : ∀ {r : EuclideanHalfSpace 2 → S},
      (∀ y, ‖y.1‖ < 2 → IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ r y) →
      ∀ u ∈ Ioc (0 : ℝ) 1, r (flat (u, 0)) ∈ (𝓡∂ 2).interior S := fun hr u hu => by
    refine ((hr _ ?_).isInteriorPoint_iff (by simp)).1 (HalfSpace.mem_interior_iff.2 ?_)
    · rw [norm_flat hu.1.le]
      linarith [hu.2]
    · rw [val_flat (x := (_, _)) hu.1.le]
      exact hu.1
  obtain ⟨φ, hφ, hφi, -⟩ := exists_diffeomorph_apply_eq_of_isPreconnected
    ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp)) (isPreconnected_interior (n := 2) (M := S))
    (fun _ h => h) (hi hs 1 ⟨one_pos, le_rfl⟩) (hi hT (1 / 2) ⟨by norm_num, by norm_num⟩)
  have h0 : φ (s 0) = s 0 := hφi _ fun h =>
    disjoint_left.1 (ModelWithCorners.disjoint_interior_boundary) h hp
  have h := exists_strip_of_halfDiscs (s := φ ∘ s) (T := T)
    (fun y hy => IsLocalDiffeomorphAt.comp (hf := hs y hy) (hg := φ.isLocalDiffeomorph _))
    (φ.injective.comp_injOn hsi) hT hTi (fun y hy h =>
      disjoint_left.1 hUV hpU ((h.trans h0) ▸ hTV hy)) hφ
  rwa [Function.comp_apply, h0] at h

/-- **Strips between boundary points** of a connected open part of a surface. -/
theorem exists_strip_of_isPreconnected {R : Set S} (hR : IsOpen R) (hRc : IsPreconnected R)
    {p q : S} (hpR : p ∈ R) (hqR : q ∈ R) (hp : p ∈ (𝓡∂ 2).boundary S)
    (hq : q ∈ (𝓡∂ 2).boundary S) (hpq : p ≠ q) :
    ∃ c : Strip S, c.arc.1 0 = p ∧ c.arc.1 1 = q ∧ range c.toFun ⊆ R := by
  let U : TopologicalSpace.Opens S := ⟨R, hR⟩
  have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.1 hRc
  have hU := isLocalDiffeomorph_subtype_val (I := 𝓡∂ 2) (n := ∞) U
  have hb : ∀ r : U, r.1 ∈ (𝓡∂ 2).boundary S → r ∈ (𝓡∂ 2).boundary U := fun r hr =>
    ((hU r).isBoundaryPoint_iff (by simp)).2 hr
  obtain ⟨c, h0, h1⟩ := exists_strip_of_connected (hb ⟨p, hpR⟩ hp) (hb ⟨q, hqR⟩ hq)
    fun h => hpq (congrArg Subtype.val h)
  refine ⟨c.map hU Subtype.val_injective, congrArg Subtype.val h0, congrArg Subtype.val h1, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (c.toFun x).2

end StatementNotions.OpenModuli
