/-
The interior of a compact manifold with boundary, seen through a collar.
-/
import Canon.Lemmas.TopManifold.CollarRestriction
import Canon.Lemmas.TopManifold.LocalConnectivity

/-!
# The interior of a compact manifold with boundary

Pushing along a collar moves every point into the interior, and moves interior points inside the
interior.  So the interior of a compact connected manifold is connected, and it is dense enough
to have a point over each boundary point.

## Main results

* `TopManifold.isPreconnected_compl_boundary`: the interior is preconnected.
* `TopManifold.exists_halfSpace_embedding`: the charts in the form used by the detection lemmas.
-/

open Set Topology
open scoped unitInterval

namespace TopManifold

variable {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X]

/-- Every point of a manifold has an open neighbourhood openly embedded in the half-space. -/
theorem exists_halfSpace_embedding (hX : IsTopologicalManifold n X) (x : X) :
    ∃ (U : Set X) (φ : U → EuclideanHalfSpace n), IsOpen U ∧ x ∈ U ∧ IsOpenEmbedding φ := by
  obtain ⟨Φ, hΦ⟩ := hX.exists_halfSpace_chart x
  exact ⟨Φ.source, fun z => Φ z, Φ.open_source, hΦ, Φ.isOpenEmbedding_restrict⟩

/-- Pushing along a collar of height less than one half keeps points off the boundary, and
carries every point off it at time one. -/
theorem exists_push_off_boundary [CompactSpace X] (hX : IsTopologicalManifold n X) :
    ∃ G : C(X × I, X), (∀ x, G (x, 0) = x) ∧ (∀ x, G (x, 1) ∉ boundary n X) ∧
      ∀ x ∉ boundary n X, ∀ s, G (x, s) ∉ boundary n X := by
  obtain ⟨k, hk, hk0, hkY, hop⟩ := exists_boundaryCollar hX
  obtain ⟨G, hGk, hGout⟩ := exists_collarPush_map hk hop
    ⟨fun p => ⟨max (p.1 : ℝ) ((p.2 : ℝ) / 2), le_max_of_le_left p.1.2.1,
      max_le p.1.2.2 (by linarith [p.2.2.2])⟩, by fun_prop⟩
    (fun s => Subtype.ext (max_eq_left (by linarith [s.2.2, show ((1 : I) : ℝ) = 1 from rfl])))
  have hbd : ∀ w, w ∈ boundary n X → w ∈ range k := fun w hw => ⟨(⟨w, hw⟩, 0), hk0 _⟩
  refine ⟨G, fun x => ?_, fun x hx => ?_, fun x hx s hs => ?_⟩
  · by_cases hxr : x ∈ range k
    · obtain ⟨⟨q, r⟩, rfl⟩ := hxr
      rw [hGk]
      exact congrArg (fun r => k (q, r)) (Subtype.ext (by simp [r.2.1]))
    · exact hGout x hxr 0
  · by_cases hxr : x ∈ range k
    · obtain ⟨⟨q, r⟩, rfl⟩ := hxr
      rw [hGk] at hx
      have h := congrArg Subtype.val (hkY _ _ hx)
      have h' : max (r : ℝ) ((1 : ℝ) / 2) = 0 := h
      linarith [le_max_right (r : ℝ) ((1 : ℝ) / 2)]
    · rw [hGout x hxr 1] at hx
      exact hxr (hbd x hx)
  · by_cases hxr : x ∈ range k
    · obtain ⟨⟨q, r⟩, rfl⟩ := hxr
      rw [hGk] at hs
      have h' : max (r : ℝ) ((s : ℝ) / 2) = 0 := congrArg Subtype.val (hkY _ _ hs)
      have hr : r = 0 := Subtype.ext (le_antisymm ((le_max_left _ _).trans h'.le) r.2.1)
      subst hr
      exact hx (by rw [hk0]; exact q.2)
    · rw [hGout x hxr s] at hs
      exact hxr (hbd x hs)

/-- **The interior of a compact connected manifold is preconnected.** -/
theorem isPreconnected_compl_boundary [CompactSpace X] [ConnectedSpace X]
    (hX : IsTopologicalManifold n X) : IsPreconnected (boundary n X)ᶜ := by
  obtain ⟨G, hG0, hG1, hG⟩ := exists_push_off_boundary hX
  have := hX.pathConnectedSpace
  refine IsPathConnected.isConnected ?_ |>.isPreconnected
  have hne : Nonempty X := inferInstance
  obtain ⟨x₀⟩ := hne
  refine ⟨G (x₀, 1), hG1 x₀, fun {y} hy => ?_⟩
  have hpush : JoinedIn (boundary n X)ᶜ y (G (y, 1)) := by
    let γ : Path y (G (y, 1)) :=
      { toFun := fun s => G (y, s), continuous_toFun := by fun_prop, source' := hG0 y,
        target' := rfl }
    exact ⟨γ, fun s => hG y hy s⟩
  let δ : Path (G (x₀, 1)) (G (y, 1)) :=
    { toFun := fun s => G ((PathConnectedSpace.joined x₀ y).somePath s, 1)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  exact JoinedIn.trans ⟨δ, fun s => hG1 _⟩ hpush.symm

end TopManifold
