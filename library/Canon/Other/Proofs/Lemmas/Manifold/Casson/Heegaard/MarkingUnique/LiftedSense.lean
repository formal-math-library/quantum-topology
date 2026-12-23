import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.MarkingUnique.Sense
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.PlaneDegree
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Puncture
import Mathlib.Topology.Homotopy.Lifting

/-!
# The sense of side charts lifted to a plane over the surface

When the plane covers the splitting surface, all lifts of side charts have one sense, and so have
all their images under a lift of a homeomorphism of the surface. The homeomorphism preserves the
sense when the two senses agree.

## Main results

* `Canon.CassonHeegaard.isOrientationPreservingAt_lift_iff`
* `Canon.CassonHeegaard.preservesSense_of_lift_iff`
-/

noncomputable section

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

namespace Canon

/-- The change between open embeddings of the plane in itself preserves orientation where it
carries the sense of one to that of the other. -/
theorem isOrientationPreservingAt_change_iff {a b : EuclideanPlane → EuclideanPlane}
    (ha : IsOpenEmbedding a) (hb : IsOpenEmbedding b) {v v' : EuclideanPlane} (e : b v = a v') :
    IsOrientationPreservingAt
        ((hb.toOpenPartialHomeomorph b).trans (ha.toOpenPartialHomeomorph a).symm) v ↔
      (IsOrientationPreservingAt b v ↔ IsOrientationPreservingAt a v') := by
  set A := ha.toOpenPartialHomeomorph a
  set B := hb.toOpenPartialHomeomorph b
  set k := B.trans A.symm
  have hAt : a v' ∈ A.target := A.map_source (mem_univ v')
  have hkv : k v = v' := by
    show A.symm (b v) = v'
    rw [e]
    exact A.left_inv (mem_univ v')
  have hks : v ∈ k.source := ⟨mem_univ _, by show b v ∈ A.target; rw [e]; exact hAt⟩
  constructor
  · intro hk
    constructor <;> intro h
    · -- `a` is `b` after the inverse change
      have hk' := isOrientationPreservingAt_symm k hks hk
      rw [hkv] at hk'
      have hs : v' ∈ k.symm.source := hkv ▸ k.map_source hks
      have hkv' : k.symm v' = v := hkv ▸ k.left_inv hks
      have := isOrientationPreservingAt_trans (g := B) (f := k.symm) (p := v')
        ⟨hs, mem_univ _⟩ hk' (by rw [hkv']; exact h)
      refine isOrientationPreservingAt_iff.2 ((isOrientationPreservingAt_iff.1 this).congr ?_)
      filter_upwards [k.symm.open_source.mem_nhds hs] with w hw
      exact B.right_inv hw.2
    · have := isOrientationPreservingAt_trans (g := A) (f := k) (p := v)
        ⟨hks, mem_univ _⟩ hk (by rw [hkv]; exact h)
      refine isOrientationPreservingAt_iff.2 ((isOrientationPreservingAt_iff.1 this).congr ?_)
      filter_upwards [k.open_source.mem_nhds hks] with w hw
      exact A.right_inv hw.2
  · intro hiff
    -- follow both by a reflection where they reverse orientation
    have key : ∀ A' B' : OpenPartialHomeomorph EuclideanPlane EuclideanPlane,
        v' ∈ A'.source → v ∈ B'.source → A' v' = B' v → IsOrientationPreservingAt A' v' →
        IsOrientationPreservingAt B' v → IsOrientationPreservingAt (B'.trans A'.symm) v :=
      fun A' B' hA hB e' oA oB => by
        refine isOrientationPreservingAt_trans (g := A'.symm) (f := B') ⟨hB, ?_⟩ oB ?_
        · show B' v ∈ A'.target
          exact e' ▸ A'.map_source hA
        · exact e' ▸ isOrientationPreservingAt_symm A' hA oA
    by_cases h : IsOrientationPreservingAt a v'
    · exact key A B (mem_univ _) (mem_univ _) e.symm h (hiff.2 h)
    · have oA := (isOrientationPreservingAt_or_reflection (g := A) (p := v')
        (mem_univ _)).resolve_left h
      have oB := (isOrientationPreservingAt_or_reflection (g := B) (p := v)
        (mem_univ _)).resolve_left (mt hiff.1 h)
      set R := (coordReflection 2).toHomeomorph.toOpenPartialHomeomorph
      have := key (A.trans R) (B.trans R) ⟨mem_univ _, mem_univ _⟩ ⟨mem_univ _, mem_univ _⟩
        (congrArg R e.symm) oA oB
      refine isOrientationPreservingAt_iff.2 ((isOrientationPreservingAt_iff.1 this).congr ?_)
      exact Eventually.of_forall fun w => congrArg A.symm
        ((coordReflection 2).symm_apply_apply (b w))

/-- An open embedding of a simply connected, locally path connected space lifts through a covering
to an open embedding with any given value over its point. -/
theorem exists_openEmbedding_lift {A E X : Type*} [TopologicalSpace A] [TopologicalSpace E]
    [TopologicalSpace X] [SimplyConnectedSpace A] [LocallyPathConnectedSpace A] {p : E → X}
    (hp : IsCoveringMap p) {f : A → X} (hf : IsOpenEmbedding f) {a : A} {e : E}
    (he : p e = f a) : ∃ g : A → E, IsOpenEmbedding g ∧ g a = e ∧ ∀ w, p (g w) = f w := by
  obtain ⟨g, ⟨hg, hgp⟩, -⟩ := hp.existsUnique_continuousMap_lifts ⟨f, hf.continuous⟩ a e he
  refine ⟨g, ?_, hg, congrFun hgp⟩
  exact hp.isLocalHomeomorph.isOpenEmbedding_of_comp (hgp.symm ▸ hf) g.continuous

namespace CassonHeegaard

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : ManifoldOrientation (𝓡 3) M} {U V : Set M}
  {φ φ' : EuclideanSpace ℝ (Fin 3) → M} {H g g' : EuclideanPlane → EuclideanPlane}
  {p : EuclideanPlane → ↥(U ∩ V)}


/-- A lift of a homeomorphism carries a lifted side chart to an open embedding. -/
theorem IsSideChart.isOpenEmbedding_lift (h : IsSideChart o U V φ) (hp : IsCoveringMap p)
    (f : ↥(U ∩ V) ≃ₜ ↥(U ∩ V)) (hH : Continuous H) (hpH : ∀ z, p (H z) = f (p z))
    (hg : Continuous g) (hgp : ∀ w, p (g w) = h.planeChart w) : IsOpenEmbedding (H ∘ g) := by
  have hc : p ∘ (H ∘ g) = f ∘ h.planeChart := funext fun w => by
    simp only [comp_apply, hpH, hgp]
  exact hp.isLocalHomeomorph.isOpenEmbedding_of_comp
    (hc ▸ f.isOpenEmbedding.comp h.isOpenEmbedding_planeChart) (hH.comp hg)

variable [T2Space M] [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M] {n : ℕ}

/-- The images of all lifted side charts under the lift of one homeomorphism have one sense. -/
theorem isOrientationPreservingAt_lift_iff (hs : IsHeegaardSplitting n U V) (hp : IsCoveringMap p)
    (f : ↥(U ∩ V) ≃ₜ ↥(U ∩ V)) (hH : Continuous H) (hpH : ∀ z, p (H z) = f (p z))
    (h : IsSideChart o U V φ) (h' : IsSideChart o U V φ') (hg : IsOpenEmbedding g)
    (hgp : ∀ w, p (g w) = h.planeChart w) (hg' : IsOpenEmbedding g')
    (hgp' : ∀ w, p (g' w) = h'.planeChart w) (v v' : EuclideanPlane) :
    IsOrientationPreservingAt (H ∘ g) v ↔ IsOrientationPreservingAt (H ∘ g') v' := by
  -- two charts through one point
  have same : ∀ {φ φ' : EuclideanSpace ℝ (Fin 3) → M} (h : IsSideChart o U V φ)
      (h' : IsSideChart o U V φ') (g g' : EuclideanPlane → EuclideanPlane),
      IsOpenEmbedding g → (∀ w, p (g w) = h.planeChart w) →
      IsOpenEmbedding g' → (∀ w, p (g' w) = h'.planeChart w) → ∀ v v', g v = g' v' →
      (IsOrientationPreservingAt (H ∘ g) v ↔ IsOrientationPreservingAt (H ∘ g') v') := by
    intro φ φ' h h' g g' hg hgp hg' hgp' v v' e
    have hG := h.isOpenEmbedding_lift hp f hH hpH hg.continuous hgp
    have hG' := h'.isOpenEmbedding_lift hp f hH hpH hg'.continuous hgp'
    have eH : (H ∘ g) v = (H ∘ g') v' := congrArg H e
    refine (isOrientationPreservingAt_change_iff hG' hG eH).1 ?_
    have hτ := h.isOrientationPreservingAt_change h'
      (show h.planeChart v = h'.planeChart v' by rw [← hgp, ← hgp', e])
    refine isOrientationPreservingAt_iff.2 ((isOrientationPreservingAt_iff.1 hτ).congr ?_)
    set A := hG'.toOpenPartialHomeomorph (H ∘ g')
    have hv : (H ∘ g) v ∈ A.target := eH ▸ A.map_source (mem_univ v')
    filter_upwards [hG.continuous.continuousAt.preimage_mem_nhds (A.open_target.mem_nhds hv)]
      with w hw
    show h'.surfaceChart.symm (h.planeChart w) = A.symm (H (g w))
    have e2 : H (g' (A.symm (H (g w)))) = H (g w) := A.right_inv hw
    have e3 : h'.planeChart (A.symm (H (g w))) = h.planeChart w := f.injective (by
      rw [← hgp', ← hgp, ← hpH, ← hpH, e2])
    rw [← e3, h'.symm_planeChart]
  let P : EuclideanPlane → Prop := fun x => ∀ ⦃χ : EuclideanSpace ℝ (Fin 3) → M⦄
    (k : IsSideChart o U V χ) (G : EuclideanPlane → EuclideanPlane), IsOpenEmbedding G →
      (∀ w, p (G w) = k.planeChart w) → ∀ z, G z = x → IsOrientationPreservingAt (H ∘ G) z
  have hP : ∀ {χ : EuclideanSpace ℝ (Fin 3) → M} (k : IsSideChart o U V χ)
      (G : EuclideanPlane → EuclideanPlane), IsOpenEmbedding G →
      (∀ w, p (G w) = k.planeChart w) → ∀ z,
      (P (G z) ↔ IsOrientationPreservingAt (H ∘ G) z) := fun k G hG hGp z =>
    ⟨fun hz => hz k G hG hGp z rfl, fun hz _ k' G' hG' hGp' z' e' =>
      (same k k' G G' hG hGp hG' hGp' z z' e'.symm).1 hz⟩
  have hloc : IsLocallyConstant P := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    obtain ⟨χ, k, hk⟩ := exists_planeChart o hs (p x)
    obtain ⟨G, hG, hG0, hGp⟩ :=
      exists_openEmbedding_lift hp k.isOpenEmbedding_planeChart (a := 0) hk.symm
    filter_upwards [hG.isOpen_range.mem_nhds ⟨0, hG0⟩] with y hy
    obtain ⟨z, rfl⟩ := hy
    refine propext ((hP k G hG hGp z).trans (Iff.trans ?_ (hG0 ▸ hP k G hG hGp 0).symm))
    exact isOrientationPreservingAt_iff_of_isPreconnected
      (g := (k.isOpenEmbedding_lift hp f hH hpH hG.continuous hGp).toOpenPartialHomeomorph _)
      isPreconnected_univ (subset_univ _) (mem_univ z) (mem_univ 0)
  rw [← hP h g hg hgp v, ← hP h' g' hg' hgp' v', hloc.apply_eq_of_preconnectedSpace (g v) (g' v')]

/-- A homeomorphism preserves the sense when one of its lifts carries the sense of a lifted side
chart to that of a lifted side chart. -/
theorem preservesSense_of_lift_iff (hs : IsHeegaardSplitting n U V) (hp : IsCoveringMap p)
    (hsurj : Surjective p) (f : ↥(U ∩ V) ≃ₜ ↥(U ∩ V)) (hH : Continuous H)
    (hpH : ∀ z, p (H z) = f (p z))
    (h : IsSideChart o U V φ) (h' : IsSideChart o U V φ') (hg : IsOpenEmbedding g)
    (hgp : ∀ w, p (g w) = h.planeChart w) (hg' : IsOpenEmbedding g')
    (hgp' : ∀ w, p (g' w) = h'.planeChart w) {v v' : EuclideanPlane}
    (hiff : IsOrientationPreservingAt (H ∘ g) v ↔ IsOrientationPreservingAt g' v') :
    PreservesSense o U V f := by
  intro χ χ' k k' z z' e
  obtain ⟨x, hx⟩ := hsurj (k.planeChart z)
  obtain ⟨G, hG, hGz, hGp⟩ := exists_openEmbedding_lift hp k.isOpenEmbedding_planeChart hx
  have hx' : p (H (G z)) = k'.planeChart z' := by rw [hpH, hGp, e]
  obtain ⟨G', hG', hGz', hGp'⟩ := exists_openEmbedding_lift hp k'.isOpenEmbedding_planeChart hx'
  have hHG := k.isOpenEmbedding_lift hp f hH hpH hG.continuous hGp
  have i1 := isOrientationPreservingAt_lift_iff hs hp f hH hpH k h hG hGp hg hgp z v
  have i2 := isOrientationPreservingAt_lift_iff (H := id) hs hp (Homeomorph.refl _)
    continuous_id (fun _ => rfl) h' k' hg' hgp' hG' hGp' v' z'
  have hop := (isOrientationPreservingAt_change_iff hG' hHG (v := z) (v' := z') hGz'.symm).2
    ((i1.trans hiff).trans i2)
  refine isOrientationPreservingAt_iff.2 ((isOrientationPreservingAt_iff.1 hop).congr ?_)
  set A := hG'.toOpenPartialHomeomorph G'
  have hv : H (G z) ∈ A.target := hGz' ▸ A.map_source (mem_univ z')
  filter_upwards [hHG.continuous.continuousAt.preimage_mem_nhds (A.open_target.mem_nhds hv)]
    with w hw
  show A.symm (H (G w)) = k'.surfaceChart.symm (f (k.planeChart w))
  have e2 : G' (A.symm (H (G w))) = H (G w) := A.right_inv hw
  have e3 : k'.planeChart (A.symm (H (G w))) = f (k.planeChart w) := by
    rw [← hGp', e2, hpH, hGp]
  rw [← e3, k'.symm_planeChart]

end CassonHeegaard

end Canon
