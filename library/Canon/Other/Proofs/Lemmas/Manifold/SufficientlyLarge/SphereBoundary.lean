import Canon.Other.Proofs.Lemmas.Manifold.ClosedBall
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Connected
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Manifold.NotSufficientlyLarge
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.ParallelBoundary
import Canon.Other.Proofs.Manifold.ThreeManifold.Irreducible

/-!
# An irreducible manifold with a boundary sphere is the ball

A parallel copy of the sphere bounds a ball, which is all of the manifold inside the copy.
-/

noncomputable section

open Set Function Topology Metric
open scoped Manifold ContDiff

namespace Canon

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- A connected irreducible compact 3-manifold other than the ball has no sphere among the
components of its boundary. -/
theorem IsIrreducible.isEmpty_boundaryComponent_homeomorph_sphere (hirr : IsIrreducible M)
    (hball : IsEmpty (M ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ∀ x ∈ manifoldBoundary 3 M,
      IsEmpty (connectedComponentIn (manifoldBoundary 3 M) x ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  intro x hx
  refine ⟨fun φ => ?_⟩
  suffices Nonempty (M ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) from hball.false this.some
  classical
  have hM := hirr.1
  have := hM.t2Space
  obtain ⟨push, hemb, -, h2, -, -, hrange, hout⟩ := exists_push (M := M)
  set T := manifoldBoundary 3 M
  set C := connectedComponentIn T x
  have hCT : C ⊆ T := connectedComponentIn_subset _ _
  set P := push '' C
  have hcl : IsClosed C := by
    have := (isClosed_manifoldBoundary (n := 3) (M := M)).isClosedMap_subtype_val _
      (isClosed_connectedComponent (x := (⟨x, hx⟩ : T)))
    rwa [← connectedComponentIn_eq_image hx] at this
  have hopen : IsOpen (Subtype.val ⁻¹' C : Set T) := by
    have hT : IsTopologicalManifoldWithBoundary 2 T :=
      (hM.isClosedTopologicalManifold_boundary (m := 1)).isTopologicalManifoldWithBoundary
    have := hT.locallyPathConnectedSpace
    show IsOpen (Subtype.val ⁻¹' connectedComponentIn T x : Set T)
    rw [connectedComponentIn_eq_image hx, preimage_image_eq _ Subtype.val_injective]
    exact isOpen_connectedComponent
  -- the copy of the sphere is two-sided, so bounds a ball
  let eT := hemb.homeomorphImage T
  have hP2 : IsTwoSided P := by
    refine h2.of_isOpen_preimage (image_mono hCT) ?_
    convert hopen.preimage eT.symm.continuous using 1
    ext z
    obtain ⟨a, rfl⟩ := eT.surjective z
    simp only [mem_preimage, Homeomorph.symm_apply_apply]
    exact ⟨fun ⟨b, hb, hba⟩ => hemb.injective hba ▸ hb, fun ha => ⟨a, ha, rfl⟩⟩
  obtain ⟨f, hf, hfP⟩ := hirr.2 P ⟨(hemb.homeomorphImage C).symm.trans φ⟩ hP2
  set W := f '' {p | ‖(p : EuclideanSpace ℝ (Fin 3))‖ < 1}
  have hW : IsOpen W ∧ W ⊆ manifoldInterior 3 M := by
    let F : EuclideanSpace ℝ (Fin 3) → M := fun v =>
      if h : v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 then f ⟨v, h⟩ else x
    have hF : ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, F p = f p := fun p => dif_pos p.2
    have hb : ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
    have hFc : ContinuousOn F (closedBall 0 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact hf.continuous.congr fun p => (hF p).symm
    have himg : F '' ball 0 1 = W := by
      ext y
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨⟨v, hb hv⟩, mem_ball_zero_iff.1 hv, (hF ⟨v, hb hv⟩).symm⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p.1, mem_ball_zero_iff.2 hp, hF p⟩
    rw [← himg]
    refine isOpen_image_and_subset_manifoldInterior hM isOpen_ball (hFc.mono hb)
      fun v hv w hw h => ?_
    rw [hF ⟨v, hb hv⟩, hF ⟨w, hb hw⟩] at h
    exact congrArg Subtype.val (hf.injective h)
  have hdisj : ∀ y ∈ W, y ∉ P := by
    rintro _ ⟨p, hp, rfl⟩ hy
    obtain ⟨q, hq, hqp⟩ := hfP.symm.subset hy
    exact (hf.injective hqp ▸ hp : ‖(q : EuclideanSpace ℝ (Fin 3))‖ < 1).ne hq
  have hclosed : ∀ y, y ∈ range f → y ∉ P → y ∈ W := by
    rintro _ ⟨p, rfl⟩ hy
    exact ⟨p, (mem_closedBall_zero_iff.1 p.2).lt_of_ne fun h => hy (hfP ▸ ⟨p, h, rfl⟩), rfl⟩
  have hWB : W ⊆ range f := image_subset_range _ _
  have hBcl : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  -- a connected set off the copy lies in the ball or outside it
  have hside : ∀ K : Set M, IsPreconnected K → Disjoint K P → K ⊆ W ∨ K ⊆ (range f)ᶜ :=
    fun K hK hd =>
    hK.subset_or_subset hW.1 hBcl.isOpen_compl (disjoint_compl_right.mono_left hWB)
      fun y hy => (em (y ∈ range f)).imp (fun h => hclosed y h (disjoint_left.1 hd hy)) id
  have hin : range f ⊆ range push := fun y hy => by
    by_contra hy'
    obtain ⟨a, ha, γ, hγ⟩ := hout y hy'
    have hd : Disjoint (range γ) P := disjoint_left.2 fun z hz hzP => by
      obtain ⟨t, rfl⟩ := hz
      exact hγ t (image_subset_range _ _ hzP)
    rcases hside _ (isPreconnected_range γ.continuous) hd with h | h
    · exact (hW.2 (h ⟨0, γ.source⟩) : a ∈ manifoldInterior 3 M) |> ha
    · exact h ⟨1, γ.target⟩ hy
  have hint : IsPreconnected (manifoldInterior 3 M) := hM.isPreconnected_manifoldInterior
  have hd : Disjoint (push '' manifoldInterior 3 M) P :=
    disjoint_left.2 fun _ ⟨a, ha, hay⟩ ⟨b, hb, hby⟩ =>
    hCT hb (hemb.injective (hby.trans hay.symm) ▸ ha)
  have heq : range push = range f := by
    refine Subset.antisymm ?_ hin
    rcases hside _ (hint.image _ push.continuous.continuousOn) hd with h | h
    · refine (image_univ.symm.trans_subset ?_).trans (hBcl.closure_subset_iff.2 (h.trans hWB))
      exact (hM.dense_manifoldInterior.closure_eq ▸ subset_rfl :
        univ ⊆ closure (manifoldInterior 3 M)) |> fun h' => (image_mono h').trans
          (image_closure_subset_closure_image push.continuous)
    · exfalso
      have hmem : f ⟨0, by simp⟩ ∈ W := ⟨_, by simp, rfl⟩
      obtain ⟨a, ha⟩ := hin (hWB hmem)
      by_cases hai : a ∈ manifoldInterior 3 M
      · exact h ⟨a, hai, ha⟩ (hWB hmem)
      · obtain ⟨y, hyW, b, hb, hby⟩ : ∃ y ∈ W, y ∈ push '' manifoldInterior 3 M := by
          have hmem' : a ∈ push ⁻¹' W := show push a ∈ W from ha ▸ hmem
          obtain ⟨b, hbW, hb⟩ := hM.dense_manifoldInterior.inter_open_nonempty _
            (hW.1.preimage push.continuous) ⟨a, hmem'⟩
          exact ⟨_, hbW, b, hb, rfl⟩
        exact h ⟨b, hb, hby⟩ (hWB hyW)
  refine ⟨hemb.toHomeomorph.trans ((Homeomorph.setCongr heq).trans hf.toHomeomorph.symm)⟩

end Canon
