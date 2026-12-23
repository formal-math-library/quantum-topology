/-
No product beside the surface of a normal cut.
-/
import Canon.Bridge.Proofs.Manifold3.Lifted.Crossing
import Canon.Bridge.Proofs.Manifold3.Lifted.FixedPiece
import Canon.Bridge.Proofs.Manifold3.TopSurface.NoProduct
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.PolyhedralBand
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerLevel
import Canon.Manifold3.ToroidalBoundary

/-!
# No product beside a surface

A lifted piece beside a lifted surface reaches along every point of that surface.  So it reaches
the boundary outside the cusp part if the rim leaves the cusp part, or if the surface does not
separate and the boundary is not all cusp.  If the boundary is all cusp, it consists of tori and
the surface is that of a class that is not fibred: then the index of the group of the lifted
surface in that of the piece is infinite.

## Main results

* `Canon.TwoSidedCut.component_inter_boundary_nonempty`
* `Manifold3.Hyperbolisation.noProduct_of_normalSurface`: the field of a normal cut.
-/

noncomputable section

open Set Function Topology TopManifold MulAction
open scoped Manifold ContDiff Pointwise

namespace Canon.TwoSidedCut

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W] [T2Space X]
  [LocallyPathConnectedSpace X] {p : W → X} (C : TwoSidedCut X)

omit [T2Space X] [LocallyPathConnectedSpace X] in
/-- A component over a path connected set lies over each point of the set. -/
private theorem exists_mem_component (hp : IsUniversalCover p) {B : Set X}
    (hB : IsPathConnected B) {e : W} (he : p e ∈ B) {x : X} (hx : x ∈ B) :
    ∃ u ∈ connectedComponentIn (p ⁻¹' B) e, p u = x := by
  obtain ⟨γ, hγ⟩ := hB.joinedIn (p e) he x hx
  have hl := hp.isCoveringMap.liftPath_lifts γ e γ.source
  refine ⟨hp.isCoveringMap.liftPath γ e γ.source 1,
    (isPreconnected_range (hp.isCoveringMap.liftPath γ e γ.source).continuous
      ).subset_connectedComponentIn ⟨0, hp.isCoveringMap.liftPath_zero ..⟩ ?_ ⟨1, rfl⟩,
    (congrFun hl 1).trans γ.target⟩
  rintro _ ⟨t, rfl⟩
  show (p ∘ _) t ∈ B
  rw [hl]
  exact hγ t

/-- **A piece beside a lifted surface reaches the boundary outside a closed set** that does not
contain the rim, or not the boundary if the surface does not separate. -/
theorem component_inter_boundary_nonempty (hS : IsTopologicalManifold 2 C.surface)
    (hp : IsUniversalCover p) (hc : IsPathConnected C.surface) {Z : Set X} (hZ : IsClosed Z)
    (h : IsPreconnected C.surfaceᶜ ∧ ¬ boundary 3 X ⊆ Z ∨ ¬ C.surface ∩ boundary 3 X ⊆ Z)
    {e v : W} (hv : p v ∉ C.surface)
    (hmeet : (closure (connectedComponentIn (p ⁻¹' C.surfaceᶜ) v) ∩
      connectedComponentIn (p ⁻¹' C.surface) e).Nonempty) :
    (connectedComponentIn (p ⁻¹' C.surfaceᶜ) v ∩ p ⁻¹' (boundary 3 X \ Z)).Nonempty := by
  have : LocallyPathConnectedSpace W := hp.isCoveringMap.locallyPathConnectedSpace
  obtain ⟨w, hwv, hwe⟩ := hmeet
  have hwS : p w ∈ C.surface := connectedComponentIn_subset (p ⁻¹' C.surface) e hwe
  obtain ⟨x, ⟨hxb, hxZ⟩, hx⟩ : ∃ x ∈ boundary 3 X \ Z,
      x ∈ C.surface ∨ x ∉ C.surface ∧ IsPreconnected C.surfaceᶜ := by
    rcases h with ⟨hpre, h⟩ | h <;> obtain ⟨x, hx, hxZ⟩ := not_subset.1 h
    · exact ⟨x, ⟨hx, hxZ⟩, (em (x ∈ C.surface)).imp_right fun h => ⟨h, hpre⟩⟩
    · exact ⟨x, ⟨hx.2, hxZ⟩, .inl hx.1⟩
  rcases hx with hxS | ⟨hxS, hpre⟩
  · obtain ⟨u, hu, hux⟩ := exists_mem_component hp hc hwS hxS
    rw [C.connectedComponentIn_preimage_compl hp w hv] at hwv ⊢
    rw [C.closure_pieceSet_compl hp w] at hwv
    set a := hp.pieceAt w C.surface w hwS
    have hwa : w ∈ hp.pieceSet w a := ⟨hwS, rfl⟩
    have hua : u ∈ hp.pieceSet w a := C.subset_pieceSet_of_isPreconnected hp w
      isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
      ⟨w, mem_connectedComponentIn hwS, hwa⟩ hu
    obtain ⟨y, hyZ, hy, hyb⟩ := mem_closure_iff.1
      (mem_closure_boundary_side (C := C) hS (hux.symm ▸ hxb) hua
        (C.eq_end_of_mem_region hp w hwa hwv)) _
      (hZ.isOpen_compl.preimage hp.isCoveringMap.continuous)
      (show p u ∉ Z from hux.symm ▸ hxZ)
    exact ⟨y, hy, hyb, hyZ⟩
  · obtain ⟨u, hu, hux⟩ := exists_mem_component hp
      ((C.isCompact.isClosed.isOpen_compl.isConnected_iff_isPathConnected).1 ⟨⟨x, hxS⟩, hpre⟩)
      hv hxS
    exact ⟨u, hu, show p u ∈ boundary 3 X \ Z from hux.symm ▸ ⟨hxb, hxZ⟩⟩

end Canon.TwoSidedCut

namespace Manifold3.Hyperbolisation

open NormalSurfaces.Haken.Hierarchy

/-- The components of a disjoint union of copies of a connected space are copies of it. -/
private theorem nonempty_homeomorph_component {Y K T : Type*} [TopologicalSpace Y]
    [TopologicalSpace K] [DiscreteTopology K] [TopologicalSpace T] [PreconnectedSpace T]
    {B : Set Y} (ε : B ≃ₜ K × T) {x : Y} (hx : x ∈ B) :
    Nonempty (connectedComponentIn B x ≃ₜ T) := by
  let f : T → Y := fun t => (ε.symm ((ε ⟨x, hx⟩).1, t) : Y)
  have hpair : IsEmbedding (fun t : T => ((ε ⟨x, hx⟩).1, t)) :=
    Function.LeftInverse.isEmbedding (f := Prod.snd) (fun _ => rfl) continuous_snd
      (continuous_const.prodMk continuous_id)
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp (ε.symm.isEmbedding.comp hpair)
  have hrange : range f = connectedComponentIn B x := by
    apply Subset.antisymm
    · refine (isPreconnected_range hf.continuous).subset_connectedComponentIn
        ⟨(ε ⟨x, hx⟩).2, congrArg Subtype.val (ε.symm_apply_apply ⟨x, hx⟩)⟩ ?_
      rintro _ ⟨t, rfl⟩
      exact (ε.symm ((ε ⟨x, hx⟩).1, t)).2
    · intro y hy
      have hyB : y ∈ B := connectedComponentIn_subset B x hy
      have hpre : PreconnectedSpace (connectedComponentIn B x) :=
        Subtype.preconnectedSpace isPreconnected_connectedComponentIn
      have h : (ε ⟨y, hyB⟩).1 = (ε ⟨x, hx⟩).1 :=
        hpre.constant (f := fun z : connectedComponentIn B x =>
            (ε (Set.inclusion (connectedComponentIn_subset B x) z)).1)
          (continuous_fst.comp (ε.continuous.comp (continuous_inclusion _)))
          (x := ⟨y, hy⟩) (y := ⟨x, mem_connectedComponentIn hx⟩)
      refine ⟨(ε ⟨y, hyB⟩).2, ?_⟩
      show (ε.symm ((ε ⟨x, hx⟩).1, (ε ⟨y, hyB⟩).2) : Y) = y
      rw [← h]
      exact congrArg Subtype.val (ε.symm_apply_apply ⟨y, hyB⟩)
  exact ⟨(hf.toHomeomorph.trans (Homeomorph.setCongr hrange)).symm⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type} [TopologicalSpace M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- **No product beside a normal surface.**  The copy of a surface leaves no product piece if its
rim leaves the cusp part, or if it is a cut surface, which at a top level, where the boundary is
all cusp, is that of a class that is not fibred and of negative Euler characteristic in an
orientable manifold bounded by tori. -/
theorem noProduct_of_normalSurface {A C S H : Set E} (hband : IsPolyhedralBand A S H)
    (hC : IsClosed C) (g : M ≃ₜ A) {S₀ : Set M} (D : Canon.CutFrame S₀)
    (hg : g '' S₀ = Subtype.val ⁻¹' S)
    (h : ¬ S ∩ setBoundary A ⊆ C ∨ IsCutSurface S₀ ∧ (setBoundary A ⊆ C →
      Canon.IsOrientableManifold 3 M ∧ Manifold3.HasToroidalBoundary M ∧ IsTopCutSurface S₀ ∧
        ∃ χ < 0, Canon.HasEulerChar S₀ χ))
    {W : Type} [TopologicalSpace W] (p : W → A) (hp : Canon.IsUniversalCover p) (e v : W)
    (hv : (p v : E) ∉ S)
    (hmeet : (closure (connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)ᶜ) v) ∩
      connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)) e).Nonempty) :
    (stabilizer (Canon.deckTransformations p)
        (connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)) e)).relIndex
        (stabilizer (Canon.deckTransformations p)
          (connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)ᶜ) v)) = 0 ∨
      (connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)ᶜ) v ∩
        p ⁻¹' (boundary 3 A \ Subtype.val ⁻¹' C)).Nonempty := by
  set S₁ : Set A := Subtype.val ⁻¹' S
  have : LocallyPathConnectedSpace M :=
    Canon.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : LocallyPathConnectedSpace A := g.symm.isOpenEmbedding.locallyPathConnectedSpace
  have : CompactSpace A := g.compactSpace
  obtain ⟨c, hc, hc0, -⟩ := hband.exists_collar
  let T : Canon.TwoSidedCut A := ⟨S₁, c, hband.witness.1.2.1.isCompact, hc, hc0⟩
  have hS₁ : IsTopologicalManifold 2 T.surface := hband.witness.2.2.2.1
  have hconn : IsPathConnected T.surface := by
    have hne : IsConnected T.surface := by
      obtain ⟨z, hz⟩ := hband.isConnected.nonempty
      have hSA : S ⊆ A := hband.surface_subset.trans hband.subset
      refine ⟨⟨⟨z, hSA hz⟩, hz⟩, IsInducing.subtypeVal.isPreconnected_image.1 ?_⟩
      rw [Subtype.image_preimage_coe, inter_eq_right.2 hSA]
      exact hband.isConnected.isPreconnected
    have : ConnectedSpace T.surface := isConnected_iff_connectedSpace.1 hne
    have : LocallyPathConnectedSpace T.surface := hS₁.toOther.locallyPathConnectedSpace
    exact isPathConnected_iff_pathConnectedSpace.2
      (pathConnectedSpace_iff_connectedSpace.2 inferInstance)
  have houter : (¬ setBoundary A ⊆ C → ¬ boundary 3 A ⊆ (Subtype.val ⁻¹' C : Set A)) :=
    fun h h' => h (image_subset_iff.2 h')
  rcases h with h | ⟨hcut, htop⟩
  · refine .inr (T.component_inter_boundary_nonempty hS₁ hp hconn
      (hC.preimage continuous_subtype_val) (.inr fun h' => h ?_) hv hmeet)
    rintro _ ⟨hz, z, hzb, rfl⟩
    exact h' ⟨hz, hzb⟩
  by_cases hA : setBoundary A ⊆ C
  · refine .inl ?_
    obtain ⟨hor, ⟨k, ⟨ε⟩⟩, hS, χ, hχ, hχS⟩ := htop hA
    have hp' : Canon.IsUniversalCover (g.symm ∘ p) :=
      ⟨hp.isCoveringMap.homeomorph_comp g.symm, g.symm.surjective.comp hp.surjective,
        hp.simplyConnectedSpace⟩
    have hpre : (g.symm ∘ p) ⁻¹' S₀ = p ⁻¹' S₁ := by
      rw [preimage_comp, g.preimage_symm, hg]
    have hdeck : Canon.deckTransformations p = Canon.deckTransformations (g.symm ∘ p) := by
      ext δ
      exact forall_congr' fun w => g.symm.injective.eq_iff.symm
    have hpre' : (g.symm ∘ p) ⁻¹' S₀ᶜ = p ⁻¹' S₁ᶜ := congrArg compl hpre
    have hst (B : Set W) : stabilizer (Canon.deckTransformations p) B =
        (stabilizer (Canon.deckTransformations (g.symm ∘ p)) B).comap
          (Subgroup.inclusion hdeck.le) :=
      Subgroup.ext fun _ => Iff.rfl
    rw [hst, hst, Subgroup.relIndex_comap,
      Subgroup.map_comap_eq_self_of_surjective (f := Subgroup.inclusion hdeck.le)
        (fun x => ⟨⟨x.1, hdeck.symm.le x.2⟩, rfl⟩), ← hpre, ← hpre']
    refine hS.relIndex_stabilizer_eq_zero D hor ?_ hχ hχS
      (fun x hx => ⟨fun φ => ?_⟩) hp' (show (g.symm ∘ p) v ∉ S₀ from fun h' => hv ?_) ?_
    · rw [← (g.injective.preimage_image S₀ : g ⁻¹' (g '' S₀) = S₀), hg, ← g.image_symm]
      exact hband.witness.1.image_homeomorph g.symm
    · have : ConnectedSpace Circle :=
        (show Surjective Circle.exp from fun z => ⟨_, Circle.exp_arg z⟩).connectedSpace
          Circle.exp.continuous
      obtain ⟨ψ⟩ := nonempty_homeomorph_component ε hx
      exact (Circle.isEmpty_homeomorph_prod_sphere Circle).false (ψ.symm.trans φ)
    · exact hg.le ⟨_, h', g.apply_symm_apply _⟩
    · rwa [hpre, hpre']
  · refine .inr (T.component_inter_boundary_nonempty hS₁ hp hconn
      (hC.preimage continuous_subtype_val) (.inl ⟨?_, houter hA⟩) hv hmeet)
    obtain ⟨hsm, -, hc₀, -, f, ⟨θ, hθ, hθf⟩, hno⟩ := hcut
    obtain ⟨C₀, rfl⟩ := hsm.isTwoSided.exists_twoSidedCut hsm.1.isCompact
    have : ConnectedSpace C₀.surface := isConnected_iff_connectedSpace.1 hc₀
    have : LocallyPathConnectedSpace C₀.surface := C₀.locallyPathConnectedSpace_surface
    show IsPreconnected S₁ᶜ
    rw [← hg, ← image_compl_eq g.bijective]
    refine (C₀.isPreconnected_compl
      (Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3) (M := M))
      (isPathConnected_iff_pathConnectedSpace.2
        (pathConnectedSpace_iff_connectedSpace.2 inferInstance)) f hθ hθf fun L => ?_).image g
        g.continuous.continuousOn
    by_contra! hL
    exact hno ⟨L, L.continuous.continuousOn, fun x _ => hL x⟩

end Manifold3.Hyperbolisation

end
