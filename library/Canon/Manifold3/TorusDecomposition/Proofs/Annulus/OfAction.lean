/-
The essential annulus of an action on a tree.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Annulus.SmoothCase
import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.SmoothModel

/-!
# The essential annulus of an action on a tree

In a toral piece let a power of a class `h` of infinite order with normal cyclic subgroup lie in
the group of a boundary component and fix a vertex of a tree on which that group has an element
fixing none.  The piece has a smooth model, so it has an essential annulus with a rim on that
component whose core has a power equal to a power of `h`.

## Main results

* `NormalSurfaces.TorusUniqueness.IsEssentialAnnulus.comp_homeomorph`
* `NormalSurfaces.TorusUniqueness.exists_essentialAnnulus_of_action`
-/

open Set Function Topology
open Path.Homotopic.Quotient renaming mk → qmk
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace NormalSurfaces.TorusUniqueness

/-- A homeomorphism carries essential annuli to essential annuli. -/
theorem IsEssentialAnnulus.comp_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {a : C(Circle × I, X)} (ha : IsEssentialAnnulus a) (g : X ≃ₜ Y) :
    IsEssentialAnnulus ((g : C(X, Y)).comp a) := by
  have hb : ∀ z, g z ∈ Canon.manifoldBoundary 3 Y ↔ z ∈ Canon.manifoldBoundary 3 X := fun z => by
    rw [← Canon.image_manifoldBoundary g, g.injective.mem_set_image]
  refine ⟨?_, fun p => (hb _).trans (ha.mem_boundary_iff p), fun z => ?_, fun η hη hh => ?_⟩
  · obtain ⟨c, hc, hc0⟩ := ha.exists_collar
    exact ⟨g ∘ c, g.isOpenEmbedding.comp hc, fun p => congrArg g (hc0 p)⟩
  · intro u u' e
    refine ha.core_injective z ?_
    induction u using Path.Homotopic.Quotient.ind with | mk l => ?_
    induction u' using Path.Homotopic.Quotient.ind with | mk l' => ?_
    obtain ⟨F⟩ := Path.Homotopic.Quotient.exact e
    refine Path.Homotopic.Quotient.eq.2 ⟨⟨⟨(g.symm : C(Y, X)).comp F.toContinuousMap,
      fun t => ?_, fun t => ?_⟩, fun s t ht => ?_⟩⟩
    · exact (congrArg g.symm (F.apply_zero t)).trans (g.symm_apply_apply _)
    · exact (congrArg g.symm (F.apply_one t)).trans (g.symm_apply_apply _)
    · exact (congrArg g.symm (F.eq_fst s ht)).trans (g.symm_apply_apply _)
  · let η' : Path (a (1, 0)) (a (1, 1)) :=
      (η.map g.symm.continuous).cast (g.symm_apply_apply _).symm (g.symm_apply_apply _).symm
    refine ha.not_homotopic_boundary η' (fun t => (hb _).1 ?_) ?_
    · show g (g.symm (η t)) ∈ _
      rw [g.apply_symm_apply]
      exact hη t
    · obtain ⟨F⟩ := hh
      refine ⟨⟨⟨(g.symm : C(Y, X)).comp F.toContinuousMap, fun t => ?_, fun t => ?_⟩,
        fun s t ht => ?_⟩⟩
      · exact congrArg g.symm (F.apply_zero t)
      · exact (congrArg g.symm (F.apply_one t)).trans (g.symm_apply_apply _)
      · exact congrArg g.symm (F.eq_fst s ht)

/-- A component of the boundary of a smooth manifold is closed, and so is the rest. -/
private theorem isClosed_boundaryComponent {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] {x' : X}
    (hx' : x' ∈ Canon.manifoldBoundary 3 X) :
    IsClosed (connectedComponentIn (Canon.manifoldBoundary 3 X) x') ∧
      IsClosed (Canon.manifoldBoundary 3 X \
        connectedComponentIn (Canon.manifoldBoundary 3 X) x') := by
  set B := Canon.manifoldBoundary 3 X with hB
  set C := connectedComponentIn B x'
  have hBcl : IsClosed B := Canon.isClosed_manifoldBoundary
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary X) :=
    Manifold.BoundaryChart.boundaryChartedSpace 3 X
  have : LocallyConnectedSpace ↥B := by
    rw [hB, Canon.manifoldBoundary_eq_boundary]
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2))
      ↥((𝓡∂ 3).boundary X)
    infer_instance
  have hCim : C = Subtype.val '' connectedComponent (⟨x', hx'⟩ : ↥B) :=
    connectedComponentIn_eq_image hx'
  have hcl : IsClosed C := hCim ▸ hBcl.isClosedEmbedding_subtypeVal.isClosedMap _
    isClosed_connectedComponent
  have hrest : IsClosed (B \ C) := by
    rw [show B \ C = Subtype.val '' (connectedComponent (⟨x', hx'⟩ : ↥B))ᶜ by
      rw [hCim, image_compl_eq_range_sdiff_image Subtype.val_injective, Subtype.range_coe]]
    exact hBcl.isClosedEmbedding_subtypeVal.isClosedMap _
      isOpen_connectedComponent.isClosed_compl
  exact ⟨hcl, hrest⟩

/-- **The essential annulus of an action.** -/
theorem exists_essentialAnnulus_of_action {Q : Type} [TopologicalSpace Q] (hQ : IsToralPiece Q)
    (x : Canon.manifoldBoundary 3 Q) (h : FundamentalGroup Q (x : Q)) (hinf : ¬ IsOfFinOrder h)
    (hnormal : (Subgroup.zpowers h).Normal) {n : ℤ} (hn : n ≠ 0)
    (hA : h ^ n ∈ (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Canon.manifoldBoundary 3 Q, Q)) x).range)
    {V : Type*} [MulAction (FundamentalGroup Q (x : Q)) V] {T : SimpleGraph V} (hT : T.IsTree)
    (hadj : Canon.TreeSplitting.PreservesAdj (FundamentalGroup Q (x : Q)) T)
    (hinv : Canon.TreeSplitting.NoInversion (FundamentalGroup Q (x : Q)) T)
    (hfix : ∃ v : V, h ^ n • v = v)
    (hfree : ∃ g ∈ (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Canon.manifoldBoundary 3 Q, Q)) x).range,
        ∀ v : V, g • v ≠ v) :
    ∃ (a : C(Circle × I, Q)) (p : Path (x : Q) (a (1, 0))) (m k : ℤ), IsEssentialAnnulus a ∧
      (∀ t, p t ∈ Canon.manifoldBoundary 3 Q) ∧ m ≠ 0 ∧ k ≠ 0 ∧
      (Canon.curveClass (a.comp (ContinuousMap.id Circle |>.prodMk (.const Circle 0))) :
        FundamentalGroup Q (a (1, 0))) ^ m =
          FundamentalGroup.fundamentalGroupMulEquivOfPath p (h ^ k) := by
  classical
  have := hQ.compactSpace
  have := hQ.connectedSpace
  obtain ⟨X, _, _, _, ⟨e₀⟩⟩ := hQ.isIrreducible.exists_halfSpaceModel hQ.isOrientableManifold
  have hXor := hQ.isOrientableManifold.of_homeomorph e₀
  have hXirr := hQ.isIrreducible.of_homeomorph e₀
  have := e₀.compactSpace
  have : ConnectedSpace X := e₀.surjective.connectedSpace e₀.continuous
  have := hXor.1.t2Space
  have : LocallyPathConnectedSpace X := hXor.1.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨x, hx⟩ := x
  obtain ⟨x', rfl⟩ := e₀.symm.surjective x
  have hb : ∀ z, e₀.symm z ∈ Canon.manifoldBoundary 3 Q ↔ z ∈ Canon.manifoldBoundary 3 X :=
    fun z => by rw [← Canon.image_manifoldBoundary e₀.symm, e₀.symm.injective.mem_set_image]
  set B := Canon.manifoldBoundary 3 X
  set C := connectedComponentIn B x'
  have hx' : x' ∈ B := (hb x').1 hx
  -- the component is open and closed in the boundary
  obtain ⟨hcl, hrest⟩ := isClosed_boundaryComponent hx'
  obtain ⟨τ⟩ := hQ.nonempty_torus (e₀.symm x') hx
  have hCQ : e₀.symm '' C = connectedComponentIn (Canon.manifoldBoundary 3 Q) (e₀.symm x') := by
    rw [← Canon.image_manifoldBoundary e₀.symm, ← e₀.symm.image_connectedComponentIn hx']
  let eC : ↥C ≃ₜ Circle × Circle :=
    ((e₀.symm.image C).trans (Homeomorph.setCongr hCQ)).trans τ
  let y₀ : ↥C := ⟨x', mem_connectedComponentIn hx'⟩
  let φ := FundamentalGroup.map (e₀.symm : C(X, Q)) x'
  have hφ : Bijective φ := Canon.bijective_fundamentalGroup_map_homeomorph e₀.symm x'
  let ι : C(Canon.manifoldBoundary 3 Q, Q) := ⟨Subtype.val, continuous_subtype_val⟩
  let ιC : C(↥C, X) := ⟨Subtype.val, continuous_subtype_val⟩
  -- loops of the boundary at the point lie in the component
  have hlift : ∀ g ∈ (FundamentalGroup.map ι ⟨e₀.symm x', hx⟩).range,
      ∃ b : FundamentalGroup ↥C y₀, φ (FundamentalGroup.map ιC y₀ b) = g := by
    rintro _ ⟨u, rfl⟩
    induction u using Path.Homotopic.Quotient.ind with | mk l => ?_
    have hl : ∀ t, e₀ (l t) ∈ C := fun t => by
      have hsub : range (fun t => e₀ (l t)) ⊆ B := range_subset_iff.2 fun t =>
        (hb _).1 (by rw [e₀.symm_apply_apply]; exact (l t).2)
      exact (isPreconnected_range (e₀.continuous.comp
        (continuous_subtype_val.comp l.continuous))).subset_connectedComponentIn
          ⟨0, by simp⟩ hsub (mem_range_self t)
    let l' : Path y₀ y₀ := ⟨⟨fun t => ⟨e₀ (l t), hl t⟩,
      (e₀.continuous.comp (continuous_subtype_val.comp l.continuous)).subtype_mk _⟩,
      Subtype.ext (by simp [y₀]), Subtype.ext (by simp [y₀])⟩
    exact ⟨FundamentalGroup.fromPath (qmk l'), congrArg qmk
      (Path.ext (funext fun t => e₀.symm_apply_apply _))⟩
  obtain ⟨h', rfl⟩ := hφ.2 h
  obtain ⟨b, hb'⟩ := hlift _ hA
  obtain ⟨g, hg, hgfree⟩ := hfree
  obtain ⟨g', rfl⟩ := hlift g hg
  have hbh : FundamentalGroup.map ιC y₀ b = h' ^ n := hφ.1 (hb'.trans (map_zpow φ h' n).symm)
  let _ : MulAction (FundamentalGroup X (y₀ : X)) V := MulAction.compHom V φ
  have hinf' : ¬ IsOfFinOrder h' := fun hf => hinf (φ.isOfFinOrder hf)
  have hnormal' : (Subgroup.zpowers h').Normal := by
    have := hnormal.comap φ
    rwa [← MonoidHom.map_zpowers, Subgroup.comap_map_eq_self_of_injective hφ.1] at this
  obtain ⟨a, p, m, k, ha, hp, hm, hk, he⟩ := exists_essentialAnnulus_of_smooth hXirr hXor
    (connectedComponentIn_subset B x') hcl hrest eC y₀ h' hinf' hnormal' hn b hbh hT
    (fun u => hadj _) (fun u => hinv _)
    (hfix.imp fun v hv => show φ (h' ^ n) • v = v by rwa [map_zpow]) ⟨g', hgfree⟩
  refine ⟨(e₀.symm : C(X, Q)).comp a, p.map e₀.symm.continuous, m, k,
    ha.comp_homeomorph e₀.symm, fun t => (hb _).2 (connectedComponentIn_subset B x' (hp t)),
    hm, hk, ?_⟩
  have h2 := congrArg (FundamentalGroup.map (e₀.symm : C(X, Q)) (a (1, 0))) he
  rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath] at h2
  refine Eq.trans ?_ (h2.trans (congrArg _ (map_zpow φ h' k)))
  exact (map_zpow (FundamentalGroup.map (e₀.symm : C(X, Q)) (a (1, 0))) (Canon.curveClass
    (a.comp (ContinuousMap.id Circle |>.prodMk (.const Circle 0)))) m).symm

end NormalSurfaces.TorusUniqueness
