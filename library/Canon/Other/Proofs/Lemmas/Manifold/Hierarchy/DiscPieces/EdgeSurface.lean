import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Sum
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.LevelSurface
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StageChain
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.Manifold.Surface.NullhomotopicCurve
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.SphereRecognition
import Canon.Other.Proofs.Lemmas.Topology.PolarDisc

/-!
# The edges of a chain and discs in the open set

No component of an edge of a chain lies in a convex cell of the open set: all its loops would be
null-homotopic in it and it would be a sphere. A simple closed curve of an edge that bounds a
singular disc in the open set bounds a disc in the edge, which lies in its component.

## Main results

* `Canon.Chartwise.IsStageChain.not_component_subset_cell`
* `Canon.Chartwise.IsStageChain.exists_isDiscMap`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff unitInterval

namespace Canon.Chartwise

variable {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {O : Set N} {h : ℕ → N → ℝ} {g : ℕ → N → Circle} {n j : ℕ}

namespace IsStageChain

omit [T2Space N] in
/-- The edge of a stage has plane charts. -/
theorem hasPlaneCharts_edge (hc : IsStageChain O h g n) (hj : j ≤ n) :
    HasPlaneCharts {x // h j x = 0} :=
  hasPlaneCharts_of_manifoldInterior_eq_univ <| by
    have hb := manifoldBoundary_zeros_eq_empty (hc.isCompactSide j hj).contMDiff
      (hc.isCompactSide j hj).regular
    exact compl_empty_iff.1 hb

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- A disc in `O` with rim in an edge gives one in the edge. -/
theorem exists_continuousMap_edge (hc : IsStageChain O h g n) (hj : j ≤ n)
    {f : ℂ → N} (hf : ContinuousOn f (closedBall 0 1))
    (hfO : MapsTo f (closedBall 0 1) O) (hfz : MapsTo f (sphere 0 1) {x | h j x = 0}) :
    ∃ F : C(closedBall (0 : ℂ) 1, {x // h j x = 0}),
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
        (F z : N) = f z := by
  obtain ⟨f', hf', hf'z, heq⟩ := hc.exists_disc_in_edge j hj f hf hfO hfz
  exact ⟨⟨fun z => ⟨f' z, hf'z z.2⟩,
    (continuousOn_iff_continuous_domRestrict.1 hf').subtype_mk _⟩,
    fun z hz => heq (mem_sphere_zero_iff_norm.2 hz)⟩

/-- No component of an edge lies in a convex cell of `O`. -/
theorem not_component_subset_cell (hc : IsStageChain O h g n) (hj : j ≤ n)
    {x : N} (hx : h j x = 0) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {e : V → N} {C : Set V} (hC : IsCompact C)
    (hCc : Convex ℝ C) (he : ContinuousOn e C) (hei : InjOn e C) (heO : MapsTo e C O) :
    ¬ connectedComponentIn {y | h j y = 0} x ⊆ e '' C := fun hsub => by
  classical
  have hz : IsCompact {y | h j y = 0} := (hc.isCompactSide j hj).isCompact_zeros
  have := isCompact_iff_compactSpace.1 hz
  have hZ := isTopologicalManifoldWithBoundary_zeros (hc.isCompactSide j hj).contMDiff
    (hc.isCompactSide j hj).regular hz
  set X := ↥{y | h j y = 0}
  let x₀ : X := ⟨x, hx⟩
  set Y := connectedComponent x₀
  have := hZ.locallyPathConnectedSpace
  have hYo : IsOpen Y := isOpen_connectedComponent
  have hY := hZ.of_isOpenEmbedding hYo.isOpenEmbedding_subtypeVal
  have hYb : manifoldBoundary 2 Y = ∅ := by
    ext y
    rw [mem_manifoldBoundary_iff_of_isOpenEmbedding hYo.isOpenEmbedding_subtypeVal y |>.symm,
      show manifoldBoundary 2 X = ∅ from manifoldBoundary_zeros_eq_empty
        (hc.isCompactSide j hj).contMDiff (hc.isCompactSide j hj).regular]
    simp
  have hval : (Subtype.val '' Y : Set (N)) =
      connectedComponentIn {y | h j y = 0} x :=
    (connectedComponentIn_eq_image (show x ∈ {y | h j y = 0} from hx)).symm
  have : CompactSpace Y := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace Y := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have := hY.locallyPathConnectedSpace
  have : PathConnectedSpace Y := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  -- every loop of the component is null in it
  have hnull : ∀ (a : Y) (γ : Path a a), γ.Homotopic (Path.refl a) := fun a γ => by
    set e' := invFunOn e C
    have hmem : ∀ b : Y, ((b : X) : N) ∈ e '' C := fun b =>
      hsub (hval.subset ⟨b, b.2, rfl⟩)
    have he' : ∀ b : Y, e' ((b : X) : N) ∈ C ∧
        e (e' ((b : X) : N)) = ((b : X) : N) :=
      fun b => ⟨invFunOn_mem (hmem b), invFunOn_eq (hmem b)⟩
    have hγc : Continuous fun θ : I => e' ((γ θ : X) : N) :=
      (continuousOn_invFunOn hC he hei).comp_continuous
        (continuous_subtype_val.comp (continuous_subtype_val.comp γ.continuous)) fun θ => hmem _
    let G : I × I → V := fun q => (1 - (q.1 : ℝ)) • e' ((a : X) : N) +
      (q.1 : ℝ) • e' ((γ q.2 : X) : N)
    have hG : ∀ q, G q ∈ C := fun q =>
      hCc (he' _).1 (he' _).1 (sub_nonneg.2 q.1.2.2) q.1.2.1 (by ring)
    have hGc : Continuous G :=
      (by fun_prop : Continuous fun q : I × I =>
        (1 - (q.1 : ℝ)) • e' ((a : X) : N)).add
        ((continuous_subtype_val.comp continuous_fst).smul (hγc.comp continuous_snd))
    obtain ⟨F, hF⟩ := exists_disc_lift ⟨fun q => e (G q), he.comp_continuous hGc hG⟩
      (fun θ => by simp [G]) (fun ρ => by simp [G])
    let ι := Complex.orthonormalBasisOneI.repr
    have hι : ∀ z : ℂ, z ∈ closedBall (0 : ℂ) 1 →
        ι z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun z hz => by
      simpa [ι] using hz
    let f : ℂ → N := fun z =>
      if hz : z ∈ closedBall (0 : ℂ) 1 then F ⟨ι z, hι z hz⟩ else e (e' ((a : X) : _))
    have hfF : ∀ z (hz : z ∈ closedBall (0 : ℂ) 1), f z = F ⟨ι z, hι z hz⟩ := fun z hz => dif_pos hz
    have hrim : ∀ z ∈ sphere (0 : ℂ) 1, ∃ θ, f z = ((γ θ : X) : N) := by
      intro z hz
      obtain ⟨⟨ρ, θ⟩, hq⟩ := surjective_discPolar ⟨ι z, hι z (sphere_subset_closedBall hz)⟩
      refine ⟨θ, ?_⟩
      obtain rfl : ρ = 1 := Subtype.ext (by
        simpa [coe_discPolar, norm_turnPolar, abs_of_nonneg ρ.2.1, ι,
          mem_sphere_zero_iff_norm.1 hz] using congrArg (fun w => ‖w.1‖) hq)
      rw [hfF z (sphere_subset_closedBall hz), ← hq, hF]
      simp [G, (he' _).2]
    obtain ⟨F', hF'⟩ := hc.exists_continuousMap_edge hj (f := f)
      (continuousOn_iff_continuous_domRestrict.2 ((F.continuous.comp
        ((ι.continuous.comp continuous_subtype_val).subtype_mk fun z => hι z.1 z.2)).congr
          fun z => (hfF z.1 z.2).symm))
      (fun z hz => by
        rw [hfF z hz]
        obtain ⟨q, hq⟩ := surjective_discPolar ⟨ι z, hι z hz⟩
        rw [← hq, hF]
        exact heO (hG q))
      fun z hz => by
        obtain ⟨θ, hθ⟩ := hrim z hz
        rw [mem_ofPred_eq, hθ]
        exact (γ θ : X).2
    -- the disc in the edge lies in the component
    let R : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, X) :=
      F'.comp ⟨fun z => ⟨ι.symm z.1, mem_closedBall_zero_iff.2
        ((ι.symm.norm_map _).trans_le (mem_closedBall_zero_iff.1 z.2))⟩,
        (ι.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
    have hR : ∀ θ, R ⟨(rimLoop θ : EuclideanSpace ℝ (Fin 2)),
        sphere_subset_closedBall (rimLoop θ).2⟩ = γ θ := fun θ => by
      refine Subtype.ext ?_
      have hn : ‖ι.symm (rimLoop θ : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
        (ι.symm.norm_map _).trans (mem_sphere_zero_iff_norm.1 (rimLoop θ).2)
      refine (hF' ⟨ι.symm (rimLoop θ : EuclideanSpace ℝ (Fin 2)), mem_closedBall_zero_iff.2 hn.le⟩
        hn).trans ?_
      rw [hfF _ (mem_closedBall_zero_iff.2 hn.le)]
      have : (⟨ι (ι.symm (rimLoop θ : EuclideanSpace ℝ (Fin 2))),
          hι _ (mem_closedBall_zero_iff.2 hn.le)⟩ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) =
          discPolar (1, θ) := Subtype.ext (by simp [coe_discPolar, rimLoop])
      rw [this, hF]
      simp [G, (he' _).2]
    have : PreconnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
    have hRY : ∀ z, R z ∈ Y := fun z => by
      have hm : (a : X) ∈ range R := ⟨_, (hR 0).trans (by rw [γ.source])⟩
      have := (isPreconnected_range R.continuous).subset_connectedComponent hm (mem_range_self z)
      rwa [← connectedComponent_eq a.2] at this
    let R' : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, Y) :=
      ⟨fun z => ⟨R z, hRY z⟩, R.continuous.subtype_mk _⟩
    have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      (convex_closedBall _ _).contractibleSpace (nonempty_closedBall.2 zero_le_one)
    let incl : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      ⟨Set.inclusion sphere_subset_closedBall, continuous_inclusion _⟩
    exact homotopic_refl_of_rim_nullhomotopic (R := R'.comp incl)
      (((id_nullhomotopic _).comp_right R').comp_left incl) fun θ => Subtype.ext (hR θ)
  have : SimplyConnectedSpace Y := simply_connected_iff_loops_nullhomotopic.2 ⟨inferInstance, hnull⟩
  have h1 : homTwoCard Y = 1 := by
    rw [homTwoCard_eq (⟨x₀, mem_connectedComponent⟩ : Y), Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun φ ψ => MonoidHom.ext fun p => by rw [Subsingleton.elim p 1, map_one, map_one]⟩,
      ⟨1⟩⟩
  obtain ⟨φ⟩ := nonempty_homeomorph_sphere_of_homTwoCard_eq_one hY hYb h1
  exact (hc.not_sphere j hj x hx).false (((Homeomorph.setCongr hval.symm).trans
    (IsEmbedding.subtypeVal.homeomorphImage Y).symm).trans φ)

/-- A simple closed curve of an edge that bounds a singular disc in `O` bounds a disc in the
edge. -/
theorem exists_isDiscMap (hc : IsStageChain O h g n) (hj : j ≤ n)
    {f : ℂ → N} (hf : ContinuousOn f (closedBall 0 1))
    (hfO : MapsTo f (closedBall 0 1) O) (hfz : MapsTo f (sphere 0 1) {x | h j x = 0})
    (hfi : InjOn f (sphere 0 1)) :
    ∃ q : ℂ → N, IsDiscMap q ∧
      MapsTo q (closedBall 0 1) {x | h j x = 0} ∧ q '' sphere 0 1 = f '' sphere 0 1 := by
  classical
  obtain ⟨F, hF⟩ := hc.exists_continuousMap_edge hj hf hfO hfz
  let F₁ : ℂ → {x // h j x = 0} := fun z =>
    if hz : z ∈ closedBall (0 : ℂ) 1 then F ⟨z, hz⟩ else F ⟨0, mem_closedBall_self zero_le_one⟩
  have hF₁ : ∀ z ∈ sphere (0 : ℂ) 1, (F₁ z : N) = f z := fun z hz => by
    simp only [F₁, dif_pos (sphere_subset_closedBall hz)]
    exact hF ⟨z, _⟩ (mem_sphere_zero_iff_norm.1 hz)
  obtain ⟨G, hG, hGs⟩ := exists_isDiscMap_of_injOn_sphere (hc.hasPlaneCharts_edge hj) (F := F₁)
    (continuousOn_iff_continuous_domRestrict.2 (F.continuous.congr fun z => by
      simp only [domRestrict_apply, F₁, dif_pos z.2, Subtype.coe_eta]))
    fun z hz w hw e => hfi hz hw (by rw [← hF₁ z hz, e, hF₁ w hw])
  refine ⟨fun z => G z, ⟨continuous_subtype_val.comp_continuousOn hG.continuousOn,
    fun z hz w hw e => hG.injOn hz hw (Subtype.ext e)⟩, fun z _ => (G z).2, ?_⟩
  rw [← image_image (fun y : {x // h j x = 0} => (y : N)) G, hGs,
    image_image]
  exact image_congr hF₁

end IsStageChain

end Canon.Chartwise
