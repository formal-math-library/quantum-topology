/-
A chain over the 3-sphere is moved to one with radial simplices.
-/
import Canon.Lemmas.Links5.ChainIntersection.Straighten
import Canon.Lemmas.SingularHomology.SubdivisionCarried
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Moving chains to radial simplices

Let `p : X → S` be a local homeomorphism of a Hausdorff space to the unit sphere of a normed space
`V`.  A chain of `X` is subdivided until every simplex lies over a ball of `V` in which the radial
projection has a lift.  Then the images of its vertices can be moved freely in these balls, and the
radial simplices on the new vertices form a chain which differs from the first one by a boundary
near the chain and a chain near its boundary.

## Main definition

* `Links5.ChainIntersection.IsRadialChart`: the balls with a lift.

## Main results

* `Links5.ChainIntersection.exists_isRadialChart`: the balls exist.
* `Links5.ChainIntersection.exists_radialMove`: the move.
-/

open CategoryTheory Simplicial Opposite Set AlgebraicTopology SingularSubdivision Metric
  RadialStraightening
open scoped Topology

noncomputable section

namespace Links5.ChainIntersection

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type} [TopologicalSpace X]
  {n : ℕ}

/-- The map `q` embeds `W` and the radial projection of the ball has a lift in `W`. -/
structure IsRadialChart (q : X → V) (W : Set X) (u : V) (r : ℝ) : Prop where
  isEmbedding : Topology.IsEmbedding fun x : W => q x
  lift : ∀ v ∈ ball u r, v ≠ 0 ∧ radial v ∈ q '' W

/-- **Radial charts.**  A local homeomorphism to the sphere has radial charts in every open set. -/
theorem exists_isRadialChart {p : X → sphere (0 : V) 1} (hp : IsLocalHomeomorph p) {O : Set X}
    (hO : IsOpen O) {x : X} (hx : x ∈ O) :
    ∃ W ⊆ O, IsOpen W ∧ x ∈ W ∧ ∃ r, 0 < r ∧ IsRadialChart (fun y => (p y : V)) W (p x) r := by
  obtain ⟨U, hU, hUp⟩ := isLocalHomeomorph_iff_isOpenEmbedding_restrict.1 hp x
  obtain ⟨U', hU'U, hU', hxU'⟩ := mem_nhds_iff.1 hU
  have hW : IsOpen (U' ∩ O) := hU'.inter hO
  have himage : IsOpen (p '' (U' ∩ O)) := hp.isOpenMap _ hW
  obtain ⟨T, hT, hTp⟩ := isOpen_induced_iff.1 himage
  have hmem : ∀ v : V, v ≠ 0 → radial v ∈ T → radial v ∈ (fun y => (p y : V)) '' (U' ∩ O) := by
    intro v hv hvT
    have hs : radial v ∈ sphere (0 : V) 1 := by simp [radial, norm_smul, hv]
    obtain ⟨y, hy, hyv⟩ : (⟨radial v, hs⟩ : sphere (0 : V) 1) ∈ p '' (U' ∩ O) := by
      rw [← hTp]
      exact hvT
    exact ⟨y, hy, congrArg Subtype.val hyv⟩
  have hpx : ‖(p x : V)‖ = 1 := norm_eq_of_mem_sphere _
  have hpx0 : (p x : V) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hpx
    exact zero_ne_one hpx
  have hcont : ContinuousAt (radial : V → V) (p x) :=
    (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.2 hpx0)).smul continuousAt_id
  have hxT : radial (p x : V) ∈ T := by
    rw [radial_of_norm_one hpx]
    exact (hTp.ge ⟨x, ⟨hxU', hx⟩, rfl⟩ :)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
    (isOpen_ne.mem_nhds hpx0) (hcont.preimage_mem_nhds (hT.mem_nhds hxT)))
  refine ⟨U' ∩ O, inter_subset_right, hW, ⟨hxU', hx⟩, r, hr, ?_, fun v hv =>
    ⟨(hball hv).1, hmem v (hball hv).1 (hball hv).2⟩⟩
  exact Topology.IsEmbedding.subtypeVal.comp (hUp.isEmbedding.comp
    (Topology.IsEmbedding.inclusion (inter_subset_left.trans hU'U)))

/-- In a radial chart simplices can be straightened. -/
theorem IsRadialChart.exists_isStraightening {q : X → V} {W : Set X} {u : V} {r : ℝ}
    (hW : IsRadialChart q W u r) (hn : ∀ x, ‖q x‖ = 1) {f : V → V} {τ : C(Splx n, X)}
    (hτ : ∀ x, τ x ∈ W ∧ q (τ x) ∈ ball u r)
    (hf : ∀ i, f (q (τ (stdSimplex.vertex i))) ∈ ball u r) :
    ∃ H, IsStraightening q f τ H ∧ ∀ z, H z ∈ W := by
  let τ' : C(Splx n, W) := ⟨fun x => ⟨τ x, (hτ x).1⟩, by fun_prop⟩
  let ι : C(W, V) := ⟨fun x => q x, hW.isEmbedding.continuous⟩
  obtain ⟨H, hH0, hH⟩ := RadialStraightening.exists_isStraightening (f := f) (ι := ι)
    (Homeomorph.refl W).isCoveringMap hW.isEmbedding (fun x => hn x) (τ := τ') (convex_ball u r)
    (fun v hv => ⟨(hW.lift v hv).1, by
      obtain ⟨y, hy, hyv⟩ := (hW.lift v hv).2
      exact ⟨⟨y, hy⟩, hyv⟩⟩) (fun x => (hτ x).2) hf
  exact ⟨(⟨Subtype.val, continuous_subtype_val⟩ : C(W, X)).comp H,
    ⟨fun x => congrArg Subtype.val (hH0 x), hH⟩, fun z => (H z).2⟩

/-- A simplex of the boundary is a face. -/
theorem exists_face_eq {z : singularChain X (n + 1)} {ρ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌}
    (hρ : ρ ∈ (singularChainBoundary X (n + 1) z).support) :
    ∃ σ ∈ z.support, ∃ i, (TopCat.toSSet.obj (TopCat.of X)).δ i σ = ρ := by
  have h : singularChainBoundary X (n + 1) z ∈ Finsupp.supported ℤ ℤ
      {ρ | ∃ σ ∈ z.support, ∃ i, (TopCat.toSSet.obj (TopCat.of X)).δ i σ = ρ} := by
    conv in singularChainBoundary X (n + 1) z => rw [← z.sum_single]
    rw [Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun σ hσ => ?_
    rw [singularChainBoundary_single_succ]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Finsupp.single_mem_supported ℤ _ ⟨σ, hσ, i, rfl⟩)
  exact h hρ

/-- **The move.**  A chain carried by `C` with boundary carried by `K` has a subdivision with balls
in which the vertices can be moved: the radial chain on the new vertices differs from the first
chain by a boundary near `C` and a chain near `K`. -/
theorem exists_radialMove [T2Space X] {p : X → sphere (0 : V) 1} (hp : IsLocalHomeomorph p)
    {C A K O : Set X} (hC : IsClosed C) (hA : IsOpen A) (hCA : C ⊆ A) (hK : IsClosed K)
    (hO : IsOpen O) (hKO : K ⊆ O) {z : singularChain X (n + 1)}
    (hz : z ∈ singularChainsIn X C (n + 1))
    (hz' : singularChainBoundary X (n + 1) z ∈ singularChainsIn X K n) :
    ∃ (z' : singularChain X (n + 1)) (ctr : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌ → V)
      (rad : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌ → ℝ),
      (∀ σ ∈ z'.support, (∀ v ∈ ball (ctr σ) (rad σ), v ≠ 0) ∧
        ∀ x, (p (SingularSimplex.toMap σ x) : V) ∈ ball (ctr σ) (rad σ)) ∧
      ∀ f : V → V, (∀ σ ∈ z'.support, ∀ i,
          f (p (SingularSimplex.toMap σ (stdSimplex.vertex i))) ∈ ball (ctr σ) (rad σ)) →
        (∀ σ ∈ z'.support,
          ∃ H, IsStraightening (fun x => (p x : V)) f (SingularSimplex.toMap σ) H) ∧
        ∃ u ∈ singularChainsIn X A (n + 2), ∃ v ∈ singularChainsIn X O (n + 1),
          singularChainBoundary X (n + 2) u =
            straightChain (fun x => (p x : V)) f (n + 1) z' - z - v := by
  classical
  set q : X → V := fun x => (p x : V)
  -- the cover by radial charts near the carriers
  let 𝒰 : Set (Set X) := {U | ∃ W u r, IsRadialChart q W u r ∧ (W ⊆ A ∨ Disjoint W C) ∧
    (W ⊆ O ∨ Disjoint W K) ∧ U = W ∩ q ⁻¹' ball u r}
  have hq : Continuous q := continuous_subtype_val.comp hp.continuous
  have h𝒰 : ⋃ U ∈ 𝒰, interior U = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨N, hN, hxN, hNA⟩ : ∃ N, IsOpen N ∧ x ∈ N ∧ (N ⊆ A ∨ Disjoint N C) := by
      by_cases h : x ∈ A
      · exact ⟨A, hA, h, Or.inl subset_rfl⟩
      · exact ⟨Cᶜ, hC.isOpen_compl, fun h' => h (hCA h'), Or.inr disjoint_compl_left⟩
    obtain ⟨M, hM, hxM, hMO⟩ : ∃ M, IsOpen M ∧ x ∈ M ∧ (M ⊆ O ∨ Disjoint M K) := by
      by_cases h : x ∈ O
      · exact ⟨O, hO, h, Or.inl subset_rfl⟩
      · exact ⟨Kᶜ, hK.isOpen_compl, fun h' => h (hKO h'), Or.inr disjoint_compl_left⟩
    obtain ⟨W, hW, hWo, hxW, r, hr, hc⟩ := exists_isRadialChart hp (hN.inter hM) ⟨hxN, hxM⟩
    have hWN := hW.trans inter_subset_left
    have hWM := hW.trans inter_subset_right
    refine mem_iUnion₂.2 ⟨W ∩ q ⁻¹' ball (q x) r, ⟨W, q x, r, hc,
      hNA.imp hWN.trans fun h => h.mono_left hWN, hMO.imp hWM.trans fun h => h.mono_left hWM, rfl⟩,
      ?_⟩
    rw [(hWo.inter (isOpen_ball.preimage hq)).interior_eq]
    exact ⟨hxW, mem_ball_self hr⟩
  -- the subdivided chain
  let D := fun k => singHop (X := TopCat.of X) 𝒰 k
  let b : singularChain X (n + 1) := singularChainBoundary X (n + 2) (D (n + 1) z)
  let v : singularChain X (n + 1) := D n (singularChainBoundary X (n + 1) z)
  have hD : D (n + 1) z ∈ singularChainsIn X C (n + 2) := singHop_mem_singularChainsIn 𝒰 hz
  have hv : v ∈ singularChainsIn X K (n + 1) := singHop_mem_singularChainsIn 𝒰 hz'
  have hvC : v ∈ singularChainsIn X C (n + 1) := singHop_mem_singularChainsIn 𝒰
    (singularChainBoundary_mem_singularChainsIn (n := n + 1) hz)
  have hbC : b ∈ singularChainsIn X C (n + 1) :=
    singularChainBoundary_mem_singularChainsIn (n := n + 2) hD
  have hzC : z - b - v ∈ singularChainsIn X C (n + 1) :=
    Submodule.sub_mem _ (Submodule.sub_mem _ hz hbC) hvC
  have hzK : singularChainBoundary X (n + 1) (z - b - v) ∈ singularChainsIn X K n := by
    have hb : singularChainBoundary X (n + 1) b = 0 :=
      singularChainBoundary_singularChainBoundary_succ (n + 1) _
    rw [map_sub, map_sub, hb, sub_zero]
    exact Submodule.sub_mem _ hz' (singularChainBoundary_mem_singularChainsIn (n := n + 1) hv)
  have hsmall : ∀ σ ∈ (z - b - v).support, ∃ U ∈ 𝒰, ∀ t, SingularSimplex.toMap σ t ∈ U :=
    fun σ hσ => exists_mem_of_mem_support_sub_singHop h𝒰 rfl rfl hσ
  have hsmall' : ∀ σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌, ∃ (W : Set X) (u : V) (r : ℝ),
      σ ∈ (z - b - v).support → IsRadialChart q W u r ∧ (W ⊆ A ∨ Disjoint W C) ∧
        (W ⊆ O ∨ Disjoint W K) ∧ ∀ t, SingularSimplex.toMap σ t ∈ W ∩ q ⁻¹' ball u r := by
    intro σ
    by_cases hσ : σ ∈ (z - b - v).support
    · obtain ⟨_, ⟨W, u, r, h1, h2, h3, rfl⟩, h4⟩ := hsmall σ hσ
      exact ⟨W, u, r, fun _ => ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨∅, 0, 0, fun h => absurd h hσ⟩
  choose W ctr rad hW using hsmall'
  refine ⟨z - b - v, ctr, rad, fun σ hσ => ⟨fun w hw => ((hW σ hσ).1.lift w hw).1,
    fun x => ((hW σ hσ).2.2.2 x).2⟩, fun f hf => ?_⟩
  have hst : ∀ σ ∈ (z - b - v).support,
      ∃ H, IsStraightening q f (SingularSimplex.toMap σ) H ∧ ∀ z, H z ∈ W σ := fun σ hσ =>
    (hW σ hσ).1.exists_isStraightening (fun x => norm_eq_of_mem_sphere _) (hW σ hσ).2.2.2 (hf σ hσ)
  have hqi : IsLocallyInjective q := fun x => by
    obtain ⟨U, hU, hxU, h⟩ := hp.isLocallyInjective x
    exact ⟨U, hU, hxU, fun a ha b hb hab => h ha hb (Subtype.ext hab)⟩
  have hW' : ∀ σ ∈ (z - b - v).support, ∀ y,
      straightenHomotopy q f (SingularSimplex.toMap σ) y ∈ W σ := fun σ hσ y => by
    obtain ⟨H, hH, hHW⟩ := hst σ hσ
    rw [isStraightening_unique hqi (isStraightening_straightenHomotopy ⟨H, hH⟩) hH]
    exact hHW y
  have hst' := fun σ hσ => (hst σ hσ).imp fun _ h => h.1
  refine ⟨hst', track q f (n + 1) (z - b - v) - D (n + 1) z, ?_,
    track q f n (singularChainBoundary X (n + 1) (z - b - v)) - v, ?_, ?_⟩
  · refine Submodule.sub_mem _ (track_mem fun σ hσ y => ?_) (singularChainsIn_mono hCA _ hD)
    have hmeet : ¬ Disjoint (W σ) C := fun h => h.le_bot
      ⟨((hW σ hσ).2.2.2 (stdSimplex.vertex 0)).1, (mem_singularChainsIn_iff _).1 hzC σ hσ _⟩
    exact ((hW σ hσ).2.1.resolve_right hmeet) (hW' σ hσ y)
  · refine Submodule.sub_mem _ (track_mem fun ρ hρ y => ?_) (singularChainsIn_mono hKO _ hv)
    have hρK := (mem_singularChainsIn_iff _).1 hzK ρ hρ (stdSimplex.vertex 0)
    obtain ⟨σ, hσ, i, rfl⟩ := exists_face_eq hρ
    rw [toMap_δ] at hρK ⊢
    rw [straightenHomotopy_comp_face hqi (hst' σ hσ)]
    have hmeet : ¬ Disjoint (W σ) K := fun h => h.le_bot ⟨((hW σ hσ).2.2.2 _).1, hρK⟩
    exact ((hW σ hσ).2.2.1.resolve_right hmeet) (hW' σ hσ _)
  · rw [map_sub, singularChainBoundary_track hqi hst']
    show _ - b = _
    abel

end Links5.ChainIntersection
