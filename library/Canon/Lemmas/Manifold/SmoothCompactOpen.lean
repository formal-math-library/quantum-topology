import Canon.AlgebraicTopology.FactorizationHomology.Basic
import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno

/-!
# Composition in the smooth compact-open topology

* `SmoothMfld.tendsto_taylorComp`: the Taylor series of a composite depends continuously on the
  two series.
* `SmoothMfld.continuous_comp_of_contMDiff`: composition of smooth maps is continuous for the
  weak `C^∞` topology.
* `SmoothMfld.continuous_eval`: evaluation at a point is continuous.
* `OrientedMfld.points`: the underlying sets and maps.
* `OrientedMfld.continuous_comp`: composition of orientation-preserving embeddings is continuous.
-/
open CategoryTheory Filter Topology Manifold
open scoped ContDiff

namespace SmoothMfld

section TaylorComp

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The Taylor series of a composite, as a function of the two series, is continuous in each
order. -/
theorem tendsto_taylorComp {α : Type*} {l : Filter α} {q : α → FormalMultilinearSeries ℝ F G}
    {p : α → FormalMultilinearSeries ℝ E F} {q₀ : FormalMultilinearSeries ℝ F G}
    {p₀ : FormalMultilinearSeries ℝ E F} {k : ℕ}
    (hq : ∀ j ≤ k, Tendsto (fun a => q a j) l (𝓝 (q₀ j)))
    (hp : ∀ j ≤ k, Tendsto (fun a => p a j) l (𝓝 (p₀ j))) :
    Tendsto (fun a => (q a).taylorComp (p a) k) l (𝓝 (q₀.taylorComp p₀ k)) := by
  simp only [FormalMultilinearSeries.taylorComp]
  refine tendsto_finsetSum _ fun c _ => ?_
  have hB := (c.compAlongOrderedFinpartitionL ℝ E F G).continuous_uncurry_of_multilinear
  exact (hB.tendsto (q₀ c.length, fun i => p₀ (c.partSize i))).comp
    ((hq _ c.length_le).prodMk_nhds (tendsto_pi_nhds.2 fun i => hp _ (c.partSize_le i)))

end TaylorComp

variable {n : ℕ}

/-- A smooth map read in two charts is smooth where it is defined. -/
theorem contDiffAt_chart_comp {M N : SmoothMfld n} {f : M.carrier → N.carrier}
    (hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ f) {e : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin n))}
    {e' : OpenPartialHomeomorph N.carrier (EuclideanSpace ℝ (Fin n))} (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M.carrier)
    (he' : e' ∈ atlas (EuclideanSpace ℝ (Fin n)) N.carrier) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ e.target)
    (hfz : f (e.symm z) ∈ e'.source) : ContDiffAt ℝ ∞ (e' ∘ f ∘ e.symm) z := by
  rw [← contMDiffAt_iff_contDiffAt]
  have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ e.symm z :=
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).contMDiffAt
      (e.open_target.mem_nhds hz)
  have h2 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ e' (f (e.symm z)) :=
    (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he')).contMDiffAt
      (e'.open_source.mem_nhds hfz)
  exact h2.comp z ((hf _).comp z h1)

variable {M N P : SmoothMfld n} {T : Type*} [TopologicalSpace T]

/-- For families of smooth maps that are continuous in the smooth compact-open topology, the
derivatives in charts of the composites are jointly continuous. -/
theorem tendsto_iteratedFDeriv_chart_comp {F : T → M.carrier → N.carrier}
    {G : T → N.carrier → P.carrier} (hF : Continuous[_, smoothCompactOpen M N] F)
    (hG : Continuous[_, smoothCompactOpen N P] G)
    (hFs : ∀ a, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (F a))
    (hGs : ∀ a, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (G a))
    {e : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin n))} {e'' : OpenPartialHomeomorph P.carrier (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M.carrier) (he'' : e'' ∈ atlas (EuclideanSpace ℝ (Fin n)) P.carrier) {a₀ : T}
    {z₀ : EuclideanSpace ℝ (Fin n)} (hz₀ : z₀ ∈ e.target) (hgf : G a₀ (F a₀ (e.symm z₀)) ∈ e''.source) (k : ℕ) :
    (∀ᶠ q : T × EuclideanSpace ℝ (Fin n) in 𝓝 (a₀, z₀), G q.1 (F q.1 (e.symm q.2)) ∈ e''.source) ∧
      Tendsto (fun q : T × EuclideanSpace ℝ (Fin n) => iteratedFDeriv ℝ k (e'' ∘ (G q.1 ∘ F q.1) ∘ e.symm) q.2)
        (𝓝 (a₀, z₀)) (𝓝 (iteratedFDeriv ℝ k (e'' ∘ (G a₀ ∘ F a₀) ∘ e.symm) z₀)) := by
  have hkle : ∀ j : ℕ, (j : WithTop ℕ∞) ≤ ∞ := fun j => mod_cast le_top
  have hfst : Tendsto Prod.fst (𝓝 (a₀, z₀)) (𝓝 a₀) := continuousAt_fst
  have hsnd : Tendsto Prod.snd (𝓝 (a₀, z₀)) (𝓝 z₀) := continuousAt_snd
  let e' := chartAt (EuclideanSpace ℝ (Fin n)) (F a₀ (e.symm z₀))
  have he' : e' ∈ atlas (EuclideanSpace ℝ (Fin n)) N.carrier := chart_mem_atlas _ _
  have hfx : F a₀ (e.symm z₀) ∈ e'.source := mem_chart_source _ _
  have hw₀ : e' (F a₀ (e.symm z₀)) ∈ e'.target := e'.map_source hfx
  have hw₀' : e'.symm (e' (F a₀ (e.symm z₀))) = F a₀ (e.symm z₀) := e'.left_inv hfx
  have hU : IsOpen (e'.target ∩ e'.symm ⁻¹' (G a₀ ⁻¹' e''.source)) :=
    e'.isOpen_inter_preimage_symm (e''.open_source.preimage (hGs a₀).continuous)
  obtain ⟨σ, hσ, hσU⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hU.mem_nhds ⟨hw₀, by rw [Set.mem_preimage, Set.mem_preimage, hw₀']; exact hgf⟩)
  have hLt : Metric.closedBall (e' (F a₀ (e.symm z₀))) σ ⊆ e'.target := fun w hw => (hσU hw).1
  let L : Set N.carrier := e'.symm '' Metric.closedBall (e' (F a₀ (e.symm z₀))) σ
  have hL : IsCompact L :=
    (isCompact_closedBall _ σ).image_of_continuousOn (e'.continuousOn_symm.mono hLt)
  have hLs : L ⊆ e'.source := by rintro _ ⟨w, hw, rfl⟩; exact e'.map_target (hLt hw)
  have hgL : Set.MapsTo (G a₀) L e''.source := by rintro _ ⟨w, hw, rfl⟩; exact (hσU hw).2
  have hV : IsOpen (e.target ∩ e.symm ⁻¹' (F a₀ ⁻¹'
      (e'.source ∩ e' ⁻¹' Metric.ball (e' (F a₀ (e.symm z₀))) σ))) :=
    e.isOpen_inter_preimage_symm
      ((e'.isOpen_inter_preimage Metric.isOpen_ball).preimage (hFs a₀).continuous)
  obtain ⟨ρ, hρ, hρV⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hV.mem_nhds ⟨hz₀, hfx, Metric.mem_ball_self hσ⟩)
  have hCt : Metric.closedBall z₀ ρ ⊆ e.target := fun z hz => (hρV hz).1
  let C : Set M.carrier := e.symm '' Metric.closedBall z₀ ρ
  have hC : IsCompact C :=
    (isCompact_closedBall _ ρ).image_of_continuousOn (e.continuousOn_symm.mono hCt)
  have hCs : C ⊆ e.source := by rintro _ ⟨z, hz, rfl⟩; exact e.map_target (hCt hz)
  have hfC : Set.MapsTo (F a₀) C e'.source := by rintro _ ⟨z, hz, rfl⟩; exact (hρV hz).2.1
  have hFδ : ∀ δ > 0, ∀ᶠ a in 𝓝 a₀, Set.MapsTo (F a) C e'.source ∧ ∀ y ∈ C, ∀ j ≤ k,
      ‖iteratedFDeriv ℝ j (e' ∘ F a ∘ e.symm) (e y) -
        iteratedFDeriv ℝ j (e' ∘ F a₀ ∘ e.symm) (e y)‖ < δ := fun δ hδ =>
    (continuous_def.1 hF _ (TopologicalSpace.isOpen_generateFrom_of_mem
      ⟨F a₀, e, e', C, k, δ, hFs a₀, he, he', hC, hCs, hfC, hδ, rfl⟩)).mem_nhds
      ⟨hfC, fun y _ j _ => by simpa using hδ⟩
  have hGδ : ∀ δ > 0, ∀ᶠ a in 𝓝 a₀, Set.MapsTo (G a) L e''.source ∧ ∀ y ∈ L, ∀ j ≤ k,
      ‖iteratedFDeriv ℝ j (e'' ∘ G a ∘ e'.symm) (e' y) -
        iteratedFDeriv ℝ j (e'' ∘ G a₀ ∘ e'.symm) (e' y)‖ < δ := fun δ hδ =>
    (continuous_def.1 hG _ (TopologicalSpace.isOpen_generateFrom_of_mem
      ⟨G a₀, e', e'', L, k, δ, hGs a₀, he', he'', hL, hLs, hgL, hδ, rfl⟩)).mem_nhds
      ⟨hgL, fun y _ j _ => by simpa using hδ⟩
  have hball : ∀ᶠ q : T × EuclideanSpace ℝ (Fin n) in 𝓝 (a₀, z₀), q.2 ∈ Metric.ball z₀ ρ :=
    hsnd.eventually (Metric.ball_mem_nhds _ hρ)
  have hFt : ∀ j ≤ k, Tendsto (fun q : T × EuclideanSpace ℝ (Fin n) => iteratedFDeriv ℝ j (e' ∘ F q.1 ∘ e.symm) q.2)
      (𝓝 (a₀, z₀)) (𝓝 (iteratedFDeriv ℝ j (e' ∘ F a₀ ∘ e.symm) z₀)) := by
    intro j hj
    have h1 : Tendsto (fun q : T × EuclideanSpace ℝ (Fin n) => iteratedFDeriv ℝ j (e' ∘ F a₀ ∘ e.symm) q.2)
        (𝓝 (a₀, z₀)) (𝓝 (iteratedFDeriv ℝ j (e' ∘ F a₀ ∘ e.symm) z₀)) :=
      ((contDiffAt_chart_comp (hFs a₀) he he' hz₀ hfx).continuousAt_iteratedFDeriv
        (hkle j)).tendsto.comp hsnd
    have h2 : Tendsto (fun q : T × EuclideanSpace ℝ (Fin n) => iteratedFDeriv ℝ j (e' ∘ F q.1 ∘ e.symm) q.2 -
        iteratedFDeriv ℝ j (e' ∘ F a₀ ∘ e.symm) q.2) (𝓝 (a₀, z₀)) (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun δ hδ => ?_
      filter_upwards [hfst.eventually (hFδ δ hδ), hball] with q hq hqb
      have hz : q.2 ∈ Metric.closedBall z₀ ρ := Metric.ball_subset_closedBall hqb
      have h := hq.2 (e.symm q.2) ⟨q.2, hz, rfl⟩ j hj
      rwa [e.right_inv (hCt hz), ← dist_zero_right] at h
    simpa using h2.add h1
  have hval : Tendsto (fun q : T × EuclideanSpace ℝ (Fin n) => e' (F q.1 (e.symm q.2))) (𝓝 (a₀, z₀))
      (𝓝 (e' (F a₀ (e.symm z₀)))) := by
    have h := ((continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))).continuous.tendsto _).comp
      (hFt 0 (Nat.zero_le _))
    simpa [Function.comp_def, iteratedFDeriv_zero_eq_comp] using h
  have hwb : ∀ᶠ q : T × EuclideanSpace ℝ (Fin n) in 𝓝 (a₀, z₀),
      e' (F q.1 (e.symm q.2)) ∈ Metric.ball (e' (F a₀ (e.symm z₀))) σ :=
    hval.eventually (Metric.ball_mem_nhds _ hσ)
  have hGt : ∀ j ≤ k, Tendsto (fun q : T × EuclideanSpace ℝ (Fin n) =>
      iteratedFDeriv ℝ j (e'' ∘ G q.1 ∘ e'.symm) (e' (F q.1 (e.symm q.2))))
      (𝓝 (a₀, z₀)) (𝓝 (iteratedFDeriv ℝ j (e'' ∘ G a₀ ∘ e'.symm) (e' (F a₀ (e.symm z₀))))) := by
    intro j hj
    have h1 : Tendsto (fun q : T × EuclideanSpace ℝ (Fin n) =>
        iteratedFDeriv ℝ j (e'' ∘ G a₀ ∘ e'.symm) (e' (F q.1 (e.symm q.2)))) (𝓝 (a₀, z₀))
        (𝓝 (iteratedFDeriv ℝ j (e'' ∘ G a₀ ∘ e'.symm) (e' (F a₀ (e.symm z₀))))) :=
      ((contDiffAt_chart_comp (hGs a₀) he' he'' hw₀
        (by rw [hw₀']; exact hgf)).continuousAt_iteratedFDeriv (hkle j)).tendsto.comp hval
    have h2 : Tendsto (fun q : T × EuclideanSpace ℝ (Fin n) =>
        iteratedFDeriv ℝ j (e'' ∘ G q.1 ∘ e'.symm) (e' (F q.1 (e.symm q.2))) -
          iteratedFDeriv ℝ j (e'' ∘ G a₀ ∘ e'.symm) (e' (F q.1 (e.symm q.2))))
        (𝓝 (a₀, z₀)) (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun δ hδ => ?_
      filter_upwards [hfst.eventually (hGδ δ hδ), hwb] with q hq hqb
      have hw : e' (F q.1 (e.symm q.2)) ∈ Metric.closedBall (e' (F a₀ (e.symm z₀))) σ :=
        Metric.ball_subset_closedBall hqb
      have h := hq.2 (e'.symm (e' (F q.1 (e.symm q.2)))) ⟨_, hw, rfl⟩ j hj
      rwa [e'.right_inv (hLt hw), ← dist_zero_right] at h
    simpa using h2.add h1
  have hgood : ∀ᶠ q : T × EuclideanSpace ℝ (Fin n) in 𝓝 (a₀, z₀), G q.1 (F q.1 (e.symm q.2)) ∈ e''.source ∧
      iteratedFDeriv ℝ k (e'' ∘ (G q.1 ∘ F q.1) ∘ e.symm) q.2 =
        (ftaylorSeries ℝ (e'' ∘ G q.1 ∘ e'.symm) (e' (F q.1 (e.symm q.2)))).taylorComp
          (ftaylorSeries ℝ (e' ∘ F q.1 ∘ e.symm) q.2) k := by
    filter_upwards [hfst.eventually (hFδ 1 one_pos), hfst.eventually (hGδ 1 one_pos), hball,
      hwb] with q hqF hqG hqb hqw
    have hz : q.2 ∈ Metric.closedBall z₀ ρ := Metric.ball_subset_closedBall hqb
    have hsrc : F q.1 (e.symm q.2) ∈ e'.source := hqF.1 ⟨q.2, hz, rfl⟩
    have hw : e' (F q.1 (e.symm q.2)) ∈ Metric.closedBall (e' (F a₀ (e.symm z₀))) σ :=
      Metric.ball_subset_closedBall hqw
    have hinv : e'.symm (e' (F q.1 (e.symm q.2))) = F q.1 (e.symm q.2) := e'.left_inv hsrc
    have hL' : F q.1 (e.symm q.2) ∈ L := ⟨_, hw, hinv⟩
    have hG'' : G q.1 (F q.1 (e.symm q.2)) ∈ e''.source := hqG.1 hL'
    refine ⟨hG'', ?_⟩
    have heq : e'' ∘ (G q.1 ∘ F q.1) ∘ e.symm =ᶠ[𝓝 q.2]
        (e'' ∘ G q.1 ∘ e'.symm) ∘ (e' ∘ F q.1 ∘ e.symm) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hqb] with z hz'
      have hs : F q.1 (e.symm z) ∈ e'.source :=
        hqF.1 ⟨z, Metric.ball_subset_closedBall hz', rfl⟩
      simp only [Function.comp_apply, e'.left_inv hs]
    rw [(heq.iteratedFDeriv ℝ k).eq_of_nhds]
    exact iteratedFDeriv_comp (g := e'' ∘ G q.1 ∘ e'.symm) (f := e' ∘ F q.1 ∘ e.symm) (x := q.2)
      (contDiffAt_chart_comp (hGs q.1) he' he'' (e'.map_source hsrc)
        (show G q.1 (e'.symm (e' (F q.1 (e.symm q.2)))) ∈ e''.source by rw [hinv]; exact hG''))
      (contDiffAt_chart_comp (hFs q.1) he he' (hCt hz) hsrc) (hkle k)
  refine ⟨hgood.mono fun q hq => hq.1, ?_⟩
  rw [(hgood.self_of_nhds).2]
  exact (tendsto_taylorComp hGt hFt).congr' (hgood.mono fun q hq => hq.2.symm)

/-- Composition of smooth maps is continuous for the smooth compact-open topology. -/
theorem continuous_comp_of_contMDiff {F : T → M.carrier → N.carrier}
    {G : T → N.carrier → P.carrier} (hF : Continuous[_, smoothCompactOpen M N] F)
    (hG : Continuous[_, smoothCompactOpen N P] G)
    (hFs : ∀ a, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (F a))
    (hGs : ∀ a, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (G a)) :
    Continuous[_, smoothCompactOpen M P] fun a => G a ∘ F a := by
  have hkle : ∀ j : ℕ, (j : WithTop ℕ∞) ≤ ∞ := fun j => mod_cast le_top
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨h, e, e'', K, r, ε, hh, he, he'', hK, hKe, hhK, hε, rfl⟩
  refine isOpen_iff_mem_nhds.2 fun a₀ ha₀ => ?_
  let Q : T → M.carrier → Prop := fun a y => y ∈ K →
    G a (F a y) ∈ e''.source ∧ ∀ k ≤ r,
      ‖iteratedFDeriv ℝ k (e'' ∘ (G a ∘ F a) ∘ e.symm) (e y) -
        iteratedFDeriv ℝ k (e'' ∘ h ∘ e.symm) (e y)‖ < ε
  have key : ∀ x ∈ K, ∀ᶠ q : T × M.carrier in 𝓝 (a₀, x), Q q.1 q.2 := by
    intro x hx
    have hxs : x ∈ e.source := hKe hx
    have hz : e x ∈ e.target := e.map_source hxs
    have hlx : e.symm (e x) = x := e.left_inv hxs
    have hgf : G a₀ (F a₀ (e.symm (e x))) ∈ e''.source := by rw [hlx]; exact ha₀.1 hx
    have hsnd : Tendsto Prod.snd (𝓝 (a₀, x)) (𝓝 x) := continuousAt_snd
    have hmap : Tendsto (fun q : T × M.carrier => (q.1, e q.2)) (𝓝 (a₀, x)) (𝓝 (a₀, e x)) :=
      continuousAt_fst.prodMk_nhds ((e.continuousAt hxs).comp hsnd)
    have hsrc : ∀ᶠ q : T × M.carrier in 𝓝 (a₀, x), q.2 ∈ e.source :=
      hsnd.eventually (e.open_source.mem_nhds hxs)
    have hk : ∀ k ∈ {k : ℕ | k ≤ r}, ∀ᶠ q : T × M.carrier in 𝓝 (a₀, x),
        ‖iteratedFDeriv ℝ k (e'' ∘ (G q.1 ∘ F q.1) ∘ e.symm) (e q.2) -
          iteratedFDeriv ℝ k (e'' ∘ h ∘ e.symm) (e q.2)‖ < ε := by
      intro k hkr
      have h1 := (tendsto_iteratedFDeriv_chart_comp hF hG hFs hGs he he'' hz hgf k).2.comp hmap
      have hhx : ContDiffAt ℝ ∞ (e'' ∘ h ∘ e.symm) (e x) :=
        contDiffAt_chart_comp hh he he'' hz (by rw [hlx]; exact hhK hx)
      have h2 := (hhx.continuousAt_iteratedFDeriv (hkle k)).tendsto.comp
        ((e.continuousAt hxs).comp hsnd)
      exact (h1.sub h2).norm.eventually (eventually_lt_nhds (ha₀.2 x hx k hkr))
    have hall := (Filter.eventually_all_finite (Set.finite_le_nat r)).2 hk
    have hlands := hmap.eventually
      (tendsto_iteratedFDeriv_chart_comp hF hG hFs hGs he he'' hz hgf 0).1
    filter_upwards [hall, hlands, hsrc] with q hq hql hqs _
    refine ⟨?_, fun k hkr => hq k hkr⟩
    rwa [e.left_inv hqs] at hql
  filter_upwards [hK.eventually_forall_of_forall_eventually key] with a ha
  exact ⟨fun y hy => (ha y hy hy).1, fun y hy k hk => (ha y hy hy).2 k hk⟩

/-- Evaluation at a point is continuous for the smooth compact-open topology. -/
theorem continuous_eval (x : M.carrier) :
    Continuous[smoothCompactOpen M N, _] fun g : M.carrier → N.carrier => g x := by
  refine continuous_def.2 fun W hW => ?_
  let _ : TopologicalSpace (M.carrier → N.carrier) := smoothCompactOpen M N
  refine isOpen_iff_mem_nhds.2 fun g hg => ?_
  let c := chartAt (EuclideanSpace ℝ (Fin n)) x
  let d := chartAt (EuclideanSpace ℝ (Fin n)) (g x)
  have hd : g x ∈ d.source := mem_chart_source _ _
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (d.isOpen_inter_preimage_symm hW) (d (g x))
    ⟨d.map_source hd, by rw [Set.mem_preimage, d.left_inv hd]; exact hg⟩
  have hx : c.symm (c x) = x := c.left_inv (mem_chart_source _ _)
  have hval : ∀ f : M.carrier → N.carrier,
      ‖iteratedFDeriv ℝ 0 (d ∘ f ∘ c.symm) (c x) -
        iteratedFDeriv ℝ 0 (d ∘ (fun _ => g x) ∘ c.symm) (c x)‖ = ‖d (f x) - d (g x)‖ := by
    intro f
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp]
    simp only [Function.comp_apply, hx]
    rw [← map_sub, LinearIsometryEquiv.norm_map]
  have hS : IsOpen {f : M.carrier → N.carrier | Set.MapsTo f {x} d.source ∧
      ∀ y ∈ ({x} : Set M.carrier), ∀ k ≤ 0,
        ‖iteratedFDeriv ℝ k (d ∘ f ∘ c.symm) (c y) -
          iteratedFDeriv ℝ k (d ∘ (fun _ => g x) ∘ c.symm) (c y)‖ < ε} :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨fun _ => g x, c, d, {x}, 0, ε, contMDiff_const,
      chart_mem_atlas _ _, chart_mem_atlas _ _, isCompact_singleton,
      Set.singleton_subset_iff.2 (mem_chart_source _ _), fun _ _ => hd, hε, rfl⟩
  refine mem_of_superset
    (hS.mem_nhds ⟨fun y hy => by rw [Set.mem_singleton_iff.1 hy]; exact hd, ?_⟩) fun f hf => ?_
  · rintro y rfl k hk
    obtain rfl := Nat.le_zero.1 hk
    rw [hval, sub_self, norm_zero]
    exact hε
  · have h := (hball (mem_ball_iff_norm.2 ((hval f).symm.trans_lt (hf.2 x rfl 0 le_rfl)))).2
    rw [Set.mem_preimage, d.left_inv (hf.1 (Set.mem_singleton x))] at h
    exact h

end SmoothMfld

namespace OrientedMfld

variable {n : ℕ}

/-- Composition of orientation-preserving embeddings is continuous. -/
theorem continuous_comp (X Y Z : OrientedMfld n) :
    Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2 := by
  have hXY : Continuous[_, SmoothMfld.smoothCompactOpen X.toSmoothMfld Y.toSmoothMfld]
      fun p : (X ⟶ Y) × (Y ⟶ Z) => ⇑p.1.1 :=
    (continuous_induced_rng (f := fun f : X ⟶ Y => ⇑f.1) (g := Prod.fst)).1 continuous_fst
  have hYZ : Continuous[_, SmoothMfld.smoothCompactOpen Y.toSmoothMfld Z.toSmoothMfld]
      fun p : (X ⟶ Y) × (Y ⟶ Z) => ⇑p.2.1 :=
    (continuous_induced_rng (f := fun f : Y ⟶ Z => ⇑f.1) (g := Prod.snd)).1 continuous_snd
  exact continuous_induced_rng.2 (SmoothMfld.continuous_comp_of_contMDiff
    (F := fun p : (X ⟶ Y) × (Y ⟶ Z) => ⇑p.1.1) (G := fun p => ⇑p.2.1) hXY hYZ
    (fun p => p.1.1.2.2.contMDiff) (fun p => p.2.1.2.2.contMDiff))

/-- The underlying sets and maps of oriented manifolds and their embeddings. -/
def points (n : ℕ) : OrientedMfld n ⥤ Type :=
  toSmooth n ⋙ CategoryTheory.forget (SmoothMfld n)

end OrientedMfld
