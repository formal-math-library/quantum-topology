import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.BetaPush
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.FingerModel
import Canon.Other.Proofs.Lemmas.Manifold.GroupIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Supported.Diffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CompactIsotopy

/-!
# The finger move of a diagram

In a chart onto the plane in which the beta curves are the line `y = 0` and the alpha curves the
line `y = 1`, free of base points, the beta line is pushed onto the graph of the model finger. The
push is an isotopy of the beta circles and gives a diagram with two more crossings.

## Main definitions

* `Canon.Floer.Heegaard.CurveSystem.FingerChart`: such a chart;
* `Canon.Floer.Heegaard.CurveSystem.FingerChart.IsFingered`: the system after the push.

## Main results

* `Canon.Floer.Heegaard.PointedHeegaardDiagram.exists_fingerMove`.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.Floer.Heegaard

open Examples (E2)

namespace CurveSystem

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {m k : ℕ}

/-- A chart for a finger: a positive chart onto the plane, without base points, in which the beta
curves are the line `y = 0` and the alpha curves the line `y = 1`. -/
structure FingerChart (H : CurveSystem S m k) (o : ManifoldOrientation (𝓡 2) S) where
  /-- The chart. -/
  chart : OpenPartialHomeomorph S E2
  isPositive : IsPositiveChart o chart
  target_eq : chart.target = univ
  base_notMem : ∀ i, H.base i ∉ chart.source
  alpha_iff : ∀ z ∈ chart.source, z ∈ H.alphaUnion ↔ chart z 1 = 1
  beta_iff : ∀ z ∈ chart.source, z ∈ H.betaUnion ↔ chart z 1 = 0

namespace FingerChart

variable {H : CurveSystem S m k} {o : ManifoldOrientation (𝓡 2) S} (c : H.FingerChart o)

theorem mem_target (v : E2) : v ∈ c.chart.target := c.target_eq ▸ mem_univ v

theorem symm_mem_source (v : E2) : c.chart.symm v ∈ c.chart.source :=
  c.chart.map_target (c.mem_target v)

theorem apply_symm (v : E2) : c.chart (c.chart.symm v) = v := c.chart.right_inv (c.mem_target v)

theorem continuous_symm : Continuous c.chart.symm := by
  rw [← continuousOn_univ, ← c.target_eq]
  exact c.chart.continuousOn_symm

theorem isOpenEmbedding_symm : Topology.IsOpenEmbedding c.chart.symm :=
  .of_continuous_injective_isOpenMap c.continuous_symm
    (fun v w h => by rw [← c.apply_symm v, h, c.apply_symm])
    fun _ hU => c.chart.isOpen_image_symm_of_subset_target hU fun v _ => c.mem_target v

/-- The system `H'` is `H` fingered in the chart: in the chart its beta curves are the graph of
the finger, and they are unchanged near all points outside the chart. -/
structure IsFingered (H' : CurveSystem S m k) : Prop where
  alpha_eq : H'.alpha = H.alpha
  base_eq : H'.base = H.base
  beta_iff : ∀ z ∈ c.chart.source, z ∈ H'.betaUnion ↔ c.chart z 1 = fingerProfile (c.chart z 0)
  eventually_beta_iff : ∀ z ∉ c.chart.source, ∀ᶠ y in 𝓝 z, ∀ i, y ∈ H'.beta i ↔ y ∈ H.beta i

variable {c} {H' : CurveSystem S m k}

theorem IsFingered.alphaUnion_eq (hf : c.IsFingered H') : H'.alphaUnion = H.alphaUnion := by
  simp only [alphaUnion, hf.alpha_eq]

theorem IsFingered.eventually_betaUnion_iff (hf : c.IsFingered H') {z : S}
    (hz : z ∉ c.chart.source) : ∀ᶠ y in 𝓝 z, y ∈ H'.betaUnion ↔ y ∈ H.betaUnion :=
  (hf.eventually_beta_iff z hz).mono fun y hy => by simp [betaUnion, hy]

theorem IsFingered.crossings_eq (hf : c.IsFingered H') :
    H'.crossings = H.crossings ∪ {c.chart.symm !₂[1, 1], c.chart.symm !₂[-1, 1]} := by
  ext z
  simp only [crossings, hf.alphaUnion_eq, mem_union, mem_inter_iff, mem_insert_iff,
    mem_singleton_iff]
  by_cases hz : z ∈ c.chart.source
  · rw [c.alpha_iff z hz, c.beta_iff z hz, hf.beta_iff z hz]
    have e : ∀ v, z = c.chart.symm v ↔ c.chart z = v := fun v =>
      ⟨fun h => h ▸ c.apply_symm v, fun h => h ▸ (c.chart.left_inv hz).symm⟩
    rw [e, e]
    constructor
    · rintro ⟨h1, h2⟩
      right
      rcases fingerProfile_eq_one_iff.1 (h2.symm.trans h1) with h | h
      · exact Or.inl (by ext i; fin_cases i <;> simp [h, h1])
      · exact Or.inr (by ext i; fin_cases i <;> simp [h, h1])
    · rintro (⟨h1, h2⟩ | h | h)
      · linarith
      · simp [h, (fingerProfile_eq_one_iff (x := 1)).2]
      · simp [h, (fingerProfile_eq_one_iff (x := -1)).2]
  · have e : ∀ v, z ≠ c.chart.symm v := fun v h => hz (h ▸ c.symm_mem_source v)
    rw [(hf.eventually_betaUnion_iff hz).self_of_nhds]
    simp [e]

theorem IsFingered.isTransverse (hf : c.IsFingered H') (ht : H.IsTransverse o) :
    H'.IsTransverse o := by
  intro p hp
  rw [hf.crossings_eq] at hp
  rcases hp with hp | hp
  · have hps : p ∉ c.chart.source := fun h => by
      linarith [(c.alpha_iff p h).1 hp.1, (c.beta_iff p h).1 hp.2]
    obtain ⟨d⟩ := ht p hp
    have hd : ∀ᶠ y in 𝓝 p, y ∈ d.chart.source := d.chart.open_source.mem_nhds d.mem_source
    refine nonempty_crossingChart d.isPositive d.mem_source d.apply_eq_zero
      (hd.mono fun y hy => by rw [hf.alphaUnion_eq]; exact d.alpha_iff y hy) ?_
    filter_upwards [hd, hf.eventually_betaUnion_iff hps] with y hy hy'
    rw [hy']
    exact d.beta_iff y hy
  · obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, s ^ 2 = 1 ∧ p = c.chart.symm !₂[s, 1] := by
      rcases hp with rfl | rfl
      · exact ⟨1, by norm_num, rfl⟩
      · exact ⟨-1, by norm_num, rfl⟩
    obtain ⟨e, he, hes, he0, hev⟩ := exists_fingerCorner hs
    have hsrc : c.chart.symm !₂[s, 1] ∈ (c.chart ≫ₕ e).source :=
      ⟨c.symm_mem_source _, show c.chart (c.chart.symm _) ∈ e.source by rwa [c.apply_symm]⟩
    have hev' : ∀ᶠ y in 𝓝 (c.chart.symm !₂[s, 1]), y ∈ (c.chart ≫ₕ e).source :=
      (c.chart ≫ₕ e).open_source.mem_nhds hsrc
    refine nonempty_crossingChart (c.isPositive.trans he) hsrc
      (show e (c.chart (c.chart.symm _)) = 0 by rwa [c.apply_symm])
      (hev'.mono fun y hy => ?_) (hev'.mono fun y hy => ?_)
    · rw [hf.alphaUnion_eq, c.alpha_iff y hy.1]
      exact (hev _ hy.2).1.symm
    · rw [hf.beta_iff y hy.1]
      exact (hev _ hy.2).2.symm

/-- The finger push extends to a family of diffeomorphisms of the surface, supported in a compact
part of the chart. -/
theorem exists_push [T2Space S] (c : H.FingerChart o) :
    ∃ (Φ : ℝ → S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S) (K : Set S), IsCompact K ∧ K ⊆ c.chart.source ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × S => Φ p.1 p.2) ∧
      (∀ z, Φ 0 z = z) ∧ (∀ t z, z ∉ K → Φ t z = z) ∧
      ∀ z ∈ c.chart.source,
        z ∈ Φ 1 '' H.betaUnion ↔ c.chart z 1 = fingerProfile (c.chart z 0) := by
  rcases isEmpty_or_nonempty S with hS | hS
  · exact isEmptyElim (c.chart.symm 0)
  obtain ⟨g, C, hC, hg, hbij, hd, hgC, hg0, hg1⟩ := exists_fingerPush
  have hψs : ContMDiff (𝓡 2) (𝓡 2) ∞ c.chart.symm := by
    rw [← contMDiffOn_univ, ← c.target_eq]
    exact contMDiffOn_symm_of_mem_maximalAtlas c.isPositive.1
  obtain ⟨Φ, hΦ, hin, hid, hout⟩ := exists_diffeomorph_extend (P := ℝ) (I := 𝓡 2) (J := 𝓡 2)
    (F := S) (M := E2) c.isOpenEmbedding_symm hψs
    (fun v => ((IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv
      (show IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ c.chart.symm v from
        ⟨{ c.chart.symm.toPartialEquiv with
            open_source := c.chart.open_target
            open_target := c.chart.open_source
            contMDiffOn_toFun := contMDiffOn_symm_of_mem_maximalAtlas c.isPositive.1
            contMDiffOn_invFun := contMDiffOn_of_mem_maximalAtlas c.isPositive.1 },
          c.mem_target v, fun _ _ => rfl⟩) (by simp))).bijective) (g := g)
    (by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact hg.contMDiff)
    hbij (fun t v => by rw [mfderiv_eq_fderiv]; exact hd t v) hC hgC
  have hsub : c.chart.symm '' C ⊆ c.chart.source := by
    rintro _ ⟨v, -, rfl⟩
    exact c.symm_mem_source v
  refine ⟨Φ, c.chart.symm '' C, hC.image c.continuous_symm, hsub, hΦ,
    hid 0 hg0, hout, fun z hz => ?_⟩
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hys : y ∈ c.chart.source := by
      by_contra h
      rw [hout 1 y fun h' => h (hsub h')] at hz
      exact h hz
    have h1 := (c.beta_iff y hys).1 hy
    rw [← c.chart.left_inv hys, hin, c.apply_symm,
      show c.chart y = !₂[c.chart y 0, 0] by ext i; fin_cases i <;> simp [h1], hg1]
    simp
  · intro h
    refine ⟨c.chart.symm !₂[c.chart z 0, 0],
      (c.beta_iff _ (c.symm_mem_source _)).2 (by simp [c.apply_symm]), ?_⟩
    rw [hin, hg1]
    conv_rhs => rw [← c.chart.left_inv hz]
    congr 1
    ext i; fin_cases i <;> simp [h]

end FingerChart

end CurveSystem

namespace PointedHeegaardDiagram

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

/-- A finger chart gives a diagram fingered in it, by an isotopy of the surface supported in
the chart. -/
theorem exists_fingerMove (H : PointedHeegaardDiagram)
    (c : H.curves.FingerChart H.orientation) :
    ∃ (d : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints)
      (H' : PointedHeegaardDiagram) (f : H.surface → H.surface),
      H.IsCurveChange d H' ∧ H.IsBetaMove H' ∧ c.IsFingered d ∧
        IsIsotopicToIdIn (𝓡 2) c.chart.source f ∧ ∀ i, d.beta i = f '' H.curves.beta i := by
  obtain ⟨Φ, K, hK, hKc, hΦ, h0, hout, hgraph⟩ := c.exists_push
  set d : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints :=
    ⟨H.curves.alpha, fun i => Φ 1 '' H.curves.beta i, H.curves.base⟩ with hd
  have hw : ∀ t i, Φ t (H.curves.base i) = H.curves.base i := fun t i =>
    hout t _ fun h => c.base_notMem i (hKc h)
  have hu : d.betaUnion = Φ 1 '' H.curves.betaUnion := by
    simp [hd, CurveSystem.betaUnion, image_iUnion]
  have hf : c.IsFingered d :=
    { alpha_eq := rfl
      base_eq := rfl
      beta_iff := fun z hz => hu ▸ hgraph z hz
      eventually_beta_iff := fun z hz => by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hz (hKc h)] with y hy i
        show y ∈ Φ 1 '' H.curves.beta i ↔ _
        conv_lhs => rw [← hout 1 y hy]
        exact (Φ 1).injective.mem_set_image }
  obtain ⟨H', hc, hm⟩ := H.exists_betaMove_of_push hΦ h0 hw hd (hf.isTransverse H.isTransverse)
  exact ⟨d, H', Φ 1, hc, hm, hf,
    ⟨Φ, hΦ, contMDiff_symm_family Φ hΦ, h0, rfl, K, hK, hKc, hout⟩, fun i => rfl⟩

end PointedHeegaardDiagram

end Canon.Floer.Heegaard

end
