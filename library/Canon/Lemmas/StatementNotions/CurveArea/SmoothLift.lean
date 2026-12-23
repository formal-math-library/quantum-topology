/-
Smooth simplices in an embedded submanifold that is a smooth retract.
-/
import Canon.Geometry.Manifold.EmbeddedSubmanifoldWithCorners
import Canon.Geometry.Manifold.SmoothSingularChains.Functorial
import Canon.Lemmas.Manifold.ImmersionCriterion
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth simplices of a submanifold

Let `i` embed `M` in `X`, and let `M` be a smooth retract of an open subset of a normed space. Near
each of its points `M` is parametrised by its tangent space, so `i` has smooth left inverses on open
sets of `X`. A partition of unity puts them together along a smooth simplex: a smooth simplex of `X`
with values in the image of `i` comes from a smooth simplex of `M`.

## Main results

* `StatementNotions.CurveArea.exists_localInverse`: the left inverses.
* `StatementNotions.CurveArea.exists_map_eq`: the simplices of `M`.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace StatementNotions.CurveArea

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {i : M → X}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {κ : M → W} {O : Set W} {ρ : W → M}

/-- A smooth retract of an open set is parametrised, near each of its points, by its tangent
space. -/
theorem exists_parametrisation (hκ : ContMDiff I 𝓘(ℝ, W) ∞ κ) (hO : IsOpen O)
    (hρ : ContMDiffOn 𝓘(ℝ, W) I ∞ ρ O) (hmem : ∀ x, κ x ∈ O) (hρκ : ∀ x, ρ (κ x) = x) (x₀ : M) :
    ∃ (V : Set F) (β : F → M), IsOpen V ∧ (0 : F) ∈ V ∧ ContMDiffOn 𝓘(ℝ, F) I ∞ β V ∧ β 0 = x₀ ∧
      (∀ u : F, mfderiv 𝓘(ℝ, F) I β 0 u = u) ∧ ∀ V' ∈ 𝓝 (0 : F), β '' V' ∈ 𝓝 x₀ := by
  let D : F →L[ℝ] W := mfderiv I 𝓘(ℝ, W) κ x₀
  let L : F → W := fun u => κ x₀ + D u
  have hL : ContDiff ℝ ∞ L := contDiff_const.add D.contDiff
  have hL0 : L 0 = κ x₀ := by simp [L]
  have hV : IsOpen (L ⁻¹' O) := hO.preimage hL.continuous
  have h0V : (0 : F) ∈ L ⁻¹' O := by
    show L 0 ∈ O
    rw [hL0]
    exact hmem x₀
  have hβ : ContMDiffOn 𝓘(ℝ, F) I ∞ (ρ ∘ L) (L ⁻¹' O) :=
    hρ.comp hL.contMDiff.contMDiffOn fun _ h => h
  have hβ0 : (ρ ∘ L) 0 = x₀ := by rw [Function.comp_apply, hL0, hρκ]
  have hρD : ∀ w, w = κ x₀ → ∀ u : F, mfderiv 𝓘(ℝ, W) I ρ w (D u) = u := by
    rintro _ rfl u
    have h1 : MDifferentiableAt 𝓘(ℝ, W) I ρ (κ x₀) :=
      (hρ.contMDiffAt (hO.mem_nhds (hmem x₀))).mdifferentiableAt (by simp)
    have h2 := mfderiv_comp x₀ h1 ((hκ x₀).mdifferentiableAt (by simp))
    have h3 : ρ ∘ κ = id := funext hρκ
    rw [h3, mfderiv_id] at h2
    exact (congrArg (fun A : F →L[ℝ] F => A u) h2).symm
  have hd : ∀ u : F, mfderiv 𝓘(ℝ, F) I (ρ ∘ L) 0 u = u := fun u => by
    have h1 : MDifferentiableAt 𝓘(ℝ, W) I ρ (L 0) :=
      (hρ.contMDiffAt (hO.mem_nhds h0V)).mdifferentiableAt (by simp)
    have h2 : HasFDerivAt L D 0 := D.hasFDerivAt.const_add _
    rw [mfderiv_comp 0 h1 h2.hasMFDerivAt.mdifferentiableAt, h2.hasMFDerivAt.mfderiv]
    exact hρD _ hL0 u
  refine ⟨L ⁻¹' O, ρ ∘ L, hV, h0V, hβ, hβ0, hd, fun V' hV' => ?_⟩
  set β := ρ ∘ L
  set φ := extChartAt I x₀
  have hβat : ContMDiffAt 𝓘(ℝ, F) I ∞ β 0 := hβ.contMDiffAt (hV.mem_nhds h0V)
  have hφβ : β 0 ∈ (chartAt H x₀).source := hβ0 ▸ mem_chart_source H x₀
  have ha : ContDiffAt ℝ ∞ (φ ∘ β) 0 :=
    contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt' hφβ).comp 0 hβat)
  have hsurj : (fderiv ℝ (φ ∘ β) 0).range = ⊤ := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp 0 (mdifferentiableAt_extChartAt hφβ)
      (hβat.mdifferentiableAt (by simp))]
    refine LinearMap.range_eq_top.2 fun v => ?_
    obtain ⟨A, hA⟩ := isInvertible_mfderiv_extChartAt (I := I) (x := x₀) (y := β 0)
      (by rwa [extChartAt_source])
    refine ⟨A.symm v, ?_⟩
    show mfderiv I 𝓘(ℝ, F) φ (β 0) (mfderiv 𝓘(ℝ, F) I β 0 (A.symm v)) = v
    rw [← hA]
    exact (congrArg A (hd _)).trans (A.apply_symm_apply v)
  have hmap := (ha.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj hsurj
  have hV'' : V' ∩ β ⁻¹' φ.source ∈ 𝓝 (0 : F) := inter_mem hV' <|
    hβat.continuousAt.preimage_mem_nhds (hβ0 ▸ extChartAt_source_mem_nhds x₀)
  have him : (φ ∘ β) '' (V' ∩ β ⁻¹' φ.source) ∈ 𝓝 (φ x₀) := by
    have h := image_mem_map (m := φ ∘ β) hV''
    rwa [hmap, Function.comp_apply, hβ0] at h
  filter_upwards [(continuousAt_extChartAt x₀).preimage_mem_nhds him,
    extChartAt_source_mem_nhds (I := I) x₀] with x hx hxs
  obtain ⟨u, hu, hux⟩ := hx
  exact ⟨u, hu.1, φ.injOn hu.2 hxs hux⟩

/-- **Local left inverses of an embedding.** Near each of its points an embedded submanifold which
is a smooth retract of an open set of a normed space has a smooth retraction. -/
theorem exists_localInverse (hi : Manifold.IsEmbeddedSubmanifold I 𝓘(ℝ, E) i)
    (hκ : ContMDiff I 𝓘(ℝ, W) ∞ κ) (hO : IsOpen O)
    (hρ : ContMDiffOn 𝓘(ℝ, W) I ∞ ρ O) (hmem : ∀ x, κ x ∈ O) (hρκ : ∀ x, ρ (κ x) = x) (x₀ : M) :
    ∃ (N : Set X) (q : X → M), IsOpen N ∧ i x₀ ∈ N ∧ ContMDiffOn 𝓘(ℝ, E) I ∞ q N ∧
      ∀ x, i x ∈ N → q (i x) = x := by
  obtain ⟨V, β, hV, h0V, hβ, hβ0, hd, himage⟩ := exists_parametrisation hκ hO hρ hmem hρκ x₀
  set ψ := chartAt E (i x₀)
  have hβat : ContMDiffAt 𝓘(ℝ, F) I ∞ β 0 := hβ.contMDiffAt (hV.mem_nhds h0V)
  have hUo : IsOpen (V ∩ (i ∘ β) ⁻¹' ψ.source) :=
    (hi.contMDiff.continuous.comp_continuousOn hβ.continuousOn).isOpen_inter_preimage hV
      ψ.open_source
  have h0U : (0 : F) ∈ V ∩ (i ∘ β) ⁻¹' ψ.source :=
    ⟨h0V, by
      show i (β 0) ∈ ψ.source
      rw [hβ0]
      exact mem_chart_source E (i x₀)⟩
  have hh : ContDiffOn ℝ ∞ (ψ ∘ i ∘ β) (V ∩ (i ∘ β) ⁻¹' ψ.source) := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (contMDiffOn_chart (I := 𝓘(ℝ, E)) (x := i x₀)).comp
      (hi.contMDiff.comp_contMDiffOn (hβ.mono inter_subset_left)) fun u hu => hu.2
  have hinj : Function.Injective (fderiv ℝ (ψ ∘ i ∘ β) 0) := by
    have h1 : MDifferentiableAt I 𝓘(ℝ, E) i (β 0) := (hi.contMDiff _).mdifferentiableAt (by simp)
    have h2 := hβat.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have h3 := mdifferentiable_chart (I := 𝓘(ℝ, E)) (i x₀)
    rw [← mfderiv_eq_fderiv, mfderiv_comp 0 (h3.mdifferentiableAt h0U.2) (h1.comp 0 h2),
      mfderiv_comp 0 h1 h2]
    refine (h3.mfderiv_injective h0U.2).comp ((hi.injective_mfderiv (β 0)).comp fun u v huv => ?_)
    exact (hd u).symm.trans (huv.trans (hd v))
  obtain ⟨q, -, L, Θ, V', hV', h0V', hV'U, hΘ, -, hΘL⟩ :=
    Manifold.exists_straightening (by simp) hUo h0U hh hinj
  let ϑ : E → F := fun e => (L.symm (Θ e)).1
  have hϑ : ContDiffOn ℝ ∞ ϑ Θ.source :=
    (contDiff_fst.comp L.symm.contDiff).comp_contDiffOn hΘ
  have hϑh : ∀ u ∈ V', ϑ ((ψ ∘ i ∘ β) u) = u := fun u hu => by
    simp only [ϑ, (hΘL u hu).2, ContinuousLinearEquiv.symm_apply_apply]
  obtain ⟨N₂, hN₂, hN₂i⟩ := hi.isEmbedding.isInducing.isOpen_iff.1
    (isOpen_interior (s := β '' V'))
  have hx₀ : x₀ ∈ interior (β '' V') :=
    mem_interior_iff_mem_nhds.2 (himage V' (hV'.mem_nhds h0V'))
  have hN₁ : IsOpen (ψ.source ∩ ψ ⁻¹' (Θ.source ∩ ϑ ⁻¹' V)) :=
    ψ.isOpen_inter_preimage (hϑ.continuousOn.isOpen_inter_preimage Θ.open_source hV)
  refine ⟨(ψ.source ∩ ψ ⁻¹' (Θ.source ∩ ϑ ⁻¹' V)) ∩ N₂, β ∘ ϑ ∘ ψ, hN₁.inter hN₂, ⟨?_, ?_⟩, ?_,
    fun x hx => ?_⟩
  · rw [← hβ0]
    exact ⟨h0U.2, (hΘL 0 h0V').1, by
      show ϑ ((ψ ∘ i ∘ β) 0) ∈ V
      rw [hϑh 0 h0V']
      exact h0V⟩
  · exact (hN₂i ▸ hx₀ : x₀ ∈ i ⁻¹' N₂)
  · exact hβ.comp ((contMDiffOn_iff_contDiffOn.2 hϑ).comp
      ((contMDiffOn_chart (I := 𝓘(ℝ, E)) (x := i x₀)).mono fun y hy => hy.1.1)
        fun y hy => hy.1.2.1) fun y hy => hy.1.2.2
  · obtain ⟨u, hu, rfl⟩ := interior_subset (hN₂i ▸ hx.2 : x ∈ interior (β '' V'))
    exact congrArg β (hϑh u hu)

/-- The simplices of a submanifold among the smooth ones. -/
theorem exists_map_eq (hi : Manifold.IsEmbeddedSubmanifold I 𝓘(ℝ, E) i)
    (hκ : ContMDiff I 𝓘(ℝ, W) ∞ κ) (hO : IsOpen O)
    (hρ : ContMDiffOn 𝓘(ℝ, W) I ∞ ρ O) (hmem : ∀ x, κ x ∈ O) (hρκ : ∀ x, ρ (κ x) = x) {k : ℕ}
    (σ : Manifold.SmoothSimplex 𝓘(ℝ, E) X k) (hσ : range σ.1 ⊆ range i) :
    ∃ s : Manifold.SmoothSimplex I M k, s.map hi.contMDiff = σ := by
  obtain ⟨U, g, hU, hsub, hg, hgσ⟩ := σ.2
  choose s hs using fun x => hσ (mem_range_self x)
  let t : (Fin (k + 1) → ℝ) → Set W := fun y =>
    {w | ∀ h : y ∈ stdSimplex ℝ (Fin (k + 1)), w = κ (s ⟨y, h⟩)}
  obtain ⟨G, hG⟩ := exists_contMDiffMap_forall_mem_convex_of_local (t := t) (n := (⊤ : ℕ∞))
    𝓘(ℝ, Fin (k + 1) → ℝ) (fun y w hw w' hw' a b _ _ hab h => by
      rw [hw h, hw' h, ← add_smul, hab, one_smul]) fun y => by
    by_cases hy : y ∈ stdSimplex ℝ (Fin (k + 1))
    · obtain ⟨N, q, hN, hyN, hq, hqi⟩ := exists_localInverse hi hκ hO hρ hmem hρκ (s ⟨y, hy⟩)
      have hgi : ∀ z (hz : z ∈ stdSimplex ℝ (Fin (k + 1))), g z = i (s ⟨z, hz⟩) := fun z hz =>
        (hgσ ⟨z, hz⟩).trans (hs ⟨z, hz⟩).symm
      refine ⟨U ∩ g ⁻¹' N, (hg.continuousOn.isOpen_inter_preimage hU hN).mem_nhds
        ⟨hsub hy, by rwa [mem_preimage, hgi y hy]⟩, κ ∘ q ∘ g, hκ.comp_contMDiffOn
          (hq.comp (hg.mono inter_subset_left) fun z hz => hz.2), fun z hz h => ?_⟩
      rw [Function.comp_apply, Function.comp_apply, hgi z h, hqi _ (hgi z h ▸ hz.2)]
    · exact ⟨_, (isClosed_stdSimplex ℝ (Fin (k + 1))).isOpen_compl.mem_nhds hy, 0,
        contMDiffOn_const, fun z hz h => (hz h).elim⟩
  refine ⟨⟨s, G ⁻¹' O, ρ ∘ G, hO.preimage G.contMDiff.continuous, fun y hy => ?_,
    hρ.comp G.contMDiff.contMDiffOn fun _ h => h, fun y => ?_⟩, Subtype.ext (funext hs)⟩
  · rw [mem_preimage, hG y hy]
    exact hmem _
  · exact (congrArg ρ (hG y.1 y.2)).trans (hρκ _)

end StatementNotions.CurveArea
