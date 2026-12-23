/-
Coordinates at the points of a retract.
-/
import Canon.Lemmas.Manifold.AmbientFlow
import Canon.Lemmas.Manifold.ZeroSetLift

/-!
# Coordinates of a retraction

A smooth map `r` retracts an open set of a manifold onto the zeros of a submersion `q`, of which `F`
is a parametrisation. Then the place of `r p` in the parametrisation and the value `q p` are
coordinates of `p`.

## Main result

* `Manifold.exists_retractionChart`: the coordinates.
-/

open Function Module Set
open scoped Manifold ContDiff Topology

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Coordinates at a point of a retract.** -/
theorem exists_retractionChart {V : Set M} (hV : IsOpen V) {r : M → M} (hr : ContMDiffOn I I ∞ r V)
    {q : M → W} (hq : ContMDiffOn I 𝓘(ℝ, W) ∞ q V) (hqr : ∀ p ∈ V, q (r p) = 0)
    (hrq : ∀ p ∈ V, q p = 0 → r p = p) {U : Set B} (hU : IsOpen U) {F : B → M}
    (hF : ContMDiffOn 𝓘(ℝ, B) I ∞ F U) (hFV : ∀ z ∈ U, F z ∈ V ∧ q (F z) = 0) {z₀ : B}
    (hz₀ : z₀ ∈ U) (hFi : Injective (mfderiv 𝓘(ℝ, B) I F z₀))
    (hd : finrank ℝ E = finrank ℝ B + finrank ℝ W)
    (hk : ∀ x, mfderiv I 𝓘(ℝ, W) q (F z₀) x = 0 → x ∈ range (mfderiv 𝓘(ℝ, B) I F z₀)) :
    ∃ T : OpenPartialHomeomorph M (B × W), F z₀ ∈ T.source ∧ T.source ⊆ V ∧ T (F z₀) = (z₀, 0) ∧
      ContMDiffOn I 𝓘(ℝ, B × W) ∞ T T.source ∧ ContMDiffOn 𝓘(ℝ, B × W) I ∞ T.symm T.target ∧
      ∀ p ∈ T.source, (T p).1 ∈ U ∧ r p = F (T p).1 ∧ (T p).2 = q p := by
  set κ := extChartAt I (F z₀) with hκ
  have hκs : IsOpen κ.source := isOpen_extChartAt_source (F z₀)
  have hκ' : ContMDiffOn I 𝓘(ℝ, E) ∞ κ κ.source := by
    rw [hκ, extChartAt_source]
    exact contMDiffOn_extChartAt
  have h0 : F z₀ ∈ κ.source := mem_extChartAt_source (F z₀)
  have hF' (z : B) (hz : z ∈ U) : MDifferentiableAt 𝓘(ℝ, B) I F z :=
    (hF.contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp)
  -- a coordinate of the curve
  let D : B →L[ℝ] E := mfderiv 𝓘(ℝ, B) 𝓘(ℝ, E) (κ ∘ F) z₀
  have hD : Injective D := by
    obtain ⟨A, hA⟩ := isInvertible_mfderiv_extChartAt (I := I) h0
    have h1 : mfderiv 𝓘(ℝ, B) 𝓘(ℝ, E) (κ ∘ F) z₀ =
        (mfderiv I 𝓘(ℝ, E) κ (F z₀)).comp (mfderiv 𝓘(ℝ, B) I F z₀) :=
      mfderiv_comp z₀ ((hκ'.contMDiffAt (hκs.mem_nhds h0)).mdifferentiableAt (by simp)) (hF' z₀ hz₀)
    intro x y hxy
    have h2 := (DFunLike.congr_fun h1 x).symm.trans (hxy.trans (DFunLike.congr_fun h1 y))
    refine hFi (A.injective ?_)
    rw [hκ, ← hA] at h2
    exact h2
  obtain ⟨L, hL⟩ := exists_leftInverse_clm D hD
  have hU' : IsOpen (U ∩ F ⁻¹' κ.source) := hF.continuousOn.isOpen_inter_preimage hU hκs
  have hg : ContMDiffOn 𝓘(ℝ, B) 𝓘(ℝ, B) ∞ (fun z => L (κ (F z))) (U ∩ F ⁻¹' κ.source) :=
    L.contMDiff.comp_contMDiffOn
      (hκ'.comp (hF.mono inter_subset_left) inter_subset_right)
  have hgd : mfderiv 𝓘(ℝ, B) 𝓘(ℝ, B) (fun z => L (κ (F z))) z₀ = L.comp D := by
    refine (L.hasMFDerivAt.comp z₀ (MDifferentiableAt.hasMFDerivAt ?_)).mfderiv
    exact ((hκ'.contMDiffAt (hκs.mem_nhds h0)).comp z₀
      (hF.contMDiffAt (hU.mem_nhds hz₀))).mdifferentiableAt (by simp)
  obtain ⟨G, g1, g2, g3, g4, g5⟩ := exists_openPartialHomeomorph_of_bijective_mfderiv hU' hg
    ⟨hz₀, h0⟩ (by
      rw [hgd]
      exact ⟨fun x y hxy => (hL x).symm.trans (hxy.trans (hL y)), fun x => ⟨x, hL x⟩⟩)
  have hG (z : B) (hz : z ∈ G.source) : G.symm (L (κ (F z))) = z := by
    rw [← show G z = L (κ (F z)) from g3 hz, G.left_inv hz]
  -- the coordinates
  let T₀ : M → B × W := fun p => (G.symm (L (κ (r p))), q p)
  have hrF (z : B) (hz : z ∈ U) : r (F z) = F z := hrq _ (hFV z hz).1 (hFV z hz).2
  have hT₀F (z : B) (hz : z ∈ G.source) : T₀ (F z) = (z, 0) := by
    show (G.symm (L (κ (r (F z)))), q (F z)) = _
    rw [hrF z (g2 hz).1, hG z hz, (hFV z (g2 hz).1).2]
  have hV₁ : IsOpen (V ∩ r ⁻¹' κ.source) := hr.continuousOn.isOpen_inter_preimage hV hκs
  have hP : ContMDiffOn I 𝓘(ℝ, B) ∞ (fun p => L (κ (r p))) (V ∩ r ⁻¹' κ.source) :=
    L.contMDiff.comp_contMDiffOn (hκ'.comp (hr.mono inter_subset_left) inter_subset_right)
  have hV₂ := hP.continuousOn.isOpen_inter_preimage hV₁ G.open_target
  have hT₀ : ContMDiffOn I 𝓘(ℝ, B × W) ∞ T₀
      (V ∩ r ⁻¹' κ.source ∩ (fun p => L (κ (r p))) ⁻¹' G.target) :=
    (g5.comp (hP.mono inter_subset_left) inter_subset_right).prodMk_space
      (hq.mono fun p hp => hp.1.1)
  have h1 : F z₀ ∈ V ∩ r ⁻¹' κ.source ∩ (fun p => L (κ (r p))) ⁻¹' G.target := by
    refine ⟨⟨(hFV z₀ hz₀).1, ?_⟩, ?_⟩
    · rwa [mem_preimage, hrF z₀ hz₀]
    · rw [mem_preimage, hrF z₀ hz₀, ← show G z₀ = L (κ (F z₀)) from g3 g1]
      exact G.map_source g1
  have hT₀d := (hT₀.contMDiffAt (hV₂.mem_nhds h1)).mdifferentiableAt (by simp)
  have h2 : mfderiv I 𝓘(ℝ, B × W) T₀ (F z₀) ∘ mfderiv 𝓘(ℝ, B) I F z₀ =
      fun x : B => (x, (0 : W)) := by
    have h3 : T₀ ∘ F =ᶠ[𝓝 z₀] ContinuousLinearMap.inl ℝ B W :=
      Filter.eventually_of_mem (G.open_source.mem_nhds g1) hT₀F
    have h4 := mfderiv_comp z₀ hT₀d (hF' z₀ hz₀)
    rw [h3.mfderiv_eq, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h4
    exact funext fun x => (DFunLike.congr_fun h4 x).symm
  let A : E →L[ℝ] B × W := mfderiv I 𝓘(ℝ, B × W) T₀ (F z₀)
  have h3 : Injective A := by
    refine (injective_iff_map_eq_zero A).2 fun x hx => ?_
    have h4 : mfderiv I 𝓘(ℝ, W) q (F z₀) x = 0 := by
      have h5 := ((ContinuousLinearMap.snd ℝ B W).hasMFDerivAt.comp (F z₀)
        hT₀d.hasMFDerivAt).mfderiv
      refine (DFunLike.congr_fun h5 x).trans ?_
      exact congrArg (ContinuousLinearMap.snd ℝ B W) hx
    obtain ⟨y, rfl⟩ := hk x h4
    have h5 : (y, (0 : W)) = 0 := (congrFun h2 y).symm.trans hx
    have h6 : y = 0 := congrArg Prod.fst h5
    rw [h6]
    exact map_zero (mfderiv 𝓘(ℝ, B) I F z₀)
  obtain ⟨T, t1, t2, t3, t4, t5⟩ := exists_openPartialHomeomorph_of_bijective_mfderiv hV₂ hT₀ h1
    ⟨h3, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := A.toLinearMap) (by rw [hd, finrank_prod])).1 h3⟩
  -- the domain
  have hTF (z : B) (hz : z ∈ G.source) (hz' : F z ∈ T.source) : T (F z) = (z, 0) :=
    (t3 hz').trans (hT₀F z hz)
  have hsV : T.source ⊆ V := fun p hp => (t2 hp).1.1
  have hs1 : IsOpen (T.source ∩ r ⁻¹' T.source) :=
    (hr.continuousOn.mono hsV).isOpen_inter_preimage T.open_source T.open_source
  have hs2 : IsOpen (G.source ∩ F ⁻¹' T.source) :=
    (hF.continuousOn.mono fun z hz => (g2 hz).1).isOpen_inter_preimage G.open_source T.open_source
  have hs3 : IsOpen (T.source ∩ T ⁻¹' (Prod.fst ⁻¹' (G.source ∩ F ⁻¹' T.source))) :=
    T.isOpen_inter_preimage (hs2.preimage continuous_fst)
  refine ⟨T.restrOpen _ (hs1.inter hs3), ⟨t1, ⟨t1, ?_⟩, t1, ?_⟩, fun p hp => hsV hp.1, hTF z₀ g1 t1,
    t4.mono fun p hp => hp.1, t5.mono fun p hp => hp.1, fun p hp => ?_⟩
  · rwa [mem_preimage, hrF z₀ hz₀]
  · show (T (F z₀)).1 ∈ G.source ∩ F ⁻¹' T.source
    rw [hTF z₀ g1 t1]
    exact ⟨g1, t1⟩
  · obtain ⟨hp, ⟨-, h4⟩, -, h5, h6⟩ := hp
    have h7 : T p = T₀ p := t3 hp
    refine ⟨(g2 h5).1, T.injOn h4 h6 ?_, congrArg Prod.snd h7⟩
    refine (t3 h4).trans (Eq.trans ?_ (hTF _ h5 h6).symm)
    show (G.symm (L (κ (r (r p)))), q (r p)) = ((T p).1, 0)
    rw [hrq (r p) (hsV h4) (hqr p (hsV hp)), hqr p (hsV hp), h7]

end Manifold
