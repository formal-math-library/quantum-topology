/-
The framing vectors of a framed function on an embedded manifold.
-/
import Canon.Lemmas.Published5.CoordinateChange
import Canon.Lemmas.Published5.IsolatedCritical
import Canon.Published5.BordFramedFunction

/-!
# The points with framing vectors

The critical points of a framed function are isolated.  So over a discrete space, for example over a
point, the framings of every family of framed functions are compatible.

## Main results

* `Published5.FramedFunctionOn.eventually_frame_eq_zero`: the points with framing vectors are
  isolated.
* `Published5.hasCompatibleFrames_of_discreteTopology`: families over discrete spaces.
* `Published5.hasCompatibleFrames_of_isRegularPoint`: families of functions without critical points.
-/

open Set Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Published5

/-- Near a point of the manifold no other point has a framing vector. -/
theorem FramedFunctionOn.eventually_frame_eq_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {m : ℕ} {S : Set V} (F : FramedFunctionOn m S) (b : S) :
    ∀ᶠ u : V in 𝓝 ↑b, u ≠ b → ∀ h i, F.frame ⟨u, h⟩ i = 0 := by
  obtain ⟨φ, G, hφ, h0, hS, hG, -⟩ := F.exists_framedFunction b
  rw [← h0] at hS ⊢
  obtain ⟨W, hW, hWs⟩ := (hφ.isEmbedding.nhds_eq_comap 0 ▸ eventually_nhdsWithin_iff.1
    (G.isGeneralizedMorse.eventually_fderiv_ne_zero 0) :
      {x | x ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin m))) → fderiv ℝ G.toFun x ≠ 0} ∈
        comap φ (𝓝 (φ 0)))
  filter_upwards [eventually_eventually_nhds.2 hS, hW] with u hu huW hne huS i
  obtain ⟨x, rfl⟩ := hu.self_of_nhds.1 huS
  have hx : fderiv ℝ G.toFun x ≠ 0 := hWs huW fun h => hne (congrArg φ h)
  obtain ⟨φ', G', hφ', h0, hS', hG', hF⟩ := F.exists_framedFunction ⟨φ x, huS⟩
  obtain ⟨Φ, hs, rfl, hΦ⟩ := exists_partialDiffeomorph_of_isSmoothEmbedding hφ hφ' h0 (by
    filter_upwards [hu, hS'] with v hv hv' h using hv.1 (hv'.2 h))
  have h1 : G'.toFun =ᶠ[𝓝 0] G.toFun ∘ Φ := by
    have h2 : Tendsto φ' (𝓝 0) (𝓝 (φ (Φ 0))) := by
      rw [← show φ' 0 = φ (Φ 0) from h0]
      exact hφ'.contMDiff.continuous.continuousAt
    filter_upwards [hΦ, h2.eventually hS'] with y hy hy'
    have h : φ' y ∈ S := hy'.2 (mem_range_self y)
    rw [← hG' y h]
    simp only [hy, Function.comp_apply] at h ⊢
    exact hG _ h
  rw [congrFun hF i, G'.framingVector_eq_zero fun h => (h ?_).elim]
  · exact map_zero _
  · rw [isRegularPoint_iff_of_partialDiffeomorph hs h1, isRegularPoint_iff_fderiv_ne_zero
      (G.toFun.contMDiff.contDiff.differentiable (by simp) _)]
    exact hx

/-- At a birth-death point of a function there is a positive cubic direction. -/
theorem exists_isCubicDirection {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ} {j : ℕ}
    (h : IsBirthDeathPoint (𝓡 m) f 0 j) : ∃ w, IsCubicDirection f j w := by
  obtain ⟨n, e, ψ, hs, h0, hj, hf⟩ := h
  obtain ⟨w, hw⟩ := (bijective_fderiv_partialDiffeomorph hs).2 (e (Fin.last n))
  exact ⟨w, n, e, ψ, hs, h0, hj, hf, hw⟩

/-- Over a discrete parameter space the framings of all families of framed functions are
compatible. -/
theorem hasCompatibleFrames_of_discreteTopology {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {m : ℕ} {T : Type*} [TopologicalSpace T]
    [DiscreteTopology T] {S : T → Set V} (F : ∀ t, FramedFunctionOn m (S t)) :
    HasCompatibleFrames F := by
  have hev : ∀ q : {p : T × V // p.2 ∈ S p.1},
      ∀ᶠ p in 𝓝 q, p ≠ q → ∀ i, framingField F i p = 0 := by
    rintro ⟨⟨t, b⟩, hb⟩
    have h : ∀ᶠ p in 𝓝 (t, b), p ≠ (t, b) →
        ∀ (h : p.2 ∈ S p.1) i, (F p.1).frame ⟨p.2, h⟩ i = 0 := by
      rw [nhds_prod_eq, nhds_discrete, Filter.pure_prod, eventually_map]
      filter_upwards [(F t).eventually_frame_eq_zero ⟨b, hb⟩] with u hu hne
      exact hu fun h => hne (Prod.ext rfl h)
    filter_upwards [continuous_subtype_val.continuousAt.eventually h] with p hp hne
    exact hp (fun h => hne (Subtype.ext h)) p.2
  refine ⟨fun i q hq => ?_, fun t b => ?_⟩
  · refine (tendsto_const_nhds (x := framingField F i q)).congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hev q), self_mem_nhdsWithin] with p hp hne
    by_cases h : p = q
    · rw [h]
    · exact (hne (hp h i)).elim
  · obtain ⟨φ, G, h⟩ := (F t).exists_framedFunction b
    refine ⟨φ, G, h, fun j hj => ?_⟩
    obtain ⟨w, hw⟩ := exists_isCubicDirection hj
    refine ⟨w, fun _ => 1, hw, fun _ => one_pos, ?_⟩
    have h0 : (F t).frame b j = 0 := by
      rw [congrFun h.2.2.2.2 j, G.framingVector_eq_zero fun _ h1 => hj.morseIndex_le.not_gt h1]
      exact map_zero _
    have hbot : 𝓝[{p | framingField F j p ≠ 0}] ⟨(t, b), b.2⟩ = ⊥ := by
      refine empty_mem_iff_bot.1 ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hev ⟨(t, b), b.2⟩),
        self_mem_nhdsWithin] with p hp hne
      by_cases h : p = ⟨(t, b), b.2⟩
      · exact hne (by rw [h]; exact h0)
      · exact hne (hp h j)
    rw [hbot]
    exact tendsto_bot

/-- The framings of functions without critical points are compatible, since they are zero. -/
theorem hasCompatibleFrames_of_isRegularPoint {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {m : ℕ} {T : Type*} [TopologicalSpace T] {S : T → Set V}
    {F : ∀ t, FramedFunctionOn m (S t)}
    (hF : ∀ t, (F t).IsOfClass {G | IsRegularPoint (𝓡 m) 𝓘(ℝ) G.toFun 0}) :
    HasCompatibleFrames F := by
  refine ⟨fun i p hp => (hp ?_).elim, fun t b => ?_⟩
  · obtain ⟨φ, G, hG, h⟩ := hF p.1.1 ⟨p.1.2, p.2⟩
    exact (congrFun h.2.2.2.2 i).trans
      ((congrArg _ (G.framingVector_eq_zero fun h' => (h' hG).elim)).trans (map_zero _))
  · obtain ⟨φ, G, hG, h⟩ := hF t b
    refine ⟨φ, G, h, fun j hj => (?_ : False).elim⟩
    exact (isRegularPoint_iff_fderiv_ne_zero
      (G.toFun.contMDiff.contDiff.differentiable (by simp) _)).1 hG
        (fderiv_eq_zero_of_isBirthDeathPoint hj)

end Published5
