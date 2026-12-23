import Canon.Other.Proofs.HigherCategory.Bordism.PBord
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Convex.StdSimplex

/-!
# The projection of a family of bordisms to times and parameters

Where the vertical tangent spaces of a family of bordisms surject onto the times, the projection
to times and parameters is locally open on the family. As a consequence a property which is open
and closed on such a family holds somewhere over every parameter of a simplex as soon as it holds
over one.

## Main results

* `Canon.Bordism.IsFibrewiseSubmanifold.image_timeParam_mem_nhds` and its case
  `Canon.Bordism.IsBordismFamily.image_timeParam_mem_nhds`: local openness.
* `Canon.Bordism.IsFibrewiseSubmanifold.image_snd_mem_nhds`: local openness over the parameters.
* `Canon.Bordism.IsBordismFamily.exists_pos_over`: a function without zeros that is positive
  somewhere over one parameter is positive somewhere over every parameter.
-/

open Set Filter
open scoped Topology ContDiff NNReal

namespace Canon.Bordism

variable {n l : ℕ}

section Chart

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace P] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A map smooth along fibres whose derivative at a point is surjective maps neighbourhoods of the
point in `E × P` onto neighbourhoods of its value and parameter in `F × P`. -/
theorem IsSmoothAlongFibres.image_mem_nhds {f : E × P → F} {U : Set (E × P)} (hU : IsOpen U)
    (h : IsSmoothAlongFibres f U) {q : E × P} (hq : q ∈ U)
    (hsurj : (fderiv ℝ (fun e ↦ f (e, q.2)) q.1).range = ⊤) {W : Set (E × P)}
    (hW : W ∈ 𝓝 q) : (fun x : E × P ↦ (f x, x.2)) '' W ∈ 𝓝 (f q, q.2) := by
  set D := fun x : E × P ↦ fderiv ℝ (fun e ↦ f (e, x.2)) x.1
  have hD : ContinuousOn D U := by
    have h₁ := h.2 1
    refine ((continuousMultilinearCurryFin1 ℝ E F).continuous.comp_continuousOn h₁).congr
      fun x _ ↦ ?_
    ext v
    simp [D, iteratedFDeriv_one_apply]
  obtain ⟨g, hg⟩ := (D q).exists_nonlinearRightInverse_of_surjective hsurj
  set c : ℝ≥0 := g.nnnorm⁻¹ / 2
  have hc : (0 : ℝ≥0) < c := by positivity
  have hball : ∀ᶠ x in 𝓝 q, x ∈ U ∧ x ∈ W ∧ ‖D x - D q‖ ≤ c := by
    refine ((hU.eventually_mem hq).and ((Filter.eventually_mem_set.2 hW).and ?_))
    filter_upwards [(hD.continuousAt (hU.mem_nhds hq)).eventually
      (Metric.closedBall_mem_nhds (D q) (NNReal.coe_pos.2 hc))] with x hx
    simpa [dist_eq_norm] using hx
  rw [nhds_prod_eq] at hball
  obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.1 hball
  obtain ⟨ε, hε, hεA⟩ := Metric.mem_nhds_iff.1 hA
  have hlim : Tendsto (fun x : F × P ↦ x.1 - f (q.1, x.2)) (𝓝 (f q, q.2)) (𝓝 0) := by
    have hf' : ContinuousOn f U := by
      have h₀ := h.2 0
      refine ((continuousMultilinearCurryFin0 ℝ E F).continuous.comp_continuousOn h₀).congr
        fun x _ ↦ ?_
      simp [iteratedFDeriv_zero_apply]
    have : ContinuousAt (fun x : F × P ↦ f (q.1, x.2)) (f q, q.2) :=
      ContinuousAt.comp (x := (f q, q.2)) (hf'.continuousAt (hU.mem_nhds hq))
        (continuous_const.prodMk continuous_snd).continuousAt
    simpa [ContinuousAt, Pi.sub_def] using (continuousAt_fst.sub this).tendsto
  have hr : (0 : ℝ) < ((g.nnnorm : ℝ)⁻¹ - c) * (ε / 2) := by
    have : (0 : ℝ) < (g.nnnorm : ℝ)⁻¹ := by positivity
    simp only [c, NNReal.coe_div, NNReal.coe_inv, NNReal.coe_ofNat]
    have : (g.nnnorm : ℝ)⁻¹ - (g.nnnorm : ℝ)⁻¹ / 2 = (g.nnnorm : ℝ)⁻¹ / 2 := by ring
    rw [this]; positivity
  filter_upwards [hlim.eventually (Metric.closedBall_mem_nhds 0 hr),
    continuousAt_snd.eventually hB] with x hx hxB
  have happ : ApproximatesLinearOn (fun e ↦ f (e, x.2)) (D q)
      (Metric.closedBall q.1 (ε / 2)) c := by
    intro e he e' he'
    have hmem : ∀ e ∈ Metric.closedBall q.1 (ε / 2), (e, x.2) ∈ U ∧ ‖D (e, x.2) - D q‖ ≤ c :=
      fun e he ↦
        let h' := hAB (hεA (Metric.closedBall_subset_ball (half_lt_self hε) he)) hxB
        ⟨h'.1, h'.2.2⟩
    have hd : ∀ z ∈ Metric.closedBall q.1 (ε / 2),
        DifferentiableAt ℝ (fun e ↦ f (e, x.2)) z := fun z hz ↦
      (h.1 (z, x.2) (hmem z hz).1).differentiableAt (by norm_num)
    have hb : ∀ z ∈ Metric.closedBall q.1 (ε / 2),
        ‖fderiv ℝ (fun e ↦ f (e, x.2)) z - D q‖ ≤ (c : ℝ) := fun z hz ↦ (hmem z hz).2
    exact Convex.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := fun e ↦ f (e, x.2))
      (φ := D q) hd hb (convex_closedBall _ _) he' he
  obtain ⟨e, he, hex⟩ := happ.surjOn_closedBall_of_nonlinearRightInverse g
    (half_pos hε).le Subset.rfl (show x.1 ∈ Metric.closedBall (f (q.1, x.2)) _ by
      simpa [dist_eq_norm] using hx)
  exact ⟨(e, x.2), (hAB (hεA (Metric.closedBall_subset_ball (half_lt_self hε) he)) hxB).2.1,
    Prod.ext hex rfl⟩

end Chart

/-- Where the vertical tangent space of a fibrewise submanifold of any dimension surjects onto
the values of a linear map of the times, its projection to these values and the parameters maps
neighbourhoods onto neighbourhoods. -/
theorem IsFibrewiseSubmanifold.image_comp_timeParam_mem_nhds {D N : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] (τ : (Fin n → ℝ) →L[ℝ] G)
    {M : Set (Point n l)} (hfam : IsFibrewiseSubmanifold D (inclPoint N ⁻¹' M))
    (hN : ∀ p ∈ M, ∀ j, N ≤ j → p.1.1 j = 0) {p : Point n l} (hp : p ∈ M)
    (hsurj : ∀ w : G, ∃ v ∈ verticalTangent M p, τ v.2 = w) {W : Set (Point n l)}
    (hW : W ∈ 𝓝 p) :
    (fun x : Point n l ↦ (τ x.1.2, x.2)) '' (W ∩ M) ∈ 𝓝 (τ p.1.2, p.2) := by
  obtain ⟨q, rfl⟩ := exists_inclPoint (hN p hp)
  obtain ⟨Φ, L, hqΦ, -, hsnd, hs, hs', hmem⟩ := hfam q hp
  let r : Ambient n →L[ℝ] (Fin N → ℝ) × (Fin n → ℝ) :=
    (ContinuousLinearMap.pi fun j : Fin N ↦ (ContinuousLinearMap.proj (j : ℕ)).comp
      (ContinuousLinearMap.fst ℝ (ℕ → ℝ) (Fin n → ℝ))).prod
        (ContinuousLinearMap.snd ℝ (ℕ → ℝ) (Fin n → ℝ))
  let s := q.2
  let φ := fun e ↦ (Φ (e, s)).1
  let ψ := fun e ↦ (Φ.symm (e, s)).1
  have hΦq : Φ q = (φ q.1, s) := Prod.ext rfl (hsnd q hqΦ)
  have hl : φ q.1 ∈ L := (hmem q hqΦ).1 hp
  have htgt : (φ q.1, s) ∈ Φ.target := hΦq ▸ Φ.map_source hqΦ
  have hψq : ψ (φ q.1) = q.1 := by simp [ψ, ← hΦq, Φ.left_inv hqΦ]
  have hdφ : DifferentiableAt ℝ φ q.1 := (hs.1 q hqΦ).differentiableAt (by simp)
  have hdψ : DifferentiableAt ℝ ψ (φ q.1) := (hs'.1 _ htgt).differentiableAt (by simp)
  set A := fderiv ℝ φ q.1
  set B := fderiv ℝ ψ (φ q.1)
  let T : Set ((Fin N → ℝ) × (Fin n → ℝ)) := {e | (e, s) ∈ Φ.source ∧ inclPoint N (e, s) ∈ M}
  have hqT : q.1 ∈ T := ⟨hqΦ, hp⟩
  have hfix : ∀ e ∈ T, ψ (φ e) = e := fun e he ↦ by
    have h₂ : Φ (e, s) = (φ e, s) := Prod.ext rfl (hsnd _ he.1)
    simp [ψ, ← h₂, Φ.left_inv he.1]
  -- tangent vectors of the member come from `L`
  have hkey : ∀ v ∈ tangentConeAt ℝ (fibre M s) (inclPoint N q).1, r v ∈ L.map B.toLinearMap := by
    intro v hv
    obtain ⟨α, F, hF, c, d, hd₀, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt hv
    have hr : r v ∈ tangentConeAt ℝ T q.1 := by
      refine mem_tangentConeAt_of_seq F c (fun a ↦ r (d a)) ?_ ?_ ?_
      · simpa [Function.comp_def] using (r.continuous.tendsto 0).comp hd₀
      · have hsrc : ∀ᶠ a in F, (q.1 + r (d a), s) ∈ Φ.source := by
          have : Tendsto (fun a ↦ (q.1 + r (d a), s)) F (𝓝 q) := by
            have h₀ : Tendsto (fun a ↦ r (d a)) F (𝓝 0) := by
              simpa [Function.comp_def] using (r.continuous.tendsto 0).comp hd₀
            simpa using (tendsto_const_nhds.add h₀).prodMk_nhds (tendsto_const_nhds (x := s))
          exact this.eventually (Φ.open_source.mem_nhds hqΦ)
        filter_upwards [hds, hsrc] with a ha ha'
        refine ⟨ha', ?_⟩
        have ha'' : ((inclPoint N q).1 + d a, s) ∈ M := ha
        convert ha'' using 1
        refine Prod.ext (Prod.ext (funext fun j ↦ ?_) ?_) rfl
        · by_cases hj : j < N
          · simp [inclPoint, r, hj]
          · have h0 := hN _ ha'' j (not_lt.1 hj)
            simp [inclPoint, hj] at h0 ⊢
            exact h0.symm
        · simp [inclPoint, r]
      · simpa [Function.comp_def] using (r.continuous.tendsto v).comp hcd
    have hA : A (r v) ∈ (L : Set _) := by
      have h₁ := hdφ.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone (s := T) hr
      have hsub : φ '' T ⊆ L := by
        rintro _ ⟨e, he, rfl⟩
        exact (hmem (e, s) he.1).1 he.2
      obtain ⟨β, G, hG, c', d', -, hds', hcd'⟩ :=
        exists_fun_of_mem_tangentConeAt (tangentConeAt_mono hsub h₁)
      refine L.closed_of_finiteDimensional.mem_of_tendsto hcd' (hds'.mono fun a ha ↦
        L.smul_mem _ ?_)
      simpa using L.sub_mem ha hl
    refine ⟨A (r v), hA, ?_⟩
    have h₂ : HasFDerivWithinAt id (B.comp A) T q.1 := by
      refine ((hdψ.hasFDerivAt.comp q.1 hdφ.hasFDerivAt).hasFDerivWithinAt).congr
        (fun e he ↦ (hfix e he).symm) ?_
      exact (hfix _ hqT).symm
    exact h₂.unique_on (hasFDerivWithinAt_id _ _) hr
  have hrange : ∀ w : G, ∃ x : L, τ (B x).2 = w := fun w ↦ by
    obtain ⟨v, hv, hvw⟩ := hsurj w
    have : r v ∈ L.map B.toLinearMap :=
      (Submodule.span_le (p := (L.map B.toLinearMap).comap r.toLinearMap)).2 hkey hv
    obtain ⟨x, hx, hxv⟩ := this
    exact ⟨⟨x, hx⟩, by rw [← hvw]; exact congrArg (fun e ↦ τ e.2) hxv⟩
  -- the projection in the coordinates of `L`
  let U : Set (L × TopologicalSimplex l) :=
    {x | ((x.1 : (Fin N → ℝ) × (Fin n → ℝ)), x.2) ∈ Φ.target}
  let f : L × TopologicalSimplex l → G := fun x ↦
    τ (Φ.symm ((x.1 : (Fin N → ℝ) × (Fin n → ℝ)), x.2)).1.2
  have hf : IsSmoothAlongFibres f U :=
    (hs'.comp_left (τ.comp (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin n → ℝ)))).comp_right
      Φ.open_target L.subtypeL
  have hUo : IsOpen U := Φ.open_target.preimage (by fun_prop)
  have hderiv : (fderiv ℝ (fun e : L ↦ f (e, s)) ⟨φ q.1, hl⟩).range = ⊤ := by
    have hd : HasFDerivAt (fun e : L ↦ f (e, s))
        (((τ.comp (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin n → ℝ))).comp B).comp L.subtypeL)
        ⟨φ q.1, hl⟩ :=
      ((τ.comp (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin n → ℝ))).hasFDerivAt.comp
        (L.subtypeL ⟨φ q.1, hl⟩) hdψ.hasFDerivAt).comp _ L.subtypeL.hasFDerivAt
    rw [hd.fderiv]
    exact LinearMap.range_eq_top.2 hrange
  let e : L × TopologicalSimplex l → Point n l := fun x ↦
    inclPoint N (Φ.symm ((x.1 : (Fin N → ℝ) × (Fin n → ℝ)), x.2))
  let x₀ : L × TopologicalSimplex l := (⟨φ q.1, hl⟩, s)
  have he₀ : e x₀ = inclPoint N q := congrArg (inclPoint N)
    (by rw [← Φ.left_inv hqΦ, hΦq])
  have hec : ContinuousAt e x₀ :=
    (continuous_inclPoint N).continuousAt.comp (ContinuousAt.comp (x := x₀)
      (g := Φ.symm) (Φ.symm.continuousAt htgt)
      (Continuous.continuousAt (by fun_prop :
        Continuous fun x : L × TopologicalSimplex l ↦ ((x.1 : (Fin N → ℝ) × (Fin n → ℝ)), x.2))))
  have hW' : e ⁻¹' W ∩ U ∈ 𝓝 x₀ :=
    inter_mem (hec.preimage_mem_nhds (he₀ ▸ hW)) (hUo.mem_nhds htgt)
  have hsymm : ∀ x ∈ U, (Φ.symm ((x.1 : (Fin N → ℝ) × (Fin n → ℝ)), x.2)).2 = x.2 := fun x hx ↦ by
    rw [← hsnd _ (Φ.map_target hx), Φ.right_inv hx]
  have himg := hf.image_mem_nhds hUo (q := x₀) htgt hderiv hW'
  have hx₀ : (f x₀, x₀.2) = (τ (inclPoint N q).1.2, (inclPoint N q).2) := by
    rw [← he₀]
    exact Prod.ext rfl (hsymm x₀ htgt).symm
  rw [hx₀] at himg
  refine mem_of_superset himg ?_
  rintro _ ⟨x, ⟨hxW, hxU⟩, rfl⟩
  refine ⟨e x, ⟨hxW, (hmem _ (Φ.map_target hxU)).2 ?_⟩, Prod.ext rfl (hsymm x hxU)⟩
  rw [Φ.right_inv hxU]
  exact x.1.2

/-- Where the vertical tangent space of a fibrewise submanifold of any dimension surjects onto
the times, its projection to times and parameters maps neighbourhoods onto neighbourhoods. -/
theorem IsFibrewiseSubmanifold.image_timeParam_mem_nhds {D N : ℕ} {M : Set (Point n l)}
    (hfam : IsFibrewiseSubmanifold D (inclPoint N ⁻¹' M))
    (hN : ∀ p ∈ M, ∀ j, N ≤ j → p.1.1 j = 0) {p : Point n l} (hp : p ∈ M)
    (hsurj : ∀ w : Fin n → ℝ, ∃ v ∈ verticalTangent M p, v.2 = w) {W : Set (Point n l)}
    (hW : W ∈ 𝓝 p) : timeParam '' (W ∩ M) ∈ 𝓝 (timeParam p) :=
  hfam.image_comp_timeParam_mem_nhds (ContinuousLinearMap.id ℝ _) hN hp hsurj hW

/-- Where the vertical tangent space of a family of bordisms surjects onto the times, the
projection of the family to times and parameters maps neighbourhoods onto neighbourhoods. -/
theorem IsBordismFamily.image_timeParam_mem_nhds {k : Fin n → ℕ} {I : IntervalGrid k l}
    {M : Set (Point n l)} (hM : IsBordismFamily I M) {p : Point n l} (hp : p ∈ M)
    (hsurj : ∀ w : Fin n → ℝ, ∃ v ∈ verticalTangent M p, v.2 = w) {W : Set (Point n l)}
    (hW : W ∈ 𝓝 p) : timeParam '' (W ∩ M) ∈ 𝓝 (timeParam p) :=
  let ⟨_, hN, hfam⟩ := hM.exists_chart
  hfam.image_timeParam_mem_nhds hN hp hsurj hW

/-- Near each of its points a fibrewise submanifold lies over all nearby parameters. -/
theorem IsFibrewiseSubmanifold.image_snd_mem_nhds {D N : ℕ} {M : Set (Point n l)}
    (hfam : IsFibrewiseSubmanifold D (inclPoint N ⁻¹' M))
    (hN : ∀ p ∈ M, ∀ j, N ≤ j → p.1.1 j = 0) {p : Point n l} (hp : p ∈ M)
    {W : Set (Point n l)} (hW : W ∈ 𝓝 p) : Prod.snd '' (W ∩ M) ∈ 𝓝 p.2 := by
  obtain ⟨q, rfl⟩ := exists_inclPoint (hN p hp)
  obtain ⟨Φ, L, hqΦ, -, hsnd, -, -, hmem⟩ := hfam q hp
  have hΦq : Φ q = ((Φ q).1, q.2) := Prod.ext rfl (hsnd q hqΦ)
  have htgt : ((Φ q).1, q.2) ∈ Φ.target := hΦq ▸ Φ.map_source hqΦ
  have hline : ContinuousAt (fun s ↦ ((Φ q).1, s)) q.2 := (Continuous.prodMk_right _).continuousAt
  have he : ContinuousAt (fun s ↦ inclPoint N (Φ.symm ((Φ q).1, s))) q.2 :=
    (continuous_inclPoint N).continuousAt.comp
      (ContinuousAt.comp (x := q.2) (Φ.symm.continuousAt htgt) hline)
  have he₀ : inclPoint N (Φ.symm ((Φ q).1, q.2)) = inclPoint N q := by
    rw [← hΦq, Φ.left_inv hqΦ]
  filter_upwards [he.eventually_mem (show W ∈ 𝓝 (inclPoint N (Φ.symm ((Φ q).1, q.2))) by rwa [he₀]),
    hline.eventually_mem (Φ.open_target.mem_nhds htgt)] with s hsW hsT
  refine ⟨_, ⟨hsW, (hmem _ (Φ.map_target hsT)).2 ?_⟩, ?_⟩
  · rw [Φ.right_inv hsT]
    exact (hmem q hqΦ).1 hp
  · show (Φ.symm ((Φ q).1, s)).2 = s
    rw [← hsnd _ (Φ.map_target hsT), Φ.right_inv hsT]

/-- On a family of bordisms whose vertical tangent spaces surject onto the times, a continuous
function without zeros which is positive somewhere over one parameter at a time `c`, continuous
in the parameter and inside the box, is positive somewhere over every parameter at that time. -/
theorem IsBordismFamily.exists_pos_over {k : Fin n → ℕ} {I : IntervalGrid k l}
    {M : Set (Point n l)} (hM : IsBordismFamily I M)
    (hsurj : ∀ p ∈ M, ∀ w : Fin n → ℝ, ∃ v ∈ verticalTangent M p, v.2 = w)
    {F : M → ℝ} (hF : Continuous F) (hne : ∀ p, F p ≠ 0)
    {c : TopologicalSimplex l → Fin n → ℝ} (hc : Continuous c) (hbox : ∀ s, (c s, s) ∈ I.box)
    {s₀ : TopologicalSimplex l} (h₀ : ∃ p : M, timeParam p.1 = (c s₀, s₀) ∧ 0 < F p)
    (s : TopologicalSimplex l) : ∃ p : M, timeParam p.1 = (c s, s) ∧ 0 < F p := by
  have : PreconnectedSpace (TopologicalSimplex l) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ _).isPreconnected
  have : CompactSpace (TopologicalSimplex l) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (l + 1)))
  set S := {t | ∃ p : M, timeParam p.1 = (c t, t) ∧ 0 < F p}
  suffices hS : IsClopen S by
    exact (show s ∈ S from hS.eq_univ ⟨s₀, h₀⟩ ▸ mem_univ s)
  refine ⟨?_, isOpen_iff_mem_nhds.2 ?_⟩
  · set K := range fun t ↦ (c t, t)
    have hK : IsCompact (M ∩ timeParam ⁻¹' K) := hM.proper K
      (isCompact_range (hc.prodMk continuous_id)) (range_subset_iff.2 hbox)
    have hZ : IsCompact ((Subtype.val : M → Point n l) ⁻¹' (timeParam ⁻¹' K)) := by
      rw [Topology.IsInducing.subtypeVal.isCompact_iff, Subtype.image_preimage_coe]
      exact hK
    have hS : S = (fun p : M ↦ p.1.2) ''
        (((Subtype.val : M → Point n l) ⁻¹' (timeParam ⁻¹' K)) ∩ {p | 0 ≤ F p}) := by
      ext t
      constructor
      · rintro ⟨p, hp, hpos⟩
        exact ⟨p, ⟨⟨t, hp.symm⟩, hpos.le⟩, congrArg Prod.snd hp⟩
      · rintro ⟨p, ⟨⟨t', ht'⟩, hp⟩, rfl⟩
        obtain rfl : t' = p.1.2 := congrArg Prod.snd ht'
        exact ⟨p, ht'.symm, lt_of_le_of_ne hp (hne p).symm⟩
    rw [hS]
    exact ((hZ.inter_right (isClosed_le continuous_const hF)).image
      (continuous_snd.comp continuous_subtype_val)).isClosed
  · rintro t ⟨p, hp, hpos⟩
    obtain ⟨W, hW, hWF⟩ : ∃ W ∈ 𝓝 p.1, ∀ q : M, q.1 ∈ W → 0 < F q := by
      have h : ∀ᶠ q in 𝓝 p, 0 < F q := hF.continuousAt.eventually (lt_mem_nhds hpos)
      rw [nhds_subtype_eq_comap, eventually_comap] at h
      exact ⟨_, h, fun q hq ↦ hq q rfl⟩
    have := (hc.prodMk continuous_id).continuousAt (x := t) (hp ▸
      hM.image_timeParam_mem_nhds p.2 (hsurj _ p.2) hW)
    filter_upwards [this] with t' ⟨q, ⟨hqW, hqM⟩, hq⟩
    exact ⟨⟨q, hqM⟩, hq, hWF ⟨q, hqM⟩ hqW⟩

end Canon.Bordism
