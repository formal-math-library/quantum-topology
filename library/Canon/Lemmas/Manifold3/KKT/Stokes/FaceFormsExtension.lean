/-
The pull-back of a family by a pair that meets the boundary at scale zero.
-/
import Canon.Lemmas.Manifold3.KKT.FamilyExtension

/-!
# A family at scale zero

Two points depend on a scale `ε ≥ 0` and on further parameters `q`.  The pull-back of a family by
the pair at a fixed positive scale has a limit as the scale tends to zero when the pair lifts
smoothly to a polar map of the family, with a depth vanishing at scale zero; the limit is then
read from the boundary value.

## Main definitions

* `Manifold3.KKT.HasPairLimit Ω X Y γ q₀`: near `q₀` the pull-backs extend continuously to scale
  zero, with value `γ` there.

## Main results

* `Manifold3.KKT.hasPairLimit_of_extendsAs`: through a polar map.
* `Manifold3.KKT.hasPairLimit_of_apart`: where the pair stays apart.
* `Manifold3.KKT.HasPairLimit.swap`: the other order.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Manifold Jacobi.PointClusters
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3.KKT

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {Ω : (q : ℝ × (M × M)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ}
  {X Y : ℝ × W → M} {γ : ℝ × W → (ℝ × W) [⋀^Fin 2]→L[ℝ] ℝ} {q₀ : W}

/-- Near `q₀` the pull-backs of `Ω` by the pair at positive scales extend continuously to scale
zero, where their value is `γ`. -/
def HasPairLimit (Ω : (q : ℝ × (M × M)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ)
    (X Y : ℝ × W → M) (γ : ℝ × W → (ℝ × W) [⋀^Fin 2]→L[ℝ] ℝ) (q₀ : W) : Prop :=
  ∃ N ∈ 𝓝 ((0 : ℝ), q₀), ∃ G : ℝ × (ℝ × W) → (ℝ × W) [⋀^Fin 2]→L[ℝ] ℝ,
    ContinuousOn G (univ ×ˢ (N ∩ {p | 0 ≤ p.1})) ∧
      (∀ t : ℝ, ∀ p ∈ N, 0 < p.1 →
        familyPull Ω (fun q => X (p.1, q)) (fun q => Y (p.1, q)) (t, p.2) = G (t, p)) ∧
      ∀ t : ℝ, ∀ q : W, ((0 : ℝ), q) ∈ N → G (t, 0, q) = γ (t, q)

/-- Only the values near `q₀` of the limit matter. -/
theorem HasPairLimit.congr {γ' : ℝ × W → (ℝ × W) [⋀^Fin 2]→L[ℝ] ℝ}
    (h : HasPairLimit Ω X Y γ q₀) (he : ∀ᶠ q in 𝓝 q₀, ∀ t : ℝ, γ (t, q) = γ' (t, q)) :
    HasPairLimit Ω X Y γ' q₀ := by
  obtain ⟨N, hN, G, hG, hpos, hzero⟩ := h
  have hp : ∀ᶠ p : ℝ × W in 𝓝 ((0 : ℝ), q₀), ∀ t : ℝ, γ (t, p.2) = γ' (t, p.2) :=
    (continuous_snd.tendsto ((0 : ℝ), q₀)).eventually he
  refine ⟨N ∩ {p | ∀ t : ℝ, γ (t, p.2) = γ' (t, p.2)}, inter_mem hN hp, G,
    hG.mono (prod_mono Subset.rfl fun p hp => ⟨hp.1.1, hp.2⟩), fun t p hp => hpos t p hp.1,
    fun t q hq => (hzero t q hq.1).trans (hq.2 t)⟩

/-- The limit is continuous in the parameters. -/
theorem HasPairLimit.continuousAt (h : HasPairLimit Ω X Y γ q₀) (t : ℝ) :
    ContinuousAt (fun q => γ (t, q)) q₀ := by
  obtain ⟨N, hN, G, hG, -, hzero⟩ := h
  have hc : Continuous fun q : W => ((0 : ℝ), q) := continuous_const.prodMk continuous_id
  have hmem : {q : W | ((0 : ℝ), q) ∈ N} ∈ 𝓝 q₀ := hc.continuousAt.preimage_mem_nhds hN
  have hcont : ContinuousOn (fun q => G (t, 0, q)) {q : W | ((0 : ℝ), q) ∈ N} :=
    hG.comp (continuous_const.prodMk hc).continuousOn fun q hq =>
      ⟨mem_univ _, hq, le_refl (0 : ℝ)⟩
  exact (hcont.continuousAt hmem).congr (eventually_of_mem hmem fun q hq => hzero t q hq)

/-- The pull-backs tend to the limit. -/
theorem HasPairLimit.tendsto (h : HasPairLimit Ω X Y γ q₀) (t : ℝ) :
    Tendsto (fun ε => familyPull Ω (fun q => X (ε, q)) (fun q => Y (ε, q)) (t, q₀)) (𝓝[>] 0)
      (𝓝 (γ (t, q₀))) := by
  obtain ⟨N, hN, G, hG, hpos, hzero⟩ := h
  rw [← hzero t q₀ (mem_of_mem_nhds hN)]
  have hc : Continuous fun ε : ℝ => (t, ε, q₀) :=
    continuous_const.prodMk (continuous_id.prodMk continuous_const)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ (ε, q₀) ∈ N := by
    refine Eventually.and (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ)) (nhdsWithin_le_nhds ?_)
    exact (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hN
  have h1 : Tendsto (fun ε : ℝ => (t, ε, q₀)) (𝓝[>] 0)
      (𝓝[univ ×ˢ (N ∩ {p | 0 ≤ p.1})] (t, (0 : ℝ), q₀)) :=
    tendsto_nhdsWithin_iff.2 ⟨(hc.tendsto' 0 _ rfl).mono_left nhdsWithin_le_nhds,
      hev.mono fun ε hε => ⟨mem_univ _, hε.2, hε.1.le⟩⟩
  exact ((hG (t, (0 : ℝ), q₀) ⟨mem_univ _, mem_of_mem_nhds hN, le_refl (0 : ℝ)⟩).tendsto.comp
    h1).congr' (hev.mono fun ε hε => (hpos t (ε, q₀) hε.2 hε.1).symm)

/-- The pull-backs are bounded near `q₀` and small scales, uniformly in a compact set of values
of the parameter. -/
theorem HasPairLimit.bounded [FiniteDimensional ℝ W] (h : HasPairLimit Ω X Y γ q₀) {I : Set ℝ}
    (hI : IsCompact I) :
    ∃ V ∈ 𝓝 q₀, ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ I, ∀ q ∈ V,
      ‖familyPull Ω (fun q => X (ε, q)) (fun q => Y (ε, q)) (t, q)‖ ≤ C := by
  obtain ⟨N, hN, G, hG, hpos, -⟩ := h
  obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hN
  have hc : IsCompact (I ×ˢ (Metric.closedBall ((0 : ℝ), q₀) δ ∩ {p | 0 ≤ p.1})) :=
    hI.prod ((isCompact_closedBall _ δ).inter_right (isClosed_le continuous_const continuous_fst))
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn
    (hG.mono fun w hw => ⟨mem_univ _, hsub hw.2.1, hw.2.2⟩)
  refine ⟨Metric.closedBall q₀ δ, Metric.closedBall_mem_nhds q₀ hδ, C, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ) hδ)] with ε hε hεδ t ht q hq
  have hm : ((ε, q) : ℝ × W) ∈ Metric.closedBall ((0 : ℝ), q₀) δ := by
    rw [← closedBall_prod_same]
    exact ⟨hεδ, hq⟩
  rw [hpos t (ε, q) (hsub hm) hε]
  exact hC (t, ε, q) ⟨ht, hm, le_of_lt (show (0 : ℝ) < ε from hε)⟩

variable [IsManifold (𝓡 3) ∞ M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- Only the germs of the maps matter. -/
theorem familyPull_congr {A A' B B' : W → M} {w : ℝ × W}
    (h : ∀ᶠ q in 𝓝 w.2, A q = A' q ∧ B q = B' q) :
    familyPull Ω A B w = familyPull Ω A' B' w := by
  have he : (fun v : ℝ × W => (v.1, A v.2, B v.2)) =ᶠ[𝓝 w] fun v => (v.1, A' v.2, B' v.2) := by
    filter_upwards [continuous_snd.continuousAt.eventually h] with v hv
    rw [hv.1, hv.2]
  let Ω' : ℝ × (M × M) → (ℝ × E3 × E3) [⋀^Fin 2]→L[ℝ] ℝ := fun v => Ω v
  show (Ω' (w.1, A w.2, B w.2)).compContinuousLinearMap
      (mfderiv 𝓘(ℝ, ℝ × W) familyModel (fun v : ℝ × W => (v.1, A v.2, B v.2)) w :
        ℝ × W →L[ℝ] ℝ × E3 × E3) =
    (Ω' (w.1, A' w.2, B' w.2)).compContinuousLinearMap
      (mfderiv 𝓘(ℝ, ℝ × W) familyModel (fun v : ℝ × W => (v.1, A' v.2, B' v.2)) w :
        ℝ × W →L[ℝ] ℝ × E3 × E3)
  have e1 := he.self_of_nhds
  simp only at e1
  rw [he.mfderiv_eq, e1]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The pull-back by composites with a map of the parameters. -/
theorem familyPull_comp_map {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W'] {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {Q : P → M × M} {g : W' → P} {t : ℝ} {q : W'}
    (hQ : MDifferentiableAt 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q (g q)) (hg : DifferentiableAt ℝ g q) :
    familyPull Ω (fun x => (Q (g x)).1) (fun x => (Q (g x)).2) (t, q) =
      (Manifold.pullback 𝓘(ℝ, ℝ × P) familyModel (fun v : ℝ × P => (v.1, Q v.2)) Ω
        (t, g q)).compContinuousLinearMap
        ((ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ g q)) := by
  have hg' : HasFDerivAt (fun v : ℝ × W' => (v.1, g v.2))
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ g q)) (t, q) :=
    hasFDerivAt_fst.prodMk ((hg.hasFDerivAt.comp (t, q) hasFDerivAt_snd))
  have hR : MDifferentiableAt 𝓘(ℝ, ℝ × P) familyModel (fun v : ℝ × P => (v.1, Q v.2)) (t, g q) :=
    (differentiableAt_fst.mdifferentiableAt).prodMk
      (hQ.comp (t, g q) (differentiableAt_snd (𝕜 := ℝ) (p := (t, g q))).mdifferentiableAt)
  have hc := mfderiv_comp (t, q) hR hg'.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hg'.fderiv] at hc
  unfold familyPull Manifold.pullback
  have e : (fun v : ℝ × W' => (v.1, (Q (g v.2)).1, (Q (g v.2)).2)) =
      (fun v : ℝ × P => (v.1, Q v.2)) ∘ fun v => (v.1, g v.2) := rfl
  rw [e, hc]
  rfl

/-- The product with the identity of the parameter depends continuously on the map. -/
theorem continuous_idProdMap {W P : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup P] [NormedSpace ℝ P] :
    Continuous fun D : W →L[ℝ] P => (ContinuousLinearMap.id ℝ ℝ).prodMap D := by
  have h := (ContinuousLinearMap.prodMapL ℝ ℝ ℝ W P).continuous.comp
    ((continuous_const (y := ContinuousLinearMap.id ℝ ℝ)).prodMk (continuous_id (X := W →L[ℝ] P)))
  simpa only [Function.comp_def, ContinuousLinearMap.prodMapL_apply, id_eq] using h

omit [IsManifold (𝓡 3) ∞ M] in
/-- The limit through a polar map. -/
theorem hasPairLimit_of_extendsAs {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}
    {Q : P → M × M} {dom : Set P} {depth : Fin k → P →L[ℝ] ℝ}
    {V : ℝ × P → (ℝ × P) [⋀^Fin 2]→L[ℝ] ℝ} (hext : ExtendsAs Ω Q dom depth V) {L : ℝ × W → P}
    (hL : ∀ᶠ p in 𝓝 ((0 : ℝ), q₀), ContDiffAt ℝ ∞ L p)
    (hdom : ∀ᶠ p in 𝓝 ((0 : ℝ), q₀), 0 ≤ p.1 → L p ∈ dom)
    (hdepth : ∀ᶠ p in 𝓝 ((0 : ℝ), q₀), 0 < p.1 → ∀ i, 0 < depth i (L p))
    (hfac : ∀ᶠ p in 𝓝 ((0 : ℝ), q₀), (X p, Y p) = Q (L p))
    (hQ : ∀ᶠ p in 𝓝 ((0 : ℝ), q₀), 0 < p.1 →
      MDifferentiableAt 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q (L p))
    (i : Fin k) (hface : ∀ᶠ q in 𝓝 q₀, depth i (L (0, q)) = 0)
    (hV : ∀ᶠ q in 𝓝 q₀, ∀ t : ℝ, γ (t, q) = (V (t, L (0, q))).compContinuousLinearMap
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ (fun x => L (0, x)) q))) :
    HasPairLimit Ω X Y γ q₀ := by
  obtain ⟨F, hF, hFΩ, hFV⟩ := hext
  have hall : ∀ᶠ p in 𝓝 ((0 : ℝ), q₀), ContDiffAt ℝ ∞ L p ∧ (0 ≤ p.1 → L p ∈ dom) ∧
      (0 < p.1 → (∀ i, 0 < depth i (L p)) ∧
        MDifferentiableAt 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q (L p)) ∧
      (X p, Y p) = Q (L p) ∧ (∀ᶠ q in 𝓝 p.2, depth i (L (0, q)) = 0) ∧
      ∀ t : ℝ, γ (t, p.2) = (V (t, L (0, p.2))).compContinuousLinearMap
        ((ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ (fun x => L (0, x)) p.2)) := by
    filter_upwards [hL, hdom, hdepth, hfac, hQ,
      (continuous_snd.tendsto ((0 : ℝ), q₀)).eventually hface.eventually_nhds,
      (continuous_snd.tendsto ((0 : ℝ), q₀)).eventually hV] with p h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, fun h => ⟨h3 h, h5 h⟩, h4, h6, h7⟩
  obtain ⟨N, hN, hNo, hNmem⟩ := eventually_nhds_iff.1 hall
  let Dq : ℝ × W → W →L[ℝ] P := fun p => (fderiv ℝ L p).comp (ContinuousLinearMap.inr ℝ ℝ W)
  have hDq : ∀ p ∈ N, fderiv ℝ (fun x => L (p.1, x)) p.2 = Dq p := fun p hp =>
    (((hN p hp).1.differentiableAt (by simp)).hasFDerivAt.comp p.2
      ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))).fderiv
  refine ⟨N, hNo.mem_nhds hNmem, fun w => (F (w.1, L w.2)).compContinuousLinearMap
    ((ContinuousLinearMap.id ℝ ℝ).prodMap (Dq w.2)), ?_, fun t p hp hp0 => ?_, fun t q hq => ?_⟩
  · have hLc : ContinuousOn L N := fun p hp => (hN p hp).1.continuousAt.continuousWithinAt
    have hD : ContinuousOn Dq N := fun p hp =>
      (((hN p hp).1.fderiv_right (m := 0) (by simp)).continuousAt.clm_comp
        continuousAt_const).continuousWithinAt
    have hm : MapsTo (fun w : ℝ × (ℝ × W) => w.2) (univ ×ˢ (N ∩ {p | 0 ≤ p.1})) N :=
      fun w hw => hw.2.1
    refine (contDiff_alternating_compContinuousLinearMap.continuous).comp_continuousOn
      ((hF.continuousOn.comp (continuous_fst.continuousOn.prodMk
        (hLc.comp continuous_snd.continuousOn hm)) fun w hw =>
          ⟨mem_univ _, (hN w.2 hw.2.1).2.1 hw.2.2⟩).prodMk ?_)
    exact continuous_idProdMap.comp_continuousOn (hD.comp continuous_snd.continuousOn hm)
  · have he : ∀ᶠ x in 𝓝 p.2, X (p.1, x) = (Q (L (p.1, x))).1 ∧ Y (p.1, x) = (Q (L (p.1, x))).2 := by
      filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (hNo.mem_nhds hp)] with x hx
      exact ⟨congrArg Prod.fst (hN _ hx).2.2.2.1, congrArg Prod.snd (hN _ hx).2.2.2.1⟩
    rw [familyPull_congr (w := (t, p.2)) he, familyPull_comp_map (g := fun x => L (p.1, x))
      ((hN p hp).2.2.1 hp0).2 (((hN p hp).1.differentiableAt (by simp)).comp p.2
        ((differentiableAt_const p.1).prodMk differentiableAt_id)), hDq p hp]
    exact congrArg (fun A : (ℝ × P) [⋀^Fin 2]→L[ℝ] ℝ =>
      A.compContinuousLinearMap ((ContinuousLinearMap.id ℝ ℝ).prodMap (Dq p)))
        (hFΩ (t, L p) ((hN p hp).2.1 hp0.le) ((hN p hp).2.2.1 hp0).1).symm
  · obtain ⟨h1, h2, -, -, h5, h6⟩ := hN _ hq
    rw [h6 t]
    have hk : ∀ v : W, depth i (fderiv ℝ (fun x => L (0, x)) q v) = 0 := by
      intro v
      have hev : (fun x => depth i (L (0, x))) =ᶠ[𝓝 q] fun _ => (0 : ℝ) := h5
      have hc := ((depth i).hasFDerivAt.comp q ((h1.differentiableAt (by simp)).comp q
        ((differentiableAt_const (0 : ℝ)).prodMk differentiableAt_id)).hasFDerivAt).fderiv
      have h0 : fderiv ℝ ((depth i) ∘ fun x => L (0, x)) q = 0 :=
        hev.fderiv_eq.trans (fderiv_const_apply _)
      exact DFunLike.congr_fun (hc.symm.trans h0) v
    show (F (t, L (0, q))).compContinuousLinearMap
        ((ContinuousLinearMap.id ℝ ℝ).prodMap (Dq (0, q))) = _
    rw [← hDq _ hq]
    refine ContinuousAlternatingMap.ext fun v => ?_
    have e : ∀ f : Fin 2 → ℝ × P, f = ![f 0, f 1] := fun f => by funext j; fin_cases j <;> rfl
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    rw [e (_ ∘ v)]
    exact hFV i (t, L (0, q)) (h2 le_rfl) h5.self_of_nhds _ _ (hk _) (hk _)

/-- The limit where the pair stays apart and away from the point at infinity. -/
theorem hasPairLimit_of_apart {s : Set (ℝ × (M × M))} (hs : IsOpen s)
    (hΩ : ∀ p₀ : ℝ × (M × M), ContDiffOn ℝ ∞ (formInChartB familyModel p₀ Ω)
      ((extChartAt familyModel p₀).target ∩ (extChartAt familyModel p₀).symm ⁻¹' s))
    (hX : ∀ᶠ p in 𝓝 ((0 : ℝ), q₀), ContMDiffAt 𝓘(ℝ, ℝ × W) (𝓡 3) ∞ X p)
    (hY : ∀ᶠ p in 𝓝 ((0 : ℝ), q₀), ContMDiffAt 𝓘(ℝ, ℝ × W) (𝓡 3) ∞ Y p)
    (hmem : ∀ t : ℝ, (t, X (0, q₀), Y (0, q₀)) ∈ s)
    (hs' : ∀ t t' : ℝ, ∀ x y : M, (t, x, y) ∈ s → (t', x, y) ∈ s) :
    HasPairLimit Ω X Y
      (fun w => familyPull Ω (fun q => X (0, q)) (fun q => Y (0, q)) w) q₀ := by
  have hpt : ∀ᶠ p in 𝓝 ((0 : ℝ), q₀), ((0 : ℝ), X p, Y p) ∈ s :=
    (continuousAt_const.prodMk (hX.self_of_nhds.continuousAt.prodMk
      hY.self_of_nhds.continuousAt)).preimage_mem_nhds (hs.mem_nhds (hmem 0))
  obtain ⟨N, hN, hNo, hNmem⟩ := eventually_nhds_iff.1 (hX.and (hY.and hpt))
  have hval : ∀ t : ℝ, ∀ p ∈ N,
      familyPull Ω (fun q => X (p.1, q)) (fun q => Y (p.1, q)) (t, p.2) =
        (familyPull Ω X Y (t, p)).compContinuousLinearMap
          ((ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.inr ℝ ℝ W)) := by
    intro t p hp
    have hg : HasFDerivAt (fun x : W => (p.1, x)) (ContinuousLinearMap.inr ℝ ℝ W) p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    have h := familyPull_comp_map (Ω := Ω) (Q := fun v : ℝ × W => (X v, Y v)) (t := t)
      (g := fun x : W => (p.1, x)) (q := p.2)
      (((hN p hp).1.mdifferentiableAt (by simp)).prodMk ((hN p hp).2.1.mdifferentiableAt (by simp)))
      hg.differentiableAt
    rw [hg.fderiv] at h
    exact h
  refine ⟨N, hNo.mem_nhds hNmem, fun w => (familyPull Ω X Y w).compContinuousLinearMap
    ((ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.inr ℝ ℝ W)), ?_,
    fun t p hp _ => hval t p hp, fun t q hq => (hval t (0, q) hq).symm⟩
  rintro ⟨t, p⟩ ⟨-, hp, -⟩
  have hev : ∀ᶠ w in 𝓝 (t, p), ContMDiffAt 𝓘(ℝ, ℝ × (ℝ × W)) familyModel ∞
      (fun v : ℝ × (ℝ × W) => (v.1, X v.2, Y v.2)) w := by
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (hNo.mem_nhds hp)] with w hw
    exact contDiff_fst.contMDiff.contMDiffAt.prodMk
      (((hN _ hw).1.comp w contDiff_snd.contMDiff.contMDiffAt).prodMk
        ((hN _ hw).2.1.comp w contDiff_snd.contMDiff.contMDiffAt))
  have hc : ContinuousAt (familyPull Ω X Y) (t, p) :=
    (contDiffAt_pullback hs hΩ hev (hs' 0 t _ _ (hN p hp).2.2)).continuousAt
  exact ((contDiff_alternating_compContinuousLinearMap.continuous.continuousAt).comp
    (hc.prodMk continuousAt_const)).continuousWithinAt

omit [IsManifold (𝓡 3) ∞ M] in
/-- An antisymmetric family pulled back by the pair in the other order. -/
theorem familyPull_swap {A B : W → M} {w : ℝ × W}
    (hanti : ∀ (s s' : ℝ) (a b a' b' : EuclideanSpace ℝ (Fin 3)),
      Ω (w.1, B w.2, A w.2) ![(s, b, a), (s', b', a')] =
        -Ω (w.1, A w.2, B w.2) ![(s, a, b), (s', a', b')])
    (hA : MDifferentiableAt 𝓘(ℝ, W) (𝓡 3) A w.2) (hB : MDifferentiableAt 𝓘(ℝ, W) (𝓡 3) B w.2) :
    familyPull Ω B A w = -familyPull Ω A B w := by
  ext v
  rw [ContinuousAlternatingMap.neg_apply]
  unfold familyPull Manifold.pullback
  rw [mfderiv_parameterPair hB hA, mfderiv_parameterPair hA hB]
  let Ω' : ℝ × (M × M) → (ℝ × E3 × E3) [⋀^Fin 2]→L[ℝ] ℝ := fun q => Ω q
  let L : W →L[ℝ] E3 := mfderiv 𝓘(ℝ, W) (𝓡 3) A w.2
  let L' : W →L[ℝ] E3 := mfderiv 𝓘(ℝ, W) (𝓡 3) B w.2
  have hv : ∀ (P Q : W →L[ℝ] E3), (fun i => ((v i).1, P (v i).2, Q (v i).2)) =
      ![((v 0).1, P (v 0).2, Q (v 0).2), ((v 1).1, P (v 1).2, Q (v 1).2)] := fun P Q =>
    funext fun i => by fin_cases i <;> rfl
  show Ω' (w.1, B w.2, A w.2) (fun i => ((v i).1, L' (v i).2, L (v i).2)) =
    -Ω' (w.1, A w.2, B w.2) (fun i => ((v i).1, L (v i).2, L' (v i).2))
  rw [hv, hv]
  exact hanti _ _ _ _ _ _

omit [IsManifold (𝓡 3) ∞ M] in
/-- The limit of the pair in the other order. -/
theorem HasPairLimit.swap (h : HasPairLimit Ω X Y γ q₀)
    (hanti : ∀ᶠ p in 𝓝 ((0 : ℝ), q₀), 0 < p.1 →
      MDifferentiableAt 𝓘(ℝ, W) (𝓡 3) (fun q => X (p.1, q)) p.2 ∧
      MDifferentiableAt 𝓘(ℝ, W) (𝓡 3) (fun q => Y (p.1, q)) p.2 ∧
      ∀ (t s s' : ℝ) (a b a' b' : EuclideanSpace ℝ (Fin 3)),
        Ω (t, Y p, X p) ![(s, b, a), (s', b', a')] = -Ω (t, X p, Y p) ![(s, a, b), (s', a', b')]) :
    HasPairLimit Ω Y X (fun w => -γ w) q₀ := by
  obtain ⟨N, hN, G, hG, hpos, hzero⟩ := h
  refine ⟨N ∩ {p | 0 < p.1 → _}, inter_mem hN hanti, fun w => -G w,
    (hG.mono (prod_mono Subset.rfl fun p hp => ⟨hp.1.1, hp.2⟩)).neg, fun t p hp hp0 => ?_,
    fun t q hq => congrArg Neg.neg (hzero t q hq.1)⟩
  obtain ⟨h1, h2, h3⟩ := hp.2 hp0
  rw [familyPull_swap (w := (t, p.2)) (h3 t) h1 h2, hpos t p hp.1 hp0]

end Manifold3.KKT

end
