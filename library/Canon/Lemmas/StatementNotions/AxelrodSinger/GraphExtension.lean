/-
The forms of the graphs of a propagator extend to the compactified configurations.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Extension.GraphForm
import Canon.Lemmas.StatementNotions.AxelrodSinger.TotalKernel

/-!
# The extension of the forms of graphs

A propagator that is a polar kernel off the diagonal and carries its smooth part there is smooth at
distinct points, extends to the blow-up of the diagonal, and at one point is a smooth two-form.  So
the form of every trivalent graph extends smoothly to the compactified configurations.

## Main results

* `StatementNotions.AxelrodSinger.extendsAlong_diagonal`: an edge from a vertex to itself.
* `StatementNotions.AxelrodSinger.extendsToCompactification_graphForm`: the extension.
-/

open MulOpposite Set Filter Module Manifold Jacobi Jacobi.PointClusters Gauge Gauge.AxelrodSinger
open scoped Manifold ContDiff Topology

noncomputable section

namespace StatementNotions.AxelrodSinger

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {B : LinearMap.BilinForm ℝ E}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    (fun i p => τ p (EuclideanSpace.single i 1)) univ}
  {L L' : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}
  {ρ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}

/-- The components of a propagator with its smooth part on the diagonal are smooth along the
diagonal. -/
theorem extendsAlong_diagonal (hL : IsPolarKernel Θ B τ hτ L ρ) (hB : ∀ x y, B x y = B y x)
    (heq : ∀ p p' : P.E, P.proj p ≠ P.proj p' → L' p p' = L p p')
    (hd : Gauge.HasDiagonalValue Θ L') {U : Set M} {s : M → P.E} (hs : IsParallelSection Θ U s)
    (ξ ζ : E) {c x : M} (hx : x ∈ U) (hc : x ∈ (extChartAt (𝓡 3) c).source) :
    ExtendsAlong (kernelComponent L' s ξ ζ) (extChartAt (𝓡 3) c).symm (extChartAt (𝓡 3) c).symm
      univ (extChartAt (𝓡 3) c x) := by
  obtain ⟨F, hF, -, hF0⟩ := hL.boundary c U s hs ξ ζ
  obtain ⟨F', hF', -, hF0'⟩ := hL.boundary c U s hs ζ ξ
  set φ := extChartAt (𝓡 3) c
  let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let Ψ : EuclideanSpace ℝ (Fin 3) → PolarSpace := fun z => (z, 0, e)
  let κ : EuclideanSpace ℝ (Fin 3) →L[ℝ] PolarSpace := ContinuousLinearMap.inl ℝ _ _
  have hN : IsOpen (φ.target ∩ φ.symm ⁻¹' U) :=
    (continuousOn_extChartAt_symm c).isOpen_inter_preimage (isOpen_extChartAt_target c) hs.1
  have hΨ : MapsTo Ψ (φ.target ∩ φ.symm ⁻¹' U) (chartPairDomain c U) := fun z hz => by
    have h0 : (polarMap (Ψ z)).2 = z := by
      show z + (0 : ℝ) • e = z
      rw [zero_smul, add_zero]
    refine ⟨hz.1, ?_, hz.2, ?_, ?_⟩
    · rw [h0]; exact hz.1
    · show φ.symm (polarMap (Ψ z)).2 ∈ U
      rw [h0]; exact hz.2
    · show e ≠ 0
      simp [e]
  have hΨs : ContDiff ℝ ∞ Ψ := contDiff_id.prodMk contDiff_const
  refine ⟨φ.target ∩ φ.symm ⁻¹' U, hN.mem_nhds ⟨φ.map_source hc, ?_⟩, fun z =>
    ((1 / 2 : ℝ) • (F (Ψ z) - F' (Ψ z))).compContinuousLinearMap κ, ?_, fun z hz => ?_⟩
  · show φ.symm (φ x) ∈ U
    rwa [φ.left_inv hc]
  · exact (contDiff_alternating_compContinuousLinearMap (E := PolarSpace)
      (E' := EuclideanSpace ℝ (Fin 3)) (k := 2) (V := ℝ)).comp_contDiffOn
      ((((hF.comp hΨs.contDiffOn hΨ).sub (hF'.comp hΨs.contDiffOn hΨ)).const_smul _).prodMk
        contDiffOn_const)
  · have hmf : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) φ.symm z =
        tangentCoordChange (𝓡 3) c (φ.symm z) (φ.symm z) := by
      have h := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 3)
        (show φ.symm z ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) c).source by
          rw [← extChartAt_source (𝓡 3)]; exact φ.map_target hz.1.1)
      rwa [show extChartAt (𝓡 3) c (φ.symm z) = z from φ.right_inv hz.1.1,
        ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
    refine ContinuousAlternatingMap.ext fun v => ?_
    have h1 := hF0 (Ψ z) (hΨ hz.1) rfl (κ (v 0)) (κ (v 1)) rfl rfl
    have h2 := hF0' (Ψ z) (hΨ hz.1) rfl (κ (v 0)) (κ (v 1)) rfl rfl
    let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      tangentCoordChange (𝓡 3) c (φ.symm z) (φ.symm z)
    have h3 := eq_of_hasDiagonalValue hL hB hd heq (s (φ.symm z)) (A (v 0)) (A (v 1)) ξ ζ
    have h4 := hL.antisymm_rho (s (φ.symm z)) ![A (v 0), A (v 1)] ξ ζ
    have hl : pairPull (kernelComponent L' s ξ ζ) φ.symm φ.symm z v =
        L' (s (φ.symm z)) (s (φ.symm z)) ![(A (v 0), A (v 0)), (A (v 1), A (v 1))] ξ ζ := by
      unfold pairPull
      rw [hmf]
      exact congrArg (fun u => L' (s (φ.symm z)) (s (φ.symm z)) u ξ ζ)
        (funext fun i => by fin_cases i <;> rfl)
    have hr : ∀ θ : PolarSpace [⋀^Fin 2]→L[ℝ] ℝ, θ.compContinuousLinearMap κ v =
        θ ![κ (v 0), κ (v 1)] := fun θ =>
      congrArg θ (funext fun i => by fin_cases i <;> rfl)
    rw [hl, h3, hr]
    show _ = (1 / 2 : ℝ) * (F (Ψ z) ![κ (v 0), κ (v 1)] - F' (Ψ z) ![κ (v 0), κ (v 1)])
    rw [h1, h2, hB ζ ξ]
    change _ = 1 / 2 * (ρ (s (φ.symm z)) ![A (v 0), A (v 1)] ξ ζ - _ -
      (ρ (s (φ.symm z)) ![A (v 0), A (v 1)] ζ ξ - _))
    rw [h4]
    ring

/-- **The forms of graphs extend to the compactified configurations**, for an equivariant kernel
with its smooth part on the diagonal that is a polar kernel at pairs over distinct points. -/
theorem extendsToCompactification_graphForm [T2Space M]
    (hB : B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction I G B)
    (hL : IsPolarKernel Θ B τ hτ L ρ)
    (hL' : ∀ (a b : G) (p p' : P.E)
      (v : Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
      L' (op a • p) (op b • p') v ξ ζ =
        L' p p' v (LieGroup.adjoint I G a ξ) (LieGroup.adjoint I G b ζ))
    (heq : ∀ p p' : P.E, P.proj p ≠ P.proj p' → L' p p' = L p p')
    (hd : Gauge.HasDiagonalValue Θ L') {m : ℕ} (D : Diagram (Fin m) Empty)
    {b : Basis (Fin (finrank ℝ E)) ℝ E} (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    {q : M → P.E} (hq : ∀ y, P.proj (q y) = y) :
    ExtendsToCompactification (graphForm I D B b L' q) := by
  classical
  refine ⟨fun x _ => exists_alternatingMap_graphForm D B b L' q x, fun 𝒮 x u hxu c hc hceq => ?_⟩
  obtain ⟨U, s, hs, hxU⟩ := exists_isParallelSection_finite Θ (finite_range x) hq
  have hU : ∀ i, x i ∈ U := fun i => hxU (mem_range_self i)
  have hoff : IsOpen {z : M × M | z.1 ∈ U ∧ z.2 ∈ U ∧ z.1 ≠ z.2} :=
    (hs.1.preimage continuous_fst).inter ((hs.1.preimage continuous_snd).inter
      (isOpen_ne_fun continuous_fst continuous_snd))
  let colour : (Fin m × Fin 3 → Fin (finrank ℝ E)) → ℝ := fun κ => ∏ v : Fin m,
    structureConstant I (G := G) B b (κ (v, 0)) (κ (v, 1)) (κ (v, 2))
  let comp : (Fin m × Fin 3 → Fin (finrank ℝ E)) → Fin m × Fin 3 →
      (z : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) z [⋀^Fin 2]→L[ℝ] ℝ := fun κ t =>
    if t.1 = (D.slotPair t).1 then kernelComponent L' s (b (κ t)) (b (κ (D.slotPair t)))
      else kernelComponent L s (b (κ t)) (b (κ (D.slotPair t)))
  obtain ⟨Ω, hΩ, hq₀, -, -, hsm, hval⟩ := exists_stratumChartDomain hxu hc hceq
  choose N hN hf using fun κ => exists_contDiffOn_edgePull_stratum (D := D) (ζ := comp κ) hxu hc
    hceq (fun t _ hne => ⟨_, hoff, ⟨hU _, hU _, hne⟩, by
      simpa only [comp, if_neg fun e => hne (congrArg x e)] using
        hL.contDiffOn_kernelComponent hs (b (κ t)) (b (κ (D.slotPair t)))⟩)
    (fun t _ hne _ => by
      simpa only [comp, if_neg hne] using
        hL.extendsToBlowupAt hs (b (κ t)) (b (κ (D.slotPair t))) (hU t.1))
    fun t _ he => by
      simpa only [comp, if_pos he] using extendsAlong_diagonal hL hB.1.eq heq hd hs (b (κ t))
        (b (κ (D.slotPair t))) (hU t.1) (by rw [extChartAt_source]; exact hc t.1)
  have hev : ∀ᶠ p in 𝓝 ((fun i => extChartAt (𝓡 3) (c i) (x i), u, 0) : StratumParameters 𝒮),
      ∀ i, stratumCoordinates c p i ∈ U := eventually_all.2 fun i =>
    (hsm i _ hq₀).continuousAt.preimage_mem_nhds (hs.1.mem_nhds (by rw [hval]; exact hU i))
  refine ⟨((⋂ κ, N κ) ∩ {p | ∀ i, stratumCoordinates c p i ∈ U}) ∩
      {p | (∀ S, 0 < p.2.2 S) → Function.Injective (stratumCoordinates c p)},
    inter_mem (inter_mem (iInter_mem.2 hN) hev)
      (eventually_injective_stratumCoordinates hxu hc hceq), fun a => ?_⟩
  choose f hfs hfeq using fun κ => hf κ a
  refine ⟨fun p => ∑ κ, colour κ * f κ p, ContDiffOn.sum fun κ _ => contDiffOn_const.mul
    ((hfs κ).mono fun p hp => mem_iInter.1 hp.1.1 κ), fun p hp hpos => ?_⟩
  rw [graphForm_eq_section hL' hB.1.eq hB.2.2 hb hq (fun y hy => (hs.2.2 y hy).1) D hp.1.2]
  refine Finset.sum_congr rfl fun κ _ => congrArg (colour κ * ·) ?_
  rw [hfeq κ p (mem_iInter.1 hp.1.1 κ) hpos]
  unfold edgePull Diagram.edgeWedge
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _
    (Finset.prod_congr rfl fun t _ => ?_))
  by_cases ht : t.1 = (D.slotPair t).1
  · simp only [comp, if_pos ht]
  · simp only [comp, if_neg ht, kernelComponent]
    rw [heq _ _ (by rw [(hs.2.2 _ (hp.1.2 _)).1, (hs.2.2 _ (hp.1.2 _)).1]; exact (hp.2 hpos).ne ht)]

end StatementNotions.AxelrodSinger

end
