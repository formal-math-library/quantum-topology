/-
A change of a space with symmetric propagators has a primitive symmetric up to smooth forms.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceDifference.ExactSpace
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceDifference.Symmetric.LocalComparison
import Canon.Lemmas.FieldTheoryResults.BV.BlownGlue
import Canon.Lemmas.FieldTheoryResults.BV.SphereSlice
import Canon.Lemmas.FieldTheoryResults.BVBFV.SwapPairs
import Canon.FieldTheory.BVBFV.SymmetricPropagator

/-!
# The symmetric part of the primitive of a change

In dimension three let both propagators be symmetric up to smooth forms.  Then the symmetric part
of the primitive of the exact part has a smooth derivative near the interior of the diagonal, so it
is there smooth plus a derivative.  Half of the slice primitives of its readings, glued near the
diagonal, is a function whose derivative removes this derivative: a change exists whose primitive
is symmetric up to smooth forms at the interior of the diagonal.

## Main results

* `QuantisationTheory.BVBFV.exists_spaceChange_symmetricPrimitive`
-/

open Set Filter
open scoped Manifold ContDiff Topology InnerProductSpace
open Manifold Manifold.LocalCohomology FieldTheoryResults.BV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

section Pairs

variable {n q : ℕ} {P : PolarisedManifold n}

/-- The pairs of interior points form an open set. -/
theorem isOpen_interiorPairs : IsOpen {z : P.M × P.M |
    (𝓡∂ (n + 1)).IsInteriorPoint z.1 ∧ (𝓡∂ (n + 1)).IsInteriorPoint z.2} :=
  (((𝓡∂ (n + 1)).isOpen_interior (n := (∞ : WithTop ℕ∞)) (by simp)).preimage continuous_fst).inter
    (((𝓡∂ (n + 1)).isOpen_interior (n := (∞ : WithTop ℕ∞)) (by simp)).preimage continuous_snd)

/-- Over pairs of interior points the conditions on the parts are empty. -/
theorem vanishesOnParts_interiorPairs (η : P.PairForm q) : VanishesOnParts P
    {z : P.M × P.M | (𝓡∂ (n + 1)).IsInteriorPoint z.1 ∧ (𝓡∂ (n + 1)).IsInteriorPoint z.2} η :=
  ⟨fun z _ _ _ hm => absurd (isBoundaryPoint_incl P z)
      (((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 hm.1),
    fun z _ _ _ hm => absurd (isBoundaryPoint_incl P z)
      (((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 hm.2)⟩

/-- The transpose of a form smooth on a set is smooth on the exchanged set. -/
theorem isSmoothFormOn_transposeForm {O O' : Set (P.M × P.M)} {η : P.PairForm q} (hO : IsOpen O')
    (h : IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) O η)
    (hsub : ∀ z ∈ O', z.swap ∈ O) :
    IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) O' (transposeForm η) :=
  h.pullback hO (fun z _ => contMDiff_swap z) hsub

/-- The interior of the diagonal lies over a neighbourhood in the model space. -/
theorem range_mem_nhds_extChartAt {y : P.M} (hy : (𝓡∂ (n + 1)).IsInteriorPoint y) :
    range ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ∈
      𝓝 (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (y, y) (y, y)) := by
  rw [extChartAt_prod, ModelWithCorners.range_prod]
  exact prod_mem_nhds (mem_interior_iff_mem_nhds.1 ((𝓡∂ (n + 1)).isInteriorPoint_iff.1 hy |>
      interior_mono (extChartAt_target_subset_range y)))
    (mem_interior_iff_mem_nhds.1 ((𝓡∂ (n + 1)).isInteriorPoint_iff.1 hy |>
      interior_mono (extChartAt_target_subset_range y)))

/-- **Smooth continuations across the interior of the diagonal fit together.** -/
theorem exists_extension_diagonal {θ : P.PairForm q}
    (h : ∀ y : P.M, (𝓡∂ (n + 1)).IsInteriorPoint y → ∃ N, IsOpen N ∧ (y, y) ∈ N ∧
      ∃ σ : P.PairForm q, IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) N σ ∧
        ∀ z ∈ N, z.1 ≠ z.2 → θ z = σ z) :
    ∃ Q : P.PairForm q, (∀ y : P.M, (𝓡∂ (n + 1)).IsInteriorPoint y → ContDiffAt ℝ ∞
        (formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (y, y) Q)
        (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (y, y) (y, y))) ∧
      ∀ z : P.M × P.M, z.1 ≠ z.2 → Q z = θ z := by
  classical
  choose N hN hyN σ hσ he using h
  set Q : P.PairForm q := fun z =>
    if z.1 = z.2 then
      if hz : (𝓡∂ (n + 1)).IsInteriorPoint z.1 then σ z.1 hz z else 0
    else θ z
  refine ⟨Q, fun y hy => ?_, fun z hne => if_neg hne⟩
  have hU := (hN y hy).inter (isOpen_interiorPairs (P := P))
  have hQ : ∀ z ∈ N y hy ∩ {z : P.M × P.M |
      (𝓡∂ (n + 1)).IsInteriorPoint z.1 ∧ (𝓡∂ (n + 1)).IsInteriorPoint z.2}, Q z = σ y hy z := by
    rintro ⟨a, b⟩ ⟨hz, ha, -⟩
    rcases eq_or_ne a b with rfl | hne
    · rw [show Q (a, a) = σ a ha (a, a) from (if_pos rfl).trans (dif_pos ha)]
      exact eq_of_eq_offDiagonal ((hN a ha).inter (hN y hy))
        ((hσ a ha).mono inter_subset_left) ((hσ y hy).mono inter_subset_right)
        (fun w hw hw' => (he a ha w hw.1 hw').symm.trans (he y hy w hw.2 hw')) ⟨hyN a ha, hz⟩
    · exact (if_neg hne).trans (he y hy _ hz hne)
  exact (((hσ y hy).mono inter_subset_left).congr hU hQ (y, y) ⟨hyN y hy, hy, hy⟩).contDiffAt
    (range_mem_nhds_extChartAt hy)

/-- The tensor of two functions with supports in a set is supported in its square. -/
theorem tsupport_pairProduct_subset {φ ψ : P.M → ℝ} {U : Set P.M} (hφ : tsupport φ ⊆ U)
    (hψ : tsupport ψ ⊆ U) (a : ℝ) :
    tsupport (fun z : P.M × P.M => a * (φ z.1 * ψ z.2)) ⊆ U ×ˢ U := by
  refine (closure_minimal (fun z hz => ?_) ((isClosed_tsupport φ).prod (isClosed_tsupport ψ))).trans
    (prod_mono hφ hψ)
  simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hz
  exact ⟨subset_tsupport φ hz.2.1, subset_tsupport ψ hz.2.2⟩

/-- **Functions of the charts glue to one near the interior of the diagonal, up to a factor.** -/
theorem exists_diagonal_glue {ι : Type} [Fintype ι] {U : ι → Set P.M} (hU : ∀ i, IsOpen (U i))
    (hcover : ⋃ i, U i = univ) {b : ι → P.PairForm q}
    (hb : ∀ i, IsAdmissible P (U i ×ˢ U i) (b i)) (a : ℝ) :
    ∃ f : P.PairForm q, IsAdmissible P univ f ∧
      ∀ (y : P.M) (β : P.PairForm q),
        (∀ i, y ∈ U i → ∃ O, IsOpen O ∧ (y, y) ∈ O ∧ ∃ s : P.PairForm q,
          IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) O s ∧
            ∀ z ∈ O, z.1 ≠ z.2 → b i z = β z + s z) →
        ∃ N, IsOpen N ∧ (y, y) ∈ N ∧ ∃ s : P.PairForm q,
          IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) N s ∧
            ∀ z ∈ N, z.1 ≠ z.2 → f z = (a • β + s) z := by
  classical
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ (n + 1)) isClosed_univ U hU
    hcover.ge
  have hψ : ∀ i, ∃ ψ : P.M → ℝ, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ ψ ∧ tsupport ψ ⊆ U i ∧
      ∀ x ∈ tsupport (χ i), ∀ᶠ x' in 𝓝 x, ψ x' = 1 := fun i => by
    obtain ⟨g, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡∂ (n + 1))
      (n := (⊤ : ℕ∞)) (hU i).isClosed_compl (isClosed_tsupport (χ i))
      (disjoint_left.2 fun _ h h' => h (hχ i h'))
    refine ⟨g, g.contMDiff, fun x hx => ?_, fun x hx => eventually_nhdsSet_iff_forall.1 h1 x hx⟩
    by_contra hxU
    exact (notMem_tsupport_iff_eventuallyEq.2 (eventually_nhdsSet_iff_forall.1 h0 x hxU)) hx
  choose ψ hψs hψU hψ1 using hψ
  set c : ι → P.M × P.M → ℝ := fun i z => a * (χ i z.1 * ψ i z.2)
  have hc : ∀ i, ContMDiff ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) 𝓘(ℝ) ∞ (c i) := fun i =>
    contMDiff_const.mul (((χ i).contMDiff.comp contMDiff_fst).mul ((hψs i).comp contMDiff_snd))
  have hzero : IsAdmissible P univ (0 : P.PairForm q) :=
    IsRegular.isAdmissible ⟨isSmoothFormOn_zero,
      vanishesOnParts_iff.2 ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩⟩
  refine ⟨∑ i, fun z => c i z • b i z,
    Finset.sum_induction (p := IsAdmissible P univ) (fun i => fun z => c i z • b i z)
      (fun _ _ h h' => h.add h') hzero fun i _ => (hb i).fun_smul ((hU i).prod (hU i)) (hc i)
        (tsupport_pairProduct_subset (hχ i) (hψU i) a), fun y β hy => ?_⟩
  have hloc : ∀ i, ∃ O, IsOpen O ∧ (y, y) ∈ O ∧ ∃ s : P.PairForm q,
      IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) O s ∧
        ∀ z ∈ O, (z.1 ≠ z.2 → c i z • b i z = (a * χ i z.1) • β z + s z) := fun i => by
    by_cases hyi : y ∈ tsupport (χ i)
    · obtain ⟨O, hO, hyO, s, hs, he⟩ := hy i (hχ i hyi)
      obtain ⟨A, hA1, hA, hyA⟩ := eventually_nhds_iff.1 (hψ1 i y hyi)
      refine ⟨O ∩ Prod.snd ⁻¹' A, hO.inter (hA.preimage continuous_snd), ⟨hyO, hyA⟩,
        fun z => c i z • s z,
        (hs.mono fun _ hz => hz.1.1).fun_smul (hc i) (subset_univ _), fun z hz hne => ?_⟩
      rw [he z hz.1 hne, smul_add]
      simp only [c, hA1 z.2 hz.2, mul_one]
    · refine ⟨Prod.fst ⁻¹' (tsupport (χ i))ᶜ,
        (isClosed_tsupport _).isOpen_compl.preimage continuous_fst, hyi, 0,
        isSmoothFormOn_zero, fun z hz _ => ?_⟩
      have h0 : χ i z.1 = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [c, h0]
  choose O hO hyO s hs he using hloc
  refine ⟨⋂ i, O i, isOpen_iInter_of_finite hO, mem_iInter.2 hyO, ∑ i, s i,
    isSmoothFormOn_sum _ fun i _ => (hs i).mono (iInter_subset O i), fun z hz hne => ?_⟩
  have hsum : ∑ i, χ i z.1 = 1 := by
    rw [← finsum_eq_sum_of_fintype]
    exact χ.sum_eq_one (mem_univ _)
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply]
  rw [Finset.sum_congr rfl fun i _ => he i z (mem_iInter.1 hz i) hne, Finset.sum_add_distrib,
    ← Finset.sum_smul, ← Finset.mul_sum, hsum, mul_one]

end Pairs

section Change

variable {P : PolarisedManifold 2}

/-- **The symmetric part of a form with smooth derivative is symmetric up to a derivative.** -/
theorem exists_symmetric_correction {μ : P.PairForm 1} (hμ : IsAdmissible P univ μ)
    {τ : P.PairForm 2}
    (hτ : IsSmoothFormOn ((𝓡∂ 3).prod (𝓡∂ 3))
      {z : P.M × P.M | (𝓡∂ 3).IsInteriorPoint z.1 ∧ (𝓡∂ 3).IsInteriorPoint z.2} τ)
    (hd : ∀ z : P.M × P.M, (𝓡∂ 3).IsInteriorPoint z.1 → (𝓡∂ 3).IsInteriorPoint z.2 →
      z.1 ≠ z.2 → Manifold.extDeriv ((𝓡∂ 3).prod (𝓡∂ 3)) (μ + transposeForm μ) z = τ z) :
    ∃ f : P.PairForm 0, IsAdmissible P univ f ∧ ∃ Q : P.PairForm 1,
      (∀ y : P.M, (𝓡∂ 3).IsInteriorPoint y → ContDiffAt ℝ ∞
        (formInChartB ((𝓡∂ 3).prod (𝓡∂ 3)) (y, y) Q)
        (extChartAt ((𝓡∂ 3).prod (𝓡∂ 3)) (y, y) (y, y))) ∧
      ∀ z : P.M × P.M, z.1 ≠ z.2 → ∀ w,
        Q z w = (μ + Manifold.extDeriv ((𝓡∂ 3).prod (𝓡∂ 3)) f) z w +
          (μ + Manifold.extDeriv ((𝓡∂ 3).prod (𝓡∂ 3)) f) z.swap fun i => ((w i).2, (w i).1) := by
  classical
  set II := (𝓡∂ 3).prod (𝓡∂ 3)
  set δ := μ + transposeForm μ with hδ
  have hδs : IsSmoothOnTwoPointsIn P univ δ := hμ.smooth.add (isSmoothOnTwoPointsIn_univ_iff.2
    (isSmoothOnTwoPoints_transposeForm (isSmoothOnTwoPointsIn_univ_iff.1 hμ.smooth)))
  -- the charts
  have hR : ∀ x : P.M, ∃ R, IsChartRadius P univ x R := fun x =>
    exists_isChartRadius isOpen_univ (mem_univ _)
  choose R hR using hR
  obtain ⟨T, hT⟩ := CompactSpace.elim_nhds_subcover (fun x : P.M => chartBox P x (R x / 2))
    fun x => isOpen_chartBox.mem_nhds
      ⟨mem_extChartAt_source x, Metric.mem_ball_self (half_pos (hR x).pos)⟩
  set ε : P.M → ℝ := fun x => min 1 (R x / 2 / (‖extChartAt (𝓡∂ 3) x x‖ + R x / 2 + 1))
  have hε : ∀ x, 0 < ε x := fun x =>
    lt_min one_pos (div_pos (half_pos (hR x).pos)
      (by linarith [norm_nonneg (extChartAt (𝓡∂ 3) x x), (hR x).pos]))
  have hfit : ∀ x, R x / 2 + (‖extChartAt (𝓡∂ 3) x x‖ + R x / 2) * ε x ≤ R x := fun x => by
    have hp := (hR x).pos
    have h0 := norm_nonneg (extChartAt (𝓡∂ 3) x x)
    have h := (le_div_iff₀ (by linarith)).1
      (min_le_right 1 (R x / 2 / (‖extChartAt (𝓡∂ 3) x x‖ + R x / 2 + 1)))
    nlinarith [(hε x).le]
  choose F hF hFe using hδs.2
  set u₀ : Coord 2 := EuclideanSpace.single 0 1
  set v : Coord 2 := EuclideanSpace.single 1 1
  have hu : ‖u₀‖ = 1 := by simp [u₀]
  have hv : ⟪v, u₀⟫_ℝ = 0 := by simp [u₀, v, EuclideanSpace.inner_single_left]
  have hv0 : v ≠ 0 := fun h => by simpa [v] using congrArg norm h
  set b : (x : T) → P.PairForm 0 := fun x =>
    chartPrimitive (ε x.1) (sliceReading (F x.1)) u₀ v P x.1
  have hb : ∀ x : T, IsAdmissible P (chartBox P x.1 (R x.1 / 2) ×ˢ chartBox P x.1 (R x.1 / 2))
      (b x) := fun x => isAdmissible_chartPrimitive (hε x.1) ((min_le_left _ _).trans one_le_two)
    (contDiffOn_sliceReading (min_le_left _ _) (hR x.1).target (hfit x.1) (hF x.1)) hu hv hv0
  obtain ⟨f, hf, hglue⟩ := exists_diagonal_glue (P := P)
    (U := fun x : T => chartBox P x.1 (R x.1 / 2)) (fun _ => isOpen_chartBox)
    (eq_univ_of_forall fun y => by
      have h : y ∈ ⋃ x ∈ T, chartBox P x (R x / 2) := hT ▸ mem_univ y
      simpa using h) hb (-(1 / 2))
  refine ⟨f, hf, ?_⟩
  suffices hω : ∀ y : P.M, (𝓡∂ 3).IsInteriorPoint y → ∃ N, IsOpen N ∧ (y, y) ∈ N ∧
      ∃ σ : P.PairForm 1, IsSmoothFormOn II N σ ∧ ∀ z ∈ N, z.1 ≠ z.2 →
        ((μ + Manifold.extDeriv II f) + transposeForm (μ + Manifold.extDeriv II f)) z = σ z by
    obtain ⟨Q, hQ, hQe⟩ := exists_extension_diagonal (P := P) hω
    refine ⟨Q, hQ, fun z hne w => ?_⟩
    rw [hQe z hne]
    exact congrArg (_ + ·) (transposeForm_apply _ z w)
  intro y hy
  set V := {z : P.M × P.M | (𝓡∂ 3).IsInteriorPoint z.1 ∧ (𝓡∂ 3).IsInteriorPoint z.2}
  have hV : IsOpen V := isOpen_interiorPairs
  obtain ⟨O, hO, hyO, hOV, σ, hσ, β, hβ, he⟩ := exists_splitsOn_nhd (δ := δ) (τ := τ) hV
    ⟨hδs.mono (subset_univ _), vanishesOnParts_interiorPairs δ⟩
    ⟨hτ, vanishesOnParts_interiorPairs τ⟩ (fun z hz hne => hd z hz.1 hz.2 hne)
    (fun _ _ _ _ _ hF' σ' _ _ => hasExactSlices_of_ne (by norm_num) hF' (δ - σ')) (y, y) ⟨hy, hy⟩
  obtain ⟨N₀, hN₀, hyN₀, s, hs, hfs⟩ := hglue y β fun x hx =>
    exists_smooth_chartPrimitive_sub (hε x.1) hu hv hv0 hx hy hO hyO hσ.smooth hβ.smooth he
      (hF x.1) (hFe x.1)
  set N := (O ∩ N₀) ∩ Prod.swap ⁻¹' (O ∩ N₀)
  have hN : IsOpen N := (hO.inter hN₀).inter ((hO.inter hN₀).preimage continuous_swap)
  have hswap : ∀ z ∈ N, z.swap ∈ N := fun z hz => ⟨hz.2, by simpa using hz.1⟩
  have hσN : IsSmoothFormOn II N σ := hσ.smooth.mono fun _ hz => hz.1.1
  have hsN : IsSmoothFormOn II N (Manifold.extDeriv II s) :=
    (hs.mono fun _ hz => hz.1.2).extDeriv hN
  refine ⟨N, hN, ⟨⟨hyO, hyN₀⟩, hyO, hyN₀⟩, ((1 / 2 : ℝ) • σ + Manifold.extDeriv II s) +
    transposeForm ((1 / 2 : ℝ) • σ + Manifold.extDeriv II s),
    ((hσN.smul _).add hsN).add (isSmoothFormOn_transposeForm hN ((hσN.smul _).add hsN) hswap),
    fun z hz hne => ?_⟩
  have hdf : ∀ p ∈ N, p.1 ≠ p.2 → ∀ w, Manifold.extDeriv II f p w =
      -(1 / 2) * ((μ p w + μ p.swap fun i => ((w i).2, (w i).1)) - σ p w) +
        Manifold.extDeriv II s p w := by
    intro p hp hpne w
    have hβN : IsSmoothFormOn II (N ∩ {z : P.M × P.M | z.1 ≠ z.2}) β :=
      hβ.smooth.1.mono fun q hq => ⟨hq.1.1.1, hq.2⟩
    have hsN' : IsSmoothFormOn II (N ∩ {z : P.M × P.M | z.1 ≠ z.2}) s :=
      hs.mono fun q hq => hq.1.1.2
    have hU : IsOpen (N ∩ {z : P.M × P.M | z.1 ≠ z.2}) := isOpen_inter_offDiagonal hN
    rw [extDeriv_congr_of_eqOn hU (fun q hq => hfs q hq.1.1.2 hq.2) ⟨hp, hpne⟩,
      (hβN.smul (-(1 / 2))).extDeriv_add hsN' (x := p) ⟨hp, hpne⟩, Manifold.extDeriv_smul]
    have h := DFunLike.congr_fun (he p hp.1.1 hpne) w
    have h' : μ p w + transposeForm μ p w = σ p w + Manifold.extDeriv II β p w := h
    rw [transposeForm_apply] at h'
    show -(1 / 2) * Manifold.extDeriv II β p w + Manifold.extDeriv II s p w = _
    rw [show Manifold.extDeriv II β p w =
      (μ p w + μ p.swap fun i => ((w i).2, (w i).1)) - σ p w by linarith]
  refine ContinuousAlternatingMap.ext fun w => ?_
  show μ z w + Manifold.extDeriv II f z w + transposeForm (μ + Manifold.extDeriv II f) z w =
    1 / 2 * σ z w + Manifold.extDeriv II s z w +
      transposeForm ((1 / 2 : ℝ) • σ + Manifold.extDeriv II s) z w
  rw [transposeForm_apply, transposeForm_apply]
  show μ z w + Manifold.extDeriv II f z w + ((μ z.swap fun i => ((w i).2, (w i).1)) +
      Manifold.extDeriv II f z.swap fun i => ((w i).2, (w i).1)) =
    1 / 2 * σ z w + Manifold.extDeriv II s z w +
      (1 / 2 * (σ z.swap fun i => ((w i).2, (w i).1)) +
        Manifold.extDeriv II s z.swap fun i => ((w i).2, (w i).1))
  rw [hdf z hz hne w, hdf z.swap (hswap z hz) (Ne.symm hne) (fun i => ((w i).2, (w i).1))]
  show _ + _ + (_ + (-(1 / 2) * (((μ z.swap fun i => ((w i).2, (w i).1)) + μ z w) - _) + _)) = _
  ring

variable {m : ℕ} {P : PolarisedManifold (m + 1)} {W W' : ResidualSpace P} {e : W.Res ≃ W'.Res}

/-- **A change whose primitive is symmetric up to smooth forms.**  For symmetric propagators in
dimension three its sum with its transpose extends smoothly to the interior of the diagonal. -/
theorem exists_spaceChange_symmetricPrimitive (h : IsSameComplex W W' e) :
    ∃ D : SpaceChange W W' e, m + 1 = 2 → IsSymmetricUpToSmooth W.propagator →
      IsSymmetricUpToSmooth W'.propagator → ∃ Q : P.PairForm m,
        (∀ y : P.M, (𝓡∂ (m + 1 + 1)).IsInteriorPoint y → ContDiffAt ℝ ∞
          (formInChartB ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) (y, y) Q)
          (extChartAt ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) (y, y) (y, y))) ∧
        ∀ y : P.M × P.M, y.1 ≠ y.2 → ∀ w, Q y w = D.exactPrimitive y w +
          D.exactPrimitive y.swap fun i => ((w i).2, (w i).1) := by
  obtain ⟨D⟩ := nonempty_spaceChange h
  by_cases hall : m + 1 = 2 ∧ IsSymmetricUpToSmooth W.propagator ∧
      IsSymmetricUpToSmooth W'.propagator
  swap
  · exact ⟨D, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hall⟩
  obtain ⟨hm, ⟨S, hS, hSe⟩, S', hS', hS'e⟩ := hall
  obtain rfl : m = 1 := by omega
  set II := (𝓡∂ 3).prod (𝓡∂ 3)
  set μ := D.exactPrimitive
  set M₀ := firstSum W D.a W.chiDual + secondSum W (fun r => W.chi r + changeFormA D.a r) D.b
  have hM : IsSmoothFormOn II univ M₀ :=
    ((isSmoothForm_productSum _ _ _ _).isSmoothFormOn univ).add
      ((isSmoothForm_productSum _ _ _ _).isSmoothFormOn univ)
  have hMT : IsSmoothFormOn II univ (transposeForm M₀) :=
    isSmoothFormOn_transposeForm isOpen_univ hM fun _ _ => mem_univ _
  have hμ : IsAdmissible P univ μ := D.isAdmissible_exactPrimitive
  have hsym : ∀ (W₀ : ResidualSpace P) (S₀ : P.PairForm 2),
      (∀ x : P.M, (𝓡∂ 3).IsInteriorPoint x →
        ContDiffAt ℝ ∞ (formInChartB II (x, x) S₀) (extChartAt II (x, x) (x, x))) →
      (∀ x : P.M × P.M, x.1 ≠ x.2 → ∀ w, S₀ x w = W₀.propagator x w -
        (-1) ^ (2 + 1) * W₀.propagator x.swap fun i => ((w i).2, (w i).1)) →
      (∀ x : P.M × P.M, x.1 ≠ x.2 → S₀ x = (W₀.propagator + transposeForm W₀.propagator) x) ∧
      IsSmoothFormOn II
        {z : P.M × P.M | (𝓡∂ 3).IsInteriorPoint z.1 ∧ (𝓡∂ 3).IsInteriorPoint z.2} S₀ := by
    intro W₀ S₀ h1 h2
    have he : ∀ x : P.M × P.M, x.1 ≠ x.2 →
        S₀ x = (W₀.propagator + transposeForm W₀.propagator) x := fun x hne => by
      refine ContinuousAlternatingMap.ext fun w => ?_
      show S₀ x w = W₀.propagator x w + transposeForm W₀.propagator x w
      rw [h2 x hne w, transposeForm_apply]
      ring
    refine ⟨he, fun z hz => ?_⟩
    rcases eq_or_ne z.1 z.2 with heq | hne
    · obtain ⟨x, x'⟩ := z
      obtain rfl : x = x' := heq
      exact (h1 x hz.1).contDiffWithinAt
    · have hp := (isAdmissible_propagator W₀).smooth.1
      have hsm : IsSmoothFormOn II ((univ : Set (P.M × P.M)) ∩ {z | z.1 ≠ z.2})
          (W₀.propagator + transposeForm W₀.propagator) :=
        hp.add (isSmoothFormOn_transposeForm (isOpen_inter_offDiagonal isOpen_univ) hp
          fun p hp' => ⟨mem_univ _, Ne.symm hp'.2⟩)
      exact hsm.congr (isOpen_inter_offDiagonal isOpen_univ) (fun p hp' => he p hp'.2) z
        ⟨mem_univ z, hne⟩
  obtain ⟨hSeq, hSs⟩ := hsym W S hS hSe
  obtain ⟨hS'eq, hS's⟩ := hsym W' S' hS' hS'e
  obtain ⟨f, hf, Q, hQ, hQe⟩ := exists_symmetric_correction hμ
      (τ := S' - S - (M₀ + transposeForm M₀))
    ((hS's.sub hSs).sub ((hM.add hMT).mono (subset_univ _))) fun z _ _ hne => by
      have hz : z ∈ (univ : Set (P.M × P.M)) ∩ {z | z.1 ≠ z.2} := ⟨mem_univ z, hne⟩
      have hz' : z.swap ∈ (univ : Set (P.M × P.M)) ∩ {z | z.1 ≠ z.2} := ⟨mem_univ _, Ne.symm hne⟩
      rw [hμ.smooth.1.extDeriv_add (isSmoothFormOn_transposeForm
        (isOpen_inter_offDiagonal isOpen_univ) hμ.smooth.1
        fun p hp' => ⟨mem_univ _, Ne.symm hp'.2⟩) hz, extDeriv_transposeForm (hμ.smooth.1 _ hz')]
      refine ContinuousAlternatingMap.ext fun w => ?_
      show Manifold.extDeriv II μ z w + transposeForm (Manifold.extDeriv II μ) z w =
        S' z w - S z w - (M₀ z w + transposeForm M₀ z w)
      rw [hSeq z hne, hS'eq z hne]
      show _ = (W'.propagator z w + transposeForm W'.propagator z w) -
        (W.propagator z w + transposeForm W.propagator z w) - (M₀ z w + transposeForm M₀ z w)
      rw [transposeForm_apply, transposeForm_apply, transposeForm_apply, transposeForm_apply]
      have e1 : W'.propagator z w - W.propagator z w = M₀ z w + Manifold.extDeriv II μ z w :=
        DFunLike.congr_fun (D.propagator_sub_eq hne) w
      have e2 : W'.propagator z.swap (fun i => ((w i).2, (w i).1)) -
          W.propagator z.swap (fun i => ((w i).2, (w i).1)) =
            M₀ z.swap (fun i => ((w i).2, (w i).1)) +
              Manifold.extDeriv II μ z.swap fun i => ((w i).2, (w i).1) :=
        DFunLike.congr_fun (D.propagator_sub_eq (z := z.swap) (Ne.symm hne))
          fun i => ((w i).2, (w i).1)
      linarith
  have hdd : ∀ z : P.M × P.M, z.1 ≠ z.2 →
      Manifold.extDeriv II (D.lam + Manifold.extDeriv II f) z = Manifold.extDeriv II D.lam z :=
    fun z hne => by
      have hz : z ∈ (univ : Set (P.M × P.M)) ∩ {z | z.1 ≠ z.2} := ⟨mem_univ z, hne⟩
      rw [D.admissible.smooth.1.extDeriv_add (hf.extDeriv isOpen_univ).smooth.1 hz,
        extDeriv_extDeriv_apply (isOpen_inter_offDiagonal isOpen_univ) hf.smooth.1 hz, add_zero]
  refine ⟨⟨D.a, D.b, D.lam + Manifold.extDeriv II f, D.admissible.add (hf.extDeriv isOpen_univ),
    D.chi_eq, D.chiDual_eq, fun z hne => ?_⟩, fun _ _ _ => ⟨Q, hQ, fun z hne w => ?_⟩⟩
  · rw [hdd z hne]
    exact D.propagator_sub z hne
  · rw [hQe z hne w]
    show D.lam z w - middleSum W D.a D.b z w + Manifold.extDeriv II f z w +
        ((D.lam z.swap fun i => ((w i).2, (w i).1)) -
          (middleSum W D.a D.b z.swap fun i => ((w i).2, (w i).1)) +
          Manifold.extDeriv II f z.swap fun i => ((w i).2, (w i).1)) =
      D.lam z w + Manifold.extDeriv II f z w - middleSum W D.a D.b z w +
        ((D.lam z.swap fun i => ((w i).2, (w i).1)) +
          (Manifold.extDeriv II f z.swap fun i => ((w i).2, (w i).1)) -
          middleSum W D.a D.b z.swap fun i => ((w i).2, (w i).1))
    ring

end Change

end QuantisationTheory.BVBFV

end
