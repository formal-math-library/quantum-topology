/-
The conjugated linearisation as a bounded operator between the weighted spaces of an atlas.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Global.Bounds

/-!
# The conjugated linearisation on the weighted spaces

In a window the operator `y^{1-λ} exp (-f) L exp f y^λ` is read by the frame from the symbols and
from `y` times the zero order term of the conjugated system, so its coefficients are bounded
although `df` need not be.  On an atlas whose regions lie in windows it is thus a bounded operator
`y^λ H¹₀ → y^{λ-1} L²`.

## Main results

* `KapustinWitten.IsWindow.exists_clm_eq_smul_shifted`: the bounded coefficients in a window.
* `KapustinWitten.exists_isShiftedLinearisationOn`: the operator.
-/

open Set MeasureTheory Filter Topology NahmPole
open scoped Manifold ContDiff Bundle ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- The shift keeps the values in the span of the Lie algebra. -/
theorem IsLieJet.shiftJet {j : OneJet 𝔸 × OneJet 𝔸} (h : IsLieJet G j) (θ : Fin 4 → ℝ) :
    IsLieJet G (shiftJet θ j.1, shiftJet θ j.2) :=
  ⟨h.1, fun μ ν => ⟨add_mem (h.2 μ ν).1 (Submodule.smul_mem _ _ (h.1 ν).1),
    add_mem (h.2 μ ν).2 (Submodule.smul_mem _ _ (h.1 ν).2)⟩⟩

variable [IsManifold (𝓡∂ 4) ∞ W] [FiniteDimensional ℝ 𝔸]
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {F : Fields P} {f : W → ℝ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {inc : V →ₗ[ℝ] 𝔸} {proj : 𝔸 →ₗ[ℝ] V} {lam : ℝ}

/-- In a window, on jets with values in the Lie algebra, the operator
`y^{1-λ} exp (-f) L exp f y^λ` has continuous bounded coefficients where `y > 0`. -/
theorem IsWindow.exists_clm_eq_smul_shifted
    (hinc : LinearMap.range inc = Submodule.span ℝ (Gauge.lieAlgebra G))
    (hproj : ∀ X, proj (inc X) = X)
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (hf : IsInteriorSmooth f) {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} {i : P.ι}
    {O : Set Coord} (hwin : IsWindow g o F f inc proj lam φ i O) :
    ∃ Λ : Coord → OneJet 𝔸 × OneJet 𝔸 →L[ℝ] Target 𝔸, ContinuousOn Λ (O ∩ {z | 0 < z 3}) ∧
      (∃ C, ∀ z ∈ O ∩ {z | 0 < z 3}, ‖Λ z‖ ≤ C) ∧
      ∀ z ∈ O ∩ {z | 0 < z 3}, ∀ j, IsLieJet G j → Λ z j = z 3 ^ (1 - lam) •
        linearization g F φ i z (shiftJet (chartGrad φ f z) (unweight lam (z 3) j.1),
          shiftJet (chartGrad φ f z) (unweight lam (z 3) j.2)) := by
  obtain ⟨⟨hφ, hi, -⟩, L, hL, hOL, hLd, e, u, v, h, ⟨B, hB⟩, -⟩ := hwin
  obtain ⟨-, hN, hV, -⟩ := h.contDiffOn_frame inc proj
  set K := L ∩ {z : Coord | 0 ≤ z 3}
  have hK : IsCompact K := hL.inter_right (isClosed_le continuous_const (continuous_apply 3))
  set R := O ∩ {z : Coord | 0 < z 3}
  have hRK : R ⊆ K := fun z hz => ⟨hOL hz.1, (show (0 : ℝ) < z 3 from hz.2).le⟩
  have hRd : R ⊆ domain φ := hRK.trans hLd
  -- the values and derivatives of a weighted jet, without the weight
  let P₀ : OneJet 𝔸 × OneJet 𝔸 →L[ℝ] (Fin 4 → 𝔸) × (Fin 4 → 𝔸) :=
    (ContinuousLinearMap.fst ℝ _ _).prodMap (ContinuousLinearMap.fst ℝ _ _)
  let P₁ : Fin 4 → OneJet 𝔸 × OneJet 𝔸 →L[ℝ] (Fin 4 → 𝔸) × (Fin 4 → 𝔸) := fun μ =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => Fin 4 → 𝔸) μ).comp
      (ContinuousLinearMap.snd ℝ _ _)).prodMap
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => Fin 4 → 𝔸) μ).comp
      (ContinuousLinearMap.snd ℝ _ _)) + (if μ = 3 then lam else 0) • P₀
  set N := frameReading e u v proj
  set N' := fderivWithin ℝ N (domain φ)
  set β := shiftedZero g F f φ i e u v inc proj
  set S₁ : Coord → OneJet 𝔸 × OneJet 𝔸 →L[ℝ] Blocks V := fun z =>
    ∑ μ, (frameSymbol e μ z).comp
      ((N z).comp (P₁ μ) + z 3 • (N' z (Pi.single μ 1)).comp P₀)
  set S₀ : Coord → OneJet 𝔸 × OneJet 𝔸 →L[ℝ] Blocks V := fun z => (N z).comp P₀
  set FV := frameValue e u v inc
  have hNc : ContinuousOn S₁ K := by
    refine continuousOn_finsetSum _ fun μ _ =>
      ((h.contDiffOn_frameSymbol (V := V) μ).continuousOn.mono hLd).clm_comp
        (((hN.continuousOn.mono hLd).clm_comp continuousOn_const).add ?_)
    exact (continuous_apply 3).continuousOn.smul (((((hN.fderivWithin (uniqueDiffOn_domain φ)
      (m := ∞) le_rfl).continuousOn).mono hLd).clm_apply continuousOn_const).clm_comp
      continuousOn_const)
  have hN₀ : ContinuousOn S₀ K := (hN.continuousOn.mono hLd).clm_comp continuousOn_const
  have hβ : ContinuousOn β R := by
    have hR' : R ⊆ domain φ ∩ {z | 0 < z 3} := fun z hz => ⟨hRd hz, hz.2⟩
    refine ((h.contDiffOn_frameZero (inc := inc) (proj := proj) F hφ hi).continuousOn.mono hR').add
      (continuousOn_finsetSum (f := fun μ z => chartGrad φ f z μ • frameSymbol (V := V) e μ z) _
        fun μ _ => ?_)
    exact (((hf.contDiffOn_chartGrad hφ.1 μ).continuousOn).mono hR').smul
      ((h.contDiffOn_frameSymbol (V := V) μ).continuousOn.mono hRd)
  refine ⟨fun z => (FV z).comp (S₁ z + (z 3 • β z).comp (S₀ z)),
    (hV.continuousOn.mono hRd).clm_comp ((hNc.mono hRK).add
      (((continuous_apply 3).continuousOn.smul hβ).clm_comp (hN₀.mono hRK))), ?_,
    fun z hz j hj => ?_⟩
  · obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn (hV.continuousOn.mono hLd)
    obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn hNc
    obtain ⟨C₃, hC₃⟩ := hK.exists_bound_of_continuousOn hN₀
    refine ⟨C₁ * (C₂ + B * C₃), fun z hz => ?_⟩
    have hy : (0 : ℝ) < z 3 := hz.2
    have hzK := hRK hz
    have hyβ : ‖z 3 • β z‖ ≤ B := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hy]
      exact hB z hz.1 hy
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hC₁ z hzK)
      ((norm_add_le _ _).trans (add_le_add (hC₂ z hzK) ?_)) (norm_nonneg _)
      ((norm_nonneg _).trans (hC₁ z hzK)))
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hyβ (hC₃ z hzK)
      (norm_nonneg _) ((norm_nonneg _).trans hyβ))
  have hy : (0 : ℝ) < z 3 := hz.2
  have hzd := hRd hz
  set θ := chartGrad φ f z
  set J : OneJet 𝔸 × OneJet 𝔸 :=
    (shiftJet θ (unweight lam (z 3) j.1), shiftJet θ (unweight lam (z 3) j.2))
  have hJ : IsLieJet G J := (hj.unweight lam (z 3)).shiftJet θ
  have hN' : N' z = fderiv ℝ N z := fderivWithin_of_mem_nhds
    (mem_of_superset ((isOpen_domain_inter_pos φ).mem_nhds ⟨hzd, hy⟩) inter_subset_left)
  set p : (Fin 4 → 𝔸) × (Fin 4 → 𝔸) := z 3 ^ lam • P₀ j
  set q : Fin 4 → (Fin 4 → 𝔸) × (Fin 4 → 𝔸) := fun μ => z 3 ^ (lam - 1) • P₁ μ j + θ μ • p
  have hpq : J = ((p.1, fun μ => (q μ).1), (p.2, fun μ => (q μ).2)) := rfl
  have hsys := h.frameSystem_reading (i := i) F hinc hproj hlie hzd hy (p := p)
    (fun ν => ⟨(hJ.1 ν).1, (hJ.1 ν).2⟩) (q := q) fun μ ν => ⟨(hJ.2 μ ν).1, (hJ.2 μ ν).2⟩
  rw [← hpq] at hsys
  have hval : linearization g F φ i z J ∈ equationValues G :=
    linearization_mem _ hlie _ _ (fun μ => (connectionIn_higgsIn_mem F φ i z μ).1)
      (fun μ => (connectionIn_higgsIn_mem F φ i z μ).2) hJ.1 hJ.2
  rw [← h.frameValue_frameValueInv hinc hproj hzd hval, ← hsys, ← map_smul,
    ContinuousLinearMap.comp_apply]
  refine congrArg (FV z) ?_
  have e1 : ∀ X : Blocks V, z 3 ^ (1 - lam) • z 3 ^ (lam - 1) • X = X := fun X => by
    rw [smul_smul, ← Real.rpow_add hy, show 1 - lam + (lam - 1) = (0 : ℝ) by ring, Real.rpow_zero,
      one_smul]
  have e2 : ∀ X : Blocks V, z 3 ^ (1 - lam) • z 3 ^ lam • X = z 3 • X := fun X => by
    rw [smul_smul, ← Real.rpow_add hy, sub_add_cancel, Real.rpow_one]
  have e3 : ∀ (r : ℝ) (X : Blocks V),
      z 3 ^ (1 - lam) • r • z 3 ^ lam • X = z 3 • r • X := fun r X => by
    rw [smul_comm (z 3 ^ (1 - lam)) r, e2, smul_comm]
  simp only [S₁, S₀, β, shiftedZero, q, p, θ, hN', N, _root_.add_apply, _root_.smul_apply,
    _root_.sum_apply, ContinuousLinearMap.comp_apply, map_add, map_smul, smul_add,
    Finset.smul_sum, Finset.sum_add_distrib, e1, e2, e3]
  abel

/-- **The conjugated linearisation is a bounded operator between the weighted spaces of an atlas
whose regions lie in windows.** -/
theorem exists_isShiftedLinearisationOn [CompleteSpace 𝔸]
    (hinc : LinearMap.range inc = Submodule.span ℝ (Gauge.lieAlgebra G))
    (hproj : ∀ X, proj (inc X) = X)
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (hf : IsInteriorSmooth f) (𝒱 : Atlas P o) (lam : ℝ)
    (hwin : ∀ c, ∃ O, IsWindow g o F f inc proj lam (𝒱.chart c) (𝒱.triv c) O ∧ 𝒱.region c ⊆ O) :
    ∃ T : EdgeSobolev 𝒱 lam →L[ℝ] EdgeLebesgue 𝒱 (lam - 1),
      IsShiftedLinearisationOn g F f T := by
  choose O hO hRO using hwin
  choose Λ hΛc hΛb hΛ using fun c => (hO c).exists_clm_eq_smul_shifted hinc hproj hlie hf
  have hR : ∀ c, 𝒱.region c ⊆ O c ∩ {z | 0 < z 3} := fun c z hz => ⟨hRO c hz, hz.2⟩
  have hbound : ∀ c, ∃ Tc : Lp (OneJet 𝔸 × OneJet 𝔸) 2 (volume.restrict (𝒱.region c)) →L[ℝ]
      Lp (Target 𝔸) 2 (volume.restrict (𝒱.region c)),
      ∀ u, Tc u =ᵐ[volume.restrict (𝒱.region c)] fun z => Λ c z (u z) := by
    intro c
    obtain ⟨C, hC⟩ := hΛb c
    exact exists_clm_Lp_of_bound
      (((hΛc c).mono (hR c)).aestronglyMeasurable (𝒱.isOpen_region c).measurableSet)
      ((ae_restrict_iff' (𝒱.isOpen_region c).measurableSet).2
        (Eventually.of_forall fun z hz => hC z (hR c hz)))
  choose Tc hTc using hbound
  set S := (ContinuousLinearMap.pi fun c => (Tc c).comp (ContinuousLinearMap.proj c)).comp
    (edgeSobolevSubmodule 𝒱 lam).subtypeL
  set L := fun (c : Fin 𝒱.size) (z : Coord) (j : OneJet 𝔸 × OneJet 𝔸) => z 3 ^ (1 - lam) •
    linearization g F (𝒱.chart c) (𝒱.triv c) z
      (shiftJet (chartGrad (𝒱.chart c) f z) (unweight lam (z 3) j.1),
        shiftJet (chartGrad (𝒱.chart c) f z) (unweight lam (z 3) j.2))
    with hL
  -- the values of `S` are those of the conjugated linearisation
  have hval : ∀ (w : edgeSobolevSubmodule 𝒱 lam) c, S w c =ᵐ[volume.restrict (𝒱.region c)]
      fun z => L c z (w.1 c z) := by
    intro w c
    filter_upwards [hTc c (w.1 c), Atlas.IsWeightedForm.ae_isLieJet (isWeightedForm_coe w.2).1
      (isWeightedForm_coe w.2).2 c, ae_restrict_mem (𝒱.isOpen_region c).measurableSet]
      with z h1 h2 hz
    exact h1.trans (hΛ c z (hR c hz) _ h2)
  have hmem : ∀ w, S w ∈ edgeLebesgueSubmodule 𝒱 (lam - 1) := by
    intro w
    obtain ⟨w1, w2⟩ := isWeightedForm_coe w.2
    refine ⟨fun c z => L c z (w.1 c z), hval w, fun c => ?_, fun c d => ?_⟩
    · filter_upwards [Atlas.IsWeightedForm.ae_isLieJet w1 w2 c] with z hz
      have hj := (hz.unweight lam (z 3)).shiftJet (chartGrad (𝒱.chart c) f z)
      exact Submodule.smul_mem (equationValues G) _ (linearization_mem _ hlie _ _
        (fun μ => (connectionIn_higgsIn_mem F (𝒱.chart c) (𝒱.triv c) z μ).1)
        (fun μ => (connectionIn_higgsIn_mem F (𝒱.chart c) (𝒱.triv c) z μ).2) hj.1 hj.2)
    · have hm : ∀ c, MemLp (fun z => w.1 c z) 2 (volume.restrict (𝒱.region c)) := fun c =>
        Lp.memLp _
      filter_upwards [w1.unweight_ae_eq
          (fun c => (ContinuousLinearMap.fst ℝ (OneJet 𝔸) (OneJet 𝔸)).comp_memLp' (hm c)) c d,
        w2.unweight_ae_eq
          (fun c => (ContinuousLinearMap.snd ℝ (OneJet 𝔸) (OneJet 𝔸)).comp_memLp' (hm c)) c d,
        ae_restrict_mem (𝒱.isOpen_region c).measurableSet] with z e1 e2 hzc hd
      have hz : z ∈ 𝒱.overlap c d := ⟨hzc, hd⟩
      have hy : (0 : ℝ) < z 3 := hzc.2
      have hy' : (0 : ℝ) < 𝒱.change c d z 3 := (𝒱.change_mem_region hz).2
      have hone : ∀ r : ℝ, 0 < r → r ^ (lam - 1) * r ^ (1 - lam) = 1 := fun r hr => by
        rw [← Real.rpow_add hr, show lam - 1 + (1 - lam) = (0 : ℝ) by ring, Real.rpow_zero]
      have hs : ∀ j, shiftJet (chartGrad (𝒱.chart c) f z) (𝒱.changeJet c d z j) =
          𝒱.changeJet c d z (shiftJet (chartGrad (𝒱.chart d) f (𝒱.change c d z)) j) :=
        fun j => (𝒱.changeJet_shiftJet z (𝒱.chartGrad_change hf hz) j).symm
      have E1 : unweight lam (z 3) (w.1 c z).1 = 𝒱.changeJet c d z
          (unweight lam (𝒱.change c d z 3) (w.1 d (𝒱.change c d z)).1) := e1 hd
      have E2 : unweight lam (z 3) (w.1 c z).2 = 𝒱.changeJet c d z
          (unweight lam (𝒱.change c d z 3) (w.1 d (𝒱.change c d z)).2) := e2 hd
      simp only [hL, E1, E2, hs, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_smul,
        hone _ hy, hone _ hy', one_smul, 𝒱.linearizationAt_change g F hz
          (shiftJet _ (unweight lam (𝒱.change c d z 3) (w.1 d (𝒱.change c d z)).1),
            shiftJet _ (unweight lam (𝒱.change c d z 3) (w.1 d (𝒱.change c d z)).2))]
      refine ⟨fun μ ν => ?_, rfl, rfl⟩
      simp only [conjTarget, pullTarget, pullTwo, map_sum, map_smul, Atlas.conjMap_apply,
        Atlas.jacobianOf_change]
  exact ⟨S.codRestrict (edgeLebesgueSubmodule 𝒱 (lam - 1)) hmem, fun w c => hval w c⟩

end KapustinWitten

end
