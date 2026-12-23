/-
Windows of the conjugated linearisation round points of the link.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Global.AxisDist
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Global.Window.Model
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Model.Export

/-!
# Windows round points of the link

In the chart of the knot condition the fields differ from the model of the label by less than
`y⁻¹`, the coframe is the identity on the knot and `exp f` is comparable to a power of the
distance to the axis.  So on a small box round a point of the knot the conjugated system is close
to that of the model and its estimates give a window.

## Main results

* `KapustinWitten.IsGaugedCoframe.exists_zeroOrder_bound`: the zero order term near a model.
* `KapustinWitten.exists_window_knot`: windows exist round the points of the link.
-/

open Set MeasureTheory Filter Topology NahmPole
open scoped Manifold ContDiff Bundle Matrix Matrix.Norms.Frobenius RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W]

section General

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {o : Manifold.Orientation (𝓡∂ 4) W} {F : Fields P}
  {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} {i : P.ι}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The zero order term near a model.**  On a compact part of a chart with gauge and coframe it
is the term linear in the fields at the model, up to the bounds of the differences of the fields
and to the product of the model connection with the distance of the coframe from the identity. -/
theorem IsGaugedCoframe.exists_zeroOrder_bound {e : Coord → Matrix (Fin 4) (Fin 4) ℝ}
    {u v : Coord → 𝔸} (h : IsGaugedCoframe g φ G e u v) (hφ : IsOrientedChart o φ)
    {K : Set Coord} (hK : IsCompact K) (hKd : K ⊆ domain φ) {inc : V →ₗ[ℝ] 𝔸}
    {proj : 𝔸 →ₗ[ℝ] V} (hproj : ∀ X, proj (inc X) = X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, 0 < z 3 → ∀ (A₀ Φ₀ : Fin 4 → 𝔸) (ρ : ℝ), 0 ≤ ρ →
      (∀ μ : Fin 4,
        ‖v z * F.connectionIn φ i z μ * u z + v z * fderiv ℝ u z (Pi.single μ 1) - A₀ μ‖ ≤ ρ ∧
        ‖v z * F.higgsIn φ i z μ * u z - pullOne (e z)ᵀ Φ₀ μ‖ ≤ ρ) →
      ∀ x, ‖frameZero g F φ i e u v inc proj z x - remainderMap inc proj (0, A₀, Φ₀) x‖ ≤
        C * (1 + ρ + (∑ μ, ∑ a, |((e z)⁻¹ᵀ - 1) μ a|) * ‖A₀‖) * ‖x‖ := by
  let jets : Coord → Blocks V →ₗ[ℝ] OneJet 𝔸 × OneJet 𝔸 := fun z =>
    derivJet ∘ₗ LinearMap.pi fun μ =>
      (fderivWithin ℝ (frameField e u v inc) (domain φ) z (Pi.single μ 1)).toLinearMap
  let S : Coord → Blocks V →L[ℝ] Blocks V := fun z =>
    LinearMap.toContinuousLinearMap
      ((frameValueInv e u v proj z).toLinearMap ∘ₗ linearizationMap (gram g φ z) 0 0 0 ∘ₗ jets z)
  obtain ⟨hMs, -, -, hIs⟩ := h.contDiffOn_frame inc proj
  obtain ⟨hu, hv⟩ := h.contDiffOn_gauge
  have hS : ContinuousOn S (domain φ) := by
    refine ContDiffOn.continuousOn (n := ∞) (contDiffOn_clm_apply.2 fun x => ?_)
    refine hIs.clm_apply (contDiffOn_linearization (contDiffOn_sqrt_det g hφ)
      (contDiffOn_gram_inv g hφ) (fun _ => contDiffOn_const) (fun _ => contDiffOn_const)
      (fun _ => contDiffOn_const) ?_)
    exact (LinearMap.toContinuousLinearMap (derivJet (𝔸 := 𝔸))).contDiff.comp_contDiffOn
      (contDiffOn_pi.2 fun μ => ((hMs.fderivWithin (uniqueDiffOn_domain φ) le_rfl).clm_apply
        contDiffOn_const).clm_apply contDiffOn_const)
  obtain ⟨CS, hCS⟩ := hK.exists_bound_of_continuousOn (hS.mono hKd)
  obtain ⟨CK, hCK⟩ := hK.exists_bound_of_continuousOn (f := fun z => ∑ μ, ∑ a, |((e z)⁻¹)ᵀ μ a|)
    (continuousOn_finsetSum _ fun μ _ => continuousOn_finsetSum _ fun a _ =>
      ((h.contDiffOn_inv_coframe a μ).continuousOn.mono hKd).abs)
  obtain ⟨Cc, hCc⟩ := hK.exists_bound_of_continuousOn
    (f := fun z l => ∑ ν, divCoeff (gram g φ) (domain φ) z ν * (e z)ᵀ ν l)
    (continuousOn_pi.2 fun l => continuousOn_finsetSum _ fun ν _ =>
      ((continuousOn_divCoeff g hφ ν).mono hKd).mul
        ((h.contDiffOn_coframe l ν).continuousOn.mono hKd))
  obtain ⟨Cu, hCu⟩ := hK.exists_bound_of_continuousOn
    (f := fun z μ => v z * fderivWithin ℝ u (domain φ) z (Pi.single μ 1))
    (continuousOn_pi.2 fun μ => (hv.continuousOn.mono hKd).mul
      (((hu.continuousOn_fderivWithin (uniqueDiffOn_domain φ) (by simp)).mono hKd).clm_apply
        continuousOn_const))
  let R := LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (Blocks V →ₗ[ℝ] Blocks V) ≃ₗ[ℝ] _).toLinearMap ∘ₗ
      remainderMap inc proj)
  refine ⟨‖R‖ * (|Cc| + |CK| * (|Cu| + 1) + 1) + |CS|, by positivity,
    fun z hz hz3 A₀ Φ₀ ρ hρ hb x => ?_⟩
  have hdn : domain φ ∈ 𝓝 z :=
    mem_of_superset ((isOpen_domain_inter_pos φ).mem_nhds ⟨hKd hz, hz3⟩) inter_subset_left
  obtain ⟨hJK, hKJ, hJ, hg⟩ := h.transpose_mul_inv (hKd hz)
  obtain ⟨hm, hσ, hσ'⟩ := h.gauge_automorphism (hKd hz)
  set Ah := formChange ((e z)⁻¹)ᵀ (LinearMap.mulLeftRight ℝ (v z, u z)) (F.connectionIn φ i z)
    with hAh
  set φh := formChange ((e z)⁻¹)ᵀ (LinearMap.mulLeftRight ℝ (v z, u z)) (F.higgsIn φ i z)
    with hφh
  set D := ∑ μ, ∑ a, |((e z)⁻¹ᵀ - 1) μ a|
  have hD : 0 ≤ D := Finset.sum_nonneg fun μ _ => Finset.sum_nonneg fun a _ => abs_nonneg _
  have hsum : ∑ μ, ∑ a, |((e z)⁻¹)ᵀ μ a| ≤ |CK| :=
    ((le_abs_self _).trans (hCK z hz)).trans (le_abs_self _)
  have hpull : ∀ (p : Fin 4 → 𝔸), (∀ μ, ‖p μ‖ ≤ |Cu| + ρ) →
      ‖pullOne ((e z)⁻¹)ᵀ p‖ ≤ |CK| * (|Cu| + ρ) := fun p hp =>
    (norm_pullOne_le _ _).trans (mul_le_mul hsum
      ((pi_norm_le_iff_of_nonneg (by positivity)).2 hp) (norm_nonneg _) (abs_nonneg _))
  have hfc : ∀ p : Fin 4 → 𝔸, formChange ((e z)⁻¹)ᵀ (LinearMap.mulLeftRight ℝ (v z, u z)) p =
      pullOne ((e z)⁻¹)ᵀ fun a => v z * p a * u z := fun p => by
    simp only [formChange, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mulLeftRight_apply]
  have hA : ‖Ah - A₀‖ ≤ |CK| * (|Cu| + ρ) + D * ‖A₀‖ := by
    have e1 : Ah - A₀ = pullOne ((e z)⁻¹)ᵀ (fun a => v z * F.connectionIn φ i z a * u z - A₀ a) +
        pullOne ((e z)⁻¹ᵀ - 1) A₀ := by
      rw [hAh, hfc]
      funext μ
      simp [pullOne, sub_smul, Finset.sum_sub_distrib, smul_sub, Matrix.one_apply]
    rw [e1]
    refine (norm_add_le _ _).trans (add_le_add (hpull _ fun μ => ?_) (norm_pullOne_le _ _))
    have h1 := (hb μ).1
    rw [← fderivWithin_of_mem_nhds hdn] at h1
    have h2 : ‖v z * fderivWithin ℝ u (domain φ) z (Pi.single μ 1)‖ ≤ |Cu| :=
      ((norm_le_pi_norm (fun μ => v z * fderivWithin ℝ u (domain φ) z (Pi.single μ 1)) μ).trans
        (hCu z hz)).trans (le_abs_self _)
    calc ‖v z * F.connectionIn φ i z μ * u z - A₀ μ‖
        = ‖(v z * F.connectionIn φ i z μ * u z +
            v z * fderivWithin ℝ u (domain φ) z (Pi.single μ 1) - A₀ μ) -
            v z * fderivWithin ℝ u (domain φ) z (Pi.single μ 1)‖ := by
          congr 1; abel
      _ ≤ |Cu| + ρ := (norm_sub_le _ _).trans (by linarith)
  have hΦ : ‖φh - Φ₀‖ ≤ |CK| * (|Cu| + ρ) := by
    have h1 : pullOne ((e z)⁻¹)ᵀ (pullOne (e z)ᵀ Φ₀) = Φ₀ := by
      rw [pullOne_pullOne, hKJ, pullOne_one]
    have h2 : φh - Φ₀ = pullOne ((e z)⁻¹)ᵀ
        (fun μ => v z * F.higgsIn φ i z μ * u z - pullOne (e z)ᵀ Φ₀ μ) := by
      rw [hφh, hfc]
      conv_lhs => rw [← h1]
      funext a
      simp [pullOne, smul_sub, Finset.sum_sub_distrib]
    rw [h2]
    exact hpull _ fun μ => (hb μ).2.trans (le_add_of_nonneg_left (abs_nonneg _))
  have hk : ‖((fun l => ∑ ν, divCoeff (gram g φ) (domain φ) z ν * (e z)ᵀ ν l, Ah - A₀, φh - Φ₀) :
      (Fin 4 → ℝ) × (Fin 4 → 𝔸) × (Fin 4 → 𝔸))‖ ≤ |Cc| + |CK| * (|Cu| + ρ) + D * ‖A₀‖ := by
    have h0 : 0 ≤ |CK| * (|Cu| + ρ) := by positivity
    have h0' : 0 ≤ D * ‖A₀‖ := mul_nonneg hD (norm_nonneg _)
    refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
    · linarith [(hCc z hz).trans (le_abs_self _)]
    · linarith [hA, abs_nonneg Cc]
    · linarith [hΦ, abs_nonneg Cc]
  have hx : frameZero g F φ i e u v inc proj z x - remainderMap inc proj (0, A₀, Φ₀) x =
      R (fun l => ∑ ν, divCoeff (gram g φ) (domain φ) z ν * (e z)ᵀ ν l, Ah - A₀, φh - Φ₀) x +
        S z x := by
    have hR : ∀ k, R k x = remainderMap inc proj k x := fun k => rfl
    have hSx : S z x = valueInv ((e z)⁻¹)ᵀ (LinearMap.mulLeftRight ℝ (v z, u z)) proj
        (jetLinearization (gram g φ z) 0 0 0 (derivJet fun μ =>
          (fderivWithin ℝ (frameField e u v inc) (domain φ) z (Pi.single μ 1)).toLinearMap x)) :=
      rfl
    rw [hR, hSx, frameZero, LinearMap.coe_toContinuousLinearMap',
      zeroOrder_eq hJ hg hJK hm hσ hσ' hproj (cl := fun _ => (0 : V →ₗ[ℝ] V))
        (t := fun _ => (0 : 𝔸)) (fun a X => by simp) 0, hAh, hφh]
    simp only [zero_smul, sub_zero, zero_add]
    rw [show ((fun l => ∑ ν, divCoeff (gram g φ) (domain φ) z ν * (e z)ᵀ ν l, Ah - A₀, φh - Φ₀) :
      (Fin 4 → ℝ) × (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) =
        (fun l => ∑ ν, divCoeff (gram g φ) (domain φ) z ν * (e z)ᵀ ν l, Ah, φh) - (0, A₀, Φ₀) by
      simp, map_sub, LinearMap.sub_apply]
    abel
  rw [hx]
  calc ‖R _ x + S z x‖ ≤ ‖R‖ * (|Cc| + |CK| * (|Cu| + ρ) + D * ‖A₀‖) * ‖x‖ + |CS| * ‖x‖ :=
        (norm_add_le _ _).trans (add_le_add (((R _).le_opNorm x).trans
          (mul_le_mul_of_nonneg_right ((R.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left hk (norm_nonneg R))) (norm_nonneg _)))
          (((S z).le_opNorm x).trans (mul_le_mul_of_nonneg_right
            ((hCS z hz).trans (le_abs_self _)) (norm_nonneg _))))
    _ ≤ _ := by
        rw [← add_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hR := norm_nonneg R
        have hE : 0 ≤ D * ‖A₀‖ := mul_nonneg hD (norm_nonneg _)
        nlinarith [mul_nonneg hR (mul_nonneg (abs_nonneg CK) (abs_nonneg Cu)),
          mul_nonneg hR (abs_nonneg Cc), mul_nonneg hR (abs_nonneg CK), mul_nonneg hR hρ,
          mul_nonneg hR hE, mul_nonneg (mul_nonneg hR (abs_nonneg CK)) hρ,
          mul_nonneg (mul_nonneg hR (mul_nonneg (abs_nonneg CK) (abs_nonneg Cu))) hρ,
          mul_nonneg (mul_nonneg hR (abs_nonneg Cc)) hρ,
          mul_nonneg (mul_nonneg hR (mul_nonneg (abs_nonneg CK) (abs_nonneg Cu))) hE,
          mul_nonneg (mul_nonneg hR (abs_nonneg Cc)) hE,
          mul_nonneg (mul_nonneg hR (abs_nonneg CK)) hE, mul_nonneg (abs_nonneg CS) hρ,
          mul_nonneg (abs_nonneg CS) hE]

omit [FiniteDimensional ℝ 𝔸] in
/-- The coframe of the boundary followed by `dy` is a gauged coframe of a product chart, with
normal symbol the identity. -/
theorem isGaugedCoframe_extendFrame (hprod : IsProductChart g φ)
    {e3 : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (he3 : ∀ a b, ContDiffOn ℝ ∞ (fun x => e3 x a b) (Fin.init '' domain φ))
    (hge3 : ∀ z ∈ domain φ, 0 < (e3 (Fin.init z)).det ∧ (e3 (Fin.init z))ᵀ * e3 (Fin.init z) =
      (gram g φ z).submatrix Fin.castSucc Fin.castSucc) {u v : Coord → 𝔸}
    (huv : (ContDiffOn ℝ ∞ u (domain φ) ∧ ContDiffOn ℝ ∞ v (domain φ)) ∧
      ∀ z ∈ domain φ, u z ∈ G ∧ v z ∈ G ∧ u z * v z = 1 ∧ v z * u z = 1) :
    IsGaugedCoframe g φ G (fun z => extendFrame (e3 (Fin.init z))) u v ∧
      ∀ z ∈ domain φ,
        frameSymbol (fun z => extendFrame (e3 (Fin.init z))) 3 z =
          ContinuousLinearMap.id ℝ (Blocks V) := by
  have hinit : ContDiff ℝ ∞ (Fin.init : Coord → Fin 3 → ℝ) :=
    contDiff_pi.2 fun b => contDiff_apply ℝ ℝ b.castSucc
  have hcomp : ∀ a b, ContDiffOn ℝ ∞ (fun z => e3 (Fin.init z) a b) (domain φ) := fun a b =>
    (he3 a b).comp hinit.contDiffOn fun z hz => mem_image_of_mem _ hz
  refine ⟨⟨fun a b => ?_, huv.1, fun z hz => ?_, fun z hz => ?_, huv.2⟩, fun z hz => ?_⟩
  · induction a using Fin.lastCases <;> induction b using Fin.lastCases
    case last.last => simpa [show (Fin.last 3 : Fin 4) = 3 from rfl,
      (extendFrame_apply _ 0 0).2.2.2] using contDiffOn_const
    case last.cast b => simpa [show (Fin.last 3 : Fin 4) = 3 from rfl,
      fun M => (extendFrame_apply M 0 b).2.2.1] using contDiffOn_const
    case cast.last a => simpa [show (Fin.last 3 : Fin 4) = 3 from rfl,
      fun M => (extendFrame_apply M a 0).2.1] using contDiffOn_const
    case cast.cast a b => simpa only [fun M => (extendFrame_apply M a b).1] using hcomp a b
  · rw [det_extendFrame]; exact (hge3 z hz).1
  · obtain ⟨h33, hz3⟩ := hprod.2.1 z hz
    have hsymm : ∀ a b, gram g φ z a b = gram g φ z b a := fun a b => by simp [gram, g.symm]
    rw [extendFrame_transpose, extendFrame_mul, (hge3 z hz).2]
    ext a b
    induction a using Fin.lastCases <;> induction b using Fin.lastCases
    case last.last => rw [show (Fin.last 3 : Fin 4) = 3 from rfl, h33,
      (extendFrame_apply _ 0 0).2.2.2]
    case last.cast b => rw [show (Fin.last 3 : Fin 4) = 3 from rfl, hsymm, hz3,
      (extendFrame_apply _ 0 b).2.2.1]
    case cast.last a => rw [show (Fin.last 3 : Fin 4) = 3 from rfl, hz3,
      (extendFrame_apply _ a 0).2.1]
    case cast.cast a b => rw [(extendFrame_apply _ a b).1]; rfl
  · rw [frameSymbol, extendFrame_inv (isUnit_iff_ne_zero.2 (hge3 z hz).1.ne')]
    refine (congrArg symbolMap ?_).trans symbolMap_normal
    funext b
    induction b using Fin.lastCases
    case last => simp [show (Fin.last 3 : Fin 4) = 3 from rfl, (extendFrame_apply _ 0 0).2.2.2]
    case cast b =>
      have hb' : b.castSucc ≠ (3 : Fin 4) := (Fin.castSucc_lt_last b).ne
      simp [(extendFrame_apply _ 0 b).2.2.1, Pi.single_eq_of_ne hb']

end General

variable {n : Type*} [Fintype n] [DecidableEq n]
  {G : Submonoid (Matrix n n ℂ)} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {o : Manifold.Orientation (𝓡∂ 4) W} {F : Fields P} {t : Fin 3 → Matrix n n ℂ}
  {k : ℕ} {K : Fin k → Set W} {H : Fin k → Matrix n n ℂ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {inc : V →ₗ[ℝ] Matrix n n ℂ} {proj : Matrix n n ℂ →ₗ[ℝ] V} {ρ f : W → ℝ} {μ ν : ℝ}

/-- **Windows round the points of the link**, from the two estimates of the model system of the
label at the weights `(μ, ν)`. -/
theorem exists_window_knot (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    {d : Fin k → (x : W) → TangentSpace (𝓡∂ 4) x} (hpole : IsKnotPole g o t K d H F)
    (hρ : IsKnotDistance K ρ)
    (hf : IsLogWeight ρ (μ - ν) f) (hproj : ∀ X, proj (inc X) = X) {j : Fin k}
    (S : KnotEstimate.System (Blocks V))
    (hsymb : ∀ l : Fin 3, S.symbol l = symbolMap (Pi.single l.castSucc 1))
    (hzero : ∀ A Φ, IsModelKnotSolution G t (H j) A Φ → ∀ z : Coord, 0 < z 3 → ∀ x,
      S.zero (Fin.tail z) x = remainderMap inc proj (0, A z, Φ z) x)
    (hest : ∃ η > (0 : ℝ), ∃ C : ℝ,
      (∀ u f : Coord → Blocks V, ContDiff ℝ ∞ u → HasCompactSupport u →
        tsupport u ⊆ {z | 0 < z 3} → Continuous f →
        (∀ z, ‖f z - S.op u z‖ ≤ η * (‖fderiv ℝ u z‖ + ‖u z‖ / z 3)) →
        (∫ z, (axisDist z ^ (ν - μ) * z 3 ^ (-ν) * ‖u z‖) ^ 2) +
            (∫ z, (axisDist z ^ (ν - μ) * z 3 ^ (1 - ν) * ‖fderiv ℝ u z‖) ^ 2) ≤
          C * ∫ z, (axisDist z ^ (ν - μ) * z 3 ^ (1 - ν) * ‖f z‖) ^ 2) ∧
      (∀ v g : Coord → Blocks V, ContDiff ℝ ∞ v → HasCompactSupport v →
        tsupport v ⊆ {z | 0 < z 3} → Continuous g →
        (∀ z, ‖g z - S.opAdj v z‖ ≤ η * (‖fderiv ℝ v z‖ + ‖v z‖ / z 3)) →
        (∫ z, (axisDist z ^ (μ - ν) * z 3 ^ (ν - 1) * ‖v z‖) ^ 2) +
            (∫ z, (axisDist z ^ (μ - ν) * z 3 ^ ν * ‖fderiv ℝ v z‖) ^ 2) ≤
          C * ∫ z, (axisDist z ^ (μ - ν) * z 3 ^ ν * ‖g z‖) ^ 2))
    {x : W} (hx : x ∈ K j) :
    ∃ φ i O, IsWindow g o F f inc proj ν φ i O ∧ x ∈ φ.source ∧ coords φ x ∈ O := by
  obtain ⟨η, hη, Cest, hfwd, hdual⟩ := hest
  obtain ⟨⟨ht, hH⟩, ε, hε, -, hon⟩ := hpole
  obtain ⟨φ, i, e3, A₀, Φ₀, hxφ, hstrj, hdis, he1, -, hsol, ⟨hφ, hprod, hi⟩, ⟨he3, hge3⟩, u, v, C₀,
    ⟨hu, hv, huv⟩, hb⟩ := hon j x hx
  set e : Coord → Matrix (Fin 4) (Fin 4) ℝ := fun z => extendFrame (e3 (Fin.init z)) with hedef
  obtain ⟨he, ha3⟩ := isGaugedCoframe_extendFrame (V := V) hprod he3 hge3 ⟨⟨hu, hv⟩, huv⟩
  have hstr : IsStraightAlong φ (⋃ l, K l) := fun y hy => by
    rw [← hstrj y hy, mem_iUnion]
    refine ⟨fun ⟨l, hl⟩ => ?_, fun h => ⟨j, h⟩⟩
    rcases eq_or_ne l j with rfl | hne
    · exact hl
    · exact absurd hl (disjoint_left.1 (hdis l hne) hy)
  set z₀ := coords φ x with hz₀def
  have hz₀ : z₀ ∈ domain φ := coords_mem_domain hxφ
  have he₀ : e z₀ = 1 := by
    rw [hedef]
    simp only [he1 z₀ hz₀ (by rwa [hz₀def, param_coords hxφ])]
    simp [extendFrame, Matrix.fromBlocks_one]
  set a := frameSymbol (V := V) e
  have ha₀ : ∀ l : Fin 3, a l.castSucc z₀ = S.symbol l := fun l => by
    rw [hsymb]
    show symbolMap ((e z₀)⁻¹ l.castSucc) = _
    rw [he₀, inv_one]
    congr 1
    funext b
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  obtain ⟨B₀, hB₀, hxB₀, hB₀d, -⟩ := exists_box hxφ
  set L₀ := B₀ ∩ {z : Coord | 0 ≤ z 3}
  have hL₀ : IsCompact L₀ := hB₀.inter_right (isClosed_le continuous_const (continuous_apply 3))
  obtain ⟨C, hC, hzb⟩ := he.exists_zeroOrder_bound (F := F) (i := i) hφ hL₀ hB₀d hproj
  obtain ⟨a', f', ha', -, hAΦ⟩ := exists_scaled_modelKnotSolution hG ht (hH j) hsol
  have hsph : IsCompact {w : Fin 3 → ℝ | ∑ c, w c ^ 2 = 1 ∧ 0 ≤ w 2} := by
    refine Metric.isCompact_of_isClosed_isBounded ((isClosed_eq (by fun_prop)
      continuous_const).inter (isClosed_le continuous_const (continuous_apply 2)))
      ((Metric.isBounded_closedBall (x := (0 : Fin 3 → ℝ)) (r := 1)).subset fun w hw => ?_)
    refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun c => ?_)
    have := hw.1 ▸ Finset.single_le_sum (fun b _ => sq_nonneg (w b)) (Finset.mem_univ c)
    simpa [Real.norm_eq_abs] using sq_le_one_iff_abs_le_one _ |>.1 this
  obtain ⟨CA, hCA⟩ := hsph.exists_bound_of_continuousOn ha'
  have hA₀ : ∀ z : Coord, 0 < z 3 → ‖A₀ z‖ ≤ |CA| * (z 3)⁻¹ := fun z hz => by
    rw [← div_eq_mul_inv, le_div_iff₀ hz, mul_comm]
    refine le_trans (le_of_eq ?_) ((hCA _ (KnotElliptic.direction_mem hz)).trans (le_abs_self _))
    rw [← (hAΦ z hz).1, norm_smul, Real.norm_of_nonneg hz.le]
  -- the coframe is close to the identity near the point
  set D := fun z => ∑ μ, ∑ b, |((e z)⁻¹ᵀ - 1) μ b|
  set A := fun z => ∑ l : Fin 3, ‖a l.castSucc z - S.symbol l‖
  have hDc : ContinuousWithinAt D (domain φ) z₀ :=
    (continuousOn_finsetSum _ fun μ _ => continuousOn_finsetSum _ fun b _ =>
      (((he.contDiffOn_inv_coframe b μ).continuousOn).sub continuousOn_const).abs) z₀ hz₀
  have hAc : ContinuousWithinAt A (domain φ) z₀ :=
    (continuousOn_finsetSum _ fun l _ =>
      ((he.contDiffOn_frameSymbol (V := V) l.castSucc).continuousOn.sub
        continuousOn_const).norm) z₀ hz₀
  have hD0 : D z₀ = 0 := by
    simp only [D, he₀, inv_one, Matrix.transpose_one, sub_self, Matrix.zero_apply, abs_zero,
      Finset.sum_const_zero]
  have hA0 : A z₀ = 0 := by simp [A, ha₀]
  have hK' : x ∈ ⋃ l, K l := mem_iUnion.2 ⟨j, hx⟩
  obtain ⟨ψ, hψ, cρ, Cρ, hxψ, hψstr, hcρ, hρψ⟩ := hρ.2.2.2 x hK'
  obtain ⟨Λ, hΛ, hcomp⟩ := exists_axisDist_comparable hφ.1 hψ hstr hψstr hxφ hxψ hK'
  set ηD := η / (2 * (C * |CA|) + 1)
  have hηD : 0 < ηD := div_pos hη (by positivity)
  obtain ⟨r, hr, hrd⟩ := Metric.mem_nhdsWithin_iff.1 (((hAc.eventually_le_const (hA0 ▸ hη))).and
    ((hDc.eventually_le_const (hD0 ▸ hηD)).and hcomp))
  set B := B₀ ∩ Metric.closedBall z₀ (r / 2)
  have hB : IsCompact B := hB₀.inter_right Metric.isClosed_closedBall
  have hxB : z₀ ∈ interior B := by
    rw [interior_inter]
    exact ⟨hxB₀, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (Metric.mem_ball_self (half_pos hr))⟩
  have hBd : B ∩ {z | 0 ≤ z 3} ⊆ domain φ := fun z hz => hB₀d ⟨hz.1.1, hz.2⟩
  set LB := B ∩ {z : Coord | 0 ≤ z 3}
  have hLB : IsCompact LB := hB.inter_right (isClosed_le continuous_const (continuous_apply 3))
  obtain ⟨Bθ, hBθ⟩ := hf.exists_bound φ hφ.1 B hB hBd
  obtain ⟨Ba, hBa⟩ := hLB.exists_bound_of_continuousOn (f := fun z μ => a μ z)
    ((continuousOn_pi.2 fun μ => (he.contDiffOn_frameSymbol (V := V) μ).continuousOn).mono hBd)
  obtain ⟨Da, hDa⟩ := hLB.exists_bound_of_continuousOn
    (f := fun z => ∑ l : Fin 3,
      ‖fderivWithin ℝ (a l.castSucc) (domain φ) z (Pi.single l.castSucc 1)‖)
    (continuousOn_finsetSum _ fun l _ =>
      ((((he.contDiffOn_frameSymbol (V := V) l.castSucc).continuousOn_fderivWithin
        (uniqueDiffOn_domain φ) (by simp)).clm_apply continuousOn_const).norm).mono hBd)
  obtain ⟨CS, hCS⟩ := S.bound
  obtain ⟨Cf, hCf⟩ := hf.exists_sub_log
  obtain ⟨δ, hδ, hrem⟩ := exists_remainder_le_div hε (C * (1 + |C₀|) + |Da|) (half_pos hη)
  set O := interior B ∩ {z : Coord | z 3 < δ}
  have hO : IsOpen O := isOpen_interior.inter (isOpen_lt (continuous_apply 3) continuous_const)
  have hOB : O ⊆ B := inter_subset_left.trans interior_subset
  set R := O ∩ {z : Coord | 0 < z 3}
  have hRd : ∀ z ∈ R, z ∈ LB ∧ z ∈ domain φ ∩ {z | 0 < z 3} ∧
      A z ≤ η ∧ D z ≤ ηD ∧ (param φ z ∈ ψ.source ∧
        axisDist (coords ψ (param φ z)) ≤ Λ * axisDist z ∧
        axisDist z ≤ Λ * axisDist (coords ψ (param φ z))) := fun z hz => by
    have h0 : (0 : ℝ) ≤ z 3 := (show (0 : ℝ) < z 3 from hz.2).le
    have hd : z ∈ domain φ := hBd ⟨hOB hz.1, h0⟩
    exact ⟨⟨hOB hz.1, h0⟩, ⟨hd, hz.2⟩, hrd ⟨lt_of_le_of_lt
      (Metric.mem_closedBall.1 (hOB hz.1).2) (half_lt_self hr), hd⟩⟩
  have hRsub : R ⊆ domain φ ∩ {z | 0 < z 3} := fun z hz => (hRd z hz).2.1
  set β₀ := frameZero g F φ i e u v inc proj
  have hlog : ∀ z ∈ R, |(f ∘ param φ) z - (μ - ν) * Real.log (axisDist z)| ≤
      Cf + |μ - ν| * (|Real.log (|Cρ| * Λ)| + |Real.log (cρ / Λ)|) := fun z hz => by
    obtain ⟨-, ⟨hd, hz3⟩, -, -, hzψ, h1, h2⟩ := hRd z hz
    obtain ⟨hlo, hhi⟩ := hρψ _ (coords_mem_domain hzψ)
    rw [param_coords hzψ] at hlo hhi
    have hr0 : 0 < axisDist z := axisDist_pos hz3
    set r' := axisDist (coords ψ (param φ z))
    have hr' : 0 < r' := by nlinarith
    have hl : cρ / Λ * axisDist z ≤ ρ (param φ z) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hΛ]
      nlinarith
    have hu : ρ (param φ z) ≤ |Cρ| * Λ * axisDist z := by
      nlinarith [le_abs_self Cρ, abs_nonneg Cρ]
    have hρ0 : 0 < ρ (param φ z) := lt_of_lt_of_le (by positivity) hl
    have hCρ : 0 < |Cρ| * Λ := by
      by_contra hn
      nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 hn) hr0.le]
    have l1 := Real.log_le_log (by positivity) hl
    have l2 := Real.log_le_log hρ0 hu
    rw [Real.log_mul (by positivity) hr0.ne'] at l1 l2
    have h3 : |Real.log (ρ (param φ z)) - Real.log (axisDist z)| ≤
        |Real.log (|Cρ| * Λ)| + |Real.log (cρ / Λ)| := abs_le.2
      ⟨by linarith [neg_abs_le (Real.log (cρ / Λ)), abs_nonneg (Real.log (|Cρ| * Λ))],
        by linarith [le_abs_self (Real.log (|Cρ| * Λ)), abs_nonneg (Real.log (cρ / Λ))]⟩
    calc _ = |(f (param φ z) - (μ - ν) * Real.log (ρ (param φ z))) +
          (μ - ν) * (Real.log (ρ (param φ z)) - Real.log (axisDist z))| := by
          congr 1; simp only [Function.comp_apply]; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hCf φ hφ.1 z hd hz3)
          ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))))
  have hnear : ∀ z ∈ R, ‖β₀ z - S.zero (Fin.tail z)‖ +
      ∑ l : Fin 3, ‖fderiv ℝ (a l.castSucc) z (Pi.single l.castSucc 1)‖ ≤ η * (z 3)⁻¹ := by
    intro z hz
    obtain ⟨hzB, ⟨hd, hz3⟩, -, hDz, -⟩ := hRd z hz
    have hy : 0 ≤ z 3 ^ (ε - 1) := Real.rpow_nonneg hz3.le _
    have h1 : ‖β₀ z - S.zero (Fin.tail z)‖ ≤
        C * (1 + |C₀| * z 3 ^ (ε - 1) + ηD * (|CA| * (z 3)⁻¹)) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (add_nonneg
        (add_nonneg zero_le_one (mul_nonneg (abs_nonneg _) hy))
        (mul_nonneg hηD.le (mul_nonneg (abs_nonneg _) (inv_nonneg.2 hz3.le))))) fun p => ?_
      rw [sub_apply, hzero A₀ Φ₀ hsol z hz3]
      refine (hzb z ⟨hzB.1.1, hzB.2⟩ hz3 (A₀ z) (Φ₀ z) (|C₀| * z 3 ^ (ε - 1)) (by positivity)
        (fun κ => ?_) p).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add
          le_rfl (mul_le_mul hDz (hA₀ z hz3) (norm_nonneg _) hηD.le)) hC) (norm_nonneg _))
      obtain ⟨h1, h2⟩ := hb z hd hz3 κ
      have hT : (Fin.snoc (fun b => ∑ a, e3 (Fin.init z) a b • Φ₀ z a.castSucc) (Φ₀ z 3) :
          Fin 4 → Matrix n n ℂ) = pullOne (e z)ᵀ (Φ₀ z) := by
        funext κ'
        induction κ' using Fin.lastCases
        case last =>
          rw [Fin.snoc_last, pullOne, Fin.sum_univ_castSucc (n := 3)]
          simp [hedef, show (Fin.last 3 : Fin 4) = 3 from rfl, (extendFrame_apply _ 0 0).2.2.2,
            fun a : Fin 3 => (extendFrame_apply (e3 (Fin.init z)) a 0).2.1]
        case cast b =>
          rw [Fin.snoc_castSucc, pullOne, Fin.sum_univ_castSucc (n := 3)]
          simp [hedef, show (Fin.last 3 : Fin 4) = 3 from rfl,
            fun a : Fin 3 => (extendFrame_apply (e3 (Fin.init z)) a b).1,
            (extendFrame_apply (e3 (Fin.init z)) 0 b).2.2.1]
      rw [hT] at h2
      exact ⟨h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hy),
        h2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hy)⟩
    have h2 : ∑ l : Fin 3, ‖fderiv ℝ (a l.castSucc) z (Pi.single l.castSucc 1)‖ ≤ |Da| := by
      simp only [← fderivWithin_of_mem_nhds (mem_of_superset ((isOpen_domain_inter_pos φ).mem_nhds
        ⟨hd, hz3⟩) inter_subset_left)]
      exact (le_abs_self _).trans (((Real.norm_eq_abs _).symm.le.trans (hDa z hzB)).trans
        (le_abs_self _))
    have h3 : C * (ηD * (|CA| * (z 3)⁻¹)) ≤ η / 2 * (z 3)⁻¹ := by
      rw [← mul_assoc, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hz3.le)
      simp only [ηD]
      rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    have h4 := hrem (z 3) hz3 (show z 3 < δ from hz.1.2)
    nlinarith [abs_nonneg Da, mul_nonneg (abs_nonneg Da) hy, mul_nonneg hC hy,
      mul_nonneg hC (abs_nonneg C₀)]
  obtain ⟨h₁, h₂⟩ := hasBounds_of_model S hfwd hdual hO (a := a) (β₀ := β₀)
    (h := f ∘ param φ) (Bθ := |Bθ|)
    (fun l => (he.contDiffOn_frameSymbol (V := V) l).mono (hRsub.trans inter_subset_left))
    ((he.contDiffOn_frameZero (inc := inc) (proj := proj) F hφ hi).continuousOn.mono hRsub)
    ((hf.isInteriorSmooth φ hφ.1).mono hRsub) hlog
    (fun z hz l => (hBθ z (hOB hz.1) hz.2 l).trans (le_abs_self _))
    fun z hz => ⟨ha3 z (hRd z hz).2.1.1, (hRd z hz).2.2.1, hnear z hz⟩
  refine ⟨φ, i, O, ⟨⟨hφ, hi, hO⟩, B, hB, hOB, hBd, e, u, v, he,
    ⟨|CS| + η + 4 * (|Bθ| * |Ba|), fun z hz hz3 => ?_⟩, h₁, h₂⟩, hxφ, hxB, ?_⟩
  · have hzR : z ∈ R := ⟨hz, hz3⟩
    have h1 : ‖β₀ z‖ ≤ (|CS| + η) * (z 3)⁻¹ := by
      refine (norm_le_norm_add_norm_sub' (β₀ z) (S.zero (Fin.tail z))).trans ?_
      rw [add_mul]
      refine add_le_add ((hCS _ (KnotEstimate.tail_mem_upperThree hz3)).trans ?_)
        ((le_add_of_nonneg_right (Finset.sum_nonneg fun l _ => norm_nonneg _)).trans (hnear z hzR))
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (inv_nonneg.2 hz3.le)
    have h2 : z 3 * ‖∑ μ, chartGrad φ f z μ • a μ z‖ ≤ 4 * (|Bθ| * |Ba|) := by
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hz3.le).trans ?_
      rw [Finset.mul_sum]
      refine (Finset.sum_le_card_nsmul _ _ (|Bθ| * |Ba|) fun l _ => ?_).trans_eq (by simp)
      rw [norm_smul, Real.norm_eq_abs, ← mul_assoc]
      exact mul_le_mul ((hBθ z (hOB hz) hz3 l).trans (le_abs_self _))
        (((norm_le_pi_norm (fun μ => a μ z) l).trans (hBa z (hRd z hzR).1)).trans (le_abs_self _))
        (norm_nonneg _) (abs_nonneg _)
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hz3.le).trans ?_
    rw [mul_add]
    refine add_le_add ((mul_le_mul_of_nonneg_left h1 hz3.le).trans_eq ?_) h2
    rw [mul_comm, inv_mul_cancel_right₀ hz3.ne']
  · show z₀ 3 < δ
    have h := KnotElliptic.mem_iff_tail_eq_zero hstr hxφ |>.1 hK'
    rw [show z₀ 3 = 0 from congrFun h 2]
    exact hδ

end KapustinWitten

end
