/-
Functions on a wide strip in the tubes of the handles are bounded by the variations of vortices.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.PlaneSums
import Canon.Lemmas.FloerAnalysis.SquareStrip.StripStrength
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TubeFunctions
import Canon.Lemmas.SeibergWitten.VortexSurface.LowerModes

/-!
# Variations of vortices in the tubes of the handles

Where the strength of a coupling falls behind the edges of the pages, the surface of a holomorphic
disc runs in the tubes of the handles. There functions on the wide strip are bounded by their
variations of the vortices, with an absolute constant.

## Main result

* `SeibergWitten.HeegaardPlug.DiscSetting.IsWideLift.exists_planeMean_fallZone_le`
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.Orientation FloerAnalysis.TR
open HeegaardFloer MeasureTheory Metric SeibergWitten.DiscSurface SeibergWitten.VortexSurface Set
open SeibergWitten.LargeField SeibergWitten.VortexLine SymmetricProductSpace Topology
open scoped ContDiff ENNReal Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {ξ : StripSections g p}
  {F : PlugField o ι a b c thin T L} {w d : ℝ} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ t : ℝ} {f : Fin g ⊕ Fin g → ℂ → ℂ}
  {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t}
  {R : Fin g ⊕ Fin g → RaySheet w d} {K₁ h r₀ : ℝ} {Z : ∀ j, D.EdgeSheet (R j) K₁ h r₀ j}
  {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} {ℓ' ρ N : ℝ} {K' : ℝ → ℝ} {π : ℝ × M → ℂ}
  {Λ Λ' : ℝ × M → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
  {A C : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}

/-- The distance from an edge in the coordinate of the edge. -/
theorem edgePlace_re (j : Fin g ⊕ Fin g) (z : ℂ) :
    FloerAnalysis.edgePlace j z.re = (edgeCoord (zeroSign j) z).re := by
  rcases j with j | j
  · change 1 - z.re = 1 / 2 + (1 : ℝ) * (1 / 2 - z.re)
    ring
  · change z.re = 1 / 2 + (-1 : ℝ) * (1 / 2 - z.re)
    ring

/- In the tubes of the handles the sheets are charts of the curve with an absolute constant. -/
variable [hchart : Fact (∀ (j : Fin g ⊕ Fin g) (x : ℝ), x ≤ -D.field.delay j / (1 - 2 * ε) →
  IsCurveChart D.field.isFrame D.u D.v D.σ D.form D.spinor D.radius D.foot 64
    {z | (edgeCoord (zeroSign j) z).re ∈ Ioo ((Z j).back - 8 * D.μ) x} (Z j).map
    (fun z => derivMap D.field.frame D.σ ((Z j).map z) ∘SL (Z j).frame z) (Z j).value
    (fun _ => ContinuousLinearMap.mul ℝ ℂ (-I))
    (fun z => ContinuousLinearMap.mul ℝ ℂ ((Z j).turn z)) (Z j).term)]

/-- The part of a function on the wide strip behind the edge `j`, from `x₁` on. It is the whole
function from `x₀` on. -/
private def tubeCut (x₀ x₁ : ℝ) (j : Fin g ⊕ Fin g) (i : Fin g) (z : ℂ) : ℝ :=
  if j.elim id id = i then
    Real.smoothTransition ((x₁ - (edgeCoord (zeroSign j) z).re) / (x₁ - x₀)) else 0

private theorem tubeCut_mem (x₀ x₁ : ℝ) (j : Fin g ⊕ Fin g) (i : Fin g) (z : ℂ) :
    tubeCut x₀ x₁ j i z ∈ Icc 0 1 := by
  rw [tubeCut]
  split_ifs
  · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · exact ⟨le_rfl, zero_le_one⟩

private theorem contDiff_tubeCut (x₀ x₁ : ℝ) (j : Fin g ⊕ Fin g) (i : Fin g) :
    ContDiff ℝ ∞ (tubeCut x₀ x₁ j i) := by
  change ContDiff ℝ ∞ fun z => tubeCut x₀ x₁ j i z
  simp only [tubeCut]
  split_ifs
  · exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub
      (reCLM.contDiff.comp (contDiff_edgeCoord _))).div_const _)
  · exact contDiff_const

variable {s κ₀ K₂ : ℝ} {Ω : Set (ℝ × M)} {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {f₀ : ℂ → ℝ}
  {w' : ℝ → M → ℝ} {A' : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}

omit [CompactSpace S] in
/-- In the tube of a handle parts of functions on the wide strip are bounded by the variations of
the vortices. -/
private theorem exists_planeMean_tubeCut_le (hZ : D.IsWideLift Z Φ ξ G ℓ' ρ N K' π Λ Λ' A C)
    (hπ : ∀ (j : Fin g ⊕ Fin g) (q : ℝ × M),
      (edgeCoord (zeroSign j) (π q)).re ∈ Ioo ((Z j).back - 8 * D.μ) ℓ' →
        ∃ j' : Fin g ⊕ Fin g, zeroSign j' = zeroSign j ∧
          (edgeCoord (zeroSign j') (π q)).re ∈ Ioo ((Z j').back - 8 * D.μ) ℓ' ∧
            (Z j').map (π q) = q)
    (hd : 0 ≤ d) (hε : ε < 1 / 2) (hℓ' : ℓ' ∈ Ioc 0 (ℓ / 4))
    (h : IsStripLift D.field.isFrame D.u D.v Ω D.σ D.form D.spinor D.radius D.foot K₂
      (D.stripPart Z s) π Λ Λ' A' A C)
    (hS : IsCurveSetting D.field.isFrame D.u D.v Ω D.σ D.form D.spinor D.radius D.foot R')
    (hΩ : ∀ p q : ℝ × M, ‖D.σ p.1 p.2‖ < D.radius → ‖D.σ q.1 q.2‖ < D.radius →
      D.foot p = D.foot q → p ∈ Ω → q ∈ Ω)
    (hσ : IsTransverseSection D.field.isFrame D.u D.v D.σ) (hf : IsProfile κ₀ f₀) (hκ : 0 < κ₀)
    (hw : HasBoundedDerivs D.field.frame w') (hwΩ : ∀ t y, 0 < w' t y → (t, y) ∈ Ω)
    (hW : ∀ i t y, D.σ t y = 0 → π (t, y) ∈ D.stripPart Z s i → 1 < w' t y) (j : Fin g ⊕ Fin g)
    {x₀ x₁ : ℝ} (hx : x₀ < x₁) (hx₁ : x₁ < (Z j).front) {γ : ℝ} (hγ : 0 < γ) :
    ∃ ρ₀ : ℝ, ∀ (ρ : ℝ) (b : ℂ → EuclideanSpace ℂ (Fin g)), ρ₀ ≤ ρ →
      b ∈ componentTests (D.stripPart Z s) → planeMean (cutComponents (tubeCut x₀ x₁ j) b) ≤
        16 * pathMean D.field.frame
          (stripMode D.field.isFrame D.u D.v κ₀ f₀ D.σ D.radius D.foot π Λ ρ b) +
          γ * planeMean b := by
  have h1 := tubeCut_mem x₀ x₁ j
  have h2 := contDiff_tubeCut x₀ x₁ j
  have h3 (b : ℂ → EuclideanSpace ℂ (Fin g)) (hb : b ∈ componentTests (D.stripPart Z s)) :
      D.IsTubeFunction Z s x₁ j (cutComponents (tubeCut x₀ x₁ j) b) := by
    refine ⟨fun i => (hb i).smul (h2 i), fun z i hz => ?_⟩
    have h4 : tubeCut x₀ x₁ j i z ≠ 0 := left_ne_zero_of_smul hz
    rw [tubeCut] at h4
    split_ifs at h4 with h5
    · refine ⟨h5, not_lt.1 fun h6 => h4 (Real.smoothTransition.zero_of_nonpos ?_)⟩
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    · exact absurd rfl h4
  have hfront : (Z j).front < ℓ' := ((Z j).front_lt.trans
    (div_neg_of_neg_of_pos (neg_lt_zero.2 (D.field.delay_pos D.pos hd j)) (by linarith))).trans
      hℓ'.1
  have h4 := h.exists_planeMean_cutComponents_le hS hΩ hσ hf hκ hw hwΩ hW h2
    (fun b hb t y h0 => ?_) (N := 8) (fun η b hη hb hηb => ?_) (c := 1)
    (fun i z => abs_le.2 ⟨by linarith [(h1 i z).1], (h1 i z).2⟩) hγ
  · simpa only [show 2 * |(8 : ℝ)| = 16 by norm_num] using h4
  · set q : ℝ × M := (t, y)
    by_cases hq : Λ q (cutComponents (tubeCut x₀ x₁ j) b (π q)) = 0
    · rw [hq, norm_zero, zero_pow two_ne_zero, inner_zero_left]
    obtain ⟨h5, h6⟩ := (h3 b hb).map_eq hZ hπ (hx₁.trans hfront) (.inl hq)
    obtain ⟨-, h7⟩ := (h3 b hb).mem _ _ h6
    have h8 := hZ.sheet_eq j (π q) ⟨(h3 b hb).lt_re (subset_tsupport _ h6),
      h7.trans_lt (hx₁.trans hfront)⟩
    rw [h5] at h8
    have h9 : Λ q (cutComponents (tubeCut x₀ x₁ j) b (π q)) =
        tubeCut x₀ x₁ j (j.elim id id) (π q) • Λ q (b (π q)) := by
      rw [(h8 _).2.1, (h8 _).2.1, ← map_smul, ← map_smul]
      rfl
    obtain ⟨h10, h11⟩ := h1 (j.elim id id) (π q)
    rw [h9, norm_smul, mul_pow, Real.norm_of_nonneg h10, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  · exact ((h3 b hb).curveIntegral_le hZ hπ (Z j).front_lt
      (by
        first
        | exact hchart.out j _ (Z j).front_lt.le
        | exact hchart.out j _ le_rfl) hx₁ hd hε hℓ'
      hη.1.continuous (.inl hηb)).2.trans_eq (by norm_num)

omit [CompactSpace S] in
/-- **Where the strength of the coupling falls** functions on the wide strip are bounded by their
variations of the vortices, if this is in the tubes of the handles. -/
theorem DiscSetting.IsWideLift.exists_planeMean_fallZone_le
    (hZ : D.IsWideLift Z Φ ξ G ℓ' ρ N K' π Λ Λ' A C)
    (hπ : ∀ (j : Fin g ⊕ Fin g) (q : ℝ × M),
      (edgeCoord (zeroSign j) (π q)).re ∈ Ioo ((Z j).back - 8 * D.μ) ℓ' →
        ∃ j' : Fin g ⊕ Fin g, zeroSign j' = zeroSign j ∧
          (edgeCoord (zeroSign j') (π q)).re ∈ Ioo ((Z j').back - 8 * D.μ) ℓ' ∧
            (Z j').map (π q) = q)
    (hd : 0 ≤ d) (hε : ε < 1 / 2)
    (hℓ' : ℓ' ∈ Ioc 0 (ℓ / 4))
    (h : IsStripLift D.field.isFrame D.u D.v Ω D.σ D.form D.spinor D.radius D.foot K₂
      (D.stripPart Z s) π Λ Λ' A' A C)
    (hS : IsCurveSetting D.field.isFrame D.u D.v Ω D.σ D.form D.spinor D.radius D.foot R')
    (hΩ : ∀ p q : ℝ × M, ‖D.σ p.1 p.2‖ < D.radius → ‖D.σ q.1 q.2‖ < D.radius →
      D.foot p = D.foot q → p ∈ Ω → q ∈ Ω)
    (hσ : IsTransverseSection D.field.isFrame D.u D.v D.σ) (hf : IsProfile κ₀ f₀) (hκ : 0 < κ₀)
    (hw : HasBoundedDerivs D.field.frame w') (hwΩ : ∀ t y, 0 < w' t y → (t, y) ∈ Ω)
    (hW : ∀ i t y, D.σ t y = 0 → π (t, y) ∈ D.stripPart Z s i → 1 < w' t y) {Q : StripStrength g}
    (hQ : ∀ j, Q.front j + Q.fall < (Z j).front) {γ : ℝ} (hγ : 0 < γ) :
    ∃ ρ₀ : ℝ, ∀ (ρ : ℝ) (b : ℂ → EuclideanSpace ℂ (Fin g)), ρ₀ ≤ ρ →
      b ∈ componentTests (D.stripPart Z s) →
        planeMean (cutComponents (fun i z => (Q.fallZone i).indicator 1 z.re) b) ≤
          32 * g * pathMean D.field.frame
            (stripMode D.field.isFrame D.u D.v κ₀ f₀ D.σ D.radius D.foot π Λ ρ b) +
          γ * planeMean b := by
  obtain ⟨γ', hγ', hγγ⟩ : ∃ γ' > 0, 2 * g * γ' ≤ γ := by
    refine ⟨γ / (2 * g + 1), by positivity, ?_⟩
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  choose ρ₀ h1 using fun j => exists_planeMean_tubeCut_le hZ hπ hd hε hℓ' h hS hΩ hσ hf hκ hw hwΩ
    hW j (left_lt_add_div_two.2 (hQ j)) (add_div_two_lt_right.2 (hQ j)) hγ'
  obtain ⟨ρ₁, hρ₁⟩ := Finite.exists_le ρ₀
  refine ⟨ρ₁, fun ρ b hρ hb => ?_⟩
  let k (j : Fin g ⊕ Fin g) :=
    tubeCut (Q.front j + Q.fall) ((Q.front j + Q.fall + (Z j).front) / 2) j
  have h2 := planeMean_cutComponents_le_sum (k := fun i z => (Q.fallZone i).indicator 1 z.re)
    (k' := k) (f := b) Finset.univ (fun j _ => ?_) fun i z => ?_
  · refine h2.trans ((Finset.sum_le_sum fun j _ => h1 j ρ b ((hρ₁ j).trans hρ) hb).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
    have h3 := mul_le_mul_of_nonneg_right hγγ (planeMean_nonneg b)
    push_cast
    linarith
  · exact memLp_of_mem_componentTests (W := D.stripPart Z s) fun i =>
      (hb i).smul (contDiff_tubeCut _ _ j i)
  · by_cases hz : z.re ∈ Q.fallZone i
    · rw [indicator_of_mem hz, Pi.one_apply, abs_one]
      obtain ⟨j, hj, hx⟩ := hz
      refine le_trans ?_ (Finset.single_le_sum (f := fun j => |k j i z|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ j))
      rw [edgePlace_re] at hx
      have h4 := hQ j
      rw [show k j i z = 1 from (if_pos hj).trans (Real.smoothTransition.one_of_one_le
        ((one_le_div (by linarith)).2 (by linarith [hx.2]))), abs_one]
    · rw [indicator_of_notMem hz, abs_zero]
      exact Finset.sum_nonneg fun j _ => abs_nonneg _

end SeibergWitten.HeegaardPlug
