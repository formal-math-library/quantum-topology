/-
The surface of a constant disc behind the edges.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripEdge
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartFactor

/-!
# Edges that do not move

The field that follows a constant disc does not move, and neither does its normal section. We show
that the coordinates of its surface behind the edges are static, too.

## Main definition

* `SeibergWitten.HeegaardPlug.DiscSetting.IsAtRest`: nothing of the setting moves.

## Main result

* `SeibergWitten.HeegaardPlug.DiscSetting.IsEdgeSheet.eq_of_isAtRest`: **the edges of a surface at
  rest** are the products of a line with curves in the slice, with static frames.
-/

open Complex SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ a₀ a₁ b₁ t : ℝ} {X : Fin g ⊕ Fin g → ℂ → ℂ}
  {q : ℂ → SymmetricProductSpace S g}

/-- Nothing of the setting `D` moves: neither the surface nor the field and its normal section. -/
structure DiscSetting.IsAtRest (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t) : Prop where
  curve_eq (j : Fin g ⊕ Fin g) (r t : ℝ) : D.curve j (r, t) = D.curve j (0, t)
  field_eq (r : ℝ) : D.v r = D.v 0
  section_eq (r : ℝ) : D.σ r = D.σ 0
  foot_eq (r : ℝ) (y : M) (h : ‖D.σ 0 y‖ < D.radius) : D.foot (r, y) = (r, (D.foot (0, y)).2)

/-- The derivative of a curve that does not move. -/
private theorem fderiv_curve {ξ : ℝ × ℝ → ℂ} (hξ : ∀ r t, ξ (r, t) = ξ (0, t)) (r t : ℝ) :
    fderiv ℝ ξ (r, t) = fderiv ℝ ξ (0, t) := by
  have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := ξ) (x := (0, t)) (r, (0 : ℝ))
  have h2 : (fun x => ξ (x + (r, 0))) = ξ := funext fun x => by
    rw [show x + (r, 0) = (x.1 + r, x.2) from Prod.ext rfl (add_zero _), hξ, ← hξ x.1]
  rw [h2] at h1
  rw [h1, Prod.mk_add_mk, zero_add, add_zero]

/-- The field along a curve that does not move. -/
private theorem guide_eq {σ K κ ℓ η μ d D : ℝ} {ν : ℂ × ℝ → ℂ} {h : ℝ → ℝ} {ξ : ℝ × ℝ → ℂ}
    {V : ℝ × ℂ × ℝ → ℂ × ℝ} (hV : IsGuide σ K κ ℓ η μ d D ν h ξ V)
    (hξ : ∀ r t, ξ (r, t) = ξ (0, t)) (r : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 D) :
    V (r, ξ (0, t), t) = V (0, ξ (0, t), t) := by
  obtain ⟨c, hc, h1⟩ := hV.exists_smul_eq r t ht
  obtain ⟨c', hc', h2⟩ := hV.exists_smul_eq 0 t ht
  have h3 := hV.turnSq_eq_one r t ht
  have h4 := hV.turnSq_eq_one 0 t ht
  rw [hξ r] at h1 h3
  rw [fderiv_curve hξ r t, ← h2] at h1
  have h6 := congrArg (turnSq (ν (ξ (0, t), t))) h1
  rw [turnSq_smul, turnSq_smul, h3, h4, mul_one, mul_one, sq_eq_sq₀ hc.le hc'.le] at h6
  rw [h6] at h1
  exact smul_right_injective _ hc'.ne' h1

/-- The frame of the normal planes along a curve that does not move. -/
private theorem guideFrame_eq {σ : ℝ} {ν : ℂ × ℝ → ℂ} {ξ : ℝ × ℝ → ℂ} {V : ℝ × ℂ × ℝ → ℂ × ℝ}
    (hξ : ∀ r t, ξ (r, t) = ξ (0, t)) {r t : ℝ} (hV : V (r, ξ (0, t), t) = V (0, ξ (0, t), t)) :
    guideFrame σ ν ξ V (r, t) = guideFrame σ ν ξ V (0, t) := by
  simp only [guideFrame, guidePart, guideSpeed, guideField, guideTurn, fderiv_curve hξ r t, hξ r t,
    hV]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The tangent vectors of a sheet that does not move. -/
private theorem mfderiv_sheet {V : Set ℂ} (hV : IsOpen V) {G : ℂ → ℝ × M} {k : ℝ}
    (hG : ∀ z ∈ V, G z = (k * z.im, (G z.re).2)) {z : ℂ} (hz : z ∈ V)
    (hd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G z.re) (a : ℂ) :
    (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G z a : ℝ × EuclideanSpace ℝ (Fin 3)) =
      (k * a.im, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun x : ℝ => (G x).2) z.re a.re) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun x : ℝ => (G x).2) z.re :=
    (hd.comp z.re (ofRealCLM.differentiableAt.mdifferentiableAt)).snd
  have h2 := (h1.hasMFDerivAt.comp z reCLM.hasFDerivAt.hasMFDerivAt)
  have h3 := ((imCLM.hasFDerivAt (x := z)).const_smul k).hasMFDerivAt.prodMk h2
  have h4 := h3.congr_of_eventuallyEq (f₁ := G) (Filter.eventually_of_mem (hV.mem_nhds hz) hG)
  rw [h4.mfderiv]
  rfl

/-- **The edges of a surface at rest** are the products of a line with curves in the slice, with
static frames. -/
theorem DiscSetting.IsEdgeSheet.eq_of_isAtRest [MeasurableSpace M] [BorelSpace M]
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t} (hD : D.IsAtRest) {A : EdgeAxis w d}
    {j : Fin g ⊕ Fin g} {C x₀ x₁ : ℝ} {F₁ : ℂ → ℝ × M} {E k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {n n' : ℂ → ℂ}
    {S₀ : ℂ → ℂ →L[ℝ] ℂ} {B : Set ℝ} {m c' : ℂ → ℝ} (hε : 0 < 1 - 2 * ε)
    (h : D.IsEdgeSheet A j C x₀ x₁ F₁ E k' n n' S₀ B m c') {z : ℂ}
    (hz : z ∈ edgePart j (x₁ - 8 * D.μ) (ℓ / 4)) :
    F₁ z = ((1 - 2 * ε) * z.im, (F₁ z.re).2) ∧ E z = E z.re ∧ k' z = k' z.re := by
  obtain ⟨A₁, A', Q, hF, hA⟩ := h.exists_isSurfaceChart
  have hre (z : ℂ) : (edgeCoord (zeroSign j) (z.re : ℂ)).re = (edgeCoord (zeroSign j) z).re ∧
      (edgeCoord (zeroSign j) (z.re : ℂ)).im = 0 := ⟨rfl, rfl⟩
  have hvec {p p' : ℝ × M} (hp : p.2 = p'.2) {x y : ℍ[ℝ]}
      (hxy : (tangentVector D.field.frame p x : ℝ × EuclideanSpace ℝ (Fin 3)) =
        tangentVector D.field.frame p' y) : x = y := by
    obtain ⟨t, p⟩ := p
    obtain ⟨t', p'⟩ := p'
    obtain rfl : p = p' := hp
    exact injective_tangentVector D.field.isFrame (p := (t, p)) hxy
  have key (z : ℂ) (hz : z ∈ edgePart j (x₁ - 8 * D.μ) (ℓ / 4)) :
      F₁ z = ((1 - 2 * ε) * z.im, (F₁ z.re).2) ∧ E z = E z.re := by
    rcases lt_or_ge (-D.field.delay j / (1 - 2 * ε)) (edgeCoord (zeroSign j) z).re with h1 | h1
    · obtain ⟨h2, -, -, h3⟩ := h.line z ⟨h1, hz.2⟩
      obtain ⟨h2', -, -, h3'⟩ := h.line z.re ⟨h1, hz.2⟩
      simp only [edgeTime, (hre z).1, (hre z).2, mul_zero] at h2 h2' h3 h3'
      have h4 : (F₁ z).2 = (F₁ z.re).2 := by rw [h2, h2', hD.curve_eq]
      refine ⟨by rw [← h4, h2]; rfl, ContinuousLinearMap.ext fun b => hvec h4 ?_⟩
      rw [h3, h3', guideFrame_eq (hD.curve_eq j), hD.curve_eq,
        hD.curve_eq j ((1 - 2 * ε) * (edgeCoord (zeroSign j) (z.re : ℂ)).im)]
      · rfl
      split_ifs with h5
      · rfl
      · rw [guide_eq (D.isDiscSection.isGuided.isGuide j) (hD.curve_eq j)]
        refine ⟨not_le.1 h5, ?_⟩
        rw [div_lt_iff₀ hε] at h1
        linarith
    · obtain ⟨h2, -, -, -, h3⟩ := h.axis z ⟨hz.1, h1⟩
      obtain ⟨h2', -, -, -, h3'⟩ := h.axis z.re ⟨hz.1, h1⟩
      have h4 : (F₁ z).2 = (F₁ z.re).2 := by rw [h2, h2', (hre z).1]
      refine ⟨by rw [← h4, h2], ContinuousLinearMap.ext fun b => hvec h4 ?_⟩
      rw [(h3 b).2, (h3' b).2, (hre z).1]
  refine ⟨(key z hz).1, (key z hz).2, ?_⟩
  have hd (z : ℂ) (hz : z ∈ edgePart j (x₁ - 8 * D.μ) (ℓ / 4)) :
      MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F₁ z := by
    obtain ⟨N, G, J, hG, hzN, hN⟩ := hF.exists_isComplexChart z hz
    have h1 : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (z, 0) :=
      (hG.contMDiffOn.contMDiffAt (hG.isOpen.mem_nhds hzN)).mdifferentiableAt (by simp)
    refine (h1.comp z (f := fun x : ℂ => (x, (0 : ℂ)))
      (differentiableAt_id.prodMk (differentiableAt_const (0 : ℂ))).mdifferentiableAt
        ).congr_of_eventuallyEq ?_
    filter_upwards [(Continuous.prodMk_left (0 : ℂ)).continuousAt.eventually
      (hG.isOpen.mem_nhds hzN)] with x hx
    exact (hN x hx).2.1.symm
  have hd' (z : ℂ) (hz : z ∈ edgePart j (x₁ - 8 * D.μ) (ℓ / 4)) :=
    mfderiv_sheet hF.isOpen (fun z hz => (key z hz).1) hz (hd z.re hz)
  -- the surface is holomorphic, so the factor `n` is one
  have hn (z : ℂ) (hz : z ∈ edgePart j (x₁ - 8 * D.μ) (ℓ / 4)) : n z = 1 ∧ ∃ x ≠ 0,
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F₁ z (1 : ℂ) = tangentVector D.field.frame (F₁ z) x := by
    obtain ⟨x, hx⟩ := surjective_tangentVector (he := D.field.isFrame) (p := F₁ z)
      (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F₁ z (1 : ℂ))
    have hx0 : x ≠ 0 := by
      intro h0
      have h2 := (hF.norm_le z hz 1 0 x hx.symm).1
      rw [h0, map_zero, add_zero, norm_zero, mul_zero, norm_le_zero_iff] at h2
      exact one_ne_zero (congrArg Prod.fst h2)
    refine ⟨?_, x, hx0, hx.symm⟩
    have h1 : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F₁ z I =
        tangentVector D.field.frame (F₁ z) ((1 - 2 * ε : ℝ) : ℍ[ℝ]) :=
      (hd' z hz I).trans (Prod.ext (by simp [tangentVector])
        ((map_zero _).trans (by simp [tangentVector]; rfl)))
    have h2 : x.re = 0 := (congrArg Prod.fst (hx.trans (hd' z hz 1))).trans (mul_zero _)
    obtain ⟨h3, -, h4⟩ := hF.imQ_mul_eq_add D.isDiscSection.isCurveSetting
      (fun z hz => ⟨D.region_subset (h.mem_region z hz).1, (h.mem_region z hz).2.1⟩) hz
      (h.factors z hz).1 (fun b => (hA z hz b).1) (fun b => (hA z hz b).2) hx.symm h1
    have h5 := congrArg (fun y => (y * star x).re) h4
    simp only [mul_assoc, Quaternion.self_mul_star, add_mul, smul_mul_assoc,
      Quaternion.mul_coe_eq_smul, Quaternion.coe_mul_eq_smul, Quaternion.re_smul, Quaternion.re_add,
      Quaternion.re_star, Quaternion.re_coe, imQ_re, h2, mul_zero, add_zero, smul_eq_mul] at h5
    exact Complex.ext h3 ((mul_eq_zero.1 h5.symm).resolve_right
      fun h => hx0 (Quaternion.normSq_eq_zero.1 h))
  obtain ⟨h1, x, hx0, hx⟩ := hn z hz
  obtain ⟨h2, y, -, hy⟩ := hn z.re hz
  have h3 : x = y := hvec (p := F₁ z) (p' := F₁ z.re) (congrArg Prod.snd (key z hz).1 :) (by
    rw [← hx, ← hy, hd' z hz, hd' z.re hz, ofReal_re])
  have h4 : D.σ = fun _ => D.σ 0 := funext hD.section_eq
  refine ContinuousLinearMap.ext fun b => mul_left_cancel₀ hx0 ?_
  rw [(h.factors z hz).2.2.2.2 b x hx, h3, (h.factors z.re hz).2.2.2.2 b y hy, h1, h2, hD.field_eq,
    hD.field_eq (F₁ z.re).1, derivMap_apply, derivMap_apply, h4, (key z hz).2,
    (congrArg Prod.snd (key z hz).1 : (F₁ z).2 = _)]
  simp [pathDeriv]

end SeibergWitten.HeegaardPlug
