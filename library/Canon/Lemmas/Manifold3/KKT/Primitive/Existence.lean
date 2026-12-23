/-
Primitives of differences of propagators.
-/
import Canon.Lemmas.Manifold.Propagator.OneForms
import Canon.Lemmas.Manifold3.KKT.Primitive.DiagonalStep
import Canon.Lemmas.Manifold3.KKT.Primitive.Exact
import Canon.Lemmas.Manifold3.KKT.Primitive.DiagonalInterpolation
import Canon.Lemmas.Manifold3.KKT.Primitive.InfinityStep
import Canon.Lemmas.Manifold3.KKT.Primitive.SideStep
import Canon.Manifold3.RationalHomologySphere

/-!
# The difference of two propagators

The difference of two propagators for one framing is a closed antisymmetric tame form.  Three
corrections make it extend by zero to the diagonal and the lines at infinity, and the closed form
so obtained on the square of the manifold is exact, with an antisymmetric primitive that pulls
back to zero on these.  So the difference has a primitive that vanishes on the boundary.

## Main results

* `Manifold3.KKT.isReducible_sub`: the difference.
* `Manifold3.KKT.isTame_of_isSmoothForm`: smooth forms vanishing on the diagonal and the lines.
* `Manifold3.KKT.exists_isPrimitive`: the primitive.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.KKT

open Manifold

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The model of pairs of points of three-manifolds. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M]
  {o : Orientation (𝓡 3) M} {e : E₃ → M} {r : ℝ}
  {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {η₀ η₁ : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- Forms with the same boundary value differ by a flat form. -/
theorem isFlatAlong_sub_of_hasBoundaryValue {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {k : ℕ} {Q : P → M × M} {dom : Set P} {depth : Fin k → P →L[ℝ] ℝ} {G : P → E₃}
    (h₀ : HasBoundaryValue η₀ Q dom depth G) (h₁ : HasBoundaryValue η₁ Q dom depth G) :
    IsFlatAlong I₂ (η₁ - η₀) Q dom depth := by
  obtain ⟨F₀, hF₀, hi₀, hf₀⟩ := h₀
  obtain ⟨F₁, hF₁, hi₁, hf₁⟩ := h₁
  refine ⟨F₁ - F₀, hF₁.sub hF₀, fun x hx hp => ?_, fun i x hx h0 v hv => ?_⟩
  · rw [Pi.sub_apply, hi₁ x hx hp, hi₀ x hx hp]
    ext v
    rfl
  · rw [show v = ![v 0, v 1] from List.ofFn_inj.1 rfl, Pi.sub_apply,
      ContinuousAlternatingMap.sub_apply, hf₁ i x hx h0 _ _ (hv 0) (hv 1),
      hf₀ i x hx h0 _ _ (hv 0) (hv 1), sub_self]

variable [T2Space M]

/-- **The difference of two propagators is reducible.** -/
theorem isReducible_sub (h₀ : IsPropagator o e r τ η₀) (h₁ : IsPropagator o e r τ η₁) :
    IsReducible e r (η₁ - η₀) := by
  obtain ⟨hs, hc₀, hd₀, ha₀, hf₀, hi₀, hj₀⟩ := h₀
  obtain ⟨-, hc₁, hd₁, ha₁, hf₁, hi₁, hj₁⟩ := h₁
  have hsm : ∀ {η : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ},
      (∀ p₀ : M × M, ContDiffOn ℝ ∞ (formInChartB I₂ p₀ η) ((extChartAt I₂ p₀).target ∩
        (extChartAt I₂ p₀).symm ⁻¹' {p | p.1 ≠ p.2 ∧ p.1 ≠ e 0 ∧ p.2 ≠ e 0})) →
      IsSmoothFormOn I₂ (finitePairs e) η := fun h p hp =>
    contDiffWithinAt_formInChartB_of_contDiffOn (isOpen_finitePairs e) hp (h p)
  have hS := (hsm hc₁).sub (hsm hc₀)
  have hanti : ∀ p ∈ finitePairs e,
      pullback I₂ I₂ Prod.swap (η₁ - η₀) p = -(η₁ - η₀) p := by
    rintro ⟨x, y⟩ ⟨hne, hx, hy⟩
    refine ContinuousAlternatingMap.ext fun (v : Fin 2 → E₃ × E₃) => ?_
    rw [pullback_swap_apply]
    show η₁ (y, x) (fun i => ((v i).2, (v i).1)) - η₀ (y, x) (fun i => ((v i).2, (v i).1)) =
      -(η₁ (x, y) v - η₀ (x, y) v)
    have e₁ : (fun i => ((v i).2, (v i).1)) = ![((v 0).2, (v 0).1), ((v 1).2, (v 1).1)] :=
      List.ofFn_inj.1 rfl
    have e₂ : ![((v 0).1, (v 0).2), ((v 1).1, (v 1).2)] = v := List.ofFn_inj.1 rfl
    have key : ∀ η : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ,
        (∀ a b a' b' : E₃, η (y, x) ![(b, a), (b', a')] = -η (x, y) ![(a, b), (a', b')]) →
        η (y, x) (fun i => ((v i).2, (v i).1)) = -η (x, y) v := fun η h =>
      (congrArg (η (y, x)) e₁).trans ((h _ _ _ _).trans (congrArg (fun w => -η (x, y) w) e₂))
    rw [key η₁ (ha₁ x y hne hx hy), key η₀ (ha₀ x y hne hx hy)]
    ring
  have hboth : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ} {Q : P → M × M}
      {dom O : Set P} {depth : Fin k → P →L[ℝ] ℝ}, IsPolarMap e Q dom depth O →
      IsFlatAlong I₂ (η₁ - η₀) Q dom depth → ∀ q,
        IsFlatBothWays (η₁ - η₀) Q dom depth q := by
    intro P _ _ k Q dom O depth hQ hflat q
    refine ⟨hflat.isFlatAt q, hQ.isFlatAt_swap_iff.1 (((hflat.isFlatAt q).smul (-1)).congr
      (Eventually.of_forall fun x hx hp => ?_))⟩
    rw [hanti _ (hQ.mapsTo x ((hQ.mem_iff x).1 hx).1 hp), Pi.smul_apply, neg_one_smul]
  refine ⟨⟨hS,
    fun x q _ _ => hboth (isPolarMap_diagonal e x)
      (isFlatAlong_sub_of_hasBoundaryValue (hf₀ x).1 (hf₁ x).1) q,
    fun x q _ _ => hboth (isPolarMap_first hs x)
      (isFlatAlong_sub_of_hasBoundaryValue (hf₀ x).2 (hf₁ x).2) q,
    fun q _ _ => hboth (isPolarMap_infinity hs) (isFlatAlong_sub_of_hasBoundaryValue hi₀ hi₁) q,
    fun q _ _ => hboth (isPolarMap_faster hs) (isFlatAlong_sub_of_hasBoundaryValue hj₀ hj₁) q⟩,
    fun p hp => ?_, hanti⟩
  rw [(hsm hc₁).extDeriv_sub (hsm hc₀) hp, hd₁ p hp.1 hp.2.1 hp.2.2, hd₀ p hp.1 hp.2.1 hp.2.2,
    sub_self]

omit [T2Space M] in
/-- A smooth form that pulls back to zero along maps through which the faces factor is flat. -/
theorem isFlatAt_of_pullback_eq_zero {n m : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {β : (p : M × M) → TangentSpace I₂ p [⋀^Fin n]→L[ℝ] ℝ} (hβ : IsSmoothForm I₂ β)
    {Q : P → M × M} {dom O : Set P} {depth : Fin m → P →L[ℝ] ℝ} (hQ : IsPolarMap e Q dom depth O)
    {q : P} (hq : q ∈ dom)
    (hface : ∀ x ∈ dom, ∀ i, depth i x = 0 → ∃ (π : P →L[ℝ] P) (g : P → M) (j : M → M × M),
      pullback (𝓡 3) I₂ j β = 0 ∧ π x = x ∧ (∀ v, depth i v = 0 → π v = v) ∧
      MDifferentiableAt 𝓘(ℝ, P) (𝓡 3) g x ∧ MDifferentiable (𝓡 3) I₂ j ∧
      (fun y => Q (π y)) =ᶠ[𝓝 x] fun y => j (g y)) :
    IsFlatAt I₂ β Q dom depth q := by
  have hqO := ((hQ.mem_iff q).1 hq).1
  refine ⟨O, hQ.isOpen, hqO, fun x => (show P [⋀^Fin n]→L[ℝ] ℝ from pullback 𝓘(ℝ, P) I₂ Q β x),
    fun x hx => ?_, fun _ _ _ => rfl, fun i x hx h0 v hv => ?_⟩
  · have h1 := (hβ.isSmoothFormOn univ).pullback hQ.isOpen hQ.smooth (fun y _ => mem_univ _) x
      hx.2
    rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at h1
    set G : P → P [⋀^Fin n]→L[ℝ] ℝ := fun y => pullback 𝓘(ℝ, P) I₂ Q β y
    rw [show formInChartB 𝓘(ℝ, P) x G = G from formInChart_modelSpace 𝓘(ℝ, P) (V := ℝ) (k := n) x G,
      show extChartAt 𝓘(ℝ, P) x x = x by simp [chartAt_self_eq]] at h1
    exact h1.contDiffWithinAt
  · obtain ⟨π, g, j, hj, hπx, hπv, hg, hjd, hev⟩ := hface x hx.1 i h0
    have hzero : pullback 𝓘(ℝ, P) I₂ (fun y => j (g y)) β x v = 0 := by
      show β (j (g x)) (fun l => mfderiv 𝓘(ℝ, P) I₂ (j ∘ g) x (v l)) = 0
      rw [mfderiv_comp x (hjd (g x)) hg]
      exact congrArg (fun A => A fun l => mfderiv 𝓘(ℝ, P) (𝓡 3) g x (v l)) (congrFun hj (g x))
    refine Eq.trans ?_ hzero
    show β (Q x) (fun l => mfderiv 𝓘(ℝ, P) I₂ Q x (v l)) =
      β (j (g x)) fun l => mfderiv 𝓘(ℝ, P) I₂ (fun y => j (g y)) x (v l)
    rw [show j (g x) = Q x from hev.self_of_nhds.symm.trans (congrArg Q hπx), ← hev.mfderiv_eq]
    have hQx : MDifferentiableAt 𝓘(ℝ, P) I₂ Q (π x) := by
      rw [hπx]
      exact (hQ.smooth x hx.2).mdifferentiableAt (by simp)
    have key := mfderiv_comp x hQx π.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, π.fderiv] at key
    refine congrArg (β (Q x)) (funext fun l => ?_)
    refine Eq.trans ?_ (congrArg (fun A => A (v l)) key).symm
    show _ = mfderiv 𝓘(ℝ, P) I₂ Q (π x) (π (v l))
    rw [hπx, hπv _ (hv l)]

/-- **A smooth antisymmetric form that vanishes on the diagonal and the lines at infinity is
tame.** -/
theorem isTame_of_isSmoothForm {n : ℕ} (hs : IsStandardAtInfinity o e r τ)
    {β : (p : M × M) → TangentSpace I₂ p [⋀^Fin n]→L[ℝ] ℝ} (hβ : IsSmoothForm I₂ β)
    (hβa : pullback I₂ I₂ Prod.swap β = -β)
    (hl : pullback (𝓡 3) I₂ (fun y : M => (e 0, y)) β = 0)
    (hd : pullback (𝓡 3) I₂ (fun x : M => (x, x)) β = 0) : IsTame e r β := by
  have hboth : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ} {Q : P → M × M}
      {dom O : Set P} {depth : Fin k → P →L[ℝ] ℝ} {q : P}, IsPolarMap e Q dom depth O →
      IsFlatAt I₂ β Q dom depth q → IsFlatBothWays β Q dom depth q := by
    intro P _ _ k Q dom O depth q hQ hflat
    refine ⟨hflat, hQ.isFlatAt_swap_iff.1 ((hflat.smul (-1)).congr
      (Eventually.of_forall fun x hx hp => ?_))⟩
    rw [hβa, Pi.smul_apply, neg_one_smul]
    rfl
  have hje : MDifferentiable (𝓡 3) I₂ fun y : M => (e 0, y) :=
    (contMDiff_mk_left (e 0)).mdifferentiable (by simp)
  have hjd : MDifferentiable (𝓡 3) I₂ fun x : M => (x, x) :=
    (contMDiff_id.prodMk contMDiff_id : ContMDiff (𝓡 3) I₂ ∞ fun x : M => (x, x)).mdifferentiable
      (by simp)
  refine ⟨hβ.isSmoothFormOn _, fun x₀ q hq _ => hboth (isPolarMap_diagonal e x₀) ?_,
    fun x₀ q hq _ => hboth (isPolarMap_first hs x₀) ?_,
    fun q hq _ => hboth (isPolarMap_infinity hs) ?_, fun q hq _ => hboth (isPolarMap_faster hs) ?_⟩
  · refine isFlatAt_of_pullback_eq_zero hβ (isPolarMap_diagonal e x₀) hq
      fun x hx i (h0 : x.2.1 = 0) =>
      ⟨(ContinuousLinearMap.fst ℝ E₃ (ℝ × E₃)).prod ((0 : E₃ × ℝ × E₃ →L[ℝ] ℝ).prod
        ((ContinuousLinearMap.snd ℝ ℝ E₃).comp (ContinuousLinearMap.snd ℝ E₃ (ℝ × E₃)))),
        fun y => (extChartAt (𝓡 3) x₀).symm y.1, fun z => (z, z), hd, ?_, ?_, ?_, hjd,
        Eventually.of_forall fun y => ?_⟩
    · exact Prod.ext rfl (Prod.ext h0.symm rfl)
    · exact fun v (hv : v.2.1 = 0) => Prod.ext rfl (Prod.ext hv.symm rfl)
    · exact ((contMDiffAt_chartInverse x₀ hx.1.1).comp x
        contDiff_fst.contMDiff.contMDiffAt).mdifferentiableAt (by simp)
    · show ((extChartAt (𝓡 3) x₀).symm y.1, (extChartAt (𝓡 3) x₀).symm (y.1 + (0 : ℝ) • y.2.2)) = _
      rw [zero_smul, add_zero]
  · refine isFlatAt_of_pullback_eq_zero hβ (isPolarMap_first hs x₀) hq fun x hx i (h0 : x.1 = 0) =>
      ⟨(0 : ℝ × E₃ × E₃ →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ (E₃ × E₃)),
        fun y => (extChartAt (𝓡 3) x₀).symm y.2.2, fun z => (e 0, z), hl, ?_, ?_, ?_, hje,
        Eventually.of_forall fun y => ?_⟩
    · exact Prod.ext h0.symm rfl
    · exact fun v (hv : v.1 = 0) => Prod.ext hv.symm rfl
    · exact ((contMDiffAt_chartInverse x₀ hx.2.2.2.1).comp x
        contDiff_snd.snd.contMDiff.contMDiffAt).mdifferentiableAt (by simp)
    · show (e ((0 : ℝ) • y.2.1), _) = _
      rw [zero_smul]
      rfl
  · refine isFlatAt_of_pullback_eq_zero hβ (isPolarMap_infinity hs) hq fun x hx i h0 => ?_
    fin_cases i
    · refine ⟨(0 : ℝ × ℝ × E₃ × E₃ →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ (ℝ × E₃ × E₃)),
        fun _ => e 0, fun z => (z, z), hd, Prod.ext (show x.1 = 0 from h0).symm rfl,
        fun v (hv : v.1 = 0) => Prod.ext hv.symm rfl, mdifferentiableAt_const, hjd,
        Eventually.of_forall fun y => ?_⟩
      show (e ((0 : ℝ) • y.2.2.1), e ((0 : ℝ) • (y.2.2.1 + y.2.1 • y.2.2.2))) = _
      rw [zero_smul, zero_smul]
    · refine ⟨(ContinuousLinearMap.fst ℝ ℝ (ℝ × E₃ × E₃)).prod ((0 : ℝ × ℝ × E₃ × E₃ →L[ℝ] ℝ).prod
          ((ContinuousLinearMap.snd ℝ ℝ (E₃ × E₃)).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × E₃ × E₃)))),
        fun y => e (y.1 • y.2.2.1), fun z => (z, z), hd,
        Prod.ext rfl (Prod.ext (show x.2.1 = 0 from h0).symm rfl),
        fun v (hv : v.2.1 = 0) => Prod.ext rfl (Prod.ext hv.symm rfl), ?_, hjd,
        Eventually.of_forall fun y => ?_⟩
      · exact ((hs.1.contMDiffAt (hs.mem_ball hx.2.2.2.2.2.1)).comp x
          (contDiff_fst.smul contDiff_snd.snd.fst).contMDiff.contMDiffAt).mdifferentiableAt
            (by simp)
      · show (e (y.1 • y.2.2.1), e (y.1 • (y.2.2.1 + (0 : ℝ) • y.2.2.2))) = _
        rw [zero_smul, add_zero]
  · refine isFlatAt_of_pullback_eq_zero hβ (isPolarMap_faster hs) hq fun x hx i h0 => ?_
    fin_cases i
    · refine ⟨(0 : ℝ × ℝ × E₃ × E₃ →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ (ℝ × E₃ × E₃)),
        fun _ => e 0, fun z => (z, z), hd, Prod.ext (show x.1 = 0 from h0).symm rfl,
        fun v (hv : v.1 = 0) => Prod.ext hv.symm rfl, mdifferentiableAt_const, hjd,
        Eventually.of_forall fun y => ?_⟩
      show (e (((0 : ℝ) * y.2.1) • y.2.2.1), e ((0 : ℝ) • y.2.2.2)) = _
      rw [zero_mul, zero_smul, zero_smul]
    · refine ⟨(ContinuousLinearMap.fst ℝ ℝ (ℝ × E₃ × E₃)).prod ((0 : ℝ × ℝ × E₃ × E₃ →L[ℝ] ℝ).prod
          ((ContinuousLinearMap.snd ℝ ℝ (E₃ × E₃)).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × E₃ × E₃)))),
        fun y => e (y.1 • y.2.2.2), fun z => (e 0, z), hl,
        Prod.ext rfl (Prod.ext (show x.2.1 = 0 from h0).symm rfl),
        fun v (hv : v.2.1 = 0) => Prod.ext rfl (Prod.ext hv.symm rfl), ?_, hje,
        Eventually.of_forall fun y => ?_⟩
      · exact ((hs.1.contMDiffAt (hs.mem_ball hx.2.2.2.2.2.2)).comp x
          (contDiff_fst.smul contDiff_snd.snd.snd).contMDiff.contMDiffAt).mdifferentiableAt
            (by simp)
      · show (e ((y.1 * (0 : ℝ)) • y.2.2.1), _) = _
        rw [mul_zero, zero_smul]
        rfl

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- A flat one-form vanishes on the faces. -/
theorem IsFlatAlong.vanishesOnFaces {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}
    {μ : (p : M × M) → TangentSpace I₂ p [⋀^Fin 1]→L[ℝ] ℝ} {Q : P → M × M} {dom : Set P}
    {depth : Fin k → P →L[ℝ] ℝ} (h : IsFlatAlong I₂ μ Q dom depth) :
    VanishesOnFaces μ Q dom depth := by
  obtain ⟨F, hF, hFi, hFf⟩ := h
  refine ⟨F, hF, fun q hq hp => ?_,
    fun i q hq h0 a ha => hFf i q hq h0 ![a] fun l => by rw [Subsingleton.elim l 0]; exact ha⟩
  rw [hFi q hq hp]
  ext v
  rfl

/-- A tame antisymmetric primitive of the difference is a primitive in the sense of families. -/
theorem IsTame.isPrimitive (hs : IsStandardAtInfinity o e r τ)
    {μ : (p : M × M) → TangentSpace I₂ p [⋀^Fin 1]→L[ℝ] ℝ} (h : IsTame e r μ)
    (ha : ∀ p ∈ finitePairs e, pullback I₂ I₂ Prod.swap μ p = -μ p)
    (hd : ∀ p ∈ finitePairs e, Manifold.extDeriv I₂ μ p = η₁ p - η₀ p) :
    IsPrimitive e r η₀ η₁ μ where
  smooth := h.smooth
  deriv p h1 h2 h3 := hd p ⟨h1, h2, h3⟩
  antisymm x y hne hx hy a b := by
    have h1 := congrArg (fun A => A ![((a, b) : E₃ × E₃)]) (ha (x, y) ⟨hne, hx, hy⟩)
    simp only [ContinuousAlternatingMap.neg_apply] at h1
    refine Eq.trans (congrArg (μ (y, x)) (funext fun i => ?_))
      ((pullback_swap_apply μ (x, y) ![((a, b) : E₃ × E₃)]).symm.trans h1)
    fin_cases i
    rfl
  diagonal x₀ := (h.isFlatAlong_diagonal x₀).vanishesOnFaces
  firstInfinity x₀ := (h.isFlatAlong_first hs x₀).vanishesOnFaces
  infinity := (h.isFlatAlong_infinity hs).vanishesOnFaces
  fasterInfinity := (h.isFlatAlong_faster hs).vanishesOnFaces

/-- A primitive of the difference of two propagators, given an interpolation near the diagonal
and exactness of closed one-forms. -/
theorem exists_isPrimitive_of_interpolation [CompactSpace M] [ConnectedSpace M]
    (h₀ : IsPropagator o e r τ η₀) (h₁ : IsPropagator o e r τ η₁)
    (hH1 : ∀ ν : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ, IsSmoothForm (𝓡 3) ν →
      Manifold.extDeriv (𝓡 3) ν = 0 →
        ∃ g, IsSmoothForm (𝓡 3) g ∧ Manifold.extDeriv (𝓡 3) g = ν)
    {H : (M × M) × ℝ → M × M} {N : Set (M × M)} (hfst : ∀ p t, (H (p, t)).1 = p.1)
    (hone : ∀ p ∈ N, H (p, 1) = p)
    (hH : ∀ p ∈ N, ∀ t : ℝ, ContMDiffAt (I₂.prod 𝓘(ℝ)) I₂ ∞ H (p, t))
    (hloc : ∀ x₀ : M, ∀ z₀ ∈ (extChartAt (𝓡 3) x₀).target, ∃ W L, z₀ ∈ W ∧
      IsInterpolationInChart H x₀ W L ∧ ∀ z ∈ W, ∀ w ∈ W,
        ((extChartAt (𝓡 3) x₀).symm z, (extChartAt (𝓡 3) x₀).symm w) ∈ N) :
    ∃ μ, IsPrimitive e r η₀ η₁ μ := by
  classical
  have hs := h₀.1
  have hr := hs.2.1
  have hred := isReducible_sub h₀ h₁
  obtain ⟨μ₁, δ₁, c₁, z₁⟩ := hred.exists_infinityCorrection hs
  obtain ⟨μ₂, δ₂, ρ, hρ, hρr, c₂, z₂⟩ := exists_sideCorrection hs c₁.reducible
    (show (0 : ℝ) < r / 4 by linarith) (by linarith) z₁
  obtain ⟨μ₃, δ₃, Z, c₃, hZ, hDZ, z₃⟩ := c₂.reducible.exists_diagonalCorrection hs hρ
    (by linarith) z₂ hfst hone hH hloc
  -- the closed form on the square
  set F := finitePairs e
  have hF : IsOpen F := isOpen_finitePairs e
  set T : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ :=
    fun p => if p ∈ F then δ₃ p else 0
  have hTF : ∀ p ∈ F, T p = δ₃ p := fun p hp => if_pos hp
  have hTZ : ∀ p ∈ Z, T p = 0 := fun p hp => by
    by_cases hpF : p ∈ F
    · rw [hTF p hpF, z₃ p hp hpF]
    · exact if_neg hpF
  have hcase : ∀ p, p ∈ F ∨ p ∈ Z := fun p => or_iff_not_imp_right.2 fun hp =>
    ⟨fun h' => hp (hDZ p (Or.inl h')), fun h' => hp (hDZ p (Or.inr (Or.inl h'))),
      fun h' => hp (hDZ p (Or.inr (Or.inr h')))⟩
  have hT : IsSmoothForm I₂ T := by
    refine IsSmoothFormOn.isSmoothForm fun p _ => ?_
    rcases hcase p with hp | hp
    · exact (c₃.reducible.tame.smooth.congr hF hTF) p hp
    · exact ((isSmoothFormOn_zero (U := Z)).congr hZ hTZ) p hp
  have hTd : Manifold.extDeriv I₂ T = 0 := funext fun p => by
    rcases hcase p with hp | hp
    · rw [extDeriv_congr_of_eqOn hF hTF hp, c₃.reducible.closed p hp]
      rfl
    · rw [extDeriv_congr_of_eqOn (η' := (0 : ℝ) • T) hZ
        (fun q hq => by rw [hTZ q hq, Pi.smul_apply, hTZ q hq, smul_zero]) hp,
        Manifold.extDeriv_smul]
      simp
  have hTs : pullback I₂ I₂ Prod.swap T = -T := funext fun p => by
    by_cases hp : p ∈ F
    · refine ContinuousAlternatingMap.ext fun (v : Fin 2 → E₃ × E₃) => ?_
      have h2 := congrArg (fun A => A v) (c₃.reducible.antisymm p hp)
      simp only [pullback_swap_apply] at h2
      rw [pullback_swap_apply, hTF _ (swap_mem_finitePairs hp), Pi.neg_apply, hTF p hp]
      exact h2
    · refine ContinuousAlternatingMap.ext fun (v : Fin 2 → E₃ × E₃) => ?_
      rw [pullback_swap_apply]
      have hp' : p.swap ∉ F := fun h' => hp (by simpa using swap_mem_finitePairs h')
      simp [T, if_neg hp, if_neg hp']
      rfl
  have hTl : pullback (𝓡 3) I₂ (fun y : M => (e 0, y)) T = 0 := funext fun y => by
    ext v
    rw [pullback_apply, hTZ _ (hDZ _ (Or.inr (Or.inl rfl)))]
    rfl
  obtain ⟨β, hβ, hβd, hβa, hβl, -, hβdiag⟩ :=
    exists_antisymm_primitive_square (e 0) hH1 hT hTd hTs hTl
  have hβt := isTame_of_isSmoothForm hs hβ hβa hβl hβdiag
  refine ⟨μ₁ + μ₂ + μ₃ + β, (((c₁.tame.add c₂.tame).add c₃.tame).add hβt).isPrimitive hs
    (fun p hp => ?_) fun p hp => ?_⟩
  · simp only [pullback_add, Pi.add_apply, c₁.antisymm p hp, c₂.antisymm p hp, c₃.antisymm p hp,
      hβa, Pi.neg_apply]
    abel
  · have h12 := c₁.tame.smooth.add c₂.tame.smooth
    rw [(h12.add c₃.tame.smooth).extDeriv_add (hβ.isSmoothFormOn F) hp,
      h12.extDeriv_add c₃.tame.smooth hp, c₁.tame.smooth.extDeriv_add c₂.tame.smooth hp,
      c₁.deriv p hp, c₂.deriv p hp, c₃.deriv p hp, hβd, hTF p hp, Pi.sub_apply]
    abel

/-- **Two propagators of one framing differ by the derivative of a form that vanishes on the
boundary**, on a rational homology three-sphere. -/
theorem exists_isPrimitive {M : Type} [TopologicalSpace M] [ChartedSpace E₃ M]
    [IsManifold (𝓡 3) ∞ M] (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M)
    {o : Orientation (𝓡 3) M} {e : E₃ → M} {r : ℝ}
    {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    {η₀ η₁ : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ}
    (h₀ : IsPropagator o e r τ η₀) (h₁ : IsPropagator o e r τ η₁) :
    ∃ μ, IsPrimitive e r η₀ η₁ μ := by
  obtain ⟨-, _, _, -, _, _⟩ := hM
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E₃ M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : Nonempty M := ConnectedSpace.toNonempty
  obtain ⟨N, H, -, -, hfst, hone, hH, hloc⟩ := exists_interpolation M
  exact exists_isPrimitive_of_interpolation h₀ h₁
    (fun ν hν hd => exists_extDeriv_eq_of_finite_homology hν hd) hfst hone hH hloc

end Manifold3.KKT

end
