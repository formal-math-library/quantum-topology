import Canon.Lemmas.MonopoleFloer.BlownUp.GaugedSections
import Canon.Lemmas.MonopoleFloer.Push.RigidClock
import Canon.Lemmas.MonopoleFloer.SectionDeriv

/-!
# Lines cut by a section

At time zero a section of the line bundle of a basepoint has a transverse zero on the moduli space
of a trajectory of dimension two.  Then the linearised equation in Coulomb gauge has, in every
order, exactly one solution with a given derivative of the section.

## Main results

* `MonopoleFloer.IsBasepointSection.exists_eq_gaugeDirection`: transverse zeros in dimension two.
* `MonopoleFloer.IsCoulombFlow.apply_eq_mul_sectionDeriv`: derivatives of sections in an order.
* `MonopoleFloer.IsCoulombFlow.existsUnique_isLinearSolution`: lines cut by a section.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology BoundedContinuousFunction
open Set Manifold MeasureTheory UniformSpace Filter Function
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SemilinearFlow (IsHyperbolicAt IsFlowLine IsLinearSolution IsCircleAction rotate)
open FurtherProofs.MonopoleKnot hiding IsFlowLine

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)}
  {ι P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ} {s : ℝ}
  {q : P → Field Y → Field Y}
  {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)} (h : IsCoulombFlow hT b lam J s q N)

section Value

variable {γ : ℝ → BlownUp Y} {θ : ℝ → Y → ℝ} {v : ℝ → FrameFields e.isFrame SpinorPair} {p : Y}
  {σ : BlownUp Y → ℂ}

omit [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] in
/-- A section along a combination of variations and an infinitesimal gauge transformation. -/
theorem IsBasepointSection.sectionDeriv_add_gaugeDirection
    (hσ : IsBasepointSection e.toFun (direction e.isFrame u) p σ)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u))
    (hγ : IsConfiguration e.toFun (γ 0)) (h0 : σ (γ 0) = 0) {V : ℝ → Tangent Y}
    (hV : IsSmoothField ((V 0).1, (V 0).2.2)) {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    deriv (fun r : ℝ => σ ((γ 0).move r
      (V 0 + gaugeDirection (e := e.toFun) e.isFrame u (γ 0) f))) 0 = sectionDeriv σ γ V := by
  have h1 := isSmoothField_gaugeDirection e.isFrame hn hγ.1 hf
  have h2 := hσ.deriv_move_add_smul e.isFrame u hγ.1 hV h1 1 1
  rw [hσ.deriv_move_gaugeDirection e.isFrame u hγ.1 hf h1 h0, smul_zero, add_zero, one_smul,
    one_smul, one_smul] at h2
  exact h2

omit [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] in
/-- **Transverse zeros in dimension two**: decaying solutions along which the section has no
derivative are infinitesimal gauge transformations. -/
theorem IsBasepointSection.exists_eq_gaugeDirection {q : Field Y → Field Y}
    (hσ : IsBasepointSection e.toFun (direction e.isFrame u) p σ)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u))
    (hγ : IsConfiguration e.toFun (γ 0)) (h0 : σ (γ 0) = 0) {T : Set (ℝ → Tangent Y)}
    (hd : HasDimensionWithin e.isFrame u q T γ 2) (ht : IsTransverseAt e.isFrame u q σ T γ)
    {V : ℝ → Tangent Y} (hVT : V ∈ T) (hV : IsDecaying e.isFrame u γ V)
    (hV0 : linearisedFlow e.isFrame u q γ V = 0) (hσV : sectionDeriv σ γ V = 0) :
    ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
      V = fun t => gaugeDirection (e := e.toFun) e.isFrame u (γ t) f := by
  obtain ⟨v, hv, hb⟩ := hd
  set A : (Fin 2 → ℝ) →ₗ[ℝ] ℂ := Fintype.linearCombination ℝ fun i => sectionDeriv σ γ (v i)
  have hA {V : ℝ → Tangent Y} {c : Fin 2 → ℝ} {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
      (hVf : ∀ t, V t = ∑ i, c i • v i t + gaugeDirection (e := e.toFun) e.isFrame u (γ t) f) :
      sectionDeriv σ γ V = A c := by
    have h1 (i : Fin 2) := ((hv i).2.1.1.2 0).1
    have h2 : ∑ i, c i • v i 0 = c 0 • v 0 0 + c 1 • v 1 0 := Fin.sum_univ_two _
    have h3 := hσ.sectionDeriv_add_gaugeDirection hn hγ h0 (V := fun t => ∑ i, c i • v i t)
      (f := f) (by
        rw [h2]
        exact isSmoothField_add_smul (x := c 0 • (((v 0 0).1, (v 0 0).2.2) : Field Y))
          ⟨(c 0 • ContinuousLinearMap.id ℝ _).contMDiff.comp (h1 0).1,
            (c 0 • ContinuousLinearMap.id ℝ _).contMDiff.comp (h1 0).2⟩ (h1 1) (c 1)) hf
    rw [sectionDeriv, hVf, h3, sectionDeriv, h2,
      hσ.deriv_move_add_smul e.isFrame u hγ.1 (h1 0) (h1 1)]
    exact (Fin.sum_univ_two fun i => c i • sectionDeriv σ γ (v i)).symm
  have hA1 : Surjective A := fun z => by
    obtain ⟨V', hVT', hV', hV0', hz⟩ := ht z
    obtain ⟨c, ⟨f, hf, hVf⟩, -⟩ := hb V' hVT' hV' hV0'
    exact ⟨c, (hA hf hVf).symm.trans hz⟩
  have hA2 : Injective A := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp)).2 hA1
  obtain ⟨c, ⟨f, hf, hVf⟩, -⟩ := hb V hVT hV hV0
  obtain rfl : c = 0 := hA2 (by rw [← hA hf hVf, hσV, map_zero])
  exact ⟨f, hf, funext fun t => by simpa using hVf t⟩

omit [T2Space Y] [ConnectedSpace Y] in
include h in
/-- **The value at time zero** of a solution in an order, on a section with a zero there. -/
theorem IsCoulombFlow.apply_eq_mul_sectionDeriv (hu0 : ∀ x, u x ≠ 0)
    (hγ : ∀ t, IsConfiguration e.toFun (γ t)) (hv : IsCoulombPath u γ θ v)
    (hσ : IsBasepointSection e.toFun (direction e.isFrame u) p σ) (h0 : σ (γ 0) = 0) {n : ℕ}
    {L : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ] ℂ}
    (hL : ∀ w, HasDerivAt (fun t : ℝ =>
      σ (pairPoint e.toFun (extendedSection.symm ⇑(v 0 + t • w)).2)) (L (hT.embed (2 + n) w)) 0)
    {w : Completion (FrameFields e.isFrame SpinorPair)}
    {z : ℝ → Completion (FrameFields e.isFrame SpinorPair)} {r : ℝ}
    (hzw : z 0 = (hT.inclusion ^ n) w + r • J (hT.embed 2 (v 0))) {V : ℝ → Tangent Y}
    (hV : ∀ t, IsTangent e.toFun (γ t) (V t)) (hz : IsCoulombVariation hT J γ θ v z V) :
    L w = Complex.exp (θ 0 p * Complex.I) * sectionDeriv σ γ V := by
  obtain ⟨g, F, hg, -, hF0, -, -, hgV⟩ := hz
  obtain ⟨j, hj, hJ⟩ := h.exists_phase (v 0)
  have hw : w = hT.embed (2 + n) (g 0 + (-r) • j) := hT.injective_inclusion_pow n (by
    rw [hT.inclusion_pow_embed, map_add, map_smul, hg, hzw, hJ]
    module)
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ((0 : Y → ℝ) + (-r) • (1 : Y → ℝ)) :=
    contMDiff_const.add (contMDiff_const.mul contMDiff_const)
  have h1 : gaugeDirection (e := e.toFun) e.isFrame u (γ 0) 0 = 0 := by
    have h := orbitDirection_zero (he := e.isFrame) (u := u) (x := ((γ 0).form, (γ 0).spinor))
    exact Prod.ext (congrArg Prod.fst h :) (Prod.ext rfl (congrArg Prod.snd h :))
  have h2 := hgV 0
  rw [hF0, orbitDirection_zero, add_zero] at h2
  have h3 := hv.turnedVariation_add_gaugeDirection hu0 (V 0) (f := 0) (g := 1) contMDiff_const
    contMDiff_const 0 (-r)
  rw [h1, add_zero, ← h2] at h3
  rw [← hσ.sectionDeriv_add_gaugeDirection hn (hγ 0) h0 (hV 0).1 hf, hw]
  refine hv.eq_mul_deriv_section hn hu0 hγ hσ ?_ (h3.trans ?_).symm (hL _)
  · simpa only [one_smul] using isTangent_add_smul e.isFrame (hγ 0) (hV 0)
      ⟨isSmoothField_gaugeDirection e.isFrame hn (hγ 0).1 hf, integral_inner_gaugeDirection _ _⟩ 1
  · rw [FrameFields.coe_add, FrameFields.coe_smul, hj, map_add, map_smul,
      LinearEquiv.symm_apply_apply]
    rfl

end Value

section Kernel

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hq : ∀ ε, IsTame e.isFrame u (q ε)) {ε : P} {a a' : CriticalClass e.isFrame u (q ε)}
  {γ : ℝ → BlownUp Y} (hγ : IsTrajectory e.isFrame u (q ε) a a' γ) {T : Set (ℝ → Tangent Y)}
  (hs : s = 1 ∧ T = univ ∨ s = 0 ∧ (∀ t, (γ t).radius = 0) ∧ T = boundaryVariations)
  {θ : ℝ → Y → ℝ} {v : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsCoulombPath u γ θ v)
  {x x' : Completion (FrameFields e.isFrame SpinorPair)}
  (hy : IsFlowLine b lam (N 0 ε) x x' fun t => hT.embed 2 (v t))
  (hx : IsHyperbolicAt b lam J (N 0 ε) x) (hx' : IsHyperbolicAt b lam J (N 0 ε) x') {p : Y}
  {σ : BlownUp Y → ℂ} (hσ : IsBasepointSection e.toFun (direction e.isFrame u) p σ)
  (h0 : σ (γ 0) = 0)
  (ht : IsTransverseAt e.isFrame u (q ε) σ T γ) {n : ℕ}
  {L : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ] ℂ}
  (hL : ∀ w, HasDerivAt (fun t : ℝ =>
    σ (pairPoint e.toFun (extendedSection.symm ⇑(v 0 + t • w)).2)) (L (hT.embed (2 + n) w)) 0)

include hu hu0 h hq hγ hs hv hy hx hx' hσ h0 ht hL

/-- Solutions in an order on which a transverse section has no derivative vanish. -/
theorem IsCoulombFlow.eq_zero_of_apply_eq_zero (hd : HasDimensionWithin e.isFrame u (q ε) T γ 2)
    {w : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)}
    (hw : IsLinearSolution b lam J (N n ε) (fun t => hT.embed (2 + n) (v t)) (fun _ => 0) w)
    (hw0 : L (w 0) = 0) : w = 0 := by
  obtain ⟨V, hVT, hV, hV0, z, τ, hz, hzw, hzV⟩ :=
    h.exists_isCoulombVariation_order hu hu0 hq hγ hs hv hy hx hx' hw
  rw [h.apply_eq_mul_sectionDeriv hu0 hγ.2.1 hv hσ h0 hL (hzw 0) hV.1.2 hzV] at hw0
  obtain ⟨f, hf, rfl⟩ := hσ.exists_eq_gaugeDirection hn (hγ.2.1 0) h0 hd ht hVT hV hV0
    ((mul_eq_zero.1 hw0).resolve_left (Complex.exp_ne_zero _))
  exact h.eq_zero_of_gaugeDirection_order hu hu0 hq hγ hv hy hx hx' hw hz hzw hf hzV

/-- A transverse section has all derivatives on the solutions in an order. -/
theorem IsCoulombFlow.exists_apply_eq {θ₀ θ₁ : Y → ℝ} (hθ₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ₀)
    (hθ₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ₁) (hl₀ : TendsSmoothly e.toFun atBot θ θ₀)
    (hl₁ : TendsSmoothly e.toFun atTop θ θ₁) (c : ℂ) :
    ∃ w : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair),
      IsLinearSolution b lam J (N n ε) (fun t => hT.embed (2 + n) (v t)) (fun _ => 0) w ∧
        L (w 0) = c := by
  obtain ⟨V, hVT, hV, hV0, hσV⟩ := ht ((Complex.exp (θ 0 p * Complex.I))⁻¹ * c)
  obtain ⟨z, f, hf, hz, hzV⟩ := h.exists_isLinearSolution_of_isDecaying hu hu0 hq hγ hv hy hx.2.1
    hx'.2.1 (hs.imp And.left fun h => ⟨h.1, h.2.1, h.2.2 ▸ hVT⟩) hθ₀ hθ₁ hl₀ hl₁ hV hV0
  obtain ⟨hJ, hNJ, hJR, -, -⟩ := h.isCircleAction hu hu0 hq
  have hUJ (θ : ℝ) (x : Completion (FrameFields e.isFrame SpinorPair)) (hx : J x ≠ 0) :
      J (rotate J θ x) ≠ 0 := fun h0 => hx (norm_eq_zero.1 (by
    rw [← hJ.norm_rotate θ, hJ.rotate_comm, h0, norm_zero]))
  obtain ⟨w, τ, hw, hwz⟩ := (h.isScaleField ε).exists_isLinearSolution_lift hy
    (h.apply_embed_path_ne_zero hu0 hγ.2.1 hv 2) hx.2.1 hx'.2.1 hJR hJ h.exists_finset
    (fun x hx => hx) (fun n θ x hx => ⟨hUJ θ x hx, hNJ n ε θ x hx⟩) hz n
  have hf' := isSmoothField_gaugeDirection e.isFrame hn (hγ.2.1 0).1 hf
  refine ⟨w, hw, ?_⟩
  have h1 := h.apply_eq_mul_sectionDeriv hu0 hγ.2.1 hv hσ h0 hL (w := w 0) (z := z) (r := -τ 0)
    (by rw [hwz]; module) (fun t => ?_) hzV
  · rw [h1, sectionDeriv, hσ.sectionDeriv_add_gaugeDirection hn (hγ.2.1 0) h0 (hV.1.2 0).1 hf, hσV,
      mul_inv_cancel_left₀ (Complex.exp_ne_zero _)]
  · simpa only [one_smul] using isTangent_add_smul e.isFrame (hγ.2.1 t) (hV.1.2 t)
      ⟨isSmoothField_gaugeDirection e.isFrame hn (hγ.2.1 t).1 hf,
        integral_inner_gaugeDirection _ _⟩ 1

end Kernel

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hq : ∀ ε, IsTame e.isFrame u (q ε)) {ε : P}
  {a a' : CriticalClass e.isFrame u (q ε)} (hc : ∀ c, a.IsRepresentedBy e.isFrame u (q ε) c ∨
    a'.IsRepresentedBy e.isFrame u (q ε) c → IsNondegenerate e.isFrame u (q ε) c)
  {γ : ℝ → BlownUp Y} (hγ : IsTrajectory e.isFrame u (q ε) a a' γ) {T : Set (ℝ → Tangent Y)}
  (hs : s = 1 ∧ T = univ ∨ s = 0 ∧ (∀ t, (γ t).radius = 0) ∧ T = boundaryVariations)
  (hr : IsRegularWithin e.isFrame u (q ε) T γ) {θ : ℝ → Y → ℝ}
  {v : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsCoulombPath u γ θ v)
  (hθ : IsCoulombGauge e.isFrame u γ θ) (n : ℕ)
  {y : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)} (hy : ∀ t, hT.embed (n + 2) (v t) = y t)

include hu hu0 hq h hc hγ hs hr hv hθ hy

/-- **Trajectories cut by a section**: at a transverse zero of a section in dimension two, the
linearised equation has exactly one solution with each derivative of the section. -/
theorem IsCoulombFlow.existsUnique_isLinearSolution
    (hd : HasDimensionWithin e.isFrame u (q ε) T γ 2) {p : Y} {σ : BlownUp Y → ℂ}
    (hσ : IsBasepointSection e.toFun (direction e.isFrame u) p σ) (h0 : σ (γ 0) = 0)
    (ht : IsTransverseAt e.isFrame u (q ε) σ T γ)
    {L : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ] ℂ}
    (hL : ∀ w, HasDerivAt (fun t : ℝ =>
      σ (pairPoint e.toFun (extendedSection.symm ⇑(v 0 + t • w)).2)) (L (hT.embed (n + 2) w)) 0)
    (g : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)) (c : ℂ) :
    ∃! w : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair),
      IsLinearSolution b lam J (N n ε) y g w ∧ L (w 0) = c := by
  obtain ⟨⟨θ₀, θ₁, hθ₀, hθ₁, hl₀, hl₁⟩, c₀, c₁, x, x', -, -, -, -, hl, hx, hx'⟩ :=
    h.exists_isFlowLine_of_isCoulombGauge hu hu0 hq hc hγ (hs.imp And.left fun h => ⟨h.1, h.2.1⟩) hθ
      hv
  have hyv (t : ℝ) : hT.embed (2 + n) (v t) = y t := by rw [← hy, add_comm]
  simp only [add_comm n 2] at hL
  have hon := h.exists_isLinearSolution_embed hu hu0 hq hγ hs hv hl hx hx' hr n
  have hsur := h.exists_apply_eq hu hu0 hq hγ hs hv hl hx hx' hσ h0 ht hL hθ₀ hθ₁ hl₀ hl₁
  have hinj {w : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)} :=
    h.eq_zero_of_apply_eq_zero hu hu0 hq hγ hs hv hl hx hx' hσ h0 ht hL hd (w := w)
  simp only [hyv] at hon hsur hinj
  exact SemilinearFlow.existsUnique_isLinearSolution hon hsur hinj g c

end MonopoleFloer
