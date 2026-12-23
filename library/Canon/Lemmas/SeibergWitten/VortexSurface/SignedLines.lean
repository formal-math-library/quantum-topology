/-
Operators on paths for one solution near a holomorphic curve, with its official sign.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CoreGauges
import Canon.Lemmas.SeibergWitten.VortexSurface.LineCouplings
import Canon.Lemmas.SeibergWitten.VortexSurface.LineOperators
import Canon.Lemmas.SeibergWitten.VortexSurface.OppositeValues

/-!
# Operators with the official sign of a solution

Near the vortices along a holomorphic curve there is an exact solution, and the linearised equations
lead from it to an explicit pair. We turn the gauge until it is one in given cores, turn the
one-forms to a static direction and couple the equations with functions on the strip of the curve.
The first of these operators has the official sign of the solution.

## Main definitions

* `SeibergWitten.VortexSurface.WideCurve.HasSignedOperators`: the operators and their sign exist.

## Main results

* `SeibergWitten.VortexSurface.IsNearbyLine.isSmoothFamily`: solutions near explicit pairs are
  smooth.
* `SeibergWitten.VortexSurface.WideCurve.HasCouplings.hasSignedOperators`: **solutions near a
  holomorphic curve** have operators with their official signs.
-/

open FloerAnalysis Filter Manifold MeasureTheory Module MonopoleFloer Set Topology UniformSpace
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open scoped BoundedContinuousFunction ContDiff Matrix Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

variable {g : ℕ}

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} [MeasurableSpace Y] [BorelSpace Y]

/-- Solutions near an explicit pair are smooth. -/
theorem IsNearbyLine.isSmoothFamily
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) (hu0 : ∀ x, u x ≠ 0)
    {v m : ℝ → Y → Fin 3 → ℝ} {τ r : ℝ} {χ : ℝ → Y → ℝ}
    {w : ℝ → Y → Fin 3 → ℝ} {A φ : ℝ → Y → ℍ[ℝ]} {V : ℝ → Y → SpinorPair}
    {z : ℝ → MonopoleFloer.Field Y} (h : IsNearbyLine he u v m τ r χ w A φ V z)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2) :
    IsSmoothFamily z := by
  obtain ⟨θ, g, hg, hθ, -, hz⟩ := h.exists_gauge
  rw [show z = _ from funext hz]
  have hV₁ := (WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp h.contMDiff
  have hV₂ := (WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp h.contMDiff
  have hB : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Y => A p.1 p.2 - 2 * star (V p.1 p.2).fst :=
    hA.sub ((ContinuousLinearMap.mul ℝ ℍ[ℝ] 2).contMDiff.comp
      (starQuaternionCLM.contMDiff.comp hV₁))
  have hE : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞
      fun p : ℝ × Y => Complex.exp (θ p.1 p.2 * Complex.I) :=
    ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp : ContDiff ℝ ∞ fun t : ℝ =>
      Complex.exp (t * Complex.I)).comp_contMDiff hθ
  exact isSmoothFamily_gaugeField he hu hu0 (isSmoothFamily_gaugeField he hu hu0
    (z := fun t => (fun y => imPart (A t y - 2 * star (V t y).fst), fun y => φ t y + (V t y).snd))
      ⟨imVecCLM.contMDiff.comp hB, hφ.add hV₂⟩ hE fun _ _ => Complex.norm_exp_ofReal_mul_I _)
    (hg.1.comp contMDiff_snd) fun _ => hg.2

end

variable {D : SliceDatum} {e : Fin 3 → (y : D.Slice) → TangentSpace (𝓡 3) y}

/-- **One line along the curve `X` has operators** for the datum `D`, and they have its official
sign: the line is the solution `z` in the other direction of the time, in any gauge. The gauge `k`
of the operators is one on `K`. -/
def WideCurve.HasSignedOperators (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : D.Slice) → TangentSpace (𝓡 3) y) (Z : StripSize g) (f : ℂ → ℝ) (ξ : Fin g → ℝ → ℝ)
    (τ r : ℝ) (χ : ℂ → ℝ) (ε : ℝ) {n : ℕ} (b₀ : Fin n → ℝ → ℝ) (η : Fin n → D.Slice → Fin 3 → ℝ)
    (A φ : ℝ → D.Slice → ℍ[ℝ]) (z : ℝ → MonopoleFloer.Field D.Slice) (K : Set D.Slice)
    (v : ℝ → D.Slice → Fin 3 → ℝ) (x x' w : D.Slice → Fin 3 → ℝ) (X Xs Xt : WideCurve D.Slice g) :
    Prop :=
  ∀ {u₁ : (y : D.Slice) → TangentSpace (𝓡 3) y}, direction he u₁ = direction he u →
    AreOpposite e D.frame u₁ D.field 0 0 →
  ∀ {ρ}, D.IsLimitLine ρ → ∀ {β : D.ZeroTerm}, (D.line (.const ℝ β)).IsInvertible →
  ∀ {σ}, SliceDatum.IsPathLine β ρ σ →
  ∀ {w' : ℝ → D.Slice → Fin 3 → ℝ} {S : ℝ} {left right : MonopoleFloer.Field D.Slice}
    {γ : D.Slice → ℂ}, γ ∈ gaugeGroup D.Slice →
  let path t := gaugeField D.isLocalFrameOn D.field γ (reverseField z t)
  D.IsRigidLine w' S (fun i t => b₀ i (-t)) η left right path →
  ∀ {s₀ t₀ : D.Limit}, D.IsLimitAt (w' (-S)) left s₀ → D.IsLimitAt (w' S) right t₀ →
  ∃ k s t b W N N', k ∈ gaugeGroup D.Slice ∧ (∀ y ∈ K, k y = 1) ∧
    s.start = β - t₀.term ∧ t.start = β - s₀.term ∧
    WideCurve.HasOperators he u Z f ξ τ r χ ε (fun i => clockField he (b₀ i) (η i)) A φ β k v x x' w
      s t b W N N' X Xs Xt ∧
    D.HasClockSign ρ (fun i t => b₀ i (-t)) η s₀ t₀ path (frameSign (Pi.basisFun ℝ (Fin n)) *
      (-1) ^ n * SliceDatum.oppositeSigns σ t₀ s₀
        (clockPath (oppositeOperator (D.green β)) (W 0) (b 0)))

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u u' : (y : D.Slice) → TangentSpace (𝓡 3) y} {ρ : D.Limit → D.Limit →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
  {β : D.ZeroTerm}
  {σ : D.Limit → D.Limit → BorderFunction (SquarePaths (Completion (SmoothSection D.pairs)))
    (SquarePaths (Completion (SmoothSection D.pairs)))}
  {v₀ m w₀ : ℝ → D.Slice → Fin 3 → ℝ} {K τ₀ τ₁ r : ℝ} {n : ℕ} {b₀ : Fin n → ℝ → ℝ}
  {η : Fin n → D.Slice → Fin 3 → ℝ} {A φ : ℝ → D.Slice → ℍ[ℝ]}

/-- **The gauge of the explicit operators is one in the cores.** -/
private theorem exists_isExplicitPath (hρ : D.IsLimitLine ρ)
    (hβ : (D.line (.const ℝ β)).IsInvertible) (hσ : SliceDatum.IsPathLine β ρ σ)
    {c : MonopoleFloer.Field D.Slice} (hD : D.perturbation = fun _ => c)
    (ho : AreOpposite e D.frame u' D.field 0 0) (hu' : direction he u' = direction he u)
    {V : ℝ → D.Slice → SpinorPair} {z : ℝ → MonopoleFloer.Field D.Slice}
    (h₀ : IsMovingStart he u w₀ v₀ m K τ₀ r (fun _ _ => 1)
      (fun i => clockField he (b₀ i) (η i)) A φ)
    (hV : IsNearbyLine he u v₀ m τ₁ r (fun _ _ => 1) w₀ A φ V z)
    (hE : IsRigidSegment he u (fun i => clockField he (b₀ i) (η i)) A φ V) (hz : IsSmoothFamily z)
    {γ : D.Slice → ℂ} (hγ : γ ∈ gaugeGroup D.Slice) {w' : ℝ → D.Slice → Fin 3 → ℝ} {S : ℝ}
    {left right : MonopoleFloer.Field D.Slice}
    (hL : D.IsRigidLine w' S (fun i t => b₀ i (-t)) η left right
      fun t => gaugeField D.isLocalFrameOn D.field γ (reverseField z t))
    {s₀ t₀ : D.Limit} (hs : D.IsLimitAt (w' (-S)) left s₀) (ht : D.IsLimitAt (w' S) right t₀)
    {κ : Type*} {F : κ → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) D.Slice}
    (hF : ∀ i, Convex ℝ (F i).source)
    (hd : Pairwise fun i j => Disjoint (F i).target (F j).target) {K₀ : Set D.Slice}
    (hK : IsClosed K₀) (hKF : K₀ ⊆ ⋃ i, (F i).target) :
    ∃ k ∈ gaugeGroup D.Slice, (∀ y ∈ K₀, k y = 1) ∧
      ∃ b p q, SliceDatum.IsExplicitPath he u ρ β σ b₀ η A φ
        (fun t => gaugeField D.isLocalFrameOn D.field γ (reverseField z t)) s₀ t₀ k b p q ∧
        SliceDatum.IsExplicitEnd he u (v₀ (-r ^ τ₀)) (m (-r ^ τ₀)) τ₁ r (fun _ => 1)
          (oppositeOperator (D.green β)) k (A (-r ^ τ₀)) (φ (-r ^ τ₀)) p ∧
        SliceDatum.IsExplicitEnd he u (v₀ (r ^ τ₀)) (m (r ^ τ₀)) τ₁ r (fun _ => 1)
          (oppositeOperator (D.green β)) k (A (r ^ τ₀)) (φ (r ^ τ₀)) q := by
  obtain ⟨k, hk, hx⟩ := hρ.exists_isExplicitPath hβ hσ hD ho hu' h₀ hV hE hz hγ hL hs ht
  obtain ⟨f, hf, hf1⟩ := exists_exp_mul_eq_one hF hd hK hKF hk
  exact ⟨_, mul_mem_gaugeGroup (by simpa using exp_mem_gaugeGroup hf 1) hk, hf1, hx f hf⟩

variable {Z : StripSize g} {f : ℂ → ℝ} {ξ : Fin g → ℝ → ℝ} {χ : ℂ → ℝ} {ε : ℝ}
  {X Xs Xt : WideCurve D.Slice g} {v : ℝ → D.Slice → Fin 3 → ℝ} {x x' w : D.Slice → Fin 3 → ℝ}

/-- **The operators of a line at an explicit pair**, and their official sign. -/
private theorem exists_hasOperators (hN : X.HasCouplings he u Z f ξ χ ε r A φ Xs Xt)
    (hβ : (D.line (.const ℝ β)).IsInvertible) (ho : AreOpposite e D.frame u' D.field 0 0)
    {path : ℝ → MonopoleFloer.Field D.Slice} {s₀ t₀ : D.Limit} {k : D.Slice → ℂ}
    (hk : k ∈ gaugeGroup D.Slice) {b : unitInterval → ℝ →ᵇ D.ZeroTerm}
    {p q : unitInterval → D.ZeroTerm}
    (hb : SliceDatum.IsExplicitPath he u ρ β σ b₀ η A φ path s₀ t₀ k b p q)
    (hW : ∀ i, IsTestField univ (clockField he (b₀ i) (η i)))
    (h₀ : IsMovingStart he u w₀ v₀ m K τ₀ r (fun _ _ => 1)
      (fun i => clockField he (b₀ i) (η i)) A φ)
    (hτ : τ₀ ≤ τ₁) (hr : 1 ≤ r)
    (hp : SliceDatum.IsExplicitEnd he u (v₀ (-r ^ τ₀)) (m (-r ^ τ₀)) τ₁ r (fun _ => 1)
      (oppositeOperator (D.green β)) k (A (-r ^ τ₀)) (φ (-r ^ τ₀)) p)
    (hq : SliceDatum.IsExplicitEnd he u (v₀ (r ^ τ₀)) (m (r ^ τ₀)) τ₁ r (fun _ => 1)
      (oppositeOperator (D.green β)) k (A (r ^ τ₀)) (φ (r ^ τ₀)) q)
    (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hM : ∀ a, IsStripTest Z.α Z.β a →
      IsTestField univ (X.mode he u (1 / 2) f r (cutStrip ξ χ a)) ∧
      IsTestField univ (Xs.mode he u (1 / 2) f r (cutStrip ξ 1 a)) ∧
      IsTestField univ (Xt.mode he u (1 / 2) f r (cutStrip ξ 1 a))) (hv : IsSteady e v)
    (hx : ∀ y, Tendsto (fun t => v t y) atBot (𝓝 (x y)))
    (hx' : ∀ y, Tendsto (fun t => v t y) atTop (𝓝 (x' y)))
    (hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w) {c : ℝ} (hc : 0 < c)
    (hcv : ∀ t y, c ≤ 1 + w y ⬝ᵥ v t y) :
    ∃ s t b' W N N', s.start = β - t₀.term ∧ t.start = β - s₀.term ∧
      WideCurve.HasOperators he u Z f ξ τ₁ r χ ε (fun i => clockField he (b₀ i) (η i)) A φ β k v x
        x' w s t b' W N N' X Xs Xt ∧
      D.HasClockSign ρ (fun i t => b₀ i (-t)) η s₀ t₀ path (frameSign (Pi.basisFun ℝ (Fin n)) *
        (-1) ^ n * SliceDatum.oppositeSigns σ t₀ s₀
          (clockPath (oppositeOperator (D.green β)) (W 0) (b' 0))) := by
  have hι (V V' : ℝ → D.Slice → SpinorPair) (h : IsTestField univ V) (h' : IsTestField univ V') :=
    SliceDatum.inner_oppositePath (he := he) hk ho h h'
  have h1 := SliceDatum.exists_coeFn_oppositePath hk
  obtain ⟨ι₀, hι₀, hι₁⟩ := h1
  have h2 := hN hι hι₀ hι₁ hb.isPairOperator (SliceDatum.isGreen_green hβ).opposite (hb.tendsto 1).1
    (hb.tendsto 1).2
  obtain ⟨s₁, t₁, N, N', hs₁, ht₁, hst, hnear, hβ₁, hβ₁', hhull⟩ := h2
  have h3 := exists_isUnitaryPath_turnBack hβ hw hc (hv.opposite ho) hcv hx hx'
  obtain ⟨γ, d, g₀, g₁, hU, hU'⟩ := h3
  have h4 := (hst.and (eventually_ge_atTop (r ^ τ₀))).exists
  obtain ⟨T, ⟨hTs, hTt⟩, hT⟩ := h4
  have h5 := (h₀.eq_end (-1) (by simp) T hT).2.2.2.2
  have h6 := (h₀.eq_end 1 (by simp) T hT).2.2.2.2
  simp only [neg_mul, one_mul] at h5 h6
  rw [h5.1, h5.2] at hTs
  rw [h6.1, h6.2] at hTt
  have h7 := hX.isCurveSetting
  have h8 := hb.exists_hasOperators h7.contMDiff_field h7.field_ne_zero hW h₀ hτ hr hp hq hι hU
    (hU' k hk) hs₁.symm ht₁.symm hTs hTt hnear (fun a ha => (hM a ha).2.1)
    (fun a ha => (hM a ha).2.2) (fun a ha => (hM a ha).1) ⟨hβ₁, hβ₁'⟩ hhull
  obtain ⟨s, t, b', W, N₁, N₁', hs, ht, hb0, hW0, h9⟩ := h8
  refine ⟨s, t, b', W, N₁, N₁', hs, ht, h9, ?_⟩
  rw [hb0, hW0]
  exact hb.hasClockSign

/-- **Solutions near a holomorphic curve** have operators with their official signs, if the curve
has couplings with its strip. The set `K₀` lies in disjoint cores `F`, and the one-forms `v` are
nowhere opposite to `w`. -/
theorem WideCurve.HasCouplings.hasSignedOperators (hN : X.HasCouplings he u Z f ξ χ ε r A φ Xs Xt)
    {c₀ : MonopoleFloer.Field D.Slice} (hD : D.perturbation = fun _ => c₀)
    {V : ℝ → D.Slice → SpinorPair} {z : ℝ → MonopoleFloer.Field D.Slice}
    (h₀ : IsMovingStart he u w₀ v₀ m K τ₀ r (fun _ _ => 1)
      (fun i => clockField he (b₀ i) (η i)) A φ)
    (hV : IsNearbyLine he u v₀ m τ₁ r (fun _ _ => 1) w₀ A φ V z)
    (hE : IsRigidSegment he u (fun i => clockField he (b₀ i) (η i)) A φ V) (hτ : τ₀ ≤ τ₁)
    (hr : 1 ≤ r) {κ : Type*} {F : κ → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) D.Slice}
    (hF : ∀ i, Convex ℝ (F i).source)
    (hd : Pairwise fun i j => Disjoint (F i).target (F j).target) {K₀ : Set D.Slice}
    (hK : IsClosed K₀) (hKF : K₀ ⊆ ⋃ i, (F i).target)
    (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hM : ∀ a, IsStripTest Z.α Z.β a →
      IsTestField univ (X.mode he u (1 / 2) f r (cutStrip ξ χ a)) ∧
      IsTestField univ (Xs.mode he u (1 / 2) f r (cutStrip ξ 1 a)) ∧
      IsTestField univ (Xt.mode he u (1 / 2) f r (cutStrip ξ 1 a))) (hv : IsSteady e v)
    (hx : ∀ y, Tendsto (fun t => v t y) atBot (𝓝 (x y)))
    (hx' : ∀ y, Tendsto (fun t => v t y) atTop (𝓝 (x' y)))
    (hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w) {c : ℝ} (hc : 0 < c)
    (hcv : ∀ t y, c ≤ 1 + w y ⬝ᵥ v t y) :
    WideCurve.HasSignedOperators he u Z f ξ τ₁ r χ ε b₀ η A φ z K₀ v x x' w X Xs Xt := by
  intro u₁ hu₁ ho ρ hρ β hβ σ hσ w' S left right γ hγ path hL s₀ t₀ hs ht
  have hz := hV.isSmoothFamily hX.isCurveSetting.contMDiff_field hX.isCurveSetting.field_ne_zero
    h₀.contMDiff_form h₀.contMDiff_spinor
  have hW (i : Fin n) : IsTestField univ (clockField he (b₀ i) (η i)) := by
    have h1 := (hL.contDiff_weight i).comp contDiff_neg
    have h2 := (hL.hasCompactSupport_weight i).comp_homeomorph (Homeomorph.neg ℝ)
    simp only [Function.comp_def, neg_neg] at h1
    exact isTestField_clockField h1 (by simpa [Function.comp_def] using h2) (hL.contMDiff_test i)
  have h1 := exists_isExplicitPath hρ hβ hσ hD ho hu₁ h₀ hV hE hz hγ hL hs ht hF hd hK hKF
  obtain ⟨k, hk, hk1, b, p, q, hb, hp, hq⟩ := h1
  have h2 := exists_hasOperators hN hβ ho hk hb hW h₀ hτ hr hp hq hX hM hv hx hx' hw hc hcv
  obtain ⟨s, t, b', W, N, N', h3⟩ := h2
  exact ⟨k, s, t, b', W, N, N', hk, hk1, h3⟩

end SeibergWitten.VortexSurface
