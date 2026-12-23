/-
Bounds for infinitesimal gauge transformations along a trajectory by the gauge equation.
-/
import Canon.Lemmas.MonopoleFloer.Signs.GaugeSections

/-!
# Bounds by the gauge equation

Along a trajectory of the blow-up the square integral of the gauge equation of a test function, with
a weight which changes slowly, bounds the function and its infinitesimal gauge transformation in
square mean at each time.

## Main result

* `MonopoleFloer.exists_mul_norm_le_gauge`
-/

open scoped BoundedContinuousFunction Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory Module UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open FurtherProofs.InstantonKnot (HasSmoothCore IsOrderZero SolvesPath)
open FurtherProofs.MonopoleKnot
open SeibergWitten (direction)
open SpectralFlow (SolvableOperator)

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {γ : ℝ → BlownUp Y} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (hγ : IsSmoothTangentPath (coordinates γ)) (hc : ∀ t, IsConfiguration e (γ t))
  (hf : ∀ t, tangentTimeDeriv (coordinates γ) t = -blownGradient he u q (γ t))
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}

/-- This instance makes the search short. -/
private local instance normedSections : NormedAddCommGroup (FrameFields he SpinorPair) :=
  inferInstance

/-- This instance makes the search short. -/
private local instance innerSections : InnerProductSpace ℝ (FrameFields he SpinorPair) :=
  inferInstance

variable {K : ℝ → End ℝ (FrameFields he SpinorPair)}
  (hK : ∀ t (v : FrameFields he SpinorPair), extendedSection (deformedHessian he u q 0 (γ t)
    (extendedSection.symm ⇑v)) = ⇑(K t v - freeOperator (he := he) hn v))
  (hT : SolvableOperator (freeOperator (he := he) hn))
  {B : ℝ →ᵇ (Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair))}
  (hB : IsOrderZero hT K B)

include hu hu0 hq hγ hc hf hK hB in
/-- **The bounds at each time** by the gauge equation. -/
theorem exists_mul_norm_le_gauge {C : ℝ} (hC : ∀ x, density γ x ≤ C) :
    ∃ η > 0, ∃ A : ℝ, ∀ {ρ : ℝ → ℝ}, ContDiff ℝ ∞ ρ → (∀ t, |deriv ρ t| ≤ η * ρ t) →
      ∀ F ∈ testFunctions Y, ∀ {x z : ℝ → FrameFields he SpinorPair},
        (∀ t, ⇑(x t) = extendedSection (gaugeVariation he u γ (fun t y => F (t, y)) t)) →
        (∀ t, ⇑(z t) = extendedSection ((fun y => F (t, y)), 0)) → ∀ t,
          (ρ t * ‖x t‖) ^ 2 ≤ A * ∫ x, (ρ x.1 * gaugeOperator he (fun x => (γ x.1).radius ^ 2 *
            density γ x) (density γ) F x) ^ 2 ∂frameVolume (cylinderFrame e) ∧
          (ρ t * ‖z t‖) ^ 2 ≤ A * ∫ x, (ρ x.1 * gaugeOperator he (fun x => (γ x.1).radius ^ 2 *
            density γ x) (density γ) F x) ^ 2 ∂frameVolume (cylinderFrame e) := by
  have := isLocallyFiniteMeasure_frameVolume (isLocalFrameOn_cylinderFrame he)
  set m : ℝ × Y → ℝ := fun x => (γ x.1).radius ^ 2 * density γ x
  have hp := contMDiff_density hγ
  have hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ m :=
    ((hγ.2.pow 2).contMDiff.comp contMDiff_fst).mul hp
  have hp0 (x : ℝ × Y) : 0 ≤ density γ x := sq_nonneg _
  have hC0 : 0 ≤ C := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    exact (hp0 (0, y)).trans (hC _)
  obtain ⟨η, hη, A₀, h0⟩ := exists_integral_weighted_le he C
  obtain ⟨A₁, hA₁, h1⟩ : ∃ A : ℝ, 0 ≤ A ∧ ∀ {ρ : ℝ → ℝ}, ContDiff ℝ ∞ ρ →
      (∀ t, |deriv ρ t| ≤ η * ρ t) → ∀ {p f : ℝ → FrameFields he SpinorPair},
        (FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(p t)) → HasCompactSupport p →
          SolvesPath (freeOperator (he := he) hn) K f p → ∀ t, (ρ t * ‖p t‖) ^ 2 ≤
            A * ∫ s, ρ s ^ 2 * (‖p s‖ ^ 2 + ‖f s‖ ^ 2) := by
    obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
    have hcore := hasSmoothCore_freeOperator hu hu0 hn hT
    obtain ⟨A, hA, h⟩ := exists_mul_norm_sq_le hcore hB η
    exact ⟨A, hA, fun {ρ} hρ hρ' {p f} hp => h hρ hρ'
      (((isJetScale_freeOperator hu hu0 hn hT).isSmoothFamily_iff hcore).1 hp)⟩
  refine ⟨η, hη, A₁ * ((1 + C) * A₀ + 1), fun {ρ} hρ hρ' F hF {x z} hx hz => ?_⟩
  have hFs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => F (p.1, p.2) := hF.1
  have hxs : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(x t) := by
    simp only [hx]
    exact isSmoothFamily_extendedSection_iff.2 (isSmoothFamily_gaugeVariation hu hu0 hγ hFs)
  have hzs : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(z t) := by
    simp only [hz]
    exact isSmoothFamily_extendedSection_iff.2 ⟨hFs, contMDiff_const, contMDiff_const⟩
  obtain ⟨f, hf1, hf2⟩ := exists_solvesPath_pathOperator hu hu0 (s := fun _ => 0) hK hxs hx
  obtain ⟨g, hg1, hg2⟩ := exists_solvesPath_pathOperator hu hu0 (s := fun _ => 0) hK hzs hz
  simp only [pathOperator_gaugeVariation (F := fun t y => F (t, y)) hu hu0 hq hγ hFs hc hf] at hf2
  simp only [pathOperator_function hu hu0 hq hγ hc hf] at hg2
  set T := gaugeOperator he m (density γ) F
  set S : ℝ × Y → ℝ := fun x => ∑ i, frameDeriv (cylinderFrame e) i F x ^ 2
  have nn (v : FrameFields he SpinorPair) : ‖v‖ ^ 2 = ∫ y, ‖v y‖ ^ 2 ∂frameVolume e := by
    rw [← real_inner_self_eq_norm_sq, FrameFields.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  have nx (s : ℝ) (y : Y) : ‖x s y‖ ^ 2 = S (s, y) + density γ (s, y) * F (s, y) ^ 2 := by
    rw [hx]
    exact norm_sq_gaugeVariation (F := fun t y => F (t, y)) hu0 hFs (s, y)
  have nz (s : ℝ) (y : Y) : ‖z s y‖ ^ 2 = F (s, y) ^ 2 := by
    rw [hz, ← real_inner_self_eq_norm_sq, inner_extendedSection]
    simp [sq]
  have nf (s : ℝ) (y : Y) : ‖f s y‖ ^ 2 = T (s, y) ^ 2 := by
    rw [hf2, ← real_inner_self_eq_norm_sq, inner_extendedSection]
    simp [sq, T]
  have ng (s : ℝ) (y : Y) : ‖g s y‖ ^ 2 = ‖x s y‖ ^ 2 := by
    rw [hg2, hx, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_extendedSection,
      inner_extendedSection]
    simp
  have hS : Continuous S := continuous_finsetSum _ fun i _ =>
    (contMDiff_frameDeriv_cylinderFrame he hF.1 i).continuous.pow 2
  have hTc : Continuous T := continuous_gaugeOperator he hm hp hF.1
  have hρc : Continuous fun x : ℝ × Y => ρ x.1 := hρ.continuous.comp continuous_fst
  have hFc := hF.1.continuous
  have h00 {x : ℝ × Y} (hx : ∀ y, (x.1, y) ∉ tsupport F) : S x = 0 ∧ F x = 0 :=
    ⟨Finset.sum_eq_zero fun i _ => by
      rw [frameDeriv_eq_zero_of_notMem_tsupport _ _ (hx x.2), zero_pow two_ne_zero],
      image_eq_zero_of_notMem_tsupport (hx x.2)⟩
  have i1 : Integrable (fun x => ρ x.1 ^ 2 * (S x + F x ^ 2)) (frameVolume (cylinderFrame e)) :=
    ((hρc.pow 2).mul (hS.add (hFc.pow 2))).integrable_of_hasCompactSupport
      (hasCompactSupport_of_forall_slice hF.2 fun x hx => by simp [h00 hx])
  have i2 : Integrable (fun x => (ρ x.1 * T x) ^ 2) (frameVolume (cylinderFrame e)) := by
    have k1 : HasCompactSupport fun x => ρ x.1 * T x :=
      (hasCompactSupport_gaugeOperator he hF.2).mul_left
    have k2 : HasCompactSupport fun x => (ρ x.1 * T x) ^ 2 :=
      k1.comp_left (g := fun r : ℝ => r ^ 2) (zero_pow two_ne_zero)
    exact ((hρc.mul hTc).pow 2).integrable_of_hasCompactSupport k2
  obtain ⟨U, hU⟩ : ∃ U : ℝ × Y → ℝ, ∀ x, U x = (1 + C) * (ρ x.1 ^ 2 * (S x + F x ^ 2)) +
      (ρ x.1 * T x) ^ 2 := ⟨_, fun _ => rfl⟩
  have i3 : Integrable U (frameVolume (cylinderFrame e)) := by
    rw [funext hU]
    exact (i1.const_mul (1 + C)).add i2
  have h2 : ∫ x, U x ∂frameVolume (cylinderFrame e) ≤ ((1 + C) * A₀ + 1) *
      ∫ x, (ρ x.1 * T x) ^ 2 ∂frameVolume (cylinderFrame e) := by
    simp only [hU]
    rw [integral_add (i1.const_mul (1 + C)) i2, integral_const_mul]
    have h2 := mul_le_mul_of_nonneg_left (h0 m (density γ) hm hp (fun x => mul_nonneg (sq_nonneg _)
      (hp0 x)) (fun x => ⟨hp0 x, hC x⟩) (fun t => (hc t).2.2) ρ hρ hρ' F hF.1 hF.2)
        (add_nonneg zero_le_one hC0)
    linarith
  have hUc : Continuous U := by
    rw [funext hU]
    fun_prop
  obtain ⟨i4, h3⟩ := integral_cylinderFrame he i3
  have key {p f : ℝ → FrameFields he SpinorPair}
      (hp : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(p t))
      (hpc : ∀ t, (∀ y, (t, y) ∉ tsupport F) → ∀ y, ‖p t y‖ ^ 2 = 0)
      (h : SolvesPath (freeOperator (he := he) hn) K f p)
      (hle : ∀ s y, ρ s ^ 2 * (‖p s y‖ ^ 2 + ‖f s y‖ ^ 2) ≤ U (s, y)) (t : ℝ) :
      (ρ t * ‖p t‖) ^ 2 ≤ A₁ * ((1 + C) * A₀ + 1) *
        ∫ x, (ρ x.1 * T x) ^ 2 ∂frameVolume (cylinderFrame e) := by
    refine (h1 hρ hρ' hp (HasCompactSupport.intro (hF.2.isCompact.image continuous_fst)
      fun t ht => FrameFields.ext' (funext fun y => ?_)) h t).trans ?_
    · exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
        (hpc t (fun y hy => ht ⟨_, hy, rfl⟩) y))
    · rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (h3.trans_le h2)) hA₁
      refine integral_mono_of_nonneg (ae_of_all _ fun s => by positivity) i4
        (ae_of_all _ fun s => ?_)
      have j1 (v : FrameFields he SpinorPair) : Integrable (fun y => ‖v y‖ ^ 2) (frameVolume e) :=
        integrable_frameVolume he (v.contMDiff.continuous.norm.pow 2)
      dsimp only
      rw [nn, nn, ← integral_add (j1 _) (j1 _), ← integral_const_mul]
      exact integral_mono (((j1 _).add (j1 _)).const_mul _)
        (integrable_frameVolume he (hUc.comp (Continuous.prodMk_right s))) (hle s)
  have hle (a b d r : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ d) (hdC : d ≤ C) :
      r ^ 2 * (a + d * b ^ 2 + b ^ 2) ≤ (1 + C) * (r ^ 2 * (a + b ^ 2)) := by
    have h4 := mul_nonneg (sq_nonneg r) (mul_nonneg hC0 ha)
    have h5 := mul_nonneg (sq_nonneg r) (mul_nonneg (sub_nonneg.2 hdC) (sq_nonneg b))
    linarith
  have hS0 (x : ℝ × Y) : 0 ≤ S x := Finset.sum_nonneg fun i _ => sq_nonneg _
  refine fun t => ⟨key hxs (fun t ht y => ?_) hf1 (fun s y => ?_) t,
    key hzs (fun t ht y => ?_) hg1 (fun s y => ?_) t⟩
  · rw [nx, (h00 (x := (t, y)) ht).1, (h00 (x := (t, y)) ht).2]
    simp
  · rw [nx, nf, hU]
    have h4 := hle (S (s, y)) (F (s, y)) (density γ (s, y)) (ρ s) (hS0 _) (hp0 _) (hC _)
    have h5 := mul_nonneg (sq_nonneg (ρ s)) (sq_nonneg (F (s, y)))
    dsimp only
    linarith
  · rw [nz, (h00 (x := (t, y)) ht).2, zero_pow two_ne_zero]
  · rw [nz, ng, nx, hU]
    have h4 := hle (S (s, y)) (F (s, y)) (density γ (s, y)) (ρ s) (hS0 _) (hp0 _) (hC _)
    have h5 := sq_nonneg (ρ s * T (s, y))
    dsimp only
    linarith

end MonopoleFloer
