/-
Functions on a strip as variations of a curve which does not move.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.IntervalDense
import Canon.Lemmas.FloerAnalysis.SquareStrip.PlanePaths
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.DilatedPaths
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.StaticMaps
import Canon.Lemmas.SeibergWitten.VortexSurface.WideCurve

/-!
# Curves that do not move

A static curve is the product of a line with curves in the slice. The functions on its strip give
fields by operators that act on the values at each time, by one map for all times. Here the strip
has the time of the curve.

## Main definition

* `SeibergWitten.VortexSurface.WideCurve.IsStatic`: the curve and its functions do not see the time.

## Main result

* `SeibergWitten.VortexSurface.WideCurve.IsStatic.exists_couplings_eq`: **the coupling of a static
  curve** is static.
-/

open Complex FloerAnalysis Manifold MeasureTheory FurtherProofs.InstantonKnot Set
open FurtherProofs.MonopoleKnot
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

section Linear

variable (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (y : Y) → TangentSpace (𝓡 3) y) (v : Y → Fin 3 → ℝ) (κ : ℝ) (f : ℂ → ℝ) (σ : Y → ℍ[ℝ])
  (d : ℝ) (foot : ℝ × Y → ℝ × Y)

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The derivatives of a static function are static. -/
private theorem pathDeriv_static (t : ℝ) (y : Y) :
    pathDeriv e (fun _ => σ) t y = pathDeriv e (fun _ => σ) 0 y :=
  funext fun h => by simp [pathDeriv]

/-- At each point of a static curve the modes are static linear functions of the values of the
fields that are constant on normal discs. -/
private theorem exists_linearMap_static (ρ : ℝ) (y : Y) : ∃ T T' : ℍ[ℝ] →ₗ[ℝ] SpinorPair,
    ∀ (w : ℝ → Y → ℍ[ℝ]) (t : ℝ),
      unitMode he u (fun _ => v) κ f (fun _ => σ) d foot w ρ t y =
        T (spread (fun _ => σ) d foot w t y) ∧
      unitComode he u κ f (fun _ => σ) d foot w ρ t y =
        T' (spread (fun _ => σ) d foot w t y) := by
  refine ⟨(√(∫ z : ℂ, ‖modeValue κ f 1 ‖z‖ 1 1‖ ^ 2))⁻¹ •
    { toFun := fun x => modeValue κ f ρ ‖σ y‖ (star (normalVector e (fun _ => σ) 0 y
        (alphaMap (v y) (direction he u y) x)) * imQ (v y)) (alphaMap (v y) (direction he u y) x)
      map_add' := fun a b => by
        rw [map_add, normalVector_add, star_add, add_mul, modeValue_add]
      map_smul' := fun c a => by
        rw [map_smul, normalVector_smul, Quaternion.star_smul, smul_mul_assoc, modeValue_smul,
          RingHom.id_apply] },
    (√(∫ z : ℂ, ‖modeValue κ f 1 ‖z‖ 1 1‖ ^ 2))⁻¹ •
    { toFun := fun x => modeValue κ f ρ ‖σ y‖ (-(1 / 2 : ℝ) •
        (∑ k, unit k * x * imQ (direction he u y) *
          star (pathDeriv e (fun _ => σ) 0 y (unit k))).im) x
      map_add' := fun a b => by
        simp only [mul_add, add_mul, Finset.sum_add_distrib, Quaternion.im_add, smul_add,
          modeValue_add]
      map_smul' := fun c a => by
        simp only [mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum, Quaternion.im_smul,
          smul_comm _ c, modeValue_smul, RingHom.id_apply] }, fun w t => ⟨?_, ?_⟩⟩
  · change (√(∫ z : ℂ, ‖modeValue κ f 1 ‖z‖ 1 1‖ ^ 2))⁻¹ • modeValue κ f ρ ‖σ y‖
      (star (∑ k, ⟪pathDeriv e (fun _ => σ) t y (unit k), _⟫ • unit k) * imQ (v y)) _ = _
    rw [pathDeriv_static]
    rfl
  · change (√(∫ z : ℂ, ‖modeValue κ f 1 ‖z‖ 1 1‖ ^ 2))⁻¹ • modeValue κ f ρ ‖σ y‖
      (-(1 / 2 : ℝ) • (∑ k, unit k * _ * imQ (direction he u y) *
        star (pathDeriv e (fun _ => σ) t y (unit k))).im) _ = _
    rw [pathDeriv_static]
    rfl

end Linear

variable {g : ℕ} {c : ℝ} {Q : WideCurve Y g}

/-- The curve does not move, and the retraction keeps the time, which is `c` times the time on the
strip. Only the places of points where functions on the strip give fields matter. -/
structure WideCurve.IsStatic (c : ℝ) (Q : WideCurve Y g) : Prop where
  field_eq (t : ℝ) : Q.v t = Q.v 0
  section_eq (t : ℝ) : Q.σ t = Q.σ 0
  foot_eq (t : ℝ) (y : Y) (h : ‖Q.σ 0 y‖ < Q.d) : Q.foot (t, y) = (t, (Q.foot (0, y)).2)
  proj_eq (t : ℝ) (y : Y) (h : Q.σ 0 y = 0) (hL : Q.L (0, y) ≠ 0 ∨ Q.L' (0, y) ≠ 0) :
    Q.π (t, y) = ⟨(Q.π (0, y)).re, t / c⟩
  lift_eq (t : ℝ) (y : Y) (h : Q.σ 0 y = 0) : Q.L (t, y) = Q.L (0, y) ∧ Q.L' (t, y) = Q.L' (0, y)

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {κ ρ : ℝ} {f : ℂ → ℝ}

/-- Functions on the strip that are products with a function of the time have such modes. -/
private theorem WideCurve.IsStatic.exists_mode_eq (hQ : Q.IsStatic c) (hc : 0 < c)
    (hR : IsRetraction e Q.σ Q.d Q.foot Q.R) {η : Fin g → ℝ → ℝ} {τ : ℂ → ℝ}
    (hτ : ∀ z, τ z = τ z.re) (w : ℝ → EuclideanSpace ℂ (Fin g)) : ∃ V V' : Y → SpinorPair,
      ∀ θ : ℝ → ℝ,
        Q.mode he u κ f ρ (cutStrip η τ fun z => θ (c * z.im) • w z.re) =
          (fun t y => θ t • V y) ∧
        Q.comode he u κ f ρ (cutStrip η τ fun z => θ (c * z.im) • w z.re) =
          fun t y => θ t • V' y := by
  choose T T' hT using exists_linearMap_static he u (Q.v 0) κ f (Q.σ 0) Q.d Q.foot ρ
  have hv : Q.v = fun _ => Q.v 0 := funext hQ.field_eq
  have hσ : Q.σ = fun _ => Q.σ 0 := funext hQ.section_eq
  have h1 {M : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
      (hM : ∀ t y, Q.σ 0 y = 0 → M (t, y) = M (0, y))
      (hML : ∀ y, M (0, y) ≠ 0 → Q.L (0, y) ≠ 0 ∨ Q.L' (0, y) ≠ 0) (θ : ℝ → ℝ) (t : ℝ) (y : Y) :
      spread (fun _ => Q.σ 0) Q.d Q.foot
          (fun t y => M (t, y) (cutStrip η τ (fun z => θ (c * z.im) • w z.re) (Q.π (t, y)))) t y =
        θ t • spread (fun _ => Q.σ 0) Q.d Q.foot
          (fun t y => M (t, y) (cutStrip η τ (fun z => w z.re) (Q.π (t, y)))) 0 y := by
    have hd := hR.pos
    rw [spread, spread]
    change tubeCutoff Q.σ Q.d 0 y • _ = θ t • tubeCutoff Q.σ Q.d 0 y • _
    rcases lt_or_ge ‖Q.σ 0 y‖ Q.d with h2 | h2
    · have h3 : Q.σ 0 (Q.foot (0, y)).2 = 0 := by
        have h4 := hR.eq_zero (0, y) h2
        rwa [hQ.foot_eq 0 y h2] at h4
      rw [hQ.foot_eq t y h2, hQ.foot_eq 0 y h2]
      generalize (Q.foot (0, y)).2 = y' at h3
      dsimp only
      rw [hM t _ h3]
      by_cases h4 : M (0, y') = 0
      · simp only [h4, zero_apply, smul_zero]
      have hp := hQ.proj_eq t y' h3 (hML y' h4)
      have h5 : cutStrip η τ (fun z => θ (c * z.im) • w z.re) (Q.π (t, y')) =
          θ t • cutStrip η τ (fun z => w z.re) (Q.π (0, y')) := PiLp.ext fun j => by
        have h6 : (Q.π (0, y')).re = (Q.π (t, y')).re := by rw [hp]
        have h7 : c * (Q.π (t, y')).im = t := by rw [hp, mul_div_cancel₀ t hc.ne']
        change (η j (Q.π (t, y')).re * τ (Q.π (t, y'))) •
          (θ (c * (Q.π (t, y')).im) • w (Q.π (t, y')).re) j =
            θ t • (η j (Q.π (0, y')).re * τ (Q.π (0, y'))) • w (Q.π (0, y')).re j
        rw [h7, hτ (Q.π (t, y')), hτ (Q.π (0, y')), h6, PiLp.smul_apply, smul_comm]
      rw [h5, map_smul, smul_comm]
    · rw [tubeCutoff_eq_zero hd (by linarith), zero_smul, zero_smul, smul_zero]
  refine ⟨fun y => T y (spread (fun _ => Q.σ 0) Q.d Q.foot (fun t y =>
      Q.L (t, y) (cutStrip η τ (fun z => w z.re) (Q.π (t, y)))) 0 y),
    fun y => T' y (spread (fun _ => Q.σ 0) Q.d Q.foot (fun t y =>
      Q.L' (t, y) (cutStrip η τ (fun z => w z.re) (Q.π (t, y)))) 0 y), fun θ => ⟨?_, ?_⟩⟩
  · refine funext₂ fun t y => ?_
    rw [← map_smul, ← h1 (fun t y h => (hQ.lift_eq t y h).1) fun _ => .inl, ← (hT y _ t).1,
      WideCurve.mode]
    congr 1
  · refine funext₂ fun t y => ?_
    rw [← map_smul, ← h1 (fun t y h => (hQ.lift_eq t y h).2) fun _ => .inr, ← (hT y _ t).2,
      WideCurve.comode]
    congr 1

/-- **The coupling of a curve that does not move** acts on the values at each time, if the time of
the strip is that of the curve. -/
theorem WideCurve.IsStatic.exists_couplings_eq (hQ : Q.IsStatic c) (hc : 0 < c)
    (hR : IsRetraction e Q.σ Q.d Q.foot Q.R) {η : Fin g → ℝ → ℝ} {τ : ℂ → ℝ}
    (hτ : ∀ z, τ z = τ z.re) {α β : ℝ} (hM : ∀ a, IsStripTest α β a →
      IsTestField univ (Q.mode he u κ f ρ (cutStrip η τ a)) ∧
        IsTestField univ (Q.comode he u κ f ρ (cutStrip η τ a)))
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {ι₀ : (Y → SpinorPair) → H}
    (hι : ∀ V, IsTestField univ V → ι V =ᵐ[volume] fun t => ι₀ (V t))
    (hι₀ : ∀ (x : ℝ) (V : Y → SpinorPair), ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V →
      ι₀ (x • V) = x • ι₀ V) {N N' : SquarePaths (IntervalFunctions g α β) →L[ℝ] SquarePaths H}
    (hN : ∀ a x, IsStripTest α β a → IsPlanePath a x →
      N x = ι (Q.mode he u κ f ρ (cutStrip η τ a)) ∧
        N' x = ι (Q.comode he u κ f ρ (cutStrip η τ a))) :
    ∃ n n' : IntervalFunctions g α β →L[ℝ] H,
      N ∘L ((dilatedPath (H := IntervalFunctions g α β) hc).symm :
        SquarePaths (IntervalFunctions g α β) →L[ℝ] _) = n.compLpL 2 volume ∧
      N' ∘L ((dilatedPath (H := IntervalFunctions g α β) hc).symm :
        SquarePaths (IntervalFunctions g α β) →L[ℝ] _) = n'.compLpL 2 volume := by
  have h0 {w : ℝ → EuclideanSpace ℂ (Fin g)} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
      (hws : tsupport w ⊆ Ioo α β) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ) :
      IsStripTest α β fun z => θ (c * z.im) • w z.re := by
    have h1 {s : ℝ} (hs : s ∉ Ioo α β) : w s = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hs (hws h)
    refine ⟨(hθ.comp (contDiff_const.mul imCLM.contDiff)).smul (hw.comp reCLM.contDiff), ?_,
      fun t => ?_, fun t => ?_⟩
    · refine .intro ((hwc.isCompact.prod hθc.isCompact).image (f := fun p : ℝ × ℝ =>
        equivRealProdCLM.symm (p.1, p.2 / c)) (by fun_prop)) fun z hz => ?_
      by_cases h3 : z.re ∈ tsupport w
      · have h4 : c * z.im ∉ tsupport θ := fun h4 => hz ⟨(z.re, c * z.im), ⟨h3, h4⟩, by
          dsimp only
          rw [mul_div_cancel_left₀ _ hc.ne']
          exact Complex.ext rfl rfl⟩
        rw [image_eq_zero_of_notMem_tsupport h4, zero_smul]
      · rw [image_eq_zero_of_notMem_tsupport h3, smul_zero]
    · simp [h1 (s := α) fun h => h.1.false]
    · simp [h1 (s := β) fun h => h.2.false]
  have h1 {v : IntervalFunctions g α β} {w : ℝ → EuclideanSpace ℂ (Fin g)}
      (hwv : v =ᵐ[volume.restrict (Icc α β)] w) {θ : ℝ → ℝ}
      {x : SquarePaths (IntervalFunctions g α β)} (hx : x =ᵐ[volume] fun t => θ t • v) :
      IsPlanePath (fun z => (√c • θ) (c * z.im) • w z.re) ((dilatedPath hc).symm x) := by
    filter_upwards [coeFn_dilatedPath_symm hc x,
      (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc.ne').ae hx] with t h3 h4
    rw [smul_eq_mul] at h4
    rw [h3, h4, smul_smul]
    filter_upwards [Lp.coeFn_smul (√c * θ (c * t)) v, hwv] with s h5 h6
    rw [h5, Pi.smul_apply, h6]
    rfl
  have h2 {V : Y → SpinorPair} {F : (ℝ → ℝ) → ℝ → Y → SpinorPair}
      (hF : ∀ θ, F θ = fun t y => θ t • V y) (hFt : ∀ θ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
        IsTestField univ (F θ)) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ) :
      ι (F (√c • θ)) =ᵐ[volume] fun t => θ t • √c • ι₀ V := by
    let φ : ContDiffBump (0 : ℝ) := default
    have h3 : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V := by
      have h4 := (hFt φ φ.contDiff φ.hasCompactSupport).1.comp
        (contMDiff_const.prodMk contMDiff_id : ContMDiff (𝓡 3) _ ∞ fun y : Y => ((0 : ℝ), y))
      rw [hF] at h4
      refine h4.congr fun y => ?_
      change V y = φ 0 • V y
      rw [φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le), one_smul]
    refine (hι _ (hFt _ (contDiff_const.smul hθ) (hθc.smul_left (f := fun _ => √c)))).trans
      (.of_forall fun t => ?_)
    dsimp only
    rw [hF]
    refine (hι₀ ((√c • θ) t) V h3).trans ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, mul_smul]
  have h3 {N : SquarePaths (IntervalFunctions g α β) →L[ℝ] SquarePaths H}
      {F : (ℂ → EuclideanSpace ℂ (Fin g)) → ℝ → Y → SpinorPair}
      (hF : ∀ a x, IsStripTest α β a → IsPlanePath a x → IsTestField univ (F a) ∧ N x = ι (F a))
      (hFV : ∀ w : ℝ → EuclideanSpace ℂ (Fin g), ∃ V : Y → SpinorPair, ∀ θ : ℝ → ℝ,
        F (fun z => θ (c * z.im) • w z.re) = fun t y => θ t • V y) :
      ∃ n : IntervalFunctions g α β →L[ℝ] H,
        N ∘L ((dilatedPath (H := IntervalFunctions g α β) hc).symm :
          SquarePaths (IntervalFunctions g α β) →L[ℝ] _) = n.compLpL 2 volume := by
    refine exists_eq_compLpL dense_intervalTest ?_
    rintro v ⟨w, hw, hwc, hws, hwv⟩
    obtain ⟨V, hV⟩ := hFV w
    refine ⟨√c • ι₀ V, fun θ hθ hθc x hx => ?_⟩
    have h4 {θ' : ℝ → ℝ} (h5 : ContDiff ℝ ∞ θ') (h6 : HasCompactSupport θ') := h0 hw hwc hws h5 h6
    change N ((dilatedPath hc).symm x) =ᵐ[volume] _
    rw [(hF _ _ (h4 (contDiff_const.smul hθ) (hθc.smul_left (f := fun _ => √c)))
      (h1 hwv hx)).2]
    exact h2 (F := fun θ => F fun z => θ (c * z.im) • w z.re) hV (fun θ' h5 h6 => by
      obtain ⟨x', hx'⟩ := exists_isPlanePath (α := α) (β := β) (h4 h5 h6).contDiff.continuous
        (h4 h5 h6).hasCompactSupport
      exact (hF _ _ (h4 h5 h6) hx').1) hθ hθc
  have h4 (w : ℝ → EuclideanSpace ℂ (Fin g)) := hQ.exists_mode_eq (he := he) (u := u) (κ := κ)
    (ρ := ρ) (f := f) hc hR (η := η) hτ w
  obtain ⟨n, hn⟩ := h3 (N := N) (fun a x ha hx => ⟨(hM a ha).1, (hN a x ha hx).1⟩) fun w => by
    obtain ⟨V, _, h5⟩ := h4 w
    exact ⟨V, fun θ => (h5 θ).1⟩
  obtain ⟨n', hn'⟩ := h3 (N := N') (fun a x ha hx => ⟨(hM a ha).2, (hN a x ha hx).2⟩) fun w => by
    obtain ⟨_, V, h5⟩ := h4 w
    exact ⟨V, fun θ => (h5 θ).2⟩
  exact ⟨n, n', hn, hn'⟩

end SeibergWitten.VortexSurface
