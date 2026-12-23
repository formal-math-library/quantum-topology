/-
Soft tubes which are immersions along their cores.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.Presentation.StandardArcs
import Canon.Lemmas.StatementNotions.Tubes.SoftTubes

/-!
# Immersed soft tubes

One component at a time soft tubes become immersions along their cores, the cores and the framings
staying where they are; tubes that are straight near the ends of the arcs stay straight there.

## Main definitions and results

* `StatementNotions.Tubes.IsStraightNear`
* `StatementNotions.Tubes.IsSoftTubes.exists_immersed`
-/

open Set Filter Topology Metric Function
open scoped ContDiff

noncomputable section

open FiniteTypeFoundations

namespace StatementNotions.Tubes

variable {g f k : ℕ}

/-- Within `δ` of the parameters `0` and `1` and within `ρ` of the cores the tubes of the arcs run
straight into the cube with the speed `c`. -/
def IsStraightNear (K : ArcIndex g f → ℝ × ℂ → Space) (c δ ρ : ℝ) : Prop :=
  ∀ a w t, |t| < δ → ‖w‖ < ρ →
    K a (t, w) = flatEnd a false w + (c * t) • inward a ∧
      K a (1 + t, w) = flatEnd a true w - (c * t) • inward a

/-- The affine identification with the cube has the linear part `boxToCubeLinear`. -/
theorem hasDerivAt_boxToCube {T : TangleB (g + f) k} {γ : ℝ → ℝ × ℝ × ℝ} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) :
    HasDerivAt (fun s => boxToCube T (γ s)) (boxToCubeLinear T (deriv γ t)) t := by
  let l : (ℝ × ℝ × ℝ) →ₗ[ℝ] Space :=
    { toFun := boxToCubeLinear T
      map_add' := fun x y => by ext i; fin_cases i <;> simp [boxToCubeLinear] <;> ring
      map_smul' := fun r x => by ext i; fin_cases i <;> simp [boxToCubeLinear] <;> ring }
  have h : (fun s => boxToCube T (γ s)) = fun s => l.toContinuousLinearMap (γ s) + !₂[-1, 0, -1] :=
    funext fun s => by ext i; fin_cases i <;> simp [l, boxToCube, boxToCubeLinear, sub_eq_add_neg]
  rw [h]
  exact (l.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt).add_const _

/-- A nowhere tangent framing stays so in the cube. -/
theorem linearIndependent_boxToCubeLinear {T : TangleB (g + f) k} {u v : ℝ × ℝ × ℝ}
    (hu : u ≠ 0) (hv : ∀ c : ℝ, v ≠ c • u) :
    LinearIndependent ℝ ![boxToCubeLinear T u, boxToCubeLinear T v] := by
  refine LinearIndependent.pair_iff.2 fun s r h => ?_
  have h0 := congrArg (fun x : Space => x 0) h
  have h1 := congrArg (fun x : Space => x 1) h
  have h2 := congrArg (fun x : Space => x 2) h
  simp [boxToCubeLinear] at h0 h1 h2
  have hw := T.width_pos.ne'
  have hh := T.height_pos.ne'
  field_simp at h0 h2
  have e : s • u + r • v = 0 := by
    ext <;> simp <;> nlinarith [h0, h1, h2]
  rcases eq_or_ne r 0 with hr | hr
  · rw [hr, zero_smul, add_zero] at e
    exact ⟨(smul_eq_zero.1 e).resolve_right hu, hr⟩
  · refine absurd ?_ (hv (-(s / r)))
    rw [eq_neg_of_add_eq_zero_right e |> fun e' => (eq_inv_smul_iff₀ hr).2 e', smul_neg, smul_smul,
      neg_smul, div_eq_inv_mul]

/-- Along a core the directions of the core and of the framing are independent. -/
theorem IsCoreAlong.independent {T : TangleB (g + f) k} {γ v : ℝ → ℝ × ℝ × ℝ} {s : Set ℝ}
    {K : ℝ × ℂ → Space}
    (h : IsCoreAlong (fun t => boxToCube T (γ t)) (fun t => boxToCubeLinear T (v t)) s K) {t : ℝ}
    (ht : s ∈ 𝓝 t) (hγ : DifferentiableAt ℝ γ t) (hd : deriv γ t ≠ 0)
    (hv : ∀ c : ℝ, v t ≠ c • deriv γ t) :
    LinearIndependent ℝ ![fderiv ℝ K (t, 0) (1, 0), fderiv ℝ K (t, 0) (0, 1)] := by
  obtain ⟨hs, -, c, d, hc, hK⟩ := h t (mem_of_mem_nhds ht)
  have hl : HasDerivAt (fun r : ℝ => ((r, 0) : ℝ × ℂ)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t 0)
  have h1 : fderiv ℝ K (t, 0) (1, 0) = boxToCubeLinear T (deriv γ t) :=
    ((hs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hl).unique
      ((hasDerivAt_boxToCube hγ).congr_of_eventuallyEq
        (Filter.mem_of_superset ht fun r hr => (h r hr).2.1))
  rw [h1, hK, (hasDerivAt_boxToCube hγ).deriv]
  refine LinearIndependent.pair_iff.2 fun p q e => ?_
  rw [smul_add, smul_smul, smul_smul] at e
  obtain ⟨e1, e2⟩ := LinearIndependent.pair_iff.1 (linearIndependent_boxToCubeLinear (T := T) hd hv)
    (p + q * d) (q * c) (by rw [add_smul, ← e]; abel)
  have hq : q = 0 := (mul_eq_zero.1 e2).resolve_right hc.ne'
  exact ⟨by simpa [hq] using e1, hq⟩

/-- What one immersion step keeps at a point of a core. -/
def Keeps (H : Space ≃ₜ Space) (K : ℝ × ℂ → Space) (t : ℝ) : Prop :=
  (∀ᶠ p in 𝓝 ((t, 0) : ℝ × ℂ), ContDiffAt ℝ ∞ (H ∘ K) p) ∧ H (K (t, 0)) = K (t, 0) ∧
    fderiv ℝ (H ∘ K) (t, 0) (0, 1) = fderiv ℝ K (t, 0) (0, 1) ∧
    (Bijective (fderiv ℝ K (t, 0)) → Bijective (fderiv ℝ (H ∘ K) (t, 0)))

/-- **One step**, at the segment `[a, b]` of the core of the tube `K₀`. -/
theorem exists_step {K₀ : ℝ × ℂ → Space} {D : Set (ℝ × ℂ)} {a b : ℝ} (hab : a ≤ b) (hD : IsOpen D)
    (hAD : Icc a b ×ˢ {0} ⊆ D) (hinj : InjOn K₀ D) (hU : MapsTo K₀ D openCube)
    (hK : ∀ t ∈ Icc a b, ∀ᶠ p in 𝓝 ((t, 0) : ℝ × ℂ), ContDiffAt ℝ ∞ K₀ p)
    (hind : ∀ t ∈ Icc a b,
      LinearIndependent ℝ ![fderiv ℝ K₀ (t, 0) (1, 0), fderiv ℝ K₀ (t, 0) (0, 1)]) :
    ∃ H : Space ≃ₜ Space, (∀ x ∉ openCube, H x = x) ∧ (∀ x ∉ K₀ '' D, H x = x) ∧
      (∀ t ∈ Icc a b, Bijective (fderiv ℝ (H ∘ K₀) (t, 0))) ∧
      ∀ (K₁ : ℝ × ℂ → Space) (t : ℝ), (∀ᶠ p in 𝓝 ((t, 0) : ℝ × ℂ), ContDiffAt ℝ ∞ K₁ p) →
        ((∃ r : ℝ, ((t + r, 0) : ℝ × ℂ) ∈ D ∧
          K₁ =ᶠ[𝓝 (t, 0)] fun p => K₀ (p + (r, 0))) ∨ K₁ (t, 0) ∉ K₀ '' D) →
        Keeps H K₁ t := by
  have hK' : ∀ᶠ p in 𝓝ˢ (Icc a b ×ˢ {(0 : ℂ)}), ContDiffAt ℝ ∞ K₀ p :=
    eventually_nhdsSet_iff_forall.2 fun ⟨t, w⟩ ⟨ht, hw⟩ => by
      obtain rfl : w = 0 := hw
      exact hK t ht
  obtain ⟨H, W, Sp, hW, hWD, hSp, hSW, hfix, hsm, hAW, hplane, hbij⟩ :=
    exists_immersion_shift hab hD hAD hinj hK' hind
  have hD' : K₀ '' Sp ⊆ K₀ '' D := image_mono (hSW.trans hWD)
  have hcl : IsClosed (K₀ '' Sp) :=
    (hSp.image_of_continuousOn fun p hp => by
      by_cases hh : p ∈ W
      · have h1 : ContinuousAt (H ∘ K₀) p := hsm.continuousOn.continuousAt (hW.mem_nhds hh)
        have h2 := H.symm.continuous.continuousAt.comp h1
        simp only [Function.comp_def, Homeomorph.symm_apply_apply] at h2
        exact h2.continuousWithinAt
      · exact absurd (hSW hp) hh).isClosed
  refine ⟨H, fun x hx => hfix x fun hm => hx ?_, fun x hx => hfix x fun hm => hx (hD' hm),
    fun t ht => hbij t (hAW ⟨ht, rfl⟩) (.inl ht), fun K₁ t hs hcase => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := hm
    exact hU (hWD (hSW hp))
  -- the two kinds of points
  have hoff : ∀ (L : ℝ × ℂ → Space) (t : ℝ), (∀ᶠ p in 𝓝 ((t, 0) : ℝ × ℂ), ContDiffAt ℝ ∞ L p) →
      L (t, 0) ∉ K₀ '' Sp → Keeps H L t := fun L t hs hn => by
    have he : H ∘ L =ᶠ[𝓝 (t, 0)] L :=
      (hs.self_of_nhds.continuousAt.eventually (hcl.isOpen_compl.mem_nhds hn)).mono fun p hp =>
        hfix _ hp
    refine ⟨?_, he.self_of_nhds, by rw [he.fderiv_eq], by rw [he.fderiv_eq]; exact id⟩
    filter_upwards [hs, he.eventuallyEq_nhds] with p hp hpe
    exact hp.congr_of_eventuallyEq hpe
  have hin : ∀ t, ((t, 0) : ℝ × ℂ) ∈ D →
      (∀ᶠ p in 𝓝 ((t, 0) : ℝ × ℂ), ContDiffAt ℝ ∞ K₀ p) → Keeps H K₀ t := fun t ht hs => by
    by_cases hn : K₀ (t, 0) ∈ K₀ '' Sp
    · obtain ⟨q, hq, e⟩ := hn
      have htW : ((t, 0) : ℝ × ℂ) ∈ W := (hinj (hWD (hSW hq)) ht e) ▸ hSW hq
      refine ⟨eventually_of_mem (hW.mem_nhds htW) fun p hp => hsm.contDiffAt (hW.mem_nhds hp),
        hplane _ htW rfl, ?_, fun hb => hbij t htW (.inr hb)⟩
      have hl : HasDerivAt (fun r : ℝ => ((t, (r : ℂ)) : ℝ × ℂ)) (0, 1) 0 :=
        (hasDerivAt_const (0 : ℝ) t).prodMk Complex.ofRealCLM.hasDerivAt
      have h0 := ((hsm.contDiffAt (hW.mem_nhds htW)).differentiableAt (by simp)).hasFDerivAt
      have h1 := h0.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
      have h2 := (hs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
        (0 : ℝ) hl (by simp)
      refine h1.unique (h2.congr_of_eventuallyEq ?_)
      filter_upwards [hl.continuousAt.preimage_mem_nhds (by simpa using hW.mem_nhds htW)] with r hr
      exact hplane _ hr (Complex.ofReal_im r)
    · exact hoff K₀ t hs hn
  rcases hcase with ⟨r, hr, he⟩ | hn
  · have hadd : Continuous fun p : ℝ × ℂ => p + (r, 0) := continuous_id.add continuous_const
    have hsub : Continuous fun p : ℝ × ℂ => p - (r, 0) := continuous_id.sub continuous_const
    have hs₀ : ∀ᶠ p in 𝓝 ((t + r, 0) : ℝ × ℂ), ContDiffAt ℝ ∞ K₀ p := by
      have := (hsub.continuousAt (x := (t + r, 0))).eventually
        (show ∀ᶠ q in 𝓝 (((t + r, 0) : ℝ × ℂ) - (r, 0)),
          ContDiffAt ℝ ∞ K₁ q ∧ ∀ᶠ p in 𝓝 q, K₁ p = K₀ (p + (r, 0)) by
            rw [show (((t + r, 0) : ℝ × ℂ) - (r, 0)) = (t, 0) by simp]
            exact hs.and he.eventuallyEq_nhds)
      filter_upwards [this] with p ⟨hp, hpe⟩
      refine ((hp.comp p (contDiff_id.sub contDiff_const).contDiffAt)).congr_of_eventuallyEq ?_
      filter_upwards [hsub.continuousAt.eventually hpe] with y hy
      show K₀ y = K₁ (y - (r, 0))
      rw [hy]
      simp
    obtain ⟨g1, g2, g3, g4⟩ := hin (t + r) hr hs₀
    have he' : H ∘ K₁ =ᶠ[𝓝 (t, 0)] fun p => (H ∘ K₀) (p + (r, 0)) :=
      he.mono fun p hp => congrArg H hp
    have ht0 : ((t, 0) : ℝ × ℂ) + (r, 0) = (t + r, 0) := by simp
    refine ⟨?_, ?_, ?_, fun hb => ?_⟩
    · filter_upwards [(hadd.continuousAt (x := (t, 0))).eventually
        (show ∀ᶠ q in 𝓝 (((t, 0) : ℝ × ℂ) + (r, 0)), ContDiffAt ℝ ∞ (H ∘ K₀) q by
          rw [ht0]; exact g1),
        he'.eventuallyEq_nhds] with p hp hpe
      exact (hp.comp p (contDiff_id.add contDiff_const).contDiffAt).congr_of_eventuallyEq hpe
    · rw [show K₁ (t, 0) = K₀ (((t, 0) : ℝ × ℂ) + (r, 0)) from he.self_of_nhds, ht0, g2]
    · rw [he'.fderiv_eq, he.fderiv_eq, fderiv_comp_add_right, fderiv_comp_add_right, ht0, g3]
    · rw [he'.fderiv_eq, fderiv_comp_add_right, ht0]
      rw [he.fderiv_eq, fderiv_comp_add_right, ht0] at hb
      exact g4 hb
  · exact hoff K₁ t hs fun hm => hn (hD' hm)

/-- Straight tubes are immersions along their cores. -/
theorem bijective_straight {K : ArcIndex g f → ℝ × ℂ → Space} {c δ ρ : ℝ}
    (h : IsStraightNear K c δ ρ) (hc : 0 < c) (hρ : 0 < ρ) (a : ArcIndex g f) (b : Bool) {t : ℝ}
    (ht : |t| < δ) : Bijective (fderiv ℝ (K a) ((if b then 1 else 0) + t, 0)) := by
  let σ : ℝ := if b then -c else c
  let σ' : ℝ := ArcIndex.footWidth a * (if ArcIndex.rightEnd a b then 1 else -1)
  let L : ℝ × ℂ →ₗ[ℝ] Space :=
    { toFun := fun p => !₂[σ' * p.2.im, -(p.2.re / 12), σ * p.1 * -faceHeight (ArcIndex.isTop a)]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by ext i; fin_cases i <;> simp <;> ring }
  let q : Space := !₂[ArcIndex.endX a b, 0, faceHeight (ArcIndex.isTop a)]
  have he : K a =ᶠ[𝓝 ((if b then 1 else 0) + t, 0)] fun p =>
      q + L.toContinuousLinearMap (p - ((if b then 1 else 0), 0)) := by
    have hmem : {p : ℝ × ℂ | |p.1 - (if b then 1 else 0)| < δ ∧ ‖p.2‖ < ρ} ∈
        𝓝 (((if b then 1 else 0) + t, 0) : ℝ × ℂ) :=
      ((isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const))
        continuous_const).inter
        (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)).mem_nhds
          ⟨by simpa using ht, by simpa using hρ⟩
    filter_upwards [hmem] with p hp
    obtain ⟨t', w⟩ := p
    obtain ⟨h0, h1⟩ := h a w (t' - (if b then 1 else 0)) hp.1 hp.2
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at h0 ⊢
      rw [h0]
      ext i
      fin_cases i <;> cases hR : ArcIndex.rightEnd a false <;>
        simp [q, L, σ, σ', flatEnd, inward, hR]
    · simp only [↓reduceIte, add_sub_cancel] at h1 ⊢
      rw [h1]
      ext i
      fin_cases i <;> cases hR : ArcIndex.rightEnd a true <;>
        simp [q, L, σ, σ', flatEnd, inward, hR]
  rw [he.fderiv_eq, fderiv_const_add]
  simp only [sub_eq_add_neg, fderiv_comp_add_right, ContinuousLinearMap.fderiv]
  have hinj : Injective L := by
    refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    have h0 := congrArg (fun x : Space => x 0) hp
    have h1 := congrArg (fun x : Space => x 1) hp
    have h2 := congrArg (fun x : Space => x 2) hp
    have hf : ArcIndex.footWidth a ≠ 0 := (ArcIndex.footWidth_pos a).ne'
    cases hb : b <;> cases hT : ArcIndex.isTop a <;> cases hR : ArcIndex.rightEnd a b <;>
      simp [L, σ, σ', hb, hT, faceHeight, hc.ne'] at h0 h1 h2 <;>
      exact Prod.ext (by simp_all) (Complex.ext (by simp_all) (by simp_all))
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L)
    (by simp [Complex.finrank_real_complex])).1 hinj⟩

namespace IsSoftTubes

variable {S : FramedTangleB (g + f) k} {B : BottomTopTangle g f}
  {K : ArcIndex g f → ℝ × ℂ → Space} {J : Fin k → ℝ × ℂ → Space} {c δ ρ : ℝ}

/-- The circles are periodic near their cores. -/
theorem circle_periodic (h : IsSoftTubes S B K J) (j : Fin k) (t : ℝ) (w : ℂ) (hw : ‖w‖ ≤ 2)
    (n : ℤ) : J j (t + n, w) = J j (t, w) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ i hi =>
    rw [show (t + ((i + 1 : ℤ) : ℝ)) = (t + ((i : ℤ) : ℝ)) + 1 by push_cast; ring,
      (h.circle_interior j _ w hw).2, hi]
  | pred i hi =>
    rw [← hi, show t + ((-(i : ℤ) : ℤ) : ℝ) = t + ((-(i : ℤ) - 1 : ℤ) : ℝ) + 1 by push_cast; ring,
      (h.circle_interior j _ w hw).2]

/-- A component and a segment of its core where an immersion step is done. -/
private def Window (g f k : ℕ) : Type := ArcIndex g f ⊕ Fin k × Bool

private def windowTube (K : ArcIndex g f → ℝ × ℂ → Space) (J : Fin k → ℝ × ℂ → Space) :
    Window g f k → ℝ × ℂ → Space
  | .inl a => K a
  | .inr (j, _) => J j

private def windowSegment (δ : ℝ) : Window g f k → Set ℝ
  | .inl _ => Icc δ (1 - δ)
  | .inr (_, b) => if b then Icc (1 / 2) 1 else Icc 0 (1 / 2)

/-- What the steps keep. -/
private def Improves (S : FramedTangleB (g + f) k) (B : BottomTopTangle g f) (c δ ρ : ℝ)
    (K K' : ArcIndex g f → ℝ × ℂ → Space) (J J' : Fin k → ℝ × ℂ → Space) : Prop :=
  IsSoftTubes S B K' J' ∧ IsStraightNear K' c δ ρ ∧
    (∀ a, ∀ t ∈ Icc (0 : ℝ) 1,
      Bijective (fderiv ℝ (K a) (t, 0)) → Bijective (fderiv ℝ (K' a) (t, 0))) ∧
    ∀ j t, Bijective (fderiv ℝ (J j) (t, 0)) → Bijective (fderiv ℝ (J' j) (t, 0))

/-- One window. -/
private theorem exists_improved (h : IsSoftTubes S B K J) (hst : IsStraightNear K c (δ / 2) ρ)
    (hc : 0 < c) (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hρ : ρ ≤ 2) (x : Window g f k) :
    ∃ K' J', Improves S B c (δ / 2) ρ K K' J J' ∧
      ∀ t ∈ windowSegment δ x, Bijective (fderiv ℝ (windowTube K' J' x) (t, 0)) := by
  let lo : ℝ := match x with
    | .inl _ => δ
    | .inr (_, b) => if b then 1 / 2 else 0
  let hi : ℝ := match x with
    | .inl _ => 1 - δ
    | .inr (_, b) => if b then 1 else 1 / 2
  have hseg : windowSegment δ x = Icc lo hi := by
    rcases x with a | ⟨j, b⟩
    · rfl
    · cases b <;> rfl
  let D : Set (ℝ × ℂ) := match x with
    | .inl _ => Ioo (δ / 2) (1 - δ / 2) ×ˢ ball 0 2
    | .inr _ => Ioo (lo - 1 / 4) (lo + 3 / 4) ×ˢ ball 0 2
  have hD : IsOpen D := by
    rcases x with a | ⟨j, b⟩ <;> exact isOpen_Ioo.prod isOpen_ball
  have hball : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) 2 → ‖w‖ ≤ 2 := fun hw =>
    (mem_ball_zero_iff.1 hw).le
  have hinj : InjOn (windowTube K J x) D := by
    rcases x with a | ⟨j, b⟩
    · rintro p ⟨hp, hp'⟩ q ⟨hq, hq'⟩ e
      exact congrArg Prod.snd (h.arc_injOn (x₁ := (a, p)) (x₂ := (a, q))
        ⟨⟨by linarith [hp.1], by linarith [hp.2]⟩, hball hp'⟩
        ⟨⟨by linarith [hq.1], by linarith [hq.2]⟩, hball hq'⟩ e)
    · rintro ⟨t, w⟩ ⟨hp, hp'⟩ ⟨t', w'⟩ ⟨hq, hq'⟩ e
      have e2 : J j (t + ((-⌊t⌋ : ℤ) : ℝ), w) = J j (t' + ((-⌊t'⌋ : ℤ) : ℝ), w') := by
        rw [h.circle_periodic j t w (hball hp'), h.circle_periodic j t' w' (hball hq')]
        exact e
      have e3 := h.circle_injOn (x₁ := (j, t + ((-⌊t⌋ : ℤ) : ℝ), w))
        (x₂ := (j, t' + ((-⌊t'⌋ : ℤ) : ℝ), w'))
        ⟨⟨by push_cast; linarith [Int.floor_le t], by push_cast; linarith [Int.lt_floor_add_one t]⟩,
          hball hp'⟩
        ⟨⟨by push_cast; linarith [Int.floor_le t'],
          by push_cast; linarith [Int.lt_floor_add_one t']⟩, hball hq'⟩ e2
      simp only [Prod.mk.injEq, true_and, Int.cast_neg] at e3
      have h1 : |((⌊t⌋ - ⌊t'⌋ : ℤ) : ℝ)| < 1 := by
        rw [abs_lt]
        push_cast
        constructor <;> linarith [hp.1, hp.2, hq.1, hq.2, e3.1]
      have h2 : ⌊t⌋ - ⌊t'⌋ = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
      exact Prod.ext (by have := sub_eq_zero.1 h2; rw [this] at e3; linarith [e3.1]) e3.2
  have hU : MapsTo (windowTube K J x) D openCube := by
    rcases x with a | ⟨j, b⟩
    · rintro ⟨t, w⟩ ⟨ht, hw⟩
      exact h.arc_interior a t ⟨by linarith [ht.1], by linarith [ht.2]⟩ w (hball hw)
    · rintro ⟨t, w⟩ ⟨-, hw⟩
      exact (h.circle_interior j t w (hball hw)).1
  have hsm : ∀ t ∈ Icc lo hi, ∀ᶠ p in 𝓝 ((t, 0) : ℝ × ℂ),
      ContDiffAt ℝ ∞ (windowTube K J x) p := by
    rcases x with a | ⟨j, b⟩
    · exact fun t ht => (h.arc_core a t ⟨by linarith [ht.1, hδ], by linarith [ht.2, hδ]⟩).1
    · exact fun t _ => (h.circle_core j t trivial).1
  have hind : ∀ t ∈ Icc lo hi, LinearIndependent ℝ
      ![fderiv ℝ (windowTube K J x) (t, 0) (1, 0), fderiv ℝ (windowTube K J x) (t, 0) (0, 1)] := by
    rcases x with a | ⟨j, b⟩
    · intro t ht
      exact (h.arc_core a).independent
        (Icc_mem_nhds (by linarith [ht.1, hδ]) (by linarith [ht.2, hδ]))
        ((S.arc_contDiff _).differentiable (by simp) t)
        (S.arc_deriv_ne_zero _ t ⟨by linarith [ht.1, hδ], by linarith [ht.2, hδ]⟩)
        (S.arcFrame_not_tangent _ t ⟨by linarith [ht.1, hδ], by linarith [ht.2, hδ]⟩)
    · intro t _
      exact (h.circle_core j).independent univ_mem
        ((S.circle_contDiff _).differentiable (by simp) t) (S.circle_deriv_ne_zero _ t)
        (S.circleFrame_not_tangent _ t)
  have hlh : lo ≤ hi ∧ Icc lo hi ×ˢ {(0 : ℂ)} ⊆ D := by
    rcases x with a | ⟨j, b⟩
    · refine ⟨show δ ≤ 1 - δ by linarith, fun p hp => ?_⟩
      obtain ⟨ht, hw⟩ : p.1 ∈ Icc δ (1 - δ) ∧ p.2 = 0 := hp
      exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, by simp [hw]⟩
    · refine ⟨by cases b <;> norm_num [lo, hi], fun p hp => ?_⟩
      obtain ⟨ht, hw⟩ : p.1 ∈ Icc lo hi ∧ p.2 = 0 := hp
      refine ⟨⟨by linarith [ht.1], ?_⟩, by simp [hw]⟩
      have := ht.2
      cases b <;> norm_num [lo, hi] at this ⊢ <;> linarith
  obtain ⟨H, hH, hHD, hnew, hkeep⟩ := exists_step hlh.1 hD hlh.2 hinj hU hsm hind
  have hkK : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, Keeps H (K a) t := by
    intro a t ht
    refine hkeep _ t (h.arc_core a t ht).1 ?_
    rcases x with a' | ⟨j, b⟩
    · by_cases hm : K a (t, 0) ∈ K a' '' D
      · obtain ⟨⟨t', w'⟩, ⟨ht', hw'⟩, e⟩ := hm
        obtain ⟨rfl, rfl, rfl⟩ : a' = a ∧ t' = t ∧ w' = 0 := by
          simpa only [Prod.mk.injEq] using h.arc_injOn (x₁ := (a', t', w')) (x₂ := (a, t, 0))
            ⟨⟨by linarith [ht'.1], by linarith [ht'.2]⟩, hball hw'⟩ ⟨ht, by simp⟩ e
        exact .inl ⟨0, ⟨by simpa using ht', hw'⟩, .of_forall fun p => by
          simp [windowTube, show ((0, 0) : ℝ × ℂ) = 0 from rfl]⟩
      · exact .inr hm
    · exact .inr fun ⟨⟨t', w'⟩, ⟨_, hw'⟩, e⟩ =>
        h.disjoint a j t 0 t' w' ht (by simp) (hball hw') e.symm
  have hkJ : ∀ j t, Keeps H (J j) t := by
    intro j t
    refine hkeep _ t (h.circle_core j t trivial).1 ?_
    rcases x with a' | ⟨j', b⟩
    · exact .inr fun ⟨⟨t', w'⟩, ⟨ht', hw'⟩, e⟩ => h.disjoint a' j t' w' t 0
        ⟨by linarith [ht'.1], by linarith [ht'.2]⟩ (hball hw') (by simp) e
    · by_cases hm : J j (t, 0) ∈ J j' '' D
      · obtain ⟨⟨t', w'⟩, ⟨ht', hw'⟩, e⟩ := hm
        have e2 : J j' (t' + ((-⌊t'⌋ : ℤ) : ℝ), w') = J j (t + ((-⌊t⌋ : ℤ) : ℝ), 0) := by
          rw [h.circle_periodic j' t' w' (hball hw'), h.circle_periodic j t 0 (by simp)]
          exact e
        have e3 := h.circle_injOn (x₁ := (j', t' + ((-⌊t'⌋ : ℤ) : ℝ), w'))
          (x₂ := (j, t + ((-⌊t⌋ : ℤ) : ℝ), 0))
          ⟨⟨by push_cast; linarith [Int.floor_le t'],
            by push_cast; linarith [Int.lt_floor_add_one t']⟩, hball hw'⟩
          ⟨⟨by push_cast; linarith [Int.floor_le t],
            by push_cast; linarith [Int.lt_floor_add_one t]⟩,
            by simp⟩ e2
        simp only [Prod.mk.injEq, Int.cast_neg] at e3
        obtain ⟨rfl, e4, rfl⟩ := e3
        refine .inl ⟨((⌊t'⌋ - ⌊t⌋ : ℤ) : ℝ), ?_, ?_⟩
        · rw [show t + ((⌊t'⌋ - ⌊t⌋ : ℤ) : ℝ) = t' by push_cast; linarith]
          exact ⟨ht', hw'⟩
        · filter_upwards [(isOpen_univ.prod isOpen_ball).mem_nhds
            (show ((t, 0) : ℝ × ℂ) ∈ univ ×ˢ ball 0 2 by simp)] with p hp
          obtain ⟨p, w⟩ := p
          rw [Prod.mk_add_mk, add_zero]
          exact (h.circle_periodic _ p w (hball hp.2) _).symm
      · exact .inr hm
  refine ⟨fun a => H ∘ K a, fun j => H ∘ J j, ⟨?_, ?_, fun a t ht => (hkK a t ht).2.2.2,
    fun j t => (hkJ j t).2.2.2⟩, ?_⟩
  · refine h.moved H hH h.width h.height (fun a => eqOn_refl _ _) (fun j => eqOn_refl _ _)
      (fun a t ht => ?_) fun j t ht => ?_
    · obtain ⟨-, h2, h3⟩ := h.arc_core a t ht
      exact ⟨(hkK a t ht).1, (hkK a t ht).2.1.trans h2, by rw [(hkK a t ht).2.2.1]; exact h3⟩
    · obtain ⟨-, h2, h3⟩ := h.circle_core j t ht
      exact ⟨(hkJ j t).1, (hkJ j t).2.1.trans h2, by rw [(hkJ j t).2.2.1]; exact h3⟩
  · intro a w t ht hw
    obtain ⟨e0, e1⟩ := hst a w t ht hw
    have hfixK : ∀ r : ℝ, (r < δ / 2 ∨ 1 - δ / 2 < r) → r ∈ Icc (0 : ℝ) 1 →
        H (K a (r, w)) = K a (r, w) := fun r hr hr01 => by
      refine hHD _ fun hm => ?_
      rcases x with a' | ⟨j, b⟩
      · obtain ⟨⟨t', w'⟩, ⟨ht', hw'⟩, e⟩ := hm
        have := congrArg (fun p : ArcIndex g f × ℝ × ℂ => p.2.1)
          (h.arc_injOn (x₁ := (a', t', w')) (x₂ := (a, r, w))
            ⟨⟨by linarith [ht'.1], by linarith [ht'.2]⟩, hball hw'⟩ ⟨hr01, hw.le.trans hρ⟩ e)
        simp only at this
        rcases hr with hr | hr <;> linarith [ht'.1, ht'.2]
      · obtain ⟨⟨t', w'⟩, ⟨-, hw'⟩, e⟩ := hm
        exact h.disjoint a j r w t' w' hr01 (hw.le.trans hρ) (hball hw') e.symm
    have hout : ∀ (b : Bool) (s : ℝ), 0 ≤ s →
        flatEnd a b w + (-(c * s)) • inward a ∉ openCube := fun b s hs hm => by
      have h2 := hm.2.2
      have hs' : 0 ≤ c * s := mul_nonneg hc.le hs
      cases hT : ArcIndex.isTop a <;> simp [flatEnd, inward, faceHeight, hT, abs_lt] at h2 <;>
        linarith
    rw [abs_lt] at ht
    refine ⟨?_, ?_⟩
    · show H (K a (t, w)) = _
      rcases lt_or_ge t 0 with h0 | h0
      · rw [e0]
        refine hH _ ?_
        have := hout false (-t) (by linarith)
        rwa [show -(c * -t) = c * t by ring] at this
      · rw [hfixK t (.inl ht.2) ⟨h0, by linarith⟩, e0]
    · show H (K a (1 + t, w)) = _
      rcases le_or_gt t 0 with h0 | h0
      · rw [hfixK (1 + t) (.inr (by linarith)) ⟨by linarith, by linarith⟩, e1]
      · rw [e1]
        refine hH _ ?_
        have := hout true t h0.le
        rwa [neg_smul, ← sub_eq_add_neg] at this
  · intro t ht
    rw [hseg] at ht
    rcases x with a | ⟨j, b⟩ <;> exact hnew t ht

/-- **Soft tubes straight near the ends become immersed along all cores**, straight near the ends
still, the tangle unchanged. -/
theorem exists_immersed (h : IsSoftTubes S B K J) (hst : IsStraightNear K c δ ρ) (hc : 0 < c)
    (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hρ : 0 < ρ) (hρ' : ρ ≤ 2) :
    ∃ K' J', IsSoftTubes S B K' J' ∧ IsStraightNear K' c (δ / 2) ρ ∧
      (∀ a, ∀ t ∈ Icc (0 : ℝ) 1, Bijective (fderiv ℝ (K' a) (t, 0))) ∧
      ∀ j t, Bijective (fderiv ℝ (J' j) (t, 0)) := by
  classical
  have : Finite (Window g f k) := inferInstanceAs (Finite (ArcIndex g f ⊕ Fin k × Bool))
  have : Fintype (Window g f k) := Fintype.ofFinite _
  have hst' : IsStraightNear K c (δ / 2) ρ := fun a w t ht hw => hst a w t (by linarith) hw
  have hgood : ∀ s : Finset (Window g f k), ∃ K' J', Improves S B c (δ / 2) ρ K K' J J' ∧
      ∀ x ∈ s, ∀ t ∈ windowSegment δ x, Bijective (fderiv ℝ (windowTube K' J' x) (t, 0)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨K, J, ⟨h, hst', fun _ _ _ => id, fun _ _ => id⟩, by simp⟩
    | insert x s _ ih =>
      obtain ⟨K₁, J₁, ⟨h₁, hst₁, hK₁, hJ₁⟩, hs⟩ := ih
      obtain ⟨K₂, J₂, ⟨h₂, hst₂, hK₂, hJ₂⟩, hx⟩ := h₁.exists_improved hst₁ hc hδ hδ' hρ' x
      refine ⟨K₂, J₂, ⟨h₂, hst₂, fun a t ht hb => hK₂ a t ht (hK₁ a t ht hb),
        fun j t hb => hJ₂ j t (hJ₁ j t hb)⟩, fun y hy t ht => ?_⟩
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hx t ht
      · have h' := hs y hy t ht
        rcases y with a | ⟨j, b⟩
        · exact hK₂ a t ⟨by linarith [ht.1, hδ], by linarith [ht.2, hδ]⟩ h'
        · exact hJ₂ j t h'
  obtain ⟨K', J', ⟨h', hst'', hK', hJ'⟩, hall⟩ := hgood Finset.univ
  refine ⟨K', J', h', hst'', fun a t ht => ?_, fun j t => ?_⟩
  · by_cases hm : t ∈ Icc δ (1 - δ)
    · exact hall (.inl a) (Finset.mem_univ _) t hm
    · refine hK' a t ht ?_
      obtain ⟨b, t₀, ht₀, rfl⟩ :
          ∃ (b : Bool) (t₀ : ℝ), |t₀| < δ ∧ t = (if b then 1 else 0) + t₀ := by
        rcases not_and_or.1 hm with h0 | h0
        · exact ⟨false, t, by rw [abs_of_nonneg ht.1]; exact not_le.1 h0, by simp⟩
        · exact ⟨true, t - 1, by rw [abs_lt]; constructor <;> linarith [ht.2, not_le.1 h0], by simp⟩
      exact bijective_straight hst hc hρ a b ht₀
  · let r := t - ⌊t⌋
    have hr : r ∈ Ico (0 : ℝ) 1 :=
      ⟨by simp only [r]; linarith [Int.floor_le t],
        by simp only [r]; linarith [Int.lt_floor_add_one t]⟩
    have hb : Bijective (fderiv ℝ (J' j) (r, 0)) := by
      by_cases h2 : r ≤ 1 / 2
      · exact hall (.inr (j, false)) (Finset.mem_univ _) r ⟨hr.1, h2⟩
      · exact hall (.inr (j, true)) (Finset.mem_univ _) r ⟨(not_le.1 h2).le, hr.2.le⟩
    have he : J' j =ᶠ[𝓝 (r, 0)] fun p => J' j (p + ((⌊t⌋ : ℝ), 0)) := by
      filter_upwards [(isOpen_univ.prod isOpen_ball).mem_nhds
        (show ((r, 0) : ℝ × ℂ) ∈ univ ×ˢ ball 0 2 by simp)] with p hp
      obtain ⟨p, w⟩ := p
      rw [Prod.mk_add_mk, add_zero]
      exact (h'.circle_periodic j p w (mem_ball_zero_iff.1 hp.2).le _).symm
    rw [he.fderiv_eq, fderiv_comp_add_right, show ((r, 0) : ℝ × ℂ) + ((⌊t⌋ : ℝ), 0) = (t, 0) by
      simp [r]] at hb
    exact hb

end IsSoftTubes

end StatementNotions.Tubes

end
