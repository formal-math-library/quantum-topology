import Canon.Models.PantsTrace.Cylinder.Lift
import Mathlib.Analysis.Calculus.Deriv.Prod

open Set Function Metric Topology Manifold PlaneCircles
open scoped Manifold ContDiff

noncomputable section

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E1" => EuclideanSpace ℝ (Fin 1)

namespace PantsTrace

/-- The differential of `I → ℝ` is injective. -/
theorem injective_mfderiv_val_Icc (z : Icc (0 : ℝ) 1) :
    Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) z) := by
  have hsplit : ∀ w : E1, w = w 0 • EuclideanSpace.single 0 (1 : ℝ) := fun w =>
    ext1 (by rw [PiLp.smul_apply, single_E1, smul_eq_mul, mul_one])
  set D : E1 →L[ℝ] ℝ := mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) z with hD
  set o : E1 := (1 : TangentSpace (𝓡∂ 1) z) with ho
  have h1 : D o = 1 := mfderiv_subtypeVal_Icc_one z
  have he : D (EuclideanSpace.single 0 (1 : ℝ)) ≠ 0 := by
    intro h0
    rw [hsplit o, map_smul, h0, smul_zero] at h1
    exact zero_ne_one h1
  show Injective D
  refine (injective_iff_map_eq_zero D).2 fun w hw => ?_
  rw [hsplit w, map_smul, smul_eq_mul] at hw
  have h0 : w 0 = 0 := (mul_eq_zero.1 hw).resolve_right he
  rw [hsplit w, h0, zero_smul]

/-- A linear form on `ℝ × ℝ` by its values on the basis. -/
theorem clm_pair (L : ℝ × ℝ →L[ℝ] ℝ) (x y : ℝ) : L (x, y) = x * L (1, 0) + y * L (0, 1) := by
  have e : ((x, y) : ℝ × ℝ) = x • ((1, 0) : ℝ × ℝ) + y • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp only [Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul, mul_one,
      mul_zero, add_zero, zero_add]
  rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The derivative of `r e^{iφ}` along a curve. -/
theorem hasDerivAt_polarPt {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y => polarPt (f y) (g y))
      (pt (f' * Real.cos (g x) - f x * g' * Real.sin (g x))
        (f' * Real.sin (g x) + f x * g' * Real.cos (g x))) x := by
  have h0 := (hf.mul hg.cos).smul_const eX
  have h1 := (hf.mul hg.sin).smul_const eY
  show HasDerivAt (fun y => (f y * Real.cos (g y)) • eX + (f y * Real.sin (g y)) • eY) _ x
  refine (h0.add h1).congr_deriv ?_
  show _ = (f' * Real.cos (g x) - f x * g' * Real.sin (g x)) • eX +
    (f' * Real.sin (g x) + f x * g' * Real.cos (g x)) • eY
  congr 2 <;> ring

/-- The derivative of `θ ↦ (3, 0) + e^{iθ}`. -/
theorem hasDerivAt_circPt (θ : ℝ) :
    HasDerivAt circPt (pt (-Real.sin θ) (Real.cos θ)) θ := by
  have h0 := ((Real.hasDerivAt_cos θ).const_add 3).smul_const eX
  have h1 := (Real.hasDerivAt_sin θ).smul_const eY
  exact h0.add h1

/-- Near `α`, the lift about `α` of the angle of `(3, 0) + e^{iθ}` is `θ`. -/
theorem liftAng_circPt_eventually (α : ℝ) : ∀ᶠ θ in 𝓝 α, liftAng α (circPt θ) = θ := by
  filter_upwards [Ioo_mem_nhds (show α - Real.pi < α by linarith [Real.pi_pos])
    (show α < α + Real.pi by linarith [Real.pi_pos])] with θ hθ
  refine polarAng_eq one_pos ?_ ?_ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  · rw [pt_zero, circPt, pt_zero, one_mul]; ring
  · rw [pt_one, circPt, pt_one, one_mul]

/-- The planar cylinder is an immersion off the corners at `t = 1`. -/
theorem PhiData.injective_mfderiv_cylS1 (P : PhiData)
    (hdir : ∀ θ ∉ cornerSet, Real.sin 1 * |Real.cos (ψK θ)| ≠ (a - Real.cos 1) * |Real.sin (ψK θ)|)
    {z : sigmaCircles 1 × Icc (0 : ℝ) 1} (hz : z ∈ cylSmoothSet) :
    Injective (mfderiv (𝓑 1) 𝓘(ℝ, E2) P.polar.cylS1 z) := by
  have hq := circPt_θOf (circ1 z.1)
  set α := θOf z.1.1 with hαdef
  set t := z.2.1 with htdef
  have ht : t ∈ Icc (0 : ℝ) 1 := z.2.2
  have hcond : t < 1 ∨ α ∉ cornerSet := by
    rcases z.2.2.2.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr (θOf_not_mem_cornerSet hz h)
  have hd : t < 1 ∨ Real.sin 1 * |Real.cos (P.Φ α t)| ≠
      (a - Real.cos 1) * |Real.sin (P.Φ α t)| := by
    rcases z.2.2.2.lt_or_eq with h | h
    · exact Or.inl h
    · right; rw [htdef, h, P.one]; exact hdir _ (θOf_not_mem_cornerSet hz h)
  have hΦf := ((P.contDiffAt α t ht hcond).differentiableAt (by decide)).hasFDerivAt
  set LΦ := fderiv ℝ (fun p : ℝ × ℝ => P.Φ p.1 p.2) (α, t) with hLΦ
  have hρf := ((contDiffAt_ρS hd).differentiableAt (by decide)).hasFDerivAt
  set Lρ := fderiv ℝ (fun p : ℝ × ℝ => ρS p.1 p.2) (P.Φ α t, t) with hLρ
  have hΦθ : HasDerivAt (fun θ => P.Φ θ t) (LΦ (1, 0)) α := by
    have h := hΦf.comp_hasDerivAt α ((hasDerivAt_id α).prodMk (hasDerivAt_const α t))
    exact h
  have hΦt : HasDerivAt (fun τ => P.Φ α τ) (LΦ (0, 1)) t := by
    have h := hΦf.comp_hasDerivAt t ((hasDerivAt_const t α).prodMk (hasDerivAt_id t))
    exact h
  have hρθ : HasDerivAt (fun θ => ρS (P.Φ θ t) t) (Lρ (LΦ (1, 0), 0)) α := by
    have h := hρf.comp_hasDerivAt α (hΦθ.prodMk (hasDerivAt_const α t))
    exact h
  have hρτ : HasDerivAt (fun τ => ρS (P.Φ α τ) τ) (Lρ (LΦ (0, 1), 1)) t := by
    have h := hρf.comp_hasDerivAt_of_eq t (hΦt.prodMk (hasDerivAt_id t)) rfl
    exact h
  have hρt : HasDerivAt (fun τ => ρS (P.Φ α t) τ) (Lρ (0, 1)) t := by
    have h := hρf.comp_hasDerivAt t ((hasDerivAt_const t (P.Φ α t)).prodMk (hasDerivAt_id t))
    exact h
  obtain ⟨ρ', hρ', hρ'0⟩ := exists_hasDerivAt_ρS ht.2 hd
  have hρt0 : Lρ (0, 1) ≤ 0 := by rw [hρt.unique hρ']; exact hρ'0
  have hFθ : HasDerivAt (fun θ => radF (ρS (P.Φ θ t) t) t) (t * Lρ (LΦ (1, 0), 0)) α := by
    have h := (hasDerivAt_const α ((1 - t) * R)).add (hρθ.const_mul t)
    rw [zero_add] at h
    exact h
  have hFτ : HasDerivAt (fun τ => radF (ρS (P.Φ α τ) τ) τ)
      (-R + ρS (P.Φ α t) t + t * Lρ (LΦ (0, 1), 1)) t := by
    have h := (((hasDerivAt_id t).const_sub 1).mul_const R).add ((hasDerivAt_id t).mul hρτ)
    refine h.congr_deriv ?_
    simp only [id]
    ring
  set F := radF (ρS (P.Φ α t) t) t with hFdef
  set A : E2 := pt (t * Lρ (LΦ (1, 0), 0) * Real.cos (P.Φ α t) - F * LΦ (1, 0) * Real.sin (P.Φ α t))
    (t * Lρ (LΦ (1, 0), 0) * Real.sin (P.Φ α t) + F * LΦ (1, 0) * Real.cos (P.Φ α t)) with hAdef
  set B : E2 := pt ((-R + ρS (P.Φ α t) t + t * Lρ (LΦ (0, 1), 1)) * Real.cos (P.Φ α t) -
      F * LΦ (0, 1) * Real.sin (P.Φ α t))
    ((-R + ρS (P.Φ α t) t + t * Lρ (LΦ (0, 1), 1)) * Real.sin (P.Φ α t) +
      F * LΦ (0, 1) * Real.cos (P.Φ α t)) with hBdef
  have hA : HasDerivAt (fun θ => P.polar.cylθ θ t) A α := hasDerivAt_polarPt hFθ hΦθ
  have hB : HasDerivAt (fun τ => P.polar.cylθ α τ) B t := hasDerivAt_polarPt hFτ hΦt
  set g1 : E2 → E2 := fun q => P.cylLift α (q, t) with hg1def
  have hg1 : ContDiffAt ℝ ∞ g1 z.1.1 :=
    ContDiffAt.comp (g := P.cylLift α) (f := fun q : E2 => (q, t)) z.1.1
      (P.contDiffAt_cylLift hdir hz) (contDiffAt_id.prodMk contDiffAt_const)
  have hD1 := (hg1.differentiableAt (by decide)).hasFDerivAt
  have hcurve := hD1.comp_hasDerivAt_of_eq α (hasDerivAt_circPt α) hq.symm
  have hev : (fun θ => P.polar.cylθ θ t) =ᶠ[𝓝 α] g1 ∘ circPt :=
    (liftAng_circPt_eventually α).mono fun θ hθ => by
      simp only [Function.comp_apply, hg1def, PhiData.cylLift, hθ]
  have hAeq := hA.unique (hcurve.congr_of_eventuallyEq hev)
  have hv : ContMDiff (𝓡 1) 𝓘(ℝ, E2) ∞ (fun x : sigmaCircles 1 => (x.1 : E2)) :=
    isSmoothEmbedding_val.contMDiff
  have hcx : cx z.1.1 = 3 := by
    rw [cx_of 1 (by rw [Nat.cast_one, mul_one]; exact circ1 z.1), Nat.cast_one, mul_one]
  have h0 := congrArg (fun w : E2 => w 0) hq
  have h1 := congrArg (fun w : E2 => w 1) hq
  simp only [circPt, pt_zero, pt_one] at h0 h1
  have hu : (-z.1.1 1) • eX + (z.1.1 0 - cx z.1.1) • eY = pt (-Real.sin α) (Real.cos α) := by
    rw [hcx, ← h1, ← h0]
    show _ = (-Real.sin α) • eX + Real.cos α • eY
    congr 2
    ring
  have part1 : ∀ w : E1, mfderiv (𝓡 1) 𝓘(ℝ, E2) (fun x : sigmaCircles 1 => P.polar.cylS1 (x, z.2))
      z.1 w = w 0 • fderiv ℝ g1 z.1.1 (pt (-Real.sin α) (Real.cos α)) := by
    intro w
    have e1 : (fun x : sigmaCircles 1 => P.polar.cylS1 (x, z.2)) =
        g1 ∘ (fun x : sigmaCircles 1 => (x.1 : E2)) :=
      funext fun x => P.polar.cylS1_eq_lift α (x, z.2)
    have hval : mfderiv (𝓡 1) 𝓘(ℝ, E2) (fun x : sigmaCircles 1 => (x.1 : E2)) z.1 w =
        w 0 • ((-z.1.1 1) • eX + (z.1.1 0 - cx z.1.1) • eY) := mfderiv_val z.1 w
    have hc := mfderiv_comp_apply (I' := 𝓘(ℝ, E2)) (g := g1)
      (f := fun x : sigmaCircles 1 => (x.1 : E2)) z.1
      (hg1.differentiableAt (by decide)).mdifferentiableAt
      ((hv z.1).mdifferentiableAt (by decide)) w
    rw [e1]
    refine hc.trans ?_
    rw [mfderiv_eq_fderiv, hval, hu]
    exact (fderiv ℝ g1 z.1.1).map_smul _ _
  have part2 : ∀ w : E1, mfderiv (𝓡∂ 1) 𝓘(ℝ, E2)
      (fun s : Icc (0 : ℝ) 1 => P.polar.cylS1 (z.1, s)) z.2 w =
      (show ℝ from mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) z.2 w) •
        deriv (fun τ => P.polar.cylθ α τ) t := by
    intro w
    have e2 : (fun s : Icc (0 : ℝ) 1 => P.polar.cylS1 (z.1, s)) =
        (fun τ => P.polar.cylθ α τ) ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ) := rfl
    have hc2 := mfderiv_comp_apply (I' := 𝓘(ℝ, ℝ)) (g := fun τ => P.polar.cylθ α τ)
      (f := (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) z.2 hB.differentiableAt.mdifferentiableAt
      ((contMDiff_subtypeVal_Icc (n := ∞) z.2).mdifferentiableAt (by decide)) w
    rw [e2]
    refine hc2.trans ?_
    rw [mfderiv_eq_fderiv, hB.hasFDerivAt.fderiv, hB.deriv]
    rfl
  have hmd : MDifferentiableAt (𝓑 1) 𝓘(ℝ, E2) P.polar.cylS1 z :=
    ((P.contMDiffOn_cylS1 hdir z hz).contMDiffAt
      (isOpen_cylSmoothSet.mem_nhds hz)).mdifferentiableAt (by decide)
  refine (injective_iff_map_eq_zero _).2 fun v hv0 => ?_
  set c : ℝ := mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) z.2 v.2 with hc
  have hsum : mfderiv (𝓑 1) 𝓘(ℝ, E2) P.polar.cylS1 z v = v.1 0 • A + c • B := by
    rw [mfderiv_prod_eq_add_apply hmd, part1, part2, ← hAeq, hB.deriv]
    rfl
  have hE : v.1 0 • A + c • B = (0 : E2) := hsum.symm.trans hv0
  have e0 := congrArg (fun w : E2 => w 0) hE
  have e1 := congrArg (fun w : E2 => w 1) hE
  simp only [A, B, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one,
    PiLp.zero_apply] at e0 e1
  have hsc := Real.sin_sq_add_cos_sq (P.Φ α t)
  have hF : 0 < radF (ρS (P.Φ α t) t) t := P.polar.rad_pos _ ht
  have hΦθpos : 0 < LΦ (1, 0) := by
    have h := P.deriv_pos α t ht hcond
    rw [hΦθ.deriv] at h
    exact h
  have hneg : -R + ρS (P.Φ α t) t + t * Lρ (0, 1) < 0 := by
    have h := ρS_lt_R (φ := P.Φ α t) ht
    nlinarith [ht.1]
  have hp1 := clm_pair Lρ (LΦ (1, 0)) 0
  have hp2 := clm_pair Lρ (LΦ (0, 1)) 1
  have k1 : radF (ρS (P.Φ α t) t) t * (v.1 0 * LΦ (1, 0) + c * LΦ (0, 1)) =
      radF (ρS (P.Φ α t) t) t * 0 := by
    linear_combination (-Real.sin (P.Φ α t)) * e0 + Real.cos (P.Φ α t) * e1 -
      (radF (ρS (P.Φ α t) t) t * (v.1 0 * LΦ (1, 0) + c * LΦ (0, 1))) * hsc
  have k1' := mul_left_cancel₀ hF.ne' k1
  have k2 : v.1 0 * (t * Lρ (LΦ (1, 0), 0)) +
      c * (-R + ρS (P.Φ α t) t + t * Lρ (LΦ (0, 1), 1)) = 0 := by
    linear_combination Real.cos (P.Φ α t) * e0 + Real.sin (P.Φ α t) * e1 -
      (v.1 0 * (t * Lρ (LΦ (1, 0), 0)) +
        c * (-R + ρS (P.Φ α t) t + t * Lρ (LΦ (0, 1), 1))) * hsc
  have k3 : c * (-R + ρS (P.Φ α t) t + t * Lρ (0, 1)) = 0 := by
    linear_combination k2 - t * Lρ (1, 0) * k1' - v.1 0 * t * hp1 - c * t * hp2
  have hc0 : c = 0 := (mul_eq_zero.1 k3).resolve_right hneg.ne
  have hv1 : v.1 0 = 0 := by
    rw [hc0, zero_mul, add_zero] at k1'
    exact (mul_eq_zero.1 k1').resolve_right hΦθpos.ne'
  refine Prod.ext (ext1 ?_) (injective_mfderiv_val_Icc z.2 ?_)
  · rw [hv1]; rfl
  · rw [← hc, hc0]
    exact (map_zero _).symm

end PantsTrace
