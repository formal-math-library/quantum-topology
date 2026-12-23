/-
The side of a hyperbolic crossing on which the smoothing exists.
-/
import Canon.Lemmas.SkeinCount.Adapted.Family
import Canon.Lemmas.SkeinCount.Hyperbolic.Family
import Canon.Lemmas.SkeinCount.Walls.FramingChange.Data

/-!
# The sign of a hyperbolic crossing

In every chart in which the pair of discs with the parameter `t` is a pair of branches, the
parameter of the branches has the sign of `t`.

## Main results

* `SkeinsOnBranes.Hyperbolic.sign_eq`.
-/

noncomputable section

open Set Filter Topology
open Canon.Models.CayleyDisc
open SkeinsOnBranes.Torus
open scoped Manifold ContDiff

namespace SkeinsOnBranes.Hyperbolic

/-- Along the real axis a branch runs along the boundary, with the surface on the left. -/
theorem hasDerivAt_branch {u : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ)} {U : Set (Fin 3 → ℂ)}
    {Φ : (Fin 3 → ℂ) → Fin 3 → ℂ} {g : ℝ} {ψ : Bool → ℂ → u.carrier}
    (h : u.IsModelParam U Φ upperPlane (hyperbolicBranches g) ψ) (hU : IsOpen U)
    (hΦ : ContMDiffOn 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) ∞ Φ U) (b : Bool) (a : ℝ) :
    ψ b a ∈ (𝓡∂ 2).boundary u.carrier ∧ ∃ l : ℝ, 0 < l ∧
      HasDerivAt (fun x : ℝ => u.toFun (ψ b x)) (l • u.partialDeriv (ψ b a) 1) a := by
  have hD := isModelDomain_hyperbolicBranches g
  let γ : ℝ → u.carrier := fun x => ψ b x
  have hγs : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ :=
    (h.contMDiffOn b).comp_contMDiff Complex.ofRealCLM.contDiff.contMDiff
      fun x => (ofReal_mem_upperPlane x).1
  have hγb (x) : γ x ∈ (𝓡∂ 2).boundary u.carrier :=
    (h.mem_boundary_iff hD hU hΦ.continuousOn (ofReal_mem_upperPlane x).1).2
      (ofReal_mem_upperPlane x).2
  refine ⟨hγb a, BorderedRiemannSurface.boundarySpeed γ univ a, ?_, ?_⟩
  · refine h.boundarySpeed_pos hD hU hΦ (i := b) (τ := (1 : ℂ))
      ((Complex.ofRealCLM.hasDerivAt (x := a)).congr_deriv (by simp)) one_ne_zero
      (Eventually.of_forall ofReal_mem_upperPlane)
      (eventually_nhdsWithin_of_forall fun c (hc : 0 < c) => ?_)
    show 0 ≤ ((a : ℂ) + c • (Complex.I * 1)).im
    simpa using hc.le
  · let Du : EuclideanSpace ℝ (Fin 2) →L[ℝ] Fin 3 → ℂ :=
      mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) u.toFun (γ a)
    let Dγ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ a
    have hm : HasFDerivAt (fun x => u.toFun (γ x)) (Du.comp Dγ) a :=
      hasMFDerivAt_iff_hasFDerivAt.1
        ((u.contMDiff_toFun.mdifferentiableAt (by simp)).hasMFDerivAt.comp a
        (hγs.mdifferentiableAt (by simp)).hasMFDerivAt)
    exact hm.hasDerivAt.congr_deriv ((congrArg Du (mfderiv_boundary_curve hγs hγb a)).trans
      (map_smul Du _ _))

/-- **The points of the torus by their coordinates in a chart.** The third coordinate runs along the
third axis, and where the chart of the torus is the identity to first order, the frame is
positive. -/
theorem exists_inverse {s : ℝ} {U : Set (Fin 3 → ℂ)} {Φ : (Fin 3 → ℂ) → Fin 3 → ℂ}
    (hch : brane.IsAdaptedChart s U Φ) : ∃ G : (Fin 3 → ℝ) → Fin 3 → ℂ, ContDiff ℝ ∞ G ∧
      (∀ x ∈ U, x ∈ range (brane.map s) → G (realCoord (Φ x)) = x) ∧
      (∀ v, ∃ ρ : ℝ, ρ ≠ 0 ∧ fderiv ℝ G v (Pi.single 2 1) = Pi.single 2 (ρ : ℂ)) ∧
      ∀ v, G v 0 = -Complex.I → G v 1 = Complex.I →
        0 < (Pi.basisFun ℝ (Fin 3)).det fun i => realCoord (fderiv ℝ G v (Pi.single i 1)) := by
  have : Nonempty space := ⟨⟨_, invFun_mem origin_mem.2⟩⟩
  let C := brane.lagrangianCoordInv s U Φ
  have hC := hch.contMDiff_lagrangianCoordInv
  have hG : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℂ) ∞ fun v => brane.map s (C v) :=
    (brane.contMDiff_map_time s).comp hC
  have hGd (v) (w) : fderiv ℝ (fun v => brane.map s (C v)) v w = mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ)
      (brane.map s) (C v) (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) C v w) := by
    rw [← mfderiv_eq_fderiv]
    exact DFunLike.congr_fun
      (((brane.contMDiff_map_time s).mdifferentiableAt (by simp)).hasMFDerivAt.comp v
      (hC.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv w
  refine ⟨fun v => brane.map s (C v), hG.contDiff, ?_, fun v => ?_, fun v h0 h1 => ?_⟩
  · rintro _ hx ⟨m, rfl⟩
    exact congrArg (brane.map s) (hch.lagrangianCoordInv_apply hx)
  · obtain ⟨hm, hmv⟩ := hch.lagrangianCoordInv_spec v
    obtain ⟨r, hr, hξ⟩ := hch.2.2.2.2.2.1 (C v) hm
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] Fin 3 → ℝ :=
      mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) (brane.lagrangianCoord s Φ) (C v)
    let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] Fin 3 → ℂ :=
      mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (brane.map s) (C v)
    let D : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) C v
    let ξ : EuclideanSpace ℝ (Fin 3) := brane.vectorField s (C v)
    have h1 : L ξ = Pi.single 2 r := by
      have h2 := realCoord.hasFDerivAt.hasMFDerivAt.comp (C v)
        (((hch.isPointChart.contMDiffAt hm).comp (C v)
          (brane.contMDiff_map_time s).contMDiffAt).mdifferentiableAt (by simp)).hasMFDerivAt
      refine (DFunLike.congr_fun h2.mfderiv _).trans ((congrArg realCoord hξ).trans ?_)
      funext k
      fin_cases k <;> simp [realCoord]
    have h2 : L (D (Pi.single 2 1)) = Pi.single 2 1 := by
      have h3 := ((hch.contMDiffAt_lagrangianCoord hm).mdifferentiableAt
        (by simp)).hasMFDerivAt.comp v
        (hC.mdifferentiableAt (by simp)).hasMFDerivAt
      rw [show brane.lagrangianCoord s Φ ∘ C = id from funext fun w =>
        (hch.lagrangianCoordInv_spec w).2] at h3
      exact (DFunLike.congr_fun (h3.mfderiv.symm.trans mfderiv_id) _)
    have h3 : D (Pi.single 2 1) = r⁻¹ • ξ := (hch.bijective_mfderiv_lagrangianCoord hm).1 <| by
      refine h2.trans ?_
      refine Eq.trans ?_ (map_smul L r⁻¹ ξ).symm
      rw [h1, ← Pi.single_smul, smul_eq_mul, inv_mul_cancel₀ hr]
    refine ⟨r⁻¹, inv_ne_zero hr,
      (hGd v _).trans ((congrArg A h3).trans ((map_smul A _ _).trans ?_))⟩
    rw [show A ξ = _ from mfderiv_map_field s (C v), ← Pi.single_smul, Complex.real_smul, mul_one]
  · obtain ⟨hm, hmv⟩ := hch.lagrangianCoordInv_spec v
    have hreg : brane.map s (C v) ∈ region := mem_region h0 h1
    have hK := (isAdaptedChart s).contMDiffAt_lagrangianCoord hreg
    have ho : (Manifold.Orientation.ofModel 𝓘(ℝ, Fin 3 → ℝ) (realFrame 3).orientation).PreservesAt
        brane.orientation C v := by
      refine Manifold.Orientation.PreservesAt.of_comp_left (hch.preservesAt_map hm) ?_
        ((hch.contMDiffAt_lagrangianCoord hm).mdifferentiableAt (by simp))
        (hC.mdifferentiableAt (by simp))
      rw [show (fun m' i => (Φ (brane.map s m') i).re) ∘ C = id from
        funext fun w => (hch.lagrangianCoordInv_spec w).2]
      refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
      simp [fderiv_id, ContinuousLinearMap.det]
    have h2 := ((isAdaptedChart s).preservesAt_map hreg).comp ho (hK.mdifferentiableAt (by simp))
      (hC.mdifferentiableAt (by simp))
    have h3 := (Manifold.Orientation.preservesAt_ofModel_iff_det_pos (Module.finrank_fin_fun ℝ)
      (Module.finrank_fin_fun ℝ) (Pi.basisFun ℝ (Fin 3)) rfl (Pi.basisFun ℝ (Fin 3))).1 h2
    refine h3.trans_eq (congrArg _ (funext fun i => ?_))
    have h4 := realCoord.hasFDerivAt.comp v ((((contDiffAt_chart hreg).differentiableAt
      (by simp)).hasFDerivAt).comp v ((hG.contDiff.differentiable (by simp)) v).hasFDerivAt)
    rw [Pi.basisFun_apply]
    exact (DFunLike.congr_fun h4.hasMFDerivAt.mfderiv _).trans
      (congrArg realCoord (fderiv_chart_eq_self h0 h1 _))

section Line

variable {G : (Fin 3 → ℝ) → Fin 3 → ℂ} (hG : ContDiff ℝ ∞ G)
  (hline : ∀ v, ∃ ρ : ℝ, ρ ≠ 0 ∧ fderiv ℝ G v (Pi.single 2 1) = Pi.single 2 (ρ : ℂ))
include hG hline

/-- The first two coordinates do not change along the third axis. -/
theorem apply_line (v : Fin 3 → ℝ) (τ : ℝ) {k : Fin 3} (hk : k ≠ 2) :
    G (v + τ • Pi.single 2 1) k = G v k := by
  have h (τ : ℝ) : HasDerivAt (fun τ : ℝ => G (v + τ • Pi.single 2 1) k) 0 τ := by
    obtain ⟨ρ, -, hρ⟩ := hline (v + τ • Pi.single 2 1)
    have h1 := ((hG.differentiable (by simp)) (v + τ • Pi.single 2 1)).hasFDerivAt.comp_hasDerivAt τ
      (((hasDerivAt_id τ).smul_const (Pi.single 2 1 : Fin 3 → ℝ)).const_add v)
    rw [one_smul, hρ] at h1
    exact (hasDerivAt_pi.1 h1 k).congr_deriv (Pi.single_eq_of_ne hk _)
  have h2 := is_const_of_deriv_eq_zero (fun τ => (h τ).differentiableAt) (fun τ => (h τ).deriv) τ 0
  simpa using h2

/-- Nor do their derivatives. -/
theorem fderiv_line (v w : Fin 3 → ℝ) (τ : ℝ) {k : Fin 3} (hk : k ≠ 2) :
    fderiv ℝ G (v + τ • Pi.single 2 1) w k = fderiv ℝ G v w k := by
  have h (v) := hasFDerivAt_pi'.1 ((hG.differentiable (by simp)) v).hasFDerivAt k
  have h1 := (h (v + τ • Pi.single 2 1)).comp v ((hasFDerivAt_id (𝕜 := ℝ) v).add_const _)
  have h2 : (fun v => G v k) ∘ (fun v => id v + τ • Pi.single 2 1) = fun v => G v k :=
    funext fun v => apply_line hG hline v τ hk
  rw [h2] at h1
  exact DFunLike.congr_fun (h1.unique (h v)) w

/-- Along a line of the third axis the third coordinate has the direction given by the
orientation. -/
theorem sign_line (hpos : ∀ v, G v 0 = -Complex.I → G v 1 = Complex.I →
      0 < (Pi.basisFun ℝ (Fin 3)).det fun i => realCoord (fderiv ℝ G v (Pi.single i 1)))
    (h0 : G 0 0 = -Complex.I) (h1 : G 0 1 = Complex.I) {D : ℝ}
    (hD : (fderiv ℝ G 0 (Pi.single 0 1) 0).re * (fderiv ℝ G 0 (Pi.single 1 1) 1).re -
      (fderiv ℝ G 0 (Pi.single 0 1) 1).re * (fderiv ℝ G 0 (Pi.single 1 1) 0).re = D) (τ : ℝ) :
    SignType.sign (D * ((G (τ • Pi.single 2 1) 2).re - (G 0 2).re)) = SignType.sign τ := by
  let H (τ : ℝ) : ℝ := D * ((G (0 + τ • Pi.single 2 1) 2).re - (G 0 2).re)
  have hH (τ : ℝ) : ∃ q, 0 < q ∧ HasDerivAt H q τ := by
    obtain ⟨ρ, -, hρ⟩ := hline (0 + τ • Pi.single 2 1)
    have h2 := ((hG.differentiable (by simp)) (0 + τ • Pi.single 2 1)).hasFDerivAt.comp_hasDerivAt τ
      (((hasDerivAt_id τ).smul_const (Pi.single 2 1 : Fin 3 → ℝ)).const_add 0)
    rw [one_smul, hρ] at h2
    refine ⟨D * ρ, ?_, ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ
      ((hasDerivAt_pi.1 h2 2).congr_deriv (Pi.single_eq_same _ _))).sub_const _).const_mul D⟩
    have h3 := hpos (0 + τ • Pi.single 2 1) ((apply_line hG hline 0 τ (by decide)).trans h0)
      ((apply_line hG hline 0 τ (by decide)).trans h1)
    rw [Pi.basisFun_det_apply, Matrix.det_fin_three] at h3
    have hr (z : Fin 3 → ℂ) (k : Fin 3) : realCoord z k = (z k).re := rfl
    simp only [Matrix.of_apply, hρ, hr, fderiv_line hG hline 0 _ τ (show (0 : Fin 3) ≠ 2 by decide),
      fderiv_line hG hline 0 _ τ (show (1 : Fin 3) ≠ 2 by decide)] at h3
    rw [← hD]
    simpa [sub_mul] using h3
  have hm : StrictMono H := strictMono_of_deriv_pos fun τ => by
    obtain ⟨q, hq, h⟩ := hH τ
    rwa [h.deriv]
  have h2 : H 0 = 0 := by simp [H]
  have h3 : SignType.sign (H τ) = SignType.sign τ := by
    rcases lt_trichotomy τ 0 with h | rfl | h
    · rw [sign_neg h, sign_neg (h2 ▸ hm h)]
    · rw [h2]
    · rw [sign_pos h, sign_pos (h2 ▸ hm h)]
  simpa [H] using h3

end Line

/-- **The side of the smoothing**: in every chart in which the pair of discs with the parameter `t`
is a pair of branches, their parameter has the sign of `t`. -/
theorem sign_eq {t g s : ℝ} {U : Set (Fin 3 → ℂ)} {Φ : (Fin 3 → ℂ) → Fin 3 → ℂ}
    (hch : brane.IsAdaptedChart s U Φ)
    (hD : (branches t).IsModelPiece U Φ upperPlane (hyperbolicBranches g)) :
    SignType.sign g = SignType.sign t := by
  obtain ⟨ψ, hψ⟩ := NodalMap.isModelPiece_iff.1 hD
  obtain ⟨G, hG, hGΦ, hline, hpos⟩ := exists_inverse hch
  have hbd (b : Bool) (x : ℝ) := hasDerivAt_branch hψ hch.1 hch.2.2.1 b x
  have hL := ((isTransverse_disc isDisc_first s).union (isTransverse_disc (isDisc_second t) s)).1
  have hu (b : Bool) (x : ℝ) :
      (branches t).toFun (ψ b x) = G (realCoord (hyperbolicBranches g b x)) := by
    have hx := (ofReal_mem_upperPlane x).1
    rw [← hψ.eq_model b _ hx]
    exact (hGΦ _ (hψ.toFun_mem hx) (hL (hbd b x).1)).symm
  have key (b : Bool) (v w : Fin 3 → ℝ)
      (h : ∀ x : ℝ, realCoord (hyperbolicBranches g b x) = v + x • w) :
      G v = (branches t).toFun (ψ b ((0 : ℝ) : ℂ)) ∧ ∃ l : ℝ, 0 < l ∧
        fderiv ℝ G v w = l • (branches t).partialDeriv (ψ b ((0 : ℝ) : ℂ)) 1 := by
    obtain ⟨-, l, hl, hd⟩ := hbd b 0
    rw [show (fun x : ℝ => (branches t).toFun (ψ b x)) = fun x => G (v + x • w) from
      funext fun x => (hu b x).trans (congrArg G (h x))] at hd
    refine ⟨?_, l, hl, ?_⟩
    · rw [hu, h, zero_smul, add_zero]
    · have h1 := ((hG.differentiable (by simp)) (v + (0 : ℝ) • w)).hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v)
      rw [one_smul, zero_smul, add_zero] at h1
      exact h1.unique hd
  obtain ⟨h1, l, hl, h1'⟩ := key false 0 (Pi.single 0 1) fun x => by
    funext k
    fin_cases k <;> simp [realCoord, hyperbolicBranches]
  obtain ⟨h2, l', hl', h2'⟩ := key true (0 + -g • Pi.single 2 1) (Pi.single 1 (-1)) fun x => by
    funext k
    fin_cases k <;> simp [realCoord, hyperbolicBranches]
  have h20 := apply_line hG hline 0 (-g) (show (0 : Fin 3) ≠ 2 by decide)
  have h21 := apply_line hG hline 0 (-g) (show (1 : Fin 3) ≠ 2 by decide)
  have h3 {k : Fin 3} (hk : k ≠ 2) : fderiv ℝ G 0 (Pi.single 1 1) k =
      -(l' • (branches t).partialDeriv (ψ true ((0 : ℝ) : ℂ)) 1 k) := by
    rw [← Pi.smul_apply, ← h2', fderiv_line hG hline 0 _ (-g) hk, Pi.single_neg, map_neg,
      Pi.neg_apply, neg_neg]
  have hne : ψ false ((0 : ℝ) : ℂ) ≠ ψ true ((0 : ℝ) : ℂ) := fun h => by
    have := hψ.injOn (x₁ := (false, _)) (ofReal_mem_upperPlane 0).1 (x₂ := (true, _))
      (ofReal_mem_upperPlane 0).1 h
    simp at this
  have hb0 := (hbd false 0).1
  have hb1 := (hbd true 0).1
  rw [ModelWithCorners.boundary_disjointUnion] at hb0 hb1
  generalize ψ false ((0 : ℝ) : ℂ) = z at *
  generalize ψ true ((0 : ℝ) : ℂ) = y at *
  obtain ⟨hp1, hq1⟩ := partialDeriv_branches t pole_mem_boundary
  rw [I_mul_quarter_pole, mul_one] at hp1 hq1
  have hc : 0 < l * Disc.stretch pole * (l' * Disc.stretch pole) :=
    mul_pos (mul_pos hl (Disc.stretch_pos pole)) (mul_pos hl' (Disc.stretch_pos pole))
  have hfin {a : ℝ} (ha : a = -(l * Disc.stretch pole * (l' * Disc.stretch pole) * t))
      (h : SignType.sign a = SignType.sign (-g)) : SignType.sign g = SignType.sign t := by
    rw [ha, Left.sign_neg, Left.sign_neg, sign_mul, sign_pos hc, one_mul] at h
    exact (neg_injective h).symm
  rw [h1, h2] at h20 h21
  rw [zero_add] at h2
  rcases z with p | p <;> rcases y with q | q
  · exact absurd (congrArg Sum.inl (quarter_injective h20.symm)) hne
  · obtain rfl : p = pole := eq_pole_iff.1 h20.symm
    obtain rfl : q = pole := eq_pole_iff.1 (neg_injective (h21.trans (neg_neg _).symm))
    rw [hp1] at h1'
    rw [hq1] at h3
    refine hfin ?_ (sign_line hG hline hpos ((congrFun h1 0).trans quarter_pole) (congrFun h1 1) rfl
      (-g))
    rw [h3 (by decide), h3 (by decide), h1', h1, h2]
    simp
  · obtain rfl : q = pole := eq_pole_iff.1 h20
    obtain rfl : p = pole := eq_pole_iff.1 (neg_injective (h21.symm.trans (neg_neg _).symm))
    rw [hq1] at h1'
    rw [hp1] at h3
    refine hfin ?_ (sign_line hG hline hpos (congrFun h1 0) ((congrFun h1 1).trans h21.symm) rfl
      (-g))
    rw [h3 (by decide), h3 (by decide), h1', h1, h2]
    simp
  · exact absurd (congrArg Sum.inr (quarter_injective (neg_injective h21.symm))) hne

end SkeinsOnBranes.Hyperbolic
