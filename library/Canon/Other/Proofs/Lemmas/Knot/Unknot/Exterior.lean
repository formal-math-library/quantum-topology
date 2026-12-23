import Canon.Other.Proofs.Knot.ExteriorMeridian
import Canon.Other.Proofs.Lemmas.Knot.StandardTube
import Canon.Other.Proofs.Lemmas.Knot.Tube.Image
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Class
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Retraction
import Mathlib.Analysis.Convex.Contractible

/-!
# Paths in the exterior of a tube about the great circle

The angle about the great circle classifies paths in the exterior up to homotopy, and winds
once on the meridian, so every path between points of the boundary torus is homotopic into the
torus. In the exterior of any tube about an unknot some curve once along the boundary torus is
null-homotopic.
-/

noncomputable section

open Topology Set
open scoped unitInterval Real

namespace Canon

open SolidTorus

variable {τ : SolidTorus → SphereThree}

/-- The complement of a core equal to the great circle, as an open solid torus. -/
def coreComplHomeomorph (hK : tubeCore τ = standardCircle) : ↥(tubeCore τ)ᶜ ≃ₜ Circle × ℂ :=
  (Homeomorph.setCongr (congrArg compl hK)).trans standardCircleComplHomeomorph.symm

/-- The angle about the great circle, on the exterior. -/
def exteriorAngle (hK : tubeCore τ = standardCircle) : C(knotExterior τ, Circle) :=
  ⟨fun x => (coreComplHomeomorph hK (knotExteriorToCompl τ x)).1, by fun_prop⟩

/-- Two paths in the exterior whose angles have lifts with the same ends are homotopic. -/
theorem IsTube.homotopic_of_lifts (hτ : IsTube τ) (hK : tubeCore τ = standardCircle)
    {a b : knotExterior τ} (γ δ : Path a b) (L L' : C(I, ℝ))
    (hL : ∀ s, Circle.exp (L s) = exteriorAngle hK (γ s))
    (hL' : ∀ s, Circle.exp (L' s) = exteriorAngle hK (δ s)) (h0 : L 0 = L' 0) (h1 : L 1 = L' 1) :
    γ.Homotopic δ := by
  obtain ⟨r, hr⟩ := hτ.exists_retraction
  let Φ := coreComplHomeomorph hK
  let w : knotExterior τ → ℂ := fun x => (Φ (knotExteriorToCompl τ x)).2
  let H : I × I → knotExterior τ := fun p => r (Φ.symm
    (Circle.exp ((1 - (p.1 : ℝ)) * L p.2 + p.1 * L' p.2),
      (1 - (p.1 : ℝ)) • w (γ p.2) + (p.1 : ℝ) • w (δ p.2)))
  have hH : Continuous H := r.continuous.comp (Φ.symm.continuous.comp (by fun_prop))
  have hγ : ∀ s, r (Φ.symm (Circle.exp (L s), w (γ s))) = γ s := fun s => by
    rw [hL s]
    show r (Φ.symm (Φ (knotExteriorToCompl τ (γ s)))) = γ s
    rw [Φ.symm_apply_apply, hr]
  have hδ : ∀ s, r (Φ.symm (Circle.exp (L' s), w (δ s))) = δ s := fun s => by
    rw [hL' s]
    show r (Φ.symm (Φ (knotExteriorToCompl τ (δ s)))) = δ s
    rw [Φ.symm_apply_apply, hr]
  refine ⟨{ toFun := H
            continuous_toFun := hH
            map_zero_left := fun s => by simpa [H] using hγ s
            map_one_left := fun s => by simpa [H] using hδ s
            prop' := fun u s hs => ?_ }⟩
  have hsu : (1 - (u : ℝ)) * L s + u * L' s = L s ∧
      (1 - (u : ℝ)) • w (γ s) + (u : ℝ) • w (δ s) = w (γ s) := by
    rcases hs with rfl | rfl
    · rw [← h0, γ.source, δ.source]
      exact ⟨by ring, by rw [← add_smul, sub_add_cancel, one_smul]⟩
    · rw [← h1, γ.target, δ.target]
      exact ⟨by ring, by rw [← add_smul, sub_add_cancel, one_smul]⟩
  show H (u, s) = γ s
  simp only [H, hsu.1, hsu.2]
  exact hγ s

/-- A map into the exterior whose angle has a lift is null-homotopic. -/
theorem IsTube.nullhomotopic_of_lift {Z : Type*} [TopologicalSpace Z] (hτ : IsTube τ)
    (hK : tubeCore τ = standardCircle) (g : C(Z, knotExterior τ)) (L : C(Z, ℝ))
    (hL : ∀ z, Circle.exp (L z) = exteriorAngle hK (g z)) : g.Nullhomotopic := by
  obtain ⟨r, hr⟩ := hτ.exists_retraction
  let Φ := coreComplHomeomorph hK
  let w : knotExterior τ → ℂ := fun x => (Φ (knotExteriorToCompl τ x)).2
  refine ⟨r (Φ.symm (1, 0)), ⟨{
    toFun := fun p => r (Φ.symm (Circle.exp ((1 - (p.1 : ℝ)) * L p.2),
      (1 - (p.1 : ℝ)) • w (g p.2)))
    continuous_toFun := r.continuous.comp (Φ.symm.continuous.comp (by fun_prop))
    map_zero_left := fun z => ?_
    map_one_left := fun z => by simp }⟩⟩
  simp only [Set.Icc.coe_zero, sub_zero, one_mul, one_smul, hL]
  show r (Φ.symm (Φ (knotExteriorToCompl τ (g z)))) = g z
  rw [Φ.symm_apply_apply, hr]

/-- Along the boundary torus the angle about the great circle has a lift that grows by a multiple
of `2π` along the longitude and by `± 2π` along the meridian. -/
theorem IsTube.exists_torus_periods (hτ : IsTube τ) (hK : tubeCore τ = standardCircle) :
    ∃ (G : C(ℝ × ℝ, ℝ)) (k d : ℤ), d * d = 1 ∧
      (∀ p : ℝ × ℝ, Circle.exp (G p) = exteriorAngle hK
        (hτ.isTubeFamily.boundaryTorus () (Circle.exp p.1, Circle.exp p.2))) ∧
      (∀ u t, G (u + 2 * π, t) = G (u, t) + k * (2 * π)) ∧
      ∀ u t, G (u, t + 2 * π) = G (u, t) + d * (2 * π) := by
  obtain ⟨f, hf, hfτ⟩ := id hτ
  let Φ := coreComplHomeomorph hK
  -- the angle on the whole punctured neighbourhood, in polar coordinates
  have hmem : ∀ q : ℝ × ℝ × ℝ,
      f (Circle.exp q.1, (Real.exp q.2.1 : ℂ) * Circle.exp q.2.2) ∈ (tubeCore τ)ᶜ := by
    rintro q ⟨z, hz⟩
    have := congrArg Prod.snd (hf.injective ((hfτ _).symm.trans hz))
    simp [core] at this
  let F : C(ℝ × ℝ × ℝ, Circle) :=
    ⟨fun q => (Φ ⟨f (Circle.exp q.1, (Real.exp q.2.1 : ℂ) * Circle.exp q.2.2), hmem q⟩).1,
      continuous_fst.comp (Φ.continuous.comp ((hf.continuous.comp (by fun_prop)).subtype_mk _))⟩
  obtain ⟨G₃, ⟨-, hG₃⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts F (0, 0, 0)
    (Complex.arg (F (0, 0, 0))) (Circle.exp_arg _)
  have hG : ∀ q, Circle.exp (G₃ q) = F q := congr_fun hG₃
  -- periods are constant
  have hper : ∀ v : ℝ × ℝ × ℝ, (∀ q, F (q + v) = F q) → ∃ k : ℤ, ∀ q,
      G₃ (q + v) = G₃ q + k * (2 * π) := fun v hv => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 ((hG (0 + v)).trans ((hv 0).trans (hG 0).symm))
    refine ⟨k, fun q => ?_⟩
    have := congr_fun (Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun q => G₃ (q + v))
      (g₂ := fun q => G₃ q + k * (2 * π)) (by fun_prop) (by fun_prop) (funext fun q => by
        simp only [Function.comp_apply, hG, hv]
        rw [Circle.exp_add, hG, Circle.exp_int_mul_two_pi, mul_one]) 0 hk) q
    exact this
  obtain ⟨k, hk⟩ := hper (2 * π, 0, 0) fun q => by
    refine congrArg (fun x => (Φ x).1) (Subtype.ext ?_)
    simp [Circle.exp_add]
  obtain ⟨d, hd⟩ := hper (0, 0, 2 * π) fun q => by
    refine congrArg (fun x => (Φ x).1) (Subtype.ext ?_)
    simp [Circle.exp_add]
  -- a small circle linking the great circle once
  obtain ⟨c, hc⟩ : ∃ c : Circle, standardTubeMap (c, 0) = τ (core 1) := by
    have : τ (core 1) ∈ tubeCore standardTube := by
      rw [tubeCore_standardTube, ← hK]; exact ⟨1, rfl⟩
    obtain ⟨c, hc⟩ := this
    exact ⟨c, hc⟩
  have hV : IsOpen (f '' {p | 0 < (p.1 : ℂ).re}) :=
    hf.isOpenMap _ (isOpen_lt continuous_const (by fun_prop))
  have hev : ∀ᶠ ε : ℝ in 𝓝 0, ∀ z ∈ (univ : Set Circle),
      standardTubeMap (c, (ε : ℂ) * z) ∈ f '' {p | 0 < (p.1 : ℂ).re} := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun z _ => ?_
    have hcont : Continuous fun q : ℝ × Circle => standardTubeMap (c, (q.1 : ℂ) * q.2) :=
      continuous_standardTubeMap.comp (by fun_prop)
    refine hcont.continuousAt.preimage_mem_nhds (hV.mem_nhds ?_)
    refine ⟨((1 : Circle), 0), by simp, ?_⟩
    show f (1, 0) = standardTubeMap (c, ((0 : ℝ) : ℂ) * z)
    rw [Complex.ofReal_zero, zero_mul, hc, hfτ]
    rfl
  obtain ⟨ε, hεV', hε⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hεV : ∀ z : Circle, standardTubeMap (c, (ε : ℂ) * z) ∈ f '' {p | 0 < (p.1 : ℂ).re} :=
    fun z => hεV' z (mem_univ z)
  have hpi : ∀ z : Circle, standardTubeMap (c, (ε : ℂ) * z) =
      (standardCircleComplHomeomorph (z, ((ε⁻¹ : ℝ) : ℂ) * c) : SphereThree) := fun z => by
    have hε' : (0 : ℝ) < ε := hε
    have h1 : Complex.normSq ((ε : ℂ) * z) = ε ^ 2 := by
      rw [map_mul, Complex.normSq_ofReal, Circle.normSq_coe, mul_one, sq]
    have h2 : Complex.normSq (((ε⁻¹ : ℝ) : ℂ) * c) = ε⁻¹ ^ 2 := by
      rw [map_mul, Complex.normSq_ofReal, Circle.normSq_coe, mul_one, sq]
    have h3 : Real.sqrt (1 + ε⁻¹ ^ 2) = Real.sqrt (1 + ε ^ 2) / ε := by
      rw [show 1 + ε⁻¹ ^ 2 = (1 + ε ^ 2) / ε ^ 2 by field_simp; ring,
        Real.sqrt_div (by positivity), Real.sqrt_sq hε'.le]
    have h4 : Real.sqrt (1 + ε ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    show _ = planeSwap (standardTubeMap (z, ((ε⁻¹ : ℝ) : ℂ) * c))
    refine Subtype.ext ?_
    ext i
    fin_cases i <;> simp only [planeSwap, standardTubeMap, SphereThree.mk', h1, h2, h3,
      Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, PiLp.toLp_apply] <;> simp <;> field_simp
  let sf : C(ℝ, range f) := ⟨fun s => ⟨standardTubeMap (c, (ε : ℂ) * Circle.exp s),
    let ⟨p, _, hp⟩ := hεV (Circle.exp s); ⟨p, hp⟩⟩,
    (continuous_standardTubeMap.comp (by fun_prop)).subtype_mk _⟩
  let p : C(ℝ, Circle × ℂ) := ⟨fun s => hf.isEmbedding.toHomeomorph.symm (sf s), by fun_prop⟩
  have hp : ∀ s, f (p s) = standardTubeMap (c, (ε : ℂ) * Circle.exp s) := fun s =>
    congrArg Subtype.val (hf.isEmbedding.toHomeomorph.apply_symm_apply (sf s))
  have hp1 : ∀ s, 0 < ((p s).1 : ℂ).re := fun s => by
    obtain ⟨q, hq, hqe⟩ := hεV (Circle.exp s)
    rwa [← hf.injective (hqe.trans (hp s).symm)]
  have hp2 : ∀ s, (p s).2 ≠ 0 := fun s h => by
    have hin : standardTubeMap (c, (ε : ℂ) * Circle.exp s) ∈ tubeCore τ := by
      refine ⟨(p s).1, ?_⟩
      show τ (core _) = _
      rw [hfτ, ← hp]
      exact congrArg f (Prod.ext rfl h.symm)
    rw [hpi, hK] at hin
    exact (standardCircleComplHomeomorph _).2 hin
  obtain ⟨T, ⟨-, hT⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun s => Circle.exp (p s).2.arg, continuous_induced_rng.2 (by
      refine ((p.continuous.snd.div (Complex.continuous_ofReal.comp p.continuous.snd.norm)
        fun s => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hp2 s)))).congr fun s => ?_
      show (p s).2 / (‖(p s).2‖ : ℂ) = (Circle.exp (p s).2.arg : ℂ)
      rw [div_eq_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hp2 s))), Circle.coe_exp,
        mul_comm, Complex.norm_mul_exp_arg_mul_I])⟩ : C(ℝ, Circle)) 0 ((p 0).2.arg) rfl
  let lift : ℝ → ℝ × ℝ × ℝ := fun s => (Complex.arg (p s).1, Real.log ‖(p s).2‖, T s)
  have hlc : Continuous lift := by
    refine (continuous_iff_continuousAt.2 fun s => ?_).prodMk
      ((p.continuous.snd.norm.log fun s => norm_ne_zero_iff.2 (hp2 s)).prodMk T.continuous)
    exact ContinuousAt.comp (f := fun s => ((p s).1 : ℂ))
      (Complex.continuousAt_arg (Or.inl (hp1 s)))
      (continuous_subtype_val.comp p.continuous.fst).continuousAt
  have hFl : ∀ s, F (lift s) = Circle.exp s := fun s => by
    have e : f (Circle.exp (lift s).1, (Real.exp (lift s).2.1 : ℂ) * Circle.exp (lift s).2.2) =
        f (p s) := by
      refine congrArg f (Prod.ext (Circle.exp_arg _) ?_)
      show (Real.exp (Real.log ‖(p s).2‖) : ℂ) * (Circle.exp (T s) : ℂ) = _
      rw [Real.exp_log (norm_pos_iff.2 (hp2 s)), show Circle.exp (T s) = _ from congr_fun hT s]
      exact Complex.norm_mul_exp_arg_mul_I _
    show (Φ _).1 = _
    have hx : (⟨_, hmem (lift s)⟩ : ↥(tubeCore τ)ᶜ) =
        Φ.symm (Circle.exp s, ((ε⁻¹ : ℝ) : ℂ) * c) :=
      Subtype.ext ((e.trans (hp s)).trans (hpi _))
    rw [hx, Φ.apply_symm_apply]
  have hper' : ∀ s, p (s + 2 * π) = p s := fun s => hf.injective (by
    rw [hp, hp, Circle.exp_add, Circle.exp_two_pi, mul_one])
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
    ((congr_fun hT (0 + 2 * π)).trans ((congrArg (fun q : Circle × ℂ => Circle.exp q.2.arg)
      (hper' 0)).trans (congr_fun hT 0).symm))
  have hline := congr_fun (Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun s => G₃ (lift s))
    (g₂ := fun s => s + G₃ (lift 0)) (by fun_prop) (by fun_prop) (funext fun s => by
      simp only [Function.comp_apply, hG, hFl, Circle.exp_add]
      simp) 0 (by simp)) (2 * π)
  have hmul : ∀ (j : ℤ) (q : ℝ × ℝ × ℝ), G₃ (q.1, q.2.1, q.2.2 + j * (2 * π)) =
      G₃ q + j * (d * (2 * π)) := fun j q => by
    have hP : Function.Periodic (fun t => G₃ (q.1, q.2.1, t) - d * t) (2 * π) := fun t => by
      have := hd (q.1, q.2.1, t)
      simp only [Prod.mk_add_mk, add_zero] at this
      simp only [this]
      ring
    have := hP.int_mul j q.2.2
    simp only [Prod.mk.eta] at this
    linarith
  have hdm : d * m = 1 := by
    have e : lift (2 * π) = ((lift 0).1, (lift 0).2.1, (lift 0).2.2 + m * (2 * π)) := by
      have := hper' 0
      rw [zero_add] at this hm
      simp only [lift, this, hm]
    simp only [e, hmul] at hline
    have : ((d * m : ℤ) : ℝ) * (2 * π) = 1 * (2 * π) := by push_cast; linarith
    exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' this
  refine ⟨⟨fun q => G₃ (q.1, 0, q.2), by fun_prop⟩, k, d, ?_, fun q => ?_, fun u t => ?_,
    fun u t => ?_⟩
  · rcases Int.eq_one_or_neg_one_of_mul_eq_one hdm with rfl | rfl <;> norm_num
  · show Circle.exp (G₃ (q.1, 0, q.2)) = _
    rw [hG]
    refine congrArg (fun x => (Φ x).1) (Subtype.ext ?_)
    simp [knotExteriorToCompl, IsTubeFamily.boundaryTorus, hfτ, boundaryMap]
  · simpa using hk (u, 0, t)
  · simpa using hd (u, 0, t)

/-- Along the boundary torus of a Seifert-framed tube the angle about the great circle has a lift
that is periodic in the longitude and grows by `± 2π` along the meridian. -/
theorem IsTube.exists_torus_lift (hτ : IsTube τ) (hn : IsSeifertFramed τ)
    (hK : tubeCore τ = standardCircle) :
    ∃ (G : C(ℝ × ℝ, ℝ)) (d : ℤ), d * d = 1 ∧
      (∀ p : ℝ × ℝ, Circle.exp (G p) = exteriorAngle hK
        (hτ.isTubeFamily.boundaryTorus () (Circle.exp p.1, Circle.exp p.2))) ∧
      (∀ u t, G (u + 2 * π, t) = G (u, t)) ∧ ∀ u t, G (u, t + 2 * π) = G (u, t) + d * (2 * π) := by
  obtain ⟨G, k, d, hd, hG, hk, hper⟩ := hτ.exists_torus_periods hK
  -- the longitude is null-homologous, so the first period vanishes
  obtain ⟨h', hn'⟩ := hn
  obtain ⟨l, hl⟩ := exists_lift_of_isNullHomologousCurve hn'
    ⟨fun x => (coreComplHomeomorph hK x).1,
      continuous_fst.comp (coreComplHomeomorph hK).continuous⟩
  have hF : ∀ u : ℝ, Circle.exp (G (u, 0)) =
      (coreComplHomeomorph hK (h'.longitudeLoop (Circle.exp u))).1 := fun u => by
    rw [hG]
    refine congrArg (fun x => (coreComplHomeomorph hK x).1) (Subtype.ext ?_)
    simp [knotExteriorToCompl, IsTubeFamily.boundaryTorus, IsTube.longitudeLoop,
      IsTube.torusToCompl]
  have e := congr_fun (Circle.isCoveringMap_exp.eq_of_comp_eq
    (g₁ := fun u : ℝ => G (u, 0) - G (0, 0) + l 1) (g₂ := fun u => l (Circle.exp u))
    (by fun_prop) (by fun_prop) (funext fun u => by
      simp only [Function.comp_apply, hl]
      rw [Circle.exp_add, Circle.exp_sub, hF, hF, hl, Circle.exp_zero]
      exact div_mul_cancel _ _) 0 (by simp)) (2 * π)
  simp only [Circle.exp_two_pi] at e
  have h0 := hk 0 0
  rw [zero_add] at h0
  have h2 : (k : ℝ) * (2 * π) = 0 := by linarith
  exact ⟨G, d, hd, hG, fun u t => by rw [hk, h2, add_zero], hper⟩

/-- In the exterior of a tube about an unknot a curve once along the boundary torus is
null-homotopic. -/
theorem IsTube.exists_nullhomotopic_torusCurve (hτ : IsTube τ)
    (hu : IsUnknotInSphere (tubeCore τ)) :
    ∃ m : ℤ, (hτ.exteriorTorusMap.comp (torusCurve m 1)).Nullhomotopic := by
  obtain ⟨h, -, hh⟩ := hu
  have hK : tubeCore (h.symm ∘ τ) = standardCircle := by
    rw [tubeCore_homeomorph_comp, ← hh, ← image_comp, h.symm_comp_self, image_id]
  have hτ' := hτ.homeomorph_comp h.symm
  obtain ⟨G, k, d, hd, hG, hk, hper⟩ := hτ'.exists_torus_periods hK
  refine ⟨-k * d, ?_⟩
  have hd' : (d : ℝ) * d = 1 := by exact_mod_cast hd
  have hadd : ∀ (j : ℤ) u t, G (u, t + j * (2 * π)) = G (u, t) + j * (d * (2 * π)) :=
    fun j u t => by
      have hP : Function.Periodic (fun t => G (u, t) - d * t) (2 * π) := fun t => by
        simp only [hper]
        ring
      have := hP.int_mul j t
      linarith
  let L₀ : C(ℝ, ℝ) := ⟨fun u => G (u, ((-k * d : ℤ) : ℝ) * u), by fun_prop⟩
  have hper₀ : ∀ j : ℤ, ∀ u, L₀ (u + j * (2 * π)) = L₀ u := fun j u => by
    have hP : Function.Periodic L₀ (2 * π) := fun u => by
      show G (u + 2 * π, _) = G (u, _)
      rw [hk, mul_add, hadd]
      push_cast
      linear_combination (-(k : ℝ) * (2 * π)) * hd'
    exact hP.int_mul j u
  have hq : IsQuotientMap Circle.exp :=
    Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective
  have hfac : Function.FactorsThrough L₀ Circle.exp := fun u v huv => by
    obtain ⟨j, rfl⟩ := Circle.exp_eq_exp.1 huv
    exact hper₀ j v
  let e := knotExteriorHomeomorph h.symm τ
  have hnull : ((e : C(knotExterior τ, knotExterior (h.symm ∘ τ))).comp
      (hτ.exteriorTorusMap.comp (torusCurve (-k * d) 1))).Nullhomotopic := by
    refine hτ'.nullhomotopic_of_lift hK _ (hq.lift L₀ hfac) fun z => ?_
    obtain ⟨u, rfl⟩ := Circle.exp_surjective z
    rw [show hq.lift L₀ hfac (Circle.exp u) = L₀ u from DFunLike.congr_fun (hq.lift_comp L₀ hfac) u]
    refine (hG _).trans (congrArg (exteriorAngle hK) (Subtype.ext ?_))
    simp [e, knotExteriorHomeomorph, IsTube.exteriorTorusMap, IsTubeFamily.boundaryTorus,
      torusCurve, ← Circle.exp_zsmul]
    rfl
  convert hnull.comp_right (e.symm : C(knotExterior (h.symm ∘ τ), knotExterior τ)) using 1
  ext z
  simp

/-- A path of the exterior between points of the boundary torus is homotopic to one in the
torus. -/
theorem IsTube.exists_homotopic_in_torus (hτ : IsTube τ) (hn : IsSeifertFramed τ)
    (hK : tubeCore τ = standardCircle) {a b : knotExterior τ}
    (ha : a ∈ range (hτ.isTubeFamily.boundaryTorus ()))
    (hb : b ∈ range (hτ.isTubeFamily.boundaryTorus ())) (γ : Path a b) :
    ∃ δ : Path a b, (∀ s, δ s ∈ range (hτ.isTubeFamily.boundaryTorus ())) ∧ γ.Homotopic δ := by
  obtain ⟨G, d, hd, hG, -, hper⟩ := hτ.exists_torus_lift hn hK
  obtain ⟨⟨x, y⟩, rfl⟩ := ha
  obtain ⟨⟨x', y'⟩, rfl⟩ := hb
  obtain ⟨u₀, rfl⟩ := Circle.exp_surjective x
  obtain ⟨t₀, rfl⟩ := Circle.exp_surjective y
  obtain ⟨u₁, rfl⟩ := Circle.exp_surjective x'
  obtain ⟨t₁, rfl⟩ := Circle.exp_surjective y'
  let g : C(I, Circle) := (exteriorAngle hK).comp γ.toContinuousMap
  have hg0 : g 0 = Circle.exp (G (u₀, t₀)) := by simp [g, hG]
  let L := Circle.isCoveringMap_exp.liftPath g (G (u₀, t₀)) hg0
  have hL : ∀ s, Circle.exp (L s) = exteriorAngle hK (γ s) :=
    congr_fun (Circle.isCoveringMap_exp.liftPath_lifts g _ hg0)
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 ((hL 1).trans (by rw [γ.target, hG (u₁, t₁)] :
    _ = Circle.exp (G (u₁, t₁))))
  have hn' : ∀ j : ℤ, G (u₁, t₁ + j * (2 * π)) = G (u₁, t₁) + j * (d * (2 * π)) := fun j => by
    have hP : Function.Periodic (fun t => G (u₁, t) - d * t) (2 * π) := fun t => by
      simp only [hper]
      ring
    have := hP.int_mul j t₁
    linarith
  let line : I → ℝ × ℝ := fun s =>
    ((1 - (s : ℝ)) * u₀ + s * u₁, (1 - (s : ℝ)) * t₀ + s * (t₁ + ((d * k : ℤ) : ℝ) * (2 * π)))
  let δ : Path (hτ.isTubeFamily.boundaryTorus () (Circle.exp u₀, Circle.exp t₀))
      (hτ.isTubeFamily.boundaryTorus () (Circle.exp u₁, Circle.exp t₁)) :=
    { toFun := fun s =>
        hτ.isTubeFamily.boundaryTorus () (Circle.exp (line s).1, Circle.exp (line s).2)
      continuous_toFun := ((hτ.isEmbedding.continuous.comp continuous_boundaryMap).subtype_mk
        fun t => hτ.isTubeFamily.boundary_mem () t).comp (by fun_prop)
      source' := by simp [line]
      target' := by
        have h1 : Circle.exp (((d * k : ℤ) : ℝ) * (2 * π)) = 1 := Circle.exp_int_mul_two_pi _
        simp [line, Circle.exp_add, -Int.cast_mul, h1] }
  refine ⟨δ, fun s => mem_range_self _, hτ.homotopic_of_lifts hK γ δ L
    ⟨fun s => G (line s), by fun_prop⟩ hL (fun s => hG (line s)) ?_ ?_⟩
  · simpa [line] using Circle.isCoveringMap_exp.liftPath_zero g _ hg0
  · show L 1 = G (line 1)
    have hd' : (d : ℝ) * d = 1 := by exact_mod_cast hd
    simp only [line, Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul, hn', hk]
    push_cast
    linear_combination (-(k : ℝ) * (2 * π)) * hd'

end Canon

end
