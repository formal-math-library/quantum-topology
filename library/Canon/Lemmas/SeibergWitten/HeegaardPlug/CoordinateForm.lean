/-
Derivatives of one-forms in coordinates along the lines of an exact field.
-/
import Canon.Lemmas.Manifold.DifferentialForm.PullbackAt
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LinePlane
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RelativeForm
import Canon.Lemmas.SeibergWitten.MovingPath.CurrentExtension
import Canon.Lemmas.SeibergWitten.MovingPath.PositiveForm

/-!
# One-forms in the coordinates of the lines

A moving one-form on a three-manifold is given in coordinates along the lines of an exact field. We
compute its derivative on the product with the time. If the derivative is positive on complex lines
in these coordinates, then it is positive for the field on the manifold.

## Main results

* `SeibergWitten.HeegaardPlug.apply_ofOneForm`: the derivative.
* `SeibergWitten.HeegaardPlug.IsPositiveForm.isPositiveAt`: positivity.
-/

open Complex Filter Manifold Topology
open FurtherProofs.MonopoleKnot SeibergWitten.MovingPath SeibergWitten.VortexSurface
open scoped ComplexConjugate ContDiff Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {N : ExactField o} {n : ℂ × ℝ → M}
  {p : ℂ × ℝ}

/-- The value of a one-form, from the components. -/
private theorem formField_dotProduct_coord (γ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (x : M) (u : TangentSpace (𝓡 3) x) :
    formField N.frame γ x ⬝ᵥ N.coord x u = γ x fun _ => u :=
  (oneForm_sum_smul (E := EuclideanSpace ℝ (Fin 3)) (γ x) (fun k => N.frame k x) _).symm.trans
    (congrArg (fun u => γ x fun _ => u) (N.vector_coord x u))

/-- The derivative of a one-form on the manifold, in coordinates. -/
private theorem extDeriv_apply_mfderiv {γ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hγ : IsSmoothForm (𝓡 3) γ) (hn : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ n p)
    {G : ℂ × ℝ → ℂ × ℝ →L[ℝ] ℝ} (hG : DifferentiableAt ℝ G p)
    (h : ∀ᶠ q in 𝓝 p, ∀ u : ℂ × ℝ,
      γ (n q) (fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n q u) = G q u) (u v : ℂ × ℝ) :
    extDeriv (𝓡 3) γ (n p)
      ![mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p u, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p v] =
        fderiv ℝ G p u v - fderiv ℝ G p v u := by
  let J : (ℂ × ℝ →L[ℝ] ℝ) ≃ₗᵢ[ℝ] (ℂ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.ofSubsingletonLIE 0
  let η (q : ℂ × ℝ) : (ℂ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ := J (G q)
  have h1 := extDeriv_pullback_apply_of_contMDiffAt hn (hγ.differentiableWithinAt (n p))
  have h2 : extDeriv 𝓘(ℝ, ℂ × ℝ) (pullback 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n γ) p =
      extDeriv 𝓘(ℝ, ℂ × ℝ) (M := ℂ × ℝ) η p := by
    refine extDeriv_congr_of_eventuallyEq (h.mono fun q hq => ?_)
    refine ContinuousAlternatingMap.ext_fin_one (E := ℂ × ℝ) fun v => ?_
    have h4 : (fun i : Fin 1 => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n q ((![v] : Fin 1 → ℂ × ℝ) i)) =
        fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n q v :=
      funext fun i => by rw [Subsingleton.elim i 0]; rfl
    change γ (n q) (fun i : Fin 1 => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n q ((![v] : Fin 1 → ℂ × ℝ) i)) =
      G q v
    rw [h4]
    exact hq v
  have h3 : DifferentiableAt ℝ η p := J.differentiableAt.comp p hG
  have h4 (u v : ℂ × ℝ) : fderiv ℝ (fun q => η q ![v]) p u = fderiv ℝ G p u v := by
    have h6 : HasFDerivAt (fun q => G q v) _ p :=
      hG.hasFDerivAt.clm_apply (hasFDerivAt_const v p)
    rw [show (fun q => η q ![v]) = fun q => G q v from rfl, h6.fderiv]
    simp
  have h5 := extDeriv_oneForm_apply h3 u v
  rw [h4, h4] at h5
  refine Eq.trans ?_ h5
  rw [← h2, h1]
  exact congrArg (extDeriv (𝓡 3) γ (n p)) (funext fun i => by fin_cases i <;> rfl)

variable {s : ℝ} {φ : ℝ → M → ℝ} {α : ℝ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {f : ℝ × ℂ × ℝ → (ℝ × ℝ) × ℝ} (hφ : IsSmoothFunctionFamily φ)
  (hα : IsSmoothFunctionFamily fun s => formField N.frame (α s))
  (hf : DifferentiableAt ℝ f (s, p)) (h : ∀ᶠ q in 𝓝 (s, p), φ q.1 (n q.2) = (f q).2 ∧
    ∀ u : ℂ × ℝ, α q.1 (n q.2) (fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n q.2 u) =
      ((f q).1.1 - q.2.1.im) * u.1.re + (f q).1.2 * u.2)

include hφ hα hf h

/-- The derivative of a one-form in coordinates. -/
theorem apply_ofOneForm (hn : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ n p) (u v : ℝ × ℂ × ℝ) :
    let D (u : ℝ × ℂ × ℝ) : ℝ × EuclideanSpace ℝ (Fin 3) :=
      (u.1, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p u.2)
    (PathForm.ofOneForm N.frame φ α).apply N.isFrame (s, n p) (D u) (D v) =
      timeFormDeriv f (s, p) u v := by
  intro D
  set f' := fderiv ℝ f (s, p)
  have hd : HasFDerivAt f f' (s, p) := hf.hasFDerivAt
  have hs : Tendsto (fun q => (s, q)) (𝓝 p) (𝓝 (s, p)) := by
    exact (Continuous.prodMk_right s).tendsto p
  have hp : Tendsto (fun s => (s, p)) (𝓝 s) (𝓝 (s, p)) := by
    exact (Continuous.prodMk_left p).tendsto s
  have hd1 : HasDerivAt (fun s => f (s, p)) (f' (1, 0)) s :=
    hd.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s p))
  have hd2 : HasFDerivAt (fun q => f (s, q)) (f'.comp (.inr ℝ ℝ (ℂ × ℝ))) p :=
    HasFDerivAt.comp p hd ((hasFDerivAt_const s p).prodMk (hasFDerivAt_id p))
  let a : (ℝ × ℝ) × ℝ →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.fst ℝ (ℝ × ℝ) ℝ)
  let b : (ℝ × ℝ) × ℝ →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.fst ℝ (ℝ × ℝ) ℝ)
  have h1 (v : ℂ × ℝ) : (fun k => deriv (fun s => formField N.frame (α s) (n p) k) s) ⬝ᵥ
      N.coord (n p) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p v) =
        (f' (1, 0)).1.1 * v.1.re + (f' (1, 0)).1.2 * v.2 := by
    set c := N.coord (n p) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p v)
    have h1 : HasDerivAt (fun s => formField N.frame (α s) (n p) ⬝ᵥ c)
        ((fun k => deriv (fun s => formField N.frame (α s) (n p) k) s) ⬝ᵥ c) s :=
      HasDerivAt.fun_sum fun k _ => (differentiableAt_pi.1 (hα.differentiableAt (n p) s)
        k).hasDerivAt.mul_const (c k)
    have h2 : HasDerivAt (fun s => (a (f (s, p)) - p.1.im) * v.1.re + b (f (s, p)) * v.2)
        (a (f' (1, 0)) * v.1.re + b (f' (1, 0)) * v.2) s :=
      (((a.hasFDerivAt.comp_hasDerivAt s hd1).sub_const _).mul_const _).add
        ((b.hasFDerivAt.comp_hasDerivAt s hd1).mul_const _)
    refine h1.unique (h2.congr_of_eventuallyEq ((hp.eventually h).mono fun s' hs' => ?_))
    exact (formField_dotProduct_coord _ _ _).trans (hs'.2 v)
  have h2 (v : ℂ × ℝ) : (fun k => frameDeriv N.frame k (φ s) (n p)) ⬝ᵥ
      N.coord (n p) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p v) = (f' (0, v)).2 := by
    let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (φ s) (n p)
    have h1 : (fun k => frameDeriv N.frame k (φ s) (n p)) ⬝ᵥ
        N.coord (n p) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p v) =
          A (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p v) := by
      refine Eq.trans ?_ (congrArg A (N.vector_coord (n p) _))
      refine Eq.trans ?_ (map_sum A _ _).symm
      exact Finset.sum_congr rfl fun k _ => (mul_comm _ _).trans (map_smul A _ _).symm
    let B : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p
    have h2 : HasFDerivAt (fun q => φ s (n q)) (A.comp B) p :=
      (((hφ.contMDiff s).mdifferentiableAt (x := n p) (by simp)).hasMFDerivAt.comp p
        (hn.mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt
    have h3 := ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).hasFDerivAt.comp p hd2).congr_of_eventuallyEq
      ((hs.eventually h).mono fun q hq => hq.1)
    exact h1.trans (congrArg (fun A : ℂ × ℝ →L[ℝ] ℝ => A v) (h2.unique h3))
  have h3 (u v : ℂ × ℝ) : VortexSurface.curlField N.frame (α s) (n p) ⬝ᵥ
      (N.coord (n p) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p u) ⨯₃
        N.coord (n p) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p v)) =
      (conj u.1 * v.1).im + ((f' (0, u)).1.1 * v.1.re - (f' (0, v)).1.1 * u.1.re) +
        ((f' (0, u)).1.2 * v.2 - (f' (0, v)).1.2 * u.2) := by
    let r : ℂ × ℝ →L[ℝ] ℝ := reCLM.comp (.fst ℝ ℂ ℝ)
    let i : ℂ × ℝ →L[ℝ] ℝ := imCLM.comp (.fst ℝ ℂ ℝ)
    let G (q : ℂ × ℝ) : ℂ × ℝ →L[ℝ] ℝ := (a (f (s, q)) - i q) • r +
      b (f (s, q)) • ContinuousLinearMap.snd ℝ ℂ ℝ
    have h1 : HasFDerivAt G _ p := (((a.hasFDerivAt.comp p hd2).sub i.hasFDerivAt).smul_const r).add
      ((b.hasFDerivAt.comp p hd2).smul_const (ContinuousLinearMap.snd ℝ ℂ ℝ))
    have h2 := extDeriv_apply_mfderiv (isSmoothForm_of_formField N.isFrame (hα.contMDiff s)) hn
      h1.differentiableAt ((hs.eventually h).mono fun q hq => hq.2) u v
    rw [h1.fderiv] at h2
    have h3 : VortexSurface.curlField N.frame (α s) (n p) ⬝ᵥ
        (N.coord (n p) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p u) ⨯₃
          N.coord (n p) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p v)) = extDeriv (𝓡 3) (α s) (n p)
            ![mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p u, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p v] :=
      (twoForm_sum_smul (E := EuclideanSpace ℝ (Fin 3)) (extDeriv (𝓡 3) (α s) (n p))
        (fun k => N.frame k (n p)) _ _).symm.trans (congrArg₂ (fun u v => extDeriv (𝓡 3) (α s) (n p)
          ![u, v]) (N.vector_coord (n p) _) (N.vector_coord (n p) _))
    refine (h3.trans h2).trans ?_
    simp [a, b, r, i]
    ring
  have h4 (v : ℂ × ℝ) : (PathForm.ofOneForm N.frame φ α).1 s (n p) ⬝ᵥ
      N.coord (n p) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p v) =
        (f' (1, 0)).1.1 * v.1.re + (f' (1, 0)).1.2 * v.2 - (f' (0, v)).2 := by
    rw [← h1, ← h2, ← sub_dotProduct]
    rfl
  have h5 (u : ℝ × ℂ × ℝ) : f' u = u.1 • f' (1, 0) + f' (0, u.2) := by
    rw [← map_smul, ← map_add]
    simp
  change u.1 * (_ ⬝ᵥ N.coord (n p) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p v.2)) -
    v.1 * (_ ⬝ᵥ N.coord (n p) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p u.2)) + VortexSurface.curlField N.frame
      (α s) (n p) ⬝ᵥ (N.coord (n p) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p u.2) ⨯₃
        N.coord (n p) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p v.2)) = _
  rw [h4, h4, h3]
  simp only [timeFormDeriv]
  rw [h5 u, h5 v]
  simp
  ring

/-- Positivity in coordinates. -/
theorem IsPositiveForm.isPositiveAt {τ m c : ℝ} {ν : ℂ} {V : ℂ × ℝ} {G : ExactField o}
    (hτ : τ = 1 ∨ τ = -1) (hn : N.IsLineMap τ ν n p) (hG : G.frame = N.frame)
    (hV : G.vector (G.field (n p)) (n p) = τ • mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p V) (hm : 0 ≤ m)
    (h1 : IsPositiveForm (-τ) m ν V f (s, p)) (hc : |c| ≤ 1) :
    let θ := PathForm.ofSlowForm N.frame (fun _ => c) φ α
    IsPositiveAt (G.field (n p)) (θ.1 s (n p)) (θ.2 s (n p)) ∧
      (0 < m → IsStrictlyPositiveAt (G.field (n p)) (θ.1 s (n p)) (θ.2 s (n p))) := by
  intro θ
  obtain ⟨K, hK, hK2⟩ := hn.exists_coord_eq hn.im_pos
  obtain ⟨ε, hε, h2⟩ := h1
  have h0 : N.field (n p) ⬝ᵥ N.field (n p) = 1 := hn.dotProduct_self
  have hττ : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  set u := N.field (n p)
  set w := G.field (n p)
  have hw : w = τ • K V.1 + V.2 • u := by
    have h3 : w = τ • N.coord (n p) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p V) := by
      rw [← map_smul, ← hV, ExactField.vector, hG]
      exact (N.coord_vector _ _).symm
    rw [h3, hK, smul_add, smul_smul, ← mul_assoc, hττ, one_mul]
  have h5 (a b : ℂ) : K a ⬝ᵥ K b = (conj a * quarterTurn ν b).im := by
    have h5 := congrArg (u ⬝ᵥ ·) (hK2 a (quarterTurn ν b)).2.2
    simp only [← (hK2 b 0).2.1, cross_cross_eq_smul_sub_smul', dotProduct_sub, dotProduct_smul, h0,
      (hK2 b 0).1, smul_eq_mul, mul_one, mul_zero, sub_zero] at h5
    exact h5
  have h6 (a : ℂ) : K a ⬝ᵥ u = 0 := (dotProduct_comm _ _).trans (hK2 a 0).1
  have key (v : ℂ × ℝ) : let a := K v.1 + (τ * v.2) • u
      m * (ε * ‖v‖ ^ 2) ≤ (w ⬝ᵥ a) * ((θ.1 s (n p) - θ.2 s (n p)) ⬝ᵥ a) +
        (θ.2 s (n p) ⬝ᵥ w) * (a ⬝ᵥ a) := by
    intro a
    have ha : N.coord (n p) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p v) = a := hK v
    set w' := fieldTurn (-τ) ν V v with hw'
    have h7 : w'.1 = -(w ⬝ᵥ a) := by
      simp only [hw, hw', a, fieldTurn, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, h0, h5, h6, (hK2 v.1 0).1]
      ring
    have h8 : N.coord (n p) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p w'.2) = w ⨯₃ a := by
      have h9 : w'.2.1 = V.2 • quarterTurn ν v.1 - v.2 • quarterTurn ν V.1 := by
        simp [hw', fieldTurn]
      rw [hK, hw, h9]
      simp only [a, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        cross_self, (hK2 v.1 0).2.1, (hK2 V.1 v.1).2.2, ← cross_anticomm u (K V.1),
        (hK2 V.1 0).2.1]
      simp only [hw', fieldTurn]
      match_scalars
      · ring
      · linear_combination v.2 * hττ
      · ring
    have h9 := apply_ofOneForm hφ hα hf h hn.contMDiffAt (0, v) w'
    have h10 : formField N.frame (α s) (n p) ⬝ᵥ a = timeForm f (s, p) (0, v) := by
      rw [← ha, formField_dotProduct_coord, h.self_of_nhds.2 v]
      simp [timeForm]
    have h11 := h2 (-c) (abs_le.1 (by rwa [abs_neg])) v
    clear_value a
    set η := (PathForm.ofOneForm N.frame φ α).1 s (n p)
    set ζ := (PathForm.ofOneForm N.frame φ α).2 s (n p)
    have h12 : θ.1 s (n p) = η + c • formField N.frame (α s) (n p) := rfl
    have h13 : θ.2 s (n p) = ζ := add_zero ζ
    replace h9 : 0 * (η ⬝ᵥ N.coord (n p) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p w'.2)) -
        w'.1 * (η ⬝ᵥ N.coord (n p) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p v)) +
          ζ ⬝ᵥ (N.coord (n p) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p v) ⨯₃
            N.coord (n p) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p w'.2)) =
              timeFormDeriv f (s, p) (0, v) w' := h9
    rw [h8, ha, cross_cross_eq_smul_sub_smul', dotProduct_sub, dotProduct_smul, dotProduct_smul,
      h7, smul_eq_mul, smul_eq_mul] at h9
    have h14 : m * (ε * ‖v‖ ^ 2) ≤ m * (w'.1 ^ 2 + ε * ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hm
    refine h14.trans (h11.trans_eq ?_)
    rw [← hw', ← h9, ← h10, h7, h12, h13, sub_dotProduct, add_dotProduct, smul_dotProduct,
      smul_eq_mul]
    ring
  have hsurj (a : Fin 3 → ℝ) : ∃ v : ℂ × ℝ, K v.1 + (τ * v.2) • u = a := by
    let L : ℂ × ℝ →ₗ[ℝ] Fin 3 → ℝ :=
      K ∘ₗ LinearMap.fst ℝ ℂ ℝ + (τ • LinearMap.snd ℝ ℂ ℝ).smulRight u
    have hL : Function.Injective L := (injective_iff_map_eq_zero L).2 fun v hv => by
      replace hv : K v.1 + (τ * v.2) • u = 0 := hv
      have h7 := congrArg (u ⬝ᵥ ·) hv
      simp only [dotProduct_add, (hK2 v.1 0).1, dotProduct_smul, h0, smul_eq_mul, mul_one, zero_add,
        dotProduct_zero] at h7
      have h8 : v.2 = 0 := by linear_combination τ * h7 - v.2 * hττ
      have h9 := congrArg (u ⬝ᵥ ·) (hK2 v.1 (I * v.1)).2.2
      rw [h7, zero_smul, add_zero] at hv
      simp only [hv, map_zero, LinearMap.zero_apply, dotProduct_zero, dotProduct_smul, h0] at h9
      refine Prod.ext ?_ h8
      refine normSq_eq_zero.1 ?_
      rw [normSq_apply]
      simp at h9
      linarith
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hL a
  refine ⟨isPositiveAt_iff.2 fun a => ?_, fun hm => isStrictlyPositiveAt_iff.2 fun a ha => ?_⟩
  · obtain ⟨v, rfl⟩ := hsurj a
    exact (by positivity : 0 ≤ m * (ε * ‖v‖ ^ 2)).trans (key v)
  · obtain ⟨v, rfl⟩ := hsurj a
    have hv : v ≠ 0 := fun hv => ha (by simp [hv])
    exact (by positivity : 0 < m * (ε * ‖v‖ ^ 2)).trans_le (key v)

end SeibergWitten.HeegaardPlug
