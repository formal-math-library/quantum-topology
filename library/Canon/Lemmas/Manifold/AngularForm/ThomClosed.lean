/-
The Thom form in coordinates is closed.
-/
import Canon.Lemmas.Manifold.AngularForm.ThomValue
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-!
# The Thom form in coordinates

For smooth fields `A` of injective maps and `σ` of vectors on a set `S` of coordinates, the values
`thomValue g` of their data form a closed form on `S × ℝᴺ`.  In the interior it is the integral
over `x` of the pull-back of a top degree form by
`(z, u, x) ↦ (u - σ z + x - P x, (A† A)⁻¹ A† x)`; up to the boundary it is closed by continuity.

## Main results

* `AngularForm.contDiffOn_thomLocal`: smoothness.
* `AngularForm.extDerivWithin_thomLocal`: closedness.
-/

open MeasureTheory Module Set Function Filter
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace AngularForm

variable {d N : ℕ}

/-- The data of two fields at a point of coordinate space. -/
def jetField (S : Set (EuclideanSpace ℝ (Fin d))) (A : EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N)) (σ : EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin N)) (z : EuclideanSpace ℝ (Fin d)) : Jet d N :=
  (A z, fderivWithin ℝ (fun z => rangeProj (A z)) S z, σ z, fderivWithin ℝ σ S z)

/-- The Thom form of two fields. -/
def thomLocal (g : EuclideanSpace ℝ (Fin N) → ℝ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N))
    (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N)) :
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N)) [⋀^Fin d]→L[ℝ] ℝ :=
  thomValue g (jetField S A σ q.1) q.2

/-- The map by which the top degree form is pulled back. -/
def lift (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N))
    (z : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N)) × EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) :=
  (z.1.2 - σ z.1.1 + (z.2 - rangeProj (A z.1.1) z.2), leftInv (A z.1.1) z.2)

/-- The standard basis of `ℝᴺ × ℝᵈ`. -/
def ambientBasis (d N : ℕ) : Basis (Fin (N + d)) ℝ (EuclideanSpace ℝ (Fin N) ×
    EuclideanSpace ℝ (Fin d)) :=
  ((stdBasis N).prod (stdBasis d)).reindex finSumFinEquiv

/-- The top degree form on `ℝᴺ × ℝᵈ`. -/
def topValue (g : EuclideanSpace ℝ (Fin N) → ℝ)
    (y : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d)) :
    (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d)) [⋀^Fin (N + d)]→L[ℝ] ℝ :=
  (g y.1 * fibreBump d y.2) • detForm (ambientBasis d N)

/-- The pull-back of the top degree form. -/
def liftForm (g : EuclideanSpace ℝ (Fin N) → ℝ) (A : EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N))
    (z : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N)) × EuclideanSpace ℝ (Fin N)) :
        ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N)) × EuclideanSpace ℝ (Fin N))
        [⋀^Fin (N + d)]→L[ℝ] ℝ :=
  (topValue g (lift A σ z)).compContinuousLinearMap (fderiv ℝ (lift A σ) z)

/-- The motions of `x` along the standard basis followed by given motions of `(z, u)`. -/
def frame {m : ℕ} (ξ : Fin m → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N)) : Fin (N + m) →
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N)) × EuclideanSpace ℝ (Fin N) :=
  Fin.append (fun j => ((0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N)), stdBasis N j))
      fun i => (ξ i, (0 : EuclideanSpace ℝ (Fin N)))

theorem removeNth_natAdd_frame {m : ℕ} (ξ : Fin (m + 1) → EuclideanSpace ℝ (Fin d) ×
    EuclideanSpace ℝ (Fin N)) (i : Fin (m + 1)) :
    Fin.removeNth (α := fun _ : Fin (N + m + 1) => (EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin N)) × EuclideanSpace ℝ (Fin N)) (Fin.natAdd N i)
      (frame ξ) = frame (Fin.removeNth i ξ) := by
  funext k
  induction k using Fin.addCases with
  | left j =>
    have h : (Fin.natAdd N i : Fin (N + m + 1)).succAbove (Fin.castAdd m j) =
        Fin.castAdd (m + 1) j := by
      rw [Fin.succAbove_of_castSucc_lt]
      · rfl
      · show (j : ℕ) < N + i
        omega
    simp only [Fin.removeNth, h, frame, Fin.append_left]
  | right j =>
    have h : (Fin.natAdd N i : Fin (N + m + 1)).succAbove (Fin.natAdd N j) =
        Fin.natAdd N (i.succAbove j) := by
      apply Fin.ext
      rcases lt_or_ge j.castSucc i with hj | hj
      · rw [Fin.succAbove_of_castSucc_lt _ _ hj, Fin.succAbove_of_castSucc_lt]
        · rfl
        · exact Nat.add_lt_add_left (show (j : ℕ) < i from hj) N
      · rw [Fin.succAbove_of_le_castSucc _ _ hj, Fin.succAbove_of_le_castSucc]
        · rfl
        · exact Nat.add_le_add_left (show (i : ℕ) ≤ j from hj) N
    simp only [Fin.removeNth, h, frame, Fin.append_right]

variable {g : EuclideanSpace ℝ (Fin N) → ℝ} {ε : ℝ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N)}
    {σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}

theorem contDiffOn_jetField (hu : UniqueDiffOn ℝ S) (hA : ContDiffOn ℝ ∞ A S)
    (hAi : ∀ z ∈ S, A z ∈ immersive) (hσ : ContDiffOn ℝ ∞ σ S) :
    ContDiffOn ℝ ∞ (jetField S A σ) S :=
  hA.prodMk (((contDiffOn_rangeProj.comp hA hAi).fderivWithin hu le_rfl).prodMk
    (hσ.prodMk (hσ.fderivWithin hu le_rfl)))

theorem contDiffOn_thomLocal (hg : ContDiff ℝ ∞ g) (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε)
    (hu : UniqueDiffOn ℝ S) (hA : ContDiffOn ℝ ∞ A S) (hAi : ∀ z ∈ S, A z ∈ immersive)
    (hσ : ContDiffOn ℝ ∞ σ S) : ContDiffOn ℝ ∞ (thomLocal g S A σ) (S ×ˢ univ) := by
  have h1 : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin N)) =>
      jetField S A σ q.1) (S ×ˢ univ) :=
    ContDiffOn.comp (f := fun q : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin N)) => q.1)
        (contDiffOn_jetField hu hA hAi hσ)
      contDiff_fst.contDiffOn fun _ hq => hq.1
  have h2 : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin N)) => q.2)
      (S ×ˢ univ) := contDiff_snd.contDiffOn
  exact ContDiffOn.comp (f := fun q : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin N)) =>
      ((jetField S A σ q.1, q.2) : Jet d N × EuclideanSpace ℝ (Fin N)))
    (contDiffOn_thomValue hg hε) (h1.prodMk h2) fun q hq => hAi q.1 hq.1

section Open

variable {W : Set (EuclideanSpace ℝ (Fin d))} (hW : IsOpen W) (hA : ContDiffOn ℝ ∞ A W)
  (hAi : ∀ z ∈ W, A z ∈ immersive) (hσ : ContDiffOn ℝ ∞ σ W)

include hA hAi hσ in
theorem contDiffOn_lift : ContDiffOn ℝ ∞ (lift A σ) ((W ×ˢ univ) ×ˢ univ) := by
  have hm : MapsTo (fun z : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N)) ×
      (EuclideanSpace ℝ (Fin N)) => z.1.1) ((W ×ˢ univ) ×ˢ univ) W := fun z hz => hz.1.1
  have h0 : ContDiffOn ℝ ∞ (fun z : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N)) ×
      (EuclideanSpace ℝ (Fin N)) => z.1.1) ((W ×ˢ univ) ×ˢ univ) :=
    (contDiff_fst.comp contDiff_fst).contDiffOn
  have h1 : ContDiffOn ℝ ∞ (fun z : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N)) ×
      (EuclideanSpace ℝ (Fin N)) => z.1.2) ((W ×ˢ univ) ×ˢ univ) :=
    (contDiff_snd.comp contDiff_fst).contDiffOn
  have hA' : ContDiffOn ℝ ∞ (fun z : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N)) ×
      (EuclideanSpace ℝ (Fin N)) => A z.1.1) ((W ×ˢ univ) ×ˢ univ) :=
    hA.comp h0 hm
  have hm' : MapsTo (fun z : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N)) ×
      (EuclideanSpace ℝ (Fin N)) => A z.1.1) ((W ×ˢ univ) ×ˢ univ) immersive :=
    fun z hz => hAi _ hz.1.1
  have hs : ContDiffOn ℝ ∞ (fun z : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N)) ×
      (EuclideanSpace ℝ (Fin N)) => σ z.1.1) ((W ×ˢ univ) ×ˢ univ) :=
    hσ.comp h0 hm
  have hx : ContDiffOn ℝ ∞ (fun z : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N)) ×
      (EuclideanSpace ℝ (Fin N)) => z.2) ((W ×ˢ univ) ×ˢ univ) :=
    contDiff_snd.contDiffOn
  have hP : ContDiffOn ℝ ∞ (fun z : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N)) ×
      (EuclideanSpace ℝ (Fin N)) => rangeProj (A z.1.1))
      ((W ×ˢ univ) ×ˢ univ) := contDiffOn_rangeProj.comp hA' hm'
  have hC : ContDiffOn ℝ ∞ (fun z : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N)) ×
      (EuclideanSpace ℝ (Fin N)) => leftInv (A z.1.1))
      ((W ×ˢ univ) ×ˢ univ) := contDiffOn_leftInv.comp hA' hm'
  exact ((h1.sub hs).add (hx.sub (hP.clm_apply hx))).prodMk (hC.clm_apply hx)

theorem contDiff_topValue (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (topValue (d := d) g) :=
  ((hg.comp contDiff_fst).mul (contDiff_fibreBump.comp contDiff_snd)).smul contDiff_const

include hW hA hAi hσ in
theorem contDiffOn_liftForm (hg : ContDiff ℝ ∞ g) :
    ContDiffOn ℝ ∞ (liftForm g A σ) ((W ×ˢ univ) ×ˢ univ) :=
  Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
    (((contDiff_topValue hg).comp_contDiffOn (contDiffOn_lift hA hAi hσ)).prodMk
      ((contDiffOn_lift hA hAi hσ).fderiv_of_isOpen ((hW.prod isOpen_univ).prod isOpen_univ)
        le_rfl))

include hW hA hAi hσ in
/-- The pulled-back top degree form is closed. -/
theorem extDeriv_liftForm (hg : ContDiff ℝ ∞ g) {z : (EuclideanSpace ℝ (Fin d) ×
    EuclideanSpace ℝ (Fin N)) × EuclideanSpace ℝ (Fin N)}
    (hz : z ∈ (W ×ˢ univ) ×ˢ univ) : extDeriv (liftForm g A σ) z = 0 := by
  have hd : ContDiffAt ℝ ∞ (lift A σ) z := (contDiffOn_lift hA hAi hσ).contDiffAt
    (((hW.prod isOpen_univ).prod isOpen_univ).mem_nhds hz)
  unfold liftForm
  rw [extDeriv_pullback (((contDiff_topValue hg).differentiable (by simp)) _) hd
    (by simpa using (WithTop.coe_le_coe.2 le_top : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ∞))]
  have h0 : extDeriv (topValue g) (lift A σ z) = 0 := by
    ext v
    refine AlternatingMap.map_linearDependent
      (extDeriv (topValue g) (lift A σ z)).toAlternatingMap v fun hv => ?_
    have := hv.fintype_card_le_finrank
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      Fintype.card_fin] at this
    omega
  rw [h0]
  ext v
  simp

include hW hA hAi hσ in
/-- The derivative of the lift. -/
theorem fderiv_lift_apply {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N)} (hq : q.1 ∈ W)
    (x : EuclideanSpace ℝ (Fin N)) (w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N))
    (η : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ (lift A σ) (q, x) (w, η) =
      (w.2 - fderiv ℝ σ q.1 w.1 +
          (η - (rangeProj (A q.1) η + fderiv ℝ (fun z => rangeProj (A z)) q.1 w.1 x)),
        leftInv (A q.1) η + fderiv ℝ (fun z => leftInv (A z)) q.1 w.1 x) := by
  have hn := hW.mem_nhds hq
  have hP : HasFDerivAt (fun z => rangeProj (A z)) (fderiv ℝ (fun z => rangeProj (A z)) q.1) q.1 :=
    ((((contDiffOn_rangeProj.comp hA hAi).contDiffAt hn)).differentiableAt (by simp)).hasFDerivAt
  have hC : HasFDerivAt (fun z => leftInv (A z)) (fderiv ℝ (fun z => leftInv (A z)) q.1) q.1 :=
    (((contDiffOn_leftInv.comp hA hAi).contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
  have hs : HasFDerivAt σ (fderiv ℝ σ q.1) q.1 :=
    ((hσ.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
  have hz : HasFDerivAt (fun z : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N)) ×
      (EuclideanSpace ℝ (Fin N)) => z.1.1)
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin N))).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N))
              (EuclideanSpace ℝ (Fin N)))) (q, x) :=
    hasFDerivAt_fst.comp (q, x) hasFDerivAt_fst
  have hu : HasFDerivAt (fun z : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N)) ×
      (EuclideanSpace ℝ (Fin N)) => z.1.2)
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin N))).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N))
              (EuclideanSpace ℝ (Fin N)))) (q, x) :=
    hasFDerivAt_snd.comp (q, x) hasFDerivAt_fst
  have hx : HasFDerivAt (fun z : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N)) ×
      (EuclideanSpace ℝ (Fin N)) => z.2)
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N))
          (EuclideanSpace ℝ (Fin N))) (q, x) := hasFDerivAt_snd
  have h := ((hu.sub (hs.comp (q, x) hz)).add (hx.sub ((hP.comp (q, x) hz).clm_apply hx))).prodMk
    ((hC.comp (q, x) hz).clm_apply hx)
  rw [show fderiv ℝ (lift A σ) (q, x) = _ from h.fderiv]
  simp

include hW hA hAi hσ in
/-- The vertical part of the pull-back is the integrand. -/
theorem liftForm_frame {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N)} (hq : q.1 ∈ W)
    (x : EuclideanSpace ℝ (Fin N)) (ξ : Fin d → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N))
        :
    liftForm g A σ (q, x) (frame ξ) = (-1) ^ d *
      integrand g (A q.1, fderiv ℝ (fun z => rangeProj (A z)) q.1, σ q.1, fderiv ℝ σ q.1) q.2 x ξ
    := by
  set A₀ := A q.1 with hA₀
  have hA₀i : A₀ ∈ immersive := hAi _ hq
  set C := leftInv A₀ with hC₀
  set P' := fderiv ℝ (fun z => rangeProj (A z)) q.1 with hP'
  -- the derivative of the projection maps the range into its complement
  have hPP : ∀ ζ v, C (P' ζ (rangeProj A₀ v)) = 0 := fun ζ v => by
    have hn := hW.mem_nhds hq
    have hP : HasFDerivAt (fun z => rangeProj (A z)) P' q.1 :=
      (((contDiffOn_rangeProj.comp hA hAi).contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fun z => (rangeProj (A z)).comp (rangeProj (A z))) P' q.1 := by
      refine hP.congr_of_eventuallyEq ?_
      filter_upwards [hn] with z hz
      exact ContinuousLinearMap.ext fun w => rangeProj_idem (hAi z hz) w
    have h3 := congrArg (fun T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ]
        (EuclideanSpace ℝ (Fin N)) => C (T ζ v))
      ((hP.clm_comp hP).unique h2)
    simp only [add_apply, ContinuousLinearMap.coe_comp, comp_apply, map_add,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply] at h3
    rw [leftInv_rangeProj hA₀i] at h3
    exact add_left_cancel (h3.trans (add_zero _).symm)
  set L := (fderiv ℝ (lift A σ) (q, x)).toLinearMap with hL
  set Ξ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N)
      := (stdBasis d).constr ℝ ξ with hΞ
  set J : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d)
      × EuclideanSpace ℝ (Fin N)) × EuclideanSpace ℝ (Fin N) :=
    (Ξ ∘ₗ LinearMap.snd ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin d))).prod
        (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin d))) with hJ
  have hframe : ∀ k, frame ξ k = J (ambientBasis d N k) := fun k => by
    induction k using Fin.addCases with
    | left j => simp [frame, hJ, ambientBasis]
    | right i => simp [frame, hJ, ambientBasis, hΞ]
  have hval : liftForm g A σ (q, x) (frame ξ) =
      g (lift A σ (q, x)).1 * fibreBump d (lift A σ (q, x)).2 * LinearMap.det (L ∘ₗ J) := by
    have hb := Basis.det_comp (ambientBasis d N) (L ∘ₗ J) (ambientBasis d N)
    rw [Basis.det_self, mul_one] at hb
    rw [liftForm, ContinuousAlternatingMap.compContinuousLinearMap_apply, topValue,
      ContinuousAlternatingMap.smul_apply, detForm_apply, smul_eq_mul, ← hb]
    refine congrArg (_ * (ambientBasis d N).det ·) (funext fun k => ?_)
    simp [hframe k, hL]
  -- the determinant
  set wv : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin d)) ∘ₗ L ∘ₗ LinearMap.inl ℝ
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N))) ∘ₗ Ξ
            with hwv
  set qv : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin d)) ∘ₗ L ∘ₗ LinearMap.inl ℝ
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N))) ∘ₗ Ξ
            with hqv
  set T₁ : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)
      × EuclideanSpace ℝ (Fin d) := (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin N))
          (EuclideanSpace ℝ (Fin d)) + A₀.toLinearMap ∘ₗ
    LinearMap.snd ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin d))).prod ((0 :
        EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ∘ₗ LinearMap.fst ℝ
            (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin d)) +
      LinearMap.id ∘ₗ LinearMap.snd ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin d))) with
          hT₁
  have hdT : LinearMap.det T₁ = 1 := by
    rw [hT₁, det_prodBlock, LinearMap.zero_comp, sub_zero, LinearMap.det_id]
  have hcomp : T₁ ∘ₗ L ∘ₗ J =
      (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin d)) + (wv + A₀.toLinearMap
          ∘ₗ qv) ∘ₗ LinearMap.snd ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin d))).prod
        (C.toLinearMap ∘ₗ LinearMap.fst ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin d)) +
            qv ∘ₗ LinearMap.snd ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin d))) := by
    refine LinearMap.ext fun p => ?_
    simp [hT₁, hJ, hwv, hqv, hL, fderiv_lift_apply hW hA hAi hσ hq, rangeProj_apply, ← hA₀, ← hC₀]
    abel
  have hdet : LinearMap.det (L ∘ₗ J) = LinearMap.det (-(C.toLinearMap ∘ₗ wv)) := by
    rw [← one_mul (LinearMap.det (L ∘ₗ J)), ← hdT, ← LinearMap.det_comp, hcomp, det_prodBlock]
    congr 1
    refine LinearMap.ext fun w => ?_
    simp [hC₀, leftInv_apply_self hA₀i]
  have hslot : ∀ i, C (wv (stdBasis d i)) =
      slot (A q.1, P', σ q.1, fderiv ℝ σ q.1) x (ξ i) := fun i => by
    have := hPP (ξ i).1 x
    simp [hwv, hΞ, hL, fderiv_lift_apply hW hA hAi hσ hq, slot, normalPart, ← hA₀, ← hC₀, ← hP',
      this]
    abel
  rw [hval, hdet]
  have hneg := Basis.det_comp (stdBasis d) (-(C.toLinearMap ∘ₗ wv)) (stdBasis d)
  rw [Basis.det_self, mul_one] at hneg
  rw [← hneg, show (⇑(-(C.toLinearMap ∘ₗ wv)) ∘ ⇑(stdBasis d)) =
    fun i => (-1 : ℝ) • slot (A q.1, P', σ q.1, fderiv ℝ σ q.1) x (ξ i) from
      funext fun i => by rw [← hslot i]; simp, AlternatingMap.map_smul_univ]
  simp only [integrand, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_eq_mul, weight, normalPart,
    lift, Finset.prod_const, Finset.card_univ, Fintype.card_fin, detForm_apply, Function.comp_def]
  ring

include hW hA hAi hσ in
/-- **The form is closed on an open set.** -/
theorem extDeriv_thomLocal_of_isOpen (hg : ContDiff ℝ ∞ g) (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε)
    {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N)} (hq : q.1 ∈ W) : extDeriv
        (thomLocal g W A σ) q = 0 := by
  set U : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N)) := W ×ˢ univ
  have hU : IsOpen U := hW.prod isOpen_univ
  have hqU : q ∈ U := ⟨hq, mem_univ _⟩
  set R : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N) → ℝ := fun p => 2 * ‖A p.1‖ + ε + ‖p.2
      - σ p.1‖
  have hR : ContinuousOn R U :=
    ((continuousOn_const.mul ((hA.continuousOn.comp continuousOn_fst fun _ hp => hp.1).norm)).add
      continuousOn_const).add
        (continuousOn_snd.sub (hσ.continuousOn.comp continuousOn_fst fun _ hp => hp.1)).norm
  have hform := contDiffOn_liftForm hW hA hAi hσ hg
  have happ : ∀ v : Fin (N + d) → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N)) ×
      EuclideanSpace ℝ (Fin N),
      ContDiffOn ℝ ∞ (fun z => liftForm g A σ z v) (U ×ˢ univ) := fun v =>
    (ContinuousAlternatingMap.apply ℝ _ ℝ v).contDiff.comp_contDiffOn hform
  have hsupp : ∀ p ∈ U, ∀ x, liftForm g A σ (p, x) ≠ 0 → ‖x‖ ≤ R p := fun p hp x hne => by
    set δ : Jet d N := (A p.1, 0, σ p.1, 0) with hδ
    have hw : weight g δ p.2 x ≠ 0 := fun h0 => hne (by
      have h : g (lift A σ (p, x)).1 * fibreBump d (lift A σ (p, x)).2 = 0 := by
        simp only [hδ, weight, normalPart] at h0
        simp only [lift]
        rw [mul_comm]
        exact h0
      ext v
      simp [liftForm, topValue, h])
    have hb := norm_le_of_weight_ne_zero hε hw
    simp only [hδ] at hb
    exact hb
  have hint : ∀ p ∈ U, ∀ ξ : Fin d → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N), ∫ x,
      liftForm g A σ (p, x) (frame ξ) =
      (-1) ^ d * thomLocal g W A σ p ξ := fun p hp ξ => by
    have hi : Integrable (integrand g (jetField W A σ p.1) p.2) :=
      integrable_integrand hg hε (δ := jetField W A σ p.1) (hAi p.1 hp.1) p.2
    rw [thomLocal, thomValue, apply_integral hi, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [jetField, fderivWithin_of_mem_nhds (hW.mem_nhds hp.1)]
    exact liftForm_frame hW hA hAi hσ hp.1 x ξ
  have hθ : DifferentiableAt ℝ (thomLocal g W A σ) q :=
    ((contDiffOn_thomLocal hg hε hW.uniqueDiffOn hA hAi hσ).contDiffAt
      (hU.mem_nhds hqU)).differentiableAt (by simp)
  ext ξ
  -- the terms of the vanishing exterior derivative
  set v : Fin (N + d + 1) → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N)) ×
      EuclideanSpace ℝ (Fin N) := frame ξ with hv
  set t : Fin (N + d + 1) → EuclideanSpace ℝ (Fin N) → ℝ := fun k x =>
    fderiv ℝ (fun z => liftForm g A σ z (k.removeNth v)) (q, x) (v k) with ht
  have hsum : ∀ x, ∑ k : Fin (N + d + 1), (-1 : ℝ) ^ (k : ℕ) * t k x = 0 := fun x => by
    have hz : (q, x) ∈ U ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N))) := ⟨hqU, mem_univ _⟩
    have h := extDeriv_apply
      ((hform.contDiffAt ((hU.prod isOpen_univ).mem_nhds hz)).differentiableAt (by simp)) v
    rw [extDeriv_liftForm hW hA hAi hσ hg hz] at h
    change (0 : ℝ) = _ at h
    rw [h]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [t, zsmul_eq_mul]
  have hzero : ∀ x, x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (R q + 1) → ∀ k, t k x = 0
      := fun x hx k => by
    have hev : (fun z : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N)) ×
        (EuclideanSpace ℝ (Fin N)) => liftForm g A σ z (k.removeNth v)) =ᶠ[𝓝 (q, x)]
        fun _ => (0 : ℝ) := by
      have h1 : ∀ᶠ p in 𝓝 q, p ∈ U ∧ R p < R q + 1 :=
        (hU.eventually_mem hqU).and
          ((hR.continuousAt (hU.mem_nhds hqU)).eventually_lt_const (lt_add_one _))
      have h2 : ∀ᶠ y in 𝓝 x, R q + 1 < ‖y‖ := by
        refine continuous_norm.continuousAt.eventually_const_lt ?_
        simpa using hx
      rw [nhds_prod_eq]
      filter_upwards [h1.prod_mk h2] with z hz
      by_contra hne
      have := hsupp z.1 hz.1.1 z.2 fun h0 => hne (by simp [h0])
      linarith [hz.1.2, hz.2]
    simp only [t, hev.fderiv_eq, fderiv_fun_const, Pi.zero_apply,
      zero_apply]
  have hti : ∀ k, Integrable (t k) := fun k =>
    (((((happ _).continuousOn_fderiv_of_isOpen (hU.prod isOpen_univ) (by simp)).comp_continuous
      (Continuous.prodMk_right q) fun x => ⟨hqU, mem_univ x⟩).clm_apply
        continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall 0 (R q + 1)) fun x hx => hzero x hx k)
  -- the motions of `x` integrate to zero
  have hleft : ∀ j : Fin N, ∫ x, t (Fin.castAdd (d + 1) j : Fin (N + d + 1)) x = 0 := fun j => by
    set k : Fin (N + d + 1) := Fin.castAdd (d + 1) j
    set F : EuclideanSpace ℝ (Fin N) → ℝ := fun x => liftForm g A σ (q, x) (k.removeNth v) with hF
    have hFd : ContDiff ℝ ∞ F := contDiffOn_univ.1 ((happ _).comp
      (contDiffOn_const.prodMk contDiffOn_id) fun x _ => ⟨hqU, mem_univ x⟩)
    have hFs : HasCompactSupport F :=
      HasCompactSupport.intro (isCompact_closedBall 0 (R q)) fun x hx => by
        by_contra hne
        exact hx (mem_closedBall_zero_iff.2 (hsupp q hqU x fun h0 => hne (by simp [hF, h0])))
    refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans
      (integral_fderiv_apply_eq_zero (hFd.of_le (by simp)) hFs (stdBasis N j))
    have hcomp : HasFDerivAt F ((fderiv ℝ (fun z => liftForm g A σ z (k.removeNth v)) (q, x)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N))
            (EuclideanSpace ℝ (Fin N)))) x :=
      ((((happ _).contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hqU, mem_univ x⟩)).differentiableAt
        (by simp)).hasFDerivAt).comp x (hasFDerivAt_prodMk_right q x)
    rw [hcomp.fderiv]
    simp [t, hv, frame, k]
  -- the others give the exterior derivative of the fibre integral
  have hright : ∀ i : Fin (d + 1), ∫ x, t (Fin.natAdd N i : Fin (N + d + 1)) x =
      (-1) ^ d * fderiv ℝ (fun p => thomLocal g W A σ p (i.removeNth ξ)) q (ξ i) := fun i => by
    have hrem : (Fin.natAdd N i : Fin (N + d + 1)).removeNth v = frame (i.removeNth ξ) :=
      removeNth_natAdd_frame ξ i
    have hd' := fderiv_integral_apply (μ := (volume : Measure (EuclideanSpace ℝ (Fin N))))
      (f := fun p x => liftForm g A σ (p, x) (frame (i.removeNth ξ))) hU (happ _) hR
      (fun p hp x hne => hsupp p hp x fun h0 => hne (by simp [h0])) hqU (ξ i)
    have heq : (fun p => ∫ x, liftForm g A σ (p, x) (frame (i.removeNth ξ))) =ᶠ[𝓝 q]
        fun p => (-1 : ℝ) ^ d * thomLocal g W A σ p (i.removeNth ξ) := by
      filter_upwards [hU.mem_nhds hqU] with p hp using hint p hp _
    have hdiff : DifferentiableAt ℝ (fun p => thomLocal g W A σ p (i.removeNth ξ)) q :=
      (ContinuousAlternatingMap.apply ℝ _ ℝ (i.removeNth ξ)).differentiableAt.comp q hθ
    rw [heq.fderiv_eq, fderiv_const_mul hdiff, smul_apply, smul_eq_mul] at hd'
    rw [hd']
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hcomp : HasFDerivAt (fun p => liftForm g A σ (p, x) (frame (i.removeNth ξ)))
        ((fderiv ℝ (fun z => liftForm g A σ z (frame (i.removeNth ξ))) (q, x)).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N))
              (EuclideanSpace ℝ (Fin N)))) q :=
      ((((happ _).contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hqU, mem_univ x⟩)).differentiableAt
        (by simp)).hasFDerivAt).comp q (hasFDerivAt_prodMk_left q x)
    have hvk : v (Fin.natAdd N i : Fin (N + d + 1)) = (ξ i, 0) := Fin.append_right _ _ i
    simp only [t]
    rw [hrem, hvk, hcomp.fderiv]
    rfl
  have htot : ∑ k : Fin (N + d + 1), (-1 : ℝ) ^ (k : ℕ) * ∫ x, t k x = 0 := by
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun k _ => (hti k).const_mul _]
    simp [hsum]
  have hsplit : ∑ k : Fin (N + d + 1), (-1 : ℝ) ^ (k : ℕ) * ∫ x, t k x =
      (∑ j : Fin N, (-1 : ℝ) ^ (j : ℕ) * ∫ x, t (Fin.castAdd (d + 1) j : Fin (N + d + 1)) x) +
        ∑ i : Fin (d + 1), (-1 : ℝ) ^ (N + i) * ∫ x, t (Fin.natAdd N i : Fin (N + d + 1)) x :=
    Fin.sum_univ_add (a := N) (b := d + 1)
      (fun k : Fin (N + (d + 1)) => (-1 : ℝ) ^ (k : ℕ) * ∫ x, t k x)
  rw [hsplit] at htot
  simp only [hleft, mul_zero, Finset.sum_const_zero, zero_add, hright] at htot
  have hfin : ((-1 : ℝ) ^ (N + d)) * extDeriv (thomLocal g W A σ) q ξ = 0 := by
    rw [extDeriv_apply hθ, Finset.mul_sum, ← htot]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, pow_add]
    ring
  rcases mul_eq_zero.1 hfin with h | h
  · exact absurd h (pow_ne_zero _ (by norm_num))
  · simpa using h

end Open

/-- **Closedness up to the boundary.** -/
theorem extDerivWithin_thomLocal (hg : ContDiff ℝ ∞ g) (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε)
    (hu : UniqueDiffOn ℝ S) (hS : S ⊆ closure (interior S)) (hA : ContDiffOn ℝ ∞ A S)
    (hAi : ∀ z ∈ S, A z ∈ immersive) (hσ : ContDiffOn ℝ ∞ σ S)
        {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N)} (hq : q.1 ∈ S) :
    extDerivWithin (thomLocal g S A σ) (S ×ˢ univ) q = 0 := by
  set T : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N)) := S ×ˢ univ
  have hT : UniqueDiffOn ℝ T := hu.prod uniqueDiffOn_univ
  have hcont : ContinuousOn (extDerivWithin (thomLocal g S A σ) T) T :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin N)) ℝ).continuous.comp_continuousOn
      ((contDiffOn_thomLocal hg hε hu hA hAi hσ).continuousOn_fderivWithin hT (by simp))
  have hqT : q ∈ T := ⟨hq, mem_univ _⟩
  set W := interior S
  have hzero : ∀ p ∈ W ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N))), extDerivWithin (thomLocal g S A
      σ) T p = 0 := by
    intro p hp
    have hn : T ∈ 𝓝 p := prod_mem_nhds (mem_interior_iff_mem_nhds.1 hp.1) univ_mem
    have heq : thomLocal g S A σ =ᶠ[𝓝 p] thomLocal g W A σ := by
      filter_upwards [(isOpen_interior.prod isOpen_univ).mem_nhds hp] with p' hp'
      simp only [thomLocal, jetField,
        fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hp'.1),
        fderivWithin_of_mem_nhds (show W ∈ 𝓝 p'.1 from isOpen_interior.mem_nhds hp'.1)]
    have h := extDeriv_thomLocal_of_isOpen (W := W) isOpen_interior (hA.mono interior_subset)
      (fun z hz => hAi z (interior_subset hz)) (hσ.mono interior_subset) hg hε hp.1
    rw [extDerivWithin, fderivWithin_of_mem_nhds hn, ← extDeriv, heq.extDeriv_eq, h]
  have hcl : q ∈ closure (W ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N)))) := by
    rw [closure_prod_eq, closure_univ]
    exact ⟨hS hq, mem_univ _⟩
  exact ((hcont q hqT).mono (prod_mono interior_subset subset_rfl)).eq_const_of_mem_closure
    hcl hzero

end AngularForm
