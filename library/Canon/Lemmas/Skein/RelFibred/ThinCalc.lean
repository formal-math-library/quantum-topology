/-
The shadow of the thin germ of a rectangle, in the coordinates of the rectangle.
-/
import Canon.Lemmas.Analysis.PlaneJacobian
import Canon.Lemmas.Skein.RelFibred.Thin
import Canon.Lemmas.Skein.Fibred.Shadow

/-!
# The shadow of the thin germ of a rectangle

The thin germ of a rectangle `a j` is the rectangle composed with the stadium
(`Skein.RelFibred.thinGerm`).  Read in a chart `e` of the base, its shadow is the map
`P = e ∘ p ∘ a j` of the plane of parameters composed with the stadium, and the calculus of the
shadow of the thin germ reduces to that of `P` along the centre line of the stadium.

## Main results

* `Skein.RelFibred.deriv_chart_proj_thinGerm_natAdd`: the velocity of the shadow of the thin
  centre line is the image under the derivative of `P` of the velocity of the centre line of the
  stadium.
* `Skein.RelFibred.deriv_twistDet_thinGerm_natAdd_ne_zero`: a zero of the twist function of the
  thin germ is simple if the Jacobian determinant of `P` has nonzero derivative along the
  velocity of the centre line of the stadium.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred Diagram

variable {W : Type*} {F : Type*} [TopologicalSpace F] {p : W → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {n m : ℕ} {δ w : ℝ}

/-- The velocity of the centre line of the stadium. -/
theorem _root_.Real.hasDerivAt_stadium_apply_zero (δ w s : ℝ) :
    HasDerivAt (fun s => Real.stadium δ w (s, 0))
      (deriv (Real.stadiumLam δ) s, deriv (Real.stadiumHeight w) s) s := by
  have h : (fun s => Real.stadium δ w (s, 0)) =
      fun s => (Real.stadiumLam δ s, Real.stadiumHeight w s) :=
    funext fun s => Real.stadium_apply_zero δ w s
  rw [h]
  exact (Real.hasDerivAt_stadiumLam δ s).differentiableAt.hasDerivAt.prodMk
    (Real.hasDerivAt_stadiumHeight w s).differentiableAt.hasDerivAt

/-- **The velocity of the shadow of the thin centre line.**  In a chart `e` of the base, the
velocity of the shadow of the centre line of the thin germ of the rectangle `a j` is the image
of the velocity of the centre line of the stadium under the derivative of the shadow
`e ∘ p ∘ a j` of the rectangle. -/
theorem deriv_chart_proj_thinGerm_natAdd (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W)
    (j : Fin m) {s₀ : ℝ}
    (hP : DifferentiableAt ℝ (fun q => e (p (a j q))) (Real.stadium δ w (s₀, 0))) :
    deriv (fun s => e (p (thinGerm δ w b a (Fin.natAdd n j) (s, 0)))) s₀ =
      fderiv ℝ (fun q => e (p (a j q))) (Real.stadium δ w (s₀, 0))
        (deriv (Real.stadiumLam δ) s₀, deriv (Real.stadiumHeight w) s₀) := by
  simp only [thinGerm_natAdd]
  exact (hP.hasFDerivAt.comp_hasDerivAt s₀ (Real.hasDerivAt_stadium_apply_zero δ w s₀)).deriv

/-- The determinant of the images of two vectors of the plane of parameters under a linear map
into the plane is the determinant of the images of the coordinate vectors times the determinant
of the two vectors. -/
theorem _root_.Skein.planeDet_clm_apply (L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (x y : ℝ × ℝ) :
    planeDet (L x) (L y) =
      planeDet (L (1, 0)) (L (0, 1)) * (x.1 * y.2 - x.2 * y.1) := by
  have hL : ∀ z : ℝ × ℝ, L z = z.1 • L (1, 0) + z.2 • L (0, 1) := fun z => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  rw [hL x, hL y]
  simp only [planeDet, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- **Simple zeros of the twist function of the thin germ.**  In a chart `e` of the base, let
the shadow `P = e ∘ p ∘ a j` of the rectangle `a j` be twice continuously differentiable at a
point of the centre line of the stadium, and suppose that the Jacobian determinant of `P`, if
it vanishes there, has nonzero derivative along the velocity of the centre line.  Then a zero of
the twist function of the thin germ of the rectangle at this parameter is simple. -/
theorem deriv_twistDet_thinGerm_natAdd_ne_zero (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hw : 0 < w)
    (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) (j : Fin m) {s₀ : ℝ}
    (hP : ContDiffAt ℝ 2 (fun q => e (p (a j q))) (Real.stadium δ w (s₀, 0)))
    (hJ : paramJac (fun q => e (p (a j q))) (Real.stadium δ w (s₀, 0)) = 0 →
      fderiv ℝ (paramJac fun q => e (p (a j q))) (Real.stadium δ w (s₀, 0))
        (deriv (Real.stadiumLam δ) s₀, deriv (Real.stadiumHeight w) s₀) ≠ 0)
    (h0 : twistDet p e (thinGerm δ w b a) (Fin.natAdd n j) s₀ = 0) :
    deriv (twistDet p e (thinGerm δ w b a) (Fin.natAdd n j)) s₀ ≠ 0 := by
  set P : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun q => e (p (a j q)) with hPdef
  set S : ℝ × ℝ → ℝ × ℝ := Real.stadium δ w with hSdef
  have hS : ContDiff ℝ ∞ S := Real.contDiff_stadium hδ hδ' hw
  have hSd : ∀ q, HasFDerivAt S (fderiv ℝ S q) q := fun q =>
    (hS.differentiable (by simp) q).hasFDerivAt
  -- the determinant of the derivative of the stadium along its centre line
  set D : ℝ → ℝ := fun s => (fderiv ℝ S (s, 0) (1, 0)).1 * (fderiv ℝ S (s, 0) (0, 1)).2 -
    (fderiv ℝ S (s, 0) (1, 0)).2 * (fderiv ℝ S (s, 0) (0, 1)).1 with hD
  -- the Jacobian determinant of the shadow along the centre line
  set G : ℝ → ℝ := fun s => paramJac P (S (s, 0)) with hG
  -- the twist function is the product of the two, near the parameter
  have hcont : ContinuousAt (fun s : ℝ => S (s, 0)) s₀ :=
    (hS.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
  have hPev : ∀ᶠ s in 𝓝 s₀, DifferentiableAt ℝ P (S (s, 0)) :=
    hcont.eventually ((hP.eventually (by norm_num)).mono fun z hz =>
      hz.differentiableAt (by norm_num))
  have htw : twistDet p e (thinGerm δ w b a) (Fin.natAdd n j) =ᶠ[𝓝 s₀] fun s => G s * D s := by
    filter_upwards [hPev] with s hs
    have h1 : HasDerivAt (fun s' : ℝ => P (S (s', 0)))
        (fderiv ℝ P (S (s, 0)) (fderiv ℝ S (s, 0) (1, 0))) s := by
      have hS1 := (hSd (s, 0)).comp_hasDerivAt s
        ((hasDerivAt_id' s).prodMk (hasDerivAt_const s (0 : ℝ)))
      exact hs.hasFDerivAt.comp_hasDerivAt s hS1
    have h2 : HasDerivAt (fun t : ℝ => P (S (s, t)))
        (fderiv ℝ P (S (s, 0)) (fderiv ℝ S (s, 0) (0, 1))) 0 := by
      have hS2 := (hSd (s, 0)).comp_hasDerivAt 0
        ((hasDerivAt_const (0 : ℝ) s).prodMk (hasDerivAt_id' 0))
      exact hs.hasFDerivAt.comp_hasDerivAt 0 hS2
    simp only [twistDet, thinGerm_natAdd]
    rw [h1.deriv, h2.deriv, planeDet_clm_apply]
    rfl
  -- the determinant of the stadium is differentiable and does not vanish
  have hDd : DifferentiableAt ℝ D s₀ := by
    have hf : ContDiff ℝ ∞ (fderiv ℝ S) := hS.fderiv_right le_rfl
    have hf' : Differentiable ℝ fun s : ℝ => fderiv ℝ S (s, 0) :=
      (hf.differentiable (by simp)).comp (differentiable_id.prodMk (differentiable_const 0))
    have hx : Differentiable ℝ fun s : ℝ => fderiv ℝ S (s, 0) (1, 0) :=
      hf'.clm_apply (differentiable_const _)
    have hy : Differentiable ℝ fun s : ℝ => fderiv ℝ S (s, 0) (0, 1) :=
      hf'.clm_apply (differentiable_const _)
    exact ((hx.fst.mul hy.snd).sub (hx.snd.mul hy.fst)) s₀
  have hD0 : D s₀ ≠ 0 := by
    intro hzero
    have hinj := Real.injective_fderiv_stadium hδ hδ' hw s₀
    set x := fderiv ℝ S (s₀, 0) (1, 0) with hx
    set y := fderiv ℝ S (s₀, 0) (0, 1) with hy
    have hzero' : x.1 * y.2 - x.2 * y.1 = 0 := hzero
    have hL : ∀ α β : ℝ, fderiv ℝ S (s₀, 0) (α, β) = α • x + β • y := fun α β => by
      rw [hx, hy, ← map_smul, ← map_smul, ← map_add]
      congr 1
      ext <;> simp
    have e1 : fderiv ℝ S (s₀, 0) (y.2, -x.2) = fderiv ℝ S (s₀, 0) 0 := by
      rw [hL, map_zero]
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero]
        linarith
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero]
        ring
    have e2 : fderiv ℝ S (s₀, 0) (y.1, -x.1) = fderiv ℝ S (s₀, 0) 0 := by
      rw [hL, map_zero]
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero]
        ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero]
        linarith
    have e3 := hinj e1
    have e4 := hinj e2
    have hx0 : x = 0 := by
      ext
      · simpa using (congrArg Prod.snd e4)
      · simpa using (congrArg Prod.snd e3)
    have e5 : ((1 : ℝ), (0 : ℝ)) = 0 := hinj (by rw [map_zero]; exact hx0)
    exact one_ne_zero (congrArg Prod.fst e5)
  -- the Jacobian determinant vanishes at the parameter, with nonzero derivative
  have hG0 : G s₀ = 0 := by
    have h := htw.self_of_nhds
    rw [h0] at h
    exact (mul_eq_zero.1 h.symm).resolve_right hD0
  have hGd : HasDerivAt G (fderiv ℝ (paramJac P) (S (s₀, 0))
      (deriv (Real.stadiumLam δ) s₀, deriv (Real.stadiumHeight w) s₀)) s₀ := by
    have hJd : HasFDerivAt (paramJac P) (fderiv ℝ (paramJac P) (S (s₀, 0))) (S (s₀, 0)) :=
      ((contDiffAt_paramJac hP).differentiableAt one_ne_zero).hasFDerivAt
    exact hJd.comp_hasDerivAt s₀ (Real.hasDerivAt_stadium_apply_zero δ w s₀)
  have hmul := hGd.fun_mul hDd.hasDerivAt
  rw [htw.deriv_eq, hmul.deriv, hG0, zero_mul, add_zero]
  exact mul_ne_zero (hJ hG0) hD0

end Skein.RelFibred
