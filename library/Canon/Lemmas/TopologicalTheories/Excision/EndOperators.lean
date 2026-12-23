/-
The gauge fixed linearised equation on a cylindrical end.
-/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Canon.TopologicalTheories.Excision.CylindricalEnd
import Canon.Lemmas.InstantonFloer.Webs.CylinderModel

/-!
# Operators on a cylindrical end

On an end the metric is `dt²` plus the metric of the slice, so twice the self-dual part of a
2-form has the time components `β(∂ₜ, ·) + *β`, and for a connection without time component the
pair `(-d*, 2 d⁺)` of a 1-form is `d/dt` plus the extended Hessian of the slice.

## Main results

* `FarTopology.Excision.EndOperators.two_selfDual_end`: the self-dual part on an end.
* `FarTopology.Excision.EndOperators.neg_covAdjoint_end`,
  `FarTopology.Excision.EndOperators.two_selfDual_covCurl_end`: the operator on an end.
-/

noncomputable section

namespace FarTopology.Excision.EndOperators

open scoped Manifold ContDiff Matrix Topology
open Set Filter
open InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S₄ : Set W}
  {A : BifoldAtlas 4 (𝓡 4) W S₄} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S : Set M} {A₃ : BifoldAtlas 3 (𝓡 3) M S}
  {g : BifoldMetric A} {g₃ : BifoldMetric A₃} {collar : ℝ × M → W} {T : Set ℝ}

/-- Space put at time `0`, as a linear map. -/
def spaceMap : Coord 3 →L[ℝ] Coord 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => timeCons 0 x
      map_add' := fun x y => coord_ext fun k => by cases k using Fin.cases <;> simp [timeCons]
      map_smul' := fun c x => coord_ext fun k => by cases k using Fin.cases <;> simp [timeCons] }

/-- A space derivative is the derivative of the slice. -/
theorem pderiv_succ {f : Coord 4 → End3} {t : ℝ} {x : Coord 3}
    (hf : DifferentiableAt ℝ f (timeCons t x)) (μ : Fin 3) :
    pderiv μ.succ f (timeCons t x) = pderiv μ (fun y => f (timeCons t y)) x := by
  have e : ∀ y, timeCons t y = timeCons t 0 + spaceMap y := fun y => coord_ext fun k => by
    cases k using Fin.cases <;> simp [timeCons, spaceMap]
  have h : HasFDerivAt (fun y => timeCons t y) spaceMap x := by
    rw [funext e]
    exact spaceMap.hasFDerivAt.const_add _
  rw [pderiv, pderiv]
  erw [(hf.hasFDerivAt.comp x h).fderiv]
  refine congrArg (fderiv ℝ f (timeCons t x)) (coord_ext fun k => ?_)
  cases k using Fin.cases <;> simp [timeCons, spaceMap, Fin.succ_inj]

/-- The time derivative is the derivative along the line. -/
theorem pderiv_zero {f : Coord 4 → End3} {t : ℝ} {x : Coord 3}
    (hf : DifferentiableAt ℝ f (timeCons t x)) :
    pderiv 0 f (timeCons t x) = deriv (fun s => f (timeCons s x)) t := by
  have e : ∀ s, timeCons s x = timeCons 0 x + s • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) :=
    fun s => coord_ext fun k => by cases k using Fin.cases <;> simp [timeCons, Fin.succ_ne_zero]
  have h : HasDerivAt (fun s => timeCons s x) (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) t := by
    simpa [funext e] using
      ((hasDerivAt_id t).smul_const (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))).const_add
        (timeCons 0 x)
  exact (hf.hasFDerivAt.comp_hasDerivAt t h).deriv.symm

/-- A point of a slice lies in the product chart. -/
theorem mem_domain (e : CylindricalEnd g g₃ collar T) {i : A₃.Index} {t : ℝ} (ht : t ∈ T)
    {x : Coord 3} (hx : x ∈ A₃.domain i) : timeCons t x ∈ A.domain (e.index i) := by
  rw [e.domain_index]
  exact ⟨ht, by rwa [show spacePart (timeCons t x) = x from coord_ext fun _ => rfl]⟩

/-- The product Gram matrix is a block. -/
theorem productGram_eq (G : Matrix (Fin 3) (Fin 3) ℝ) : productGram G = blockOne G := rfl

/-- The inverse of the product Gram matrix. -/
theorem inv_productGram {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.det ≠ 0) :
    (productGram G)⁻¹ = productGram G⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [productGram_eq, productGram_eq, blockOne_mul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hG)]
  ext a b
  cases a using Fin.cases <;> cases b using Fin.cases <;>
    simp [blockOne, Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, Fin.succ_inj]

variable (e : CylindricalEnd g g₃ collar T) {i : A₃.Index} {t : ℝ} (ht : t ∈ T) {x : Coord 3}
  (hx : x ∈ A₃.domain i)
include ht hx

/-- On an end twice the self-dual part of an alternating form has the time components
`β(∂ₜ, ·) + *β`. -/
theorem two_selfDual_end (β : FrameTwoForm A)
    (hβ : ∀ μ ν, β (e.index i) (timeCons t x) ν μ = -β (e.index i) (timeCons t x) μ ν)
    (μ : Fin 3) :
    (2 : ℝ) • selfDual g β (e.index i) (timeCons t x) 0 μ.succ =
      β (e.index i) (timeCons t x) 0 μ.succ +
        starTwo g₃ (fun j y a b => β (e.index j) (timeCons t y) a.succ b.succ) i x μ := by
  have hdet : (productGram (g₃.gram i x)).det = (g₃.gram i x).det := det_blockOne _
  simp only [selfDual, starTwo, e.gram_index i t ht x hx, hdet]
  simp only [Fin.sum_univ_succ (n := 3), productGram, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ,
    Pi.zero_apply, Finset.sum_const_zero, det_arrangement, zero_mul, mul_zero, zero_smul_end,
    add_zero, one_mul, zero_add]
  norm_num [arrangementSign, Fin.sum_univ_three, hβ (3 : Fin 4) 2, hβ (1 : Fin 4) 3,
    hβ (2 : Fin 4) 1, smul_add, smul_smul, show (1 + 1 : Fin 3) = 2 from rfl,
    show (1 + 2 : Fin 3) = 0 from rfl, show (2 + 1 : Fin 3) = 0 from rfl,
    show (2 + 2 : Fin 3) = 1 from rfl, show Fin.succ (2 : Fin 3) = 3 from rfl]
  module

variable (B u : FrameOneForm A)
  (hu : ∀ ν, DifferentiableAt ℝ (fun z => u (e.index i) z ν) (timeCons t x))
include hu

/-- For a connection without time component twice the self-dual part of the covariant derivative
of a 1-form is the time derivative of its spatial part plus the two blocks of the extended Hessian
on it. -/
theorem two_selfDual_covCurl_end (hB : B (e.index i) (timeCons t x) 0 = 0) (μ : Fin 3) :
    (2 : ℝ) • selfDual g (covCurl B u) (e.index i) (timeCons t x) 0 μ.succ =
      deriv (fun s => e.slice u s i x μ) t +
        starTwo g₃ (covCurl (e.slice B t) (e.slice u t)) i x μ -
          covDeriv (e.slice B t) (e.oneFormPath u t).1 i x μ := by
  rw [two_selfDual_end e ht hx _ (fun a b => by simp only [covCurl]; abel)]
  have hs : starTwo g₃ (fun j y a b => covCurl B u (e.index j) (timeCons t y) a.succ b.succ) i x μ =
      starTwo g₃ (covCurl (e.slice B t) (e.slice u t)) i x μ := by
    simp only [starTwo, covCurl, pderiv_succ (hu _)]
    rfl
  have h0 : covCurl B u (e.index i) (timeCons t x) 0 μ.succ =
      deriv (fun s => e.slice u s i x μ) t -
        covDeriv (e.slice B t) (e.oneFormPath u t).1 i x μ := by
    simp only [covCurl, covDeriv, CylindricalEnd.slice, CylindricalEnd.oneFormPath,
      pderiv_zero (hu _), pderiv_succ (hu _), hB]
    simp
    abel
  rw [hs, h0]
  abel

/-- For a connection without time component minus the adjoint is the time derivative of the time
part plus minus the adjoint on the slice. -/
theorem neg_covAdjoint_end (hT : IsOpen T) (hB : B (e.index i) (timeCons t x) 0 = 0) :
    -covAdjoint g B u (e.index i) (timeCons t x) =
      deriv (fun s => (e.oneFormPath u s).1 i x) t +
        -covAdjoint g₃ (e.slice B t) (e.slice u t) i x := by
  have hpos := (g₃.posDef_gram i x hx).det_pos
  have hz := mem_domain e ht hx
  have hne : ∀ {y}, y ∈ A₃.domain i → (g₃.gram i y).det ≠ 0 := fun hy =>
    (g₃.posDef_gram i _ hy).det_pos.ne'
  -- the raised components on the end
  have hr : ∀ s ∈ T, ∀ y ∈ A₃.domain i,
      raised g u (e.index i) 0 (timeCons s y) =
          Real.sqrt (g₃.gram i y).det • u (e.index i) (timeCons s y) 0 ∧
        ∀ k : Fin 3, raised g u (e.index i) k.succ (timeCons s y) =
          raised g₃ (e.slice u s) i k y := by
    intro s hs y hy
    have hdet : (productGram (g₃.gram i y)).det = (g₃.gram i y).det := det_blockOne _
    refine ⟨?_, fun k => ?_⟩ <;>
      simp only [raised, e.gram_index i s hs y hy, hdet, inv_productGram (hne hy)] <;>
      simp [productGram, Fin.sum_univ_succ (n := 3), CylindricalEnd.slice, zero_smul_end]
  -- they are differentiable
  have hd : ∀ ν, DifferentiableAt ℝ (raised g u (e.index i) ν) (timeCons t x) := fun ν => by
    have hn := (A.isOpen_domain (e.index i)).mem_nhds hz
    have hdet : ∀ F : Coord 4 → Matrix (Fin 4) (Fin 4) ℝ,
        (∀ p q, DifferentiableAt ℝ (fun z => F z p q) (timeCons t x)) →
          DifferentiableAt ℝ (fun z => (F z).det) (timeCons t x) := fun F hF => by
      simp only [Matrix.det_apply']
      fun_prop
    have hG : ∀ p q, DifferentiableAt ℝ (fun z => g.gram (e.index i) z p q) (timeCons t x) :=
      fun p q => ((g.contDiffOn_gram _ p q).contDiffAt hn).differentiableAt (by simp)
    have hp := ((g.posDef_gram _ _ hz).det_pos).ne'
    have hinv : ∀ p q, DifferentiableAt ℝ (fun z => (g.gram (e.index i) z)⁻¹ p q)
        (timeCons t x) := fun p q => by
      simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
        Matrix.adjugate_apply]
      refine ((hdet _ hG).inv hp).mul (hdet _ fun k l => ?_)
      by_cases hk : k = q
      · subst hk
        simp only [Matrix.updateRow_self]
        exact differentiableAt_const _
      · simp only [Matrix.updateRow_ne hk]
        exact hG k l
    exact ((hdet _ hG).sqrt hp).smul
      (DifferentiableAt.fun_sum fun ρ _ => (hinv ν ρ).smul (hu ρ))
  have h0 : pderiv 0 (raised g u (e.index i) 0) (timeCons t x) =
      Real.sqrt (g₃.gram i x).det • deriv (fun s => (e.oneFormPath u s).1 i x) t := by
    rw [pderiv_zero (hd 0)]
    have heq : (fun s => raised g u (e.index i) 0 (timeCons s x)) =ᶠ[𝓝 t]
        fun s => Real.sqrt (g₃.gram i x).det • u (e.index i) (timeCons s x) 0 := by
      filter_upwards [hT.mem_nhds ht] with s hs
      exact (hr s hs x hx).1
    rw [heq.deriv_eq]
    have hv : DifferentiableAt ℝ (fun s => u (e.index i) (timeCons s x) 0) t :=
      (hu 0).comp t (by
        simpa [timeCons] using (show DifferentiableAt ℝ (fun s => timeCons s x) t from
          differentiableAt_piLp 2 |>.2 fun k => by cases k using Fin.cases <;> simp [timeCons]))
    exact (hv.hasDerivAt.const_smul (Real.sqrt (g₃.gram i x).det)).deriv
  have hk : ∀ k : Fin 3, pderiv k.succ (raised g u (e.index i) k.succ) (timeCons t x) =
      pderiv k (raised g₃ (e.slice u t) i k) x := fun k => by
    rw [pderiv_succ (hd _)]
    have heq : (fun y => raised g u (e.index i) k.succ (timeCons t y)) =ᶠ[𝓝 x]
        raised g₃ (e.slice u t) i k := by
      filter_upwards [(A₃.isOpen_domain i).mem_nhds hx] with y hy
      exact (hr t ht y hy).2 k
    rw [pderiv, pderiv, heq.fderiv_eq]
  have hdet : (g.gram (e.index i) (timeCons t x)).det = (g₃.gram i x).det := by
    rw [e.gram_index i t ht x hx]
    exact det_blockOne _
  simp only [covAdjoint, neg_neg, hdet, Fin.sum_univ_succ (n := 3), h0, hk, (hr t ht x hx).2, hB]
  simp only [zero_mul, mul_zero, sub_zero, add_zero, smul_add, smul_smul,
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.2 hpos)]
  simp [CylindricalEnd.slice]

end FarTopology.Excision.EndOperators

end
