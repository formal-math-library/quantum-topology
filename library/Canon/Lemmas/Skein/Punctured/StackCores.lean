/-
The product of the classes of two curves of the once-punctured torus as a link with two cores.
-/
import Canon.Lemmas.Skein.Punctured.Product
import Canon.Lemmas.Skein.Fibred.Cores
import Canon.Lemmas.Skein.TorusCrossing

/-!
# The product of two curves of the once-punctured torus as a link with two cores

The product of the classes of two simple closed curves of the once-punctured torus, in the skein
algebra, is the class of the framed link made of a vertical band over the first curve placed
above a vertical band over the second.  This file presents that link by a family of two bands
and shows that the shadows of its two cores are regular as soon as the two curves are
transverse, so that the crossings of the product can be resolved one at a time.

## Main results

* `Skein.Fibred.IsFibreChart.mfderiv_shadow_apply_one`: the velocity of the shadow of a curve
  is the image, under the differential of the inverse of the chart of the base, of the velocity
  of the shadow read in the chart.
* `Skein.Punctured.stackBand`, `Skein.Punctured.stackCore`: the two bands of a product and their
  cores, over the curves covered by two curves `c₁`, `c₂` of the plane.
* `Skein.Punctured.exists_framedLink_stackBand`: the two bands sweep out a framed link whose
  class is the product of the classes of the two curves.
* `Skein.Punctured.isCoreSystem_stackCore`: the two cores form a core system.
* `Skein.Punctured.isRegularOver_stackCore`: the shadows of the two cores are regular if the
  velocities of the lifts are linearly independent wherever the two curves meet.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F]
  {p : M → F} {o : Manifold.Orientation I M}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-- The velocity of the shadow of a curve is the image, under the differential of the inverse of
the chart of the base, of the velocity of the shadow read in the chart. -/
theorem IsFibreChart.mfderiv_shadow_apply_one (h : IsFibreChart o p e ψ)
    (hp : ContMDiff I J ∞ p) {σ : ℝ → M} (hσ : ContMDiff 𝓘(ℝ, ℝ) I ∞ σ)
    (hint : ∀ t, I.IsInteriorPoint (σ t)) {t : ℝ} (hsrc : p (σ t) ∈ e.source) :
    (mfderiv 𝓘(ℝ, ℝ) J (fun t => p (σ t)) t (1 : ℝ) : E') =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J e.symm (e (p (σ t)))
        (deriv (fun t => e (p (σ t))) t) := by
  have hr : σ t ∈ Set.range ψ := h.mem_range (σ t) (hint t) hsrc
  obtain ⟨hΓ, -⟩ := h.deriv_chart_shadow (e := e) (p := p) hσ.contMDiffAt hr
  have hpc : Continuous fun t => p (σ t) := (hp.comp hσ).continuous
  have hev : ∀ᶠ t' in 𝓝 t, p (σ t') ∈ e.source :=
    hpc.continuousAt.eventually (e.open_source.mem_nhds hsrc)
  have hevr : ∀ᶠ t' in 𝓝 t, σ t' ∈ Set.range ψ := by
    filter_upwards [hev] with t' ht'
    exact h.mem_range (σ t') (hint t') ht'
  have hγeq : (fun t => e (p (σ t))) =ᶠ[𝓝 t]
      fun t => Reidemeister.shadowL (fibreInv ψ (σ t)) := by
    filter_upwards [hevr] with t' ht'
    exact h.chart_proj_fibreInv ht'
  have hγd : DifferentiableAt ℝ (fun t => e (p (σ t))) t := by
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hγeq
    exact Reidemeister.shadowL.differentiableAt.comp t (hΓ.differentiableAt (by simp))
  have hW : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ e.symm := h.contMDiff_symm hp
  have hceq : (fun t => p (σ t)) =ᶠ[𝓝 t] e.symm ∘ fun t => e (p (σ t)) := by
    filter_upwards [hev] with t' ht'
    exact (e.left_inv ht').symm
  have hcomp : mfderiv 𝓘(ℝ, ℝ) J (e.symm ∘ fun t => e (p (σ t))) t =
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J e.symm (e (p (σ t)))).comp
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun t => e (p (σ t))) t) :=
    mfderiv_comp t (hW.mdifferentiable (by simp) _) hγd.mdifferentiableAt
  rw [hceq.mfderiv_eq, hcomp, mfderiv_eq_fderiv]
  show mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J e.symm (e (p (σ t)))
      (fderiv ℝ (fun t => e (p (σ t))) t 1) = _
  rw [fderiv_apply_one_eq_deriv]
  rfl

end Skein.Fibred

namespace Skein.Punctured

open Skein.TorusProductToSum Set

/-! ### Velocities of the curves covered by lifted curves -/

/-- The velocity of the curve of the punctured torus covered by the curve `c` of the plane, at
the parameter `s`, as a vector of the model space of the surface. -/
def projVelocity (c : ℝ → ℝ × ℝ) (s : ℝ) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
  mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (fun s => proj (c s)) s (1 : ℝ)

/-- The velocity of the curve covered by a lifted curve is the image of the velocity of the lift
under the differential of the covering of the torus. -/
theorem projVelocity_eq {c : ℝ → ℝ × ℝ} (hc : ContDiff ℝ ∞ c)
    (h : ∀ s, c s ∉ lattice) (s : ℝ) :
    projVelocity c s =
      mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) SmoothCover.torus ((2 * Real.pi) • c s)
        ((2 * Real.pi) • deriv c s) := by
  unfold projVelocity
  have hg : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (fun s => proj (c s)) s :=
    (contMDiff_proj_comp hc.contMDiff h).mdifferentiableAt (by simp)
  have hval : MDifferentiableAt ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1))
      (Subtype.val : Surface.puncturedTorus → Circle × Circle) (proj (c s)) :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have h1 : mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (fun s => pexp (c s)) s =
      mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (fun s => proj (c s)) s := by
    have he : (fun s => pexp (c s)) = Subtype.val ∘ fun s => proj (c s) :=
      funext fun s => (coe_proj_of_notMem (h s)).symm
    rw [he, mfderiv_comp s hval hg, Manifold.mfderiv_opens_subtype_val]
    exact ContinuousLinearMap.id_comp _
  have hd : DifferentiableAt ℝ (fun s => (2 * Real.pi) • c s) s :=
    (hc.differentiable (by simp) s).fun_const_smul _
  have h2 : mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (fun s => pexp (c s)) s =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) SmoothCover.torus ((2 * Real.pi) • c s)).comp
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s => (2 * Real.pi) • c s) s) :=
    mfderiv_comp s (Cover.mdifferentiableAt_torus _) hd.mdifferentiableAt
  rw [← h1, h2, mfderiv_eq_fderiv]
  show mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) SmoothCover.torus ((2 * Real.pi) • c s)
      (fderiv ℝ (fun s => (2 * Real.pi) • c s) s 1) = _
  rw [fderiv_apply_one_eq_deriv, deriv_fun_const_smul _ (hc.differentiable (by simp) s)]

/-- The differential of the covering of the torus does not change under the translations by
the vectors of the lattice `2πℤ × 2πℤ`. -/
theorem mfderiv_torus_add_apply (q : ℝ × ℝ) {l : ℝ × ℝ} (hl : l ∈ lattice) (v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) SmoothCover.torus (q + (2 * Real.pi) • l) v :
        EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) SmoothCover.torus q v := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hf : (fun x : ℝ × ℝ => SmoothCover.torus (x + (2 * Real.pi) • l)) = SmoothCover.torus := by
    funext x
    have e1 : x + (2 * Real.pi) • l = (2 * Real.pi) • ((2 * Real.pi)⁻¹ • x + l) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hpi, one_smul]
    have e2 : x = (2 * Real.pi) • ((2 * Real.pi)⁻¹ • x) := by
      rw [smul_smul, mul_inv_cancel₀ hpi, one_smul]
    have e3 : pexp ((2 * Real.pi)⁻¹ • x + l) = pexp ((2 * Real.pi)⁻¹ • x) :=
      Cover.pexp_eq_pexp_iff.2 (by rwa [add_sub_cancel_left])
    calc SmoothCover.torus (x + (2 * Real.pi) • l) = pexp ((2 * Real.pi)⁻¹ • x + l) := by
          rw [e1]; rfl
      _ = pexp ((2 * Real.pi)⁻¹ • x) := e3
      _ = SmoothCover.torus x := by rw [pexp, ← e2]
  have hadd : DifferentiableAt ℝ (fun x : ℝ × ℝ => x + (2 * Real.pi) • l) q :=
    differentiableAt_id.add_const _
  have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1))
      (SmoothCover.torus ∘ fun x : ℝ × ℝ => x + (2 * Real.pi) • l) q =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) SmoothCover.torus (q + (2 * Real.pi) • l)).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun x : ℝ × ℝ => x + (2 * Real.pi) • l) q) :=
    mfderiv_comp q (Cover.mdifferentiableAt_torus _) hadd.mdifferentiableAt
  have hid : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun x : ℝ × ℝ => x + (2 * Real.pi) • l) q =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    rw [mfderiv_eq_fderiv, fderiv_add_const]
    exact fderiv_fun_id
  have hcomp' : (SmoothCover.torus ∘ fun x : ℝ × ℝ => x + (2 * Real.pi) • l) =
      SmoothCover.torus := hf
  rw [hid, hcomp'] at hcomp
  rw [hcomp]
  rfl

/-- **Transverse lifts cover transverse curves.**  If two lifted curves pass through points
which differ by a lattice vector with linearly independent velocities, the velocities of the
curves which they cover are linearly independent at the common point. -/
theorem eq_zero_of_smul_projVelocity_add {c c' : ℝ → ℝ × ℝ} (hc : ContDiff ℝ ∞ c)
    (hc' : ContDiff ℝ ∞ c') (h : ∀ s, c s ∉ lattice) (h' : ∀ s, c' s ∉ lattice) {s s' : ℝ}
    (hl : c s - c' s' ∈ lattice)
    (hdet : (deriv c s).1 * (deriv c' s').2 - (deriv c s).2 * (deriv c' s').1 ≠ 0) {a b : ℝ}
    (hab : a • projVelocity c s + b • projVelocity c' s' = 0) :
    a = 0 ∧ b = 0 := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  rw [projVelocity_eq hc h s, projVelocity_eq hc' h' s'] at hab
  have hq : (2 * Real.pi) • c s = (2 * Real.pi) • c' s' + (2 * Real.pi) • (c s - c' s') := by
    rw [← smul_add, add_sub_cancel]
  rw [hq, mfderiv_torus_add_apply _ hl] at hab
  obtain ⟨T, hT⟩ : ∃ T : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
      T = mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) SmoothCover.torus ((2 * Real.pi) • c' s') :=
    ⟨_, rfl⟩
  have hab' : a • T ((2 * Real.pi) • deriv c s) + b • T ((2 * Real.pi) • deriv c' s') = 0 := by
    rw [hT]
    exact hab
  have hlin : T (a • ((2 * Real.pi) • deriv c s) + b • ((2 * Real.pi) • deriv c' s')) = 0 := by
    rw [map_add, T.map_smul a, T.map_smul b]
    exact hab'
  have hinj : Function.Injective T := by
    rw [hT]
    exact (Cover.bijective_mfderiv_torus ((2 * Real.pi) • c' s')).1
  have hz : a • ((2 * Real.pi) • deriv c s) + b • ((2 * Real.pi) • deriv c' s') = 0 :=
    hinj (hlin.trans (map_zero T).symm)
  have h1 : a * (deriv c s).1 + b * (deriv c' s').1 = 0 := by
    have := congrArg Prod.fst hz
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at this
    have h3 : 2 * Real.pi * (a * (deriv c s).1 + b * (deriv c' s').1) = 0 := by linarith
    exact (mul_eq_zero.1 h3).resolve_left hpi
  have h2 : a * (deriv c s).2 + b * (deriv c' s').2 = 0 := by
    have := congrArg Prod.snd hz
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero] at this
    have h3 : 2 * Real.pi * (a * (deriv c s).2 + b * (deriv c' s').2) = 0 := by linarith
    exact (mul_eq_zero.1 h3).resolve_left hpi
  constructor
  · have h3 : a * ((deriv c s).1 * (deriv c' s').2 - (deriv c s).2 * (deriv c' s').1) = 0 := by
      linear_combination (deriv c' s').2 * h1 - (deriv c' s').1 * h2
    exact (mul_eq_zero.1 h3).resolve_right hdet
  · have h3 : b * ((deriv c s).1 * (deriv c' s').2 - (deriv c s).2 * (deriv c' s').1) = 0 := by
      linear_combination (deriv c s).1 * h2 - (deriv c s).2 * h1
    exact (mul_eq_zero.1 h3).resolve_right hdet

/-! ### The two bands of a product -/

/-- The height of the upper core of a product: the middle of the heights `exp (-1)`, `exp 1`. -/
def stackHeight : ℝ :=
  (Real.exp 1 + Real.exp (-1)) / 2

/-- The half-height of the bands of a product. -/
def stackRadius : ℝ :=
  (Real.exp 1 - Real.exp (-1)) / 2

/-- The half-height of the bands of a product is positive. -/
theorem stackRadius_pos : 0 < stackRadius := by
  have h : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.2 (by norm_num)
  unfold stackRadius
  linarith

/-- The half-height of the bands of a product is less than the height of the upper core, so
the two bands lie at different heights. -/
theorem stackRadius_lt_stackHeight : stackRadius < stackHeight := by
  have h := Real.exp_pos (-1)
  unfold stackRadius stackHeight
  linarith

/-- The two vertical bands of the product of the curves covered by `c₁` and `c₂`: the band over
the first curve at the heights between `exp (-1)` and `exp 1`, the band over the second at the
heights between `-exp 1` and `-exp (-1)`. -/
def stackBand (c₁ c₂ : ℝ → ℝ × ℝ) (i : Fin 2) : ℝ × ℝ → Surface.puncturedTorus × ℝ :=
  verticalBand (fun s => proj ((![c₁, c₂] : Fin 2 → ℝ → ℝ × ℝ) i s))
    (fun _ => (![stackHeight, -stackHeight] : Fin 2 → ℝ) i) stackRadius

/-- The cores of the two bands of the product of the curves covered by `c₁` and `c₂`: the first
curve at the height `stackHeight`, the second at the height `-stackHeight`. -/
def stackCore (c₁ c₂ : ℝ → ℝ × ℝ) (i : Fin 2) : ℝ → Surface.puncturedTorus × ℝ :=
  liftCore ((![c₁, c₂] : Fin 2 → ℝ → ℝ × ℝ) i)
    fun _ => (![stackHeight, -stackHeight] : Fin 2 → ℝ) i

/-- The cores of the two bands of a product. -/
theorem stackBand_apply_zero (c₁ c₂ : ℝ → ℝ × ℝ) (i : Fin 2) (s : ℝ) :
    stackBand c₁ c₂ i (s, 0) = stackCore c₁ c₂ i s := by
  simp [stackBand, stackCore, liftCore, verticalBand]

section
variable {c₁ c₂ : ℝ → ℝ × ℝ} {w₁ w₂ : ℤ × ℤ}

/-- Each of two lifts of simple closed curves is the lift of a simple closed curve. -/
theorem isPLoop_cons (h₁ : IsPLoop c₁ w₁) (h₂ : IsPLoop c₂ w₂) (i : Fin 2) :
    IsPLoop ((![c₁, c₂] : Fin 2 → ℝ → ℝ × ℝ) i) ((![w₁, w₂] : Fin 2 → ℤ × ℤ) i) := by
  fin_cases i
  · exact h₁
  · exact h₂

/-- The two vertical bands of a product form a family of bands. -/
theorem isBandFamily_stackBand (h₁ : IsPLoop c₁ w₁) (h₂ : IsPLoop c₂ w₂) :
    IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (stackBand c₁ c₂) := by
  have hw := isPLoop_cons h₁ h₂
  refine isBandFamily_verticalBand_const (m := ![stackHeight, -stackHeight])
    (r := fun _ => stackRadius) (fun _ => stackRadius_pos) (fun i => (hw i).contMDiff_proj)
    (fun i s => (hw i).proj_add_one s) (fun i t h0 => ?_) (fun i t t' h => ?_)
    (fun i j hij _ => ?_) (fun _ _ => BoundarylessManifold.isInteriorPoint)
  · have h1 := (hw i).injective_mfderiv_proj t
    rw [h0] at h1
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (h1 rfl)
  · exact (hw i).2.2.2.2 t t' ((proj_eq_proj_iff ((hw i).2.2.2.1 t) ((hw i).2.2.2.1 t')).1 h)
  · have hlt := stackRadius_lt_stackHeight
    have hpos := stackRadius_pos
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, sub_neg_eq_add]
      rw [abs_of_pos (by linarith)]
      linarith
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [abs_of_neg (by linarith)]
      linarith
    · exact absurd rfl hij

/-- The two vertical bands of a product sweep out the band over the first curve at the heights
between `exp (-1)` and `exp 1` and the band over the second curve at the heights between
`-exp 1` and `-exp (-1)`. -/
theorem bandSet_stackBand (c₁ c₂ : ℝ → ℝ × ℝ) :
    bandSet (stackBand c₁ c₂) =
      pSet ![c₁] ×ˢ Icc (Real.exp (-1)) (Real.exp 1) ∪
        pSet ![c₂] ×ˢ Icc (-Real.exp 1) (-Real.exp (-1)) := by
  have h := bandSet_verticalBand_const
    (fun i s => proj ((![c₁, c₂] : Fin 2 → ℝ → ℝ × ℝ) i s)) ![stackHeight, -stackHeight]
    (r := fun _ => stackRadius) fun _ => stackRadius_pos
  have hb : stackBand c₁ c₂ = fun i => verticalBand
      (fun s => proj ((![c₁, c₂] : Fin 2 → ℝ → ℝ × ℝ) i s))
      (fun _ => (![stackHeight, -stackHeight] : Fin 2 → ℝ) i) stackRadius := rfl
  rw [hb, h]
  have e1 : stackHeight - stackRadius = Real.exp (-1) := by
    unfold stackHeight stackRadius
    ring
  have e2 : stackHeight + stackRadius = Real.exp 1 := by
    unfold stackHeight stackRadius
    ring
  have e3 : -stackHeight - stackRadius = -Real.exp 1 := by
    unfold stackHeight stackRadius
    ring
  have e4 : -stackHeight + stackRadius = -Real.exp (-1) := by
    unfold stackHeight stackRadius
    ring
  ext x
  simp only [mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mem_union, pSet, e1, e2, e3, e4]
  rw [iUnion_const, iUnion_const]

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- **The product of two curves as a link with two cores.**  The product of the classes of the
curves covered by `c₁` and `c₂` is the class of a framed link swept out by the two vertical bands
of the product. -/
theorem exists_framedLink_stackBand (h₁ : IsPLoop c₁ w₁) (h₂ : IsPLoop c₂ w₂) :
    ∃ L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (Surface.puncturedTorus × ℝ),
      (L : Set (Surface.puncturedTorus × ℝ)) = bandSet (stackBand c₁ c₂) ∧
      SkeinModule.mk (thickenedOrientation o') R A L =
        pClass o' R A ![c₁] * pClass o' R A ![c₂] := by
  have hL : ∀ {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ}, IsPLoop c w →
      ((FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (pSet ![c] ×ˢ Icc (-1 : ℝ) 1) :
        FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (Surface.puncturedTorus × ℝ)) :
          Set (Surface.puncturedTorus × ℝ)) = pSet ![c] ×ˢ Icc (-1 : ℝ) 1 := fun hc =>
    FramedLink.coe_ofSet ⟨1, _, isBandFamily_verticalBand_proj (isPMulti_single hc),
      (bandSet_verticalBand_proj _).symm⟩
  refine ⟨(FramedLink.ofSet _ (pSet ![c₁] ×ˢ Icc (-1 : ℝ) 1)).stack
    (FramedLink.ofSet _ (pSet ![c₂] ×ˢ Icc (-1 : ℝ) 1)), ?_, ?_⟩
  · rw [FramedLink.coe_stack, hL h₁, hL h₂, prodMap_image_prod, prodMap_image_prod, image_id,
      image_id, Height.image_up_Icc, Height.image_down_Icc, bandSet_stackBand, neg_neg]
  · rw [pClass_eq_mk_ofSet, pClass_eq_mk_ofSet, SkeinAlgebra.mk_mul_mk]

/-- The cores of the two bands of a product form a core system. -/
theorem isCoreSystem_stackCore (h₁ : IsPLoop c₁ w₁) (h₂ : IsPLoop c₂ w₂) :
    Fibred.IsCoreSystem (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (stackCore c₁ c₂) := by
  have h := Fibred.isCoreSystem_of_isBandFamily (isBandFamily_stackBand h₁ h₂)
  have e : (fun i s => stackBand c₁ c₂ i (s, 0)) = stackCore c₁ c₂ :=
    funext fun i => funext fun s => stackBand_apply_zero c₁ c₂ i s
  rwa [e] at h

/-- **The shadows of the two cores of a product are regular** if the two curves are transverse:
wherever two points of the lifts differ by a lattice vector, the velocities of the lifts are
linearly independent. -/
theorem isRegularOver_stackCore (h₁ : IsPLoop c₁ w₁) (h₂ : IsPLoop c₂ w₂)
    (htr : ∀ s s', c₁ s - c₂ s' ∈ lattice →
      (deriv c₁ s).1 * (deriv c₂ s').2 - (deriv c₁ s).2 * (deriv c₂ s').1 ≠ 0) :
    Fibred.IsRegularOver (thickenedOrientation o')
      (Prod.fst : Surface.puncturedTorus × ℝ → Surface.puncturedTorus) (stackCore c₁ c₂)
      univ := by
  have hw := isPLoop_cons h₁ h₂
  have hc := isCoreSystem_stackCore h₁ h₂
  have hself : ∀ (i : Fin 2) (s s' : ℝ),
      proj ((![c₁, c₂] : Fin 2 → ℝ → ℝ × ℝ) i s) = proj ((![c₁, c₂] : Fin 2 → ℝ → ℝ × ℝ) i s') →
        ∃ k : ℤ, s' = s + k := fun i s s' h =>
    (hw i).2.2.2.2 s s' ((proj_eq_proj_iff ((hw i).2.2.2.1 s) ((hw i).2.2.2.1 s')).1 h)
  have hfst : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡 1)) ∞
      (Prod.fst : Surface.puncturedTorus × ℝ → Surface.puncturedTorus) := contMDiff_fst
  -- the velocity of a shadow, read in a chart of the base
  have hvel : ∀ (e : OpenPartialHomeomorph Surface.puncturedTorus (EuclideanSpace ℝ (Fin 2)))
      (ψ : EuclideanSpace ℝ (Fin 3) → Surface.puncturedTorus × ℝ),
      Fibred.IsFibreChart (thickenedOrientation o') Prod.fst e ψ → ∀ (i : Fin 2) (t : ℝ),
      (stackCore c₁ c₂ i t).1 ∈ e.source →
      projVelocity ((![c₁, c₂] : Fin 2 → ℝ → ℝ × ℝ) i) t =
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ((𝓡 1).prod (𝓡 1)) e.symm
          (e (stackCore c₁ c₂ i t).1) (deriv (fun t => e (stackCore c₁ c₂ i t).1) t) :=
    fun e ψ h i t hsrc => h.mfderiv_shadow_apply_one hfst (hc.1 i) (hc.2.2.2.2 i) hsrc
  have hne0 : ∀ (i : Fin 2) (t : ℝ), projVelocity ((![c₁, c₂] : Fin 2 → ℝ → ℝ × ℝ) i) t ≠ 0 :=
    fun i t h0 => (one_ne_zero : (1 : ℝ) ≠ 0)
      ((hw i).injective_mfderiv_proj t (h0.trans (map_zero _).symm))
  have hcongr : ∀ (e : OpenPartialHomeomorph Surface.puncturedTorus (EuclideanSpace ℝ (Fin 2)))
      {x y : EuclideanSpace ℝ (Fin 2)}, x = y → ∀ v : EuclideanSpace ℝ (Fin 2),
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ((𝓡 1).prod (𝓡 1)) e.symm x v :
          EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) =
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ((𝓡 1).prod (𝓡 1)) e.symm y v := by
    rintro e x _ rfl v
    rfl
  refine ⟨fun e ψ h i t _ hsrc h0 => ?_, fun e ψ h i j t t' _ hsrc hij hne => ?_,
    fun i j k t t' t'' _ hij hjk => ?_⟩
  · -- the velocity of a shadow does not vanish
    refine hne0 i t ?_
    rw [hvel e ψ h i t hsrc]
    exact (congrArg _ h0).trans (map_zero _)
  · -- the velocities at a crossing are independent
    have hsrc' : (stackCore c₁ c₂ j t').1 ∈ e.source := hij ▸ hsrc
    have hvi := hvel e ψ h i t hsrc
    have hvj := (hvel e ψ h j t' hsrc').trans (hcongr e (congrArg e hij.symm) _)
    obtain ⟨W, hW⟩ : ∃ W : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
        W = mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ((𝓡 1).prod (𝓡 1)) e.symm
          (e (stackCore c₁ c₂ i t).1) := ⟨_, rfl⟩
    have hvi' : projVelocity ((![c₁, c₂] : Fin 2 → ℝ → ℝ × ℝ) i) t =
        W (deriv (fun t => e (stackCore c₁ c₂ i t).1) t) := by rw [hW]; exact hvi
    have hvj' : projVelocity ((![c₁, c₂] : Fin 2 → ℝ → ℝ × ℝ) j) t' =
        W (deriv (fun t => e (stackCore c₁ c₂ j t).1) t') := by rw [hW]; exact hvj
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have hsum : a • projVelocity ((![c₁, c₂] : Fin 2 → ℝ → ℝ × ℝ) i) t +
        b • projVelocity ((![c₁, c₂] : Fin 2 → ℝ → ℝ × ℝ) j) t' = 0 := by
      rw [hvi', hvj', ← W.map_smul, ← W.map_smul, ← map_add]
      exact (congrArg W hab).trans (map_zero W)
    have hij' : proj ((![c₁, c₂] : Fin 2 → ℝ → ℝ × ℝ) i t) =
        proj ((![c₁, c₂] : Fin 2 → ℝ → ℝ × ℝ) j t') := hij
    fin_cases i <;> fin_cases j
    · exact absurd ⟨rfl, hself 0 t t' hij'⟩ hne
    · have hl : c₁ t - c₂ t' ∈ lattice :=
        (proj_eq_proj_iff (h₁.2.2.2.1 t) (h₂.2.2.2.1 t')).1 hij'
      exact eq_zero_of_smul_projVelocity_add h₁.1 h₂.1 h₁.2.2.2.1 h₂.2.2.2.1 hl (htr t t' hl) hsum
    · have hl : c₁ t' - c₂ t ∈ lattice :=
        (proj_eq_proj_iff (h₁.2.2.2.1 t') (h₂.2.2.2.1 t)).1 hij'.symm
      have hsum' : b • projVelocity c₁ t' + a • projVelocity c₂ t = 0 := by
        rw [add_comm]
        exact hsum
      exact (eq_zero_of_smul_projVelocity_add h₁.1 h₂.1 h₁.2.2.2.1 h₂.2.2.2.1 hl (htr t' t hl)
        hsum').symm
    · exact absurd ⟨rfl, hself 1 t t' hij'⟩ hne
  · -- three parameter points on two curves: two of them lie on the same curve
    have hij' : proj ((![c₁, c₂] : Fin 2 → ℝ → ℝ × ℝ) i t) =
        proj ((![c₁, c₂] : Fin 2 → ℝ → ℝ × ℝ) j t') := hij
    have hjk' : proj ((![c₁, c₂] : Fin 2 → ℝ → ℝ × ℝ) j t') =
        proj ((![c₁, c₂] : Fin 2 → ℝ → ℝ × ℝ) k t'') := hjk
    by_cases h1 : i = j
    · subst h1
      exact Or.inl ⟨rfl, hself i t t' hij'⟩
    · by_cases h2 : j = k
      · subst h2
        exact Or.inr (Or.inl ⟨rfl, hself j t' t'' hjk'⟩)
      · have h3 : i = k := by omega
        subst h3
        exact Or.inr (Or.inr ⟨rfl, hself i t t'' (hij'.trans hjk')⟩)

end

end Skein.Punctured
