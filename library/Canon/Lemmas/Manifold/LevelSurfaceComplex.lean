/-
A regular level surface in space is a Riemann surface.
-/
import Canon.Lemmas.Manifold.SurfaceComplexStructure
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Regular level surfaces in space as Riemann surfaces

Let `f` be a smooth function on a three-dimensional space with a basis, and `U` an open set in
which the differential of `f` does not vanish at the zeros of `f`.  The zeros in `U` form a
Riemann surface, smoothly embedded, which is oriented by the basis and the direction in which `f`
increases.

## Main results

* `Manifold.exists_riemannSurface_regularLevel`.
-/

noncomputable section

open Set Filter Topology Module
open scoped Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The plane coordinates of a point of `ℝ × ℂ` and the three of `Fin 3 → ℝ`. -/
def planeTriple : (ℝ × ℂ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun q := ![q.1, q.2.re, q.2.im]
  invFun v := (v 0, ⟨v 1, v 2⟩)
  map_add' q q' := by ext i; fin_cases i <;> simp
  map_smul' c q := by ext i; fin_cases i <;> simp
  left_inv q := by simp
  right_inv v := by ext i; fin_cases i <;> simp

/-- The determinant of a linear map to `ℝ × ℂ` in the basis `b`. -/
def planeDet (b : Basis (Fin 3) ℝ E) (T : E →L[ℝ] ℝ × ℂ) : ℝ :=
  LinearMap.det ((b.equivFun.symm.toLinearMap ∘ₗ planeTriple.toLinearMap) ∘ₗ (T : E →ₗ[ℝ] ℝ × ℂ))

omit [FiniteDimensional ℝ E] in
theorem continuous_planeDet (b : Basis (Fin 3) ℝ E) : Continuous (planeDet b) := by
  let e : (ℝ × ℂ) →L[ℝ] E :=
    LinearMap.toContinuousLinearMap (b.equivFun.symm.toLinearMap ∘ₗ planeTriple.toLinearMap)
  have h : planeDet b = fun T => ContinuousLinearMap.det (e.comp T) := rfl
  rw [h]
  exact ContinuousLinearMap.continuous_det.comp (continuous_const.clm_comp continuous_id)

/-- A linear map to `ℝ × ℂ` with non-zero determinant is invertible. -/
theorem exists_equiv_of_planeDet_ne_zero (b : Basis (Fin 3) ℝ E) {T : E →L[ℝ] ℝ × ℂ}
    (h : planeDet b T ≠ 0) : ∃ T' : E ≃L[ℝ] ℝ × ℂ, (T' : E →L[ℝ] ℝ × ℂ) = T :=
  ⟨((LinearMap.equivOfDetNeZero _ h).trans
      (planeTriple.trans b.equivFun.symm).symm).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun v => planeTriple.injective (b.equivFun.symm.injective (by
      show b.equivFun.symm (planeTriple (((LinearMap.equivOfDetNeZero _ h).trans
        (planeTriple.trans b.equivFun.symm).symm) v)) = b.equivFun.symm (planeTriple (T v))
      exact (planeTriple.trans b.equivFun.symm).apply_symm_apply _))⟩

omit [FiniteDimensional ℝ E] in
/-- The triple of the plane determinant: its value on three vectors. -/
theorem planeDet_mul_det (b : Basis (Fin 3) ℝ E) (T : E →L[ℝ] ℝ × ℂ) (v : Fin 3 → E) :
    planeDet b T * b.det v = (Pi.basisFun ℝ (Fin 3)).det fun i => planeTriple (T (v i)) := by
  rw [planeDet, ← Basis.det_comp]
  have h : ∀ w : Fin 3 → E, b.det w =
      (Pi.basisFun ℝ (Fin 3)).det fun i => b.equivFun (w i) := fun w => by
    rw [Basis.det_apply, Basis.det_apply]
    rw [← Matrix.det_transpose]
    nth_rw 2 [← Matrix.det_transpose]
    congr 1
  rw [h]
  congr 1
  funext i
  exact b.equivFun.apply_symm_apply _

/-- A first coordinate `D ≠ 0` extends to linear coordinates of positive determinant. -/
theorem exists_planeDet_pos (b : Basis (Fin 3) ℝ E) {D : E →L[ℝ] ℝ} (hD : D ≠ 0) :
    ∃ L : E →L[ℝ] ℂ, 0 < planeDet b (D.prod L) := by
  obtain ⟨v, hv⟩ : ∃ v, D v = 1 := by
    obtain ⟨w, hw⟩ : ∃ w, D w ≠ 0 := by
      by_contra h
      exact hD (ContinuousLinearMap.ext fun w => not_not.1 fun h' => h ⟨w, h'⟩)
    exact ⟨(D w)⁻¹ • w, by simp [hw]⟩
  let K := LinearMap.ker (D : E →ₗ[ℝ] ℝ)
  have hK : finrank ℝ K = finrank ℝ ℂ := by
    have hsurj : Function.Surjective (D : E →ₗ[ℝ] ℝ) := fun r => ⟨r • v, by simp [hv]⟩
    have h1 := (D : E →ₗ[ℝ] ℝ).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self,
      finrank_eq_card_basis b] at h1
    simp [K, Complex.finrank_real_complex] at h1 ⊢
    omega
  let e : K ≃ₗ[ℝ] ℂ := LinearEquiv.ofFinrankEq K ℂ hK
  let pr : E →ₗ[ℝ] K :=
    ((LinearMap.id : E →ₗ[ℝ] E) - (D : E →ₗ[ℝ] ℝ).smulRight v).codRestrict K fun x => by
      simp [K, hv]
  let L : E →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (e.toLinearMap ∘ₗ pr)
  have hinj : Function.Injective (D.prod L) := by
    intro x y hxy
    have h1 : D x = D y := congrArg Prod.fst hxy
    have h2 : pr x = pr y := e.injective (congrArg Prod.snd hxy)
    have h3 := congrArg Subtype.val h2
    have h4 : x - D x • v = y - D y • v := h3
    rwa [h1, sub_left_inj] at h4
  have hne : planeDet b (D.prod L) ≠ 0 := fun h => by
    have hlt := LinearMap.bot_lt_ker_of_det_eq_zero h
    refine hlt.ne' (LinearMap.ker_eq_bot.2 ?_)
    exact (b.equivFun.symm.injective.comp planeTriple.injective).comp hinj
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨(Complex.conjCLE : ℂ →L[ℝ] ℂ).comp L, ?_⟩
    have hv3 := planeDet_mul_det b (D.prod L) b
    have hw3 := planeDet_mul_det b (D.prod ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp L)) b
    rw [b.det_self, mul_one] at hv3 hw3
    rw [hv3] at h
    rw [hw3]
    have e3 : ∀ w : Fin 3 → ℝ × ℂ,
        ((Pi.basisFun ℝ (Fin 3)).det fun i => planeTriple ((w i).1, (starRingEnd ℂ) (w i).2)) =
          -(Pi.basisFun ℝ (Fin 3)).det fun i => planeTriple (w i) := fun w => by
      rw [Basis.det_apply, Basis.det_apply, Matrix.det_fin_three, Matrix.det_fin_three]
      simp [planeTriple, Basis.toMatrix_apply]
      ring
    have := e3 fun i => D.prod L (b i)
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at this ⊢
    rw [this]
    exact neg_pos.2 h
  · exact ⟨L, h⟩

/-- The zeros of `f` in the open set `U`. -/
abbrev levelSurface (f : E → ℝ) (U : Set E) : Set E := {x | x ∈ U ∧ f x = 0}

/-- **A regular level surface in space is a Riemann surface**: its inclusion is a smooth
immersion, a map into it is smooth where it is smooth as a map into space, and a vector along
which `f` increases followed by the velocities of a complex coordinate is a positive triple. -/
theorem exists_riemannSurface_regularLevel (b : Basis (Fin 3) ℝ E) {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) {U : Set E} (hU : IsOpen U)
    (hreg : ∀ x ∈ U, f x = 0 → fderiv ℝ f x ≠ 0) :
    ∃ _ : ChartedSpace ℂ (levelSurface f U), RiemannSurface (levelSurface f U) ∧
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (Subtype.val : levelSurface f U → E) ∧
      (∀ z, Function.Injective
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (Subtype.val : levelSurface f U → E) z)) ∧
      (∀ z : levelSurface f U, ∀ Φ : ℂ →L[ℝ] E,
        Φ = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (Subtype.val : levelSurface f U → E) z →
        ∀ v, 0 < fderiv ℝ f z.1 v → 0 < b.det ![v, Φ 1, Φ Complex.I]) ∧
      ∀ z : levelSurface f U, ∃ g : E → ℂ, ContDiffAt ℝ ∞ g z.1 ∧
        ∀ᶠ q in 𝓝 z, chartAt ℂ z q = g q.1 := by
  classical
  set X := levelSurface f U with hX
  have hL : ∀ p : X, ∃ L : E →L[ℝ] ℂ, 0 < planeDet b ((fderiv ℝ f p.1).prod L) := fun p =>
    exists_planeDet_pos b (hreg p.1 p.2.1 p.2.2)
  choose L hLpos using hL
  set F : X → E → ℝ × ℂ := fun p x => (f x, L p x)
  have hFs : ∀ p, ContDiff ℝ ∞ (F p) := fun p => hf.prodMk (L p).contDiff
  have hFd : ∀ p x, fderiv ℝ (F p) x = (fderiv ℝ f x).prod (L p) := fun p x =>
    (((hf.differentiable (by simp)) x).hasFDerivAt.prodMk (L p).hasFDerivAt).fderiv
  -- coordinates of space near each point
  have hΦ : ∀ p : X, ∃ Φ : OpenPartialHomeomorph E (ℝ × ℂ), p.1 ∈ Φ.source ∧ Φ.source ⊆ U ∧
      (∀ x ∈ Φ.source, Φ x = F p x ∧ 0 < planeDet b (fderiv ℝ (F p) x)) ∧
      ContDiffOn ℝ ∞ Φ.symm Φ.target := fun p => by
    obtain ⟨T, hT⟩ := exists_equiv_of_planeDet_ne_zero b (hLpos p).ne'
    have hd : HasFDerivAt (F p) (T : E →L[ℝ] ℝ × ℂ) p.1 := by
      rw [hT, ← hFd]
      exact ((hFs p).differentiable (by simp) p.1).hasFDerivAt
    set Φ₀ := ((hFs p).contDiffAt (x := p.1)).toOpenPartialHomeomorph (F p) hd (by simp)
    set W : Set E := U ∩ {x | 0 < planeDet b (fderiv ℝ (F p) x)}
    have hW : IsOpen W := hU.inter (isOpen_lt continuous_const
      ((continuous_planeDet b).comp ((hFs p).continuous_fderiv (by simp))))
    refine ⟨Φ₀.restrOpen W hW, ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source _ hd _, p.2.1,
      by simpa [hFd] using hLpos p⟩, fun x hx => hx.2.1, fun x hx => ⟨rfl, hx.2.2⟩, ?_⟩
    intro w hw
    have hx := (Φ₀.restrOpen W hW).map_target hw
    obtain ⟨T', hT'⟩ := exists_equiv_of_planeDet_ne_zero b hx.2.2.ne'
    refine ((Φ₀.restrOpen W hW).contDiffAt_symm hw (f₀' := T') ?_ ?_).contDiffWithinAt
    · rw [hT']
      exact ((hFs p).differentiable (by simp) _).hasFDerivAt
    · exact (hFs p).contDiffAt
  choose Φ hΦp hΦU hΦF hΦs using hΦ
  have hzero : ∀ p, ∀ w : ℂ, ((0 : ℝ), w) ∈ (Φ p).target → (Φ p).symm (0, w) ∈ X := fun p w hw =>
    ⟨hΦU p ((Φ p).map_target hw), by
      have h := congrArg Prod.fst ((Φ p).right_inv hw)
      rwa [(hΦF p _ ((Φ p).map_target hw)).1] at h⟩
  have hval : ∀ p, ∀ q : X, q.1 ∈ (Φ p).source → Φ p q.1 = (0, L p q.1) := fun p q hq => by
    rw [(hΦF p _ hq).1]
    show (f q.1, L p q.1) = _
    rw [q.2.2]
  -- charts of the surface
  let c : X → OpenPartialHomeomorph X ℂ := fun p =>
    { toFun := fun q => L p q.1
      invFun := fun w => if h : ((0 : ℝ), w) ∈ (Φ p).target then ⟨_, hzero p w h⟩ else p
      source := {q | q.1 ∈ (Φ p).source}
      target := {w | ((0 : ℝ), w) ∈ (Φ p).target}
      map_source' := fun q hq => by
        have h := (Φ p).map_source hq
        rwa [hval p q hq] at h
      map_target' := fun w hw => by
        simp only [mem_ofPred_eq, dif_pos (show ((0 : ℝ), w) ∈ (Φ p).target from hw)]
        exact (Φ p).map_target hw
      left_inv' := fun q hq => by
        have h := (Φ p).map_source hq
        rw [hval p q hq] at h
        simp only [dif_pos h]
        exact Subtype.ext (by simp only [← hval p q hq, (Φ p).left_inv hq])
      right_inv' := fun w hw => by
        simp only [dif_pos (show ((0 : ℝ), w) ∈ (Φ p).target from hw)]
        have h := (Φ p).right_inv hw
        rw [(hΦF p _ ((Φ p).map_target hw)).1] at h
        exact congrArg Prod.snd h
      open_source := (Φ p).open_source.preimage continuous_subtype_val
      open_target := (Φ p).open_target.preimage (Continuous.prodMk_right 0)
      continuousOn_toFun := ((L p).continuous.comp continuous_subtype_val).continuousOn
      continuousOn_invFun := by
        rw [IsInducing.subtypeVal.continuousOn_iff]
        refine ((Φ p).continuousOn_symm.comp (Continuous.prodMk_right (0 : ℝ)).continuousOn
          fun w hw => hw).congr fun w hw => ?_
        simp [dif_pos (show ((0 : ℝ), w) ∈ (Φ p).target from hw)] }
  have hcinv : ∀ p, ∀ w ∈ (c p).target, ((c p).symm w).1 = (Φ p).symm (0, w) := fun p w hw =>
    show Subtype.val (if h : ((0 : ℝ), w) ∈ (Φ p).target then
      (⟨_, hzero p w h⟩ : X) else p) = _ by
      rw [dif_pos (show ((0 : ℝ), w) ∈ (Φ p).target from hw)]
  have hinvs : ∀ p, ContDiffOn ℝ ∞ (fun w => ((c p).symm w).1) (c p).target := fun p =>
    ((hΦs p).comp (contDiff_prodMk_right (0 : ℝ)).contDiffOn fun w hw => hw).congr (hcinv p)
  have hsmooth : ∀ p q, ContDiffOn ℝ ∞ (c q ∘ (c p).symm) ((c p).symm.trans (c q)).source :=
    fun p q => (L q).contDiff.comp_contDiffOn ((hinvs p).mono fun w hw => hw.1)
  -- the derivative of the inverse of a chart
  have hD : ∀ p, ∀ w ∈ (c p).target, ∀ v : ℂ,
      fderiv ℝ (F p) ((c p).symm w).1 (fderiv ℝ (fun w => ((c p).symm w).1) w v) = (0, v) := by
    intro p w hw v
    have hd := ((hinvs p).contDiffAt ((c p).open_target.mem_nhds hw)).differentiableAt (by simp)
    have he : (fun w => F p ((c p).symm w).1) =ᶠ[𝓝 w] fun w => ((0 : ℝ), w) := by
      filter_upwards [(c p).open_target.mem_nhds hw] with u hu
      exact Prod.ext ((c p).symm u).2.2 ((c p).right_inv hu)
    have h1 := (((hFs p).differentiable (by simp) _).hasFDerivAt.comp w hd.hasFDerivAt).unique
      ((hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) w).congr_of_eventuallyEq he)
    exact ContinuousLinearMap.ext_iff.1 h1 v
  have htriple : ∀ p, ∀ w ∈ (c p).target, ∀ (u : E) (z₁ z₂ : ℂ),
      let d := fderiv ℝ (fun w => ((c p).symm w).1) w
      planeDet b (fderiv ℝ (F p) ((c p).symm w).1) * b.det ![u, d z₁, d z₂] =
        fderiv ℝ f ((c p).symm w).1 u * (z₁.re * z₂.im - z₁.im * z₂.re) := by
    intro p w hw u z₁ z₂ d
    rw [planeDet_mul_det, Basis.det_apply, Matrix.det_fin_three]
    simp only [Basis.toMatrix_apply, Pi.basisFun_repr, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, d, hD p w hw]
    simp only [planeTriple, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, hFd,
      ContinuousLinearMap.prod_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hpd : ∀ p, ∀ x : X, x.1 ∈ (Φ p).source → 0 < planeDet b (fderiv ℝ (F p) x.1) :=
    fun p x hx => (hΦF p _ hx).2
  have hup : ∀ p, ∀ x : X, x.1 ∈ (Φ p).source → ∃ u, fderiv ℝ f x.1 u = 1 := fun p x hx => by
    obtain ⟨T, hT⟩ := exists_equiv_of_planeDet_ne_zero b (hpd p x hx).ne'
    refine ⟨T.symm (1, 0), ?_⟩
    have h := congrArg (fun S : E →L[ℝ] ℝ × ℂ => (S (T.symm (1, 0))).1) hT
    simpa [hFd] using h.symm
  have hdet : ∀ p q, ∀ w ∈ ((c p).symm.trans (c q)).source,
      0 < (fderiv ℝ (c q ∘ (c p).symm) w).det := by
    intro p q w hw
    set x := (c p).symm w
    have hxp : x ∈ (c p).source := (c p).map_target hw.1
    have hxq : x ∈ (c q).source := hw.2
    have hwq : c q x ∈ (c q).target := (c q).map_source hxq
    have hqx : (c q).symm (c q x) = x := (c q).left_inv hxq
    obtain ⟨u, hu⟩ := hup q x hxq
    set d := fderiv ℝ (fun w => ((c p).symm w).1) w
    set d' := fderiv ℝ (fun w => ((c q).symm w).1) (c q x)
    set S := fderiv ℝ (c q ∘ (c p).symm) w
    have hchain : ∀ v, d v = d' (S v) := by
      intro v
      have h1 := ((hsmooth p q).contDiffAt
        ((OpenPartialHomeomorph.open_source _).mem_nhds hw)).differentiableAt (by simp)
      have h2 : DifferentiableAt ℝ (fun w => ((c q).symm w).1) ((c q ∘ (c p).symm) w) :=
        ((hinvs q).contDiffAt ((c q).open_target.mem_nhds hwq)).differentiableAt (by simp)
      have he : (fun w => ((c q).symm w).1) ∘ (c q ∘ (c p).symm) =ᶠ[𝓝 w]
          fun w => ((c p).symm w).1 := by
        filter_upwards [(OpenPartialHomeomorph.open_source _).mem_nhds hw] with y hy
        exact congrArg Subtype.val ((c q).left_inv hy.2)
      have h := (h2.hasFDerivAt.comp w h1.hasFDerivAt).congr_of_eventuallyEq he.symm
      show fderiv ℝ (fun w => ((c p).symm w).1) w v = _
      rw [h.fderiv]
      rfl
    have e1 := htriple p w hw.1 u 1 Complex.I
    have e2 := htriple q (c q x) hwq u (S 1) (S Complex.I)
    simp only [hqx, hu] at e1 e2
    rw [show fderiv ℝ f ((c p).symm w).1 u = 1 from hu] at e1
    simp only [Complex.one_re, Complex.I_im, Complex.one_im, zero_mul, sub_zero,
      mul_one, one_mul] at e1 e2
    have hdetS : S.det = (S 1).re * (S Complex.I).im - (S 1).im * (S Complex.I).re := by
      show LinearMap.det (S : ℂ →ₗ[ℝ] ℂ) = _
      rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI]
      ring
    rw [hdetS]
    have h1 := hpd p x hxp
    have h2 := hpd q x hxq
    have h3 : 0 < b.det ![u, d 1, d Complex.I] := pos_of_mul_pos_right (by rw [e1]; norm_num) h1.le
    have e3 : planeDet b (fderiv ℝ (F q) x.1) * b.det ![u, d 1, d Complex.I] =
        (S 1).re * (S Complex.I).im - (S 1).im * (S Complex.I).re := by
      rw [hchain 1, hchain Complex.I]
      exact e2
    rw [← e3]
    exact mul_pos h2 h3
  have : LocallyCompactSpace X := by
    refine IsLocallyClosed.locallyCompactSpace ?_
    exact ⟨U, {x | f x = 0}, hU, isClosed_eq hf.continuous continuous_const, rfl⟩
  have : SecondCountableTopology E := secondCountable_of_proper
  have : SigmaCompactSpace X := inferInstance
  obtain ⟨cs, hR, hcs⟩ := exists_riemannSurface_of_positiveCharts c (fun p => hΦp p) hsmooth hdet
  refine ⟨cs, hR, ?_⟩
  have hsrc : ∀ x : X, ∀ᶠ z in 𝓝 (chartAt ℂ x x), z ∈ (chartAt ℂ x).target ∧
      (chartAt ℂ x).symm z ∈ (c x).source := fun x => by
    refine Filter.Eventually.and ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x)) ?_
    exact ((chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x)).eventually
      ((c x).open_source.mem_nhds (by
        rw [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]; exact hΦp x))
  have hkey : ∀ x : X, chartAt ℂ x x ∈ ((chartAt ℂ x).symm.trans (c x)).source := fun x =>
    ⟨mem_chart_target ℂ x, by
      show (chartAt ℂ x).symm (chartAt ℂ x x) ∈ (c x).source
      rw [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
      exact hΦp x⟩
  -- the inclusion read in the chart at a point
  have hread : ∀ x : X, (fun z => ((chartAt ℂ x).symm z).1) =ᶠ[𝓝 (chartAt ℂ x x)]
      (fun w => ((c x).symm w).1) ∘ (c x ∘ (chartAt ℂ x).symm) := fun x => by
    filter_upwards [hsrc x] with z hz
    exact (congrArg Subtype.val ((c x).left_inv hz.2)).symm
  have hB : ∀ x : X, ContDiffAt ℝ ∞ (c x ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := fun x =>
    ((hcs x x).2.1).contDiffAt ((OpenPartialHomeomorph.open_source _).mem_nhds (hkey x))
  have hBx : ∀ x : X, (c x ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) = c x x := fun x => by
    simp [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
  have hvalat : ∀ x : X, ContDiffAt ℝ ∞ (fun z => ((chartAt ℂ x).symm z).1) (chartAt ℂ x x) :=
    fun x => (ContDiffAt.comp (g := fun w => ((c x).symm w).1) _
      (by rw [hBx]; exact (hinvs x).contDiffAt ((c x).open_target.mem_nhds
        ((c x).map_source (hΦp x)))) (hB x)).congr_of_eventuallyEq (hread x)
  have hmd : ∀ x : X, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (Subtype.val : X → E) x ∧
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (Subtype.val : X → E) x =
        fderiv ℝ (fun z => ((chartAt ℂ x).symm z).1) (chartAt ℂ x x) := fun x => by
    have h : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (Subtype.val : X → E) x := by
      rw [mdifferentiableAt_iff]
      refine ⟨continuous_subtype_val.continuousAt, ?_⟩
      have he : ∀ y : E, chartAt E x.1 y = y := fun y => rfl
      simpa [Function.comp_def, he] using
        ((hvalat x).differentiableAt (by simp)).differentiableWithinAt
    refine ⟨h, ?_⟩
    have he : ∀ y : E, chartAt E x.1 y = y := fun y => rfl
    simp [mfderiv, h, Function.comp_def, he]
    rfl
  -- the linear change between the two charts
  have hJ : ∀ x : X, 0 < (fderiv ℝ (c x ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)).det := fun x => by
    have hz : c x x ∈ ((c x).symm.trans (chartAt ℂ x)).source :=
      ⟨(c x).map_source (hΦp x), by simp [(c x).left_inv (hΦp x)]⟩
    have hA := ((hcs x x).1.contDiffAt ((OpenPartialHomeomorph.open_source _).mem_nhds hz))
      |>.differentiableAt (by simp)
    have hA' : DifferentiableAt ℝ (chartAt ℂ x ∘ (c x).symm)
        ((c x ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)) := by rwa [hBx]
    have he : (chartAt ℂ x ∘ (c x).symm) ∘ (c x ∘ (chartAt ℂ x).symm) =ᶠ[𝓝 (chartAt ℂ x x)]
        id := by
      filter_upwards [hsrc x] with w hw
      simp [(c x).left_inv hw.2, (chartAt ℂ x).right_inv hw.1]
    have h := (hA'.hasFDerivAt.comp _ ((hB x).differentiableAt (by simp)).hasFDerivAt).unique
      ((hasFDerivAt_id (chartAt ℂ x x)).congr_of_eventuallyEq he)
    rw [hBx] at h
    have hm : (fderiv ℝ (chartAt ℂ x ∘ (c x).symm) (c x x)).det *
        (fderiv ℝ (c x ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)).det = 1 := by
      have h' := congrArg ContinuousLinearMap.det h
      simp only [ContinuousLinearMap.det] at h' ⊢
      rw [← LinearMap.det_comp]
      simpa using h'
    have hp := (hcs x x).2.2 _ hz
    by_contra hle
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hp.le (not_lt.1 hle)]
  have hfact : ∀ x : X, ∀ v, fderiv ℝ (fun z => ((chartAt ℂ x).symm z).1) (chartAt ℂ x x) v =
      fderiv ℝ (fun w => ((c x).symm w).1) (c x x)
        (fderiv ℝ (c x ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) v) := fun x v => by
    have h1 : DifferentiableAt ℝ (fun w => ((c x).symm w).1)
        ((c x ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)) := by
      rw [hBx]
      exact ((hinvs x).contDiffAt ((c x).open_target.mem_nhds
        ((c x).map_source (hΦp x)))).differentiableAt (by simp)
    have h := (h1.hasFDerivAt.comp _ ((hB x).differentiableAt (by simp)).hasFDerivAt)
      |>.congr_of_eventuallyEq (hread x)
    rw [h.fderiv, hBx]
    rfl
  have hpos : ∀ x : X, ∀ v, 0 < fderiv ℝ f x.1 v →
      0 < b.det ![v, fderiv ℝ (fun z => ((chartAt ℂ x).symm z).1) (chartAt ℂ x x) 1,
        fderiv ℝ (fun z => ((chartAt ℂ x).symm z).1) (chartAt ℂ x x) Complex.I] := by
    intro x v hv
    set J := fderiv ℝ (c x ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)
    have e := htriple x (c x x) ((c x).map_source (hΦp x)) v (J 1) (J Complex.I)
    simp only [(c x).left_inv (hΦp x), J, ← hfact] at e
    have hdetS : J.det = (J 1).re * (J Complex.I).im - (J 1).im * (J Complex.I).re := by
      show LinearMap.det (J : ℂ →ₗ[ℝ] ℂ) = _
      rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI]
      ring
    have hp := mul_pos hv (hdetS ▸ hJ x)
    exact pos_of_mul_pos_right (e ▸ hp) (hpd x x (hΦp x)).le
  refine ⟨fun x => ?_, fun x => ?_, fun x Ψ hΨ v hv => ?_, fun x => ?_⟩
  · rw [contMDiffAt_iff]
    refine ⟨continuous_subtype_val.continuousAt, ?_⟩
    have he : ∀ y : E, chartAt E x.1 y = y := fun y => rfl
    simpa [Function.comp_def, he] using (hvalat x).contDiffWithinAt (s := univ)
  · rw [(hmd x).2]
    show Function.Injective (fderiv ℝ (fun z => ((chartAt ℂ x).symm z).1) (chartAt ℂ x x))
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [hfact] at hv
    have h := hD x (c x x) ((c x).map_source (hΦp x))
      (fderiv ℝ (c x ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) v)
    rw [hv, map_zero] at h
    have h2 : fderiv ℝ (c x ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) v = 0 :=
      (congrArg Prod.snd h).symm
    exact (LinearMap.equivOfDetNeZero _ (hJ x).ne').injective (h2.trans (map_zero _).symm)
  · rw [hΨ, (hmd x).2]
    exact hpos x v hv
  · refine ⟨fun y => (chartAt ℂ x ∘ (c x).symm) (L x y), ?_, ?_⟩
    · have hz : L x x.1 ∈ ((c x).symm.trans (chartAt ℂ x)).source :=
        ⟨(c x).map_source (hΦp x), by
          show (c x).symm (c x x) ∈ (chartAt ℂ x).source
          rw [(c x).left_inv (hΦp x)]; exact mem_chart_source ℂ x⟩
      exact ((hcs x x).1.contDiffAt ((OpenPartialHomeomorph.open_source _).mem_nhds hz)).comp _
        (L x).contDiff.contDiffAt
    · filter_upwards [(c x).open_source.mem_nhds (hΦp x)] with q hq
      show _ = chartAt ℂ x ((c x).symm (c x q))
      rw [(c x).left_inv hq]

omit [FiniteDimensional ℝ E] in
/-- A map into a regular level surface is smooth when it is smooth as a map into space. -/
theorem contMDiff_levelSurface {f : E → ℝ} {U : Set E} [ChartedSpace ℂ (levelSurface f U)]
    (hchart : ∀ z : levelSurface f U, ∃ g : E → ℂ, ContDiffAt ℝ ∞ g z.1 ∧
      ∀ᶠ q in 𝓝 z, chartAt ℂ z q = g q.1)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {H : Type*} [TopologicalSpace H]
    {J : ModelWithCorners ℝ G H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    {φ : N → levelSurface f U} (hφ : ContMDiff J 𝓘(ℝ, E) ∞ fun n => (φ n).1) :
    ContMDiff J 𝓘(ℝ, ℂ) ∞ φ := by
  intro n
  obtain ⟨g, hg, he⟩ := hchart (φ n)
  have hc : ContinuousAt φ n := (continuous_induced_rng.2 hφ.continuous).continuousAt
  rw [contMDiffAt_iff_target]
  refine ⟨hc, ?_⟩
  have h := hg.contMDiffAt.comp n (hφ n)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hc.eventually he] with m hm
  simpa using hm

end Manifold
