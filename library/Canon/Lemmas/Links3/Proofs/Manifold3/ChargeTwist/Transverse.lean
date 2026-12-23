import Canon.Lemmas.Links3.Proofs.Manifold3.ChargeTwist.Vectors
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ScaledTubes

/-!
# The zeros of the twisted transverse field

Off its core a new solid torus of a surgery is a tube of the link with the two circles exchanged.
The zeros of the twisted transverse field are therefore parallels of the components, and the field,
read in space, turns positively about them when they are run in the right sense.

## Main results

* `Published3.Links.ChargeTwist.differential_exterior_tube`: the vectors of a tube in the new solid
  torus.
* `Published3.Links.ChargeTwist.exists_transverse`: the transverse field turns about its zeros.
-/

noncomputable section

open Set Function Filter Topology Canon
open scoped Manifold ContDiff Real

namespace Published3.Links.ChargeTwist

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {L : Link} {o : ManifoldOrientation (𝓡 3) M}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- The point of a logarithmic curve in a disc. -/
theorem exp_mul_unitPoint (r a x : ℝ) (β : ℂ) :
    Complex.exp ((x : ℂ) * β) * ((r : ℂ) * unitPoint a) =
      ((Real.exp (x * β.re) * r : ℝ) : ℂ) * unitPoint (a + x * (β.im / (2 * π))) := by
  rw [unitPoint_add]
  have h1 : unitPoint (x * (β.im / (2 * π))) = Complex.exp ((x * β.im : ℝ) * Complex.I) := by
    rw [unitPoint, Circle.coe_exp]
    congr 3
    field_simp
  rw [h1]
  conv_lhs => rw [← Complex.re_add_im β]
  rw [mul_add, Complex.exp_add]
  push_cast
  ring_nf

omit [IsManifold (𝓡 3) ∞ M] in
/-- Two maps that agree along two curves carry their velocities to one vector. -/
theorem differential_eq_of_curves {f : EuclideanSpace ℝ (Fin 3) → M} {s : ℝ × ℂ → M}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {l : ℝ → ℝ × ℂ} {y γ' : EuclideanSpace ℝ (Fin 3)}
    {p l' : ℝ × ℂ} (hf : MDifferentiableAt (𝓡 3) (𝓡 3) f y)
    (hs : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) s p) (hγ0 : γ 0 = y) (hl0 : l 0 = p)
    (hγ : HasDerivAt γ γ' 0) (hl : HasDerivAt l l' 0) (he : ∀ x, f (γ x) = s (l x)) :
    differential (𝓡 3) (𝓡 3) f y γ' = differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) s p l' := by
  subst hγ0 hl0
  have h1 := hf.hasMFDerivAt.comp (0 : ℝ) hγ.hasFDerivAt.hasMFDerivAt
  have h2 := hs.hasMFDerivAt.comp (0 : ℝ) hl.hasFDerivAt.hasMFDerivAt
  rw [show f ∘ γ = s ∘ l from funext he] at h1
  have h3 : mfderiv (𝓡 3) (𝓡 3) f (γ 0) ((1 : ℝ) • γ') =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) s (l 0) ((1 : ℝ) • l') :=
    congrArg (fun D => D (1 : ℝ)) (hasMFDerivAt_unique h1 h2)
  rwa [one_smul, one_smul] at h3

/-- A vector of a tube off its core is carried by the surgery map to a vector of the new solid
torus: the two circles are exchanged. -/
theorem differential_exterior_tube (g : L.IsSurgeryGluing o τ ψ σ) (i : Fin L.numComponents)
    (a u : ℝ) {r : ℝ} (hr : 0 < r) (α : ℝ) (β : ℂ) :
    differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (τ i (u, r * unitPoint a))
        (fderiv ℝ (τ i) (u, r * unitPoint a) (α, β * (r * unitPoint a))) =
      differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) (a, r * unitPoint u)
        (β.im / (2 * π), (β.re + 2 * π * α * Complex.I) * (r * unitPoint u)) := by
  have hz : (r : ℂ) * unitPoint a ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _)
  have hf := g.isLocalDiffeomorphAt_exterior (g.tubes.apply_notMem_image (m := i) u hz)
  set k : ℝ → ℝ × ℂ := fun x => (u + x * α, Complex.exp ((x : ℂ) * β) * (r * unitPoint a))
  set l : ℝ → ℝ × ℂ := fun x => (a + x * (β.im / (2 * π)),
    Complex.exp ((x : ℂ) * (β.re + 2 * π * α * Complex.I)) * (r * unitPoint u))
  have hk0 : k 0 = (u, r * unitPoint a) := by simp [k]
  have hl0 : l 0 = (a, r * unitPoint u) := by simp [l]
  have hexp : ∀ (γ c : ℂ), HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * γ) * c) (γ * c) 0 :=
    fun γ c => by
      have h1 := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const γ).cexp).mul_const c
      exact h1.congr_deriv (by simp)
  have hlin : ∀ b c : ℝ, HasDerivAt (fun x : ℝ => b + x * c) c 0 := fun b c => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add b
  have hk : HasDerivAt k (α, β * (r * unitPoint a)) 0 := (hlin _ _).prodMk (hexp _ _)
  have hl : HasDerivAt l (β.im / (2 * π), (β.re + 2 * π * α * Complex.I) * (r * unitPoint u)) 0 :=
    (hlin _ _).prodMk (hexp _ _)
  have he : (ψ ∘ toSphereThree) ∘ (τ i ∘ k) = σ i ∘ l := by
    funext x
    simp only [comp_apply, k, l, exp_mul_unitPoint]
    have h1 : (β.re + 2 * π * α * Complex.I : ℂ).re = β.re := by simp
    have h2 : (β.re + 2 * π * α * Complex.I : ℂ).im / (2 * π) = α := by
      simp
    rw [h1, h2]
    exact (g.gluing i _ _ _ (by positivity)).symm
  have hτ : HasDerivAt (τ i ∘ k) (fderiv ℝ (τ i) (u, r * unitPoint a)
      (α, β * (r * unitPoint a))) 0 := by
    have h := ((g.tubes.smooth i).differentiable (by simp) (k 0)).hasFDerivAt.comp_hasDerivAt 0 hk
    rwa [hk0] at h
  exact differential_eq_of_curves (hf.contMDiffAt.mdifferentiableAt (by simp))
    ((g.solid_localDiffeomorph i _).contMDiffAt.mdifferentiableAt (by simp))
    (congrArg (τ i) hk0) hl0 hτ hl (congrFun he)

/-- A map is differentiable at a point of a chart if it is so in the chart. -/
theorem hasFDerivAt_of_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : E → F} {f' : E ≃L[ℝ] F} {p : E}
    (hf : HasStrictFDerivAt f (f' : E →L[ℝ] F) p) {W : F → G} {D : E →L[ℝ] G}
    (hW : HasFDerivAt (W ∘ f) D p) :
    HasFDerivAt W (D.comp (f'.symm : F →L[ℝ] E)) (f p) := by
  have h1 : HasFDerivAt (hf.localInverse f f' p) (f'.symm : F →L[ℝ] E) (f p) :=
    hf.to_localInverse.hasFDerivAt
  have h2 : hf.localInverse f f' p (f p) = p := hf.localInverse_apply_image
  rw [← h2] at hW
  refine (hW.comp (f p) h1).congr_of_eventuallyEq ?_
  filter_upwards [hf.eventually_right_inverse] with y hy
  simp [hy]

/-- The triple product of combinations of three vectors. -/
theorem tripleProduct_comb (e₀ e₁ e₂ : EuclideanSpace ℝ (Fin 3)) (x y z : ℝ × ℂ) :
    tripleProduct (x.1 • e₀ + x.2.re • e₁ + x.2.im • e₂) (y.1 • e₀ + y.2.re • e₁ + y.2.im • e₂)
        (z.1 • e₀ + z.2.re • e₁ + z.2.im • e₂) =
      (x.1 * (y.2.re * z.2.im - y.2.im * z.2.re) - x.2.re * (y.1 * z.2.im - y.2.im * z.1) +
        x.2.im * (y.1 * z.2.re - y.2.re * z.1)) * tripleProduct e₀ e₁ e₂ := by
  simp [tripleProduct, Matrix.det_fin_three]
  ring

/-- The triple product of the images of three vectors of the coordinates of a tube. -/
theorem tripleProduct_map (D : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (x y z : ℝ × ℂ) :
    tripleProduct (D x) (D y) (D z) =
      (x.1 * (y.2.re * z.2.im - y.2.im * z.2.re) - x.2.re * (y.1 * z.2.im - y.2.im * z.1) +
        x.2.im * (y.1 * z.2.re - y.2.re * z.1)) *
        tripleProduct (D (1, 0)) (D (0, 1)) (D (0, Complex.I)) := by
  have h : ∀ x : ℝ × ℂ, D x = x.1 • D (1, 0) + x.2.re • D (0, 1) + x.2.im • D (0, Complex.I) :=
    fun x => by
      rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
      congr 1
      simp
  rw [h x, h y, h z, tripleProduct_comb]

/-- The coordinates of a vector of a tube off its core. -/
def discEquiv {z : ℂ} (hz : z ≠ 0) : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    ((ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 z hz)).restrictScalars ℝ)

/-- The map of these coordinates. -/
theorem discEquiv_apply {z : ℂ} (hz : z ≠ 0) (p : ℝ × ℂ) : discEquiv hz p = (p.1, p.2 * z) := by
  simp [discEquiv]

/-- At a point where it vanishes the transverse field turns positively about a parallel of the
core, run forwards or backwards. -/
theorem exists_transverse (g : L.IsSurgeryGluing o τ ψ σ) {i : Fin L.numComponents}
    (hpos : tubeSign (τ i) = 1) {m : ℤ} {κ : ℝ} (hκ : 0 < κ * m) {b : ℝ}
    (hb : unitPoint (2 * (m * b)) = -1) {v w : ∀ x : M, TangentSpace (𝓡 3) x}
    (hv : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 5 / 4 → (v (σ i p) : EuclideanSpace ℝ (Fin 3)) =
      -differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (1, 0))
    (hw : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 5 / 4 → (w (σ i p) : EuclideanSpace ℝ (Fin 3)) =
      differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (discVector m p))
    (u : ℝ) {z : ℂ} (hz : z = ((9 / 8 : ℝ) : ℂ) * unitPoint b) :
    ∃ (v₀ : EuclideanSpace ℝ (Fin 3)) (W : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (τ i (u, z)) v₀ =
        (v (ψ (toSphereThree (τ i (u, z)))) : EuclideanSpace ℝ (Fin 3)) ∧
      (∀ᶠ y in 𝓝 (τ i (u, z)), differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) y (W y) =
        (w (ψ (toSphereThree y)) : EuclideanSpace ℝ (Fin 3))) ∧
      DifferentiableAt ℝ W (τ i (u, z)) ∧
      ∀ a c, 0 < tripleProduct (κ • fderiv ℝ (τ i) (u, z) (1, 0)) a c →
        0 < tripleProduct v₀ (fderiv ℝ W (τ i (u, z)) a) (fderiv ℝ W (τ i (u, z)) c) := by
  have hz0 : z ≠ 0 := by
    rw [hz]
    exact mul_ne_zero (by norm_num) (Circle.coe_ne_zero _)
  have hoff : τ i (u, z) ∉ L.image := g.tubes.apply_notMem_image u hz0
  have hn : ‖((9 / 8 : ℝ) : ℂ) * unitPoint u‖ ≤ 5 / 4 := by
    rw [norm_mul, unitPoint, Circle.norm_coe, Complex.norm_real, mul_one,
      Real.norm_of_nonneg (by norm_num)]
    norm_num
  set D := fderiv ℝ (τ i) (u, z) with hD
  let W := pullVector (ψ ∘ toSphereThree) w
  -- the chart
  let q : ℝ × ℂ → ℝ × ℂ := fun p => (p.1, Complex.exp p.2 * z)
  have hq0 : q (u, 0) = (u, z) := by simp [q]
  have hqs : HasStrictFDerivAt q (discEquiv hz0 : ℝ × ℂ →L[ℝ] ℝ × ℂ) (u, 0) := by
    refine (hasStrictFDerivAt_fst.prodMk
      ((hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ)).cexp.mul_const z)).congr_fderiv ?_
    ext p <;> simp [discEquiv_apply, mul_comm]
  let D' := (LinearEquiv.ofBijective D.toLinearMap
    (g.tubes.deriv_bijective i _)).toContinuousLinearEquiv
  have hD' : (D' : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) = D := ContinuousLinearMap.ext fun _ => rfl
  have hT : HasStrictFDerivAt (τ i ∘ q)
      ((discEquiv hz0).trans D' : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (u, 0) := by
    have h1 : HasStrictFDerivAt (τ i) D (q (u, 0)) := by
      rw [hq0]
      exact (g.tubes.smooth i).contDiffAt.hasStrictFDerivAt (by simp)
    exact (h1.comp (u, 0) hqs).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  -- the transverse field in the chart
  have hWq : W ∘ (τ i ∘ q) =ᶠ[𝓝 (u, 0)] fun p => fderiv ℝ (τ i) (q p)
      ((unwinding m b p.2).im / (2 * π), ((unwinding m b p.2).re : ℂ) * (q p).2) := by
    have hc : ContinuousAt (fun p : ℝ × ℂ => Real.exp p.2.re * (9 / 8)) (u, 0) := by fun_prop
    filter_upwards [hc.eventually_lt (g := fun _ => 5 / 4) continuousAt_const
      (by simp; norm_num)] with p hp
    have h1 : (q p).2 = ((Real.exp p.2.re * (9 / 8) : ℝ) : ℂ) *
        unitPoint (b + p.2.im / (2 * π)) := by
      have h2 := exp_mul_unitPoint (9 / 8) b 1 p.2
      simp only [Complex.ofReal_one, one_mul] at h2
      rw [← h2, ← hz]
    have hr : 0 < Real.exp p.2.re * (9 / 8) := by positivity
    have h3 : q p = (p.1, ((Real.exp p.2.re * (9 / 8) : ℝ) : ℂ) *
        unitPoint (b + p.2.im / (2 * π))) := Prod.ext rfl h1
    have hne : (q p).2 ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) hz0
    refine pullVector_eq_of_differential
      (g.isLocalDiffeomorphAt_exterior (g.tubes.apply_notMem_image (m := i) p.1 hne)) ?_
    set r := Real.exp p.2.re * (9 / 8)
    set a := b + p.2.im / (2 * π)
    have hr' : ‖(r : ℂ) * unitPoint p.1‖ = r := by
      rw [norm_mul, unitPoint, Circle.norm_coe, Complex.norm_real, mul_one,
        Real.norm_of_nonneg hr.le]
    have h4 := hw (a, (r : ℂ) * unitPoint p.1) (hr'.le.trans hp.le)
    rw [discVector_of_le' (hr'.le.trans hp.le)] at h4
    simp only [hr'] at h4
    have h5 := differential_exterior_tube g i a p.1 hr ((unwinding m b p.2).im / (2 * π))
      ((unwinding m b p.2).re : ℂ)
    have h6 : ∀ q' : ℝ × ℂ, q' = (p.1, (r : ℂ) * unitPoint a) →
        differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (τ i q') (fderiv ℝ (τ i) q'
          ((unwinding m b p.2).im / (2 * π), ((unwinding m b p.2).re : ℂ) * q'.2)) =
        (w (ψ (toSphereThree (τ i q'))) : EuclideanSpace ℝ (Fin 3)) := by
      rintro _ rfl
      rw [h5, ← g.gluing i a p.1 r hr, h4]
      congr 2
      · simp
      · congr 1
        rw [Complex.ofReal_re]
        push_cast
        rw [show (2 * π * ((unwinding m b p.2).im / (2 * π)) : ℂ) = (unwinding m b p.2).im by
          field_simp, Complex.re_add_im]
        simp [unwinding, r, a]
    exact h6 _ h3
  let F' : ℝ × ℂ →L[ℝ] ℝ × ℂ := (((2 * π)⁻¹ • Complex.imCLM.comp ((unwindingDeriv m).comp
    (ContinuousLinearMap.snd ℝ ℝ ℂ))).prod
      (z • (Complex.ofRealCLM.comp Complex.reCLM).comp ((unwindingDeriv m).comp
        (ContinuousLinearMap.snd ℝ ℝ ℂ))))
  have hWd : HasFDerivAt (W ∘ (τ i ∘ q)) (D.comp F') (u, 0) := by
    refine HasFDerivAt.congr_of_eventuallyEq ?_ hWq
    have h1 : HasFDerivAt (fun p : ℝ × ℂ => unwinding m b p.2)
        ((unwindingDeriv m).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (u, 0) :=
      HasFDerivAt.comp (u, (0 : ℂ)) (g := unwinding m b) (hasFDerivAt_unwinding hb) hasFDerivAt_snd
    have h2 : HasFDerivAt (fun p : ℝ × ℂ => ((unwinding m b p.2).im / (2 * π),
        ((unwinding m b p.2).re : ℂ) * (q p).2)) F' (u, 0) := by
      have h3 := (Complex.imCLM.hasFDerivAt.comp (u, (0 : ℂ)) h1).mul_const (2 * π)⁻¹
      have h4 := ((Complex.ofRealCLM.comp Complex.reCLM).hasFDerivAt.comp (u, (0 : ℂ)) h1).mul
        (hasFDerivAt_snd.comp (u, (0 : ℂ)) hqs.hasFDerivAt)
      refine (h3.prodMk h4).congr_fderiv ?_
      ext p <;> simp [F', q, unwinding_zero hb, mul_comm]
    have h5 : DifferentiableAt ℝ (fun p => fderiv ℝ (τ i) (q p)) (u, 0) :=
      (((g.tubes.smooth i).fderiv_right (m := 1) (by norm_cast)).differentiable (by simp) _).comp _
        hqs.hasFDerivAt.differentiableAt
    refine (h5.hasFDerivAt.clm_apply h2).congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
    simp only [unwinding_zero hb, hq0]
    simp
    rw [show ((0, 0) : ℝ × ℂ) = 0 from rfl, map_zero, add_zero]
  have hWD := hasFDerivAt_of_comp hT hWd
  rw [show (τ i ∘ q) (u, 0) = τ i (u, z) from congrArg (τ i) hq0] at hWD
  have hWy : ∀ x : ℝ × ℂ, fderiv ℝ W (τ i (u, z)) (D (x.1, x.2 * z)) =
      D (-(m * x.2.im) / (2 * π), (-(9 * x.2.re) : ℝ) * z) := by
    intro x
    have h1 : D (x.1, x.2 * z) = (discEquiv hz0).trans D' x := by
      rw [ContinuousLinearEquiv.trans_apply, discEquiv_apply]
      rfl
    rw [hWD.fderiv, h1]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
    congr 1
    simp [F', unwindingDeriv_apply]
    exact ⟨by field_simp, by ring⟩
  refine ⟨D (0, -(2 * π * Complex.I) * z), W, ?_, ?_, hWD.differentiableAt, fun a c hac => ?_⟩
  · have h1 := differential_exterior_tube g i b u (r := 9 / 8) (by norm_num) 0
      (-(2 * π * Complex.I))
    rw [← hz] at h1
    refine h1.trans ?_
    have h2 : ψ (toSphereThree (τ i (u, z))) = σ i (b, ((9 / 8 : ℝ) : ℂ) * unitPoint u) := by
      rw [hz]
      exact (g.gluing i b u (9 / 8) (by norm_num)).symm
    show _ = (v (ψ (toSphereThree (τ i (u, z)))) : EuclideanSpace ℝ (Fin 3))
    rw [h2, hv _ hn, ← map_neg]
    congr 1
    simp
  · filter_upwards [L.isCompact_image.isClosed.isOpen_compl.mem_nhds hoff] with y hy
    exact differential_pullVector (g.isLocalDiffeomorphAt_exterior hy)
  · have hJ := (g.tubes.tubeSign_mul_tripleProduct_pos i (u, z)).2
    rw [hpos, one_mul, ← hD] at hJ
    have hsurj : ∀ a, ∃ x : ℝ × ℂ, a = D (x.1, x.2 * z) := fun a => by
      obtain ⟨x, rfl⟩ := ((discEquiv hz0).trans D').surjective a
      refine ⟨x, ?_⟩
      rw [ContinuousLinearEquiv.trans_apply, discEquiv_apply]
      rfl
    obtain ⟨x, rfl⟩ := hsurj a
    obtain ⟨y, rfl⟩ := hsurj c
    rw [← map_smul, tripleProduct_map] at hac
    rw [hWy, hWy, tripleProduct_map]
    have h1 : 0 < κ ^ 2 * (m * ((z.re ^ 2 + z.im ^ 2) * (x.2.re * y.2.im - x.2.im * y.2.re) *
        tripleProduct (D (1, 0)) (D (0, 1)) (D (0, Complex.I)))) := by
      refine (mul_pos hκ hac).trans_eq ?_
      simp
      ring
    refine (mul_pos (by norm_num : (0 : ℝ) < 9)
      (pos_of_mul_pos_right h1 (sq_nonneg κ))).trans_eq ?_
    simp
    field_simp
    ring

end Published3.Links.ChargeTwist
