import Canon.Other.Proofs.Lemmas.FiniteType.PositiveTriple
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FlatUnknotField
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FlatUnknotLocus
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedUnknotZero

/-!
# The index of the transverse field on the product of the circle and the two-sphere

The values of the fields on the new solid torus and the index of the transverse field at its circle
of zeros in the exterior of the unknot.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Real Function Filter

namespace Canon.CircleSurgery


/-- A curve in space is differentiable with the derivatives of its coordinates. -/
lemma hasDerivAt_of_coords {f : ℝ → EuclideanSpace ℝ (Fin 3)} {v : EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} (h : ∀ i, HasDerivAt (fun s => f s i) (v i) t) : HasDerivAt f v t := by
  rw [hasDerivAt_iff_hasFDerivAt, ← hasFDerivWithinAt_univ]
  refine hasFDerivWithinAt_euclidean.2 fun i => ?_
  rw [hasFDerivWithinAt_univ]
  refine (h i).hasFDerivAt.congr_fderiv ?_
  ext
  simp

/-- The differential of coordinates on the product, through the quotient map. -/
lemma differential_stereoProd (ε : ℤˣ) (p : ℝ × ℂ) (v : ℝ × ℂ) :
    differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (stereoProd ε) p v =
      differential (𝓡 3) (𝓡 3) dilationProj (polarPoint ε p) (fderiv ℝ (polarVec ε) p v) := by
  have hp : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (polarPoint ε) p :=
    ((puncturedSpace.isLocalDiffeomorph_val (polarPoint ε p)).contMDiffAt_of_comp_o
      ((contDiff_polarVec ε).continuous.subtype_mk _).continuousAt
      (contDiff_polarVec ε).contMDiff.contMDiffAt).mdifferentiableAt (n := ∞) (by simp)
  rw [show stereoProd ε = dilationProj ∘ polarPoint ε from rfl, differential_comp
    (isLocalDiffeomorph_dilationProj.contMDiff.mdifferentiable (by simp) _) hp,
    ContinuousLinearMap.comp_apply]
  refine congrArg _ ?_
  have h := differential_comp (g := (Subtype.val : puncturedSpace → EuclideanSpace ℝ (Fin 3)))
    (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp) _) hp
  have e : differential (𝓡 3) (𝓡 3)
      (Subtype.val : puncturedSpace → EuclideanSpace ℝ (Fin 3)) (polarPoint ε p) =
      ContinuousLinearMap.id ℝ _ := mfderiv_opens_val _ _
  rw [e, ContinuousLinearMap.id_comp] at h
  rw [← h]
  exact DFunLike.congr_fun mfderiv_eq_fderiv v

lemma fderiv_polarVec_one_zero (ε : ℤˣ) (p : ℝ × ℂ) :
    fderiv ℝ (polarVec ε) p (1, 0) = (2 * π) • polarVec ε p := by
  have h1 : HasDerivAt (fun s : ℝ => polarVec ε (s, p.2)) (fderiv ℝ (polarVec ε) p (1, 0)) p.1 :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, p.2)) p.1
      ((contDiff_polarVec ε).differentiable (by simp) p).hasFDerivAt
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have h2 : HasDerivAt (fun s : ℝ => polarVec ε (s, p.2)) ((2 * π) • polarVec ε p) p.1 := by
    refine (((hasDerivAt_id p.1).const_mul (2 * π)).exp.smul_const (sphereVec ε p.2)).congr_deriv ?_
    simp [polarVec, smul_smul, mul_comm]
  exact h1.unique h2

/-- The radial vectors of the discs, in space. -/
lemma fderiv_polarVec_snd (p : ℝ × ℂ) :
    fderiv ℝ (polarVec 1) p (0, p.2) =
      (polarVec 1 p 2 / ‖polarVec 1 p‖) • polarVec 1 p -
        ‖polarVec 1 p‖ • EuclideanSpace.single 2 1 := by
  set ρ := Complex.normSq p.2 with hρdef
  have hρ0 := Complex.normSq_nonneg p.2
  set E := exp (2 * π * p.1) with hE
  have hseg : HasDerivAt (fun s : ℝ => (p.1, p.2 + (s : ℂ) * p.2)) (0, p.2) 0 :=
    (hasDerivAt_const (0 : ℝ) p.1).prodMk (by
      simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const p.2).const_add p.2))
  have h1 : HasDerivAt (fun s : ℝ => polarVec 1 (p.1, p.2 + (s : ℂ) * p.2))
      (fderiv ℝ (polarVec 1) p (0, p.2)) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq 0 ((contDiff_polarVec 1).differentiable
      (by simp) p).hasFDerivAt
      hseg (by simp)
  have hden : HasDerivAt (fun s : ℝ => 1 + ρ * (1 + s) ^ 2) (2 * ρ) 0 := by
    refine (((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2 |>.const_mul ρ |>.const_add 1).congr_deriv ?_
    simp; ring
  have hinv := hden.inv (by simp; linarith)
  have h2 : HasDerivAt (fun s : ℝ => polarVec 1 (p.1, p.2 + (s : ℂ) * p.2))
      ((polarVec 1 p 2 / ‖polarVec 1 p‖) • polarVec 1 p -
        ‖polarVec 1 p‖ • EuclideanSpace.single 2 1) 0 := by
    have key : ∀ s : ℝ, polarVec 1 (p.1, p.2 + (s : ℂ) * p.2) = E • ((1 + ρ * (1 + s) ^ 2)⁻¹ •
        !₂[2 * p.2.re * (1 + s), 2 * p.2.im * (1 + s), 1 - ρ * (1 + s) ^ 2]) := fun s => by
      have hn : Complex.normSq (p.2 + (s : ℂ) * p.2) = ρ * (1 + s) ^ 2 := by
        simp [hρdef, Complex.normSq_apply]; ring
      ext i
      fin_cases i <;> simp [polarVec, sphereVec, hn, ← hE] <;> ring_nf <;> simp
    simp only [key]
    refine hasDerivAt_of_coords fun i => ?_
    have hlin : ∀ c : ℝ, HasDerivAt (fun s : ℝ => c * (1 + s)) c 0 := fun c => by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).const_mul c
    have hnorm : ‖polarVec 1 p‖ = E := norm_polarVec 1 p
    have hq : ∀ j, polarVec 1 p j / ‖polarVec 1 p‖ = sphereVec 1 p.2 j := fun j => by
      rw [hnorm]; simp [polarVec, hE, (exp_pos _).ne']
    rw [hq, hnorm]
    fin_cases i
    · refine ((hinv.mul (hlin (2 * p.2.re))).const_mul E).congr_deriv ?_
      have h1ρ : 1 + ρ ≠ 0 := by linarith
      simp [polarVec, sphereVec, ← hE, ← hρdef]
      field_simp [h1ρ]
      ring
    · refine ((hinv.mul (hlin (2 * p.2.im))).const_mul E).congr_deriv ?_
      have h1ρ : 1 + ρ ≠ 0 := by linarith
      simp [polarVec, sphereVec, ← hE, ← hρdef]
      field_simp [h1ρ]
      ring
    · refine ((hinv.mul ((((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).const_mul ρ |>.const_sub 1)
        ).const_mul E).congr_deriv ?_
      have h1ρ : 1 + ρ ≠ 0 := by linarith
      simp [polarVec, sphereVec, ← hE, ← hρdef]
      field_simp [h1ρ]
      ring
  exact h1.unique h2

lemma fderiv_polarVec_radial (p : ℝ × ℂ) (hp : ‖p.2‖ < 1) :
    fderiv ℝ (polarVec 1) p (0, p.2) = transverseVec (polarVec 1 p) := by
  have hρ : Complex.normSq p.2 < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg p.2]
  have h2 : 0 ≤ polarVec 1 p 2 / ‖polarVec 1 p‖ := by
    refine div_nonneg ?_ (norm_nonneg _)
    simp only [polarVec, sphereVec, PiLp.smul_apply, smul_eq_mul]
    simp
    have := Complex.normSq_nonneg p.2
    exact mul_nonneg (exp_pos _).le (mul_nonneg (by positivity) (by linarith))
  rw [fderiv_polarVec_snd, transverseVec, max_eq_left (neg_nonpos.2 h2), mul_zero, zero_smul,
    add_zero]

/-- Pairs of linearly independent vectors from orthogonal non-zero vectors. -/
lemma linearIndependent_radial_transverse {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    (h : transverseVec x ≠ 0) : LinearIndependent ℝ ![radialVec x, transverseVec x] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have h0 := sum_mul_transverseVec hx
  have e := fun i => congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i) hab
  simp [radialVec] at e
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have hn : (0 : ℝ) < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    have : 0 < ‖x‖ ^ 2 := by positivity
    simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] using this
  have ha : a = 0 := by
    have : a * (2 * π) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) = 0 := by
      linear_combination -x 0 * e0 - x 1 * e1 - x 2 * e2 + b * h0
    simpa [pi_ne_zero, hn.ne'] using this
  subst ha
  simpa [h] using hab

/-- The linear part of the transverse field at its further zeros. -/
def transverseLinear : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  -(17 / 10 : ℝ) • (((4 / 5 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
      (3 / 5 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight (!₂[4 / 5, 0, 3 / 5])) +
    -(5 / 4 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight (!₂[0, 1, 0]))

/-- The linear part multiplies oriented areas across the ray by `17 / 8`. -/
lemma tripleProduct_transverseLinear (E : ℝ) (a b : EuclideanSpace ℝ (Fin 3)) :
    tripleProduct (E • sphereVec 1 3) (transverseLinear a) (transverseLinear b) =
      17 / 8 * tripleProduct (E • sphereVec 1 3) a b := by
  simp [tripleProduct, Matrix.det_fin_three, transverseLinear, sphereVec, Complex.normSq]
  ring

lemma sphereVec_three : sphereVec 1 3 = !₂[3 / 5, 0, -(4 / 5)] := by
  ext i
  fin_cases i <;> simp [sphereVec, Complex.normSq] <;> norm_num

lemma transverseVec_smul_sphereVec_three {E : ℝ} (hE : 0 < E) :
    transverseVec (E • sphereVec 1 3) = 0 := by
  have hn : ‖E • sphereVec 1 3‖ = E := by
    rw [norm_smul, norm_sphereVec, mul_one, Real.norm_of_nonneg hE.le]
  rw [transverseVec, hn, sphereVec_three]
  have hh : ∀ c, E * c / E = c := fun c => by field_simp
  ext i
  fin_cases i <;> simp [hh, neg_div, show max (0 : ℝ) (4 / 5) = 4 / 5 by norm_num] <;> ring

/-- The derivative of the transverse field at a point of the further ray of zeros. -/
lemma hasFDerivAt_transverseVec {E : ℝ} (hE : 0 < E) :
    HasFDerivAt transverseVec transverseLinear (E • sphereVec 1 3) := by
  set x₀ := E • sphereVec 1 3 with hx₀def
  have hx₀ : ∀ i, x₀ i = E * ![3 / 5, 0, -(4 / 5)] i := fun i => by
    simp [hx₀def, sphereVec_three]
  have hnx : ‖x₀‖ = E := by
    rw [hx₀def, norm_smul, norm_sphereVec, mul_one, Real.norm_of_nonneg hE.le]
  let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y =>
    (y 2 / ‖y‖) • y - ‖y‖ • EuclideanSpace.single 2 1 +
      (-(15 / 16) * (y 2 / ‖y‖)) • (‖y‖ • EuclideanSpace.single 0 1 - (y 0 / ‖y‖) • y)
  have hne : x₀ ≠ 0 := norm_pos_iff.1 (hnx ▸ hE)
  have hev : transverseVec =ᶠ[𝓝 x₀] g := by
    filter_upwards [(isOpen_lt (f := fun y : EuclideanSpace ℝ (Fin 3) => y 2) (g := fun _ => 0)
      (by fun_prop) continuous_const).mem_nhds (show x₀ 2 < 0 by rw [hx₀]; simp; linarith)]
      with y hy
    have hy' : 0 ≤ -(y 2 / ‖y‖) := by
      rw [neg_nonneg]; exact div_nonpos_of_nonpos_of_nonneg (le_of_lt hy) (norm_nonneg _)
    simp only [transverseVec, g, max_eq_right hy']
    congr 2
    ring
  have hg : DifferentiableAt ℝ g x₀ := by
    have hn : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) => ‖y‖) x₀ :=
      (contDiffAt_norm (n := 1) ℝ hne).differentiableAt one_ne_zero
    have hn0 : ‖x₀‖ ≠ 0 := norm_ne_zero_iff.2 hne
    simp only [g, div_eq_mul_inv]
    fun_prop (disch := assumption)
  refine (hg.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun h => ?_)).congr_of_eventuallyEq
    hev
  refine (hg.hasFDerivAt.comp_hasDerivAt_of_eq (f := fun s : ℝ => x₀ + s • h) 0
    (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add x₀) (by simp)).unique ?_
  refine hasDerivAt_of_coords fun i => ?_
  have hc : ∀ j, HasDerivAt (fun s : ℝ => (x₀ + s • h) j) (h j) 0 := fun j => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (h j)).const_add (x₀ j)
  have hnorm : ∀ s : ℝ, ‖x₀ + s • h‖ =
      √((x₀ + s • h) 0 ^ 2 + (x₀ + s • h) 1 ^ 2 + (x₀ + s • h) 2 ^ 2) := fun s => by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hn : HasDerivAt (fun s : ℝ => ‖x₀ + s • h‖) (3 / 5 * h 0 - 4 / 5 * h 2) 0 := by
    simp only [hnorm]
    refine ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)).sqrt ?_ |>.congr_deriv ?_
    · simp [hx₀]; positivity
    · simp [hx₀, Matrix.cons_val]
      rw [show (E * (3 / 5)) ^ 2 + (E * (4 / 5)) ^ 2 = E ^ 2 by ring, Real.sqrt_sq hE.le]
      field_simp
      ring
  have hi := hn.inv (by simpa using norm_ne_zero_iff.2 hne)
  have main := (((hc 2).mul hi).mul (hc i)).sub
    (hn.mul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) i)) |>.add
    ((((hc 2).mul hi).const_mul (-(15 / 16))).mul
      ((hn.mul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) i)).sub
        (((hc 0).mul hi).mul (hc i))))
  refine (main.congr_of_eventuallyEq (.of_forall fun s => ?_)).congr_deriv ?_
  · simp [g, div_eq_mul_inv]
    ring
  · fin_cases i <;>
      simp [hnx, hx₀, transverseLinear, Matrix.cons_val] <;> field_simp <;> ring

/-- A linear map multiplies triple products by its determinant. -/
lemma tripleProduct_map (T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (u v w : EuclideanSpace ℝ (Fin 3)) :
    tripleProduct (T u) (T v) (T w) = LinearMap.det T * tripleProduct u v w := by
  rw [← basisFun_det_eq_tripleProduct, ← basisFun_det_eq_tripleProduct, ← Module.Basis.det_comp]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- At the meridian circle the transverse field has positive index in the exterior. -/
lemma index_zeroLocus (j : Fin zeroLocus.numComponents) (t : ℝ) :
    ∃ (v : EuclideanSpace ℝ (Fin 3)) (W : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      differential (𝓡 3) (𝓡 3) (flatExterior ∘ toSphereThree) (zeroLocus.curve j t) v =
        (flatField (flatExterior (toSphereThree (zeroLocus.curve j t))) :
          EuclideanSpace ℝ (Fin 3)) ∧
      (∀ᶠ y in 𝓝 (zeroLocus.curve j t),
        differential (𝓡 3) (𝓡 3) (flatExterior ∘ toSphereThree) y (W y) =
          (flatTransverse (flatExterior (toSphereThree y)) : EuclideanSpace ℝ (Fin 3))) ∧
      DifferentiableAt ℝ W (zeroLocus.curve j t) ∧
      ∀ a b, 0 < tripleProduct (deriv (zeroLocus.curve j) t) a b →
        0 < tripleProduct v (fderiv ℝ W (zeroLocus.curve j t) a)
          (fderiv ℝ W (zeroLocus.curve j t) b) := by
  set y₀ := zeroLocus.curve j t with hy₀
  set P := polarPoint 1 (-t, 3) with hPdef
  set Φ : EuclideanSpace ℝ (Fin 3) → CircleTimesSphere := flatExterior ∘ toSphereThree with hΦ
  have hw : (toSphereThree y₀).wCoord ≠ 0 := fun h0 => by
    have hm : toSphereThree y₀ ∈ (Link.unlink 1).sphereImage := by
      rw [sphereImage_unlink_one]; exact h0
    obtain ⟨x, hx, hxy⟩ := hm
    obtain rfl := toSphereThree_injective hxy
    exact zeroLocus_notMem j t hx
  have hloc : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Φ y₀ :=
    (isLocalDiffeomorphAt_toSphereThree y₀).comp _ _ (isLocalDiffeomorphAt_flatExterior hw)
  have hproj := isLocalDiffeomorph_dilationProj P
  set l := hproj.localInverse with hl
  have hP : Φ y₀ = dilationProj P := flatExterior_zeroLocus j t
  have hlsrc : l.source ∈ 𝓝 (Φ y₀) :=
    hP ▸ hproj.localInverse_open_source.mem_nhds hproj.localInverse_mem_source
  set G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y => (l (Φ y)).1
  have hnear : ∀ᶠ y in 𝓝 y₀, Φ y ∈ l.source :=
    hloc.contMDiffAt.continuousAt.preimage_mem_nhds hlsrc
  have hright : ∀ z ∈ l.source, dilationProj (l z) = z := fun z hz =>
    hproj.localInverse_right_inv hz
  have hlP : l (Φ y₀) = P := hP ▸ hproj.localInverse_left_inv hproj.localInverse_mem_target
  have hΦsmooth : ∀ᶠ y in 𝓝 y₀, ContMDiffAt (𝓡 3) (𝓡 3) ∞ Φ y := by
    have hU : IsOpen {y | (toSphereThree y).wCoord ≠ 0} := by
      have hc : Continuous fun q : SphereThree => q.wCoord := by
        simp only [SphereThree.wCoord, Complex.mk_eq_add_mul_I]
        fun_prop
      exact isOpen_ne_fun (hc.comp continuous_toSphereThree) continuous_const
    filter_upwards [hU.mem_nhds hw] with y hy
    exact ((isLocalDiffeomorphAt_toSphereThree y).comp _ _
      (isLocalDiffeomorphAt_flatExterior hy)).contMDiffAt
  have hlsmooth : ∀ᶠ y in 𝓝 y₀, ContMDiffAt (𝓡 3) (𝓡 3) ∞ (l ∘ Φ) y := by
    filter_upwards [hΦsmooth, hnear] with y h1 h2
    exact (hproj.contmdiffOn_localInverse.contMDiffAt
      (hproj.localInverse_open_source.mem_nhds h2)).comp y h1
  have hGsmooth : ContDiffAt ℝ ∞ G y₀ :=
    contMDiffAt_iff_contDiffAt.1 (contMDiff_subtype_val.contMDiffAt.comp y₀ hlsmooth.self_of_nhds)
  have hdiff : ∀ᶠ y in 𝓝 y₀, ∀ h, differential (𝓡 3) (𝓡 3) Φ y h =
      differential (𝓡 3) (𝓡 3) dilationProj (l (Φ y)) (fderiv ℝ G y h) := by
    filter_upwards [hnear.eventually_nhds, hlsmooth] with y hy hs h
    have e : Φ =ᶠ[𝓝 y] dilationProj ∘ (l ∘ Φ) := hy.mono fun z hz => (hright _ hz).symm
    have hd : differential (𝓡 3) (𝓡 3) Φ y = differential (𝓡 3) (𝓡 3) (dilationProj ∘ (l ∘ Φ)) y :=
      e.mfderiv_eq
    rw [hd, differential_comp (isLocalDiffeomorph_dilationProj.contMDiff.mdifferentiable
      (by simp) _) (hs.mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply]
    refine congrArg _ ?_
    have hc := differential_comp (g := (Subtype.val : puncturedSpace → EuclideanSpace ℝ (Fin 3)))
      (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp) _)
      (hs.mdifferentiableAt (by simp))
    have e' : differential (𝓡 3) (𝓡 3)
        (Subtype.val : puncturedSpace → EuclideanSpace ℝ (Fin 3)) ((l ∘ Φ) y) =
        ContinuousLinearMap.id ℝ _ := mfderiv_opens_val _ _
    rw [e', ContinuousLinearMap.id_comp] at hc
    rw [← hc]
    exact DFunLike.congr_fun mfderiv_eq_fderiv h
  set T := fderiv ℝ G y₀ with hT
  have hTinj : Injective T := fun a b hab => by
    refine (bijective_differential hloc (by simp)).1 ?_
    rw [hdiff.self_of_nhds, hdiff.self_of_nhds, ← hT, hab]
  let Te : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (LinearEquiv.ofInjectiveEndo T.toLinearMap hTinj).toContinuousLinearEquiv
  have hTe : (Te : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) = T := by
    ext x; rfl
  have hinv : ∀ᶠ y in 𝓝 y₀, (fderiv ℝ G y).IsInvertible := by
    have hcont : ContinuousAt (fderiv ℝ G) y₀ := hGsmooth.continuousAt_fderiv (by simp)
    have hn : {f : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) | f.IsInvertible} ∈
        𝓝 (fderiv ℝ G y₀) := by
      rw [← hT, ← hTe]
      exact Filter.mem_of_superset (ContinuousLinearEquiv.nhds Te) fun f ⟨e, he⟩ => ⟨e, he⟩
    exact hcont.eventually hn
  set W : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y =>
    (fderiv ℝ G y).inverse (transverseVec (G y))
  set r := radialVec (G y₀)
  refine ⟨T.inverse r, W, ?_, ?_, ?_⟩
  · rw [hdiff.self_of_nhds, ← hT, (hinv.self_of_nhds).self_apply_inverse]
    show _ = (descendedField radialVec (Φ y₀) : EuclideanSpace ℝ (Fin 3))
    rw [← hright _ hnear.self_of_nhds, descendedField_dilationProj isDilationInvariant_radialVec]
    rw [hright _ hnear.self_of_nhds]
  · filter_upwards [hdiff, hinv, hnear] with y h1 h2 h3
    rw [h1, h2.self_apply_inverse]
    show _ = (descendedField transverseVec (Φ y) : EuclideanSpace ℝ (Fin 3))
    rw [← hright _ h3, descendedField_dilationProj isDilationInvariant_transverseVec]
    rw [hright _ h3]
  have hG0 : G y₀ = exp (2 * π * -t) • sphereVec 1 3 := congrArg Subtype.val hlP
  have hinvd : DifferentiableAt ℝ (fun y => (fderiv ℝ G y).inverse) y₀ := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ G) y₀ := hGsmooth.fderiv_right (m := 1)
      (WithTop.coe_le_coe.2 le_top)
    have h2 : ContDiffAt ℝ 1 (ContinuousLinearMap.inverse :
        (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) → _) (fderiv ℝ G y₀) :=
      hinv.self_of_nhds.contDiffAt_map_inverse
    exact ((h2.comp y₀ h1).differentiableAt one_ne_zero)
  have hX : HasFDerivAt (transverseVec ∘ G) (transverseLinear.comp T) y₀ := by
    have h0 : HasFDerivAt transverseVec transverseLinear (G y₀) := by
      rw [hG0]
      exact hasFDerivAt_transverseVec (exp_pos _)
    exact h0.comp y₀ (hGsmooth.differentiableAt (by simp)).hasFDerivAt
  have hW : HasFDerivAt W _ y₀ := hinvd.hasFDerivAt.clm_apply hX
  have hX0 : transverseVec (G y₀) = 0 := by
    rw [hG0]
    exact transverseVec_smul_sphereVec_three (exp_pos _)
  refine ⟨hW.differentiableAt, fun a b hab => ?_⟩
  have hfd : ∀ h, fderiv ℝ W y₀ h = T.inverse (transverseLinear (T h)) := fun h => by
    rw [hW.fderiv]
    simp [hX0, T]
  rw [hfd, hfd]
  -- the velocity of the circle
  have hr : T (deriv (zeroLocus.curve j) t) = r := by
    have hcurve : HasDerivAt (zeroLocus.curve j) (deriv (zeroLocus.curve j) t) t :=
      (((zeroLocus.smooth j).differentiable (by simp)) t).hasDerivAt
    have h1 := (hGsmooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hcurve
    have h2 : HasDerivAt (G ∘ zeroLocus.curve j) r t := by
      have h3 : HasDerivAt (fun s : ℝ => exp (2 * π * -s) • sphereVec 1 3) r t := by
        refine ((((hasDerivAt_id t).neg).const_mul (2 * π)).exp.smul_const _).congr_deriv ?_
        simp [r, radialVec, hG0, smul_smul]
        ring_nf
      refine h3.congr_of_eventuallyEq ?_
      have hcont : Continuous fun s : ℝ => polarPoint 1 (-s, 3) :=
        ((contDiff_polarVec 1).continuous.comp (by fun_prop)).subtype_mk _
      filter_upwards [hcont.continuousAt.preimage_mem_nhds
        (l.open_target.mem_nhds hproj.localInverse_mem_target)] with s hs
      show (l (Φ (zeroLocus.curve j s))).1 = _
      rw [show Φ (zeroLocus.curve j s) = dilationProj (polarPoint 1 (-s, 3)) from
        flatExterior_zeroLocus j s, hproj.localInverse_left_inv hs]
      rfl
    exact h1.unique h2
  have hdet : LinearMap.det T.toLinearMap ≠ 0 := by
    intro h0
    have := LinearMap.bot_lt_ker_of_det_eq_zero h0
    rw [LinearMap.ker_eq_bot.2 hTinj] at this
    exact lt_irrefl _ this
  have hri : T (T.inverse r) = r := hinv.self_of_nhds.self_apply_inverse r
  have hai : ∀ h, T (T.inverse h) = h := hinv.self_of_nhds.self_apply_inverse
  have k1 := tripleProduct_map T.toLinearMap (T.inverse r) (T.inverse (transverseLinear (T a)))
    (T.inverse (transverseLinear (T b)))
  have k2 := tripleProduct_map T.toLinearMap (deriv (zeroLocus.curve j) t) a b
  simp only [ContinuousLinearMap.coe_coe, hai, hr] at k1 k2
  have hrE : r = (-(2 * π) * exp (2 * π * -t)) • sphereVec 1 3 := by
    simp [r, radialVec, hG0, smul_smul]
  rw [hrE, tripleProduct_transverseLinear, ← hrE, k2, mul_left_comm] at k1
  rw [← mul_left_cancel₀ hdet k1]
  exact mul_pos (by norm_num) hab

/-- The untwisted tube of the unknot respects orientation along its core. -/
lemma tripleProduct_circleTube_zero_pos :
    0 < tripleProduct (fderiv ℝ (circleTube 0) (0, 0) (1, 0))
      (fderiv ℝ (circleTube 0) (0, 0) (0, 1))
      (fderiv ℝ (circleTube 0) (0, 0) (0, Complex.I)) := by
  have h0 := ((contDiff_circleTube 0).differentiable (by simp) ((0 : ℝ), (0 : ℂ))).hasFDerivAt
  have hd : ∀ (a : ℝ) (b : ℂ), HasDerivAt (fun s : ℝ => circleTube 0 (s * a, (s : ℂ) * b))
      (fderiv ℝ (circleTube 0) (0, 0) (a, b)) 0 := fun a b =>
    h0.comp_hasDerivAt_of_eq 0
      ((by simpa using (hasDerivAt_id (0 : ℝ)).mul_const a :
        HasDerivAt (fun s : ℝ => s * a) a 0).prodMk
        (by simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const b)) (by simp)
  have ha : fderiv ℝ (circleTube 0) (0, 0) (1, 0) = !₂[0, 2 * π, 0] := by
    refine (hd 1 0).unique ?_
    refine hasDerivAt_of_coords fun i => ?_
    have e : ∀ s : ℝ, circleTube 0 (s * 1, (s : ℂ) * 0) =
        !₂[cos (2 * π * s), sin (2 * π * s), 0] := fun s => by
      ext j
      fin_cases j <;> simp [circleTube, pairChart, twistCoord, Complex.normSq_eq_norm_sq,
        Complex.norm_exp, Complex.exp_re, Complex.exp_im]
    simp only [e]
    fin_cases i
    · simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * π)).cos
    · simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * π)).sin
    · simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hb : fderiv ℝ (circleTube 0) (0, 0) (0, 1) = !₂[0, 0, 1] := by
    refine (hd 0 1).unique ?_
    refine hasDerivAt_of_coords fun i => ?_
    have e : ∀ s : ℝ, circleTube 0 (s * 0, (s : ℂ) * 1) =
        (√(1 + s * s))⁻¹ • !₂[1, 0, s] := fun s => by
      ext j
      fin_cases j <;> simp [circleTube, pairChart, twistCoord, Complex.normSq_eq_norm_sq,
        sq]
    simp only [e]
    have hs := (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).const_add 1).sqrt
      (by simp)
    have hi := hs.inv (by simp)
    fin_cases i
    · simpa using hi.mul_const (1 : ℝ)
    · simpa using hi.mul_const (0 : ℝ)
    · exact (hi.mul (hasDerivAt_id (0 : ℝ))).congr_deriv (by simp)
  have hc : fderiv ℝ (circleTube 0) (0, 0) (0, Complex.I) = !₂[1, 0, 0] := by
    refine (hd 0 Complex.I).unique ?_
    refine hasDerivAt_of_coords fun i => ?_
    have e : ∀ s : ℝ, circleTube 0 (s * 0, (s : ℂ) * Complex.I) =
        (√(1 + s * s) - s)⁻¹ • !₂[1, 0, 0] := fun s => by
      ext j
      fin_cases j <;> simp [circleTube, pairChart, twistCoord, Complex.normSq_eq_norm_sq,
        sq]
    simp only [e]
    have hs := (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).const_add 1).sqrt
      (by simp)
    have hi := (hs.sub (hasDerivAt_id (0 : ℝ))).inv (by simp)
    fin_cases i
    · simpa using hi.mul_const (1 : ℝ)
    · simpa using hi.mul_const (0 : ℝ)
    · simpa using hi.mul_const (0 : ℝ)
  rw [ha, hb, hc]
  simp [tripleProduct, Matrix.det_fin_three]
  positivity

/-- On the new solid torus the field along the circles runs against the parameter. -/
lemma flatField_stereoProd (p : ℝ × ℂ) :
    (flatField (stereoProd 1 p) : EuclideanSpace ℝ (Fin 3)) =
      -(1 : ℝ) • differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (stereoProd 1) p (1, 0) := by
  rw [differential_stereoProd, fderiv_polarVec_one_zero]
  show (descendedField radialVec (dilationProj (polarPoint 1 p)) : EuclideanSpace ℝ (Fin 3)) = _
  rw [descendedField_dilationProj isDilationInvariant_radialVec, radialVec]
  simp [polarPoint]
  rfl

/-- On the new solid torus the transverse field is radial. -/
lemma flatTransverse_stereoProd (p : ℝ × ℂ) (hp : ‖p.2‖ < 1) :
    (flatTransverse (stereoProd 1 p) : EuclideanSpace ℝ (Fin 3)) =
      differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (stereoProd 1) p (0, p.2) := by
  rw [differential_stereoProd, fderiv_polarVec_radial p hp]
  exact descendedField_dilationProj isDilationInvariant_transverseVec (polarPoint 1 p)

/-- The transverse field vanishes on the meridian circle. -/
lemma flatTransverse_zeroLocus (j : Fin zeroLocus.numComponents) (t : ℝ) :
    flatTransverse (flatExterior (toSphereThree (zeroLocus.curve j t))) = 0 := by
  rw [flatExterior_zeroLocus]
  show (descendedField transverseVec (dilationProj (polarPoint 1 (-t, 3))) :
    EuclideanSpace ℝ (Fin 3)) = 0
  rw [descendedField_dilationProj isDilationInvariant_transverseVec]
  refine (congrArg _ ?_).trans (map_zero _)
  exact transverseVec_smul_sphereVec_three (exp_pos _)

/-- Off the new core and the meridian circle the two fields are independent. -/
lemma linearIndependent_flat (q : CircleTimesSphere) (h1 : ∀ t, q ≠ stereoProd 1 (t, 0))
    (h2 : ∀ j t, q ≠ flatExterior (toSphereThree (zeroLocus.curve j t))) :
    LinearIndependent ℝ
      ![(flatField q : EuclideanSpace ℝ (Fin 3)),
        (flatTransverse q : EuclideanSpace ℝ (Fin 3))] := by
  obtain ⟨x, rfl⟩ := surjective_dilationProj q
  have hT : transverseVec (x : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun h0 => by
    have hpol : ∀ a : ℂ, (x : EuclideanSpace ℝ (Fin 3)) =
        ‖(x : EuclideanSpace ℝ (Fin 3))‖ • sphereVec 1 a →
        dilationProj x =
          stereoProd 1 (log ‖(x : EuclideanSpace ℝ (Fin 3))‖ / (2 * π), a) := fun a ha => by
      refine congrArg dilationProj (Subtype.ext ?_)
      show _ = polarVec 1 _
      rw [polarVec, mul_div_cancel₀ _ two_pi_pos.ne',
        exp_log (norm_pos_iff.2 (ne_zero_of_mem x))]
      exact ha
    rcases transverseVec_eq_zero (ne_zero_of_mem x) h0 with h | h
    · exact h1 _ (hpol 0 h)
    · refine h2 ⟨0, Nat.zero_lt_one⟩ (-(log ‖(x : EuclideanSpace ℝ (Fin 3))‖ / (2 * π))) ?_
      rw [flatExterior_zeroLocus, neg_neg]
      exact hpol 3 h
  have hd := bijective_differential (isLocalDiffeomorph_dilationProj x) (by simp)
  have hli := linearIndependent_radial_transverse (ne_zero_of_mem x) hT
  have e : (flatField (dilationProj x) : EuclideanSpace ℝ (Fin 3)) =
      differential (𝓡 3) (𝓡 3) dilationProj x (radialVec x) :=
    descendedField_dilationProj isDilationInvariant_radialVec x
  have e' : (flatTransverse (dilationProj x) : EuclideanSpace ℝ (Fin 3)) =
      differential (𝓡 3) (𝓡 3) dilationProj x (transverseVec x) :=
    descendedField_dilationProj isDilationInvariant_transverseVec x
  rw [e, e']
  refine LinearIndependent.pair_iff.2 fun a b hab => LinearIndependent.pair_iff.1 hli a b (hd.1 ?_)
  rw [map_add, map_smul, map_smul, map_zero]
  exact hab

end Canon.CircleSurgery

end
