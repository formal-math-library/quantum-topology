import Canon.Other.Proofs.Lemmas.Manifold.GaugePullback
import Canon.Other.Proofs.Lemmas.Manifold.ChernSimons.Stokes

/-!
# Flat connections invariant in a circle direction

If in local coordinates the third of which is an angle a flat connection `a` does not depend on
the angle, then with `η` its value on the angle its density is `-d tr (η a)`, which is a multiple
of the change of the density of `tr (η a) J` under the gauge `exp (θ J)`. As that gauge has
invariant zero, so has `a`.

## Main statements

* `Canon.IsChernSimonsInvariant.eq_zero_of_invariant_direction`
-/

noncomputable section

open Set Filter MeasureTheory Matrix Module
open scoped Manifold Topology ContDiff

namespace Canon

variable {n : ℕ}

/-- The density of a flat form which does not depend on the third coordinate. -/
theorem chernSimonsDensity_of_flat_of_invariant
    {a : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Matrix (Fin n) (Fin n) ℂ} {w : Fin 3 → ℝ}
    (hd : ∀ k i j, DifferentiableAt ℝ (fun z ↦ a z (coordinateVector k) i j) w)
    (hflat : ∀ k l, curvature a w (coordinateVector k) (coordinateVector l) = 0)
    (hinv : ∀ k, directionalDerivative a w (coordinateVector 2) (coordinateVector k) = 0) :
    chernSimonsDensity a w =
      -(fderiv ℝ (fun z ↦ (Matrix.trace (a z (coordinateVector 2) * a z (coordinateVector 1))).re) w
          (coordinateVector 0) -
        fderiv ℝ (fun z ↦ (Matrix.trace (a z (coordinateVector 2) * a z (coordinateVector 0))).re) w
          (coordinateVector 1)) := by
  set x := fun k ↦ a w (coordinateVector k)
  set D := fun k l ↦ directionalDerivative a w (coordinateVector k) (coordinateVector l)
  have hder : ∀ k l, fderiv ℝ
      (fun z ↦ (Matrix.trace (a z (coordinateVector 2) * a z (coordinateVector l))).re) w
      (coordinateVector k) = (Matrix.trace (D k 2 * x l + x 2 * D k l)).re := fun k l ↦ by
    have hm : ∀ i, HasFDerivAt
        (fun z ↦ ∑ j, a z (coordinateVector 2) i j * a z (coordinateVector l) j i)
        (∑ j, (a w (coordinateVector 2) i j •
          fderiv ℝ (fun z ↦ a z (coordinateVector l) j i) w +
          a w (coordinateVector l) j i • fderiv ℝ (fun z ↦ a z (coordinateVector 2) i j) w)) w :=
      fun i ↦ HasFDerivAt.fun_sum fun j _ ↦ (hd 2 i j).hasFDerivAt.fun_mul (hd l j i).hasFDerivAt
    have h := Complex.reCLM.hasFDerivAt.comp w
      (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hm i)
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.add_apply, D, x,
      directionalDerivative, Matrix.of_apply]
    refine (congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ ↦ L (coordinateVector k)) h.fderiv).trans ?_
    simp [Finset.sum_add_distrib, mul_comm]
    ring
  have hc : ∀ k l, D k l - D l k = -(x k * x l - x l * x k) := fun k l ↦
    eq_neg_of_add_eq_zero_left (hflat k l)
  have h2 : ∀ k, D 2 k = 0 := hinv
  have h02 : D 0 2 = -(x 0 * x 2 - x 2 * x 0) := by rw [← hc, h2, sub_zero]
  have h12 : D 1 2 = -(x 1 * x 2 - x 2 * x 1) := by rw [← hc, h2, sub_zero]
  have h01 : D 0 1 = D 1 0 - (x 0 * x 1 - x 1 * x 0) := by
    rw [sub_eq_add_neg (D 1 0), ← hc]; abel
  have hT : ∀ i j k, Matrix.trace (x i * x j * x k) = Matrix.trace (x j * x k * x i) :=
    fun i j k ↦ by
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]
  rw [hder, hder, chernSimonsDensity,
    ChernSimonsForm.alternation_apply fun i j k ↦ (Matrix.trace (x i * D j k +
      (2 / 3 : ℂ) • (x i * x j * x k))).re]
  simp only [h2, h02, h12, h01, mul_zero, Matrix.trace_add, Matrix.trace_smul, mul_sub, mul_neg,
    Matrix.trace_neg, Matrix.trace_sub, sub_mul, neg_mul, ← mul_assoc, Matrix.trace_zero,
    Complex.add_re, Complex.sub_re, Complex.neg_re, smul_eq_mul, Complex.mul_re]
  norm_num
  rw [hT 0 2 1, hT 2 1 0, hT 1 0 2, hT 0 1 2, hT 1 2 0, hT 2 0 1]
  ring

/-- The density of a form with values in the multiples of one matrix. -/
theorem chernSimonsDensity_of_multiples {J : Matrix (Fin n) (Fin n) ℂ}
    {a : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Matrix (Fin n) (Fin n) ℂ} {F : Fin 3 → (Fin 3 → ℝ) → ℝ}
    {w : Fin 3 → ℝ} (hF : ∀ k, DifferentiableAt ℝ (F k) w)
    (ha : ∀ᶠ z in 𝓝 w, ∀ k, a z (coordinateVector k) = F k z • J) :
    chernSimonsDensity a w = (Matrix.trace (J * J)).re *
      ∑ π : Equiv.Perm (Fin 3), ((Equiv.Perm.sign π : ℤ) : ℝ) *
        (F (π 0) w * fderiv ℝ (F (π 2)) w (coordinateVector (π 1))) := by
  have hD : ∀ k l, directionalDerivative a w (coordinateVector k) (coordinateVector l) =
      fderiv ℝ (F l) w (coordinateVector k) • J := fun k l ↦ by
    ext i j
    have he : (fun z ↦ a z (coordinateVector l) i j) =ᶠ[𝓝 w] fun z ↦ F l z • J i j :=
      ha.mono fun z hz ↦ (congrFun (congrFun (hz l) i) j).trans rfl
    simp only [directionalDerivative, Matrix.of_apply, he.fderiv_eq,
      ((hF l).hasFDerivAt.smul_const (J i j)).fderiv]
    simp
  rw [chernSimonsDensity, ChernSimonsForm.alternation_apply fun i j k ↦
      (Matrix.trace (a w (coordinateVector i) *
          directionalDerivative a w (coordinateVector j) (coordinateVector k) +
        (2 / 3 : ℂ) • (a w (coordinateVector i) * a w (coordinateVector j) *
          a w (coordinateVector k)))).re,
    ChernSimonsForm.alternation_apply fun i j k ↦ F i w * fderiv ℝ (F k) w (coordinateVector j)]
  simp only [hD, ha.self_of_nhds, smul_mul_assoc, mul_smul_comm, Matrix.trace_add,
    Matrix.trace_smul, Complex.add_re, Complex.smul_re, smul_eq_mul, ← mul_assoc]
  ring

variable {E H Q : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace Q]
  [ChartedSpace H Q] [IsManifold I ∞ Q] [BoundarylessManifold I Q] [T2Space Q] [CompactSpace Q]
  {o : ManifoldOrientation I Q}

/-- Coordinates in which the third is an angle of `ζ` and the form does not depend on it. -/
structure IsInvariantCoordinates (a : MatrixOneForm I Q n) (η : Q → Matrix (Fin n) (Fin n) ℂ)
    (ζ : Q → ℂ) (c : ℝ) (W : Set (Fin 3 → ℝ)) (Ψ : (Fin 3 → ℝ) → Q) : Prop where
  isOpen : IsOpen W
  contMDiffOn : ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) I ∞ Ψ W
  angle : ∀ w ∈ W, ζ (Ψ w) = Complex.exp ((c * w 2 : ℝ) * Complex.I)
  value : ∀ w ∈ W, η (Ψ w) = a.pullback Ψ w (coordinateVector 2)
  invariant : ∀ w ∈ W, ∀ k,
    directionalDerivative (a.pullback Ψ) w (coordinateVector 2) (coordinateVector k) = 0

/-- **A flat connection invariant in a circle direction has invariant zero.** -/
theorem IsChernSimonsInvariant.eq_zero_of_invariant_direction (h3 : finrank ℝ E = 3)
    {a : MatrixOneForm I Q n} (hflat : ∀ {W : Set (Fin 3 → ℝ)} {Ψ : (Fin 3 → ℝ) → Q},
      IsOpen W → ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) I ∞ Ψ W → ∀ w ∈ W, ∀ u v,
        curvature (a.pullback Ψ) w u v = 0)
    {η : Q → Matrix (Fin n) (Fin n) ℂ} (hη : ∀ i j, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun q ↦ η q i j)
    {ζ : Q → ℂ} (hζ : ContMDiff I 𝓘(ℝ, ℂ) ∞ ζ) (hζ1 : ∀ q, (starRingEnd ℂ) (ζ q) * ζ q = 1)
    {c : ℝ} (hc : c ≠ 0)
    (hloc : ∀ q, ∃ (W : Set (Fin 3 → ℝ)) (Ψ : (Fin 3 → ℝ) → Q) (O : Set Q)
      (Φ : Q → Fin 3 → ℝ), IsInvariantCoordinates a η ζ c W Ψ ∧ IsOpen O ∧ q ∈ O ∧
        ContMDiffOn I 𝓘(ℝ, Fin 3 → ℝ) ∞ Φ O ∧ ∀ x ∈ O, Φ x ∈ W ∧ Ψ (Φ x) = x)
    {S : ℝ} (hS : IsChernSimonsInvariant o a S) : S = 0 := by
  classical
  obtain ⟨hn, ha, m, U, p, ρ, hU, hρ, h1, rfl⟩ := id hS
  set i₀ : Fin n := ⟨0, by omega⟩
  set i₁ : Fin n := ⟨1, by omega⟩
  have hi : i₁ ≠ i₀ := by simp [i₀, i₁]
  set J : Matrix (Fin n) (Fin n) ℂ :=
    diagonal fun i ↦ if i = i₀ then Complex.I else if i = i₁ then -Complex.I else 0 with hJ
  have hJs : Jᴴ = -J := by
    rw [hJ, diagonal_conjTranspose, diagonal_neg]
    congr 1
    funext i
    simp only [Pi.star_apply]
    split_ifs <;> simp
  have hJt : Matrix.trace J = 0 := by
    rw [hJ, trace_diagonal, Fintype.sum_eq_add i₀ i₁ hi.symm fun i hi' ↦ by simp [hi'.1, hi'.2]]
    simp [hi]
  have hJJ : (Matrix.trace (J * J)).re = -2 := by
    rw [hJ, diagonal_mul_diagonal, trace_diagonal,
      Fintype.sum_eq_add i₀ i₁ hi.symm fun i hi' ↦ by simp [hi'.1, hi'.2]]
    simp [hi]
    norm_num
  -- the abelian connection and the gauge along the angle
  set f : ∀ q, TangentSpace I q →ₗ[ℝ] ℝ := fun q ↦ Complex.reLm.comp
    ((Matrix.traceLinearMap (Fin n) ℝ ℂ).comp ((LinearMap.mulLeft ℝ (η q)).comp (a q)))
  set B : MatrixOneForm I Q n := fun q ↦ (f q).smulRight J
  have hBv : ∀ q v, B q v = (Matrix.trace (η q * a q v)).re • J := fun q v ↦ rfl
  have hB : IsSUConnection B := by
    refine ⟨fun q v ↦ ?_, fun q v ↦ ?_, fun x v i j y hy ↦ ?_⟩
    · show (f q v • J)ᴴ = -(f q v • J)
      simp [hJs]
    · show Matrix.trace (f q v • J) = 0
      simp [hJt]
    · have hs := contMDiffOn_extChartAt_symm (I := I) (n := ∞) x
      refine ContDiffWithinAt.congr (f := fun z ↦
        (∑ k, ∑ l, η ((extChartAt I x).symm z) k l *
          a.pullback (extChartAt I x).symm z v l k).re • J i j) ?_ (fun z _ ↦ ?_) ?_
      · refine (Complex.reCLM.contDiff.comp_contDiffWithinAt (ContDiffWithinAt.sum fun k _ ↦
          ContDiffWithinAt.sum fun l _ ↦ ?_)).smul contDiffWithinAt_const
        exact (((hη k l).comp_contMDiffOn hs).contDiffOn y hy).mul (ha.contDiffOn x v l k y hy)
      · refine (congrFun (congrFun (hBv _ _) i) j).trans ?_
        simp [Matrix.trace, Matrix.mul_apply]
        exact Or.inl rfl
      · refine (congrFun (congrFun (hBv _ _) i) j).trans ?_
        simp [Matrix.trace, Matrix.mul_apply]
        exact Or.inl rfl
  set K : Q → Matrix (Fin n) (Fin n) ℂ := fun q ↦
    diagonal fun i ↦ if i = i₀ then ζ q else if i = i₁ then (starRingEnd ℂ) (ζ q) else 1 with hKdef
  have hK : IsGaugeTransformation I K := by
    refine ⟨fun q ↦ mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff'.2 ?_, ?_⟩, fun i j ↦ ?_⟩
    · rw [hKdef, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
        ← diagonal_one]
      congr 1
      funext i
      simp only [Pi.star_apply]
      split_ifs
      · exact hζ1 q
      · simpa [mul_comm] using hζ1 q
      · simp
    · rw [hKdef, det_diagonal, Fintype.prod_eq_mul i₀ i₁ hi.symm fun i hi' ↦ by simp [hi'.1, hi'.2]]
      simpa [hi, mul_comm] using hζ1 q
    · by_cases hij : i = j
      · subst hij
        simp only [hKdef, diagonal_apply_eq]
        split_ifs
        · exact hζ
        · exact Complex.conjCLE.toContinuousLinearMap.contMDiff.comp hζ
        · exact contMDiff_const
      · simp only [hKdef, diagonal_apply_ne _ hij]
        exact contMDiff_const
  obtain ⟨S₁, hS₁, -⟩ := existsUnique_isChernSimonsInvariant o h3 hn hB
  have hK0 := hK.isSUConnection_gaugeTransform (isSUConnection_zero (n := n) (I := I) (M := Q))
  obtain ⟨D₀, hD₀, -⟩ := existsUnique_isChernSimonsInvariant o h3 hn hK0
  have hKB := hS₁.gaugeTransform hK hD₀
  -- the three densities in invariant coordinates, carried to the parametrisations
  have key : ∀ i, ∀ t ∈ U i,
      chernSimonsDensity ((Canon.gaugeTransform K (0 : MatrixOneForm I Q n)).pullback (p i)) t = 0 ∧
      2 * c * chernSimonsDensity (a.pullback (p i)) t =
        chernSimonsDensity ((Canon.gaugeTransform K B).pullback (p i)) t -
          chernSimonsDensity (B.pullback (p i)) t := by
    intro i t ht
    obtain ⟨W, Ψ, O, Φ, hW, hO, hqO, hΦ, hΦW⟩ := hloc (p i t)
    set φ := Φ ∘ p i
    have hφ : ContDiffAt ℝ ∞ φ t :=
      ((hΦ.contMDiffAt (hO.mem_nhds hqO)).comp t ((hU i).contMDiffAt ht)).contDiffAt
    have hev : ∀ᶠ z in 𝓝 t, p i z = Ψ (φ z) ∧ φ z ∈ W ∧ DifferentiableAt ℝ φ z :=
      (((hU i).contMDiffAt ht).continuousAt.eventually_mem (hO.mem_nhds hqO)).and
        ((hφ.of_le (m := 1) (WithTop.coe_le_coe.2 le_top)).eventually (by simp)) |>.mono
          fun z hz ↦ ⟨(hΦW _ hz.1).2.symm, (hΦW _ hz.1).1, hz.2.differentiableAt one_ne_zero⟩
    have hΨ : ∀ w ∈ W, ContMDiffAt 𝓘(ℝ, Fin 3 → ℝ) I ∞ Ψ w := fun w hw ↦
      hW.contMDiffOn.contMDiffAt (hW.isOpen.mem_nhds hw)
    have hcomp : ∀ {X : MatrixOneForm I Q n}, IsSUConnection X →
        chernSimonsDensity (X.pullback (p i)) t =
          (fderiv ℝ φ t).det * chernSimonsDensity (X.pullback Ψ) (φ t) := fun {X} hX ↦ by
      refine ChernSimonsForm.density_comp (pullbackLinear X Ψ) φ t
        (hφ.of_le (WithTop.coe_le_coe.2 le_top)) (fun v k l ↦ ?_) _ ?_
      · exact ((hX.contDiffOn.contDiffAt_pullback (hΨ _ hev.self_of_nhds.2.1)
          v k l)).differentiableAt
          (by simp)
      · filter_upwards [hev.eventually_nhds] with z hz v
        obtain ⟨hz1, hz2, hz3⟩ := hz.self_of_nhds
        have he : p i =ᶠ[𝓝 z] Ψ ∘ φ := hz.mono fun y hy ↦ hy.1
        show X.pullback (p i) z v = X.pullback Ψ (φ z) (fderiv ℝ φ z v)
        rw [← MatrixOneForm.pullback_comp X ((hΨ _ hz2).mdifferentiableAt (by simp)) hz3 v]
        show X (p i z) _ = X (Ψ (φ z)) _
        rw [he.mfderiv_eq, hz1]
    obtain ⟨-, hw, -⟩ := hev.self_of_nhds
    set w := φ t
    have hWn := hW.isOpen.mem_nhds hw
    set F : Fin 3 → (Fin 3 → ℝ) → ℝ := fun k z ↦
      (Matrix.trace (a.pullback Ψ z (coordinateVector 2) * a.pullback Ψ z (coordinateVector k))).re
    have hda : ∀ v k l, DifferentiableAt ℝ (fun z ↦ a.pullback Ψ z v k l) w := fun v k l ↦
      (ha.contDiffOn.contDiffAt_pullback (hΨ w hw) v k l).differentiableAt (by simp)
    have hFd : ∀ k, DifferentiableAt ℝ (F k) w := fun k ↦ by
      simp only [F, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact Complex.reCLM.differentiableAt.comp w (DifferentiableAt.fun_sum fun l _ ↦
        DifferentiableAt.fun_sum fun r _ ↦ (hda _ l r).fun_mul (hda _ r l))
    have hBF : ∀ z ∈ W, ∀ k, B.pullback Ψ z (coordinateVector k) = F k z • J := fun z hz k ↦ by
      simp only [F, ← hW.value z hz]
      rfl
    set e : Fin 3 → ℝ := fun k ↦ if k = 2 then c else 0 with he
    have hKe : ∀ z ∈ W, ∀ k,
        (K (Ψ z))ᴴ * matrixDifferential I K (Ψ z)
          (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Ψ z (coordinateVector k)) = e k • J := fun z hz k ↦ by
      set θ : (Fin 3 → ℝ) → ℂ := fun y ↦ Complex.exp ((c * y 2 : ℝ) * Complex.I) with hθdef
      have hθ : HasFDerivAt θ ((c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ)
          (2 : Fin 3)).smulRight (Complex.I * θ z)) z := by
        have h1 := ((Complex.ofRealCLM.hasFDerivAt.comp z
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (2 : Fin 3)).hasFDerivAt
            (x := z)).const_mul c)).mul_const Complex.I).cexp
        refine h1.congr_fderiv ?_
        ext v
        simp [hθdef]
        ring
      set g : Fin n → (Fin 3 → ℝ) → ℂ := fun l y ↦
        if l = i₀ then θ y else if l = i₁ then (starRingEnd ℂ) (θ y) else 1
      have hg : ∀ l, fderiv ℝ (g l) z (coordinateVector k) =
          e k • ((if l = i₀ then Complex.I else if l = i₁ then -Complex.I else 0) * g l z) :=
        fun l ↦ by
        simp only [g]
        split_ifs with h0 h1
        · rw [hθ.fderiv]
          fin_cases k <;> simp [he, coordinateVector]
        · rw [show (fun y ↦ (starRingEnd ℂ) (θ y)) =
              Complex.conjCLE.toContinuousLinearMap ∘ θ from rfl,
            (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hθ).fderiv]
          fin_cases k <;> simp [he, coordinateVector]
        · simp
      have hKΨ : ∀ y ∈ W, K (Ψ y) = diagonal fun l ↦ g l y := fun y hy ↦ by
        simp only [hKdef, hW.angle y hy]
        rfl
      have hd : matrixDifferential I K (Ψ z)
          (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Ψ z (coordinateVector k)) =
            diagonal fun l ↦ fderiv ℝ (g l) z (coordinateVector k) := by
        ext r s
        have hc' := mfderiv_comp z ((hK.smooth r s (Ψ z)).mdifferentiableAt (by simp))
          ((hΨ z hz).mdifferentiableAt (by simp))
        rw [mfderiv_eq_fderiv] at hc'
        rw [matrixDifferential_apply]
        refine ((congrArg (fun L ↦ L (coordinateVector k)) hc' :).symm).trans ?_
        rw [Filter.EventuallyEq.fderiv_eq (f₁ := (fun q ↦ K q r s) ∘ Ψ)
          (f := fun y ↦ (diagonal fun l ↦ g l y : Matrix (Fin n) (Fin n) ℂ) r s)
          (eventually_of_mem (hW.isOpen.mem_nhds hz) fun y hy ↦ by
            rw [Function.comp_apply, hKΨ y hy])]
        by_cases hrs : r = s
        · subst hrs; simp only [diagonal_apply_eq]; rfl
        · simp [hrs]; rfl
      have hu := hK.conjTranspose_mul (Ψ z)
      rw [hd, show (diagonal fun l ↦ fderiv ℝ (g l) z (coordinateVector k) :
        Matrix (Fin n) (Fin n) ℂ) = K (Ψ z) * (e k • J) by
          rw [hKΨ z hz, hJ, ← diagonal_smul, diagonal_mul_diagonal]
          congr 1
          funext l
          rw [hg l]
          simp [Pi.smul_apply, mul_comm, mul_left_comm]
          split_ifs <;> ring,
        ← mul_assoc, hu, one_mul]
    have hKB : ∀ z ∈ W, ∀ k,
        (Canon.gaugeTransform K B).pullback Ψ z (coordinateVector k) = (F k z + e k) • J :=
      fun z hz k ↦ by
      have hcm : J * K (Ψ z) = K (Ψ z) * J := by
        simp only [hKdef, hJ, diagonal_mul_diagonal]
        congr 1
        funext l
        ring
      show Canon.gaugeTransform K B (Ψ z) _ = _
      rw [gaugeTransform_apply, mul_add, hKe z hz k,
        show B (Ψ z) (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Ψ z (coordinateVector k)) = F k z • J from
          hBF z hz k,
        smul_mul_assoc, hcm, mul_smul_comm, ← mul_assoc, hK.conjTranspose_mul, one_mul, add_smul]
    have hK00 : ∀ z ∈ W, ∀ k,
        (Canon.gaugeTransform K (0 : MatrixOneForm I Q n)).pullback Ψ z (coordinateVector k) =
          e k • J := fun z hz k ↦ by
      show Canon.gaugeTransform K (0 : MatrixOneForm I Q n) (Ψ z) _ = _
      rw [gaugeTransform_apply, ← hKe z hz k]
      simp
    rw [hcomp hK0, hcomp ha, hcomp hB, hcomp (hK.isSUConnection_gaugeTransform hB),
      chernSimonsDensity_of_multiples (F := fun k _ ↦ e k) (fun k ↦ differentiableAt_const _)
        (eventually_of_mem hWn hK00),
      chernSimonsDensity_of_multiples hFd (eventually_of_mem hWn hBF),
      chernSimonsDensity_of_multiples (F := fun k z ↦ F k z + e k)
        (fun k ↦ (hFd k).add_const _) (eventually_of_mem hWn hKB),
      chernSimonsDensity_of_flat_of_invariant (fun k ↦ hda _)
        (fun k l ↦ hflat hW.isOpen hW.contMDiffOn w hw _ _) (hW.invariant w hw)]
    refine ⟨by simp, ?_⟩
    rw [hJJ, ChernSimonsForm.alternation_apply fun i j k ↦
        (F i w + e i) * fderiv ℝ (fun z ↦ F k z + e k) w (coordinateVector j),
      ChernSimonsForm.alternation_apply fun i j k ↦ F i w * fderiv ℝ (F k) w (coordinateVector j)]
    simp [fderiv_add_const, he, F]
    ring
  have hD₀0 : D₀ = 0 := by
    rw [hD₀.eq_sum hU hρ h1]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [chernSimonsIntegral, setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_, mul_zero]
    rw [(key i t ht).1, mul_zero]
  have h := hKB.eq_sum hU hρ h1
  rw [hD₀0, add_zero, hS₁.eq_sum hU hρ h1] at h
  have h' : ∀ i, 2 * c * chernSimonsIntegral a (U i) (p i) (ρ i) =
      chernSimonsIntegral (Canon.gaugeTransform K B) (U i) (p i) (ρ i) -
        chernSimonsIntegral B (U i) (p i) (ρ i) := fun i ↦ by
    simp only [chernSimonsIntegral]
    rw [mul_left_comm, ← mul_sub, ← integral_sub
        (integrableOn_density (hK.isSUConnection_gaugeTransform hB) (hU i) (ρ i).continuous
          (hρ i).1 (hρ i).2)
        (integrableOn_density hB (hU i) (ρ i).continuous (hρ i).1 (hρ i).2),
      ← integral_const_mul]
    refine congrArg _ (setIntegral_congr_fun (hU i).isOpen.measurableSet fun t ht ↦ ?_)
    show 2 * c * (ρ i (p i t) * _) = _
    rw [← mul_sub, ← (key i t ht).2]
    ring
  have hsum : 2 * c * ∑ i, chernSimonsIntegral a (U i) (p i) (ρ i) = 0 := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ ↦ h' i, Finset.sum_sub_distrib, ← h, sub_self]
  simpa [hc] using hsum

end Canon

end
