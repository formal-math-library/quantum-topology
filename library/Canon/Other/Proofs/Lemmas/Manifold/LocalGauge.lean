import Canon.Other.Proofs.Lemmas.Manifold.ArgDifferential
import Canon.Other.Proofs.Lemmas.Manifold.GaugeTransformation
import Canon.Other.Proofs.Manifold.Torsion.FlatConnection

/-!
# Making forms which are locally pure gauge

Pullbacks of such forms, gauge transforms by maps defined on an open set, sums with a commuting
gauge, and diagonal multiples of the differential of an argument are locally pure gauge.

## Main definitions

* `Canon.MatrixOneForm.comap`: the pullback along a map of manifolds;
* `Canon.argumentForm`: the diagonal form `i β_k Im (df / f)`.

## Main results

* `Canon.IsLocalGauge.gaugeTransformOn`, `Canon.IsLocalGauge.comap`,
  `Canon.IsLocalGauge.add_of_commute`, `Canon.exists_localGauge_argumentForm`
-/

noncomputable section

open Filter Set Matrix
open scoped Manifold Topology ContDiff

namespace Canon

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type} [TopologicalSpace N] [ChartedSpace H' N]
  {n : ℕ} {A B : MatrixOneForm I M n} {U : Set M} {h s g : M → Matrix (Fin n) (Fin n) ℂ}

variable (I) in
/-- The pullback of a matrix-valued one-form along a map of manifolds. -/
def MatrixOneForm.comap (A : MatrixOneForm J N n) (π : M → N) : MatrixOneForm I M n :=
  fun x => A (π x) ∘ₗ (mfderiv I J π x).toLinearMap

theorem MatrixOneForm.comap_apply (A : MatrixOneForm J N n) (π : M → N) (x : M)
    (v : TangentSpace I x) : A.comap I π x v = A (π x) (mfderiv I J π x v) :=
  rfl

variable (I) in
/-- The diagonal form `i β_k Im (df / f)`. -/
def argumentForm (β : Fin n → ℝ) (f : M → ℂ) : MatrixOneForm I M n := fun x =>
  { toFun := fun v => diagonal fun k => ((β k * argDifferential I f x v : ℝ) : ℂ) * Complex.I
    map_add' := fun u v => by
      rw [diagonal_add]
      exact congrArg diagonal (funext fun k => by rw [map_add]; push_cast; ring)
    map_smul' := fun c v => by
      rw [← diagonal_smul]
      exact congrArg diagonal (funext fun k => by
        rw [map_smul, Pi.smul_apply, Complex.real_smul, RingHom.id_apply, smul_eq_mul]
        push_cast; ring) }

theorem argumentForm_apply (β : Fin n → ℝ) (f : M → ℂ) (x : M) (v : TangentSpace I x) :
    argumentForm I β f x v =
      diagonal fun k => ((β k * argDifferential I f x v : ℝ) : ℂ) * Complex.I :=
  rfl

theorem contMDiffAt_entry_mul {x : M} (hf : ∀ i j, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => h y i j) x)
    (hg : ∀ i j, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => g y i j) x) (i j : Fin n) :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => (h y * g y) i j) x := by
  simp only [Matrix.mul_apply]
  exact contMDiffAt_finsetSum fun k _ => (contDiff_fst.mul contDiff_snd :
    ContDiff ℝ ∞ fun w : ℂ × ℂ => w.1 * w.2).contMDiff.contMDiffAt.comp x
      ((hf i k).prodMk_space (hg k j))

namespace IsLocalGauge

theorem matrixDifferential_eq (hA : IsLocalGauge A U h) {x : M} (hx : x ∈ U)
    (v : TangentSpace I x) : matrixDifferential I h x v = h x * A x v :=
  Matrix.ext fun i j => hA.2.2.2 x hx v i j

/-- A gauge on a smaller open set. -/
theorem mono (hA : IsLocalGauge A U h) {V : Set M} (hV : IsOpen V) (hVU : V ⊆ U) :
    IsLocalGauge A V h :=
  ⟨hV, fun x hx => hA.2.1 x (hVU hx), fun i j => (hA.2.2.1 i j).mono hVU,
    fun x hx => hA.2.2.2 x (hVU hx)⟩

/-- A gauge is one for every form with the same values there. -/
theorem congr (hA : IsLocalGauge A U h) (he : ∀ x ∈ U, A x = B x) : IsLocalGauge B U h :=
  ⟨hA.1, hA.2.1, hA.2.2.1, fun x hx => he x hx ▸ hA.2.2.2 x hx⟩

/-- A gauge times a smooth map to the unitary group is a gauge of the transformed form. -/
theorem gaugeTransformOn (hA : IsLocalGauge A U h)
    (hs : ∀ i j, ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun y => g y i j) U)
    (hu : ∀ y ∈ U, g y ∈ unitaryGroup (Fin n) ℂ) :
    IsLocalGauge (Canon.gaugeTransform g A) U fun x => h x * g x := by
  have hgu : ∀ x ∈ U, g x * (g x)ᴴ = 1 := fun x hx => mem_unitaryGroup_iff.1 (hu x hx)
  have hd : ∀ x ∈ U, ∀ i j, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => g y i j) x := fun x hx i j =>
    (hs i j).contMDiffAt (hA.1.mem_nhds hx)
  have hh : ∀ x ∈ U, ∀ i j, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => h y i j) x := fun x hx i j =>
    (hA.2.2.1 i j).contMDiffAt (hA.1.mem_nhds hx)
  refine ⟨hA.1, fun x hx => (hA.2.1 x hx).mul
      ⟨⟨_, _, hgu x hx, mem_unitaryGroup_iff'.1 (hu x hx)⟩, rfl⟩,
    fun i j x hx => (contMDiffAt_entry_mul (hh x hx) (hd x hx) i j).contMDiffWithinAt,
    fun x hx v i j => ?_⟩
  rw [← matrixDifferential_apply (fun y => h y * g y), matrixDifferential_mul
    (fun i j => (hh x hx i j).mdifferentiableAt (by simp))
    (fun i j => (hd x hx i j).mdifferentiableAt (by simp)), hA.matrixDifferential_eq hx,
    gaugeTransform_apply]
  refine congrFun (congrFun ?_ i) j
  rw [mul_assoc (h x) (g x), ← mul_assoc (g x) _ (A x v * g x + _), hgu x hx, one_mul, mul_add,
    mul_assoc]

/-- The product with a commuting gauge is a gauge of the sum. -/
theorem add_of_commute (hA : IsLocalGauge A U h) (hB : IsLocalGauge B U s)
    (hc : ∀ x ∈ U, ∀ v, A x v * s x = s x * A x v) :
    IsLocalGauge (A + B) U fun x => h x * s x := by
  have hd : ∀ {C : MatrixOneForm I M n} {f}, IsLocalGauge C U f → ∀ x ∈ U, ∀ i j,
      ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => f y i j) x :=
    fun hC x hx i j => (hC.2.2.1 i j).contMDiffAt (hA.1.mem_nhds hx)
  refine ⟨hA.1, fun x hx => (hA.2.1 x hx).mul (hB.2.1 x hx),
    fun i j x hx => (contMDiffAt_entry_mul (hd hA x hx) (hd hB x hx) i j).contMDiffWithinAt,
    fun x hx v i j => ?_⟩
  rw [← matrixDifferential_apply (fun y => h y * s y), matrixDifferential_mul
    (fun i j => (hd hA x hx i j).mdifferentiableAt (by simp))
    (fun i j => (hd hB x hx i j).mdifferentiableAt (by simp)), hA.matrixDifferential_eq hx,
    hB.matrixDifferential_eq hx]
  refine congrFun (congrFun ?_ i) j
  show _ = h x * s x * (A x v + B x v)
  rw [mul_add, mul_assoc, hc x hx v, mul_assoc, mul_assoc]

/-- The composite with a smooth map is a gauge of the pullback. -/
theorem comap {C : MatrixOneForm J N n} {V : Set N} {k : N → Matrix (Fin n) (Fin n) ℂ}
    (hC : IsLocalGauge C V k) {π : M → N} {W : Set M} (hW : IsOpen W)
    (hπ : ContMDiffOn I J ∞ π W) (hWV : MapsTo π W V) :
    IsLocalGauge (C.comap I π) W fun x => k (π x) := by
  refine ⟨hW, fun x hx => hC.2.1 _ (hWV hx), fun i j => (hC.2.2.1 i j).comp hπ hWV,
    fun x hx v i j => ?_⟩
  have hc := mfderiv_comp x
    (((hC.2.2.1 i j).contMDiffAt (hC.1.mem_nhds (hWV hx))).mdifferentiableAt (by simp))
    ((hπ.contMDiffAt (hW.mem_nhds hx)).mdifferentiableAt (by simp))
  rw [show (fun y => k (π y) i j) = (fun y => k y i j) ∘ π from rfl, hc]
  exact hC.2.2.2 (π x) (hWV hx) (mfderiv I J π x v) i j

end IsLocalGauge

/-- Where a smooth function has modulus one its argument form is locally pure gauge, by a
diagonal gauge of exponentials. -/
theorem exists_localGauge_argumentForm (β : Fin n → ℝ) {f : M → ℂ} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ f U) (h1 : ∀ y ∈ U, ‖f y‖ = 1) {x : M} (hx : x ∈ U) :
    ∃ (V : Set M) (a : M → ℝ), x ∈ V ∧ V ⊆ U ∧
      (∀ y ∈ V, f y = Complex.exp (a y * Complex.I)) ∧
      IsLocalGauge (argumentForm I β f) V
        fun y => diagonal fun k => Complex.exp (((β k * a y : ℝ) : ℂ) * Complex.I) := by
  obtain ⟨V, a, hV, hxV, hVU, ha, h⟩ := exists_localArg hU hf h1 hx
  refine ⟨V, a, hxV, hVU, fun y hy => (h y hy).1, hV, fun y _ => ?_, fun i j => ?_,
    fun y hy v i j => ?_⟩
  · exact (isUnit_iff_isUnit_det _).2 (by simp [det_diagonal, Finset.prod_ne_zero_iff])
  · rcases eq_or_ne i j with rfl | hij
    · simp only [diagonal_apply_eq]
      exact (show ContDiff ℝ ∞ fun t : ℝ => Complex.exp (((β i * t : ℝ) : ℂ) * Complex.I) from
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
          contDiff_const).cexp).contMDiff.comp_contMDiffOn ha
    · simp only [diagonal_apply_ne _ hij]
      exact contMDiffOn_const
  · have had : MDifferentiableAt I 𝓘(ℝ, ℝ) a y :=
      (ha.contMDiffAt (hV.mem_nhds hy)).mdifferentiableAt (by simp)
    rw [argumentForm_apply, diagonal_mul_diagonal]
    rcases eq_or_ne i j with rfl | hij
    · have hd : HasDerivAt (fun t : ℝ => Complex.exp (((β i * t : ℝ) : ℂ) * Complex.I))
          (Complex.exp (((β i * a y : ℝ) : ℂ) * Complex.I) * ((β i : ℂ) * Complex.I)) (a y) :=
        (((hasDerivAt_id (a y)).const_mul (β i)).ofReal_comp.mul_const Complex.I).cexp.congr_deriv
          (by simp)
      have hm := (hd.hasFDerivAt.hasMFDerivAt.comp y had.hasMFDerivAt).mfderiv
      rw [show (fun z => diagonal (fun k => Complex.exp (((β k * a z : ℝ) : ℂ) * Complex.I)) i i) =
        (fun t : ℝ => Complex.exp (((β i * t : ℝ) : ℂ) * Complex.I)) ∘ a from
          funext fun z => diagonal_apply_eq _ i, hm, diagonal_apply_eq]
      show ((show ℝ from mfderiv I 𝓘(ℝ, ℝ) a y v) : ℂ) *
        (Complex.exp (((β i * a y : ℝ) : ℂ) * Complex.I) * ((β i : ℂ) * Complex.I)) = _
      rw [(h y hy).2 v]
      push_cast
      ring
    · rw [show (fun z => diagonal (fun k => Complex.exp (((β k * a z : ℝ) : ℂ) * Complex.I)) i j) =
        fun _ => 0 from funext fun z => diagonal_apply_ne _ hij, mfderiv_const,
        diagonal_apply_ne _ hij]
      rfl

/-- A diagonal matrix of phases is unitary. -/
theorem diagonal_exp_mem_unitaryGroup (θ : Fin n → ℝ) :
    (diagonal fun k => Complex.exp ((θ k : ℂ) * Complex.I)) ∈ unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
    ← diagonal_one]
  refine congrArg diagonal (funext fun k => ?_)
  rw [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.norm_exp_ofReal_mul_I]
  simp

/-- Powers of a function to the circle, placed on the diagonal, differ by their argument form. -/
theorem matrixDifferential_diagonal_zpow (m : Fin n → ℤ) {f : M → ℂ} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ f U) (h1 : ∀ y ∈ U, ‖f y‖ = 1) {x : M} (hx : x ∈ U)
    (v : TangentSpace I x) :
    matrixDifferential I (fun y => diagonal fun k => f y ^ m k) x v =
      diagonal (fun k => f x ^ m k) * argumentForm I (fun k => (m k : ℝ)) f x v := by
  obtain ⟨V, a, hxV, -, ha, hg⟩ := exists_localGauge_argumentForm (fun k => (m k : ℝ)) hU hf h1 hx
  have e : ∀ y ∈ V, (diagonal fun k => f y ^ m k : Matrix (Fin n) (Fin n) ℂ) =
      diagonal fun k => Complex.exp (((m k * a y : ℝ) : ℂ) * Complex.I) := fun y hy =>
    congrArg diagonal (funext fun k => by
      rw [ha y hy, ← Complex.exp_int_mul]
      push_cast
      ring_nf)
  rw [e x hxV]
  refine Eq.trans (Matrix.ext fun i j => ?_) (hg.matrixDifferential_eq hxV v)
  have he : (fun y => (diagonal fun k => f y ^ m k : Matrix (Fin n) (Fin n) ℂ) i j) =ᶠ[𝓝 x]
      fun y => (diagonal fun k => Complex.exp (((m k * a y : ℝ) : ℂ) * Complex.I) :
        Matrix (Fin n) (Fin n) ℂ) i j :=
    eventually_of_mem (hg.1.mem_nhds hxV) fun y hy => congrFun₂ (e y hy) i j
  exact congrArg (fun L : E →L[ℝ] ℂ => L (show E from v)) he.mfderiv_eq

/-- A diagonal gauge of powers adds its argument form to a diagonal form. -/
theorem gaugeTransform_diagonal_zpow (m : Fin n → ℤ) {f : M → ℂ} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ f U) (h1 : ∀ y ∈ U, ‖f y‖ = 1) {x : M} (hx : x ∈ U)
    {v : TangentSpace I x} {d : Fin n → ℝ}
    (hA : A x v = diagonal fun k => (d k : ℂ) * Complex.I) :
    gaugeTransform (fun y => diagonal fun k => f y ^ m k) A x v =
      diagonal fun k => ((d k + m k * argDifferential I f x v : ℝ) : ℂ) * Complex.I := by
  rw [gaugeTransform_apply, matrixDifferential_diagonal_zpow m hU hf h1 hx, hA,
    argumentForm_apply, diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal,
    diagonal_add, diagonal_mul_diagonal]
  refine congrArg diagonal (funext fun k => ?_)
  have hne : f x ≠ 0 := fun h => by simpa [h] using h1 x hx
  have hu : (starRingEnd ℂ) (f x ^ m k) * f x ^ m k = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_zpow, h1 x hx]
    simp
  rw [Pi.star_apply, Complex.star_def]
  push_cast
  linear_combination ((d k : ℂ) * Complex.I +
    (m k : ℂ) * (argDifferential I f x v : ℂ) * Complex.I) * hu

/-- The gauge transform at a point depends on the gauge only near it. -/
theorem gaugeTransform_congr {g' : M → Matrix (Fin n) (Fin n) ℂ} {x : M} (he : g =ᶠ[𝓝 x] g')
    (A : MatrixOneForm I M n) (v : TangentSpace I x) :
    gaugeTransform g A x v = gaugeTransform g' A x v := by
  have hd : matrixDifferential I g x v = matrixDifferential I g' x v := Matrix.ext fun i j =>
    congrArg (fun L : E →L[ℝ] ℂ => L (show E from v))
      (Filter.EventuallyEq.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℂ)) (f₁ := fun y => g y i j)
        (f := fun y => g' y i j) (he.mono fun y hy => congrFun₂ hy i j))
  rw [gaugeTransform_apply, gaugeTransform_apply, hd, he.self_of_nhds]

end Canon

end
