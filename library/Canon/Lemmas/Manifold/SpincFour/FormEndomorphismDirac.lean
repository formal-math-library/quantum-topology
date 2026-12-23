/-
The twisted Dirac operator on the endomorphisms of forms, in a frame parallel at a point.
-/
import Canon.Lemmas.Manifold.SpincFour.FormEndomorphism

/-!
# The Dirac operator of `S ⊗ S*` on forms

At a point where a positive orthonormal frame is parallel Clifford multiplication by the frame is
covariantly constant, so the twisted Dirac operator takes the endomorphism of forms to that of
`∑ k, e k • ∂ k` of the coefficients in the frame.

## Main definition

* `Manifold.HasCommDeriv`: the covariant derivative of a field of endomorphisms at a point.

## Main results

* `Manifold.leviCivita_chartedFrame_eq_zero`: the vectors of the frame are parallel at the point.
* `DeterminantConnection.diracAt_endomorphismSection`: the operator there.
-/

open Bundle Matrix Module Set Filter
open scoped Manifold ContDiff Matrix Topology Kronecker

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]

/-- The matrices `Z` have the covariant derivative `D` at `x` in the direction `v`, for the
connection matrix `Ω` acting by commutators. -/
def HasCommDeriv {κ : Type} [Fintype κ] (Ω : Matrix κ κ ℂ) (Z : M → Matrix κ κ ℂ) (x : M)
    (v : TangentSpace (𝓡 4) x) (D : Matrix κ κ ℂ) : Prop :=
  (∀ a b, MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) (fun y => Z y a b) x) ∧
    matrixDeriv (𝓡 4) Z x v + (Ω * Z x - Z x * Ω) = D

namespace HasCommDeriv

variable {κ : Type} [Fintype κ] [DecidableEq κ] {Ω : Matrix κ κ ℂ} {x : M}
  {v : TangentSpace (𝓡 4) x}

/-- The unit is parallel. -/
theorem one : HasCommDeriv Ω (fun _ => (1 : Matrix κ κ ℂ)) x v 0 :=
  ⟨fun _ _ => mdifferentiableAt_const, by simp [matrixDeriv_const]⟩

omit [DecidableEq κ] in
/-- The Leibniz rule. -/
theorem mul {Z W : M → Matrix κ κ ℂ} {D D' : Matrix κ κ ℂ} (hZ : HasCommDeriv Ω Z x v D)
    (hW : HasCommDeriv Ω W x v D') :
    HasCommDeriv Ω (fun y => Z y * W y) x v (D * W x + Z x * D') := by
  refine ⟨fun a b => ?_, ?_⟩
  · simp only [Matrix.mul_apply]
    have h : ∀ c, HasMFDerivAt (𝓡 4) 𝓘(ℝ, ℂ) (fun y => Z y a c * W y c b) x _ := fun c =>
      (hZ.1 a c).hasMFDerivAt.mul (hW.1 c b).hasMFDerivAt
    have e : (fun y => ∑ c, Z y a c * W y c b) = ∑ c, fun y => Z y a c * W y c b := by
      funext y; simp [Finset.sum_apply]
    rw [e]
    exact (HasMFDerivAt.sum (t := Finset.univ) fun c _ => h c).mdifferentiableAt
  · rw [matrixDeriv_mul hZ.1 hW.1, ← hZ.2, ← hW.2]
    noncomm_ring

omit [DecidableEq κ] in
/-- A sum of products of functions with parallel matrices. -/
theorem sum_smul {ι : Type} [Fintype ι] {f : ι → M → ℝ} {d : ι → ℝ} {W : ι → M → Matrix κ κ ℂ}
    (hf : ∀ T, MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (f T) x)
    (hd : ∀ T, (show ℝ from mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (f T) x v) = d T)
    (hW : ∀ T, HasCommDeriv Ω (W T) x v 0) :
    HasCommDeriv Ω (fun y => ∑ T, f T y • W T y) x v (∑ T, d T • W T x) := by
  have h : ∀ a b T, HasMFDerivAt (𝓡 4) 𝓘(ℝ, ℂ) (fun y => (f T y : ℂ) * W T y a b) x
      ((show TangentSpace (𝓡 4) x →L[ℝ] ℂ from (f T x : ℂ) •
          (show TangentSpace (𝓡 4) x →L[ℝ] ℂ from
            mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (fun y => W T y a b) x)) +
        (show TangentSpace (𝓡 4) x →L[ℝ] ℂ from W T x a b •
          (Complex.ofRealCLM.comp (show TangentSpace (𝓡 4) x →L[ℝ] ℝ from
            mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (f T) x)))) := fun a b T =>
    (Complex.ofRealCLM.hasFDerivAt.hasMFDerivAt.comp x (hf T).hasMFDerivAt).mul
      ((hW T).1 a b).hasMFDerivAt
  have he : ∀ a b, (fun y => (∑ T, f T y • W T y) a b) =
      ∑ T, fun y => (f T y : ℂ) * W T y a b := fun a b => by
    funext y
    simp [Matrix.sum_apply, Complex.real_smul]
  refine ⟨fun a b => ?_, ?_⟩
  · rw [he a b]
    exact (HasMFDerivAt.sum (t := Finset.univ) fun T _ => h a b T).mdifferentiableAt
  · have key : matrixDeriv (𝓡 4) (fun y => ∑ T, f T y • W T y) x v =
        ∑ T, (f T x • matrixDeriv (𝓡 4) (W T) x v + d T • W T x) := by
      ext a b
      rw [matrixDeriv_apply, he a b]
      refine ((congrArg (fun L : TangentSpace (𝓡 4) x →L[ℝ] ℂ => L v)
        (HasMFDerivAt.sum (t := Finset.univ) fun T _ => h a b T).mfderiv).trans
          (_root_.sum_apply _ _ _)).trans ?_
      simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, matrixDeriv_apply,
        Complex.real_smul]
      refine Finset.sum_congr rfl fun T _ => ?_
      show (f T x : ℂ) * (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (fun y => W T y a b) x v) +
        W T x a b * ((show ℝ from mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (f T) x v : ℝ) : ℂ) = _
      rw [hd T]
      exact congrArg₂ (· + ·) Complex.real_smul.symm (mul_comm _ _)
    rw [key, Matrix.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ => ?_
    have h0 := (hW T).2
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, add_assoc, add_comm (d T • W T x), ← add_assoc,
      ← smul_add, h0, smul_zero, zero_add]

end HasCommDeriv

/-- The derivative of a function of the coordinates at the centre of the chart. -/
theorem mfderiv_comp_extChartAt_self {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [IsManifold (𝓡 4) ∞ M] {f : EuclideanSpace ℝ (Fin 4) → G} {c : M}
    (hf : DifferentiableAt ℝ f (extChartAt (𝓡 4) c c)) (v : TangentSpace (𝓡 4) c) :
    MDifferentiableAt (𝓡 4) 𝓘(ℝ, G) (fun y => f (extChartAt (𝓡 4) c y)) c ∧
      (show G from mfderiv (𝓡 4) 𝓘(ℝ, G) (fun y => f (extChartAt (𝓡 4) c y)) c v) =
        fderiv ℝ f (extChartAt (𝓡 4) c c) v := by
  have hev : writtenInExtChartAt (𝓡 4) 𝓘(ℝ, G) c (fun y => f (extChartAt (𝓡 4) c y))
      =ᶠ[𝓝 (extChartAt (𝓡 4) c c)] f := by
    filter_upwards [(isOpen_extChartAt_target c).mem_nhds (mem_extChartAt_target c)] with z hz
    show f (extChartAt (𝓡 4) c ((extChartAt (𝓡 4) c).symm z)) = f z
    rw [(extChartAt (𝓡 4) c).right_inv hz]
  have h : HasMFDerivAt (𝓡 4) 𝓘(ℝ, G) (fun y => f (extChartAt (𝓡 4) c y)) c
      (show TangentSpace (𝓡 4) c →L[ℝ] G from fderiv ℝ f (extChartAt (𝓡 4) c c)) :=
    ⟨hf.continuousAt.comp (continuousAt_extChartAt c),
      (hf.hasFDerivAt.congr_of_eventuallyEq hev).hasFDerivWithinAt⟩
  exact ⟨h.mdifferentiableAt, congrArg (fun L : TangentSpace (𝓡 4) c →L[ℝ] G => L v) h.mfderiv⟩

variable [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}

/-- **The vectors of a frame parallel at the centre have vanishing covariant derivative there.** -/
theorem leviCivita_chartedFrame_eq_zero {c : M}
    {F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hF : ContDiffAt ℝ ∞ F (extChartAt (𝓡 4) c c))
    (hpar : ∀ v w, fderiv ℝ F (extChartAt (𝓡 4) c c) v w =
      -(Riemannian.christoffel (leviCivita.chartMetric g c) (extChartAt (𝓡 4) c c) v
        (F (extChartAt (𝓡 4) c c) w)))
    (w : EuclideanSpace ℝ (Fin 4)) (v : TangentSpace (𝓡 4) c) :
    leviCivita g (fun y => chartedFrame c F y w) c v = 0 := by
  have hc := mem_extChartAt_source (I := 𝓡 4) c
  have hY := contMDiffAt_chartedFrame (v := w) hc hF
  have h := leviCivita.chartField_apply_leviCivita (g := g) (p := c) (mem_chart_source _ c) hY v
  have hz : chartAt (EuclideanSpace ℝ (Fin 4)) c c = extChartAt (𝓡 4) c c := by
    simp
  have hid : ∀ u : TangentSpace (𝓡 4) c, tangentCoordChange (𝓡 4) c c c u = u := fun _ =>
    tangentCoordChange_self hc
  have hev : leviCivita.chartField (fun y => chartedFrame c F y w) c =ᶠ[𝓝 (extChartAt (𝓡 4) c c)]
      fun z => F z w := by
    filter_upwards [(isOpen_extChartAt_target c).mem_nhds (mem_extChartAt_target c)] with z hz'
    have hq := (extChartAt (𝓡 4) c).map_target hz'
    refine Eq.trans ?_ (congrArg (fun z => F z w) ((extChartAt (𝓡 4) c).right_inv hz'))
    exact (tangentCoordChange_comp ⟨⟨hq, mem_extChartAt_source _⟩, hq⟩).trans
      (tangentCoordChange_self hq)
  have hd : DifferentiableAt ℝ F (extChartAt (𝓡 4) c c) := hF.differentiableAt (by simp)
  have hd1 : fderiv ℝ (fun z => F z w) (extChartAt (𝓡 4) c c) v =
      -(Riemannian.christoffel (leviCivita.chartMetric g c) (extChartAt (𝓡 4) c c) v
        (F (extChartAt (𝓡 4) c c) w)) := by
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add]
    exact hpar v w
  have hcw : tangentCoordChange (𝓡 4) c c c (chartedFrame c F c w) =
      F (extChartAt (𝓡 4) c c) w := (hid _).trans (hid _)
  rw [hz, hid, hid, hev.fderiv_eq] at h
  refine h.trans ((congrArg₂ (· + ·) hd1 (congrArg _ hcw)).trans ?_)
  exact neg_add_cancel _

namespace SpincStructureFour.DeterminantConnection

open CliffordFour

variable {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o} (A : DeterminantConnection S)

/-- **The twisted Dirac operator on forms in a frame parallel at the point.** -/
theorem diracAt_endomorphismSection {c : M} {i : S.Index} (hi : c ∈ S.baseSet i)
    {F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    {O : Set (EuclideanSpace ℝ (Fin 4))} (hO : IsOpen O) (hc : extChartAt (𝓡 4) c c ∈ O)
    (hOt : O ⊆ (extChartAt (𝓡 4) c).target) (hF : ContDiffOn ℝ ∞ F O)
    (hpos : ∀ z ∈ O, IsPosOrthoFrame g o ((extChartAt (𝓡 4) c).symm z)
      ((tangentCoordChange (𝓡 4) c ((extChartAt (𝓡 4) c).symm z)
        ((extChartAt (𝓡 4) c).symm z)).comp (F z)))
    (hpar : ∀ v w, fderiv ℝ F (extChartAt (𝓡 4) c c) v w =
      -(Riemannian.christoffel (leviCivita.chartMetric g c) (extChartAt (𝓡 4) c c) v
        (F (extChartAt (𝓡 4) c c) w)))
    {s : ∀ x : M, FormsAt 4 x} (hs : ∀ q, IsSmoothForm (𝓡 4) fun x => s x q) :
    A.twistedSpinorBundle.diracAt i (S.endomorphismSection s) c =
      fun p => formValue (spinGamma (S.frameMatrices i (chartedFrame c F c)))
        (∑ k, FormCoeff.clifford k (fderiv ℝ
          (fun z => FormCoeff.pull (F z) (chartCoeff c s z)) (extChartAt (𝓡 4) c c)
          (F (extChartAt (𝓡 4) c c) (FormCoeff.stdBasis 4 k)))) p.1 p.2 := by
  set z₀ := extChartAt (𝓡 4) c c
  set u := fun z => FormCoeff.pull (F z) (chartCoeff c s z)
  have hsrc := mem_extChartAt_source (I := 𝓡 4) c
  have hFat : ContDiffAt ℝ ∞ F z₀ := hF.contDiffAt (hO.mem_nhds hc)
  have hN : S.baseSet i ∩ ((extChartAt (𝓡 4) c).source ∩ extChartAt (𝓡 4) c ⁻¹' O) ∈ 𝓝 c :=
    inter_mem ((S.isOpen_baseSet i).mem_nhds hi)
      (inter_mem ((isOpen_extChartAt_source c).mem_nhds hsrc)
        ((continuousAt_extChartAt c).preimage_mem_nhds (hO.mem_nhds hc)))
  have hframe : ∀ y ∈ S.baseSet i ∩ ((extChartAt (𝓡 4) c).source ∩ extChartAt (𝓡 4) c ⁻¹' O),
      IsPosOrthoFrame g o y (chartedFrame c F y) := fun y hy => by
    have h := hpos _ hy.2.2
    rwa [(extChartAt (𝓡 4) c).left_inv hy.2.1] at h
  have hL := hframe c ⟨hi, hsrc, hc⟩
  have hu : DifferentiableAt ℝ u z₀ := by
    refine ((FormCoeff.contDiff_pull.contDiffAt.comp _ hFat).clm_apply
      ((contDiffOn_euclidean.2 fun T =>
        (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 4)) ℝ
          (FormCoeff.stdBasis 4 ∘ FormCoeff.enum T)).contDiff.comp_contDiffOn
            (hs T.card c)).contDiffAt
        ((isOpen_extChartAt_target c).mem_nhds (hOt hc)))).differentiableAt (by simp)
  have hnabla : ∀ v : TangentSpace (𝓡 4) c,
      A.twistedSpinorBundle.nabla i (S.endomorphismSection s) c v =
        fun p => formValue (spinGamma (S.frameMatrices i (chartedFrame c F c)))
          (fderiv ℝ u z₀ v) p.1 p.2 := by
    intro v
    set Ω := A.spinorBundle.form i c v
    have hγ : ∀ k, HasCommDeriv Ω
        (fun y => spinGamma (S.frameMatrices i (chartedFrame c F y)) k) c v 0 := fun k => by
      refine ⟨fun a b => (S.contMDiffAt_spinGamma_chartedFrame hi hsrc hFat k a b).mdifferentiableAt
        (by simp), Matrix.ext fun a b => ?_⟩
      refine (A.spinorBundle.parallel i c hi
        (fun y => chartedFrame c F y (FormCoeff.stdBasis 4 k))
        (contMDiffAt_chartedFrame hsrc hFat _) v a b).trans ?_
      rw [leviCivita_chartedFrame_eq_zero hFat hpar, map_zero]
    have hword : ∀ T : Finset (Fin 4), HasCommDeriv Ω
        (fun y => setWord (spinGamma (S.frameMatrices i (chartedFrame c F y))) T) c v 0 := by
      intro T
      unfold setWord
      generalize T.sort (· ≤ ·) = l
      induction l with
      | nil => simpa [word] using HasCommDeriv.one
      | cons a l ih =>
        simp only [word, List.map_cons, List.prod_cons] at ih ⊢
        simpa using (hγ a).mul ih
    have hT : ∀ T, DifferentiableAt ℝ (fun z => u z T) z₀ := fun T =>
      (differentiableAt_euclidean.1 hu) T
    have hsum := HasCommDeriv.sum_smul (Ω := Ω) (v := v)
      (f := fun T y => u (extChartAt (𝓡 4) c y) T) (d := fun T => fderiv ℝ u z₀ v T)
      (fun T => (mfderiv_comp_extChartAt_self (hT T) v).1)
      (fun T => by
        rw [(mfderiv_comp_extChartAt_self (hT T) v).2]
        exact congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ => L v)
          ((EuclideanSpace.proj (𝕜 := ℝ) T).hasFDerivAt.comp z₀ hu.hasFDerivAt).fderiv)
      hword
    have hev : ∀ p : Spinor × Spinor,
        (fun y => A.twistedSpinorBundle.coordIn i (S.endomorphismSection s) y p) =ᶠ[𝓝 c]
          fun y => (∑ T, u (extChartAt (𝓡 4) c y) T •
            setWord (spinGamma (S.frameMatrices i (chartedFrame c F y))) T) p.1 p.2 := fun p => by
      filter_upwards [hN] with y hy
      rw [A.coordIn_endomorphismSection hy.1 (hframe y hy), pointCoeff_chartedFrame hy.2.1 s,
        formValue_apply]
    funext p
    have hmem := A.endomorphismSection_mem_sections hs
    show (show Spinor × Spinor → ℂ from mfderiv (𝓡 4) 𝓘(ℝ, Spinor × Spinor → ℂ)
        (A.twistedSpinorBundle.coordIn i (S.endomorphismSection s)) c v) p +
      (A.twistedSpinorBundle.form i c v *ᵥ
        A.twistedSpinorBundle.coordIn i (S.endomorphismSection s) c) p = _
    have h1 : (show Spinor × Spinor → ℂ from mfderiv (𝓡 4) 𝓘(ℝ, Spinor × Spinor → ℂ)
        (A.twistedSpinorBundle.coordIn i (S.endomorphismSection s)) c v) p =
        matrixDeriv (𝓡 4) (fun y => ∑ T, u (extChartAt (𝓡 4) c y) T •
          setWord (spinGamma (S.frameMatrices i (chartedFrame c F y))) T) c v p.1 p.2 := by
      rw [matrixDeriv_apply]
      refine Eq.trans ?_ (congrArg (fun L : TangentSpace (𝓡 4) c →L[ℝ] ℂ => L v)
        (hev p).mfderiv_eq)
      exact (congrArg (fun L : TangentSpace (𝓡 4) c →L[ℝ] ℂ => L v)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Spinor × Spinor => ℂ) p).hasFDerivAt
          |>.hasMFDerivAt.comp c
            (A.twistedSpinorBundle.mdifferentiableAt_coordIn hmem hi).hasMFDerivAt).mfderiv).symm
    have h2 : A.twistedSpinorBundle.form i c v *ᵥ
        A.twistedSpinorBundle.coordIn i (S.endomorphismSection s) c =
        fun q => (Ω * formValue (spinGamma (S.frameMatrices i (chartedFrame c F c))) (u z₀) -
          formValue (spinGamma (S.frameMatrices i (chartedFrame c F c))) (u z₀) * Ω) q.1 q.2 := by
      rw [A.coordIn_endomorphismSection hi hL, pointCoeff_chartedFrame hsrc s]
      show (Ω ⊗ₖ (1 : Matrix Spinor Spinor ℂ) + (1 : Matrix Spinor Spinor ℂ) ⊗ₖ Ωᴴᵀ) *ᵥ _ = _
      rw [add_mulVec, kronecker_mulVec_entries, kronecker_mulVec_entries, transpose_one,
        transpose_transpose, A.spinorBundle.conjTranspose_form i c hi v, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_neg]
      funext q
      simp only [Pi.add_apply, Matrix.sub_apply, Matrix.neg_apply, sub_eq_add_neg]
      rfl
    rw [h1, h2, ← Matrix.add_apply]
    refine congrArg (fun X : Matrix Spinor Spinor ℂ => X p.1 p.2) ?_
    rw [formValue_apply, formValue_apply]
    exact hsum.2
  obtain ⟨B, hLB, hon, -⟩ := id hL
  have horth : ∀ a b, g.inner c (chartedFrame c F c (FormCoeff.stdBasis 4 a))
      (chartedFrame c F c (FormCoeff.stdBasis 4 b)) = if a = b then 1 else 0 := fun a b => by
    rw [hLB, hLB]; exact hon a b
  have hγc := (S.isSpinFrame_frameMatrices hi hL).isCliffordFamily
  rw [A.twistedSpinorBundle.diracAt_eq_sum i _ horth, map_sum]
  funext p
  rw [Finset.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hnabla, ← hγc.mul_formValue]
  show ((spinGamma (S.frameMatrices i (chartedFrame c F c)) k ⊗ₖ
    (1 : Matrix Spinor Spinor ℂ)) *ᵥ _) p = _
  rw [kronecker_mulVec_entries, transpose_one, Matrix.mul_one]
  have hid : ∀ u : TangentSpace (𝓡 4) c, tangentCoordChange (𝓡 4) c c c u = u := fun _ =>
    tangentCoordChange_self hsrc
  have he : chartedFrame c F c (FormCoeff.stdBasis 4 k) = F z₀ (FormCoeff.stdBasis 4 k) := hid _
  exact congrArg (fun w : EuclideanSpace ℝ (Fin 4) =>
    (spinGamma (S.frameMatrices i (chartedFrame c F c)) k *
    formValue (spinGamma (S.frameMatrices i (chartedFrame c F c))) (fderiv ℝ u z₀ w)) p.1 p.2) he

end SpincStructureFour.DeterminantConnection

end Manifold
