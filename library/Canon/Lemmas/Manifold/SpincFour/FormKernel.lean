/-
The graded kernel of the Dirac operator of `S ⊗ S*` is the complexified graded harmonic forms.
-/
import Canon.Lemmas.Manifold.SpincFour.DiracBundleGraded
import Canon.Lemmas.Manifold.SpincFour.FormEndomorphismDirac

/-!
# The kernel of the twisted operator

Every section of `S ⊗ S*` is, in one way, the endomorphism of a family of forms plus `i` times
another, and the graded kernel of the twisted Dirac operator is the complexification of the
harmonic families of forms of that grading.

## Main results

* `DeterminantConnection.exists_endomorphismSection_add`, `endomorphismSection_add_eq_zero`.
* `DeterminantConnection.finrank_twistedKernel`.
-/

open Bundle Matrix Module Set Filter
open scoped Manifold ContDiff Matrix Topology Kronecker

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.SpincStructureFour

open CliffordFour

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} (S : SpincStructureFour g o)

/-- The real parts of complex coefficients. -/
def coeffRe (z : Finset (Fin 4) → ℂ) : FormCoeff.Coeff 4 := WithLp.toLp 2 fun T => (z T).re

/-- The imaginary parts of complex coefficients. -/
def coeffIm (z : Finset (Fin 4) → ℂ) : FormCoeff.Coeff 4 := WithLp.toLp 2 fun T => (z T).im

/-- An endomorphism with coefficients `a + i b`. -/
theorem spinorValue_add_I_smul (c : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (a b : FormCoeff.Coeff 4) :
    spinorValue c (fun T => (a T : ℂ) + Complex.I * (b T : ℂ)) =
      formValue (spinGamma c) a + Complex.I • formValue (spinGamma c) b := by
  rw [← spinorValue_ofReal, ← spinorValue_ofReal, ← map_smul, ← map_add]
  rfl

/-- The forms with given coefficients in the frame chosen at a point have these coefficients. -/
theorem pointCoeff_formVector_self (x : M) (p : FormCoeff.Coeff 4) :
    pointCoeff (positiveFrameMap g o x x) (formVector g o x x p) = p :=
  (formCharts g o).coord_vector x x (mem_extChartAt_source x) p

/-- Forms with vanishing coefficients in a frame vanish. -/
theorem eq_zero_of_pointCoeff_eq_zero {x : M} {w : FormsAt 4 x}
    (h : pointCoeff (positiveFrameMap g o x x) w = 0) : w = 0 := by
  have e : formVector g o x x (pointCoeff (positiveFrameMap g o x x) w) = w :=
    (formCharts g o).vector_coord x x (mem_extChartAt_source x) w Submodule.mem_top
  rw [← e, h, map_zero]

/-- **The endomorphisms of two families vanish together only for zero families.** -/
theorem endomorphismSection_add_eq_zero {s t : ∀ x : M, FormsAt 4 x}
    (h : S.endomorphismSection s + Complex.I • S.endomorphismSection t = 0) : s = 0 ∧ t = 0 := by
  have key : ∀ x, pointCoeff (positiveFrameMap g o x x) (s x) = 0 ∧
      pointCoeff (positiveFrameMap g o x x) (t x) = 0 := fun x => by
    have hx := congrFun h x
    have hm : spinorValue (S.frameMatrices (S.indexAt x) (positiveFrameMap g o x x))
        (fun T => (pointCoeff (positiveFrameMap g o x x) (s x) T : ℂ) +
          Complex.I * (pointCoeff (positiveFrameMap g o x x) (t x) T : ℂ)) = 0 := by
      rw [spinorValue_add_I_smul]
      exact Matrix.ext fun a b => congrFun hx (a, b)
    have hz := (S.isSpinFrame_frameMatrices (S.mem_baseSet_at x)
      (isPosOrthoFrame_positiveFrameMap (mem_extChartAt_source x))).spinorValue_bijective.1
        (hm.trans (map_zero _).symm)
    refine ⟨PiLp.ext fun T => ?_, PiLp.ext fun T => ?_⟩
    · simpa using congrArg Complex.re (congrFun hz T)
    · simpa using congrArg Complex.im (congrFun hz T)
  exact ⟨funext fun x => eq_zero_of_pointCoeff_eq_zero (key x).1,
    funext fun x => eq_zero_of_pointCoeff_eq_zero (key x).2⟩

namespace DeterminantConnection

variable {S} (A : DeterminantConnection S)

/-- **A section is the endomorphism of a family plus `i` times another.** -/
theorem exists_endomorphismSection_add {ψ : M → Spinor × Spinor → ℂ}
    (hψ : ψ ∈ A.twistedSpinorBundle.sections) :
    ∃ s t : ∀ x : M, FormsAt 4 x, (∀ q, IsSmoothForm (𝓡 4) fun x => s x q) ∧
      (∀ q, IsSmoothForm (𝓡 4) fun x => t x q) ∧
        ψ = S.endomorphismSection s + Complex.I • S.endomorphismSection t := by
  set z : M → Finset (Fin 4) → ℂ := fun x =>
    wordCoeff (S.frameMatrices (S.indexAt x) (positiveFrameMap g o x x))
      (Matrix.of fun a b => ψ x (a, b))
  set s : ∀ x : M, FormsAt 4 x := fun x => formVector g o x x (coeffRe (z x))
  set t : ∀ x : M, FormsAt 4 x := fun x => formVector g o x x (coeffIm (z x))
  have hψeq : ψ = S.endomorphismSection s + Complex.I • S.endomorphismSection t := by
    funext x p
    show ψ x p = (formValue (spinGamma (S.frameMatrices (S.indexAt x) (positiveFrameMap g o x x)))
        (pointCoeff (positiveFrameMap g o x x) (s x)) +
      Complex.I • formValue (spinGamma (S.frameMatrices (S.indexAt x) (positiveFrameMap g o x x)))
        (pointCoeff (positiveFrameMap g o x x) (t x))) p.1 p.2
    rw [pointCoeff_formVector_self, pointCoeff_formVector_self, ← spinorValue_add_I_smul]
    have e : (fun T => (coeffRe (z x) T : ℂ) + Complex.I * (coeffIm (z x) T : ℂ)) = z x :=
      funext fun T => by
        show ((z x T).re : ℂ) + Complex.I * ((z x T).im : ℂ) = z x T
        rw [mul_comm, Complex.re_add_im]
    rw [e, (S.isSpinFrame_frameMatrices (S.mem_baseSet_at x)
      (isPosOrthoFrame_positiveFrameMap (mem_extChartAt_source x))).spinorValue_wordCoeff]
    rfl
  have hread : ∀ {i : S.Index} {y : M}, y ∈ S.baseSet i →
      ∀ {L : EuclideanSpace ℝ (Fin 4) →L[ℝ] TangentSpace (𝓡 4) y}, IsPosOrthoFrame g o y L → ∀ T,
      wordCoeff (S.frameMatrices i L)
          (Matrix.of fun a b => A.twistedSpinorBundle.coordIn i ψ y (a, b)) T =
        (pointCoeff L (s y) T : ℂ) + Complex.I * (pointCoeff L (t y) T : ℂ) := by
    intro i y hy L hL T
    have e : Matrix.of (fun a b => A.twistedSpinorBundle.coordIn i ψ y (a, b)) =
        spinorValue (S.frameMatrices i L)
          (fun T => (pointCoeff L (s y) T : ℂ) + Complex.I * (pointCoeff L (t y) T : ℂ)) := by
      rw [spinorValue_add_I_smul]
      refine Matrix.ext fun a b => ?_
      have hc : A.twistedSpinorBundle.coordIn i ψ y =
          A.twistedSpinorBundle.coordIn i (S.endomorphismSection s) y +
            Complex.I • A.twistedSpinorBundle.coordIn i (S.endomorphismSection t) y := by
        rw [hψeq]
        simp [UnitaryConnection.coordIn, mulVec_add, mulVec_smul]
      rw [Matrix.of_apply, hc, A.coordIn_endomorphismSection hy hL,
        A.coordIn_endomorphismSection hy hL]
      rfl
    rw [e, (S.isSpinFrame_frameMatrices hy hL).wordCoeff_spinorValue]
  have hsmooth : ∀ (r : ℂ →L[ℝ] ℝ) (w : ∀ x : M, FormsAt 4 x),
      (∀ {i : S.Index} {y : M}, y ∈ S.baseSet i →
        ∀ {L : EuclideanSpace ℝ (Fin 4) →L[ℝ] TangentSpace (𝓡 4) y}, IsPosOrthoFrame g o y L →
          ∀ T, pointCoeff L (w y) T = r (wordCoeff (S.frameMatrices i L)
            (Matrix.of fun a b => A.twistedSpinorBundle.coordIn i ψ y (a, b)) T)) →
      ∀ q, IsSmoothForm (𝓡 4) fun x => w x q := by
    intro r w hw
    refine (mem_sections_formCharts_iff g o w).1 ⟨fun _ => Submodule.mem_top, fun c v hv => ?_⟩
    refine ContDiffAt.contDiffWithinAt (contDiffAt_euclidean.2 fun T => ?_)
    set y := (extChartAt (𝓡 4) c).symm v
    have hy : y ∈ (extChartAt (𝓡 4) c).source := (extChartAt (𝓡 4) c).map_target hv
    set i := S.indexAt y
    have hF : ContDiffAt ℝ ∞ (positiveFrameInChart g o c) (extChartAt (𝓡 4) c y) := by
      rw [(extChartAt (𝓡 4) c).right_inv hv]
      exact (contDiffOn_positiveFrameInChart c).contDiffAt
        ((isOpen_extChartAt_target c).mem_nhds hv)
    have hX : ∀ a b : Spinor, ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞
        (fun x => A.twistedSpinorBundle.coordIn i ψ x (a, b)) y := fun a b =>
      contMDiffAt_pi_space.1 ((hψ i).contMDiffAt
        ((S.isOpen_baseSet i).mem_nhds (S.mem_baseSet_at y))) (a, b)
    have hentries : ∀ a, ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞
        (fun x => ((setWord (spinGamma (S.frameMatrices i
          (chartedFrame c (positiveFrameInChart g o c) x))) T)ᴴ *
            Matrix.of (fun a b => A.twistedSpinorBundle.coordIn i ψ x (a, b))) a a) y := fun a =>
      contMDiffAt_matrix_mul (contMDiffAt_matrix_conjTranspose
        (S.contMDiffAt_setWord_chartedFrame (S.mem_baseSet_at y) hy hF T)) hX a a
    have hsm : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun x => r ((4 : ℂ)⁻¹ *
        ∑ a, ((setWord (spinGamma (S.frameMatrices i
          (chartedFrame c (positiveFrameInChart g o c) x))) T)ᴴ *
            Matrix.of (fun a b => A.twistedSpinorBundle.coordIn i ψ x (a, b))) a a)) y :=
      (r.contDiff.comp (contDiff_const.mul contDiff_id)).contMDiff.contMDiffAt.comp y
        (ContMDiffAt.sum fun a _ => hentries a)
    have hsymm : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (extChartAt (𝓡 4) c).symm v :=
      (contMDiffOn_extChartAt_symm c).contMDiffAt ((isOpen_extChartAt_target c).mem_nhds hv)
    refine (contMDiffAt_iff_contDiffAt.1 (hsm.comp v hsymm)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_extChartAt_target c).mem_nhds hv,
      hsymm.continuousAt.preimage_mem_nhds ((S.isOpen_baseSet i).mem_nhds (S.mem_baseSet_at y))]
      with v' hv' hi'
    have hx := (extChartAt (𝓡 4) c).map_target hv'
    have hL : IsPosOrthoFrame g o ((extChartAt (𝓡 4) c).symm v')
        (chartedFrame c (positiveFrameInChart g o c) ((extChartAt (𝓡 4) c).symm v')) := by
      have h := isPosOrthoFrame_positiveFrameMap (g := g) (o := o) hx
      rwa [positiveFrameMap_eq hx] at h
    refine Eq.trans ?_ ((hw hi' hL T).trans rfl)
    show pointCoeff (positiveFrameMap g o c ((extChartAt (𝓡 4) c).symm v'))
      (w ((extChartAt (𝓡 4) c).symm v')) T = _
    rw [positiveFrameMap_eq hx]
    rfl
  refine ⟨s, t, hsmooth Complex.reCLM s ?_, hsmooth Complex.imCLM t ?_, hψeq⟩
  · intro i y hy L hL T
    rw [hread hy hL]
    simp
  · intro i y hy L hL T
    rw [hread hy hL]
    simp

/-- The section of a harmonic family. -/
def harmonicSection (e : ℝ) :
    gradedHarmonic g o e →ₗ[ℝ] A.twistedSpinorBundle.sections where
  toFun s := ⟨S.endomorphismSection s.1,
    A.endomorphismSection_mem_sections (isSmoothForm_of_mem_gradedHarmonic s.2)⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' r s := Subtype.ext ((map_smul S.endomorphismSection r s.1).trans rfl)

/-- The grading of the twisted bundle on endomorphisms of forms. -/
theorem grading_mulVec_endomorphismSection (s : ∀ x : M, FormsAt 4 x) (x : M) :
    (CliffordFour.grading ⊗ₖ (1 : Matrix Spinor Spinor ℂ)) *ᵥ S.endomorphismSection s x =
      S.endomorphismSection (signatureStar g o s) x := by
  show (CliffordFour.grading ⊗ₖ (1 : Matrix Spinor Spinor ℂ)) *ᵥ
    (fun p : Spinor × Spinor => S.formEndomorphism x (s x) p.1 p.2) = _
  rw [kronecker_mulVec_entries, transpose_one, Matrix.mul_one, ← S.formEndomorphism_signatureStar]
  rfl

/-- The sections in the kernel of the Dirac operator on which the grading is `e`. -/
def twistedKernel (e : ℝ) : Submodule ℂ A.twistedSpinorBundle.sections :=
  LinearMap.ker A.twistedSpinorBundle.diracOperator ⊓
    LinearMap.ker (A.isGrading_twistedSpinorBundle.sectionMap - (e : ℂ) • LinearMap.id)

variable [T2Space M] [CompactSpace M]

/-- **The graded kernel is the complexification of the graded harmonic families.** -/
theorem finrank_twistedKernel
    (hD : ∀ s : ∀ x : M, FormsAt 4 x, (∀ q, IsSmoothForm (𝓡 4) fun x => s x q) →
      A.twistedSpinorBundle.dirac (S.endomorphismSection s) =
        S.endomorphismSection (totalD s + totalCodiff g o s))
    {e : ℝ} (he : e * e = 1) :
    finrank ℂ (A.twistedKernel e) = finrank ℝ (gradedHarmonic g o e) := by
  have := finiteDimensional_gradedHarmonic g o he
  set b := Module.finBasis ℝ (gradedHarmonic g o e)
  have hmem : ∀ k, A.harmonicSection e (b k) ∈ A.twistedKernel e := fun k => by
    have hk := (b k).2
    have hs := isSmoothForm_of_mem_gradedHarmonic hk
    obtain ⟨h0, h1⟩ := (mem_gradedHarmonic_iff_totalOperator
      ⟨_, (mem_sections_formCharts_iff g o _).2 hs⟩).1 hk
    refine ⟨Subtype.ext ?_, sub_eq_zero.2 (Subtype.ext (funext fun x => ?_))⟩
    · show A.twistedSpinorBundle.dirac (S.endomorphismSection (b k).1) = 0
      rw [hD _ hs, show totalD (b k).1 + totalCodiff g o (b k).1 = 0 from congrArg Subtype.val h0,
        map_zero]
    · show (CliffordFour.grading ⊗ₖ (1 : Matrix Spinor Spinor ℂ)) *ᵥ
        S.endomorphismSection (b k).1 x = (e : ℂ) • S.endomorphismSection (b k).1 x
      rw [grading_mulVec_endomorphismSection, h1, map_smul, Pi.smul_apply, Complex.coe_smul]
  set w : Fin (finrank ℝ (gradedHarmonic g o e)) → A.twistedKernel e := fun k => ⟨_, hmem k⟩
  have hcomb : ∀ c : Fin (finrank ℝ (gradedHarmonic g o e)) → ℂ, ((∑ k, c k • w k).1).1 =
      S.endomorphismSection (∑ k, (c k).re • b k).1 +
        Complex.I • S.endomorphismSection (∑ k, (c k).im • b k).1 := fun c => by
    rw [Submodule.coe_sum, Submodule.coe_sum, Submodule.coe_sum, Submodule.coe_sum]
    simp only [SetLike.val_smul, map_sum, map_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    show c k • S.endomorphismSection (b k).1 = _
    rw [← Complex.coe_smul (c k).re, ← Complex.coe_smul (c k).im, smul_smul, ← add_smul,
      mul_comm Complex.I, Complex.re_add_im]
  have hli : LinearIndependent ℂ w := Fintype.linearIndependent_iff.2 fun c hc k => by
    obtain ⟨h1, h2⟩ := S.endomorphismSection_add_eq_zero
      ((hcomb c).symm.trans (congrArg (fun v : A.twistedKernel e => v.1.1) hc))
    have hre := Fintype.linearIndependent_iff.1 b.linearIndependent _ (Subtype.ext h1) k
    have him := Fintype.linearIndependent_iff.1 b.linearIndependent _ (Subtype.ext h2) k
    exact Complex.ext hre him
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range w) := by
    rintro ⟨ψ, hψ0, hψ1⟩ -
    obtain ⟨s, t, hs, ht, hst⟩ := A.exists_endomorphismSection_add ψ.2
    have hsec : ψ = ⟨_, A.endomorphismSection_mem_sections hs⟩ +
        Complex.I • ⟨_, A.endomorphismSection_mem_sections ht⟩ := Subtype.ext hst
    have hD0 : S.endomorphismSection (totalD s + totalCodiff g o s) +
        Complex.I • S.endomorphismSection (totalD t + totalCodiff g o t) = 0 := by
      have h := congrArg Subtype.val (LinearMap.mem_ker.1 hψ0)
      rw [hsec, map_add, map_smul] at h
      rw [← hD s hs, ← hD t ht]
      exact h
    have hG : S.endomorphismSection (signatureStar g o s - e • s) +
        Complex.I • S.endomorphismSection (signatureStar g o t - e • t) = 0 := by
      funext x
      have h := congrFun (congrArg Subtype.val (sub_eq_zero.1 (LinearMap.mem_ker.1 hψ1))) x
      change (CliffordFour.grading ⊗ₖ (1 : Matrix Spinor Spinor ℂ)) *ᵥ ψ.1 x =
        (e : ℂ) • ψ.1 x at h
      rw [hst, Pi.add_apply, Pi.smul_apply, mulVec_add, mulVec_smul,
        grading_mulVec_endomorphismSection, grading_mulVec_endomorphismSection, smul_add,
        smul_comm (e : ℂ) Complex.I, Complex.coe_smul, Complex.coe_smul] at h
      simp only [map_sub, map_smul, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply,
        smul_sub]
      rw [sub_add_sub_comm, h, sub_self]
    obtain ⟨hsD, htD⟩ := S.endomorphismSection_add_eq_zero hD0
    obtain ⟨hsG, htG⟩ := S.endomorphismSection_add_eq_zero hG
    have hsK : s ∈ gradedHarmonic g o e := (mem_gradedHarmonic_iff_totalOperator
      ⟨s, (mem_sections_formCharts_iff g o _).2 hs⟩).2 ⟨Subtype.ext hsD, sub_eq_zero.1 hsG⟩
    have htK : t ∈ gradedHarmonic g o e := (mem_gradedHarmonic_iff_totalOperator
      ⟨t, (mem_sections_formCharts_iff g o _).2 ht⟩).2 ⟨Subtype.ext htD, sub_eq_zero.1 htG⟩
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).2
      ⟨fun k => (b.repr ⟨s, hsK⟩ k : ℂ) + Complex.I * (b.repr ⟨t, htK⟩ k : ℂ),
        Subtype.ext (Subtype.ext ((hcomb _).trans ?_))⟩
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, mul_zero, sub_self,
      add_zero, zero_add, Basis.sum_repr]
    exact hst.symm
  rw [finrank_eq_card_basis (Basis.mk hli hspan), Fintype.card_fin]

end DeterminantConnection

end Manifold.SpincStructureFour
