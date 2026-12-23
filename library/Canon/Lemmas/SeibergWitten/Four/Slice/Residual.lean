/-
The residual gauge group acting on the zeros of the equation on the slice.
-/
import Canon.Lemmas.SeibergWitten.Four.Gauge.Residual
import Canon.Lemmas.SeibergWitten.Four.Regular.Phase
import Canon.Lemmas.SpectralFlow.RegularScale.PhaseFibres

/-!
# The residual gauge group on the slice

A gauge transformation `u` whose form `4 π θ(u)` is harmonic, `θ` the angular form, acts on the
slice by the affine map `(φ, a) ↦ (conj u • φ, a + 4 π θ(u))`, bounded in every order, and carries
zeros to zeros.  Gauge equivalent zeros differ by such a map, the constants are the phase rotations
of `(φ, a) ↦ (i φ, 0)`, and equivalent zeros with nearby forms differ by a phase only.  These are
the hypotheses of `SpectralFlow.SemilinearEquation.domMap_fibre` and `domMap_deck` for the relation
of gauge equivalence.

## Main definitions and results

* `Manifold.SpincStructureFour.scaleUnknowns`: the linear part of a gauge transformation.
* `Manifold.SpincStructureFour.DeterminantConnection.gaugeEquivalent_rotate`.
* `Manifold.SpincStructureFour.DeterminantConnection.exists_pos_eq_rotate`.
* `Manifold.SpincStructureFour.DeterminantConnection.exists_gauge_affine`.
-/

open Module Set Filter Topology MeasureTheory UniformSpace Matrix
open scoped Manifold ContDiff RealInnerProductSpace ComplexConjugate

noncomputable section

set_option maxSynthPendingDepth 3

namespace Manifold.SpincStructureFour

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o}

/-- Sections of unknowns with the same spinor and the same one-form are equal. -/
theorem slicePoint_ext {p p' : S.sliceCharts.sections}
    (hp : S.domainCharts.fstGrading S.codomainCharts p = p)
    (hp' : S.domainCharts.fstGrading S.codomainCharts p' = p')
    (hs : S.sliceSpinor p = S.sliceSpinor p') (hf : S.sliceForm p = S.sliceForm p') : p = p' := by
  rw [eq_slicePoint_of_fstGrading hp, eq_slicePoint_of_fstGrading hp']
  simp only [hs, hf]

variable (S) in
/-- The spinor of the unknowns times a function, the one-form kept, the equations dropped: the
linear part of a gauge transformation. -/
def scaleUnknowns (f : M → ℂ) (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f) :
    S.sliceCharts.sections →ₗ[ℝ] S.sliceCharts.sections where
  toFun p := S.slicePoint (plusMul f hf (S.sliceSpinor p)) (S.isSmoothForm_sliceForm p)
  map_add' p q := Subtype.ext <| funext fun x => by
    show ((((f x.base • ((p.1 x).1.1 + (q.1 x).1.1) : Fin 2 → ℂ),
      (p.1 x).1.2 + (q.1 x).1.2), 0) : S.SliceFibre x) =
      ((f x.base • (p.1 x).1.1, (p.1 x).1.2), 0) + ((f x.base • (q.1 x).1.1, (q.1 x).1.2), 0)
    rw [smul_add, Prod.mk_add_mk, Prod.mk_add_mk, add_zero]
  map_smul' s p := Subtype.ext <| funext fun x => by
    show ((((f x.base • (s • (p.1 x).1.1)) : Fin 2 → ℂ), s • (p.1 x).1.2), 0) =
      (s • ((f x.base • (p.1 x).1.1, (p.1 x).1.2), 0) : S.SliceFibre x)
    rw [Prod.smul_mk, Prod.smul_mk, smul_zero, smul_comm s]

variable {f : M → ℂ} {hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f}

/-- Its spinor. -/
theorem sliceSpinor_scaleUnknowns (p : S.sliceCharts.sections) :
    S.sliceSpinor (S.scaleUnknowns f hf p) = plusMul f hf (S.sliceSpinor p) :=
  rfl

/-- Its one-form. -/
theorem sliceForm_scaleUnknowns (p : S.sliceCharts.sections) :
    S.sliceForm (S.scaleUnknowns f hf p) = S.sliceForm p :=
  rfl

/-- Its values lie in the unknowns. -/
theorem fstGrading_scaleUnknowns (p : S.sliceCharts.sections) :
    S.domainCharts.fstGrading S.codomainCharts (S.scaleUnknowns f hf p) =
      S.scaleUnknowns f hf p :=
  rfl

/-- The spinor of the generator. -/
theorem sliceSpinor_phaseGenerator (p : S.sliceCharts.sections) :
    S.sliceSpinor (S.phaseGenerator p) = Complex.I • S.sliceSpinor p :=
  rfl

/-- The generator drops the one-form. -/
theorem sliceForm_phaseGenerator (p : S.sliceCharts.sections) :
    S.sliceForm (S.phaseGenerator p) = 0 :=
  rfl

/-- The rotation of a section by the number `c` multiplies the spinor by `c`. -/
theorem sliceSpinor_rotate (c : ℂ) (p : S.sliceCharts.sections) :
    S.sliceSpinor (p + c.im • S.phaseGenerator p +
      (1 - c.re) • S.phaseGenerator (S.phaseGenerator p)) = c • S.sliceSpinor p := by
  simp only [map_add, map_smul, sliceSpinor_phaseGenerator]
  rw [smul_smul Complex.I Complex.I, Complex.I_mul_I, ← Complex.coe_smul (1 - c.re),
    ← Complex.coe_smul c.im, smul_smul, smul_smul]
  conv_rhs => rw [← Complex.re_add_im c]
  push_cast
  module

/-- The rotations keep the one-form. -/
theorem sliceForm_rotate (c : ℂ) (p : S.sliceCharts.sections) :
    S.sliceForm (p + c.im • S.phaseGenerator p +
      (1 - c.re) • S.phaseGenerator (S.phaseGenerator p)) = S.sliceForm p := by
  simp [sliceForm_phaseGenerator]

/-- The spinor of a gauge image. -/
theorem sliceSpinor_gauge {a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ}
    (ha : IsSmoothForm (𝓡 4) a) (p : S.sliceCharts.sections) :
    S.sliceSpinor (S.scaleUnknowns f hf p + S.slicePoint 0 ha) =
      plusMul f hf (S.sliceSpinor p) := by
  rw [map_add, sliceSpinor_scaleUnknowns, sliceSpinor_slicePoint, add_zero]

/-- The one-form of a gauge image. -/
theorem sliceForm_gauge {a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ}
    (ha : IsSmoothForm (𝓡 4) a) (p : S.sliceCharts.sections) :
    S.sliceForm (S.scaleUnknowns f hf p + S.slicePoint 0 ha) = S.sliceForm p + a := by
  rw [map_add, sliceForm_scaleUnknowns, sliceForm_slicePoint]

/-- A gauge image lies in the unknowns. -/
theorem fstGrading_gauge {a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ}
    (ha : IsSmoothForm (𝓡 4) a) (p : S.sliceCharts.sections) :
    S.domainCharts.fstGrading S.codomainCharts (S.scaleUnknowns f hf p + S.slicePoint 0 ha) =
      S.scaleUnknowns f hf p + S.slicePoint 0 ha := by
  rw [map_add]
  rfl

/-- The rotations keep the unknowns. -/
theorem fstGrading_rotate {p : S.sliceCharts.sections}
    (hp : S.domainCharts.fstGrading S.codomainCharts p = p) (c : ℂ) :
    S.domainCharts.fstGrading S.codomainCharts (p + c.im • S.phaseGenerator p +
        (1 - c.re) • S.phaseGenerator (S.phaseGenerator p)) =
      p + c.im • S.phaseGenerator p + (1 - c.re) • S.phaseGenerator (S.phaseGenerator p) := by
  exact (map_add _ _ _).trans (congrArg₂ (· + ·) ((map_add _ _ _).trans (congrArg₂ (· + ·) hp
      ((map_smul _ _ _).trans (congrArg (c.im • ·) (fstGrading_phaseGenerator p)))))
    ((map_smul _ _ _).trans (congrArg ((1 - c.re) • ·) (fstGrading_phaseGenerator _))))

/-- The part of a section of unknowns fixed by the rotations is its one-form. -/
theorem add_phaseGenerator_phaseGenerator {p : S.sliceCharts.sections}
    (hp : S.domainCharts.fstGrading S.codomainCharts p = p) :
    p + S.phaseGenerator (S.phaseGenerator p) =
      S.slicePoint 0 (S.isSmoothForm_sliceForm p) := by
  refine slicePoint_ext ((map_add _ _ _).trans
    (congrArg₂ (· + ·) hp (fstGrading_phaseGenerator _))) rfl ?_ ?_
  · simp only [map_add, sliceSpinor_phaseGenerator, sliceSpinor_slicePoint, smul_smul,
      Complex.I_mul_I, neg_smul, one_smul, add_neg_cancel]
  · simp [sliceForm_phaseGenerator]

variable (S) in
/-- A harmonic one-form as a section of unknowns. -/
def harmonicSection : harmonicForms g o 1 →ₗ[ℝ] S.sliceCharts.sections where
  toFun h := S.slicePoint 0 h.2.1
  map_add' _ _ := slicePoint_ext rfl (by rw [map_add]; rfl) (by simp) (by simp)
  map_smul' _ _ := slicePoint_ext rfl (by rw [map_smul]; rfl) (by simp) (by simp)

/-- Its one-form. -/
theorem sliceForm_harmonicSection (h : harmonicForms g o 1) :
    S.sliceForm (S.harmonicSection h) = h.1 :=
  rfl

/-- Different harmonic forms are different sections. -/
theorem harmonicSection_injective : Function.Injective (S.harmonicSection) :=
  fun h h' he => Subtype.ext <| by
    rw [← sliceForm_harmonicSection h, ← sliceForm_harmonicSection h', he]

namespace DeterminantConnection

variable (A : DeterminantConnection S)

/-- The configuration of a section of the slice at `A`. -/
def sliceConfiguration (p : S.sliceCharts.sections) : Configuration S :=
  ⟨A.addForm (S.sliceForm p) (S.isSmoothForm_sliceForm p), S.sliceSpinor p⟩

/-- Gauge equivalence of the configurations of two sections. -/
theorem gaugeEquivalent_sliceConfiguration_iff (p p' : S.sliceCharts.sections) :
    Configuration.GaugeEquivalent (A.sliceConfiguration p) (A.sliceConfiguration p') ↔
      ∃ u : M → ℂ, ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ u ∧ (∀ x, ‖u x‖ = 1) ∧
        S.sliceForm p' = S.sliceForm p + (4 * Real.pi) • angularForm (𝓡 4) u ∧
        ∀ x, (S.sliceSpinor p').1 x = conj (u x) • (S.sliceSpinor p).1 x :=
  gaugeEquivalent_addForm_iff A (S.isSmoothForm_sliceForm p) (S.isSmoothForm_sliceForm p')
    (S.sliceSpinor p) (S.sliceSpinor p')

/-- A section is gauge equivalent to its rotations. -/
theorem gaugeEquivalent_rotate (p : S.sliceCharts.sections) {c : ℂ} (hc : ‖c‖ = 1) :
    Configuration.GaugeEquivalent (A.sliceConfiguration p) (A.sliceConfiguration
      (p + c.im • S.phaseGenerator p + (1 - c.re) • S.phaseGenerator (S.phaseGenerator p))) := by
  refine (A.gaugeEquivalent_sliceConfiguration_iff _ _).2
    ⟨fun _ => conj c, contMDiff_const, fun _ => by simp [hc], ?_, fun y => ?_⟩
  · rw [sliceForm_rotate, CircleLattice.angularForm_const, smul_zero, add_zero]
  · rw [sliceSpinor_rotate, Complex.conj_conj]
    rfl

/- The linear structures of the sections are deeply nested submodules, and unifying them is what
costs. -/
set_option maxHeartbeats 800000 in
/-- **Gauge equivalent sections on the slice with nearby forms differ by a phase only**, the forms
measured by any linear injection into a normed space. -/
theorem exists_pos_eq_rotate_of_injective [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : S.sliceCharts.sections →ₗ[ℝ] X) (he : Function.Injective e) :
    ∃ δ > (0 : ℝ), ∀ p p' : S.sliceCharts.sections,
      S.domainCharts.fstGrading S.codomainCharts p = p →
      S.domainCharts.fstGrading S.codomainCharts p' = p' →
      codifferentialOne g o (S.sliceForm p) = 0 → codifferentialOne g o (S.sliceForm p') = 0 →
      Configuration.GaugeEquivalent (A.sliceConfiguration p) (A.sliceConfiguration p') →
      ‖e ((p' + S.phaseGenerator (S.phaseGenerator p')) -
          (p + S.phaseGenerator (S.phaseGenerator p)))‖ < δ →
      ∃ c : ℂ, ‖c‖ = 1 ∧ p' =
        p + c.im • S.phaseGenerator p + (1 - c.re) • S.phaseGenerator (S.phaseGenerator p) := by
  obtain ⟨δ, hδ, hdisc⟩ := exists_pos_eq_zero_of_angularForm (e ∘ₗ S.harmonicSection)
    (he.comp harmonicSection_injective)
  refine ⟨δ, hδ, fun p p' hp hp' hd hd' h hnorm => ?_⟩
  have hex := (A.gaugeEquivalent_sliceConfiguration_iff p p').1 h
  obtain ⟨u, hu, h1, hform, hs⟩ := hex
  have hh := mem_harmonicForms_of_codifferentialOne (g := g) (o := o)
    (S.isSmoothForm_sliceForm p) hd hd' hu h1 hform
  have hdiff : S.slicePoint 0 (S.isSmoothForm_sliceForm p') -
      S.slicePoint 0 (S.isSmoothForm_sliceForm p) = S.harmonicSection ⟨_, hh⟩ :=
    slicePoint_ext (map_sub _ _ _) rfl
      ((map_sub _ _ _).trans (sub_self (0 : S.plusSections)))
      ((map_sub _ _ _).trans (sub_eq_of_eq_add' hform))
  rw [add_phaseGenerator_phaseGenerator hp, add_phaseGenerator_phaseGenerator hp', hdiff] at hnorm
  have hzero : (4 * Real.pi) • angularForm (𝓡 4) u = 0 :=
    congrArg Subtype.val (hdisc ⟨_, hh⟩ u hu h1 rfl hnorm)
  obtain ⟨c, hc, huc⟩ := exists_eq_const_of_angularForm_eq_zero hu h1
    ((smul_eq_zero.1 hzero).resolve_left (by positivity))
  refine ⟨conj c, by simpa using hc,
    slicePoint_ext hp' (fstGrading_rotate hp (conj c)) ?_ ?_⟩
  · refine Eq.trans ?_ (sliceSpinor_rotate (conj c) p).symm
    exact Subtype.ext <| funext fun w => by rw [hs w, huc w]; rfl
  · refine Eq.trans ?_ (sliceForm_rotate (conj c) p).symm
    rw [hform, hzero, add_zero]

variable [T2Space M] [CompactSpace M]

/-- The linear part of a gauge transformation is bounded in every order. -/
theorem isScaleBounded_scaleUnknowns (f : M → ℂ) (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f) (m : ℕ) :
    A.solvable_sliceOperator.IsScaleBounded m m (S.scaleUnknowns f hf) :=
  S.sliceCharts.isScaleBounded_of_fibrewise volume A.isDirac_sliceOperator
    (S.scaleUnknowns f hf)
    (fun x => (LinearMap.inl ℝ _ _ ∘ₗ LinearMap.prodMap (f x.base • LinearMap.id)
      LinearMap.id ∘ₗ LinearMap.fst ℝ _ _ : S.SliceFibre x →ₗ[ℝ] S.SliceFibre x))
    (fun _ _ => rfl) m

variable {ξ η : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ} {hξ : IsSmoothForm (𝓡 4) ξ}
  {hsd : IsSelfDual g o ξ}

/-- Being in the unknowns, read with the grading. -/
theorem sliceEquation_P_apply_eq_iff (p : S.sliceCharts.sections) :
    (A.sliceEquation hξ hsd).P p = p ↔ S.domainCharts.fstGrading S.codomainCharts p = p :=
  Iff.rfl

/-- The linear part of a gauge transformation has values in the unknowns. -/
theorem sliceEquation_P_scaleUnknowns (f : M → ℂ) (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f)
    (p : S.sliceCharts.sections) :
    (A.sliceEquation hξ hsd).P (S.scaleUnknowns f hf p) = S.scaleUnknowns f hf p :=
  (A.sliceEquation_P_apply_eq_iff _).2 (fstGrading_scaleUnknowns p)

variable {p p' : S.sliceCharts.sections}

/-- The zeros of the equation among the sections of unknowns. -/
theorem sliceEquation_zero_iff (hp : (A.sliceEquation hξ hsd).P p = p) :
    A.sliceOperator p + (A.sliceEquation hξ hsd).B p p + (A.sliceEquation hξ hsd).src = 0 ↔
      (∀ x, (A.diracPlus (S.sliceSpinor p)).1 x + (Complex.I / 2) •
        (S.oneFormAction (S.indexAt x) x (S.sliceForm p x) *ᵥ (S.sliceSpinor p).1 x) = 0) ∧
      selfDualPart g o (extDeriv (𝓡 4) (S.sliceForm p)) -
          S.spinorTwoFormField (S.sliceSpinor p).1 (S.sliceSpinor p).1 + ξ = 0 ∧
      codifferentialOne g o (S.sliceForm p) = 0 := by
  have hp' := (A.sliceEquation_P_apply_eq_iff p).1 hp
  conv_lhs =>
    rw [eq_slicePoint_of_fstGrading hp',
      show (A.sliceEquation hξ hsd).B = A.sliceQuad from rfl]
  exact A.sliceEquation_eq_zero_iff hξ hsd _ (S.isSmoothForm_sliceForm p)

/-- A zero in the unknowns satisfies the slice condition. -/
theorem codifferentialOne_eq_zero (hp : (A.sliceEquation hξ hsd).P p = p)
    (h0 : A.sliceOperator p + (A.sliceEquation hξ hsd).B p p + (A.sliceEquation hξ hsd).src = 0) :
    codifferentialOne g o (S.sliceForm p) = 0 :=
  ((A.sliceEquation_zero_iff hp).1 h0).2.2

variable (hξη : ξ = selfDualPart g o A.curvature - η) (hη : IsSelfDual g o η)

include hξη hη in
/-- A section of unknowns on the slice whose configuration is gauge equivalent to that of a zero is
a zero. -/
theorem sliceEquation_eq_zero_of_gaugeEquivalent (hp : (A.sliceEquation hξ hsd).P p = p)
    (hp' : (A.sliceEquation hξ hsd).P p' = p')
    (h0 : A.sliceOperator p + (A.sliceEquation hξ hsd).B p p + (A.sliceEquation hξ hsd).src = 0)
    (h : Configuration.GaugeEquivalent (A.sliceConfiguration p) (A.sliceConfiguration p'))
    (hd : codifferentialOne g o (S.sliceForm p') = 0) :
    A.sliceOperator p' + (A.sliceEquation hξ hsd).B p' p' + (A.sliceEquation hξ hsd).src = 0 := by
  obtain ⟨hD, hF, -⟩ := (A.sliceEquation_zero_iff hp).1 h0
  refine (A.sliceEquation_zero_iff hp').2 ?_
  subst hξη
  obtain ⟨h1, h2⟩ := (A.isMonopole_addForm_iff (S.isSmoothForm_sliceForm p') (S.sliceSpinor p') hη).1
    (h.isMonopole
      ((A.isMonopole_addForm_iff (S.isSmoothForm_sliceForm p) (S.sliceSpinor p) hη).2 ⟨hD, hF⟩))
  exact ⟨h1, h2, hd⟩

include hξη hη in
/-- The image of a zero by a transformation with harmonic form is a gauge equivalent zero, and is
irreducible with it. -/
theorem sliceEquation_gauge {u : M → ℂ} (hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ u) (h1 : ∀ x, ‖u x‖ = 1)
    (hh : (4 * Real.pi) • angularForm (𝓡 4) u ∈ harmonicForms g o 1)
    {w q : S.sliceCharts.sections} (hw : (A.sliceEquation hξ hsd).P w = w)
    (hw0 : A.sliceOperator w + (A.sliceEquation hξ hsd).B w w + (A.sliceEquation hξ hsd).src = 0)
    (hq : (A.sliceEquation hξ hsd).P q = q)
    (hform : S.sliceForm q = S.sliceForm w + (4 * Real.pi) • angularForm (𝓡 4) u)
    (hspin : S.sliceSpinor q = plusMul _ (contMDiff_conj_comp hu) (S.sliceSpinor w)) :
    A.sliceOperator q + (A.sliceEquation hξ hsd).B q q + (A.sliceEquation hξ hsd).src = 0 ∧
      Configuration.GaugeEquivalent (A.sliceConfiguration q) (A.sliceConfiguration w) ∧
      (S.phaseGenerator w ≠ 0 → S.phaseGenerator q ≠ 0) := by
  have he : Configuration.GaugeEquivalent (A.sliceConfiguration w) (A.sliceConfiguration q) :=
    (A.gaugeEquivalent_sliceConfiguration_iff w q).2
      ⟨u, hu, h1, hform, fun x => congrFun (congrArg Subtype.val hspin) x⟩
  have hc := codiff_eq_zero_of_mem_harmonicForms hh
  refine ⟨A.sliceEquation_eq_zero_of_gaugeEquivalent hξη hη hw hq hw0 he ?_, he.symm,
    fun hne => ?_⟩
  · funext x
    show codiff g o 0 (S.sliceForm q) x ![] = 0
    rw [hform, codiff_add (S.isSmoothForm_sliceForm w) hh.1, hc, add_zero]
    exact congrFun (A.codifferentialOne_eq_zero hw hw0) x
  · rw [Ne, phaseGenerator_eq_zero_iff] at hne ⊢
    refine fun hq0 => hne (Subtype.ext <| funext fun x => ?_)
    have hx := congrFun (congrArg Subtype.val (hspin.symm.trans hq0)) x
    refine (smul_eq_zero.1 hx).resolve_left fun hu0 => ?_
    have : ‖conj (u x)‖ = 1 := (Complex.norm_conj _).trans (h1 x)
    rw [show conj (u x) = 0 from hu0, norm_zero] at this
    exact zero_ne_one this

include hξη hη in
/-- **Gauge equivalent zeros are exchanged by an affine map** bounded in order four that carries
zeros to gauge equivalent zeros and irreducible ones to irreducible ones. -/
theorem exists_gauge_affine (hp : (A.sliceEquation hξ hsd).P p = p)
    (hp' : (A.sliceEquation hξ hsd).P p' = p')
    (h0 : A.sliceOperator p + (A.sliceEquation hξ hsd).B p p + (A.sliceEquation hξ hsd).src = 0)
    (h0' : A.sliceOperator p' + (A.sliceEquation hξ hsd).B p' p' +
      (A.sliceEquation hξ hsd).src = 0)
    (h : Configuration.GaugeEquivalent (A.sliceConfiguration p) (A.sliceConfiguration p')) :
    ∃ (L : S.sliceCharts.sections →ₗ[ℝ] S.sliceCharts.sections) (v : S.sliceCharts.sections),
      A.solvable_sliceOperator.IsScaleBounded (3 + 1) (3 + 1) L ∧
        (∀ w, (A.sliceEquation hξ hsd).P (L w) = L w) ∧
        (A.sliceEquation hξ hsd).P v = v ∧ p' = L p + v ∧
        ∀ w, (A.sliceEquation hξ hsd).P w = w →
          A.sliceOperator w + (A.sliceEquation hξ hsd).B w w +
            (A.sliceEquation hξ hsd).src = 0 →
          A.sliceOperator (L w + v) + (A.sliceEquation hξ hsd).B (L w + v) (L w + v) +
              (A.sliceEquation hξ hsd).src = 0 ∧
            Configuration.GaugeEquivalent (A.sliceConfiguration (L w + v))
              (A.sliceConfiguration w) ∧
            (S.phaseGenerator w ≠ 0 → S.phaseGenerator (L w + v) ≠ 0) := by
  have hex := (A.gaugeEquivalent_sliceConfiguration_iff p p').1 h
  obtain ⟨u, hu, h1, hform, hs⟩ := hex
  have hh := mem_harmonicForms_of_codifferentialOne (g := g) (o := o)
    (S.isSmoothForm_sliceForm p) (A.codifferentialOne_eq_zero hp h0)
    (A.codifferentialOne_eq_zero hp' h0') hu h1 hform
  refine ⟨S.scaleUnknowns _ (contMDiff_conj_comp hu), S.slicePoint 0 hh.1,
    A.isScaleBounded_scaleUnknowns _ _ _, A.sliceEquation_P_scaleUnknowns _ _,
    (A.sliceEquation_P_apply_eq_iff _).2 (fstGrading_slicePoint _ _), ?_, fun w hw hw0 => ?_⟩
  · refine slicePoint_ext ((A.sliceEquation_P_apply_eq_iff p').1 hp') (fstGrading_gauge _ _) ?_ ?_
    · exact (Subtype.ext <| funext fun v => hs v).trans (sliceSpinor_gauge _ p).symm
    · exact hform.trans (sliceForm_gauge _ p).symm
  exact A.sliceEquation_gauge hξη hη hu h1 hh hw hw0
    ((A.sliceEquation_P_apply_eq_iff _).2 (fstGrading_gauge _ w)) (sliceForm_gauge _ w)
    (sliceSpinor_gauge _ w)

variable [ConnectedSpace M]

/- Unifying the norm of the sections of the slice with that of the scale is what costs. -/
set_option maxHeartbeats 800000 in
/-- **Gauge equivalent zeros with nearby forms differ by a phase only.** -/
theorem exists_pos_eq_rotate :
    ∃ δ > (0 : ℝ), ∀ p p' : S.sliceCharts.sections, (A.sliceEquation hξ hsd).P p = p →
      (A.sliceEquation hξ hsd).P p' = p' →
      A.sliceOperator p + (A.sliceEquation hξ hsd).B p p + (A.sliceEquation hξ hsd).src = 0 →
      A.sliceOperator p' + (A.sliceEquation hξ hsd).B p' p' + (A.sliceEquation hξ hsd).src = 0 →
      Configuration.GaugeEquivalent (A.sliceConfiguration p) (A.sliceConfiguration p') →
      ‖A.solvable_sliceOperator.embed (3 + 1) ((p' + S.phaseGenerator (S.phaseGenerator p')) -
          (p + S.phaseGenerator (S.phaseGenerator p)))‖ < δ →
      ∃ c : ℂ, ‖c‖ = 1 ∧
        p' = p + c.im • S.phaseGenerator p + (1 - c.re) • S.phaseGenerator (S.phaseGenerator p) := by
  obtain ⟨δ, hδ, h⟩ := A.exists_pos_eq_rotate_of_injective
    (A.solvable_sliceOperator.embed (3 + 1)) (A.solvable_sliceOperator.embed_injective _)
  refine ⟨δ, hδ, fun p p' hp hp' h0 h0' hg hn => ?_⟩
  exact h p p' ((A.sliceEquation_P_apply_eq_iff p).1 hp) ((A.sliceEquation_P_apply_eq_iff p').1 hp')
    (A.codifferentialOne_eq_zero hp h0) (A.codifferentialOne_eq_zero hp' h0') hg hn

end DeterminantConnection

end Manifold.SpincStructureFour
