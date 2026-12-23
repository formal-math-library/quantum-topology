/-
The Hodge operators on forms with values in a flat metric bundle.
-/
import Canon.Lemmas.Analysis.DiracSystem.FlatTwist
import Canon.Lemmas.Manifold.HodgeDecomposition.Local
import Canon.Lemmas.Manifold.HodgeDecomposition.Symmetry

/-!
# The Hodge–de Rham operator with values in a flat metric bundle

A family of tuples of forms, read in the frame of each point, is smooth when its components in
these frames have smooth germs. A local operator acts on such families component by component,
and `d + δ` acts on them as a symmetric system of Dirac type.

## Main definitions

* `Manifold.IsSmoothTuple`: smooth families of tuples.
* `Manifold.flatCharts g o K`: their readings.
* `Manifold.flatLinear`: a local operator on them.
* `Manifold.flatOperator g o K`: `d + δ` on them.

## Main results

* `Manifold.mem_sections_flatCharts_iff`: the sections are the smooth families.
* `Manifold.reading_flatLinear`: a local operator in a chart.
* `Manifold.isDirac_flatOperator`: the operator is of Dirac type.
-/

open Module Set Filter MeasureTheory DiracSystem.SectionCharts
open scoped Manifold ContDiff Topology Bundle RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {n d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {o : Manifold.Orientation (𝓡 n) M} {K : FlatFrames d M}
  {L L' : (∀ x : M, FormsAt n x) → ∀ x : M, FormsAt n x}
  {s : ∀ x : M, Fin d → FormsAt n x} {c x : M}

/-- The components in the frame of each point are smooth near that point. -/
def IsSmoothTuple (K : FlatFrames d M) (s : ∀ x : M, Fin d → FormsAt n x) : Prop :=
  ∀ x a, HasSmoothGerm (fun y => K.act x y (s y) a) x

/-- The components of a smooth family in any frame are smooth. -/
theorem IsSmoothTuple.hasSmoothGerm_act (hs : IsSmoothTuple K s) (hx : x ∈ K.nhds c) (a : Fin d) :
    HasSmoothGerm (fun y => K.act c y (s y) a) x := by
  choose t ht hst using hs x
  refine ⟨∑ b, K.change c x a b • t b, isSmoothForm_sum_smul _ _ ht, ?_⟩
  filter_upwards [K.eventually_act_apply hx s a, eventually_all.2 hst] with y hy hy'
  simp only [hy, Finset.sum_apply, Pi.smul_apply, hy']

/-- A local operator acts on the components in every frame. -/
theorem IsLocalOperator.act_twistOp (hL : IsLocalOperator L) (hs : IsSmoothTuple K s)
    (hx : x ∈ K.nhds c) (a : Fin d) :
    K.act c x (K.twistOp L s x) a = L (fun y => K.act c y (s y) a) x :=
  K.act_twistOp L hx s hL.congr (fun r => hL.apply_sum r (hs x)) a

/-- A local operator keeps smooth families. -/
theorem IsLocalOperator.isSmoothTuple_twistOp (hL : IsLocalOperator L) (hs : IsSmoothTuple K s) :
    IsSmoothTuple K (K.twistOp L s) := fun x a => by
  obtain ⟨t, ht, hst⟩ := hL.hasSmoothGerm (hs x a)
  refine ⟨t, ht, ?_⟩
  filter_upwards [hst, (K.eventually_mem (K.nhds x).mem')] with y hy hm
  rw [hL.act_twistOp hs hm.1, hy]

/-- Local operators compose component by component. -/
theorem IsLocalOperator.twistOp_comp (hL : IsLocalOperator L) (hL' : IsLocalOperator L')
    (hs : IsSmoothTuple K s) : K.twistOp L (K.twistOp L' s) = K.twistOp (L ∘ L') s := by
  funext x a
  refine hL.congr ?_
  filter_upwards [K.eventually_mem (K.nhds x).mem'] with y hy
  exact hL'.act_twistOp hs hy.1 a

/-- An operator that kills smooth germs kills smooth families. -/
theorem twistOp_eq_zero (hs : IsSmoothTuple K s)
    (h : ∀ {t : ∀ x : M, FormsAt n x} {x}, HasSmoothGerm t x → L t x = 0) :
    K.twistOp L s = 0 :=
  funext fun x => funext fun a => h (hs x a)

variable [NeZero n]

variable (g o K) in
/-- The readings of tuples of forms. -/
def flatCharts : DiracSystem.SectionCharts (𝓡 n) (Refined (EuclideanSpace ℝ (Fin n)) M K.nhds)
    (fun x => Fin d → FormsAt n (Refined.toBase x))
    (PiLp 2 fun _ : Fin d => FormCoeff.Coeff n) :=
  (formCharts g o).twist K

variable [T2Space M]

variable (g o K) in
/-- **The sections are the smooth families.** -/
theorem mem_sections_flatCharts_iff (s : ∀ x : M, Fin d → FormsAt n x) :
    (fun x => s (Refined.toBase x)) ∈ (flatCharts g o K).sections ↔ IsSmoothTuple K s := by
  constructor
  · intro h x a
    set c : Refined (EuclideanSpace ℝ (Fin n)) M K.nhds := Refined.toBase.symm x
    exact hasSmoothGerm_of_contDiffOn (mem_extChartAt_source x) (isOpen_extChartAt_target c)
      ((extChartAt (𝓡 n) c).map_source (mem_extChartAt_source c))
      ((contDiffOn_piLp 2).1 (h.2 c) a)
  · intro h
    refine ⟨fun x b _ => Submodule.mem_top, fun c => (contDiffOn_piLp 2).2 fun a z hz => ?_⟩
    set c₀ : M := Refined.toBase c
    have hz' : z ∈ (extChartAt (𝓡 n) c₀).target := Refined.extChartAt_target_subset c hz
    obtain ⟨t, hst⟩ := (h.hasSmoothGerm_act (Refined.toBase_symm_mem c hz) a).exists_section g o
    exact (((t.2.2 c₀).contDiffAt ((isOpen_extChartAt_target c₀).mem_nhds hz')).congr_of_eventuallyEq
      (HasSmoothGerm.eventually_reading_eq _ hz' hst)).contDiffWithinAt

/-- A smooth section as a family over the manifold. -/
def flatTuple (p : (flatCharts g o K).sections) : ∀ x : M, Fin d → FormsAt n x :=
  fun x => p.1 (Refined.toBase.symm x)

/-- The family of a section is smooth. -/
theorem isSmoothTuple_flatTuple (p : (flatCharts g o K).sections) :
    IsSmoothTuple K (flatTuple p) :=
  (mem_sections_flatCharts_iff g o K (flatTuple p)).1 p.2

variable (g o) in
/-- A smooth family as a section. -/
def flatSection (s : ∀ x : M, Fin d → FormsAt n x) (hs : IsSmoothTuple K s) :
    (flatCharts g o K).sections :=
  ⟨fun x => s (Refined.toBase x), (mem_sections_flatCharts_iff g o K s).2 hs⟩

omit [T2Space M] in
/-- Sections with the same family are equal. -/
theorem flatTuple_injective : Function.Injective (flatTuple (g := g) (o := o) (K := K)) :=
  fun _ _ h => Subtype.ext (funext fun x => congrFun h (Refined.toBase x))

/-- The family of the section of a family. -/
@[simp]
theorem flatTuple_flatSection (s : ∀ x : M, Fin d → FormsAt n x) (hs : IsSmoothTuple K s) :
    flatTuple (flatSection g o s hs) = s :=
  rfl

variable (g o K) in
/-- A local operator on smooth families. -/
def flatLinear (L : (∀ x : M, FormsAt n x) → ∀ x : M, FormsAt n x) (hL : IsLocalOperator L) :
    (flatCharts g o K).sections →ₗ[ℝ] (flatCharts g o K).sections where
  toFun p := flatSection g o (K.twistOp L (flatTuple p))
    (hL.isSmoothTuple_twistOp (isSmoothTuple_flatTuple p))
  map_add' p q := flatTuple_injective <| funext fun x => funext fun a => by
    show L (fun y => K.act x y (flatTuple p y + flatTuple q y) a) x = _
    simp only [map_add]
    exact hL.map_add_apply (isSmoothTuple_flatTuple p x a) (isSmoothTuple_flatTuple q x a)
  map_smul' r p := flatTuple_injective <| funext fun x => funext fun a => by
    show L (fun y => K.act x y (r • flatTuple p y) a) x = _
    simp only [map_smul]
    exact congrFun (hL.map_smul r fun y => K.act x y (flatTuple p y) a) x

@[simp]
theorem flatTuple_flatLinear (hL : IsLocalOperator L) (p : (flatCharts g o K).sections) :
    flatTuple (flatLinear g o K L hL p) = K.twistOp L (flatTuple p) :=
  rfl

/-- The components of a local operator in a chart. -/
theorem reading_flatLinear (hL : IsLocalOperator L) (p : (flatCharts g o K).sections)
    (c : Refined (EuclideanSpace ℝ (Fin n)) M K.nhds) {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ (extChartAt (𝓡 n) c).target) (a : Fin d) :
    (flatCharts g o K).reading c (flatLinear g o K L hL p).1 z a =
      (formCharts g o).reading (Refined.toBase c)
        (L fun y => K.act (Refined.toBase c) y (flatTuple p y) a) z :=
  congrArg ((formCharts g o).coord (Refined.toBase c) _)
    (hL.act_twistOp (isSmoothTuple_flatTuple p) (Refined.toBase_symm_mem c hz) a)

variable (g o K) in
/-- **`d + δ` on smooth families of tuples.** -/
def flatOperator : (flatCharts g o K).sections →ₗ[ℝ] (flatCharts g o K).sections :=
  flatLinear g o K (totalD + totalCodiff g o)
    (isLocalOperator_totalD.add isLocalOperator_totalCodiff)

variable (g o K) in
/-- The symbol of the operator in a chart. -/
def flatSymbol (c : Refined (EuclideanSpace ℝ (Fin n)) M K.nhds) (i : Fin n)
    (z : EuclideanSpace ℝ (Fin n)) :
    PiLp 2 (fun _ : Fin d => FormCoeff.Coeff n) →L[ℝ] PiLp 2 (fun _ : Fin d => FormCoeff.Coeff n) :=
  DiracSystem.diagonalCLM d (FormCoeff.Coeff n) (operatorSymbol g o (Refined.toBase c) i z)

variable (g o K) in
/-- The term of order zero of the operator in a chart. -/
def flatZero (c : Refined (EuclideanSpace ℝ (Fin n)) M K.nhds) (z : EuclideanSpace ℝ (Fin n)) :
    PiLp 2 (fun _ : Fin d => FormCoeff.Coeff n) →L[ℝ] PiLp 2 (fun _ : Fin d => FormCoeff.Coeff n) :=
  DiracSystem.diagonalCLM d (FormCoeff.Coeff n) (operatorZero g o (Refined.toBase c) z)

omit [T2Space M] in
/-- The system in a component. -/
theorem flatSystem_apply (c : Refined (EuclideanSpace ℝ (Fin n)) M K.nhds)
    {f : EuclideanSpace ℝ (Fin n) → PiLp 2 fun _ : Fin d => FormCoeff.Coeff n}
    {z : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f z) (a : Fin d) :
    ((∑ i, flatSymbol g o K c i z (fderiv ℝ f z (FormCoeff.stdBasis n i))) +
        flatZero g o K c z (f z)) a =
      (∑ i, operatorSymbol g o (Refined.toBase c) i z
        (fderiv ℝ (fun y => f y a) z (FormCoeff.stdBasis n i))) +
      operatorZero g o (Refined.toBase c) z (f z a) := by
  have hd : fderiv ℝ (fun y => f y a) z =
      (PiLp.proj 2 (fun _ : Fin d => FormCoeff.Coeff n) a).comp (fderiv ℝ f z) := by
    have h := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => FormCoeff.Coeff n) a).hasFDerivAt.comp z
      hf.hasFDerivAt
    exact h.fderiv
  simp only [hd, flatSymbol, flatZero, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply,
    DiracSystem.diagonalCLM_apply]
  rfl

/-- **The operator in a chart.** -/
theorem reading_flatOperator (c : Refined (EuclideanSpace ℝ (Fin n)) M K.nhds)
    (p : (flatCharts g o K).sections) {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ (extChartAt (𝓡 n) c).target) :
    (flatCharts g o K).reading c (flatOperator g o K p).1 z =
      (∑ i, flatSymbol g o K c i z
        (fderiv ℝ ((flatCharts g o K).reading c p.1) z (FormCoeff.stdBasis n i))) +
      flatZero g o K c z ((flatCharts g o K).reading c p.1 z) := by
  refine PiLp.ext fun a => ?_
  have hd : DifferentiableAt ℝ ((flatCharts g o K).reading c p.1) z :=
    ((p.2.2 c).differentiableOn (by simp)).differentiableAt
      ((isOpen_extChartAt_target c).mem_nhds hz)
  have hz' := Refined.extChartAt_target_subset c hz
  set s := fun y => K.act (Refined.toBase c) y (flatTuple p y) a with hs_def
  have hs : HasSmoothGerm s ((extChartAt (𝓡 n) (Refined.toBase c)).symm z) :=
    (isSmoothTuple_flatTuple p).hasSmoothGerm_act (Refined.toBase_symm_mem c hz) a
  have hda : DifferentiableAt ℝ ((formCharts g o).reading (Refined.toBase c) s) z := by
    have h := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => FormCoeff.Coeff n) a).differentiableAt.comp
      z hd
    exact h
  refine (reading_flatLinear _ p c hz a).trans ?_
  rw [flatSystem_apply c hd]
  refine Eq.trans ?_ (operator_eq (Refined.toBase c) hda).symm
  rw [← hs.reading_totalD hz', ← hs.reading_totalCodiff hz']
  exact map_add ((formCharts g o).coord (Refined.toBase c) _) _ _

variable [CompactSpace M]

omit [T2Space M] [CompactSpace M] in
/-- The system in a chart is symmetric against functions with compact support there. -/
theorem integral_inner_flatSystem_symm (c : Refined (EuclideanSpace ℝ (Fin n)) M K.nhds)
    {f w : EuclideanSpace ℝ (Fin n) → PiLp 2 fun _ : Fin d => FormCoeff.Coeff n}
    (hf : ContDiffOn ℝ ∞ f (extChartAt (𝓡 n) c).target) (hw : ContDiff ℝ ∞ w)
    (hws : HasCompactSupport w) (hwU : tsupport w ⊆ (extChartAt (𝓡 n) c).target) :
    ∫ z, (flatCharts g o K).chartDensity c z * ⟪(∑ i, flatSymbol g o K c i z
        (fderiv ℝ f z (FormCoeff.stdBasis n i))) + flatZero g o K c z (f z), w z⟫ =
      ∫ z, (flatCharts g o K).chartDensity c z * ⟪f z, (∑ i, flatSymbol g o K c i z
        (fderiv ℝ w z (FormCoeff.stdBasis n i))) + flatZero g o K c z (w z)⟫ := by
  set c₀ := Refined.toBase c
  set U := (extChartAt (𝓡 n) c₀).target
  set V := (extChartAt (𝓡 n) c).target
  have hVo : IsOpen V := isOpen_extChartAt_target c
  have hUo : IsOpen U := isOpen_extChartAt_target c₀
  have hVU : V ⊆ U := Refined.extChartAt_target_subset c
  obtain ⟨χ, hχ, hχs, hχV, -, O, hO, hwO, hO1⟩ := DiracSystem.exists_cutoff hws hVo hwU
  set f' := fun z => χ z • f z with hf'
  have hfs : ContDiff ℝ ∞ f' := DiracSystem.contDiff_smul_of_contDiffOn hVo hχ hχV hf
  set fa := fun a z => f' z a
  set wa := fun a z => w z a
  have hfa : ∀ a, ContDiff ℝ ∞ (fa a) := (contDiff_piLp 2).1 hfs
  have hwa : ∀ a, ContDiff ℝ ∞ (wa a) := (contDiff_piLp 2).1 hw
  have hwsub : ∀ a, Function.support (wa a) ⊆ Function.support w := fun a z hz => by
    contrapose! hz
    simp [wa, Function.notMem_support.1 hz]
  set ρ := (formCharts g o).chartDensity c₀
  set A := fun (u : EuclideanSpace ℝ (Fin n) → FormCoeff.Coeff n) z =>
    (∑ i, operatorSymbol g o c₀ i z (fderiv ℝ u z (FormCoeff.stdBasis n i))) +
      operatorZero g o c₀ z (u z)
  have hA : ∀ u, ContDiff ℝ ∞ u → ContinuousOn (A u) U := fun u hu =>
    (continuousOn_finsetSum _ fun i _ => (contDiffOn_operatorSymbol c₀ i).continuousOn.clm_apply
      ((hu.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn).add
        ((contDiffOn_operatorZero c₀).continuousOn.clm_apply hu.continuous.continuousOn)
  have hρ : ContinuousOn ρ U := ((formCharts g o).contDiffOn_density c₀).continuousOn
  have hint : ∀ F : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn F U →
      (∀ z ∉ tsupport w, F z = 0) → Integrable F := fun F hc h0 => by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.intro hws h0)
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z ∈ U
    · exact hc.continuousAt (hUo.mem_nhds hz)
    · exact (continuousAt_const (y := (0 : ℝ))).congr ((eventually_mem_set.2
        ((isClosed_tsupport w).isOpen_compl.mem_nhds fun h => hz (hVU (hwU h)))).mono fun y hy =>
          (h0 y hy).symm)
  have hw0 : ∀ a z, z ∉ tsupport w → wa a z = 0 := fun a z hz => by
    simp [wa, image_eq_zero_of_notMem_tsupport hz]
  have hdw : ∀ a z, z ∉ tsupport w → fderiv ℝ (wa a) z = 0 := fun a z hz =>
    fderiv_of_notMem_tsupport ℝ fun h => hz (closure_mono (hwsub a) h)
  have i1 : ∀ a, Integrable fun z => ρ z * ⟪A (fa a) z, wa a z⟫ := fun a =>
    hint _ (hρ.mul ((hA _ (hfa a)).inner (hwa a).continuous.continuousOn))
      fun z hz => by simp [hw0 a z hz]
  have i2 : ∀ a, Integrable fun z => ρ z * ⟪fa a z, A (wa a) z⟫ := fun a =>
    hint _ (hρ.mul ((hfa a).continuous.continuousOn.inner (hA _ (hwa a))))
      fun z hz => by simp [A, hw0 a z hz, hdw a z hz]
  have e1 : ∀ z, (flatCharts g o K).chartDensity c z * ⟪(∑ i, flatSymbol g o K c i z
      (fderiv ℝ f z (FormCoeff.stdBasis n i))) + flatZero g o K c z (f z), w z⟫ =
        ∑ a, ρ z * ⟪A (fa a) z, wa a z⟫ := fun z => by
    by_cases hz : z ∈ tsupport w
    · have hd : DifferentiableAt ℝ f z :=
        (hf.differentiableOn (by simp)).differentiableAt (hVo.mem_nhds (hwU hz))
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hev : (fun y => f y a) =ᶠ[𝓝 z] fa a :=
        ((hO.eventually_mem (hwO hz))).mono fun y hy => by simp [fa, hf', hO1 y hy]
      rw [flatSystem_apply c hd]
      simp only [A, hev.fderiv_eq, show f z a = fa a z from hev.self_of_nhds]
      rfl
    · simp [image_eq_zero_of_notMem_tsupport hz, hw0 _ z hz]
  have e2 : ∀ z, (flatCharts g o K).chartDensity c z * ⟪f z, (∑ i, flatSymbol g o K c i z
      (fderiv ℝ w z (FormCoeff.stdBasis n i))) + flatZero g o K c z (w z)⟫ =
        ∑ a, ρ z * ⟪fa a z, A (wa a) z⟫ := fun z => by
    by_cases hz : z ∈ tsupport w
    · rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [flatSystem_apply c (hw.differentiable (by simp)).differentiableAt]
      simp only [fa, hf', hO1 z (hwO hz), one_smul]
      rfl
    · simp [image_eq_zero_of_notMem_tsupport hz, hw0 _ z hz, fderiv_of_notMem_tsupport ℝ hz, A,
        hdw _ z hz]
  simp only [e1, e2]
  rw [integral_finsetSum _ fun a _ => i1 a, integral_finsetSum _ fun a _ => i2 a]
  exact Finset.sum_congr rfl fun a _ => integral_inner_operator_symm c₀ (hfa a).contDiffOn (hwa a)
    (hws.mono (hwsub a)) ((closure_mono (hwsub a)).trans (hwU.trans hVU))

omit [T2Space M] [CompactSpace M] in
/-- The Gram matrix of the symbol is positive. -/
theorem exists_gram_flatSymbol (c : Refined (EuclideanSpace ℝ (Fin n)) M K.nhds) :
    ∃ G : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ i j, ContDiffOn ℝ ∞ (G i j) (extChartAt (𝓡 n) c).target) ∧
      (∀ i j, ∀ z ∈ (extChartAt (𝓡 n) c).target, ∀ p q,
        ⟪flatSymbol g o K c i z p, flatSymbol g o K c j z q⟫ +
          ⟪flatSymbol g o K c j z p, flatSymbol g o K c i z q⟫ = 2 * G i j z * ⟪p, q⟫) ∧
      ∀ z ∈ (extChartAt (𝓡 n) c).target, ∀ p : Fin n → PiLp 2 (fun _ : Fin d => FormCoeff.Coeff n),
        p ≠ 0 → 0 < ∑ i, ∑ j, G i j z * ⟪p i, p j⟫ := by
  obtain ⟨G, hG, hGa, hGp⟩ :=
    exists_gram_operatorSymbol (g := g) (o := o) (Refined.toBase c)
  have hsub := Refined.extChartAt_target_subset (I := 𝓡 n) c
  refine ⟨G, fun i j => (hG i j).mono hsub, fun i j z hz p q => ?_, fun z hz p hp => ?_⟩
  · rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => hGa i j z (hsub hz) (p a) (q a)
  · have hsum : ∑ i, ∑ j, G i j z * ⟪p i, p j⟫ =
        ∑ a, ∑ i, ∑ j, G i j z * ⟪p i a, p j a⟫ := by
      have h : ∀ i j, G i j z * ⟪p i, p j⟫ = ∑ a, G i j z * ⟪p i a, p j a⟫ := fun i j => by
        rw [PiLp.inner_apply, Finset.mul_sum]
      simp only [h]
      exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
    rw [hsum]
    obtain ⟨a, ha⟩ : ∃ a, (fun i => p i a) ≠ 0 := by
      by_contra h
      push Not at h
      exact hp (funext fun i => PiLp.ext fun a => congrFun (h a) i)
    refine Finset.sum_pos' (fun b _ => ?_) ⟨a, Finset.mem_univ a, hGp z (hsub hz) _ ha⟩
    by_cases hb : (fun i => p i b) = 0
    · refine le_of_eq (Eq.symm (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_))
      rw [show p i b = 0 from congrFun hb i, inner_zero_left, mul_zero]
    · exact (hGp z (hsub hz) _ hb).le

variable (g o K) in
/-- **`d + δ` with values in a flat metric bundle is of Dirac type.** -/
theorem isDirac_flatOperator :
    letI := (flatCharts g o K).normedAddCommGroup volume
    letI := (flatCharts g o K).innerProductSpace volume
    ((flatCharts g o K).readings volume).IsDirac (FormCoeff.stdBasis n) (flatOperator g o K)
      (fun c => flatSymbol g o K c.1) (fun c => flatZero g o K c.1) := by
  let _ := (flatCharts g o K).normedAddCommGroup volume
  let _ := (flatCharts g o K).innerProductSpace volume
  exact
    { isSymmetric := fun p q => (flatCharts g o K).sectionInner_apply_eq volume _
        (flatOperator g o K) (fun c s z hz => reading_flatOperator c s hz)
        (fun c f w hf hw hs hU => integral_inner_flatSystem_symm c hf hw hs hU) p q
      contDiffOn_symbol := fun c i => by
        have h := (DiracSystem.diagonalCLM d (FormCoeff.Coeff n)).contDiff.comp_contDiffOn
          ((contDiffOn_operatorSymbol (g := g) (o := o) (Refined.toBase c.1) i).mono
            (Refined.extChartAt_target_subset c.1))
        exact h
      contDiffOn_zeroOrder := fun c => by
        have h := (DiracSystem.diagonalCLM d (FormCoeff.Coeff n)).contDiff.comp_contDiffOn
          ((contDiffOn_operatorZero (g := g) (o := o) (Refined.toBase c.1)).mono
            (Refined.extChartAt_target_subset c.1))
        exact h
      read_apply := fun c s z hz => reading_flatOperator c.1 s hz
      exists_gram := fun c => exists_gram_flatSymbol c.1 }

end Manifold

end
