/-
The Hodge operators on families of forms that are smooth near a point.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.Manifold.HodgeDecomposition.Inner

/-!
# The Hodge operators near a point

The derivative and the codifferential of forms of all degrees only see a family near the point,
so a family that agrees near a point with a smooth one has there the derivative, the
codifferential and their readings in frames of that one.

## Main definitions

* `Manifold.HasSmoothGerm s x`: the family is smooth near `x`.
* `Manifold.IsLocalOperator L`: a linear operator on smooth families that is local.

## Main results

* `Manifold.isLocalOperator_totalD`, `Manifold.isLocalOperator_totalCodiff`: the two operators.
* `Manifold.HasSmoothGerm.reading_totalD`, `Manifold.HasSmoothGerm.reading_totalCodiff`: readings.
* `Manifold.HasSmoothGerm.totalCodiff_totalCodiff`: the codifferential squares to zero.
-/

open Module Set Filter
open scoped Manifold ContDiff Topology Bundle RealInnerProductSpace

noncomputable section

namespace Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {o : Manifold.Orientation (𝓡 n) M}
  {L L' : (∀ x : M, FormsAt n x) → ∀ x : M, FormsAt n x} {s : ∀ x : M, FormsAt n x} {x : M}

/-- The family agrees near the point with a smooth family. -/
def HasSmoothGerm (s : ∀ x : M, FormsAt n x) (x : M) : Prop :=
  ∃ t : ∀ x : M, FormsAt n x, (∀ q, IsSmoothForm (𝓡 n) fun y => t y q) ∧
    ∀ᶠ y in 𝓝 x, s y = t y

/-- A linear operator on smooth families of forms that only sees a family near the point. -/
structure IsLocalOperator (L : (∀ x : M, FormsAt n x) → ∀ x : M, FormsAt n x) : Prop where
  /-- The value only depends on the germ. -/
  congr : ∀ {s t : ∀ x : M, FormsAt n x} {x : M}, (∀ᶠ y in 𝓝 x, s y = t y) → L s x = L t x
  /-- Smooth families go to smooth families. -/
  isSmooth : ∀ {s : ∀ x : M, FormsAt n x}, (∀ q, IsSmoothForm (𝓡 n) fun y => s y q) →
    ∀ q, IsSmoothForm (𝓡 n) fun y => L s y q
  /-- The operator is additive. -/
  map_add : ∀ {s t : ∀ x : M, FormsAt n x}, (∀ q, IsSmoothForm (𝓡 n) fun y => s y q) →
    (∀ q, IsSmoothForm (𝓡 n) fun y => t y q) → L (s + t) = L s + L t
  /-- The operator commutes with scalars. -/
  map_smul : ∀ (r : ℝ) (s : ∀ x : M, FormsAt n x), L (r • s) = r • L s

/-- A linear combination of smooth families is smooth. -/
theorem isSmoothForm_sum_smul {ι : Type*} (S : Finset ι) (r : ι → ℝ)
    {t : ι → ∀ x : M, FormsAt n x} (ht : ∀ b, ∀ q, IsSmoothForm (𝓡 n) fun y => t b y q) (q : ℕ) :
    IsSmoothForm (𝓡 n) fun y => (∑ b ∈ S, r b • t b) y q := by
  classical
  induction S using Finset.induction with
  | empty => exact isSmoothForm_zero
  | insert a S ha ih =>
    have h : (fun y => (∑ b ∈ insert a S, r b • t b) y q) =
        r a • (fun y => t a y q) + fun y => (∑ b ∈ S, r b • t b) y q := by
      funext y
      rw [Finset.sum_insert ha]
      rfl
    rw [h]
    exact ((ht a q).const_smul _).add ih

/-- An operator is additive at a point where both families have smooth germs. -/
theorem IsLocalOperator.map_add_apply (hL : IsLocalOperator L) {s' : ∀ x : M, FormsAt n x}
    (hs : HasSmoothGerm s x) (hs' : HasSmoothGerm s' x) : L (s + s') x = L s x + L s' x := by
  obtain ⟨t, ht, hst⟩ := hs
  obtain ⟨t', ht', hst'⟩ := hs'
  rw [hL.congr ((hst.and hst').mono fun y hy => congrArg₂ (· + ·) hy.1 hy.2 :
      ∀ᶠ y in 𝓝 x, (s + s') y = (t + t') y), hL.map_add ht ht', Pi.add_apply, hL.congr hst,
    hL.congr hst']

/-- An operator sends a linear combination of smooth germs to the combination of the values. -/
theorem IsLocalOperator.apply_sum {ι : Type*} [Fintype ι] (hL : IsLocalOperator L) (r : ι → ℝ)
    {s : ι → ∀ x : M, FormsAt n x} (hs : ∀ b, HasSmoothGerm (s b) x) :
    L (∑ b, r b • s b) x = ∑ b, r b • L (s b) x := by
  classical
  choose t ht hst using hs
  have hev : ∀ᶠ y in 𝓝 x, (∑ b, r b • s b) y = (∑ b, r b • t b) y :=
    (eventually_all.2 hst).mono fun y hy => by
      simp only [Finset.sum_apply, Pi.smul_apply, hy]
  rw [hL.congr hev]
  have key : ∀ S : Finset ι, L (∑ b ∈ S, r b • t b) = ∑ b ∈ S, r b • L (t b) := fun S => by
    induction S using Finset.induction with
    | empty => simpa using hL.map_smul 0 (0 : ∀ x : M, FormsAt n x)
    | insert a S ha ih =>
      have hs' : ∀ q, IsSmoothForm (𝓡 n) fun y => (r a • t a) y q :=
        fun q => (ht a q).const_smul (r a)
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        hL.map_add hs' (isSmoothForm_sum_smul S r ht), hL.map_smul, ih]
  rw [key, Finset.sum_apply]
  exact Finset.sum_congr rfl fun b _ => congrArg (r b • ·) (hL.congr (hst b)).symm

/-- The image of a smooth germ is a smooth germ. -/
theorem IsLocalOperator.hasSmoothGerm (hL : IsLocalOperator L) (h : HasSmoothGerm s x) :
    HasSmoothGerm (L s) x := by
  obtain ⟨t, ht, hst⟩ := h
  exact ⟨L t, hL.isSmooth ht, (eventually_eventually_nhds.2 hst).mono fun y hy => hL.congr hy⟩

/-- The sum of two local operators is one. -/
theorem IsLocalOperator.add (hL : IsLocalOperator L) (hL' : IsLocalOperator L') :
    IsLocalOperator (L + L') where
  congr h := congrArg₂ (· + ·) (hL.congr h) (hL'.congr h)
  isSmooth hs q := (hL.isSmooth hs q).add (hL'.isSmooth hs q)
  map_add hs ht := by
    simp only [Pi.add_apply, hL.map_add hs ht, hL'.map_add hs ht]
    abel
  map_smul r s := by simp only [Pi.add_apply, hL.map_smul, hL'.map_smul, smul_add]

/-- The composite of two local operators is one. -/
theorem IsLocalOperator.comp (hL : IsLocalOperator L) (hL' : IsLocalOperator L') :
    IsLocalOperator (L ∘ L') where
  congr h := hL.congr ((eventually_eventually_nhds.2 h).mono fun _ hy => hL'.congr hy)
  isSmooth hs := hL.isSmooth (hL'.isSmooth hs)
  map_add hs ht := by
    simp only [Function.comp_apply]
    rw [hL'.map_add hs ht, hL.map_add (hL'.isSmooth hs) (hL'.isSmooth ht)]
  map_smul r s := by simp only [Function.comp_apply, hL'.map_smul, hL.map_smul]

/-- The exterior derivative of forms of all degrees is a local operator. -/
theorem isLocalOperator_totalD : IsLocalOperator (totalD : (∀ x : M, FormsAt n x) → _) where
  congr {s t x} h := funext fun q => by
    match q with
    | 0 => rfl
    | j + 1 => exact extDeriv_congr_of_eventuallyEq (h.mono fun y hy => congrFun hy j)
  isSmooth := isSmoothForm_totalD
  map_add := totalD_add
  map_smul := totalD_smul

/-- The star at a point only depends on the form there. -/
theorem hodgeStar_congr_point {k : ℕ} (l : ℕ)
    {η ζ : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ} (h : η x = ζ x) :
    hodgeStar g o l η x = hodgeStar g o l ζ x := by
  simp only [hodgeStar, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, h]

variable [NeZero n]

/-- The codifferential of forms of all degrees is a local operator. -/
theorem isLocalOperator_totalCodiff : IsLocalOperator (totalCodiff g o) where
  congr {s t x} h := funext fun q => by
    refine congrArg ((-1 : ℝ) ^ (n * q + 1) • ·) (hodgeStar_congr_point _ ?_)
    exact extDeriv_congr_of_eventuallyEq (h.mono fun y hy => hodgeStar_congr_point _ (congrFun hy _))
  isSmooth hs q := (hs (q + 1)).codiff
  map_add hs ht := funext fun x => funext fun q =>
    congrFun (codiff_add (g := g) (o := o) (hs (q + 1)) (ht (q + 1))) x
  map_smul r s := funext fun x => funext fun q =>
    congrFun (codiff_smul (g := g) (o := o) r fun y => s y (q + 1)) x

namespace HasSmoothGerm

omit [NeZero n] in
/-- The exterior derivative squares to zero on smooth germs. -/
theorem totalD_totalD (h : HasSmoothGerm s x) : totalD (totalD s) x = 0 := by
  obtain ⟨t, ht, hst⟩ := h
  refine ((isLocalOperator_totalD.comp isLocalOperator_totalD).congr hst).trans ?_
  funext q
  match q with
  | 0 => rfl
  | 1 =>
    refine congrFun (f := extDeriv (𝓡 n) (fun y => totalD t y 0)) (g := 0) ?_ x
    show extDeriv (𝓡 n) (0 : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin 0]→L[ℝ] ℝ) = 0
    simpa using extDeriv_smul (I := 𝓡 n) (k := 0) (V := ℝ) 0
      (0 : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin 0]→L[ℝ] ℝ)
  | j + 2 => exact congrFun (extDeriv_extDeriv (ht j)) x

/-- The codifferential squares to zero on smooth germs. -/
theorem totalCodiff_totalCodiff (h : HasSmoothGerm s x) :
    totalCodiff g o (totalCodiff g o s) x = 0 := by
  obtain ⟨t, ht, hst⟩ := h
  refine (((isLocalOperator_totalCodiff (g := g) (o := o)).comp
    isLocalOperator_totalCodiff).congr hst).trans ?_
  funext q
  show Manifold.codiff g o q (Manifold.codiff g o (q + 1) fun y => t y (q + 2)) x = 0
  have hd0 : ∀ k, extDeriv (𝓡 n) (0 : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ) = 0 :=
    fun k => by
      simpa using extDeriv_smul (I := 𝓡 n) (V := ℝ) 0
        (0 : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ)
  by_cases hq : q + 2 ≤ n
  · obtain ⟨m, rfl⟩ : ∃ m, n = q + 2 + m := ⟨n - (q + 2), by omega⟩
    unfold Manifold.codiff
    rw [show q + 2 + m - (q + 1) = m + 1 by omega, show q + 2 + m - (q + 1 + 1) = m by omega,
      map_smul, hodgeStar_hodgeStar (show q + 1 + (m + 1) = q + 2 + m by omega), smul_smul,
      extDeriv_smul, extDeriv_extDeriv ((ht _).hodgeStar _)]
    simp
  · have h0 : Manifold.codiff g o (q + 1) (fun y => t y (q + 2)) = 0 := by
      funext y
      exact totalCodiff_of_le t y (q := q + 1) (by omega)
    rw [h0, codiff_zero]
    rfl

variable (g o) in
/-- A smooth germ is a smooth section near the point. -/
theorem exists_section (h : HasSmoothGerm s x) :
    ∃ t : (formCharts g o).sections, ∀ᶠ y in 𝓝 x, s y = t.1 y := by
  obtain ⟨t, ht, hst⟩ := h
  exact ⟨⟨t, (mem_sections_formCharts_iff g o t).2 ht⟩, hst⟩

omit [NeZero n] in
/-- Readings in a chart of families that agree near a point agree near its coordinates. -/
theorem eventually_reading_eq {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (X : DiracSystem.SectionCharts (𝓡 n) M W F) {s t : ∀ x, W x} {c : M}
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ (extChartAt (𝓡 n) c).target)
    (h : ∀ᶠ y in 𝓝 ((extChartAt (𝓡 n) c).symm z), s y = t y) :
    X.reading c s =ᶠ[𝓝 z] X.reading c t :=
  (((continuousOn_extChartAt_symm (I := 𝓡 n) c).continuousAt
    ((isOpen_extChartAt_target c).mem_nhds hz)).eventually h).mono fun w hw => by
      simp only [DiracSystem.SectionCharts.reading, hw]

/-- The reading of the derivative of a smooth germ. -/
theorem reading_totalD {c : M} {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ (extChartAt (𝓡 n) c).target) (h : HasSmoothGerm s ((extChartAt (𝓡 n) c).symm z)) :
    (formCharts g o).reading c (totalD s) z =
      readingExtDeriv g o c ((formCharts g o).reading c s) z := by
  obtain ⟨t, hst⟩ := h.exists_section g o
  rw [readingExtDeriv_congr (eventually_reading_eq _ hz hst),
    ← Manifold.reading_totalD ((mem_sections_formCharts_iff g o _).1 t.2) c hz]
  exact congrArg _ (isLocalOperator_totalD.congr hst)

/-- The reading of the codifferential of a smooth germ. -/
theorem reading_totalCodiff {c : M} {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ (extChartAt (𝓡 n) c).target) (h : HasSmoothGerm s ((extChartAt (𝓡 n) c).symm z)) :
    (formCharts g o).reading c (totalCodiff g o s) z =
      frameCodiff g o c ((formCharts g o).reading c s) z := by
  obtain ⟨t, hst⟩ := h.exists_section g o
  have hev := eventually_reading_eq (formCharts g o) hz hst
  have hst' : (fun y => FormCoeff.star ((formCharts g o).reading c s y)) =ᶠ[𝓝 z]
      fun y => FormCoeff.star ((formCharts g o).reading c t.1 y) := hev.fun_comp _
  have hfc : frameCodiff g o c ((formCharts g o).reading c s) z =
      frameCodiff g o c ((formCharts g o).reading c t.1) z := by
    unfold frameCodiff
    rw [readingExtDeriv_congr hst']
  rw [hfc, ← Manifold.reading_totalCodiff ((mem_sections_formCharts_iff g o _).1 t.2) c hz]
  simp only [DiracSystem.SectionCharts.reading]
  rw [(isLocalOperator_totalCodiff (g := g) (o := o)).congr hst]

end HasSmoothGerm

variable [T2Space M]

/-- A family with a smooth reading near the coordinates of a point has a smooth germ there. -/
theorem hasSmoothGerm_of_contDiffOn {c : M} (hx : x ∈ (extChartAt (𝓡 n) c).source)
    {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O) (hxO : extChartAt (𝓡 n) c x ∈ O)
    (hs : ContDiffOn ℝ ∞ ((formCharts g o).reading c s) O) : HasSmoothGerm s x := by
  set φ := extChartAt (𝓡 n) c
  obtain ⟨χ, hχ, hχs, hχU, -, V, hV, hxV, hV1⟩ := DiracSystem.exists_cutoff
    (isCompact_singleton (x := φ x)) (hO.inter (isOpen_extChartAt_target c))
    (singleton_subset_iff.2 ⟨hxO, φ.map_source hx⟩)
  set f := fun y => χ y • (formCharts g o).reading c s y with hf
  have hfs : ContDiff ℝ ∞ f := DiracSystem.contDiff_smul_of_contDiffOn
    (hO.inter (isOpen_extChartAt_target c)) hχ hχU (hs.mono inter_subset_left)
  have hfsub : Function.support f ⊆ Function.support χ := fun y hy => by
    contrapose! hy
    simp [hf, Function.notMem_support.1 hy]
  have hmem := (formCharts g o).ofReading_mem c hfs (hχs.mono hfsub)
    ((closure_mono hfsub).trans (hχU.trans inter_subset_right))
  refine ⟨_, (mem_sections_formCharts_iff g o _).1 hmem, ?_⟩
  filter_upwards [(isOpen_extChartAt_source (I := 𝓡 n) c).mem_nhds hx,
    (continuousAt_extChartAt' hx).preimage_mem_nhds (hV.mem_nhds (hxV rfl))] with y hy hyV
  rw [DiracSystem.SectionCharts.ofReading, if_pos hy, hf]
  simp only [hV1 _ hyV, one_smul, DiracSystem.SectionCharts.reading]
  rw [φ.left_inv hy, (formCharts g o).vector_coord c y hy _ Submodule.mem_top]

end Manifold

end
