/-
The real forms of a bifold of dimension four as complex forms of type `(0, 1)` and `(0, 2)`.
-/
import Canon.Lemmas.TopologicalTheories.Excision.TypeMatrices
import Canon.Lemmas.TopologicalTheories.Excision.WeightedSections
import Canon.Lemmas.InstantonFloer.Webs.Dolbeault

/-!
# Real forms and types

On a bifold of dimension four with an almost complex structure, the operator `∂̄ + ∂̄*` goes from
the forms of type `(0, 1)` with values in `P ⊗ ℂ` to the pairs of a section and a form of type
`(0, 2)`.
These are the real 1-forms and the pairs of a real section and a self-dual 2-form with values in
`P`, and the two complex structures correspond.

## Main definitions

* `InstantonWeb.Dolbeault.complexForm`: the complex form of a real 1-form.
* `InstantonWeb.Dolbeault.realPair`: the real pair of a section and a form of type `(0, 2)`.

## Main results

* `InstantonWeb.Dolbeault.bijOn_complexForm`, `InstantonWeb.Dolbeault.complexForm_oneFormI`.
* `InstantonWeb.Dolbeault.bijOn_realPair`, `InstantonWeb.Dolbeault.realPair_timesI`.
-/

open scoped Matrix
open GaugeAnalysis.FourComplex
open GaugeAnalysis.ComplexField (component end3_ext)

set_option maxSynthPendingDepth 3

noncomputable section

namespace InstantonWeb.Dolbeault

open Set FarTopology.Excision
open scoped Manifold

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S₄ : Set W}
  {A : BifoldAtlas 4 (𝓡 4) W S₄} {g : BifoldMetric A}

section Types

variable (J : ComplexField g) (P : BifoldBundle A)

/-- The 1-forms of type `(0, 1)` with values in the bundle `P` tensored with `ℂ`. -/
def antiOneForms : Set (FrameOneForm A × FrameOneForm A) :=
  {a | P.IsOneForm a.1 ∧ P.IsOneForm a.2 ∧
    ∀ i, antiOne (J.toFun i) (a.1 i, a.2 i) = (a.1 i, a.2 i)}

/-- The pairs of a section and a 2-form of type `(0, 2)` with values in the bundle `P` tensored with
`ℂ`. -/
def antiPairs : Set ((FrameZeroForm A × FrameZeroForm A) × FrameTwoForm A × FrameTwoForm A) :=
  {v | (P.IsZeroForm v.1.1 ∧ P.IsZeroForm v.1.2) ∧ (P.IsTwoForm v.2.1 ∧ P.IsTwoForm v.2.2) ∧
    ∀ i, antiTwo (J.toFun i) (v.2.1 i, v.2.2 i) = (v.2.1 i, v.2.2 i)}

/-- The pairs of a section and a self-dual 2-form with values in the bundle `P`. -/
def selfDualPairs (g : BifoldMetric A) : Set (FrameZeroForm A × FrameTwoForm A) :=
  {v | P.IsZeroForm v.1 ∧ P.IsTwoForm v.2 ∧
    ∀ i, ∀ z ∈ A.domain i, ∀ μ ν, selfDual g v.2 i z μ ν = v.2 i z μ ν}

/-- The complex 1-form of a real one. -/
def complexForm (u : FrameOneForm A) : FrameOneForm A × FrameOneForm A :=
  (fun i => (ofReal (J.toFun i) (u i)).1, fun i => (ofReal (J.toFun i) (u i)).2)

/-- The real pair of a complex section and a form of type `(0, 2)`. -/
def realPair (v : (FrameZeroForm A × FrameZeroForm A) × FrameTwoForm A × FrameTwoForm A) :
    FrameZeroForm A × FrameTwoForm A :=
  let w (i : A.Index) :=
    toReal (g.gram i) (J.toFun i) (v.1.1 i, v.1.2 i) (v.2.1 i, v.2.2 i)
  (fun i => (w i).1, fun i => (w i).2)

end Types

variable {J : ComplexField g} {P : BifoldBundle A}

theorem complexForm_eq (u : FrameOneForm A) : complexForm J u = (u, -J.oneFormI u) := by
  refine Prod.ext rfl (funext fun _ => funext fun _ => funext fun _ => ?_)
  exact (neg_neg _).symm

theorem oneFormI_oneFormI {u : FrameOneForm A} (hu : P.IsOneForm u) :
    J.oneFormI (J.oneFormI u) = -u := by
  refine funext fun i => funext fun z => funext fun μ => ?_
  by_cases hz : z ∈ A.domain i
  · exact GaugeAnalysis.ComplexField.oneFormI_oneFormI J hz u μ
  · simp [ComplexField.oneFormI, hu.2.1 i z hz]

/-- The complex structure on real 1-forms is multiplication by `i`. -/
theorem complexForm_oneFormI {u : FrameOneForm A} (hu : P.IsOneForm u) :
    complexForm J (J.oneFormI u) = timesI (complexForm J u) := by
  rw [complexForm_eq, complexForm_eq, oneFormI_oneFormI hu, timesI, neg_neg, neg_neg]

/-- **The real 1-forms are the forms of type `(0, 1)`.** -/
theorem bijOn_complexForm :
    BijOn (complexForm J) {u | P.IsOneForm u} (antiOneForms J P) := by
  refine ⟨fun u hu => ⟨hu, ?_, fun i => ?_⟩, fun u _ v _ h => congrArg Prod.fst h,
    fun a ha => ⟨a.1, ha.1, ?_⟩⟩
  · rw [complexForm_eq, ← neg_one_smul ℝ (J.oneFormI u)]
    exact GaugeAnalysis.isOneForm_smul _ (GaugeAnalysis.ComplexField.isOneForm_oneFormI J hu)
  · have h : rotate (J.toFun i) (-rotate (J.toFun i) (u i)) = u i :=
      congrFun (congrArg Prod.snd (complexForm_oneFormI (J := J) hu)) i
    replace h : rotate (J.toFun i) (rotate (J.toFun i) (u i)) = -u i :=
      neg_eq_iff_eq_neg.1 (Eq.trans (funext fun z => funext fun μ => by simp [rotate]) h)
    change (2 : ℝ)⁻¹ • ((u i, rotate (J.toFun i) (u i)) + (-rotate (J.toFun i)
      (rotate (J.toFun i) (u i)), rotate (J.toFun i) (u i))) = (u i, rotate (J.toFun i) (u i))
    rw [h, neg_neg, inv_smul_eq_iff₀ two_ne_zero, two_smul]
  · refine Prod.ext rfl (funext fun i => ?_)
    have h := congrArg Prod.snd (ha.2.2 i)
    change (2 : ℝ)⁻¹ • (a.2 i + rotate (J.toFun i) (a.1 i)) = a.2 i at h
    rw [inv_smul_eq_iff₀ two_ne_zero, two_smul] at h
    exact add_left_cancel h

/-- The type `(0, 2)`, read by the functionals on the coefficients. -/
theorem antiTwo_eq_iff {b : FrameTwoForm A × FrameTwoForm A} {i : A.Index}
    (h0 : ∀ z ∉ A.domain i, b.1 i z = 0 ∧ b.2 i z = 0) :
    antiTwo (J.toFun i) (b.1 i, b.2 i) = (b.1 i, b.2 i) ↔
      ∀ z ∈ A.domain i, ∀ c : End3 →ₗ[ℝ] ℝ,
        (J.toFun i z)ᵀ * component c b.1 i z = component c b.2 i z ∧
          component c b.1 i z * J.toFun i z = component c b.2 i z := by
  have h1 (z : Coord 4) (c : End3 →ₗ[ℝ] ℝ) (μ ν : Fin 4) :
      let X := component c b.1 i z
      let Y := component c b.2 i z
      let K := J.toFun i z
      c ((antiTwo (J.toFun i) (b.1 i, b.2 i)).1 z μ ν) =
          ((4 : ℝ)⁻¹ • (X - Kᵀ * Y - Y * K - Kᵀ * X * K)) μ ν ∧
        c ((antiTwo (J.toFun i) (b.1 i, b.2 i)).2 z μ ν) =
          ((4 : ℝ)⁻¹ • (Y + Kᵀ * X + X * K - Kᵀ * Y * K)) μ ν := by
    constructor <;>
    · simp [antiTwo, timesI, rotateLeft, rotateRight, component, Matrix.mul_apply,
        Fin.sum_univ_four]
      ring
  refine ⟨fun h z hz c => (parts_iff (J.square i z hz)).1
      ⟨Matrix.ext fun μ ν => ?_, Matrix.ext fun μ ν => ?_⟩,
    fun h => Prod.ext (funext fun z => funext fun μ => funext fun ν => ?_)
      (funext fun z => funext fun μ => funext fun ν => ?_)⟩
  · rw [← (h1 z c μ ν).1, h]
    rfl
  · rw [← (h1 z c μ ν).2, h]
    rfl
  · by_cases hz : z ∈ A.domain i
    · refine end3_ext fun c => (h1 z c μ ν).1.trans ?_
      rw [((parts_iff (J.square i z hz)).2 (h z hz c)).1]
      rfl
    · simp [antiTwo, timesI, rotateLeft, rotateRight, h0 z hz]
  · by_cases hz : z ∈ A.domain i
    · refine end3_ext fun c => (h1 z c μ ν).2.trans ?_
      rw [((parts_iff (J.square i z hz)).2 (h z hz c)).2]
      rfl
    · simp [antiTwo, timesI, rotateLeft, rotateRight, h0 z hz]

theorem component_realPair (c : End3 →ₗ[ℝ] ℝ) (i : A.Index) (z : Coord 4)
    (v : (FrameZeroForm A × FrameZeroForm A) × FrameTwoForm A × FrameTwoForm A) :
    component c (realPair J v).2 i z =
      (2 : ℝ) • component c v.2.1 i z -
        c (v.1.2 i z) • ((J.toFun i z)ᵀ * g.gram i z) := by
  ext μ ν
  simp [GaugeAnalysis.ComplexField.component, realPair, toReal, mul_comm]

/-- Multiplication by `i` is the complex structure on real pairs. -/
theorem realPair_timesI
    {v : (FrameZeroForm A × FrameZeroForm A) × FrameTwoForm A × FrameTwoForm A}
    (hv : v ∈ antiPairs J P) :
    realPair J (timesI v.1, timesI v.2) = J.valueI (realPair J v) := by
  have h0 (i : A.Index) (z : Coord 4) (hz : z ∉ A.domain i) :
      (v.1.1 i z = 0 ∧ v.1.2 i z = 0) ∧ v.2.1 i z = 0 ∧ v.2.2 i z = 0 :=
    ⟨⟨hv.1.1.2.1 i z hz, hv.1.2.2.1 i z hz⟩, hv.2.1.1.2.1 i z hz, hv.2.1.2.2.1 i z hz⟩
  have h1 (i : A.Index) := (antiTwo_eq_iff fun z hz => (h0 i z hz).2).1 (hv.2.2 i)
  have h2 (i : A.Index) (z : Coord 4) (c : End3 →ₗ[ℝ] ℝ) :
      (component c v.2.1 i z)ᵀ = -component c v.2.1 i z :=
    Matrix.ext fun μ ν => by simp [component, hv.2.1.1.2.2.2.1 i z μ ν]
  refine Prod.ext (funext fun i => funext fun z => ?_)
    (funext fun i => funext fun z => funext fun μ => funext fun ν => ?_)
  · by_cases hz : z ∈ A.domain i
    · obtain ⟨Q, hQ⟩ := GaugeAnalysis.ComplexField.exists_adapted_at J hz
      refine end3_ext fun c => ?_
      rw [GaugeAnalysis.ComplexField.map_valueI_fst, component_realPair,
        valueFst_parts hQ (h2 i z c) ((h1 i z hz c).1.trans (h1 i z hz c).2.symm)]
      exact congrArg c (neg_neg _)
    · simp [realPair, toReal, timesI, ComplexField.valueI, h0 i z hz]
  · by_cases hz : z ∈ A.domain i
    · refine end3_ext fun c => congrFun (congrFun (?_ : component c _ i z = component c _ i z) μ) ν
      have h3 : component c (timesI v.2).1 i z = -component c v.2.2 i z :=
        Matrix.ext fun μ ν => map_neg c _
      have h4 : c ((realPair J v).1 i z) = -c (v.1.1 i z) := map_neg c _
      have h5 : (J.toFun i z)ᵀ * ((J.toFun i z)ᵀ * g.gram i z) = -g.gram i z := by
        rw [← mul_assoc, ← Matrix.transpose_mul, J.square i z hz, Matrix.transpose_neg,
          Matrix.transpose_one, neg_one_mul]
      rw [component_realPair, GaugeAnalysis.ComplexField.component_valueI_snd, component_realPair,
        valueSnd, h3, h4, mul_sub, sub_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.smul_mul, h5, J.orthogonal i z hz, (h1 i z hz c).1, (h1 i z hz c).2]
      change _ - c (v.1.1 i z) • _ = _
      module
    · simp [realPair, toReal, timesI, ComplexField.valueI, h0 i z hz]

theorem isTwoForm_zero : P.IsTwoForm (0 : FrameTwoForm A) :=
  ⟨fun _ _ _ => contDiffOn_const, fun _ _ _ => rfl, fun _ _ _ _ => by simp, fun _ _ _ _ => by simp,
    fun _ _ _ _ _ _ _ _ _ _ => by simp⟩

theorem isZeroForm_neg {f : FrameZeroForm A} (hf : P.IsZeroForm f) : P.IsZeroForm (-f) := by
  convert isZeroForm_add_smul hf hf (-2) using 1
  module

theorem valueI_zero (f : FrameZeroForm A) : (J.valueI (f, 0)).2 = fun i z μ ν =>
    ((J.toFun i z)ᵀ * g.gram i z) μ ν • f i z := by
  funext i z μ ν
  simp [ComplexField.valueI]

/-- A section times the Kähler form is a 2-form. -/
theorem isTwoForm_kahler (hA : A.IsOriented) {f : FrameZeroForm A} (hf : P.IsZeroForm f) :
    P.IsTwoForm fun i z μ ν => ((J.toFun i z)ᵀ * g.gram i z) μ ν • f i z :=
  valueI_zero (J := J) f ▸ GaugeAnalysis.ComplexField.isTwoForm_valueI J hA hf isTwoForm_zero

/-- **The pairs of a section and a self-dual 2-form are the pairs of a complex section and a form of
type `(0, 2)`.** -/
theorem bijOn_realPair (hA : A.IsOriented) :
    BijOn (realPair J) (antiPairs J P) (selfDualPairs P g) := by
  have hsnd (v : (FrameZeroForm A × FrameZeroForm A) × FrameTwoForm A × FrameTwoForm A) :
      (realPair J v).2 = (2 : ℝ) • v.2.1 -
        fun i z μ ν => ((J.toFun i z)ᵀ * g.gram i z) μ ν • v.1.2 i z := rfl
  refine ⟨fun v hv => ⟨isZeroForm_neg hv.1.1, ?_, fun i z hz μ ν => end3_ext fun c => ?_⟩,
    fun v hv w hw h => ?_, fun v hv => ?_⟩
  · rw [hsnd]
    convert isTwoForm_add_smul (isTwoForm_add_smul hv.2.1.1 hv.2.1.1 1)
      (isTwoForm_kahler (J := J) hA hv.1.2) (-1) using 1
    module
  · obtain ⟨Q, hQ⟩ := GaugeAnalysis.ComplexField.exists_adapted_at J hz
    have h1 := (antiTwo_eq_iff fun z hz => ⟨hv.2.1.1.2.1 i z hz, hv.2.1.2.2.1 i z hz⟩).1
      (hv.2.2 i) z hz c
    refine (GaugeAnalysis.ComplexField.hodge_component c).2 ?_ μ ν
    rw [component_realPair]
    exact hodge_parts hQ (Matrix.ext fun μ ν => by simp [component, hv.2.1.1.2.2.2.1 i z μ ν])
      (h1.1.trans h1.2.symm) _
  · have h1 := (realPair_timesI hv).trans ((congrArg J.valueI h).trans (realPair_timesI hw).symm)
    have h2 : v.1.1 = w.1.1 := neg_injective (congrArg Prod.fst h)
    have h3 : v.1.2 = w.1.2 := neg_injective (neg_injective (congrArg Prod.fst h1))
    have h4 := congrArg Prod.snd h
    have h5 := congrArg Prod.snd h1
    rw [hsnd, hsnd] at h4 h5
    simp only [timesI, h2, h3, sub_left_inj] at h4 h5
    have h6 : v.2.1 = w.2.1 := smul_right_injective _ two_ne_zero h4
    have h7 : v.2.2 = w.2.2 := neg_injective (smul_right_injective _ two_ne_zero h5)
    exact Prod.ext (Prod.ext h2 h3) (Prod.ext h6 h7)
  · obtain ⟨hv1, hv2, hv3⟩ := hv
    have hI := GaugeAnalysis.ComplexField.isZeroForm_valueI J hA hv1 hv2
    have hI' := GaugeAnalysis.ComplexField.isTwoForm_valueI J hA hv1 hv2
    let Ω (f : FrameZeroForm A) : FrameTwoForm A := fun i z μ ν =>
      ((J.toFun i z)ᵀ * g.gram i z) μ ν • f i z
    let b : FrameTwoForm A × FrameTwoForm A := ((2 : ℝ)⁻¹ • (v.2 + Ω (J.valueI v).1),
      -(2 : ℝ)⁻¹ • ((J.valueI v).2 - Ω v.1))
    have hlin {a a' : FrameTwoForm A} (ha : P.IsTwoForm a) (ha' : P.IsTwoForm a') (r s : ℝ) :
        P.IsTwoForm (r • a + s • a') := by
      simpa only [zero_add] using isTwoForm_add_smul (isTwoForm_add_smul isTwoForm_zero ha r) ha' s
    have hb : P.IsTwoForm b.1 ∧ P.IsTwoForm b.2 := by
      constructor
      · convert hlin hv2 (isTwoForm_kahler (J := J) hA hI) 2⁻¹ 2⁻¹ using 1
        exact smul_add _ _ _
      · convert hlin hI' (isTwoForm_kahler (J := J) hA hv1) (-2⁻¹) 2⁻¹ using 1
        change -(2 : ℝ)⁻¹ • ((J.valueI v).2 - Ω v.1) =
          -(2 : ℝ)⁻¹ • (J.valueI v).2 + (2 : ℝ)⁻¹ • Ω v.1
        module
    refine ⟨((-v.1, (J.valueI v).1), b), ⟨⟨isZeroForm_neg hv1, hI⟩, hb, fun i =>
      (antiTwo_eq_iff fun z hz => ⟨hb.1.2.1 i z hz, hb.2.2.1 i z hz⟩).2 fun z hz c => ?_⟩, ?_⟩
    · obtain ⟨Q, hQ⟩ := GaugeAnalysis.ComplexField.exists_adapted_at J hz
      let X := component c v.2 i z
      have h1 : component c b.1 i z = (2 : ℝ)⁻¹ • (X + valueFst (g.gram i z) (J.toFun i z) X •
          ((J.toFun i z)ᵀ * g.gram i z)) := by
        rw [← GaugeAnalysis.ComplexField.map_valueI_fst]
        ext μ ν
        simp [b, Ω, X, component, mul_comm, mul_add]
      have h2 : component c b.2 i z = (2 : ℝ)⁻¹ • (2 : ℝ)⁻¹ •
          ((J.toFun i z)ᵀ * X + X * J.toFun i z) := by
        have h3 : component c b.2 i z = -(2 : ℝ)⁻¹ • (component c (J.valueI v).2 i z -
            c (v.1 i z) • ((J.toFun i z)ᵀ * g.gram i z)) := by
          ext μ ν
          simp [b, Ω, component, mul_comm]
        rw [h3, GaugeAnalysis.ComplexField.component_valueI_snd, valueSnd]
        module
      obtain ⟨h4, h5⟩ := mul_selfDual hQ (X := X)
        (Matrix.ext fun μ ν => by simp [X, component, hv2.2.2.2.1 i z μ ν])
        ((GaugeAnalysis.ComplexField.hodge_component c).1 fun μ ν => congrArg c (hv3 i z hz μ ν))
      rw [h1, h2, Matrix.mul_smul, Matrix.smul_mul, h4, h5]
      exact ⟨rfl, rfl⟩
    · refine Prod.ext (neg_neg _) ((hsnd _).trans ?_)
      change (2 : ℝ) • ((2 : ℝ)⁻¹ • (v.2 + Ω (J.valueI v).1)) - Ω (J.valueI v).1 = v.2
      module

end InstantonWeb.Dolbeault
