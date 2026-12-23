/-
Square roots of the canonical bundles of projective spaces.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.ProjectiveSpace
import Canon.Lemmas.FurtherTheory.LagrangianFloer.RootPullback
import Canon.Models.FurtherTheory.LagrangianFloer.PuncturedPlane

/-!
# Square roots of the canonical bundles of projective spaces

A line bundle with transition functions whose squares compare local volume forms is a square root of
the canonical bundle.  On a projective space of dimension `2m - 1` the powers of exponent `m` of the
quotients of homogeneous coordinates are such transition functions.  No projective space of positive
dimension has a volume form, so these line bundles are not trivial.

## Main definitions

* `FurtherTheory.LagrangianFloer.CanonicalRoot.ofCore`: the square root with given transition
  functions.
* `FurtherTheory.LagrangianFloer.ProjectiveSpace.spinStructure`: the square root of the canonical
  bundle of a projective space of odd dimension.

## Main results

* `FurtherTheory.LagrangianFloer.ProjectiveSpace.not_isVolumeForm`
-/

open Bundle Topology Set FurtherTheory.SkeinFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer

variable {n : ℕ}

section Core

variable {L : Type} [TopologicalSpace L] [ChartedSpace (Coord n) L] [IsManifold 𝓘(ℂ, Coord n) ω L]

/-- The square root of the canonical bundle with given transition functions, whose squares compare
local volume forms. -/
def CanonicalRoot.ofCore {ι : Type} (Z : VectorBundleCore ℂ L ℂ ι)
    (η : ι → ∀ x : L, TangentSpace 𝓘(ℂ, Coord n) x [⋀^Fin n]→L[ℂ] ℂ)
    (h0 : ∀ i, ∀ x ∈ Z.baseSet i, η i x ≠ 0)
    (hη : ∀ i, ContinuousOn (fun p : {p : L × (Fin n → TangentBundle 𝓘(ℂ, Coord n) L) //
      ∀ k, (p.2 k).proj = p.1} => η i p.1.1 fun k => (p.1.2 k).snd) {p | p.1.1 ∈ Z.baseSet i})
    (h : ∀ i j, ∀ x ∈ Z.baseSet i ∩ Z.baseSet j, η i x = Z.coordChange i j x 1 ^ 2 • η j x) :
    CanonicalRoot n L where
  fibre := Z.Fiber
  square x s := (show ℂ from s) ^ 2 • η (Z.indexAt x) x
  square_smul x c s := by
    show (c * (show ℂ from s)) ^ 2 • η _ x = _
    rw [mul_pow, mul_smul]
  square_ne_zero x s hs := smul_ne_zero (pow_ne_zero 2 hs) (h0 _ x (Z.mem_baseSet_at x))
  continuous_square := by
    refine continuous_iff_continuousAt.2 fun p₀ => ?_
    let i := Z.indexAt p₀.1.1.proj
    have hp : Continuous fun p : TotalSpace ℂ Z.Fiber => p.proj := FiberBundle.continuous_proj ℂ _
    have hi : p₀.1.1.proj ∈ Z.baseSet i := Z.mem_baseSet_at _
    have h₁ : ContinuousAt (fun p : TotalSpace ℂ Z.Fiber => (Z.localTriv i p).2) p₀.1.1 :=
      continuous_snd.continuousAt.comp ((Z.localTriv i).continuousOn.continuousAt
        ((Z.localTriv i).open_source.mem_nhds ((Z.mem_localTriv_source i _).2 hi)))
    have h₂ : Continuous fun p : {p : TotalSpace ℂ Z.Fiber ×
        (Fin n → TangentBundle 𝓘(ℂ, Coord n) L) // ∀ i, (p.2 i).proj = p.1.proj} =>
        (⟨(p.1.1.proj, p.1.2), p.2⟩ : {p : L × (Fin n → TangentBundle 𝓘(ℂ, Coord n) L) //
          ∀ k, (p.2 k).proj = p.1}) :=
      ((hp.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _
    have h₃ := ((hη i).continuousAt (x := ⟨(p₀.1.1.proj, p₀.1.2), p₀.2⟩)
      (((Z.isOpen_baseSet i).preimage (continuous_fst.comp continuous_subtype_val)).mem_nhds
        hi)).comp h₂.continuousAt
    refine (((h₁.comp (f := fun p : {p : TotalSpace ℂ Z.Fiber ×
      (Fin n → TangentBundle 𝓘(ℂ, Coord n) L) // ∀ i, (p.2 i).proj = p.1.proj} => p.1.1)
      (continuous_fst.comp continuous_subtype_val).continuousAt).pow 2).mul h₃).congr ?_
    filter_upwards [((Z.isOpen_baseSet i).preimage
      (hp.comp (continuous_fst.comp continuous_subtype_val))).mem_nhds hi] with p hpi
    let x := p.1.1.proj
    let c : ℂ := p.1.1.snd
    let v : Fin n → TangentSpace 𝓘(ℂ, Coord n) x := fun k => (p.1.2 k).snd
    have h₄ : Z.coordChange (Z.indexAt x) i x c = c * Z.coordChange (Z.indexAt x) i x 1 := by
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    have h₅ : η (Z.indexAt x) x v = Z.coordChange (Z.indexAt x) i x 1 ^ 2 * η i x v :=
      congrArg (fun α : TangentSpace 𝓘(ℂ, Coord n) x [⋀^Fin n]→L[ℂ] ℂ => α v)
        (h _ i x ⟨Z.mem_baseSet_at x, hpi⟩)
    show Z.coordChange (Z.indexAt x) i x c ^ 2 * η i x v = c ^ 2 * η (Z.indexAt x) x v
    rw [h₄, h₅]
    ring

end Core

namespace ProjectiveSpace

/-- The determinant of a vector and `n` further vectors, as a form in the latter. -/
def coneForm (n : ℕ) (Z : Fin (n + 1) → ℂ) : (Fin (n + 1) → ℂ) [⋀^Fin n]→ₗ[ℂ] ℂ :=
  (Matrix.detRowAlternating : (Fin (n + 1) → ℂ) [⋀^Fin (n + 1)]→ₗ[ℂ] ℂ).curryLeft Z

/-- The value of the form is a determinant. -/
theorem coneForm_apply (Z : Fin (n + 1) → ℂ) (v : Fin n → Fin (n + 1) → ℂ) :
    coneForm n Z v = (Matrix.of (Fin.cons Z v : Fin (n + 1) → Fin (n + 1) → ℂ)).det := rfl

/-- The determinant is continuous. -/
theorem continuous_coneForm : Continuous fun p : (Fin (n + 1) → ℂ) × (Fin n → Fin (n + 1) → ℂ) =>
    coneForm n p.1 p.2 := by
  refine Continuous.matrix_det (continuous_pi fun i => ?_)
  induction i using Fin.cases with
  | zero => exact continuous_fst
  | succ i => exact (continuous_apply i).comp continuous_snd

/-- The homogeneous coordinates of a point, divided by one of them. -/
def coords (i : Fin (n + 1)) (p : ProjectiveSpace n) (k : Fin (n + 1)) : ℂ :=
  ratio p k i

/-- The affine chart as a chart of the manifold. -/
def chart (i : Fin (n + 1)) : OpenPartialHomeomorph (ProjectiveSpace n) (Coord n) :=
  (core n).openPartialHomeomorph (affineChart i) (mem_range_self i)

/-- The affine charts belong to the atlas. -/
theorem chart_mem_atlas (i : Fin (n + 1)) : chart i ∈ atlas (Coord n) (ProjectiveSpace n) :=
  mem_iUnion₂.2 ⟨_, mem_range_self i, rfl⟩

/-- The homogeneous coordinates as functions of the affine ones. -/
theorem coords_eq (i : Fin (n + 1)) {p : ProjectiveSpace n} (hp : p ∈ (chart i).source) :
    coords i p = i.insertNth 1 (chart i p) := by
  refine (Fin.insertNth_eq_iff.2 ⟨?_, ?_⟩).symm
  · exact (div_self hp).symm
  · rfl

/-- The quotients of homogeneous coordinates are holomorphic on a chart. -/
theorem contMDiffOn_coords (i : Fin (n + 1)) :
    ContMDiffOn 𝓘(ℂ, Coord n) 𝓘(ℂ, Fin (n + 1) → ℂ) ω (coords i) (chart i).source := by
  have h : ContDiff ℂ ω fun u : Coord n => (i.insertNth 1 u : Fin (n + 1) → ℂ) :=
    contDiff_pi.2 fun k => contDiff_insertNth i k
  exact (h.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (chart_mem_atlas i)))).congr fun p hp => coords_eq i hp

/-- Multiples of the first vector in the others do not change the determinant. -/
theorem coneForm_smul (a : ℂ) (c : Fin n → ℂ) (Z : Fin (n + 1) → ℂ) (v : Fin n → Fin (n + 1) → ℂ) :
    coneForm n (a • Z) (fun j => a • (v j + c j • Z)) = a ^ (n + 1) * coneForm n Z v := by
  rw [coneForm_apply, coneForm_apply]
  have h : (Matrix.of (Fin.cons (a • Z) fun j => a • (v j + c j • Z)) : Matrix (Fin (n + 1))
      (Fin (n + 1)) ℂ) = a • Matrix.of (Fin.cons Z fun j => v j + c j • Z) := by
    ext i j
    induction i using Fin.cases <;> simp [mul_add]
  rw [h, Matrix.det_smul, Fintype.card_fin]
  congr 1
  refine Matrix.det_eq_of_forall_row_eq_smul_add_const (Fin.cons 0 c) 0 rfl fun i j => ?_
  induction i using Fin.cases <;> simp

/-- The derivative of the homogeneous coordinates as functions of the affine ones. -/
theorem hasFDerivAt_insertNth (i : Fin (n + 1)) (u : Coord n) :
    HasFDerivAt (fun u : Coord n => (i.insertNth 1 u : Fin (n + 1) → ℂ))
      (ContinuousLinearMap.pi (i.insertNth (0 : Coord n →L[ℂ] ℂ)
        fun j => ContinuousLinearMap.proj j)) u := by
  refine hasFDerivAt_pi.2 fun k => ?_
  induction k using Fin.succAboveCases i with
  | x => simpa using hasFDerivAt_const (1 : ℂ) u
  | p j =>
    simp only [Fin.insertNth_apply_succAbove]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).hasFDerivAt

/-- The determinant is not zero for the coordinate directions of a chart. -/
theorem coneForm_insertNth_ne_zero (i : Fin (n + 1)) (u : Coord n) :
    coneForm n (i.insertNth 1 u) (fun k => i.insertNth 0 (Pi.single k 1)) ≠ 0 := by
  intro h
  rw [coneForm_apply] at h
  obtain ⟨a, ha, h⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  have h1 : ∀ k, a 0 * (i.insertNth 1 u : Fin (n + 1) → ℂ) k +
      ∑ j : Fin n, a j.succ * (i.insertNth 0 (Pi.single j 1) : Fin (n + 1) → ℂ) k = 0 := fun k => by
    have := congrFun h k
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_succ] using this
  have h0 : a 0 = 0 := by simpa using h1 i
  refine ha (funext fun k => ?_)
  induction k using Fin.cases with
  | zero => exact h0
  | succ j => simpa [h0, Pi.single_apply] using h1 (i.succAbove j)

/-- The volume form of an affine chart. -/
def chartForm (i : Fin (n + 1)) (p : ProjectiveSpace n) :
    TangentSpace 𝓘(ℂ, Coord n) p [⋀^Fin n]→L[ℂ] ℂ :=
  restrictVolume (Λ := univ) continuous_coneForm.continuousOn (j := coords i)
    (fun _ => trivial) p

/-- The value of the form is the determinant of the coordinates and their derivatives. -/
theorem chartForm_apply (i : Fin (n + 1)) (p : ProjectiveSpace n)
    (v : Fin n → TangentSpace 𝓘(ℂ, Coord n) p) : chartForm i p v = coneForm n (coords i p) fun k =>
      mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Fin (n + 1) → ℂ) (coords i) p (v k) := rfl

/-- The form is continuous on the chart. -/
theorem continuousOn_chartForm (i : Fin (n + 1)) : ContinuousOn (fun p : {p : ProjectiveSpace n ×
    (Fin n → TangentBundle 𝓘(ℂ, Coord n) (ProjectiveSpace n)) // ∀ k, (p.2 k).proj = p.1} =>
      chartForm i p.1.1 fun k => (p.1.2 k).snd) {p | p.1.1 ∈ (chart i).source} := by
  have hT : ContinuousOn (fun v : TangentBundle 𝓘(ℂ, Coord n) (ProjectiveSpace n) =>
      ((tangentMapWithin 𝓘(ℂ, Coord n) 𝓘(ℂ, Fin (n + 1) → ℂ) (coords i) (chart i).source v).2 :
        Fin (n + 1) → ℂ)) {v | v.proj ∈ (chart i).source} :=
    (contMDiff_snd_tangentBundle_modelSpace (Fin (n + 1) → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ)
      (n := 0)).continuous.comp_continuousOn ((contMDiffOn_coords i).continuousOn_tangentMapWithin
        (by simp) (chart i).open_source.uniqueMDiffOn)
  have hc : ContinuousOn (fun p : {p : ProjectiveSpace n ×
      (Fin n → TangentBundle 𝓘(ℂ, Coord n) (ProjectiveSpace n)) // ∀ k, (p.2 k).proj = p.1} =>
      ((coords i p.1.1, fun k => (tangentMapWithin 𝓘(ℂ, Coord n) 𝓘(ℂ, Fin (n + 1) → ℂ) (coords i)
        (chart i).source (p.1.2 k)).2) : (Fin (n + 1) → ℂ) × (Fin n → Fin (n + 1) → ℂ)))
      {p | p.1.1 ∈ (chart i).source} := by
    refine ContinuousOn.prodMk ?_ (continuousOn_pi.2 fun k => ?_)
    · exact (contMDiffOn_coords i).continuousOn.comp
        (continuous_fst.comp continuous_subtype_val).continuousOn fun p hp => hp
    · have hk : Continuous fun p : {p : ProjectiveSpace n ×
          (Fin n → TangentBundle 𝓘(ℂ, Coord n) (ProjectiveSpace n)) // ∀ k, (p.2 k).proj = p.1} =>
          p.1.2 k := (continuous_apply k).comp (continuous_snd.comp continuous_subtype_val)
      exact hT.comp hk.continuousOn fun p hp => (congrArg (· ∈ (chart i).source) (p.2 k)).mpr hp
  have hv : ∀ (x : ProjectiveSpace n) (v : TangentBundle 𝓘(ℂ, Coord n) (ProjectiveSpace n)),
      v.proj = x → x ∈ (chart i).source →
      (mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Fin (n + 1) → ℂ) (coords i) x v.2 : Fin (n + 1) → ℂ) =
        (tangentMapWithin 𝓘(ℂ, Coord n) 𝓘(ℂ, Fin (n + 1) → ℂ) (coords i) (chart i).source v).2 := by
    rintro x v rfl hx
    exact congrArg (fun f : Coord n →L[ℂ] Fin (n + 1) → ℂ => f v.2)
      (mfderivWithin_of_isOpen (chart i).open_source hx).symm
  exact (continuous_coneForm.comp_continuousOn hc).congr fun p hp =>
    congrArg (coneForm n (coords i p.1.1)) (funext fun k => hv _ _ (p.2 k) hp)

/-- The change of charts multiplies the form by a power of the quotient of the coordinates. -/
theorem chartForm_eq_smul {i k : Fin (n + 1)} {p : ProjectiveSpace n} (hi : p ∈ (chart i).source)
    (hk : p ∈ (chart k).source) : chartForm i p = ratio p k i ^ (n + 1) • chartForm k p := by
  have ha : ratio p k i ≠ 0 := div_ne_zero hk hi
  let Z := coords i p
  let D : Coord n →L[ℂ] Fin (n + 1) → ℂ :=
    mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Fin (n + 1) → ℂ) (coords i) p
  have hD : HasMFDerivAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Fin (n + 1) → ℂ) (coords i) p D :=
    (((contMDiffOn_coords i).contMDiffAt ((chart i).open_source.mem_nhds hi)).mdifferentiableAt
      (by simp)).hasMFDerivAt
  have hg : HasFDerivAt (fun Z : Fin (n + 1) → ℂ => (Z k)⁻¹ • Z)
      ((Z k)⁻¹ • ContinuousLinearMap.id ℂ _ + ((-(Z k ^ 2)⁻¹) • ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : Fin (n + 1) => ℂ) k).smulRight Z) Z :=
    HasFDerivAt.smul ((hasDerivAt_inv ha).comp_hasFDerivAt Z
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) k).hasFDerivAt)
      (hasFDerivAt_id Z)
  have he : coords k =ᶠ[𝓝 p] fun q => (coords i q k)⁻¹ • coords i q :=
    Filter.eventually_of_mem ((chart i).open_source.mem_nhds hi) fun q hq => by
      have hq' : Projectivization.rep q i ≠ 0 := hq
      funext j
      simp only [coords, ratio, Pi.smul_apply, smul_eq_mul, inv_div]
      field_simp
  have h : ∀ w : Coord n, (mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Fin (n + 1) → ℂ) (coords k) p w :
      Fin (n + 1) → ℂ) = (Z k)⁻¹ • (D w + (-(Z k)⁻¹ * D w k) • Z) := fun w => by
    refine (congrArg (fun f : Coord n →L[ℂ] Fin (n + 1) → ℂ => f w)
      ((hg.hasMFDerivAt.comp p hD).congr_of_eventuallyEq he).mfderiv).trans ?_
    show (Z k)⁻¹ • D w + (-(Z k ^ 2)⁻¹ * D w k) • Z = _
    rw [smul_add, smul_smul]
    congr 2
    ring
  refine ContinuousAlternatingMap.ext fun v => ?_
  show coneForm n Z (fun j => D (v j)) = ratio p k i ^ (n + 1) * coneForm n (coords k p) fun j =>
    mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Fin (n + 1) → ℂ) (coords k) p (v j)
  rw [funext fun j => h (v j), he.eq_of_nhds, coneForm_smul, ← mul_assoc, ← mul_pow,
    show ratio p k i * (Z k)⁻¹ = 1 from mul_inv_cancel₀ ha, one_pow, one_mul]

/-- The form does not vanish on the chart. -/
theorem chartForm_ne_zero {i : Fin (n + 1)} {p : ProjectiveSpace n} (hp : p ∈ (chart i).source) :
    chartForm i p ≠ 0 := fun h => by
  let u := chart i p
  have hu : point i u = p := (chart i).left_inv hp
  let D : Coord n →L[ℂ] Fin (n + 1) → ℂ :=
    mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Fin (n + 1) → ℂ) (coords i) p
  have hD : HasMFDerivAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Fin (n + 1) → ℂ) (coords i) (point i u) D :=
    hu.symm ▸ (((contMDiffOn_coords i).contMDiffAt
      ((chart i).open_source.mem_nhds hp)).mdifferentiableAt (by simp)).hasMFDerivAt
  let P : Coord n →L[ℂ] Coord n := mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) (point i) u
  have hd := hD.comp u ((contMDiff_point i).mdifferentiableAt (by simp) (x := u)).hasMFDerivAt
  have he : coords i ∘ point i = fun u : Coord n => (i.insertNth 1 u : Fin (n + 1) → ℂ) :=
    funext fun w => (coords_eq i ((chart i).map_target trivial)).trans
      (congrArg (fun v : Coord n => (i.insertNth 1 v : Fin (n + 1) → ℂ))
        ((chart i).right_inv trivial))
  rw [he] at hd
  have h1 : ∀ j, D (P (Pi.single j 1)) = i.insertNth 0 (Pi.single j 1) := fun j => by
    refine (congrArg (fun f : Coord n →L[ℂ] Fin (n + 1) → ℂ => f (Pi.single j 1))
      (hasMFDerivAt_unique hd (hasFDerivAt_insertNth i u).hasMFDerivAt)).trans (funext fun k => ?_)
    induction k using Fin.succAboveCases i <;> simp
  refine coneForm_insertNth_ne_zero i u ?_
  rw [← coords_eq i hp, ← funext h1]
  exact congrArg (fun α : TangentSpace 𝓘(ℂ, Coord n) p [⋀^Fin n]→L[ℂ] ℂ =>
    α fun j => P (Pi.single j 1)) h

/-- The line bundle of degree `-m`: its transition functions are the powers of exponent `m` of the
quotients of homogeneous coordinates. -/
def powerCore (n m : ℕ) : VectorBundleCore ℂ (ProjectiveSpace n) ℂ (Fin (n + 1)) where
  baseSet i := (chart i).source
  isOpen_baseSet i := (chart i).open_source
  indexAt p := (Function.ne_iff.1 (Projectivization.rep_nonzero p)).choose
  mem_baseSet_at p := (Function.ne_iff.1 (Projectivization.rep_nonzero p)).choose_spec
  coordChange i k p := ratio p k i ^ m • ContinuousLinearMap.id ℂ ℂ
  coordChange_self i p hp v := by
    rw [show ratio p i i = 1 from div_self hp, one_pow, one_smul]
    rfl
  continuousOn_coordChange i k := by
    have h : ContinuousOn (fun p : ProjectiveSpace n => ratio p k i) (chart i).source :=
      (continuous_apply (A := fun _ : Fin (n + 1) => ℂ) k).comp_continuousOn
        (contMDiffOn_coords i).continuousOn
    exact ((h.mono inter_subset_left).pow m).smul continuousOn_const
  coordChange_comp i j k p hp v := by
    have hj : Projectivization.rep p j ≠ 0 := hp.1.2
    show ratio p k j ^ m * (ratio p j i ^ m * v) = ratio p k i ^ m * v
    rw [← mul_assoc, ← mul_pow, ratio, ratio, div_mul_div_cancel₀ hj]
    rfl

/-- The square root of the canonical bundle of a projective space of odd dimension `2m - 1`, and of
the point. -/
def spinStructure {m : ℕ} (h : n + 1 = m * 2 ∨ n = 0) : CanonicalRoot n (ProjectiveSpace n) :=
  .ofCore (powerCore n m) chartForm (fun _ _ => chartForm_ne_zero) continuousOn_chartForm
    fun i k p hp => by
      refine (chartForm_eq_smul hp.1 hp.2).trans (congrArg (· • _) ?_)
      show _ = (ratio p k i ^ m * 1) ^ 2
      rcases h with h | rfl
      · rw [h, mul_one, pow_mul]
      · obtain rfl : k = i := Fin.ext (by omega)
        rw [show ratio p k k = 1 from div_self hp.1]
        simp

/-- The determinant of the change of affine coordinates. -/
theorem det_fderiv_change (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (Matrix.of fun i => fderiv ℂ change (Pi.single (0 : Fin (n + 1)) z) (Pi.single i 1)).det =
      -1 * z ^ (-(n + 2) : ℤ) := by
  have : (Matrix.of fun i => fderiv ℂ change (Pi.single (0 : Fin (n + 1)) z) (Pi.single i 1)) =
      Matrix.diagonal (Fin.cons (-1 / z ^ 2) fun _ => 1 / z) := by
    ext i j
    rw [Matrix.of_apply, fderiv_change hz]
    induction i using Fin.cases <;> induction j using Fin.cases <;>
      simp [Matrix.diagonal_apply, Pi.single_apply, Fin.succ_ne_zero, eq_comm]
    split_ifs <;> simp
  rw [this, Matrix.det_diagonal, Fin.prod_univ_succ, zpow_neg]
  norm_cast
  simp
  field_simp
  ring

/-- **Nontrivial canonical bundles**: no projective space of positive dimension has a volume
form. -/
theorem not_isVolumeForm {n : ℕ} (η : ∀ p : ProjectiveSpace (n + 1),
    TangentSpace 𝓘(ℂ, Coord (n + 1)) p [⋀^Fin (n + 1)]→L[ℂ] ℂ) : ¬ IsVolumeForm η := by
  intro h
  -- the form in the two affine charts, on the first axis
  have key : ∀ i, ∃ f : ℂ → ℂ, Continuous f ∧ (∀ z, f z ≠ 0) ∧ ∀ z v,
      f z * η (point i (Pi.single 0 z)) (fun k => mfderiv 𝓘(ℂ, Coord (n + 1)) 𝓘(ℂ, Coord (n + 1))
        (point i) (Pi.single 0 z) (v k)) = (Matrix.of v).det := fun i => by
    obtain ⟨s, hs, hq⟩ := (volumeRoot h).exists_section_comap (contMDiff_point i)
      (injective_mfderiv_point i)
    have hs' : Continuous fun u => (show ℂ from s u) :=
      continuous_snd.comp ((Bundle.Trivial.homeomorphProd _ ℂ).continuous.comp hs)
    refine ⟨fun z => (show ℂ from s (Pi.single 0 z)) ^ 2, ?_, fun z h0 => ?_, fun z v => hq _ v⟩
    · exact (hs'.comp (continuous_single (A := fun _ : Fin (n + 1) => ℂ) 0)).pow 2
    · have h1 := (hq (Pi.single 0 z) fun k => Pi.single k 1).symm.trans
        (congrArg (· * _) h0)
      rw [det_coordVectors, zero_mul] at h1
      exact one_ne_zero h1
  obtain ⟨f₀, h₀, h₀', e₀⟩ := key 0
  obtain ⟨f₁, h₁, h₁', e₁⟩ := key 1
  refine not_eq_zpow_mul h₀ h₀' h₁ h₁' (m := n + 2) (by omega) (c := -1) fun z hz => ?_
  have hu : (Pi.single (0 : Fin (n + 1)) z : Fin (n + 1) → ℂ) 0 ≠ 0 := by simpa using hz
  have hc : change (Pi.single (0 : Fin (n + 1)) z) = Pi.single 0 z⁻¹ := by
    funext j
    induction j using Fin.cases <;> simp [change]
  have hη : ∀ {p q : ProjectiveSpace (n + 1)} (_ : p = q) (w : Fin (n + 1) → Coord (n + 1)),
      η p w = η q w := by
    rintro p _ rfl w
    rfl
  have h2 := e₀ z fun k => Pi.single k 1
  have h3 := e₁ z⁻¹ fun k => fderiv ℂ change (Pi.single 0 z) (Pi.single k 1)
  rw [det_coordVectors] at h2
  rw [← hc] at h3
  have h4 := (congrArg (f₁ z⁻¹ * ·) ((hη (point_change hu) _).trans
    (congrArg (η (point 0 (Pi.single 0 z))) (funext fun k =>
      (mfderiv_point hu (Pi.single k 1)).symm)))).symm.trans (h3.trans (det_fderiv_change n hz))
  have h5 : f₁ z⁻¹ = -1 * z ^ (-(n + 2) : ℤ) * f₀ z := by
    refine mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h2) (h4.trans ?_)
    rw [mul_assoc, h2, mul_one]
  rw [h5, zpow_neg]
  field_simp [zpow_ne_zero (n + 2 : ℤ) hz]

end ProjectiveSpace

end FurtherTheory.LagrangianFloer

end
