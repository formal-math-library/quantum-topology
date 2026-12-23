/-
The differential of a family of words in coordinates on powers of SL₂.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Family.DetNormalise
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Forms.TwistedForm
import Canon.Lemmas.TopologicalTheories.SkeinFloer.LocalRigidity
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Words in coordinates

Words `v i` in letters indexed by `κ` give a map between the powers of `SL₂(ℂ)`. Its differential
at a tuple is written in the coordinates which left translation of the traceless matrices gives.
It is holomorphic in the tuple, and when words `w` undo the words `v` the differential of `w` is a
left inverse of that of `v`.

## Main definitions

* `FarTopology.SkeinFloer.wordMap`: the map.
* `FarTopology.SkeinFloer.leftTangent`, `FarTopology.SkeinFloer.leftCoord`: the coordinates.
* `FarTopology.SkeinFloer.wordDifferential`: the differential in coordinates.
* `FarTopology.SkeinFloer.translate`: the translates of a tuple by the chart at `1`.

## Main results

* `FarTopology.SkeinFloer.analyticAt_wordDifferential`
* `FarTopology.SkeinFloer.wordDifferential_leftInverse`
-/

open Matrix Filter Topology

open scoped MatrixGroups

noncomputable section

namespace FarTopology.SkeinFloer

/-- The entries of a product of matrices depending holomorphically on a point are holomorphic. -/
theorem analyticAt_mul_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A B : E → Matrix (Fin 2) (Fin 2) ℂ} {x : E} (hA : ∀ i j, AnalyticAt ℂ (fun y => A y i j) x)
    (hB : ∀ i j, AnalyticAt ℂ (fun y => B y i j) x) (i j : Fin 2) :
    AnalyticAt ℂ (fun y => (A y * B y) i j) x := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact ((hA i 0).mul (hB 0 j)).add ((hA i 1).mul (hB 1 j))

variable {ι κ : Type*} [DecidableEq κ]

/-- The values of words at a tuple of matrices. -/
def wordMap (v : ι → FreeGroup κ) (y : κ → Fin 2 → Fin 2 → ℂ) : ι → Fin 2 → Fin 2 → ℂ :=
  fun i => Matrix.of.symm (evalWord (v i).toWord fun j => Matrix.of (y j))

/-- At a tuple of `SL₂(ℂ)` the values are those in the group. -/
theorem wordMap_coe (v : ι → FreeGroup κ) (y : κ → SL(2, ℂ)) :
    wordMap v (fun j => Matrix.of.symm (y j).1) =
      fun i => Matrix.of.symm (FreeGroup.lift y (v i)).1 := funext fun i => by
  simp only [wordMap, Equiv.apply_symm_apply, evalWord_coe, FreeGroup.mk_toWord]

variable {v : ι → FreeGroup κ} {y : κ → Fin 2 → Fin 2 → ℂ}

/-- The values at a tuple of determinant one have determinant one. -/
theorem det_wordMap (hy : ∀ j, (Matrix.of (y j)).det = 1) (i : ι) :
    (Matrix.of (wordMap v y i)).det = 1 := by
  let Y : κ → SL(2, ℂ) := fun j => ⟨Matrix.of (y j), hy j⟩
  have h := congrFun (wordMap_coe v Y) i
  simp only [Y, Equiv.symm_apply_apply] at h
  rw [h, Equiv.apply_symm_apply]
  exact Matrix.SpecialLinearGroup.det_coe _

/-- Words which undo words undo their values at tuples of determinant one. -/
theorem wordMap_wordMap [DecidableEq ι] {w : κ → FreeGroup ι}
    (hw : ∀ j, FreeGroup.lift v (w j) = FreeGroup.of j) (hy : ∀ j, (Matrix.of (y j)).det = 1) :
    wordMap w (wordMap v y) = y := by
  let Y : κ → SL(2, ℂ) := fun j => ⟨Matrix.of (y j), hy j⟩
  have h := wordMap_coe v Y
  simp only [Y, Equiv.symm_apply_apply] at h
  rw [h, wordMap_coe]
  funext j
  rw [show (FreeGroup.lift fun i => FreeGroup.lift Y (v i)) =
      (FreeGroup.lift Y).comp (FreeGroup.lift v) from FreeGroup.ext_hom _ _ fun i => by simp,
    MonoidHom.comp_apply, hw, FreeGroup.lift_apply_of]
  rfl

variable [Fintype κ]

/-- The values of words are holomorphic in the tuple. -/
theorem analyticAt_wordMap [Fintype ι] (v : ι → FreeGroup κ) (y : κ → Fin 2 → Fin 2 → ℂ) :
    AnalyticAt ℂ (wordMap v) y := by
  refine analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun r => analyticAt_pi_iff.2 fun c => ?_
  change AnalyticAt ℂ (fun z : κ → Fin 2 → Fin 2 → ℂ =>
    evalWord (v i).toWord (fun j => Matrix.of (z j)) r c) y
  refine analyticAt_list_prod (v i).toWord (fun (l : κ × Bool) (z : κ → Fin 2 → Fin 2 → ℂ) =>
    cond l.2 (Matrix.of (z l.1)) (Matrix.of (z l.1)).adjugate) (fun l _ a b => ?_) r c
  have hlet : ∀ a b, AnalyticAt ℂ (fun z : κ → Fin 2 → Fin 2 → ℂ => Matrix.of (z l.1) a b) y :=
    fun a b => ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) b).comp
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => Fin 2 → ℂ) a).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : κ => Fin 2 → Fin 2 → ℂ) l.1))).analyticAt y
  rcases l with ⟨j, _ | _⟩
  · exact analyticAt_adjugate hlet a b
  · exact hlet a b

omit [DecidableEq κ] in
/-- The tangent vector at a tuple with given left translates. -/
def leftTangent (y : κ → Fin 2 → Fin 2 → ℂ) : (κ → Fin 3 → ℂ) →L[ℂ] κ → Fin 2 → Fin 2 → ℂ :=
  LinearMap.toContinuousLinearMap <| LinearMap.pi fun j =>
    (Matrix.ofLinearEquiv ℂ).symm.toLinearMap ∘ₗ LinearMap.mulLeft ℂ (Matrix.of (y j)) ∘ₗ
      (Matrix.ofLinearEquiv ℂ).toLinearMap ∘ₗ (tracelessArray : (Fin 3 → ℂ) →ₗ[ℂ] _) ∘ₗ
        LinearMap.proj j

omit [DecidableEq κ] in
/-- The coordinates of the left translates of a tangent vector. -/
def leftCoord (y : κ → Fin 2 → Fin 2 → ℂ) : (κ → Fin 2 → Fin 2 → ℂ) →L[ℂ] κ → Fin 3 → ℂ :=
  LinearMap.toContinuousLinearMap <| LinearMap.pi fun j =>
    tracelessCoord ∘ₗ LinearMap.mulLeft ℂ (Matrix.of (y j)).adjugate ∘ₗ
      (Matrix.ofLinearEquiv ℂ).toLinearMap ∘ₗ LinearMap.proj j

omit [DecidableEq κ] in
/-- The value of the tangent vector. -/
theorem leftTangent_apply (a : κ → Fin 3 → ℂ) (j : κ) :
    Matrix.of (leftTangent y a j) = Matrix.of (y j) * Matrix.of (tracelessArray (a j)) := rfl

omit [DecidableEq κ] in
/-- The value of the coordinates. -/
theorem leftCoord_apply (δ : κ → Fin 2 → Fin 2 → ℂ) (j : κ) :
    leftCoord y δ j = tracelessCoord ((Matrix.of (y j)).adjugate * Matrix.of (δ j)) := rfl

omit [DecidableEq κ] in
/-- The coordinates undo the tangent vectors. -/
theorem leftCoord_leftTangent (hy : ∀ j, (Matrix.of (y j)).det = 1) (a : κ → Fin 3 → ℂ) :
    leftCoord y (leftTangent y a) = a := funext fun j => by
  rw [leftCoord_apply, leftTangent_apply, ← Matrix.mul_assoc, adjugate_mul, hy j, one_smul,
    Matrix.one_mul, tracelessCoord_tracelessArray]

omit [DecidableEq κ] in
/-- A vector with traceless left translates is the tangent vector with its coordinates. -/
theorem leftTangent_leftCoord (hy : ∀ j, (Matrix.of (y j)).det = 1)
    {δ : κ → Fin 2 → Fin 2 → ℂ}
    (hδ : ∀ j, ((Matrix.of (y j)).adjugate * Matrix.of (δ j)).trace = 0) :
    leftTangent y (leftCoord y δ) = δ := funext fun j => Matrix.of.injective <| by
  rw [leftTangent_apply, leftCoord_apply, tracelessArray_tracelessCoord (hδ j),
    ← Matrix.mul_assoc, mul_adjugate, hy j, one_smul, Matrix.one_mul]

omit [DecidableEq κ] [Fintype κ] in
/-- Tangent vectors of curves of determinant one have traceless left translates. -/
theorem trace_adjugate_mul_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G : E → κ → Fin 2 → Fin 2 → ℂ} {G' : E →L[ℂ] κ → Fin 2 → Fin 2 → ℂ} {x : E}
    (hG : HasFDerivAt G G' x) (hdet : ∀ᶠ z in 𝓝 x, ∀ j, (Matrix.of (G z j)).det = 1) (u : E)
    (j : κ) : ((Matrix.of (G x j)).adjugate * Matrix.of (G' u j)).trace = 0 := by
  have he := fun r c : Fin 2 => hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 hG j) r) c
  have h := ((((he 0 0).fun_mul (he 1 1)).fun_sub ((he 0 1).fun_mul (he 1 0))).congr_of_eventuallyEq
    (f₁ := fun _ => (1 : ℂ)) (hdet.mono fun z hz => by
      simpa [Matrix.det_fin_two] using (hz j).symm)).unique (hasFDerivAt_const (1 : ℂ) x)
  have h' := DFunLike.congr_fun h u
  rw [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [Matrix.adjugate_fin_two] at h' ⊢
  linear_combination h'

omit [DecidableEq κ] in
/-- The translates of a tuple by the chart of `SL₂(ℂ)` at `1`. -/
def translate (y : κ → Fin 2 → Fin 2 → ℂ) (a : κ → Fin 3 → ℂ) : κ → Fin 2 → Fin 2 → ℂ :=
  fun j => Matrix.of.symm (Matrix.of (y j) * Matrix.of (sl2Chart (a j)))

omit [DecidableEq κ] [Fintype κ] in
/-- The translate by `0`. -/
@[simp]
theorem translate_zero (y : κ → Fin 2 → Fin 2 → ℂ) : translate y 0 = y := funext fun j => by
  simp [translate]

omit [DecidableEq κ] in
/-- **The derivative of the translates at `0`.** -/
theorem hasFDerivAt_translate (y : κ → Fin 2 → Fin 2 → ℂ) :
    HasFDerivAt (translate y) (leftTangent y) 0 := by
  refine hasFDerivAt_pi'.2 fun j => ?_
  let A : (Fin 2 → Fin 2 → ℂ) →L[ℂ] Fin 2 → Fin 2 → ℂ := LinearMap.toContinuousLinearMap
    ((Matrix.ofLinearEquiv ℂ).symm.toLinearMap ∘ₗ LinearMap.mulLeft ℂ (Matrix.of (y j)) ∘ₗ
      (Matrix.ofLinearEquiv ℂ).toLinearMap)
  let p : (κ → Fin 3 → ℂ) →L[ℂ] Fin 3 → ℂ :=
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : κ => Fin 3 → ℂ) j
  have hp : HasFDerivAt sl2Chart tracelessArray (p 0) := (map_zero p).symm ▸ hasFDerivAt_sl2Chart
  exact (A.hasFDerivAt.comp 0 (hp.comp 0 p.hasFDerivAt) :)

omit [DecidableEq κ] in
/-- Translates of tuples of determinant one by small coordinates have determinant one. -/
theorem eventually_det_translate {E : Type*} [TopologicalSpace E]
    {y : E → κ → Fin 2 → Fin 2 → ℂ} {a : E → κ → Fin 3 → ℂ} {x : E} (ha : ContinuousAt a x)
    (ha0 : a x = 0) (hy : ∀ᶠ z in 𝓝 x, ∀ j, (Matrix.of (y z j)).det = 1) :
    ∀ᶠ z in 𝓝 x, ∀ j, (Matrix.of (translate (y z) (a z) j)).det = 1 := by
  have h : ∀ᶠ b in 𝓝 (0 : κ → Fin 3 → ℂ), ∀ j, 1 - b j 0 ^ 2 - b j 1 * b j 2 ≠ 0 :=
    eventually_all.2 fun j => (Continuous.continuousAt (by fun_prop)).eventually_ne (by simp)
  filter_upwards [(ha0 ▸ ha.tendsto : Tendsto a (𝓝 x) (𝓝 0)).eventually h, hy] with z hz hyz j
  simp [translate, Matrix.det_mul, hyz j, det_sl2Chart (hz j)]

omit [DecidableEq κ] in
/-- Translates depend holomorphically on the tuple and on the coordinates. -/
theorem analyticAt_translate {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {y : E → κ → Fin 2 → Fin 2 → ℂ} {a : E → κ → Fin 3 → ℂ} {x : E}
    (hy : AnalyticAt ℂ y x) (ha : AnalyticAt ℂ a x)
    (h : ∀ j, 0 < (1 - a x j 0 ^ 2 - a x j 1 * a x j 2).re) :
    AnalyticAt ℂ (fun z => translate (y z) (a z)) x := by
  refine analyticAt_pi_iff.2 fun j => analyticAt_pi_iff.2 fun r => analyticAt_pi_iff.2 fun c => ?_
  have hu : AnalyticAt ℂ (fun z => sl2Chart (a z j)) x :=
    AnalyticAt.comp_of_eq (g := sl2Chart) (analyticAt_sl2Chart (h j)) (analyticAt_pi_iff.1 ha j) rfl
  exact analyticAt_mul_entry (A := fun z => Matrix.of (y z j))
    (B := fun z => Matrix.of (sl2Chart (a z j)))
    (fun r c => analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hy j) r) c)
    (fun r c => analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hu r) c) r c

variable [Fintype ι]

/-- The differential of words at a tuple, in coordinates. -/
def wordDifferential (v : ι → FreeGroup κ) (y : κ → Fin 2 → Fin 2 → ℂ) :
    (κ → Fin 3 → ℂ) →L[ℂ] ι → Fin 3 → ℂ :=
  (leftCoord (wordMap v y)).comp ((fderiv ℂ (wordMap v) y).comp (leftTangent y))

/-- The values of the words along the translates of a tuple. -/
theorem hasFDerivAt_wordMap_translate (hy : ∀ j, (Matrix.of (y j)).det = 1) :
    HasFDerivAt (fun a => wordMap v (translate y a))
      ((leftTangent (wordMap v y)).comp (wordDifferential v y)) 0 := by
  have h : HasFDerivAt (fun a => wordMap v (translate y a))
      ((fderiv ℂ (wordMap v) y).comp (leftTangent y)) 0 :=
    ((translate_zero y).symm ▸ (analyticAt_wordMap v y).differentiableAt.hasFDerivAt :
      HasFDerivAt (wordMap v) (fderiv ℂ (wordMap v) y) (translate y 0)).comp 0
        (hasFDerivAt_translate y)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun a => ?_)
  refine (leftTangent_leftCoord (det_wordMap hy) fun i => ?_).symm
  have := trace_adjugate_mul_eq_zero h
    ((eventually_det_translate (y := fun _ => y) (a := id) continuousAt_id rfl
      (Eventually.of_forall fun _ => hy)).mono fun a ha i => det_wordMap ha i) a i
  simpa using this

/-- **The differential of inverse words is a left inverse.** -/
theorem wordDifferential_leftInverse [DecidableEq ι] {w : κ → FreeGroup ι}
    (hw : ∀ j, FreeGroup.lift v (w j) = FreeGroup.of j) (hy : ∀ j, (Matrix.of (y j)).det = 1)
    (a : κ → Fin 3 → ℂ) :
    wordDifferential w (wordMap v y) (wordDifferential v y a) = a := by
  have h := hasFDerivAt_wordMap_translate (v := v) hy
  have hR : HasFDerivAt (wordMap w) (fderiv ℂ (wordMap w) (wordMap v y))
      (wordMap v (translate y 0)) := by
    rw [translate_zero]
    exact (analyticAt_wordMap w _).differentiableAt.hasFDerivAt
  have he : (fun a => wordMap w (wordMap v (translate y a))) =ᶠ[𝓝 0] translate y :=
    (eventually_det_translate (y := fun _ => y) (a := id) continuousAt_id rfl
      (Eventually.of_forall fun _ => hy)).mono fun b hb => wordMap_wordMap hw hb
  have h2 : HasFDerivAt (fun a => wordMap w (wordMap v (translate y a)))
      ((fderiv ℂ (wordMap w) (wordMap v y)).comp
        ((leftTangent (wordMap v y)).comp (wordDifferential v y))) 0 :=
    HasFDerivAt.comp (g := wordMap w) 0 hR h
  have hu := DFunLike.congr_fun (h2.unique
    ((hasFDerivAt_translate y).congr_of_eventuallyEq he)) a
  simp only [ContinuousLinearMap.comp_apply] at hu
  simp only [wordDifferential, ContinuousLinearMap.comp_apply, wordMap_wordMap hw hy] at hu ⊢
  rw [hu, leftCoord_leftTangent hy]

/-- **The differential is holomorphic in the tuple.** -/
theorem analyticAt_wordDifferential (v : ι → FreeGroup κ) (y : κ → Fin 2 → Fin 2 → ℂ) :
    AnalyticAt ℂ (wordDifferential v) y := by
  refine analyticAt_of_forall_apply fun a => ?_
  have hy : ∀ (j : κ) (r c : Fin 2), AnalyticAt ℂ
      (fun z : κ → Fin 2 → Fin 2 → ℂ => Matrix.of (z j) r c) y := fun j r c =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) c).comp
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => Fin 2 → ℂ) r).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : κ => Fin 2 → Fin 2 → ℂ) j))).analyticAt y
  have ht : AnalyticAt ℂ (fun z : κ → Fin 2 → Fin 2 → ℂ => leftTangent z a) y :=
    analyticAt_pi_iff.2 fun j => analyticAt_pi_iff.2 fun r => analyticAt_pi_iff.2 fun c =>
      analyticAt_mul_entry (B := fun _ => Matrix.of (tracelessArray (a j))) (hy j)
        (fun _ _ => analyticAt_const) r c
  have hδ : AnalyticAt ℂ (fun z => fderiv ℂ (wordMap v) z (leftTangent z a)) y :=
    ((ContinuousLinearMap.id ℂ
      ((κ → Fin 2 → Fin 2 → ℂ) →L[ℂ] ι → Fin 2 → Fin 2 → ℂ)).analyticAt_bilinear
      _).comp₂ (analyticAt_wordMap v y).fderiv ht
  refine analyticAt_pi_iff.2 fun i => ?_
  have hm := analyticAt_mul_entry
    (A := fun z => (Matrix.of (wordMap v z i)).adjugate)
    (B := fun z => Matrix.of (fderiv ℂ (wordMap v) z (leftTangent z a) i))
    (analyticAt_adjugate fun r c => analyticAt_pi_iff.1 (analyticAt_pi_iff.1
      (analyticAt_pi_iff.1 (analyticAt_wordMap v y) i) r) c)
    (fun r c => analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hδ i) r) c)
  exact analyticAt_pi_iff.2 fun k => by fin_cases k <;> exact hm _ _

end FarTopology.SkeinFloer
