/-
The form of the twisted character variety: closedness and isotropy.
-/
import Canon.TopologicalTheories.SkeinFloer.SplittingMarking
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Forms.Closedness
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Forms.PrefixDerivative
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Forms.RelatorPairing
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Forms.TwistedSlice
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Closedness and isotropy of the form of the twisted character variety

The form is half the two-form along the chain of the prefixes of the relator, whose first vertex
is `1` and whose last is `-1`. As every letter occurs with its inverse, its pull-back along a
holomorphic map into the neighbourhood is closed. On the tuples factoring through a homomorphism
onto a free group the last four letters are constant and the form is the cup product on the free
group along the relator, hence zero.

## Main definitions

* `FarTopology.SkeinFloer.fibreForm`: the pull-back to the fibres of a product.

## Main results

* `FarTopology.SkeinFloer.twistedSurfaceForm_eq_sum_edgeForm`
* `FarTopology.SkeinFloer.analyticAt_fibreForm`
* `FarTopology.SkeinFloer.fderiv_fibreForm_cyclic`: closedness.
* `FarTopology.SkeinFloer.twistedSurfaceForm_eq_zero_of_factoring`: isotropy.
-/

open Matrix Filter Topology Set
open scoped MatrixGroups

noncomputable section

namespace FarTopology.SkeinFloer

variable {g : ℕ}

/-- The letters of the relator as functions of the tuple. -/
def letterFunctions (g : ℕ) : List (SurfaceTuple g → Matrix (Fin 2) (Fin 2) ℂ) :=
  (List.ofFn fun i => [(matrixAt · (Sum.inl i)), (matrixAt · (Sum.inr i)),
      fun x => (matrixAt x (Sum.inl i)).adjugate,
      fun x => (matrixAt x (Sum.inr i)).adjugate]).flatten ++
    [fun x => sliceFst (commutatorProduct x), fun x => sliceSnd (commutatorProduct x),
      fun x => (sliceFst (commutatorProduct x)).adjugate,
      fun x => (sliceSnd (commutatorProduct x)).adjugate]

/-- The letters are the values of the functions. -/
theorem stabilisedLetters_eq_map (x : SurfaceTuple g) :
    stabilisedLetters x = (letterFunctions g).map (· x) := by
  simp [stabilisedLetters, letterFunctions, surfaceLetters, commutatorLetters, List.map_flatten,
    List.map_ofFn, Function.comp_def]

/-- The relator of the stabilised surface has `4 (g + 1)` letters. -/
theorem length_letterFunctions (g : ℕ) : (letterFunctions g).length = 4 * (g + 1) := by
  simp [letterFunctions, List.length_flatten, List.map_ofFn, Function.comp_def]
  ring

/-- A predicate of all letters holds as soon as it holds at the generators and the last pair and
passes to adjugates. -/
theorem forall_mem_letterFunctions
    {p : (SurfaceTuple g → Matrix (Fin 2) (Fin 2) ℂ) → Prop}
    (hgen : ∀ s, p (matrixAt · s)) (hfst : p fun x => sliceFst (commutatorProduct x))
    (hsnd : p fun x => sliceSnd (commutatorProduct x))
    (hadj : ∀ f, p f → p fun x => (f x).adjugate) : ∀ f ∈ letterFunctions g, p f := by
  intro f hf
  simp only [letterFunctions, List.mem_append, List.mem_flatten, List.mem_ofFn] at hf
  rcases hf with ⟨_, ⟨i, rfl⟩, hf⟩ | hf <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf <;>
    rcases hf with rfl | rfl | rfl | rfl <;>
    first
      | exact hgen _
      | exact hfst
      | exact hsnd
      | exact hadj _ (hgen _)
      | exact hadj _ hfst
      | exact hadj _ hsnd

/-- The entries of a product of analytic matrices are analytic. -/
theorem analyticAt_list_prod {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E}
    (L : List α) (f : α → E → Matrix (Fin 2) (Fin 2) ℂ)
    (hf : ∀ a ∈ L, ∀ i j, AnalyticAt ℂ (fun y => f a y i j) x) (i j : Fin 2) :
    AnalyticAt ℂ (fun y => (L.map (f · y)).prod i j) x := by
  induction L generalizing i j with
  | nil => exact analyticAt_const
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, Fin.sum_univ_two]
    have h := fun b hb => hf b (List.mem_cons_of_mem a hb)
    exact ((hf a (List.mem_cons_self ..) i 0).mul (ih h 0 j)).add
      ((hf a (List.mem_cons_self ..) i 1).mul (ih h 1 j))

/-- The entries of a generator are analytic. -/
theorem analyticAt_matrixAt (s : Fin g ⊕ Fin g) (i j : Fin 2) (x : SurfaceTuple g) :
    AnalyticAt ℂ (fun y => matrixAt y s i j) x :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) j).comp
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => Fin 2 → ℂ) i).comp
      (ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : Fin g ⊕ Fin g => Fin 2 → Fin 2 → ℂ) s))).analyticAt x

/-- The entries of the adjugate of an analytic matrix are analytic. -/
theorem analyticAt_adjugate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E}
    {f : E → Matrix (Fin 2) (Fin 2) ℂ} (hf : ∀ i j, AnalyticAt ℂ (fun y => f y i j) x)
    (i j : Fin 2) : AnalyticAt ℂ (fun y => (f y).adjugate i j) x := by
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two] <;>
    first | exact hf _ _ | exact (hf _ _).neg

/-- The product of commutators is analytic. -/
theorem analyticAt_commutatorProduct (x : SurfaceTuple g) (i j : Fin 2) :
    AnalyticAt ℂ (fun y => commutatorProduct y i j) x := by
  have h : ∀ y : SurfaceTuple g, commutatorProduct y =
      ((List.ofFn fun a => [(Sum.inl a, true), (Sum.inr a, true), (Sum.inl a, false),
        (Sum.inr a, false)]).flatten.map fun p : (Fin g ⊕ Fin g) × Bool =>
          bif p.2 then matrixAt y p.1 else (matrixAt y p.1).adjugate).prod := fun y => by
    simp [commutatorProduct, surfaceLetters, commutatorLetters, List.map_flatten, List.map_ofFn,
      Function.comp_def]
  simp only [h]
  refine analyticAt_list_prod _
    (fun (p : (Fin g ⊕ Fin g) × Bool) y => bif p.2 then matrixAt y p.1
    else (matrixAt y p.1).adjugate) (fun p _ i j => ?_) i j
  rcases p with ⟨s, _ | _⟩
  · exact analyticAt_adjugate (fun i j => analyticAt_matrixAt s i j x) i j
  · exact analyticAt_matrixAt s i j x

/-- The entries of the letters are analytic where the slice is. -/
theorem analyticAt_letter {x : SurfaceTuple g} (hx : commutatorProduct x ∈ sliceDomain) :
    ∀ f ∈ letterFunctions g, ∀ i j, AnalyticAt ℂ (fun y => f y i j) x :=
  forall_mem_letterFunctions (fun s i j => analyticAt_matrixAt s i j x)
    (fun i j => (analyticAt_slice (analyticAt_commutatorProduct x) hx i j).1)
    (fun i j => (analyticAt_slice (analyticAt_commutatorProduct x) hx i j).2)
    (fun _ hf => analyticAt_adjugate hf)

/-- The prefixes of the relator are analytic where the slice is. -/
theorem analyticAt_prefixArray {x : SurfaceTuple g} (hx : commutatorProduct x ∈ sliceDomain)
    (i : ℕ) : AnalyticAt ℂ (prefixArray i) x := by
  refine AnalyticAt.pi fun a => AnalyticAt.pi fun b => ?_
  simp only [prefixArray, stabilisedLetters_eq_map, ← List.map_take]
  exact analyticAt_list_prod _ _
    (fun f hf => analyticAt_letter hx f (List.mem_of_mem_take hf)) a b

/-- The letters at a point of the neighbourhood have determinant one. -/
theorem det_letter {x : SurfaceTuple g} (hx : x ∈ twistedNeighbourhood g) :
    ∀ f ∈ letterFunctions g, (f x).det = 1 :=
  forall_mem_letterFunctions (hx.1) (det_sliceFst hx.2)
    (det_sliceSnd hx.2)
    (fun f hf => by rw [Matrix.det_adjugate, hf, one_pow])

/-- The prefixes at a point of the neighbourhood have determinant one. -/
theorem det_prefixArray {x : SurfaceTuple g} (hx : x ∈ twistedNeighbourhood g) (i : ℕ) :
    (Matrix.of (prefixArray i x)).det = 1 := by
  show ((stabilisedLetters x).take i).prod.det = 1
  rw [stabilisedLetters_eq_map, ← Matrix.coe_detMonoidHom, map_list_prod]
  refine List.prod_eq_one fun c hc => ?_
  obtain ⟨M, hM, rfl⟩ := List.mem_map.1 hc
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 (List.mem_of_mem_take hM)
  exact det_letter hx f hf

/-- The product of commutators at a point of the neighbourhood has determinant one. -/
theorem det_commutatorProduct {x : SurfaceTuple g} (hx : x ∈ twistedNeighbourhood g) :
    (commutatorProduct x).det = 1 := by
  rw [commutatorProduct, ← Matrix.coe_detMonoidHom, map_list_prod]
  refine List.prod_eq_one fun c hc => ?_
  obtain ⟨M, hM, rfl⟩ := List.mem_map.1 hc
  have hM' : M ∈ stabilisedLetters x := List.mem_append_left _ hM
  rw [stabilisedLetters_eq_map] at hM'
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hM'
  exact det_letter hx f hf

/-- The relator takes the value `-1` on the neighbourhood. -/
theorem prefixArray_last {x : SurfaceTuple g} (hx : x ∈ twistedNeighbourhood g) :
    Matrix.of (prefixArray (4 * (g + 1)) x) = -1 := by
  show ((stabilisedLetters x).take (4 * (g + 1))).prod = -1
  rw [List.take_of_length_le (by rw [stabilisedLetters_eq_map, List.length_map,
      length_letterFunctions]), stabilisedLetters, List.prod_append,
    prod_commutatorLetters_slice (det_commutatorProduct hx) hx.2, torusTarget, mul_neg]
  show -(commutatorProduct x * (commutatorProduct x).adjugate) = -1
  rw [Matrix.mul_adjugate, det_commutatorProduct hx, one_smul]

/-- Each prefix is the previous one times a letter. -/
theorem prefixArray_succ {i : ℕ} (hi : i < (letterFunctions g).length) (x : SurfaceTuple g) :
    Matrix.of (prefixArray (i + 1) x) =
      Matrix.of (prefixArray i x) * ((letterFunctions g)[i] x) := by
  show ((stabilisedLetters x).take (i + 1)).prod = ((stabilisedLetters x).take i).prod * _
  simp only [stabilisedLetters_eq_map]
  rw [List.prod_take_succ _ _ (by simpa using hi), List.getElem_map]

/-- The linear form `tr` on two by two matrices. -/
abbrev matrixTrace : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ :=
  Matrix.traceLinearMap (Fin 2) ℂ ℂ

/-- **The form along the chain of prefixes.** -/
theorem twistedSurfaceForm_eq_sum_edgeForm {x : SurfaceTuple g}
    (hx : commutatorProduct x ∈ sliceDomain) (v w : SurfaceTuple g) :
    twistedSurfaceForm stabilise x v w = (1 / 2 : ℂ) * ∑ j ∈ Finset.range (4 * (g + 1)),
      edgeForm matrixTrace (prefixDeriv j x v) (prefixDeriv j x w)
        (prefixDeriv (j + 1) x v) (prefixDeriv (j + 1) x w) :=
  twistedSurfaceForm_eq_sum hx v w

section Pullback

open scoped Matrix.Norms.Operator

/-- An array of numbers as a matrix. -/
def arrayToMatrix : (Fin 2 → Fin 2 → ℂ) →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℂ).toLinearMap

/-- An array as a matrix has the same entries. -/
@[simp]
theorem arrayToMatrix_apply (f : Fin 2 → Fin 2 → ℂ) : arrayToMatrix f = Matrix.of f := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The prefix of the relator along a map, as a matrix. -/
abbrev prefixMatrix (σ : E → SurfaceTuple g) (i : ℕ) (y : E) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of (prefixArray i (σ y))

/-- A prefix along an analytic map is analytic. -/
theorem analyticAt_prefixMatrix {σ : E → SurfaceTuple g} {x : E} (hσ : AnalyticAt ℂ σ x)
    (hx : commutatorProduct (σ x) ∈ sliceDomain) (i : ℕ) :
    AnalyticAt ℂ (prefixMatrix σ i) x :=
  (arrayToMatrix.analyticAt _).comp (x := x)
    ((analyticAt_prefixArray hx i).comp hσ)

/-- The logarithmic derivative of a prefix along a map. -/
theorem prefixDeriv_fderiv {σ : E → SurfaceTuple g} {x : E} (hσ : DifferentiableAt ℂ σ x)
    (hx : commutatorProduct (σ x) ∈ sliceDomain) (i : ℕ) (v : E) :
    prefixDeriv i (σ x) (fderiv ℂ σ x v) =
      logDeriv' (prefixMatrix σ i) (fun y => (prefixMatrix σ i y).adjugate) x v := by
  have h := (arrayToMatrix.hasFDerivAt.comp x
    ((analyticAt_prefixArray hx i).differentiableAt.hasFDerivAt.comp x hσ.hasFDerivAt))
  have h' : HasFDerivAt (prefixMatrix σ i) (arrayToMatrix ∘L
      (fderiv ℂ (prefixArray i) (σ x) ∘L fderiv ℂ σ x)) x := h
  rw [logDeriv']
  erw [h'.fderiv]
  rfl

/-- The derivative of the adjugate of a matrix function with determinant one. -/
theorem fderiv_adjugate_of_det_eq_one {f : E → Matrix (Fin 2) (Fin 2) ℂ} {x : E}
    (hf : AnalyticAt ℂ f x) (hdet : ∀ᶠ y in 𝓝 x, (f y).det = 1) :
    DifferentiableAt ℂ (fun y => (f y).adjugate) x ∧ ∀ v,
      fderiv ℂ (fun y => (f y).adjugate) x v =
        -((f x).adjugate * fderiv ℂ f x v * (f x).adjugate) := by
  let adj : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := Matrix.adjugate
      map_add' := fun A B => by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, add_comm]
      map_smul' := fun c A => by simp [Matrix.adjugate_smul] }
  have hd : DifferentiableAt ℂ (fun y => (f y).adjugate) x :=
    adj.toContinuousLinearMap.differentiableAt.comp x hf.differentiableAt
  refine ⟨hd, fun v => ?_⟩
  have h1 := (hd.hasFDerivAt.mul' hf.differentiableAt.hasFDerivAt).congr_of_eventuallyEq
    (f₁ := fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) (hdet.mono fun y hy => by
      simp [Matrix.adjugate_mul, hy])
  have h2 := congrArg (fun L : E →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ => L v)
    ((hasFDerivAt_const (1 : Matrix (Fin 2) (Fin 2) ℂ) x).unique h1)
  calc fderiv ℂ (fun y => (f y).adjugate) x v
      = fderiv ℂ (fun y => (f y).adjugate) x v * f x * (f x).adjugate := by
        rw [mul_assoc, Matrix.mul_adjugate, hdet.self_of_nhds, one_smul, mul_one]
    _ = -((f x).adjugate * fderiv ℂ f x v * (f x).adjugate) := by
        have h3 : (f x).adjugate * fderiv ℂ f x v +
            fderiv ℂ (fun y => (f y).adjugate) x v * f x = 0 := h2.symm
        rw [eq_neg_of_add_eq_zero_right h3, neg_mul]

/-- The logarithmic derivative of a product of matrix functions with determinant one. -/
theorem logDeriv'_mul {f f' h : E → Matrix (Fin 2) (Fin 2) ℂ} {x : E}
    (hf : DifferentiableAt ℂ f x) (hf' : DifferentiableAt ℂ f' x)
    (hh : ∀ᶠ y in 𝓝 x, h y = f y * f' y) (hdet' : (f' x).det = 1) (c : E) :
    fderiv ℂ h x c * (h x).adjugate =
      fderiv ℂ f x c * (f x).adjugate +
        f x * (fderiv ℂ f' x c * (f' x).adjugate) * (f x).adjugate := by
  have h1 : f' x * (f' x).adjugate = 1 := by rw [Matrix.mul_adjugate, hdet', one_smul]
  have e : fderiv ℂ h x c = f x * fderiv ℂ f' x c + fderiv ℂ f x c * f' x :=
    congrArg (fun L : E →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ => L c)
      ((hf.hasFDerivAt.mul' hf'.hasFDerivAt).congr_of_eventuallyEq hh).fderiv
  rw [e, hh.self_of_nhds, Matrix.adjugate_mul_distrib, add_mul]
  rw [mul_assoc (fderiv ℂ f x c), ← mul_assoc (f' x), h1, one_mul, add_comm]
  simp only [mul_assoc]

/-- A matrix function which is constant near a point has logarithmic derivative zero there. -/
theorem logDeriv'_eq_zero_of_eventuallyEq {f f' : E → Matrix (Fin 2) (Fin 2) ℂ}
    {M : Matrix (Fin 2) (Fin 2) ℂ} {x : E} (hf : f =ᶠ[𝓝 x] fun _ => M) (c : E) :
    logDeriv' f f' x c = 0 := by
  exact (congrArg (fun L : E →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ => L c * f' x)
    (hf.fderiv_eq.trans (fderiv_const_apply M))).trans (zero_mul _)

/-- Functions which agree near a point have the same logarithmic derivative there. -/
theorem logDeriv'_congr {f h : E → Matrix (Fin 2) (Fin 2) ℂ} {x : E} (hfh : f =ᶠ[𝓝 x] h) (c : E) :
    logDeriv' f (fun y => (f y).adjugate) x c = fderiv ℂ h x c * (h x).adjugate := by
  exact congrArg₂ (fun (L : E →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ) N => L c * Matrix.adjugate N)
    hfh.fderiv_eq hfh.self_of_nhds

end Pullback

/-- The increment of the logarithmic derivative along one letter. -/
theorem conj_mul_add_sub {R : Type*} [Ring R] (P Q dP dL L L' : R) (h : L * L' = 1) :
    P * dL * (L' * Q) + dP * L * (L' * Q) - dP * Q = P * (dL * L') * Q := by
  rw [mul_assoc dP L, ← mul_assoc L, h, one_mul, mul_assoc P dL, ← mul_assoc dL, ← mul_assoc,
    add_sub_cancel_right]

/-- A function with values in the linear maps of a space of finite dimension is analytic when all
its values at vectors are. -/
theorem analyticAt_of_forall_apply {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] [NormedAddCommGroup G]
    [NormedSpace ℂ G] {f : E → F →L[ℂ] G} {x : E}
    (hf : ∀ u, AnalyticAt ℂ (fun y => f y u) x) : AnalyticAt ℂ f x := by
  have := FiniteDimensional.complete ℂ F
  let b := Module.finBasis ℂ F
  have hrep : f = fun y => ∑ a, ContinuousLinearMap.smulRightL ℂ F G
      (b.coord a).toContinuousLinearMap (f y (b a)) := by
    funext y
    ext u
    conv_lhs => rw [← b.sum_repr u, map_sum]
    simp [map_smul]
  rw [hrep]
  exact Finset.analyticAt_fun_sum _ fun a _ =>
    ((ContinuousLinearMap.smulRightL ℂ F G (b.coord a).toContinuousLinearMap).analyticAt
      _).comp (x := x) (hf (b a))

section Fibre

variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- The form pulled back to the fibres of a product along a map. -/
def fibreForm (σ : P × F → SurfaceTuple g) (x : P × F) : F →L[ℂ] F →L[ℂ] ℂ :=
  ((LinearMap.toContinuousLinearMap (𝕜 := ℂ)).toLinearMap ∘ₗ
    (twistedSurfaceForm stabilise (σ x)).compl₁₂
      ((fderiv ℂ σ x).toLinearMap ∘ₗ LinearMap.inr ℂ P F)
      ((fderiv ℂ σ x).toLinearMap ∘ₗ LinearMap.inr ℂ P F)).toContinuousLinearMap

/-- The fibre form is the form of the surface on the images of the two vectors. -/
@[simp]
theorem fibreForm_apply (σ : P × F → SurfaceTuple g) (x : P × F) (u w : F) :
    fibreForm σ x u w =
      twistedSurfaceForm stabilise (σ x) (fderiv ℂ σ x (0, u)) (fderiv ℂ σ x (0, w)) := rfl

/-- The pulled-back form is alternating. -/
theorem fibreForm_neg (σ : P × F → SurfaceTuple g) (x : P × F) (u w : F) :
    fibreForm σ x u w = -fibreForm σ x w u :=
  ((twistedSurfaceForm_isAlt stabilise (σ x)).neg_eq _ _).symm

open scoped Matrix.Norms.Operator in
/-- The pulled-back form in logarithmic derivatives. -/
theorem fibreForm_eq_sum {σ : P × F → SurfaceTuple g} {x : P × F} (hσ : DifferentiableAt ℂ σ x)
    (hx : commutatorProduct (σ x) ∈ sliceDomain) (u w : F) :
    fibreForm σ x u w = (1 / 2 : ℂ) * ∑ j ∈ Finset.range (4 * (g + 1)),
      edgeForm matrixTrace
        (logDeriv' (prefixMatrix σ j) (fun y => (prefixMatrix σ j y).adjugate) x (0, u))
        (logDeriv' (prefixMatrix σ j) (fun y => (prefixMatrix σ j y).adjugate) x (0, w))
        (logDeriv' (prefixMatrix σ (j + 1)) (fun y => (prefixMatrix σ (j + 1) y).adjugate) x
          (0, u))
        (logDeriv' (prefixMatrix σ (j + 1)) (fun y => (prefixMatrix σ (j + 1) y).adjugate) x
          (0, w)) := by
  simp only [fibreForm_apply, twistedSurfaceForm_eq_sum_edgeForm hx, prefixDeriv_fderiv hσ hx]

open scoped Matrix.Norms.Operator in
/-- The pulled-back form is analytic. -/
theorem analyticAt_fibreForm {σ : P × F → SurfaceTuple g} {U : Set (P × F)}
    (hU : IsOpen U) (hσ : AnalyticOnNhd ℂ σ U) (hσU : MapsTo σ U (twistedNeighbourhood g))
    {x : P × F} (hx : x ∈ U) : AnalyticAt ℂ (fibreForm σ) x := by
  have := FiniteDimensional.complete ℂ F
  refine analyticAt_of_forall_apply fun u => analyticAt_of_forall_apply fun w => ?_
  let r : ℕ → F → P × F → Matrix (Fin 2) (Fin 2) ℂ := fun j c y =>
    logDeriv' (prefixMatrix σ j) (fun y => (prefixMatrix σ j y).adjugate) y (0, c)
  have hr : ∀ j c, AnalyticAt ℂ (r j c) x := fun j c => by
    have hP := analyticAt_prefixMatrix (hσ x hx) (hσU hx).2 j
    have hQ : AnalyticAt ℂ (fun y => (prefixMatrix σ j y).adjugate) x := by
      have h : ∀ a b, AnalyticAt ℂ (fun y => prefixMatrix σ j y a b) x := fun a b =>
        ((Matrix.entryLinearMap ℂ ℂ a b).toContinuousLinearMap.analyticAt _).comp (x := x) hP
      have h' : AnalyticAt ℂ (fun y a b => (prefixMatrix σ j y).adjugate a b) x :=
        AnalyticAt.pi fun a => AnalyticAt.pi fun b => analyticAt_adjugate h a b
      exact (arrayToMatrix.analyticAt _).comp
        (x := x) h'
    exact ((((ContinuousLinearMap.apply ℂ (Matrix (Fin 2) (Fin 2) ℂ)
      ((0 : P), c)).analyticAt _).comp (x := x) hP.fderiv).mul hQ :)
  have htr : ∀ a b c d, AnalyticAt ℂ (fun y => matrixTrace (r a b y * r c d y)) x :=
    fun a b c d => ((matrixTrace.toContinuousLinearMap).analyticAt _).comp (x := x)
      ((hr a b).mul (hr c d))
  refine ((analyticAt_const (v := (1 / 2 : ℂ))).mul (Finset.analyticAt_fun_sum
    (Finset.range (4 * (g + 1)))
    fun j _ => (htr j u (j + 1) w).sub (htr j w (j + 1) u))).congr ?_
  filter_upwards [hU.mem_nhds hx] with y hy
  exact (fibreForm_eq_sum (hσ y hy).differentiableAt (hσU hy).2 u w).symm

open scoped Matrix.Norms.Operator in
/-- **The form is closed.** -/
theorem fderiv_fibreForm_cyclic [CompleteSpace P] {σ : P × F → SurfaceTuple g} {U : Set (P × F)}
    (hU : IsOpen U) (hσ : AnalyticOnNhd ℂ σ U) (hσU : MapsTo σ U (twistedNeighbourhood g))
    {x : P × F} (hx : x ∈ U) (u v w : F) :
    fderiv ℂ (fibreForm σ) x (0, u) v w + fderiv ℂ (fibreForm σ) x (0, v) w u +
      fderiv ℂ (fibreForm σ) x (0, w) u v = 0 := by
  have := FiniteDimensional.complete ℂ F
  let N := 4 * (g + 1)
  let Q : ℕ → P × F → Matrix (Fin 2) (Fin 2) ℂ := fun j y => (prefixMatrix σ j y).adjugate
  have hP : ∀ j, AnalyticAt ℂ (prefixMatrix σ j) x := fun j =>
    analyticAt_prefixMatrix (hσ x hx) (hσU hx).2 j
  have hQ := fun j => fderiv_adjugate_of_det_eq_one (hP j)
    ((hU.eventually_mem hx).mono fun y hy => det_prefixArray (hσU hy) j)
  let θ : ℕ → P × F → Matrix (Fin 2) (Fin 2) ℂ := fun j c =>
    logDeriv' (prefixMatrix σ j) (Q j) x c
  have key := sum_fderiv_chainForm matrixTrace.toContinuousLinearMap
    (fun a b => Matrix.trace_mul_comm a b) (P := prefixMatrix σ) (Q := Q) (N := N)
    (fun j _ => (hP j).contDiffAt) (fun j _ => (hQ j).1)
    (u := (0, u)) (v := (0, v)) (w := (0, w)) (fun j _ a _ => (hQ j).2 a)
  -- the letters cancel
  have hlet : ∀ j (hj : j < (letterFunctions g).length) (c : P × F), θ (j + 1) c - θ j c =
      prefixMatrix σ j x * (fderiv ℂ (fun y => (letterFunctions g)[j] (σ y)) x c *
        ((letterFunctions g)[j] (σ x)).adjugate) * Q j x := by
    intro j hj c
    have hd : AnalyticAt ℂ (fun y => (letterFunctions g)[j] (σ y)) x :=
      ((arrayToMatrix.analyticAt _).comp (x := x)
        (AnalyticAt.pi fun a => AnalyticAt.pi fun b =>
          ((analyticAt_letter (hσU hx).2 _ (List.getElem_mem hj) a b).comp (hσ x hx)) :) :)
    have hmul : prefixMatrix σ (j + 1) = fun y =>
        prefixMatrix σ j y * (letterFunctions g)[j] (σ y) :=
      funext fun y => prefixArray_succ hj (σ y)
    have hP1 : (prefixMatrix σ j x) * Q j x = 1 := by
      simp [Q, Matrix.mul_adjugate, det_prefixArray (hσU hx) j]
    simp only [θ, logDeriv', Q, hmul,
      fderiv_fun_mul' (hP j).differentiableAt hd.differentiableAt, _root_.add_apply,
      _root_.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul, add_mul]
    have h1 : (letterFunctions g)[j] (σ x) * ((letterFunctions g)[j] (σ x)).adjugate = 1 := by
      simp [Matrix.mul_adjugate, det_letter (hσU hx) _ (List.getElem_mem hj)]
    have h2 : (prefixMatrix σ (j + 1) x).adjugate =
        ((letterFunctions g)[j] (σ x)).adjugate * (prefixMatrix σ j x).adjugate := by
      rw [hmul, Matrix.adjugate_mul_distrib]
    rw [h2]
    exact conj_mul_add_sub _ _ _ _ _ _ h1
  let T : (SurfaceTuple g → Matrix (Fin 2) (Fin 2) ℂ) → ℂ := fun f =>
    tripleForm matrixTrace (fderiv ℂ (fun y => f (σ y)) x (0, u) * (f (σ x)).adjugate)
      (fderiv ℂ (fun y => f (σ y)) x (0, v) * (f (σ x)).adjugate)
      (fderiv ℂ (fun y => f (σ y)) x (0, w) * (f (σ x)).adjugate)
  have hadj : ∀ f ∈ letterFunctions g, T (fun y => (f y).adjugate) = -T f := by
    intro f hf
    have hd : AnalyticAt ℂ (fun y => f (σ y)) x :=
      ((arrayToMatrix.analyticAt _).comp (x := x)
        (AnalyticAt.pi fun a => AnalyticAt.pi fun b =>
          ((analyticAt_letter (hσU hx).2 _ hf a b).comp (hσ x hx)) :) :)
    have h1 : (f (σ x)).adjugate.adjugate = f (σ x) := by
      rw [Matrix.adjugate_adjugate _ (by simp)]
      simp
    have hval : ∀ c, fderiv ℂ (fun y => (f (σ y)).adjugate) x c * (f (σ x)).adjugate.adjugate =
        -((f (σ x)).adjugate * (fderiv ℂ (fun y => f (σ y)) x c * (f (σ x)).adjugate) *
          f (σ x)) := fun c => by
      rw [(fderiv_adjugate_of_det_eq_one hd
        ((hU.eventually_mem hx).mono fun y hy => det_letter (hσU hy) f hf)).2 c, h1]
      simp only [neg_mul, mul_assoc]
    simp only [T, hval, tripleForm_neg]
    rw [tripleForm_conj matrixTrace (fun a b => Matrix.trace_mul_comm a b)
      (by rw [Matrix.mul_adjugate, det_letter (hσU hx) f hf, one_smul])]
  have hzero : ((letterFunctions g).map T).sum = 0 := by
    have hblock : ∀ f h, f ∈ letterFunctions g → h ∈ letterFunctions g →
        ([f, h, fun y => (f y).adjugate, fun y => (h y).adjugate].map T).sum = 0 := by
      intro f h hf hh
      simp [hadj f hf, hadj h hh]
    rw [letterFunctions, List.map_append, List.sum_append, List.map_flatten, List.sum_flatten,
      hblock _ _ (by simp [letterFunctions]) (by simp [letterFunctions]), add_zero]
    refine List.sum_eq_zero fun c hc => ?_
    simp only [List.map_map, List.mem_map, List.mem_ofFn] at hc
    obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hc
    exact hblock _ _ (by simp [letterFunctions]; left; exact ⟨i, by simp⟩)
      (by simp [letterFunctions]; left; exact ⟨i, by simp⟩)
  have hedge : ∑ j ∈ Finset.range N, tripleForm matrixTrace (θ (j + 1) (0, u) - θ j (0, u))
      (θ (j + 1) (0, v) - θ j (0, v)) (θ (j + 1) (0, w) - θ j (0, w)) = 0 := by
    rw [← hzero]
    have hN : N = (letterFunctions g).length := (length_letterFunctions g).symm
    rw [hN, ← Fin.sum_univ_eq_sum_range (fun j => tripleForm matrixTrace
      (θ (j + 1) (0, u) - θ j (0, u)) (θ (j + 1) (0, v) - θ j (0, v))
      (θ (j + 1) (0, w) - θ j (0, w))), ← Fin.sum_univ_fun_getElem]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hlet j j.2, hlet j j.2, hlet j j.2,
      tripleForm_conj matrixTrace (fun a b => Matrix.trace_mul_comm a b)]
    simp [Q, Matrix.adjugate_mul, det_prefixArray (hσU hx) j.1]
  have hend : ∀ j, (∃ c, ∀ᶠ y in 𝓝 x, prefixMatrix σ j y = c) → ∀ c, θ j c = 0 := by
    rintro j ⟨M, hM⟩ c
    simp only [θ, logDeriv']
    have hz : HasFDerivAt (prefixMatrix σ j) (0 : P × F →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ) x :=
      (hasFDerivAt_const M x).congr_of_eventuallyEq hM
    erw [hz.fderiv]
    exact zero_mul _
  have hlast := hend N ⟨-1, (hU.eventually_mem hx).mono fun y hy => prefixArray_last (hσU hy)⟩
  have hfirst := hend 0 ⟨1, Eventually.of_forall fun y => by
    simp [prefixMatrix, prefixArray]
    rfl⟩
  have h0 : tripleForm matrixTrace 0 0 0 = 0 := by simp [tripleForm]
  have hω := (analyticAt_fibreForm hU hσ hσU hx).differentiableAt
  have happ : ∀ a b c, fderiv ℂ (fibreForm σ) x (0, c) a b =
      (1 / 2 : ℂ) * fderiv ℂ (fun y => ∑ j ∈ Finset.range N, edgeForm matrixTrace
        (logDeriv' (prefixMatrix σ j) (Q j) y (0, a)) (logDeriv' (prefixMatrix σ j) (Q j) y (0, b))
        (logDeriv' (prefixMatrix σ (j + 1)) (Q (j + 1)) y (0, a))
        (logDeriv' (prefixMatrix σ (j + 1)) (Q (j + 1)) y (0, b))) x (0, c) := by
    intro a b c
    have h1 := (hω.hasFDerivAt.clm_apply (hasFDerivAt_const a x)).clm_apply
      (hasFDerivAt_const b x)
    have h2 := (h1.const_smul (2 : ℂ)).congr_of_eventuallyEq (f₁ := fun y =>
      ∑ j ∈ Finset.range N, edgeForm matrixTrace
        (logDeriv' (prefixMatrix σ j) (Q j) y (0, a)) (logDeriv' (prefixMatrix σ j) (Q j) y (0, b))
        (logDeriv' (prefixMatrix σ (j + 1)) (Q (j + 1)) y (0, a))
        (logDeriv' (prefixMatrix σ (j + 1)) (Q (j + 1)) y (0, b)))
      ((hU.eventually_mem hx).mono fun y hy => by
        rw [Pi.smul_apply, smul_eq_mul,
          fibreForm_eq_sum (hσ y hy).differentiableAt (hσU hy).2 a b, ← mul_assoc]
        norm_num [N, Q])
    rw [h2.fderiv]
    simp
  have hk : matrixTrace.toContinuousLinearMap.toLinearMap = matrixTrace :=
    LinearMap.coe_toContinuousLinearMap _
  simp only [hk] at key
  simp only [θ] at hedge hlast hfirst
  rw [hedge, hlast, hlast, hlast, hfirst, hfirst, hfirst, h0, sub_zero, add_zero] at key
  rw [happ, happ, happ]
  linear_combination (1 / 2 : ℂ) * key

end Fibre

section Isotropy

/-- The surface word. -/
def surfaceWord (g : ℕ) : List ((Fin g ⊕ Fin g) × Bool) :=
  (List.ofFn fun i => [(Sum.inl i, true), (Sum.inr i, true), (Sum.inl i, false),
    (Sum.inr i, false)]).flatten

/-- The surface word is the relator. -/
theorem mk_surfaceWord (g : ℕ) :
    FreeGroup.mk (surfaceWord g) = Surface.surfaceRelator g := by
  have h : ∀ L : List (List ((Fin g ⊕ Fin g) × Bool)),
      FreeGroup.mk L.flatten = (L.map FreeGroup.mk).prod := fun L => by
    induction L with
    | nil => rfl
    | cons a L ih => rw [List.flatten_cons, List.map_cons, List.prod_cons, ← ih, FreeGroup.mul_mk]
  rw [surfaceWord, h, List.map_ofFn, Surface.surfaceRelator]
  refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
  simp [FreeGroup.of, FreeGroup.mul_mk, FreeGroup.inv_mk, FreeGroup.invRev]

/-- The relator lies in the commutator subgroup. -/
theorem surfaceRelator_mem_commutator (g : ℕ) :
    Surface.surfaceRelator g ∈ commutator (FreeGroup (Fin g ⊕ Fin g)) := by
  rw [Surface.surfaceRelator]
  refine Subgroup.list_prod_mem _ fun c hc => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- The sum over the edges of a word of the two-form of two crossed homomorphisms is the
antisymmetrised cup product along the word. -/
theorem sum_edgeForm_eq_wordSum_sub {Γ α n R : Type*} [Group Γ] [Fintype n] [DecidableEq n]
    [CommRing R] {ρ : Γ →* Matrix.SpecialLinearGroup n R} {u v : Γ → Matrix n n R}
    (hu : ∀ g h, u (g * h) = u g + (ρ g).1 * u h * (ρ g)⁻¹.1)
    (hv : ∀ g h, v (g * h) = v g + (ρ g).1 * v h * (ρ g)⁻¹.1) (x : α → Γ)
    (L : List (α × Bool)) (P : Γ) :
    ∑ j ∈ Finset.range L.length, edgeForm (Matrix.traceLinearMap n R R)
        (u (P * FreeGroup.lift x (FreeGroup.mk (L.take j))))
        (v (P * FreeGroup.lift x (FreeGroup.mk (L.take j))))
        (u (P * FreeGroup.lift x (FreeGroup.mk (L.take (j + 1)))))
        (v (P * FreeGroup.lift x (FreeGroup.mk (L.take (j + 1))))) =
      wordSum x (traceCup ρ u v) P L - wordSum x (traceCup ρ v u) P L := by
  induction L generalizing P with
  | nil => simp [wordSum]
  | cons p L ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    obtain ⟨a, _ | _⟩ := p
    · have h := ih (P * (x a)⁻¹)
      simp only [mul_assoc, FreeGroup.lift_mk, List.take_succ_cons, List.map_cons,
        List.prod_cons, List.take_zero, List.map_nil, List.prod_nil, mul_one, wordSum,
        cond_false] at h ⊢
      rw [h]
      obtain ⟨Q, rfl⟩ : ∃ Q, Q * x a = P := ⟨P * (x a)⁻¹, inv_mul_cancel_right _ _⟩
      simp only [mul_inv_cancel_right, edgeForm, Matrix.traceLinearMap_apply, traceCup, hu Q,
        hv Q, add_mul, Matrix.trace_add]
      rw [Matrix.trace_mul_comm (v Q) (u Q),
        Matrix.trace_mul_comm ((ρ Q).1 * u (x a) * (ρ Q)⁻¹.1) (v Q),
        Matrix.trace_mul_comm ((ρ Q).1 * v (x a) * (ρ Q)⁻¹.1) (u Q)]
      ring
    · have h := ih (P * x a)
      simp only [mul_assoc, FreeGroup.lift_mk, List.take_succ_cons, List.map_cons,
        List.prod_cons, List.take_zero, List.map_nil, List.prod_nil, mul_one, wordSum,
        cond_true] at h ⊢
      rw [h]
      simp only [edgeForm, Matrix.traceLinearMap_apply, traceCup, hu P, hv P, mul_add,
        Matrix.trace_add]
      rw [Matrix.trace_mul_comm (v P) (u P)]
      ring

open scoped Matrix.Norms.Operator in
/-- **Isotropy.** A map into the tuples which factor through a homomorphism onto a free group
pulls the form back to zero. -/
theorem twistedSurfaceForm_eq_zero_of_factoring {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {π : Type*} [Group π] {β : Type*} (e : π ≃* FreeGroup β)
    (ι : PresentedGroup ({Surface.surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))) →* π)
    (hι : Function.Surjective ι) {σ : E → SurfaceTuple g} {x : E}
    (hσ : DifferentiableAt ℂ σ x) (hfac : ∀ᶠ y in 𝓝 x, σ y ∈ factoringTuples ι) (u v : E) :
    twistedSurfaceForm stabilise (σ x) (fderiv ℂ σ x u) (fderiv ℂ σ x v) = 0 := by
  classical
  let κ : FreeGroup (Fin g ⊕ Fin g) →* FreeGroup β :=
    e.toMonoidHom.comp (ι.comp (PresentedGroup.mk _))
  have hκ : Function.Surjective κ :=
    e.surjective.comp (hι.comp (PresentedGroup.mk_surjective _))
  -- the values of the representations at a group element, through a fixed word for it
  let ev : List ((Fin g ⊕ Fin g) × Bool) → E → Matrix (Fin 2) (Fin 2) ℂ := fun L y =>
    (L.map fun a => bif a.2 then matrixAt (σ y) a.1 else (matrixAt (σ y) a.1).adjugate).prod
  let G : FreeGroup β → E → Matrix (Fin 2) (Fin 2) ℂ := fun γ =>
    ev (Function.surjInv hκ γ).toWord
  have hev : ∀ y, σ y ∈ factoringTuples ι → ∃ R : FreeGroup β →* SL(2, ℂ),
      ∀ L, ev L y = (R (κ (FreeGroup.mk L))).1 := by
    rintro y ⟨-, ρ, hρ⟩
    refine ⟨ρ.comp e.symm.toMonoidHom, fun L => ?_⟩
    have hr : (ρ.comp e.symm.toMonoidHom).comp κ =
        FreeGroup.lift fun s => ρ (ι (PresentedGroup.of s)) :=
      FreeGroup.ext_hom _ _ fun s => by simp [κ, PresentedGroup.of]
    rw [show (ρ.comp e.symm.toMonoidHom) (κ (FreeGroup.mk L)) =
      ((ρ.comp e.symm.toMonoidHom).comp κ) (FreeGroup.mk L) from rfl, hr]
    let c : SL(2, ℂ) →* Matrix (Fin 2) (Fin 2) ℂ :=
      { toFun := fun z => z.1, map_one' := rfl, map_mul' := fun _ _ => rfl }
    show _ = c _
    rw [FreeGroup.lift_mk, map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun a _ => ?_)
    rcases a with ⟨s, _ | _⟩ <;> simp [c, hρ]
  have hG : ∀ᶠ y in 𝓝 x, ∀ L, ev L y = G (κ (FreeGroup.mk L)) y := hfac.mono fun y hy L => by
    obtain ⟨R, hR⟩ := hev y hy
    rw [hR L, show G (κ (FreeGroup.mk L)) y =
      ev (Function.surjInv hκ (κ (FreeGroup.mk L))).toWord y from rfl, hR,
      FreeGroup.mk_toWord, Function.surjInv_eq hκ]
  obtain ⟨R, hR⟩ := hev x hfac.self_of_nhds
  have hGx : ∀ γ, G γ x = (R γ).1 := fun γ => by
    rw [show G γ x = ev (Function.surjInv hκ γ).toWord x from rfl, hR, FreeGroup.mk_toWord,
      Function.surjInv_eq hκ]
  have hGmul : ∀ γ δ, ∀ᶠ y in 𝓝 x, G (γ * δ) y = G γ y * G δ y := fun γ δ =>
    hfac.mono fun y hy => by
      obtain ⟨S, hS⟩ := hev y hy
      have hval : ∀ η, G η y = (S η).1 := fun η => by
        rw [show G η y = ev (Function.surjInv hκ η).toWord y from rfl, hS, FreeGroup.mk_toWord,
          Function.surjInv_eq hκ]
      rw [hval, hval, hval, map_mul, SpecialLinearGroup.coe_mul]
  have hevd : ∀ L, DifferentiableAt ℂ (ev L) x := fun L => by
    have h : AnalyticAt ℂ (fun z : SurfaceTuple g => fun i j => ((L.map fun a =>
        bif a.2 then matrixAt z a.1 else (matrixAt z a.1).adjugate).prod) i j) (σ x) :=
      AnalyticAt.pi fun i => AnalyticAt.pi fun j => analyticAt_list_prod L
        (fun a z => bif a.2 then matrixAt z a.1 else (matrixAt z a.1).adjugate)
        (fun a _ i j => by
          rcases a with ⟨s, _ | _⟩
          · exact analyticAt_adjugate (fun i j => analyticAt_matrixAt s i j _) i j
          · exact analyticAt_matrixAt s i j _) i j
    exact (arrayToMatrix.differentiableAt.comp x
      (h.differentiableAt.comp x hσ) :)
  let cw : E → FreeGroup β → Matrix (Fin 2) (Fin 2) ℂ := fun c γ =>
    fderiv ℂ (G γ) x c * (G γ x).adjugate
  have hcoc : ∀ c γ δ, cw c (γ * δ) = cw c γ + (R γ).1 * cw c δ * (R γ)⁻¹.1 := by
    intro c γ δ
    have h := logDeriv'_mul (f := G γ) (f' := G δ) (hevd _) (hevd _) (hGmul γ δ)
      (by rw [hGx]; exact (R δ).2) c
    simpa only [cw, hGx, SpecialLinearGroup.coe_inv] using h
  -- the derivatives of the prefixes
  have hlen : (surfaceWord g).length = 4 * g := by
    simp [surfaceWord, List.length_flatten, List.map_ofFn, Function.comp_def]
    ring
  have hpre : ∀ j ≤ 4 * g, ∀ c, prefixDeriv j (σ x) (fderiv ℂ σ x c) =
      cw c (κ (FreeGroup.mk ((surfaceWord g).take j))) := by
    intro j hj c
    have heq : prefixMatrix σ j =ᶠ[𝓝 x] G (κ (FreeGroup.mk ((surfaceWord g).take j))) := by
      refine hG.mono fun y hy => ?_
      rw [← hy]
      show ((stabilisedLetters (σ y)).take j).prod = _
      rw [stabilisedLetters, List.take_append_of_le_length (by
        simp [surfaceLetters, commutatorLetters, List.length_flatten, List.map_ofFn,
          Function.comp_def]
        omega)]
      simp only [ev, List.map_take]
      simp [surfaceLetters, commutatorLetters, surfaceWord, List.map_flatten, List.map_ofFn,
        Function.comp_def]
    rw [prefixDeriv_fderiv hσ hfac.self_of_nhds.1.2]
    exact logDeriv'_congr heq c
  have hC : ∀ᶠ y in 𝓝 x, commutatorProduct (σ y) = 1 := hfac.mono fun y hy => by
    obtain ⟨S, hS⟩ := hev y hy
    have h1 : κ (FreeGroup.mk (surfaceWord g)) = 1 := by
      rw [mk_surfaceWord]
      simp only [κ, MonoidHom.comp_apply, PresentedGroup.one_of_mem (mem_singleton _), map_one]
    rw [show commutatorProduct (σ y) = ev (surfaceWord g) y by
      simp [ev, commutatorProduct, surfaceLetters, commutatorLetters, surfaceWord,
        List.map_flatten, List.map_ofFn, Function.comp_def], hS, h1, map_one]
    rfl
  have htail : ∀ j, 4 * g ≤ j → ∀ c, prefixDeriv j (σ x) (fderiv ℂ σ x c) = 0 := by
    intro j hj c
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    have heq : prefixMatrix σ (4 * g + k) =ᶠ[𝓝 x] fun _ =>
        ((commutatorLetters (sliceFst 1) (sliceSnd 1)).take k).prod := by
      refine hC.mono fun y hy => ?_
      show ((stabilisedLetters (σ y)).take (4 * g + k)).prod = _
      have hl : (surfaceLetters (σ y)).length = 4 * g := by
        simp [surfaceLetters, commutatorLetters, List.length_flatten, List.map_ofFn,
          Function.comp_def]
        ring
      rw [stabilisedLetters, ← hl, List.take_length_add_append, List.prod_append,
        show (surfaceLetters (σ y)).prod = 1 from hy, one_mul, hy]
    rw [prefixDeriv_fderiv hσ hfac.self_of_nhds.1.2]
    exact logDeriv'_eq_zero_of_eventuallyEq heq c
  rw [twistedSurfaceForm_eq_sum_edgeForm hfac.self_of_nhds.1.2,
    show 4 * (g + 1) = 4 * g + 4 by ring,
    Finset.sum_range_add, Finset.sum_eq_zero (s := Finset.range 4) fun j _ => by
      simp [htail _ (Nat.le_add_right _ j), htail _ (Nat.le_add_right _ (j + 1)), add_assoc,
        edgeForm], add_zero]
  have hsum : ∑ j ∈ Finset.range (4 * g), edgeForm matrixTrace
      (prefixDeriv j (σ x) (fderiv ℂ σ x u)) (prefixDeriv j (σ x) (fderiv ℂ σ x v))
      (prefixDeriv (j + 1) (σ x) (fderiv ℂ σ x u))
      (prefixDeriv (j + 1) (σ x) (fderiv ℂ σ x v)) =
      wordSum (fun s => κ (.of s)) (traceCup R (cw u) (cw v)) 1 (surfaceWord g) -
        wordSum (fun s => κ (.of s)) (traceCup R (cw v) (cw u)) 1 (surfaceWord g) := by
    rw [← sum_edgeForm_eq_wordSum_sub (hcoc u) (hcoc v), hlen]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    simp only [hpre j hj'.le, hpre (j + 1) hj', one_mul,
      show FreeGroup.lift (fun s => κ (.of s)) = κ from FreeGroup.ext_hom _ _ fun s => by simp]
  have hmem : FreeGroup.mk (surfaceWord g) ∈ commutator (FreeGroup (Fin g ⊕ Fin g)) :=
    mk_surfaceWord g ▸ surfaceRelator_mem_commutator g
  have hone : FreeGroup.lift (fun s => κ (.of s)) (FreeGroup.mk (surfaceWord g)) = 1 := by
    rw [show FreeGroup.lift (fun s => κ (.of s)) = κ from FreeGroup.ext_hom _ _ fun s => by simp,
      mk_surfaceWord]
    simp only [κ, MonoidHom.comp_apply, PresentedGroup.one_of_mem (mem_singleton _), map_one]
  rw [hsum, wordSum_traceCup_eq_zero _ (hcoc u) (hcoc v) hmem hone,
    wordSum_traceCup_eq_zero _ (hcoc v) (hcoc u) hmem hone, sub_zero, mul_zero]

end Isotropy

end FarTopology.SkeinFloer
