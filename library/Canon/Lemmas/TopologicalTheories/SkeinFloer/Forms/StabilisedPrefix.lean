/-
The prefixes of the relator of the stabilised surface at the representative of a class.
-/
import Canon.TopologicalTheories.SkeinFloer.TwistedSurface
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Forms.TwistedSlice
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Topology.Instances.Matrix

/-!
# The prefixes of the relator at the representative of a class

The form of the chart is the form of the twisted representations pulled back along the
representative.  By the chain rule it is half the antisymmetrised sum over the logarithmic
derivatives of the prefixes of the relator as functions on the chart.

## Main results

* `FarTopology.SkeinFloer.surfaceLetters_stabilise`: the letters at the representative.
* `FarTopology.SkeinFloer.stabilise_mem_twistedRepresentations`: completions are twisted.
* `FarTopology.SkeinFloer.twistedSurfaceForm_apply_eq`: the form by the prefixes.
-/

open Matrix
open scoped Topology

noncomputable section

namespace FarTopology.SkeinFloer

variable {g : ℕ}

/-- The letters of the relator of `Σ # T²` at the representative of the class of a tuple. -/
def stabilisedLetters (x : SurfaceTuple g) : List (Matrix (Fin 2) (Fin 2) ℂ) :=
  surfaceLetters x ++
    commutatorLetters (sliceFst (commutatorProduct x)) (sliceSnd (commutatorProduct x))

/-- The product of the first `i` letters, as an array of numbers. -/
def prefixArray (i : ℕ) (x : SurfaceTuple g) : Fin 2 → Fin 2 → ℂ :=
  ((stabilisedLetters x).take i).prod

/-- The right logarithmic derivative of the product of the first `i` letters. -/
def prefixDeriv (i : ℕ) (x : SurfaceTuple g) :
    SurfaceTuple g →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.mulRight ℂ (Matrix.of (prefixArray i x)).adjugate ∘ₗ
    (Matrix.ofLinearEquiv ℂ).toLinearMap ∘ₗ (fderiv ℂ (prefixArray i) x).toLinearMap

/-- The letters at the representative are those of the stabilised relator. -/
theorem surfaceLetters_stabilise (x : SurfaceTuple g) :
    surfaceLetters (stabilise x) = stabilisedLetters x := by
  rw [surfaceLetters, List.ofFn_succ', List.concat_eq_append, List.flatten_append,
    stabilisedLetters, surfaceLetters]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  refine congrArg₂ (· ++ ·) (congrArg List.flatten (congrArg List.ofFn (funext fun i => ?_))) ?_
  · simp only [matrixAt, stabilise, Sum.elim_inl, Sum.elim_inr, Fin.snoc_castSucc]
  · simp only [matrixAt, stabilise, Sum.elim_inl, Sum.elim_inr, Fin.snoc_last,
      Equiv.apply_symm_apply]

/-- The product of commutators of matrices of determinant one has determinant one. -/
theorem det_commutatorProduct_of_det {x : SurfaceTuple g} (hd : ∀ s, (matrixAt x s).det = 1) :
    (commutatorProduct x).det = 1 := by
  rw [commutatorProduct, ← Matrix.coe_detMonoidHom, map_list_prod]
  refine List.prod_eq_one fun d h => ?_
  simp only [surfaceLetters, List.map_flatten, List.mem_flatten, List.mem_map,
    List.mem_ofFn] at h
  obtain ⟨l, ⟨-, ⟨i, rfl⟩, rfl⟩, h⟩ := h
  simp [commutatorLetters, det_adjugate, hd] at h
  exact h

/-- Over the domain of the slice the completion of a tuple in `SL₂(ℂ)` is twisted. -/
theorem stabilise_mem_twistedRepresentations {x : SurfaceTuple g}
    (hd : ∀ s, (matrixAt x s).det = 1) (hC : commutatorProduct x ∈ sliceDomain) :
    stabilise x ∈ twistedRepresentations (g + 1) := by
  refine ⟨?_, ?_⟩
  · rintro (i | i)
    · induction i using Fin.lastCases with
      | last =>
        simp only [matrixAt, stabilise, Sum.elim_inl, Fin.snoc_last, Equiv.apply_symm_apply]
        exact det_sliceFst hC
      | cast k =>
        simp only [matrixAt, stabilise, Sum.elim_inl, Fin.snoc_castSucc]
        exact hd (Sum.inl k)
    · induction i using Fin.lastCases with
      | last =>
        simp only [matrixAt, stabilise, Sum.elim_inr, Fin.snoc_last, Equiv.apply_symm_apply]
        exact det_sliceSnd hC
      | cast k =>
        simp only [matrixAt, stabilise, Sum.elim_inr, Fin.snoc_castSucc]
        exact hd (Sum.inr k)
  · rw [commutatorProduct, surfaceLetters_stabilise, stabilisedLetters, List.prod_append,
      prod_commutatorLetters_slice (det_commutatorProduct_of_det hd) hC, torusTarget,
      ← commutatorProduct, mul_neg, mul_adjugate, det_commutatorProduct_of_det hd, one_smul]

/-- The prefixes of the relator are polynomial maps. -/
theorem differentiable_relatorPrefix (i : ℕ) : Differentiable ℂ (relatorPrefix (g := g) i) := by
  have key : ∀ (l : List (SurfaceTuple g → Matrix (Fin 2) (Fin 2) ℂ)),
      (∀ f ∈ l, ∀ a b, Differentiable ℂ fun x => f x a b) →
      ∀ a b, Differentiable ℂ fun x => (l.map fun f => f x).prod a b := by
    intro l hl
    induction l with
    | nil => intro a b; simp [differentiable_const]
    | cons f l ih =>
      intro a b
      simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
      exact Differentiable.fun_sum fun k _ => (hl f (by simp) a k).fun_mul
        (ih (fun h hh => hl h (by simp [hh])) k b)
  let L : List (SurfaceTuple g → Matrix (Fin 2) (Fin 2) ℂ) := (List.ofFn fun k =>
    [fun x => matrixAt x (Sum.inl k), fun x => matrixAt x (Sum.inr k),
      fun x => (matrixAt x (Sum.inl k)).adjugate,
      fun x => (matrixAt x (Sum.inr k)).adjugate]).flatten
  have hL : ∀ x, surfaceLetters x = L.map fun f => f x := fun x => by
    simp [L, surfaceLetters, commutatorLetters, List.map_flatten, List.map_ofFn,
      Function.comp_def]
  refine differentiable_pi.2 fun a => differentiable_pi.2 fun b => ?_
  simp only [relatorPrefix, hL, ← List.map_take]
  refine key _ (fun f hf => ?_) a b
  have hf := List.mem_of_mem_take hf
  simp only [L, List.mem_flatten, List.mem_ofFn] at hf
  obtain ⟨-, ⟨k, rfl⟩, hf⟩ := hf
  have hent : ∀ (s : Fin g ⊕ Fin g) (c d : Fin 2),
      Differentiable ℂ fun x : SurfaceTuple g => matrixAt x s c d := by
    intro s c d
    simp only [matrixAt, Matrix.of_apply]
    fun_prop
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> intro c d <;>
    first
      | exact hent _ _ _
      | (fin_cases c <;> fin_cases d <;> simp [adjugate_fin_two] <;> exact hent _ _ _)

/-- The representative is differentiable where the slice is defined. -/
theorem differentiableAt_stabilise {x : SurfaceTuple g}
    (hx : commutatorProduct x ∈ sliceDomain) : DifferentiableAt ℂ stabilise x := by
  have hC : ∀ a b, Differentiable ℂ fun y : SurfaceTuple g => commutatorProduct y a b := by
    intro a b
    have h : (fun y : SurfaceTuple g => commutatorProduct y a b) =
        fun y => relatorPrefix (surfaceLetters y).length y a b := by
      funext y
      simp [relatorPrefix, commutatorProduct]
    have hlen : ∀ y : SurfaceTuple g, (surfaceLetters y).length = 4 * g := fun y => by
      simp [surfaceLetters, commutatorLetters, List.length_flatten, List.map_ofFn,
        Function.comp_def]
      ring
    rw [h]
    simp only [hlen]
    exact differentiable_pi.1 (differentiable_pi.1 (differentiable_relatorPrefix _) a) b
  have hsl := fun a b => analyticAt_slice (E := Fin 2 → Fin 2 → ℂ)
    (f := fun M => Matrix.of M) (x := Matrix.of.symm (commutatorProduct x))
    (fun i j => by
      exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) j).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => Fin 2 → ℂ) i)).analyticAt _)
    (by simpa using hx) a b
  have hc : DifferentiableAt ℂ (fun y : SurfaceTuple g => Matrix.of.symm (commutatorProduct y))
      x :=
    differentiableAt_pi.2 fun a => differentiableAt_pi.2 fun b => (hC a b).differentiableAt
  refine differentiableAt_pi.2 fun s => differentiableAt_pi.2 fun a =>
    differentiableAt_pi.2 fun b => ?_
  have hent : ∀ t : Fin g ⊕ Fin g, DifferentiableAt ℂ (fun y : SurfaceTuple g => y t a b) x :=
    fun t => by fun_prop
  rcases s with i | i <;> induction i using Fin.lastCases with
  | last =>
    simp only [stabilise, Sum.elim_inl, Sum.elim_inr, Fin.snoc_last]
    first
      | exact ((hsl a b).1.differentiableAt.comp x hc :)
      | exact ((hsl a b).2.differentiableAt.comp x hc :)
  | cast k =>
    simp only [stabilise, Sum.elim_inl, Sum.elim_inr, Fin.snoc_castSucc]
    exact hent _

/-- The domain of the slice is a neighbourhood of each of its points. -/
theorem sliceDomain_mem_nhds {C : Matrix (Fin 2) (Fin 2) ℂ} (hC : C ∈ sliceDomain) :
    sliceDomain ∈ 𝓝 C := by
  have hD : Continuous fun C : Matrix (Fin 2) (Fin 2) ℂ => torusTarget C :=
    continuous_id.matrix_adjugate.neg
  have htr : ContinuousAt (fun C : Matrix (Fin 2) (Fin 2) ℂ => 2 - (torusTarget C).trace) C :=
    (continuous_const.sub hD.matrix_trace).continuousAt
  have hr : ContinuousAt sliceSlope C :=
    ((hD.matrix_elem 1 0).sub (hD.matrix_elem 0 1)).continuousAt.div htr hC.1
  have hs : ContinuousAt (fun C => 1 + sliceSlope C ^ 2) C := continuousAt_const.add (hr.pow 2)
  have hc : ContinuousAt sliceFactor C := hs.cpow continuousAt_const (Or.inl hC.2.1)
  have hB : ContinuousAt sliceSnd C :=
    hc.smul ((hr.smul continuousAt_const).add continuousAt_const)
  have hM : ContinuousAt sliceIntertwiner C :=
    (((hD.continuousAt.mul hB).sub ((hc.mul hr).smul continuousAt_const)).mul
      continuousAt_const).add (continuousAt_const.mul (hc.smul continuousAt_const))
  exact Filter.inter_mem (htr.eventually_ne hC.1) (Filter.inter_mem
    ((Complex.continuous_re.continuousAt.comp hs).preimage_mem_nhds (Ioi_mem_nhds hC.2.1))
    ((Complex.continuous_re.continuousAt.comp
      ((continuous_id.matrix_det).continuousAt.comp hM)).preimage_mem_nhds (Ioi_mem_nhds hC.2.2)))

/-- The cocycle of the pushed vector at the representative is the logarithmic derivative of the
prefix on the chart. -/
theorem relatorCocycle_stabilise {x : SurfaceTuple g} (hx : commutatorProduct x ∈ sliceDomain)
    (i : ℕ) (v : SurfaceTuple g) :
    relatorCocycle i (stabilise x) (fderiv ℂ stabilise x v) = prefixDeriv i x v := by
  have e : prefixArray (g := g) i = relatorPrefix i ∘ stabilise := by
    funext y
    simp only [prefixArray, relatorPrefix, Function.comp_apply, surfaceLetters_stabilise]
    rfl
  simp only [relatorCocycle, prefixDeriv, LinearMap.comp_apply, e,
    fderiv_comp x (differentiable_relatorPrefix i _) (differentiableAt_stabilise hx)]
  rfl

/-- The form of the chart by the prefixes of the relator. -/
theorem twistedSurfaceForm_apply_eq {x : SurfaceTuple g}
    (hx : commutatorProduct x ∈ sliceDomain) (v w : SurfaceTuple g) :
    twistedSurfaceForm stabilise x v w = (1 / 2 : ℂ) * ∑ j ∈ Finset.range (4 * (g + 1)),
      ((prefixDeriv j x v * prefixDeriv (j + 1) x w).trace -
        (prefixDeriv j x w * prefixDeriv (j + 1) x v).trace) := by
  simp only [twistedSurfaceForm, twistedCharacterForm, LinearMap.compl₁₂_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sub_apply, smul_eq_mul,
    LinearMap.BilinForm.flip_apply, prefixPairing, LinearMap.compr₂_apply, LinearMap.mul_apply',
    Matrix.traceLinearMap_apply, ContinuousLinearMap.coe_coe, relatorCocycle_stabilise hx]

end FarTopology.SkeinFloer

end
