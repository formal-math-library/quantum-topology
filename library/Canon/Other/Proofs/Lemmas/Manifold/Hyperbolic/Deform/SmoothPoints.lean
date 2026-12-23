import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.ChartMap
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.EndModel
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.HermitianMean
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Smooth families of points of hyperbolic space

A family of points is continuously differentiable when its Euclidean coordinates are. This is
the same as continuous differentiability of the entries of the forms, and it is kept by means, by
matrices with differentiable entries, by isometries and by the models of deformed ends.

## Main results

* `Canon.UpperHalfSpace3.contDiffOn_iff_toHermitian`
* `Canon.UpperHalfSpace3.contDiffOn_ofHermitian`
* `Canon.DeformedEnd.contDiffOn_endModel`
-/

noncomputable section

open Set Topology
open scoped MatrixGroups ComplexConjugate Matrix ContDiff ComplexOrder

namespace Canon

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {O : Set X} {n : ℕ∞ω}

namespace UpperHalfSpace3

/-- The coordinates are differentiable exactly when base and height are. -/
theorem contDiffOn_iff_base_height {f : X → UpperHalfSpace3} :
    ContDiffOn ℝ n (fun x => (f x).toEuclidean) O ↔
      ContDiffOn ℝ n (fun x => (f x).base) O ∧ ContDiffOn ℝ n (fun x => (f x).height) O := by
  rw [contDiffOn_euclidean]
  refine ⟨fun h => ⟨?_, h 2⟩, fun h i => ?_⟩
  · exact (Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn ((h 0).prodMk (h 1)))
  · fin_cases i
    exacts [Complex.reCLM.contDiff.comp_contDiffOn h.1, Complex.imCLM.contDiff.comp_contDiffOn h.1,
      h.2]

/-- The coordinates are differentiable exactly when the entries of the forms are. -/
theorem contDiffOn_iff_toHermitian {f : X → UpperHalfSpace3} :
    ContDiffOn ℝ n (fun x => (f x).toEuclidean) O ↔
      ∀ i j, ContDiffOn ℝ n (fun x => (f x).toHermitian i j) O := by
  have hpos : ∀ x ∈ O, ((f x).height : ℂ) ≠ 0 := fun x _ => by
    exact_mod_cast (f x).height_pos.ne'
  rw [contDiffOn_iff_base_height]
  refine ⟨fun ⟨hb, ht⟩ i j => ?_, fun h => ?_⟩
  · have ht' : ContDiffOn ℝ n (fun x => ((f x).height : ℂ)) O :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn ht
    have hc : ContDiffOn ℝ n (fun x => conj (f x).base) O :=
      Complex.conjCLE.contDiff.comp_contDiffOn hb
    have hi : ContDiffOn ℝ n (fun x => ((f x).height : ℂ)⁻¹) O := ht'.inv hpos
    fin_cases i <;> fin_cases j <;> simp only [toHermitian] <;> simp
    exacts [hi.mul ((hb.mul hc).add (ht'.pow 2)), hi.mul hb, hi.mul hc, hi]
  · have h1 : ∀ x, ((f x).toHermitian 1 1).re = (f x).height⁻¹ := fun x => by
      rw [(f x).toHermitian_apply_one_one.1, ← Complex.ofReal_inv, Complex.ofReal_re]
    refine ⟨((h 0 1).mul ((h 1 1).inv fun x hx => ?_)).congr fun x hx => ?_, ?_⟩
    · rw [(f x).toHermitian_apply_one_one.1]
      exact inv_ne_zero (hpos x hx)
    · show _ = _ * ((f x).toHermitian 1 1)⁻¹
      rw [(f x).toHermitian_apply_one_one.1, (f x).toHermitian_apply_one_one.2.1, inv_inv,
        div_mul_cancel₀ _ (hpos x hx)]
    · refine ((Complex.reCLM.contDiff.comp_contDiffOn (h 1 1)).inv fun x _ => ?_).congr
        fun x _ => ?_
      · show ((f x).toHermitian 1 1).re ≠ 0
        rw [h1]
        exact (inv_pos.2 (f x).height_pos).ne'
      · show _ = (((f x).toHermitian 1 1).re)⁻¹
        rw [h1, inv_inv]

/-- The points of positive definite forms with differentiable entries are differentiable. -/
theorem contDiffOn_ofHermitian {M : X → Matrix (Fin 2) (Fin 2) ℂ}
    (hM : ∀ i j, ContDiffOn ℝ n (fun x => M x i j) O) (hpos : ∀ x ∈ O, (M x).PosDef) :
    ContDiffOn ℝ n (fun x => (ofHermitian (M x)).toEuclidean) O := by
  rw [contDiffOn_iff_toHermitian]
  intro i j
  have hdet : ContDiffOn ℝ n (fun x => (M x).det.re) O := by
    simp only [Matrix.det_fin_two]
    exact Complex.reCLM.contDiff.comp_contDiffOn
      (((hM 0 0).mul (hM 1 1)).sub ((hM 0 1).mul (hM 1 0)))
  refine (((hdet.sqrt fun x hx => (re_pos_of_posDef (hpos x hx)).2.2.2.1.ne').inv
    fun x hx => (Real.sqrt_pos.2 (re_pos_of_posDef (hpos x hx)).2.2.2.1).ne').smul (hM i j)).congr
    fun x hx => ?_
  rw [toHermitian_ofHermitian (hpos x hx)]
  rfl

/-- A matrix with differentiable entries moves a differentiable family differentiably. -/
theorem contDiffOn_smul_of_entries {A : X → SL(2, ℂ)} {f : X → UpperHalfSpace3}
    (hA : ∀ i j, ContDiffOn ℝ n (fun x => A x i j) O)
    (hf : ContDiffOn ℝ n (fun x => (f x).toEuclidean) O) :
    ContDiffOn ℝ n (fun x => (A x • f x).toEuclidean) O := by
  rw [contDiffOn_iff_toHermitian] at hf ⊢
  intro i j
  simp only [toHermitian_smul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  have hc : ∀ a b, ContDiffOn ℝ n (fun x => star (A x a b)) O := fun a b =>
    Complex.conjCLE.contDiff.comp_contDiffOn (hA a b)
  exact ((((hA i 0).mul (hf 0 0)).add ((hA i 1).mul (hf 1 0))).mul (hc j 0)).add
    ((((hA i 0).mul (hf 0 1)).add ((hA i 1).mul (hf 1 1))).mul (hc j 1))

/-- An isometry moves a differentiable family differentiably. -/
theorem contDiffOn_isometry (e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) {f : X → UpperHalfSpace3}
    (hf : ContDiffOn ℝ 1 (fun x => (f x).toEuclidean) O) :
    ContDiffOn ℝ 1 (fun x => (e (f x)).toEuclidean) O :=
  (((EquivariantForm.contDiffOn_chartMap e).of_le (by norm_num)).comp hf
    fun x _ => (f x).height_pos).congr fun x _ =>
      (EquivariantForm.chartMap_toEuclidean e (f x)).symm

/-- The point with given coordinates depends differentiably on them. -/
theorem contDiffOn_chart_symm :
    ContDiffOn ℝ n (fun v : EuclideanSpace ℝ (Fin 3) => (euclideanChart.symm v).toEuclidean)
      {v | 0 < v 2} :=
  contDiffOn_id.congr fun v hv =>
    euclideanChart.right_inv (by simpa [euclideanChart, range_toEuclidean] using hv)

end UpperHalfSpace3

namespace DeformedEnd

open UpperHalfSpace3 LatticeCusp

/-- The model of a deformed end depends differentiably on its parameters and on the point. -/
theorem contDiffOn_endModel (τ₀ : ℂ) {T c : X → ℂ} {f : X → UpperHalfSpace3}
    (hT : ContDiffOn ℝ 1 T O) (hc : ContDiffOn ℝ 1 c O)
    (hf : ContDiffOn ℝ 1 (fun x => (f x).toEuclidean) O) :
    ContDiffOn ℝ 1 (fun x => (endModel τ₀ (T x) (c x) (f x)).toEuclidean) O := by
  rw [contDiffOn_iff_base_height] at hf ⊢
  have hre : ContDiffOn ℝ 1 (fun x => ((f x).base.re : ℂ)) O :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (Complex.reCLM.contDiff.comp_contDiffOn hf.1)
  have him : ContDiffOn ℝ 1 (fun x => (((f x).base.im / τ₀.im : ℝ) : ℂ)) O :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((Complex.imCLM.contDiff.comp_contDiffOn hf.1).div_const _)
  have hz : ContDiffOn ℝ 1 (fun x => shearBase τ₀ (T x) (f x).base) O :=
    hre.add (him.mul (hT.sub contDiffOn_const))
  have hd : Differentiable ℂ expSlope := differentiableOn_univ.1
    ((Complex.differentiableOn_dslope Filter.univ_mem).2
      Complex.differentiable_exp.differentiableOn)
  have hexp : ContDiff ℝ 1 expSlope := (hd.contDiff (n := 1)).restrict_scalars ℝ
  exact ⟨hz.mul (hexp.comp_contDiffOn (hc.mul hz)),
    (Complex.reCLM.contDiff.comp_contDiffOn (hc.mul hz)).exp.mul hf.2⟩

end DeformedEnd

end Canon

end
