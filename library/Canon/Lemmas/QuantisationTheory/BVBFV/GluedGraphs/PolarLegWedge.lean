/-
The product of a leg at the seam and a further form on the vectors of a seam frame.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Faces.WedgeList
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.CrossForm
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.WedgeList
import Canon.Lemmas.Manifold.WedgeAlgebra.SecondFactor
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.BoundaryPolar
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.Contraction

/-!
# A leg times a form on a seam frame

For vectors `v` whose images under `pr` are horizontal the product vanishes if the leg does on
horizontal vectors, and is the leg on the seam frame times the other form if the leg reads only
differences.

## Main definitions

* `QuantisationTheory.BVBFV.legWedge`: the value of the product.

## Main results

* `QuantisationTheory.BVBFV.legWedge_eq_zero`, `legWedge_eq_mul`: its values on horizontal vectors.

This file contains lemmas and auxiliary definitions only.
-/

open Module Set Filter Function
open QuantisationTheory.BVBFV.CrossPropagator
open scoped ContDiff
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n q : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A leg on `pr` of a vector and a seam vector times a form, on the vectors `v` followed by the
standard seam frame. -/
def legWedge (pr : E →L[ℝ] PointVector n) (v : Fin q → E)
    (a : (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ)
    (b : (E × SeamVector n) [⋀^Fin q]→L[ℝ] ℝ) : ℝ :=
  wedgeValue [(⟨n, a.compContinuousLinearMap
      (pr.prodMap (ContinuousLinearMap.id ℝ (SeamVector n)))⟩ : HomForm (E × SeamVector n)), ⟨q, b⟩]
    (pairFrame v fun i : Fin n => EuclideanSpace.single i (1 : ℝ))

variable (pr : E →L[ℝ] PointVector n) (v : Fin q → E)

/-- It is homogeneous in the leg. -/
theorem legWedge_smul (c : ℝ) (a : (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ)
    (b : (E × SeamVector n) [⋀^Fin q]→L[ℝ] ℝ) :
    legWedge pr v (c • a) b = c * legWedge pr v a b := by
  refine Eq.trans ?_ (wedgeValue_smul [] [(⟨q, b⟩ : HomForm (E × SeamVector n))] c
    (a.compContinuousLinearMap (pr.prodMap (ContinuousLinearMap.id ℝ (SeamVector n))))
    (pairFrame v fun i : Fin n => EuclideanSpace.single i (1 : ℝ)))
  rfl

/-- It is as smooth as its factors. -/
theorem contDiffOn_legWedge {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {s : Set Y}
    {a : Y → (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ}
    {b : Y → (E × SeamVector n) [⋀^Fin q]→L[ℝ] ℝ} (ha : ContDiffOn ℝ ∞ a s)
    (hb : ContDiffOn ℝ ∞ b s) : ContDiffOn ℝ ∞ (fun y => legWedge pr v (a y) (b y)) s := by
  let d : Bool → ℕ := fun i => bif i then n else q
  let f : ∀ i, Y → (E × SeamVector n) [⋀^Fin (d i)]→L[ℝ] ℝ := fun i =>
    match i with
    | true => fun y => (a y).compContinuousLinearMap
        (pr.prodMap (ContinuousLinearMap.id ℝ (SeamVector n)))
    | false => b
  have hf : ∀ i ∈ [true, false], ContDiffOn ℝ ∞ (f i) s := by
    intro i _
    cases i
    · exact hb
    · exact (ContinuousAlternatingMap.compContinuousLinearMapCLM
        (pr.prodMap (ContinuousLinearMap.id ℝ (SeamVector n)))).contDiff.comp_contDiffOn ha
  refine ((ContinuousAlternatingMap.apply ℝ (E × SeamVector n) ℝ
    (pairFrame v fun i : Fin n => EuclideanSpace.single i (1 : ℝ))).contDiff.comp_contDiffOn
      (contDiffOn_wedgeForm d f (N := q + n) [true, false] hf)).congr fun y _ => ?_
  exact (wedgeForm_apply _ _).symm

/-- It is the product of the forms pulled back by a change of the seam vectors. -/
theorem legWedge_compContinuousLinearMap (a : (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ)
    (b : (E × SeamVector n) [⋀^Fin q]→L[ℝ] ℝ) (T : SeamVector n →L[ℝ] SeamVector n) :
    wedgeValue [(⟨n, a.compContinuousLinearMap
        (pr.prodMap (ContinuousLinearMap.id ℝ (SeamVector n)))⟩ : HomForm (E × SeamVector n)),
      ⟨q, b⟩] (pairFrame v fun i : Fin n => T (EuclideanSpace.single i (1 : ℝ))) =
      legWedge pr v
        (a.compContinuousLinearMap ((ContinuousLinearMap.id ℝ (PointVector n)).prodMap T))
        (b.compContinuousLinearMap ((ContinuousLinearMap.id ℝ E).prodMap T)) := by
  have h : (pairFrame v fun i : Fin n => T (EuclideanSpace.single i (1 : ℝ))) =
      ((ContinuousLinearMap.id ℝ E).prodMap T) ∘
        pairFrame v fun i : Fin n => EuclideanSpace.single i (1 : ℝ) :=
    (map_pairFrame (ContinuousLinearMap.id ℝ E) T v
      fun i : Fin n => EuclideanSpace.single i (1 : ℝ)).symm
  rw [h, ← wedgeValue_map_comp]
  rfl

variable {pr v}

/-- **It vanishes on horizontal vectors** if the leg does. -/
theorem legWedge_eq_zero (hv : ∀ i, pr (v i) 0 = 0)
    {a : (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ}
    (ha : a.compContinuousLinearMap horizontalPart = 0)
    (b : (E × SeamVector n) [⋀^Fin q]→L[ℝ] ℝ) : legWedge pr v a b = 0 := by
  set K : Submodule ℝ (E × SeamVector n) := ((EuclideanSpace.proj (0 : Fin (n + 1))).toLinearMap ∘ₗ
    pr.toLinearMap ∘ₗ LinearMap.fst ℝ E (SeamVector n)).ker
  set u := pairFrame v fun i : Fin n => EuclideanSpace.single i (1 : ℝ) with hu
  have hmem : ∀ l, u l ∈ K := fun l => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l <;> simp [hu, pairFrame, K, hv]
  have h := wedgeValue_map_comp [(⟨n, a.compContinuousLinearMap
    (pr.prodMap (ContinuousLinearMap.id ℝ (SeamVector n)))⟩ : HomForm (E × SeamVector n)), ⟨q, b⟩]
    K.subtypeL fun l => ⟨u l, hmem l⟩
  rw [legWedge, ← hu, show u = K.subtypeL ∘ fun l => ⟨u l, hmem l⟩ from rfl, ← h]
  refine wedgeValue_eq_zero_of_mem (q := n) (List.mem_cons.2 (Or.inl ?_)) _
  refine Sigma.ext rfl (heq_of_eq (ContinuousAlternatingMap.ext fun w => ?_))
  show (0 : ℝ) = a fun i => (pr (w i).1.1, (w i).1.2)
  rw [show (fun i => (pr (w i).1.1, (w i).1.2)) =
    horizontalPart ∘ fun i => (pr (w i).1.1, (w i).1.2) from funext fun i => Prod.ext
      (seamInclusion_horizontal (show pr (w i).1.1 0 = 0 from (w i).2)).symm rfl]
  exact (DFunLike.congr_fun ha _).symm

/-- **Its value on horizontal vectors** if the leg reads only differences. -/
theorem legWedge_eq_mul (hv : ∀ i, pr (v i) 0 = 0)
    {a : (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ}
    (ha : ∀ w, a w = a fun i => ((w i).1 - seamInclusion (w i).2, 0))
    (b : (E × SeamVector n) [⋀^Fin q]→L[ℝ] ℝ) :
    legWedge pr v a b = (-1) ^ (n * q) *
      ((a fun i : Fin n => ((0 : PointVector n), EuclideanSpace.single i (1 : ℝ))) *
        b fun i => (v i, horizontal (pr (v i)))) := by
  set e : Fin n → SeamVector n := fun i => EuclideanSpace.single i (1 : ℝ)
  set L := [(⟨n, a.compContinuousLinearMap
    (pr.prodMap (ContinuousLinearMap.id ℝ (SeamVector n)))⟩ : HomForm (E × SeamVector n)), ⟨q, b⟩]
  set S : Submodule ℝ (E × SeamVector n) := (LinearMap.inr ℝ E (SeamVector n)).range
  have hS : finrank ℝ S ≤ n :=
    (LinearMap.finrank_range_le _).trans_eq finrank_euclideanSpace_fin
  set J : (Fin q → ℝ) × SeamVector n →L[ℝ] E × SeamVector n :=
    ((LinearMap.toContinuousLinearMap (Fintype.linearCombination ℝ v)).comp
      (ContinuousLinearMap.fst ℝ _ _)).prod
        (ContinuousLinearMap.snd ℝ _ _ + horizontal.comp (pr.comp
          ((LinearMap.toContinuousLinearMap (Fintype.linearCombination ℝ v)).comp
            (ContinuousLinearMap.fst ℝ _ _))))
  have hJ : J ∘ Fin.append (fun i => ((Pi.single i 1 : Fin q → ℝ), (0 : SeamVector n)))
      (fun j => ((0 : Fin q → ℝ), e j)) =
        Fin.append (fun i => (v i, horizontal (pr (v i)))) fun j => ((0 : E), e j) := by
    funext l
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l <;>
      simp [J, Fintype.linearCombination_apply, Pi.single_apply]
  have hcongr : legWedge pr v a b = wedgeValue L
      (J ∘ Fin.append (fun i => ((Pi.single i 1 : Fin q → ℝ), (0 : SeamVector n)))
        fun j => ((0 : Fin q → ℝ), e j)) := by
    rw [hJ, legWedge, ← wedgeForm_apply, ← wedgeForm_apply]
    exact apply_append_congr _ S hS (fun j => ⟨e j, rfl⟩)
      fun i => ⟨-horizontal (pr (v i)), by simp⟩
  set c : (SeamVector n) [⋀^Fin n]→L[ℝ] ℝ :=
    a.compContinuousLinearMap (ContinuousLinearMap.inr ℝ (PointVector n) (SeamVector n))
  have hfst : (a.compContinuousLinearMap (pr.prodMap (ContinuousLinearMap.id ℝ (SeamVector n)))
      ).compContinuousLinearMap J =
        c.compContinuousLinearMap (ContinuousLinearMap.snd ℝ (Fin q → ℝ) (SeamVector n)) := by
    refine ContinuousAlternatingMap.ext fun w => ?_
    simp only [c, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    rw [ha, ha (_ ∘ _)]
    refine congrArg a (funext fun i => Prod.ext ?_ rfl)
    have h0 : pr (Fintype.linearCombination ℝ v (w i).1) 0 = 0 := by
      simp [Fintype.linearCombination_apply, hv]
    simp only [J, comp_apply, ContinuousLinearMap.coe_prodMap', Prod.map_fst, Prod.map_snd,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', LinearMap.coe_toContinuousLinearMap',
      ContinuousLinearMap.inr_apply, ContinuousLinearMap.id_apply, map_add,
      seamInclusion_horizontal h0]
    abel
  rw [hcongr, ← wedgeValue_map_comp, List.map_cons, List.map_cons, List.map_nil, HomForm.comp,
    HomForm.comp, hfst, wedgeValue_swap, wedgeValue_pair _ _ rfl]
  refine congrArg _ ((Manifold.WedgeAlgebra.wedgeAt_snd _ c (fun i => Pi.single i 1) e).trans ?_)
  rw [mul_comm]
  refine congrArg₂ (· * ·) rfl (congrArg b (funext fun i => ?_))
  simp [J, Fintype.linearCombination_apply, Pi.single_apply]

end QuantisationTheory.BVBFV

end
