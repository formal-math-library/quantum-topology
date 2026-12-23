import Canon.Other.Proofs.Lemmas.Analysis.MonotoneExtension
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Realises

/-!
# The product chart of an upright leaf

The three maps of the product chart of an upright leaf may be taken to be diffeomorphisms of the
line, so that the chart has a smooth inverse on all of space.

## Main results

* `Canon.Clasper.IsUpright.exists_bijective`
-/

noncomputable section

open Set Module
open scoped Manifold ContDiff

namespace Canon.Clasper

open UnknotTube (V)

/-- An interval of each coordinate of the work box. -/
def workBoxBound (i : Fin 3) : ℝ × ℝ := if i = 0 then (-5, 7) else (-4, 4)

theorem mem_workBox {p : V} :
    p ∈ workBox ↔ ∀ i, p i ∈ Icc (workBoxBound i).1 (workBoxBound i).2 := by
  simp [workBox, workBoxBound, Fin.forall_fin_succ, abs_le]

theorem contDiff_productMap {f : Fin 3 → ℝ → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (productMap f) :=
  contDiff_euclidean.2 fun i => by
    fin_cases i <;>
      (simp [productMap]; exact (hf _).comp (UnknotTube.contDiff_coord _))

/-- A product of maps with left inverses has the product of these as left inverse. -/
theorem productMap_productMap {f g : Fin 3 → ℝ → ℝ} {p : V} (h : ∀ i, g i (f i (p i)) = p i) :
    productMap g (productMap f p) = p := by
  ext i
  fin_cases i <;> simpa [productMap] using h _

variable {T : GraphClasper (standardOrientation 3)} {v : Fin T.numConstituents}
  {f : Fin 3 → ℝ → ℝ} {C : Set ℂ}

/-- Inside the work box the maps of the product chart have positive derivative. -/
theorem IsUpright.deriv_pos (h : IsUpright T v f C) (i : Fin 3) {a : ℝ}
    (ha : a ∈ Ioo (workBoxBound i).1 (workBoxBound i).2) : 0 < deriv (f i) a := by
  refine ((h.strictMono i).monotone.deriv_nonneg).lt_of_ne fun h0 => ?_
  set c := T.constituentChart v
  have hpos : IsPositiveEmbeddingOn (standardOrientation 3) univ c := by
    simpa [h.kind_eq, Constituent.domain] using T.constituentChart_isPositiveEmbeddingOn v
  set p : V := EuclideanSpace.single i a
  have hp : ∀ j, p j ∈ Ioo (workBoxBound j).1 (workBoxBound j).2 := fun j => by
    by_cases hj : j = i
    · subst hj; simpa [p] using ha
    · simp [p, hj, workBoxBound]
      split <;> norm_num
  have hev : c =ᶠ[nhds p] productMap f := by
    have hopen : IsOpen {q : V | ∀ j, q j ∈ Ioo (workBoxBound j).1 (workBoxBound j).2} := by
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun j =>
        isOpen_Ioo.preimage (UnknotTube.contDiff_coord j).continuous
    filter_upwards [hopen.mem_nhds hp] with q hq
    exact h.chart_eq (mem_workBox.2 fun j => Ioo_subset_Icc_self (hq j))
  have hbij : Function.Bijective (fderiv ℝ c p) := by
    have := PreservesOrientation.bijective (E := V) (F := V)
      (hpos.preservesOrientationAt (mem_univ p))
    rwa [differential, mfderiv_eq_fderiv] at this
  have hd := (contDiff_productMap h.contDiff).differentiable (by simp) p
  have hcoord : ∀ w : V, fderiv ℝ (productMap f) p w i = deriv (f i) (p i) * w i := fun w => by
    have h1 : HasFDerivAt (fun q : V => f i (q i))
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv (f i) (p i))).comp
          (EuclideanSpace.proj (𝕜 := ℝ) i)) p :=
      (((h.contDiff i).differentiable (by simp) (p i)).hasDerivAt.hasFDerivAt).comp p
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    have h2 : HasFDerivAt (fun q : V => f i (q i))
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (productMap f) p)) p := by
      refine ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp p
          hd.hasFDerivAt).congr_of_eventuallyEq
        (.of_forall fun q => ?_)
      fin_cases i <;> simp [productMap]
    have := congrArg (fun L : V →L[ℝ] ℝ => L w) (h2.unique h1)
    simpa [mul_comm] using this
  obtain ⟨w, hw⟩ := hbij.2 (EuclideanSpace.single i 1)
  rw [hev.fderiv_eq] at hw
  have := congrArg (fun q : V => q i) hw
  rw [hcoord] at this
  simp [p, ← h0] at this

/-- A little inside the work box the maps of the product chart of an upright leaf may be taken
bijective, with smooth inverses. -/
theorem IsUpright.exists_bijective (h : IsUpright T v f C) :
    ∃ H g : Fin 3 → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (H i) ∧ ContDiff ℝ ∞ (g i) ∧ StrictMono (H i) ∧
      StrictMono (g i) ∧ Function.LeftInverse (g i) (H i) ∧ Function.RightInverse (g i) (H i)) ∧
      ∀ i, EqOn (H i) (f i)
        (Icc ((workBoxBound i).1 + 1 / 10) ((workBoxBound i).2 - 1 / 10)) := by
  have hb : ∀ i, (workBoxBound i).1 + 1 / 10 ≤ (workBoxBound i).2 - 1 / 10 := fun i => by
    simp only [workBoxBound]; split <;> norm_num
  choose H hH hHd hHs hHe using fun i => exists_extension_deriv_pos (v := f i) isOpen_univ (hb i)
    (subset_univ _) (h.contDiff i).contDiffOn fun a ha =>
      h.deriv_pos i ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hm : ∀ i, StrictMono (H i) := fun i => strictMono_of_deriv_pos (hHd i)
  let e : ∀ i, ℝ ≃ₜ ℝ := fun i =>
    ((hm i).orderIsoOfSurjective (H i) (hHs i)).toHomeomorph
  refine ⟨H, fun i => (e i).symm, fun i => ⟨hH i, ?_, hm i, ?_, (e i).left_inv, (e i).right_inv⟩,
    hHe⟩
  · exact (e i).contDiff_symm_deriv (fun a => (hHd i a).ne')
      (fun a => ((hH i).differentiable (by simp) a).hasDerivAt) (hH i)
  · exact ((hm i).orderIsoOfSurjective (H i) (hHs i)).symm.strictMono

end Canon.Clasper
