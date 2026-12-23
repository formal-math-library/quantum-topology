import Canon.Lemmas.LanglandsStatement.Satake.BoundedPoints
import Canon.Lemmas.LanglandsStatement.Satake.LoopPointCharts
import Canon.Lemmas.SatakeTheory.PointWindow.LoopWindows

/-!
# Points of loops over the ground field

Over the ground field the point of a loop of level `N` is the one given by its windows.

## Main results

* `SatakeTheory.OneLabel.hasLevel_iff_isBounded`
* `SatakeTheory.OneLabel.windowPoint_eq_loopPoint`
-/

noncomputable section

universe u

open AlgebraicGeometry LanglandsStatement
open scoped LaurentSeries Matrix

namespace SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {N : ℕ} {g : LoopGroup k H k}

theorem hasLevel_iff_isBounded : HasLevel ρ N g ↔ ρ.IsBounded N g := by
  have h (j a b) : ρ.matrix g⁻¹ j a b = g.val.ofConv (HopfAlgebra.antipode k (ρ.coeff j a b)) :=
    MatrixRealisation.inv_apply _ _
  constructor
  · exact fun hg j a b n hn => ⟨hg.1 j a b n hn, h j a b ▸ hg.2 j a b n hn⟩
  · exact fun hg => ⟨fun j a b n hn => (hg j a b n hn).1, fun j a b n hn =>
      (h j a b).symm ▸ (hg j a b n hn).2⟩

/-- The rows of the window. -/
theorem span_windowMatrix (hg : HasLevel ρ N g) (j : Fin ρ.count) :
    Submodule.span k (Set.range (windowMatrix ρ N g j).row) = ρ.window N g j := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    refine Submodule.subset_span ⟨(p.down.1, p.down.2), funext fun q => ?_⟩
    exact (windowMatrix_apply g j p q).symm
  · rw [MatrixRealisation.window, Submodule.span_le]
    rintro _ ⟨⟨b, i⟩, rfl⟩
    by_cases hi : i < 2 * N
    · refine Submodule.subset_span ⟨⟨b, ⟨i, hi⟩⟩, funext fun q => ?_⟩
      exact windowMatrix_apply g j _ q
    · refine (congrArg (· ∈ Submodule.span k _) (funext fun q => hg.1 j _ _ _ ?_)).mpr
        (zero_mem _)
      have := q.down.2.2
      omega

theorem mem_ker_iff_of_span_row {ι κ : Type*} [Fintype ι] {A : Matrix κ ι k} {v : ι → k} :
    v ∈ LinearMap.ker A.mulVecLin ↔ ∀ w ∈ Submodule.span k (Set.range A.row), w ⬝ᵥ v = 0 := by
  refine ⟨fun hv w hw => ?_, fun hv => funext fun i => hv _ (Submodule.subset_span ⟨i, rfl⟩)⟩
  induction hw using Submodule.span_induction with
  | mem _ h => obtain ⟨i, rfl⟩ := h; exact congrFun hv i
  | zero => exact zero_dotProduct v
  | add _ _ _ _ h h' => rw [add_dotProduct, h, h', add_zero]
  | smul c _ _ h => rw [smul_dotProduct, h, smul_zero]

theorem ker_eq_of_span_row_eq {ι κ κ' : Type*} [Fintype ι] {A : Matrix κ ι k} {B : Matrix κ' ι k}
    (h : Submodule.span k (Set.range A.row) = Submodule.span k (Set.range B.row)) :
    LinearMap.ker A.mulVecLin = LinearMap.ker B.mulVecLin :=
  Submodule.ext fun _ => by rw [mem_ker_iff_of_span_row, mem_ker_iff_of_span_row, h]

/-- **The point of a loop over the ground field is that of its windows.** -/
theorem windowPoint_eq_loopPoint (hg : HasLevel ρ N g) :
    windowPoint hg = (ρ.loopPoint N g).left := by
  obtain ⟨d, J, hJ, x, hx⟩ := ρ.exists_pointMatrix g N
  have h : IsFramedPoint (K := k) (windowKernel ρ N g) (ρ.loopPoint N g).left :=
    ⟨d, _, J, ρ.isUnit_det_pointMatrix hJ x, fun j => ker_eq_of_span_row_eq
      ((span_windowMatrix hg j).trans (hx j)), ρ.loopPoint_left_eq_ambientPoint hJ x hx⟩
  exact IsLatticePoint.unique hg.projective (isLatticePoint_windowPoint hg)
    (isLatticePoint_of_forall fun p => ⟨1, (Ideal.ne_top_iff_one _).1 p.2.ne_top, h.map _⟩)

end SatakeTheory.OneLabel

end
