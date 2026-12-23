import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.RegularSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.TorsorColumns

/-!
# Linear forms on the sections of the bundle of a dual representation

Over a chart of a curve let a torsor be given by expansions at a point.  The sections of the bundle
of the dual of a representation are vectors of series, and the linear forms on them are the products
with the sections of the bundle of the representation.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.columnSeries`: sections as vectors of series.
* `SatakeTheory.CoarseFunctor.IsTorsorExpansion.exists_form`: linear forms from sections.
* `SatakeTheory.CoarseFunctor.IsTorsorExpansion.mem_range_of_form`: sections from linear forms.
* `SatakeTheory.CoarseFunctor.IsTorsorExpansion.ext_form`: they are unique.
-/

noncomputable section

universe u

open HopfAlgebra LaurentSeries Matrix RightComodule TensorProduct

attribute [local instance 2000] HahnSeries.instAlgebra

namespace SatakeTheory.CoarseFunctor

variable {k H R A : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing A] [Algebra k A] {e : A →ₐ[k] k⸨X⸩} {h : k⸨X⸩} {P : AffineTorsor k H (R ⊗[k] A)}
  {δ : Derivation k P.A P.A} {ε : P.A →ₐ[k] R⸨X⸩ ⊗[k] H} {d : ℕ} {c : Fin d → Fin d → H}

/-- The expansion of a section of the bundle of a representation, as a vector of series. -/
def columnSeries (ε : P.A →ₐ[k] R⸨X⸩ ⊗[k] H) (u : columnSections c P) (i : Fin d) : R⸨X⸩ :=
  legContract (Coalgebra.counit (R := k)) (ε (u.1 i))

/-- The expansions of a section are the coordinates of its vector of series. -/
theorem IsTorsorExpansion.apply_eq_colCoord (hP : IsTorsorExpansion e h δ ε)
    (u : columnSections c P) (i : Fin d) : ε (u.1 i) = colCoord k c (columnSeries ε u) i := by
  have hu := (IsAlgebraCoaction.mem_equivariantRows P.isAlgebraCoaction
    P.isTorsor.isInvariantOver).1 u.2 i
  have h₁ := hP.isEquivariant.apply (u.1 i)
  change _ = (cofree k H R⸨X⸩).coact (ε (u.1 i)) at h₁
  rw [← rTensor_legContract_coact (ε (u.1 i)), ← h₁, hu]
  simp [colCoord, mulVec, dotProduct, groupMatrixInv, columnSeries]

variable {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) (hc : FDComod.IsComatrix (k := k) c)

/-- The expansion of a section times a function. -/
theorem IsTorsorExpansion.columnSeries_smul (hP : IsTorsorExpansion e h δ ε) (f : R ⊗[k] A)
    (u : columnSections c P) : columnSeries ε (f • u) = expandOver R e f • columnSeries ε u := by
  funext i
  change legContract _ (ε (f • u.1 i)) = _
  rw [Algebra.smul_def, hP.legContract_algebraMap_mul]
  rfl

include hc

/-- **Linear forms from sections**: a section of the bundle of a representation gives a linear form
on the sections of the bundle of its dual. -/
theorem IsTorsorExpansion.exists_form (hP : IsTorsorExpansion e h δ ε) {y : Fin d → R⸨X⸩}
    (hy : ∀ i, colCoord k c y i ∈ Set.range ε) :
    ∃ l : columnSections (fun i j => antipode k (c j i)) P →ₗ[R ⊗[k] A] R ⊗[k] A,
      ∀ u, expandOver R e (l u) = y ⬝ᵥ columnSeries ε u := by
  have hy' (i) : rowCoord k (fun i j => antipode k (c j i)) y i = colCoord k c y i := by
    simp [colCoord, rowCoord, mulVec, vecMul, dotProduct, groupMatrixInv, groupMatrix]
  choose l hl using fun u : columnSections (fun i j => antipode k (c j i)) P =>
    hP.dotProduct_mem_range hc.transpose_antipode (fun i => hy' i ▸ hy i)
      fun i => ⟨_, hP.apply_eq_colCoord u i⟩
  have hl (u) : expandOver R e (l u) = y ⬝ᵥ columnSeries ε u := hl u
  refine ⟨⟨⟨l, fun u v => hP.injective_expandOver ?_⟩, fun f u => hP.injective_expandOver ?_⟩, hl⟩
  · have h : columnSeries ε (u + v) = columnSeries ε u + columnSeries ε v :=
      funext fun i => by simp [columnSeries]
    rw [map_add, hl, hl, hl, h, dotProduct_add]
  · change expandOver R e (l (f • u)) = expandOver R e (f * l u)
    rw [map_mul, hl, hl, hP.columnSeries_smul, dotProduct_smul, smul_eq_mul]

/-- Vectors of series that come from the torsor are sections. -/
theorem IsTorsorExpansion.exists_columnSeries_eq (hP : IsTorsorExpansion e h δ ε)
    {v : Fin d → R⸨X⸩} (hv : ∀ i, colCoord k c v i ∈ Set.range ε) :
    ∃ u : columnSections c P, columnSeries ε u = v := by
  choose a ha using hv
  have hinj : Function.Injective (ε.toLinearMap.rTensor H) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ hP.injective
  refine ⟨⟨a, (IsAlgebraCoaction.mem_equivariantRows P.isAlgebraCoaction
    P.isTorsor.isInvariantOver).2 fun i => hinj ?_⟩, funext fun i => ?_⟩
  · rw [hP.isEquivariant.apply]
    change (cofree k H R⸨X⸩).coact (ε (a i)) = _
    rw [ha, cofree_coact_colCoord hc]
    simp [ha]
  · change legContract _ (ε (a i)) = _
    simp [ha, colCoord, mulVec, dotProduct, groupMatrixInv, hc.2]

include hμ

/-- Vectors of series are combinations of sections. -/
theorem IsTorsorExpansion.exists_dualFrame (hP : IsTorsorExpansion e h δ ε) :
    ∃ (m : ℕ) (v : Fin m → columnSections c P)
      (u : Fin m → columnSections (fun i j => antipode k (c j i)) P), ∀ y : Fin d → R⸨X⸩,
        ∑ a, (y ⬝ᵥ columnSeries ε (u a)) • columnSeries ε (v a) = y := by
  obtain ⟨m, v, φ, hv, hφ, h1⟩ := hP.exists_frame hμ hc
  choose v' hv' using fun a => hP.exists_columnSeries_eq hc (hv a)
  choose u hu using fun a => hP.exists_columnSeries_eq hc.transpose_antipode
    (v := φ a) fun i => by
      have h : colCoord k (fun i j => antipode k (c j i)) (φ a) i = rowCoord k c (φ a) i := by
        simp [colCoord, rowCoord, mulVec, vecMul, dotProduct, groupMatrixInv, groupMatrix,
          antipode_antipode_of_commRing]
      exact h ▸ hφ a i
  refine ⟨m, v', u, fun y => ?_⟩
  conv_rhs => rw [← Matrix.one_mulVec y, ← h1, Matrix.sum_mulVec]
  exact Finset.sum_congr rfl fun a _ => by
    rw [vecMulVec_mulVec, op_smul_eq_smul, hu, hv', dotProduct_comm]

/-- **Sections from linear forms.** -/
theorem IsTorsorExpansion.mem_range_of_form (hP : IsTorsorExpansion e h δ ε) {y : Fin d → R⸨X⸩}
    (hy : ∀ u : columnSections (fun i j => antipode k (c j i)) P,
      y ⬝ᵥ columnSeries ε u ∈ (expandOver R e).range) (i : Fin d) :
    colCoord k c y i ∈ Set.range ε := by
  obtain ⟨m, v, u, h⟩ := hP.exists_dualFrame hμ hc
  choose f hf using fun a => hy (u a)
  have hs : columnSeries ε (∑ a, f a • v a) = y := by
    rw [← h y]
    funext i
    simp only [columnSeries, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun a _ => by
      rw [← hf]
      exact congrFun (hP.columnSeries_smul (f a) (v a)) i
  exact ⟨_, hs ▸ hP.apply_eq_colCoord (∑ a, f a • v a) i⟩

/-- The section of a linear form is unique. -/
theorem IsTorsorExpansion.ext_form (hP : IsTorsorExpansion e h δ ε) {y y' : Fin d → R⸨X⸩}
    (hy : ∀ u : columnSections (fun i j => antipode k (c j i)) P,
      y ⬝ᵥ columnSeries ε u = y' ⬝ᵥ columnSeries ε u) : y = y' := by
  obtain ⟨m, v, u, h⟩ := hP.exists_dualFrame hμ hc
  rw [← h y, ← h y']
  exact Finset.sum_congr rfl fun a _ => by rw [hy]

end SatakeTheory.CoarseFunctor

end
