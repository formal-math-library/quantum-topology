import Canon.Other.Proofs.Lemmas.Manifold.Hurewicz
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.HandleSlideCongruence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SurgeryFirstHomology
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.RationalBetti
import Canon.Other.Proofs.Manifold.Surgery.Presentation
import Canon.Other.Proofs.Manifold.Torsion.EulerStructure
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The first Betti number of a surgery

The first homology of a surgery is the cokernel of the linking matrix, so the first Betti number
and the numbers of positive and of negative eigenvalues add up to the number of components.

## Main results

* `Canon.rank_map_intCast`
* `Canon.SpatialFramedLink.IsSurgeryPresentation.toNat_bettiNumber_add_sigma`
-/

noncomputable section

open Matrix
open scoped Manifold ContDiff

namespace Canon

/-- An integer matrix has the rank of its image over a field of characteristic zero. -/
theorem rank_map_intCast {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℤ)
    {K : Type*} [Field K] [CharZero K] :
    (A.map (Int.cast : ℤ → K)).rank = A.rank := by
  classical
  let b := Module.Free.chooseBasis ℤ (Submodule.span ℤ (Set.range A.col))
  let c : (m → ℤ) →ₗ[ℤ] (m → K) := LinearMap.compLeft (Algebra.linearMap ℤ K) m
  have hli : LinearIndependent K fun i => c (b i : m → ℤ) := by
    have h := b.linearIndependent.map' (Submodule.span ℤ (Set.range A.col)).subtype
      (Submodule.ker_subtype _)
    exact (linearIndependent_algebraMap_comp_iff (R := ℤ) (S := K)).2 h
  have hspan : Submodule.span K (Set.range (A.map (Int.cast : ℤ → K)).col) =
      Submodule.span K (Set.range fun i => c (b i : m → ℤ)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨j, rfl⟩
      suffices h : ∀ y : Submodule.span ℤ (Set.range A.col), c (y : m → ℤ) ∈
          Submodule.span K (Set.range fun i => c (b i : m → ℤ)) from
        h ⟨A.col j, Submodule.subset_span ⟨j, rfl⟩⟩
      intro y
      have hy : y ∈ Submodule.span ℤ (Set.range b) := by rw [b.span_eq]; trivial
      induction hy using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact Submodule.subset_span ⟨i, rfl⟩
      | zero => rw [Submodule.coe_zero, map_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [Submodule.coe_add, map_add]; exact Submodule.add_mem _ hx hy
      | smul r x _ hx => rw [Submodule.coe_smul, map_smul]; exact zsmul_mem hx r
    · rintro _ ⟨i, rfl⟩
      suffices h : ∀ x ∈ Submodule.span ℤ (Set.range A.col), c x ∈
          Submodule.span K (Set.range (A.map (Int.cast : ℤ → K)).col) from h _ (b i).2
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        exact Submodule.subset_span ⟨j, rfl⟩
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul r x _ hx => rw [map_smul]; exact zsmul_mem hx r
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols, hspan,
    finrank_span_eq_card hli, Module.finrank_eq_card_chooseBasisIndex]

/-- The positive and negative indices of a symmetric integer matrix add up to its rank. -/
theorem IntegralForm.sigPos_add_sigPos_neg_eq_rank {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℤ} (hs : A.IsSymm) :
    sigPos (IntegralForm.realForm A) + sigPos (-IntegralForm.realForm A) = A.rank := by
  have h := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := IntegralForm.realForm A)
  set B := A.map (Int.cast : ℤ → ℝ) with hB
  have hsym : Bᵀ = B := (hs.map _).eq
  have hr : (IntegralForm.realForm A).radical = LinearMap.ker B.mulVecLin := by
    ext x
    have hswap : ∀ y, x ⬝ᵥ B *ᵥ y = y ⬝ᵥ B *ᵥ x := fun y => by
      rw [dotProduct_mulVec, ← mulVec_transpose, hsym, dotProduct_comm]
    rw [QuadraticMap.mem_radical_iff', LinearMap.mem_ker, mulVecLin_apply]
    simp only [IntegralForm.realForm, Matrix.toQuadraticForm', ← hB,
      LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply', Matrix.mulVec_add,
      add_dotProduct, dotProduct_add]
    refine ⟨fun hx => dotProduct_self_eq_zero.1 ?_, fun hx => ⟨by simp [hx], fun y => ?_⟩⟩
    · have h0 := hx.1
      have h1 := hx.2 (B *ᵥ x)
      have hx0 := hswap (B *ᵥ x)
      linarith
    · simp [hswap y, hx]
  have hrn := B.mulVecLin.finrank_range_add_finrank_ker
  rw [hr] at h
  have hrank : B.rank = A.rank := rank_map_intCast A
  rw [Matrix.rank] at hrank
  have hneg : sigNeg (IntegralForm.realForm A) = sigPos (-IntegralForm.realForm A) := rfl
  omega

/-- A symmetric integer matrix and its cokernel: the free rank and the two indices add up to the
size. -/
theorem IntegralForm.finrank_add_sigma {m : ℕ} {A : Matrix (Fin m) (Fin m) ℤ} (hs : A.IsSymm)
    {G : Type*} [AddCommGroup G] {φ : (Fin m → ℤ) →+ G} (hφ : Function.Surjective φ)
    (hker : ∀ x, φ x = 0 ↔ ∃ u, A *ᵥ u = x) :
    Module.finrank ℤ G + (sigPos (IntegralForm.realForm A) + sigPos (-IntegralForm.realForm A)) =
      m := by
  have hk : LinearMap.ker φ.toIntLinearMap = LinearMap.range A.mulVecLin := by
    ext x
    exact (hker x).trans Iff.rfl
  have e := φ.toIntLinearMap.quotKerEquivOfSurjective hφ
  rw [IntegralForm.sigPos_add_sigPos_neg_eq_rank hs, Matrix.rank, ← e.finrank_eq, hk,
    Submodule.finrank_quotient_add_finrank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- The first Betti number of a manifold with a surgery presentation and the numbers of positive
and negative eigenvalues of the linking matrix add up to the number of components. -/
theorem SpatialFramedLink.IsSurgeryPresentation.toNat_bettiNumber_add_sigma
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {L : SpatialFramedLink}
    (h : L.IsSurgeryPresentation o) :
    (bettiNumber ℚ 1 M).toNat + (L.sigmaPos + L.sigmaNeg) = L.numComponents := by
  obtain ⟨L', hiso, τ, ψ, σ, hτ, g⟩ := h
  have := g.connectedSpace
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := L'.toLink.pathConnectedSpace_compl_sphereImage
  obtain ⟨w₀⟩ : Nonempty ↥(L'.toLink.sphereImage)ᶜ := inferInstance
  obtain ⟨φ, hφ, hker, -⟩ := SpatialFramedLink.exists_homologyPresentation hτ g w₀
  have hb : Function.Bijective (hurewiczHom (g.exteriorMap w₀)) := by
    rw [hurewiczHom_eq_toHomology]
    exact (Hurewicz.hurewiczIso _).toLinearEquiv.bijective
  have h' := IntegralForm.finrank_add_sigma L'.isSymm_linkingMatrix
    (φ := (hurewiczHom (g.exteriorMap w₀)).comp φ) (hb.2.comp hφ) fun x => by
      rw [AddMonoidHom.comp_apply, map_eq_zero_iff _ hb.1, hker]
  obtain ⟨e, -⟩ := hiso.exists_linkingMatrix_eq
  obtain ⟨hp, hn⟩ := hiso.inertia_eq
  rw [toNat_bettiNumber_rat, Fin.equiv_iff_eq.1 ⟨e⟩,
    show L.sigmaPos = L'.sigmaPos from hp.symm, show L.sigmaNeg = L'.sigmaNeg from hn.symm]
  convert h' using 3 <;> first | exact Subsingleton.elim _ _ | rfl

end Canon

end
