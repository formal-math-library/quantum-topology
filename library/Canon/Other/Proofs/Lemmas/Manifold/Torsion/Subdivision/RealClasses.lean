import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Represents
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Subdivision.ChainMap

/-!
# Real homology classes and subdivision

A real cellular cycle and its image in a subdivision correspond to the same singular class.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Metric Set Topology Matrix

namespace Canon.CellularSubdivision

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)] {x : X}
  {X' : CellularSubdivision X} {P : MaximalAbelianCover X x} {K : CellularChainComplex P}
  {K' : CellularChainComplex (X'.cover P)} (hK : X'.IsCarried K K') {i : ℕ}

include hK in
/-- A real cellular chain and its image in the subdivision differ by a boundary in the new
skeleton and a chain of the new skeleton below. -/
theorem exists_realChain_sub_mem (v : Fin (K.complex.rank i) → ℝ) :
    ∃ w ∈ chainsSupportedIn ℝ (i + 1)
        (RelCWComplex.skeletonLT (univ : Set X'.Space) (i + 1 : ℕ) : Set X'.Space),
      (show (singularChainsOver ℝ X'.Space).X i from K.realChain i v) -
          K'.realChain i ((X'.transferMatrix K K' i).map (Int.cast : ℤ → ℝ) *ᵥ v) -
          ((singularChainsOver ℝ X'.Space).d (i + 1) i).hom w ∈
        chainsSupportedIn ℝ i
          (RelCWComplex.skeletonLT (univ : Set X'.Space) (i : ℕ) : Set X'.Space) := by
  choose w hw hd using fun k => X'.liftCongr_simplex hK i k
  refine ⟨∑ k, (v k * ((K.orientation i k : ℤ) : ℝ)) • (X'.cover P).realPushChain (i + 1) (w k),
    Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ ((X'.cover P).realPushChain_mem (hw k)), ?_⟩
  convert Submodule.sum_mem (chainsSupportedIn ℝ i
    (RelCWComplex.skeletonLT (univ : Set X'.Space) (i : ℕ) : Set X'.Space)) (t := Finset.univ)
    fun k _ => Submodule.smul_mem _ (v k * ((K.orientation i k : ℤ) : ℝ))
      ((X'.cover P).realPushChain_mem (hd k)) using 1
  have hold : ∀ k, (X'.cover P).realPushChain i
      (show (singularChainsOver ℤ (X'.cover P).Total).X i from
        simplexChain ℤ (K.lift i k).simplex) =
      (show (singularChainsOver ℝ X'.Space).X i from
        simplexChain ℝ ((cellMap i (K.order i k)).comp (simplexToCube i))) := fun k =>
    (P.realPushChain_simplexChain _).trans
      (congrArg (simplexChain ℝ) (ContinuousMap.ext fun t => (K.lift i k).proj_map _))
  have hnew : ∀ k l, (X'.cover P).realPushChain i ((X'.cover P).cellChain (K'.lift i l)
      (X'.coeff (K.order i k) (K'.order i l) :
        MonoidAlgebra ℤ (Abelianization (FundamentalGroup X'.Space (X'.point x))))) =
      ((X'.coeff (K.order i k) (K'.order i l) : ℤ) : ℝ) •
        simplexChain ℝ ((cellMap i (K'.order i l)).comp (simplexToCube i)) := fun k l => by
    rw [MaximalAbelianCover.realPushChain_cellChain, map_intCast]
  simp only [map_sub, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib, hold, hnew,
    (X'.cover P).d_realPushChain, Finset.smul_sum, smul_smul]
  congr 1
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  show (∑ k, ((X'.transferMatrix K K' i l k : ℤ) : ℝ) * v k) * ((K'.orientation i l : ℤ) : ℝ) = _
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have ho : ((K'.orientation i l : ℤ) : ℝ) * ((K'.orientation i l : ℤ) : ℝ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  show (((K'.orientation i l : ℤ) * (K.orientation i k : ℤ) *
    X'.coeff (K.order i k) (K'.order i l) : ℤ) : ℝ) * _ * _ = _
  push_cast
  linear_combination (((K.orientation i k : ℤ) : ℝ) *
    ((X'.coeff (K.order i k) (K'.order i l) : ℤ) : ℝ) * v k) * ho

include hK in
/-- The image in the subdivision of a cellular cycle corresponds to the same singular class. -/
theorem represents_transfer {v : Fin (K.complex.rank i) → ℝ}
    {c : ((singularHomologyFunctor (ModuleCat.{0} ℝ) i).obj (ModuleCat.of ℝ ℝ)).obj (TopCat.of X)}
    (h : K.Represents i v c) :
    K'.Represents i ((X'.transferMatrix K K' i).map (Int.cast : ℤ → ℝ) *ᵥ v) c := by
  obtain ⟨z, hz, hzs, w, hw, hd⟩ := h
  obtain ⟨w', hw', hd'⟩ := exists_realChain_sub_mem hK v
  have hsub : ∀ m : ℕ, chainsSupportedIn ℝ (i + 1)
        (RelCWComplex.skeletonLT (univ : Set X) (m : ℕ) : Set X) ≤
      (show Submodule ℝ ((singularChainsOver ℝ X).X (i + 1)) from chainsSupportedIn ℝ (i + 1)
        (RelCWComplex.skeletonLT (univ : Set X'.Space) (m : ℕ) : Set X'.Space)) := fun m =>
    Submodule.span_mono (image_mono fun _ (hσ : range _ ⊆ _) => hσ.trans (X'.skeleton_subset m))
  have hsub' : ∀ m : ℕ, chainsSupportedIn ℝ i
        (RelCWComplex.skeletonLT (univ : Set X) (m : ℕ) : Set X) ≤
      (show Submodule ℝ ((singularChainsOver ℝ X).X i) from chainsSupportedIn ℝ i
        (RelCWComplex.skeletonLT (univ : Set X'.Space) (m : ℕ) : Set X'.Space)) := fun m =>
    Submodule.span_mono (image_mono fun _ (hσ : range _ ⊆ _) => hσ.trans (X'.skeleton_subset m))
  refine ⟨z, hz, hsub' _ hzs,
    (show (singularChainsOver ℝ X'.Space).X (i + 1) from w) + w', add_mem (hsub _ hw) hw', ?_⟩
  have h1 : (show (singularChainsOver ℝ X'.Space).X i from
      ((singularChainsOver ℝ X).iCycles i).hom z - K.realChain i v -
        ((singularChainsOver ℝ X).d (i + 1) i).hom w) ∈ chainsSupportedIn ℝ i
          (RelCWComplex.skeletonLT (univ : Set X'.Space) (i : ℕ) : Set X'.Space) := hsub' _ hd
  convert add_mem h1 hd' using 1
  rw [map_add]
  exact (show ∀ a b c e f : (singularChainsOver ℝ X'.Space).X i,
    a - e - (c + f) = a - b - c + (b - e - f) from fun a b c e f => by abel) _ _ _ _ _

end Canon.CellularSubdivision
