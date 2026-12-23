import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Subdivision.GlobalBasis
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Subdivision.RealClasses
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Uniqueness

/-!
# Turaev torsion is invariant under cellular subdivision

The integral chains that complete the image of the chain map to the subdivision have one unit
determinant in the real and in the twisted complexes and carry a positive basis to a positive
basis.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Module Set Topology Matrix

namespace Canon

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [RelCWComplex.Finite (univ : Set X)] {x : X}

namespace CellularSubdivision

variable {X' : CellularSubdivision X} {P : MaximalAbelianCover X x} {K : CellularChainComplex P}
  {K' : CellularChainComplex (X'.cover P)}

omit [RelCWComplex.Finite (univ : Set X)] in
open BasedChainComplex in
/-- A positive basis goes to a positive basis of the subdivision. -/
theorem isPositiveBasis_completedBasis (hK : X'.IsCarried K K') {r : ℕ → ℕ}
    (u : ∀ i, Fin (r i) → Fin ((X'.newComplex K').rank (i + 1)) → ℝ)
    (hrank : ∀ i, (X'.newComplex K').rank i = K.complex.expandRank r i) {L : ℕ}
    (hL : K.complex.length ≤ L) (hr : ∀ i, L ≤ i → r i = 0)
    (hdet : ∀ i, (completedMatrix (C := K.realComplex)
      (D := (X'.newComplex K').baseChange (MonoidAlgebra.lift ℤ ℝ (Abelianization (FundamentalGroup X x)) 1).toRingHom)
      (fun i => ((X'.transferMatrix K K' i).map (Int.cast : ℤ → ℝ)).mulVecLin) u hrank i).det ≠ 0)
    {ω : HomologyOrientation X} {hb : K.realComplex.HomologyBasis}
    (hp : K.IsPositiveBasis ω hb) :
    K'.IsPositiveBasis (show HomologyOrientation X'.Space from ω)
      (completedBasis (C := K.realComplex) (D := (X'.newComplex K').baseChange (MonoidAlgebra.lift ℤ ℝ (Abelianization (FundamentalGroup X x)) 1).toRingHom)
        (fun i => ((X'.transferMatrix K K' i).map (Int.cast : ℤ → ℝ)).mulVecLin) u hrank hdet hL hr
        (d_integralMap (X'.transferMatrix K K') (X'.differential_mul_transferMatrix hK) (MonoidAlgebra.lift ℤ ℝ (Abelianization (FundamentalGroup X x)) 1).toRingHom)
        hb) := by
  set ρ := (MonoidAlgebra.lift ℤ ℝ (Abelianization (FundamentalGroup X x)) 1).toRingHom
  have hf := d_integralMap (X'.transferMatrix K K') (X'.differential_mul_transferMatrix hK) ρ
  have hbetti : ∀ i, ((X'.newComplex K').baseChange ρ).betti i = (K.complex.baseChange ρ).betti i :=
    betti_completed _ u hrank hdet hL hr hf
  obtain ⟨hN, b, hω, hbi⟩ := hp
  have hsum : ∀ {D : BasedChainComplex ℝ} (M : ℕ), D.length ≤ M →
      ∑ i : Fin (D.length + 1), D.betti i = ∑ i ∈ Finset.range (M + 1), D.betti i := by
    intro D M hM
    rw [Fin.sum_univ_eq_sum_range D.betti]
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun i _ hi => ?_
    have h1 := D.rank_eq i
    rw [D.rank_eq_zero i (by simp at hi; omega)] at h1
    omega
  have hN' : ∑ i : Fin (((X'.newComplex K').baseChange ρ).length + 1),
      ((X'.newComplex K').baseChange ρ).betti i = finrank ℝ (TotalRealHomology X) := by
    refine Eq.trans ?_ hN
    show _ = ∑ i : Fin ((K.complex.baseChange ρ).length + 1), (K.complex.baseChange ρ).betti i
    rw [hsum _ (le_max_left _ (K.complex.baseChange ρ).length),
      hsum _ (le_max_right ((X'.newComplex K').baseChange ρ).length _)]
    exact Finset.sum_congr rfl fun i _ => hbetti i
  refine ⟨hN', b, hω, fun i j => ?_⟩
  have hi : (i : ℕ) ≤ K.complex.length :=
    BasedChainComplex.le_length_of_betti (C := K.complex.baseChange ρ) (Fin.cast (hbetti i) j)
  obtain ⟨z, c, hz, hrep, hbc⟩ := hbi ⟨i, Nat.lt_succ_of_le hi⟩ (Fin.cast (hbetti i) j)
  let v : ((X'.newComplex K').baseChange ρ).cycles i :=
    ⟨((X'.transferMatrix K K' i).map (Int.cast : ℤ → ℝ)).mulVecLin (z : K.realComplex.Chains i),
      map_mem_cycles (C := K.realComplex) (D := (X'.newComplex K').baseChange ρ)
        (fun i => ((X'.transferMatrix K K' i).map (Int.cast : ℤ → ℝ)).mulVecLin) hf z.2⟩
  have hv : completedBasis (C := K.realComplex) (D := (X'.newComplex K').baseChange ρ)
      (fun i => ((X'.transferMatrix K K' i).map (Int.cast : ℤ → ℝ)).mulVecLin) u hrank hdet hL hr
      hf hb i (Fin.cast (hbetti i).symm (Fin.cast (hbetti i) j)) =
        ((X'.newComplex K').baseChange ρ).homologyMk i v :=
    completedBasis_apply (C := K.realComplex) (D := (X'.newComplex K').baseChange ρ)
      (fun i => ((X'.transferMatrix K K' i).map (Int.cast : ℤ → ℝ)).mulVecLin) u hrank hdet hL hr
      hf hb (i := i) (j := Fin.cast (hbetti i) j) (z := z) hz
  rw [show Fin.cast (hbetti i).symm (Fin.cast (hbetti i) j) = j from Fin.ext rfl] at hv
  refine ⟨v, c, hv.symm, represents_transfer hK hrep, ?_⟩
  refine Eq.trans (congrArg b (Fin.ext ?_)) hbc
  simp only [finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
  exact (finSigmaFinEquiv_apply (n := fun i : Fin (((X'.newComplex K').baseChange ρ).length + 1) =>
    ((X'.newComplex K').baseChange ρ).betti i) ⟨i, j⟩).trans
    (congrArg (· + (j : ℕ)) (Finset.sum_congr rfl fun k _ => hbetti k))

end CellularSubdivision

open CellularSubdivision BasedChainComplex CellularChainComplex in
/-- A subdivision has the same torsion at the subdivided Euler structure. -/
theorem IsTuraevTorsion.subdivide [ConnectedSpace X] {F : Type*} [Field F]
    {φ : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)) →+* F}
    {e : EulerStructure X} {ω : HomologyOrientation X} {t : F}
    (ht : IsTuraevTorsion φ e ω t) (X' : CellularSubdivision X) :
    let φ' : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X'.Space x)) →+* F := φ
    let ω' : HomologyOrientation X'.Space := ω
    IsTuraevTorsion φ' (X'.eulerEquiv e) ω' t := by
  intro φ' ω'
  obtain ⟨P, x₀, s, K, hse, hc, hval⟩ := ht
  obtain ⟨K', hc', hK⟩ := X'.exists_refinedComplex K s x₀ hc
  obtain ⟨r, u, lev, hrank, hu, hspan, hr⟩ := X'.exists_globalBasis K K'
  have hN := fun i l m => X'.differential_eq_localMatrix hK i l m
  let d : ℕ → ℤˣ := fun i => (isUnit_det_integralMatrix (C := K.complex) (D := X'.newComplex K')
    (X'.localMatrix K') (X'.transferMatrix K K') u hrank (X'.level K') lev (fun i _ => i) hspan
    i).unit
  have hdF := fun i => det_completedMatrix (C := K.complex) (D := X'.newComplex K')
    (X'.localMatrix K') (X'.transferMatrix K K') u hrank (X'.level K') lev (fun i _ => i) hN hu
    hspan φ i
  have hdR := fun i => det_completedMatrix (C := K.complex) (D := X'.newComplex K')
    (X'.localMatrix K') (X'.transferMatrix K K') u hrank (X'.level K') lev (fun i _ => i) hN hu
    hspan (MonoidAlgebra.lift ℤ ℝ (Abelianization (FundamentalGroup X x)) 1).toRingHom i
  set L := max K.complex.length (X'.newComplex K').length
  have hrL : ∀ i, L ≤ i → r i = 0 := fun i hi => hr i (le_trans (le_max_left _ _) hi)
  refine ⟨X'.cover P, x₀, X'.refineSpider s, K', ?_, hc', ?_⟩
  · exact (X'.eulerStructure_refineSpider s).trans (congrArg X'.eulerEquiv hse)
  have hf := X'.differential_mul_transferMatrix hK
  rcases hval with ⟨hn, rfl⟩ | ⟨hac, hb, hp, rfl⟩
  · refine Or.inl ⟨fun h => hn ?_, rfl⟩
    exact (isAcyclic_iff_completed (C := K.complex.baseChange φ)
      (D := (X'.newComplex K').baseChange φ)
      (fun i => ((X'.transferMatrix K K' i).map (Int.cast : ℤ → F)).mulVecLin)
      (fun i j m => (u i j m : F)) hrank
      (fun i => (hdF i).symm ▸ intCast_units_ne_zero (d i)) (le_max_left _ _) hrL
      (d_integralMap (X'.transferMatrix K K') hf φ)).1 h
  · obtain ⟨hac', hval'⟩ := sign_mul_torsion_completed (C := K.complex) (D := X'.newComplex K')
      (X'.transferMatrix K K') u hrank
      (le_max_left _ _) (le_max_right _ _) hrL (K.even_sum_rank s.sum_neg_one_pow) hf d
      (MonoidAlgebra.lift ℤ ℝ (Abelianization (FundamentalGroup X x)) 1).toRingHom φ hdR hdF hb hac
    exact Or.inr ⟨hac', _, isPositiveBasis_completedBasis hK _ hrank (le_max_left _ _) hrL
      (fun i => (hdR i).symm ▸ intCast_units_ne_zero (d i)) hp, hval'.symm⟩

end Canon
