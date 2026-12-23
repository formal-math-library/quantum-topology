import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Expansion
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The torsion of a complex with a basis adapted to a subcomplex

If a based complex has, beside the image of a chain map from another, chains that together with
their boundaries complete that image to bases, then it is an expansion of the other up to a change
of bases: its homology is the same and its sign-refined torsion changes by the determinants of
those bases and a sign that only depends on the ranks.
-/

noncomputable section

open Module Matrix Finset

namespace Canon.BasedChainComplex

variable {F : Type*} [Field F] {C D : BasedChainComplex F} {r : ℕ → ℕ}
  (f : ∀ i, C.Chains i →ₗ[F] D.Chains i) (u : ∀ i, Fin (r i) → D.Chains (i + 1))

/-- The added chains in a degree. -/
def addedTops : ∀ i, Fin (pairTops r i) → D.Chains i
  | 0 => Fin.elim0
  | i + 1 => u i

/-- The candidate basis: boundaries of added chains, images of basis vectors, added chains. -/
def completedFamily (i : ℕ) :
    (Fin (r i) ⊕ Fin (C.rank i)) ⊕ Fin (pairTops r i) → D.Chains i :=
  Sum.elim (Sum.elim (fun j => D.d i (u i j)) fun k => f i (Pi.single k 1)) (addedTops u i)

variable (hrank : ∀ i, D.rank i = C.expandRank r i)

/-- The candidate basis as the columns of a square matrix. -/
def completedMatrix (i : ℕ) : Matrix (Fin (C.expandRank r i)) (Fin (C.expandRank r i)) F :=
  Matrix.of fun l k => completedFamily f u i (C.expandPart r i k) (Fin.cast (hrank i).symm l)

variable (hdet : ∀ i, (completedMatrix f u hrank i).det ≠ 0)

/-- The isomorphism from the expansion given by the candidate basis. -/
def completedEquiv (i : ℕ) : (Fin (C.expandRank r i) → F) ≃ₗ[F] D.Chains i :=
  (LinearEquiv.ofBijective (completedMatrix f u hrank i).mulVecLin
      (have h := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (hdet i))
      ⟨Matrix.mulVec_injective_iff_isUnit.2 h, Matrix.mulVec_surjective_iff_isUnit.2 h⟩)).trans
    (LinearEquiv.funCongrLeft F F (finCongr (hrank i)))

/-- The isomorphism combines the boundaries of the added chains, the chain map and the added
chains. -/
theorem completedEquiv_join (i : ℕ) (a : Fin (r i) → F) (c : C.Chains i)
    (b : Fin (pairTops r i) → F) :
    completedEquiv f u hrank hdet i (join a c b) =
      D.d i (∑ j, a j • u i j) + f i c + ∑ j, b j • addedTops u i j := by
  funext l
  show (completedMatrix f u hrank i *ᵥ join a c b) (Fin.cast (hrank i) l) = _
  rw [Matrix.mulVec, dotProduct, ← (C.expandPart r i).symm.sum_comp, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  simp only [completedMatrix, Matrix.of_apply, Equiv.apply_symm_apply, join, completedFamily,
    Sum.elim_inl, Sum.elim_inr, Fin.cast_cast, Fin.cast_eq_self, Pi.add_apply, map_sum, map_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hc : f i c l = ∑ k, f i (Pi.single k 1) l * c k := by
    conv_lhs => rw [pi_eq_sum_univ' c]
    simp [mul_comm]
  rw [hc]
  simp only [mul_comm]

variable {L : ℕ} (hL : C.length ≤ L) (hr : ∀ i, L ≤ i → r i = 0)
  (hf : ∀ i x, D.d i (f (i + 1) x) = f i (C.d i x))

include hf in
/-- The isomorphism commutes with the differentials. -/
theorem d_completedEquiv (i : ℕ) (x : (C.expand r hL hr).Chains (i + 1)) :
    D.d i (completedEquiv f u hrank hdet (i + 1) x) =
      completedEquiv f u hrank hdet i ((C.expand r hL hr).d i x) := by
  obtain ⟨a, c, b, rfl⟩ := join_surjective x
  rw [d_join, completedEquiv_join, completedEquiv_join]
  have h : D.d i (D.d (i + 1) (∑ j, a j • u (i + 1) j)) = 0 := by
    simp only [d, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, D.differential_mul,
      Matrix.zero_mulVec]
  rw [map_add, map_add, h, hf]
  simp [addedTops, add_comm]

include hL hr hf hdet in
/-- The complex is acyclic exactly when the smaller one is. -/
theorem isAcyclic_iff_completed : D.IsAcyclic ↔ C.IsAcyclic :=
  (isAcyclic_iff_of_equiv _ (d_completedEquiv f u hrank hdet hL hr hf)).symm.trans
    (forall_congr' fun i => (expandHomologyEquiv hL hr i).toEquiv.subsingleton_congr.symm)

include hL hr hf hdet in
/-- The Betti numbers are those of the smaller complex. -/
theorem betti_completed (i : ℕ) : D.betti i = C.betti i :=
  (betti_eq_of_equiv _ (d_completedEquiv f u hrank hdet hL hr hf) i).trans (betti_expand hL hr i)

include hf in
/-- The chain map sends cycles to cycles. -/
theorem map_mem_cycles {i : ℕ} {z : C.Chains i} (hz : z ∈ C.cycles i) : f i z ∈ D.cycles i := by
  cases i with
  | zero => trivial
  | succ i =>
    show D.d i _ = 0
    rw [hf, show C.d i z = 0 from hz, map_zero]

/-- The bases of the homology carried along the chain map. -/
def completedBasis (hb : C.HomologyBasis) : D.HomologyBasis :=
  mapHomologyBasis _ (d_completedEquiv f u hrank hdet hL hr hf) (expandBasis hL hr hb)

/-- The carried bases consist of the images of the classes of the given ones. -/
theorem completedBasis_apply (hb : C.HomologyBasis) {i : ℕ} {j : Fin (C.betti i)}
    {z : C.cycles i} (hz : C.homologyMk i z = hb i j) :
    completedBasis f u hrank hdet hL hr hf hb i
        (Fin.cast (betti_completed f u hrank hdet hL hr hf i).symm j) =
      D.homologyMk i ⟨f i z, map_mem_cycles f hf z.2⟩ := by
  rw [completedBasis, mapHomologyBasis, Basis.reindex_apply, Basis.map_apply, expandBasis,
    Basis.reindex_apply, Basis.map_apply]
  simp only [finCongr_symm, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
  rw [← hz]
  show D.homologyMk i ⟨completedEquiv f u hrank hdet i (expandIncl hL hr i z), _⟩ = _
  congr 2
  show completedEquiv f u hrank hdet i (join 0 (z : C.Chains i) 0) = f i z
  rw [completedEquiv_join]
  simp

include hL hr hf hdet in
/-- The sign-refined torsion changes by the determinants of the completed bases and a sign that
only depends on the ranks. -/
theorem signRefinedTorsion_completed (hD : D.length ≤ L)
    (hev : Even (∑ i ∈ range (C.length + 1), C.rank i)) (hb : C.HomologyBasis) :
    D.signRefinedTorsion (completedBasis f u hrank hdet hL hr hf hb) =
      (∏ i ∈ range (L + 1), (completedMatrix f u hrank i).det ^ ((-1 : ℤ) ^ (i + 1))) *
        (-1) ^ (∑ i ∈ range (L + 1), r i * ∑ j ∈ range (i + 1), C.rank j) *
          C.signRefinedTorsion hb := by
  have he := d_completedEquiv f u hrank hdet hL hr hf
  have hevE : Even (∑ i ∈ range (L + 1), (C.expand r hL hr).rank i) := by
    rw [sum_rank_expand, hr L le_rfl, add_zero,
      ← sum_subset (range_subset_range.2 (Nat.succ_le_succ hL)) fun j _ hj =>
        C.rank_eq_zero j (by simp at hj; omega)]
    exact hev.add (even_two_mul _)
  have hevD : Even (∑ i ∈ range (D.length + 1), D.rank i) := by
    rw [sum_subset (range_subset_range.2 (Nat.succ_le_succ hD)) fun j _ hj =>
      D.rank_eq_zero j (by simp at hj; omega)]
    simpa only [hrank] using hevE
  rw [mul_assoc, ← signRefinedTorsion_expand hL hr hev hb, completedBasis, signRefinedTorsion,
    signRefinedTorsion, torsion_mapHomologyBasis _ he _ (L := L) le_rfl hD,
    neg_one_pow_signExponent (L := L) hD hevD,
    neg_one_pow_signExponent (C := C.expand r hL hr) (L := L) le_rfl hevE]
  have hb' : ∀ i, D.betti i = (C.expand r hL hr).betti i := betti_eq_of_equiv _ he
  simp only [hrank, hb']
  rw [mul_left_comm]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  rw [← LinearMap.det_toLin' (completedMatrix f u hrank i)]
  congr 1

end Canon.BasedChainComplex
