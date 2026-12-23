import Canon.Bridge.Proofs.CGP.Torsion.EulerBased
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Value
import Canon.Other.Proofs.Manifold.Torsion.LocalSystem

/-!
# Simplicial chains with coefficients in a local system

The proofs give a local system on a finite simplicial complex by the transports along its edges.
The official torsion of a flat connection is computed from transition matrices between the faces.
The transports give transition matrices, and the complexes and their torsions agree.
-/

open Gauge.IsReidemeisterTorsion

open scoped Matrix

noncomputable section

namespace Published3.Links.LocalSystem

variable {N r : ℕ} {K : AbstractSimplicialComplex (Fin N)} {F : Finset (Finset (Fin N))}

/-- The simplices listed with their vertices in increasing order are the faces. -/
def faceEquiv (hF : ∀ s, s ∈ F ↔ s ∈ K.faces) (q : ℕ) : Canon.OrderedFace K q ≃ Face F q where
  toFun σ := ⟨Finset.univ.map σ.1.toEmbedding, (hF _).2 σ.2, by simp⟩
  invFun s := ⟨s.1.orderEmbOfFin s.2.2, by
    have h := Finset.map_orderEmbOfFin_univ s.1 s.2.2
    exact h.symm ▸ (hF _).1 s.2.1⟩
  left_inv σ := Subtype.ext (Finset.orderEmbOfFin_unique' _ fun i => by simp).symm
  right_inv s := Subtype.ext (Finset.map_orderEmbOfFin_univ s.1 s.2.2)

/-- The transition matrices of a local system: from a face to a larger one the coefficients are
carried, in the dual bases, along the edge between the least vertices. -/
def transition (L : Canon.SimplicialLocalSystem K ℝ r) (s s' : Finset (Fin N)) :
    Matrix (Fin r) (Fin r) ℝ :=
  if h : s.Nonempty ∧ s'.Nonempty then
    (L.transport (s'.min' h.2) (s.min' h.1) : Matrix (Fin r) (Fin r) ℝ)ᵀ
  else 1

/-- The vertices of a simplex. -/
theorem mem_faceEquiv (hF : ∀ s, s ∈ F ↔ s ∈ K.faces) {q : ℕ} (σ : Canon.OrderedFace K q)
    (v : Fin N) : v ∈ (faceEquiv hF q σ).1 ↔ ∃ i, σ.1 i = v := by
  change v ∈ Finset.univ.map σ.1.toEmbedding ↔ _
  simp

/-- The least vertex of a simplex is the first one. -/
theorem min'_faceEquiv (hF : ∀ s, s ∈ F ↔ s ∈ K.faces) {q : ℕ} (σ : Canon.OrderedFace K q)
    (h : (faceEquiv hF q σ).1.Nonempty) : (faceEquiv hF q σ).1.min' h = σ.1 0 := by
  refine le_antisymm (Finset.min'_le _ _ ((mem_faceEquiv hF σ _).2 ⟨0, rfl⟩))
    (Finset.le_min' _ _ _ fun v hv => ?_)
  obtain ⟨i, rfl⟩ := (mem_faceEquiv hF σ v).1 hv
  exact σ.1.monotone (Fin.zero_le i)

/-- The boundary of the proofs is the transpose of the official coboundary. -/
theorem coboundary_transition (hF : ∀ s, s ∈ F ↔ s ∈ K.faces)
    (L : Canon.SimplicialLocalSystem K ℝ r) (q : ℕ) (a : Canon.OrderedFace K q × Fin r)
    (b : Canon.OrderedFace K (q + 1) × Fin r) :
    coboundary F (transition L) (q + 1) q (faceEquiv hF _ b.1, b.2) (faceEquiv hF _ a.1, a.2) =
      L.boundary q a b := by
  classical
  obtain ⟨σ, i⟩ := a
  obtain ⟨ρ, j⟩ := b
  have hface : ∀ k : Fin (q + 2), (faceEquiv hF q (ρ.face k)).1 =
      (faceEquiv hF (q + 1) ρ).1.erase (ρ.1 k) := by
    intro k
    ext v
    rw [mem_faceEquiv, Finset.mem_erase, mem_faceEquiv]
    constructor
    · rintro ⟨l, rfl⟩
      exact ⟨fun h => Fin.succAbove_ne k l (ρ.1.injective h), k.succAbove l, rfl⟩
    · rintro ⟨hv, l, rfl⟩
      obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq fun h => hv (congrArg ρ.1 h)
      exact ⟨m, rfl⟩
  have hcount : ∀ k : Fin (q + 2),
      ((faceEquiv hF (q + 1) ρ).1.filter (· < ρ.1 k)).card = k := by
    intro k
    have h : (faceEquiv hF (q + 1) ρ).1.filter (· < ρ.1 k) =
        (Finset.Iio k).map ρ.1.toEmbedding := by
      ext v
      rw [Finset.mem_filter, mem_faceEquiv, Finset.mem_map]
      constructor
      · rintro ⟨⟨l, rfl⟩, hl⟩
        exact ⟨l, Finset.mem_Iio.2 (ρ.1.lt_iff_lt.1 hl), rfl⟩
      · rintro ⟨l, hl, rfl⟩
        exact ⟨⟨l, rfl⟩, ρ.1.lt_iff_lt.2 (Finset.mem_Iio.1 hl)⟩
    rw [h, Finset.card_map, Fin.card_Iio]
  have hiff : ∀ k, (faceEquiv hF q σ).1 = (faceEquiv hF (q + 1) ρ).1.erase (ρ.1 k) ↔
      ρ.face k = σ := fun k => by
    rw [← hface]
    exact ⟨fun h => ((faceEquiv hF q).injective (Subtype.ext h)).symm, fun h => h ▸ rfl⟩
  have hne : ∀ {q : ℕ} (σ : Canon.OrderedFace K q), (faceEquiv hF q σ).1.Nonempty := fun σ =>
    ⟨σ.1 0, (mem_faceEquiv hF σ _).2 ⟨0, rfl⟩⟩
  change ∑ v ∈ Finset.univ.map ρ.1.toEmbedding, (if (faceEquiv hF q σ).1 =
    (faceEquiv hF (q + 1) ρ).1.erase v then
      (-1) ^ ((faceEquiv hF (q + 1) ρ).1.filter (· < v)).card *
        transition L (faceEquiv hF q σ).1 (faceEquiv hF (q + 1) ρ).1 j i else 0) =
    ∑ k : Fin (q + 2), if ρ.face k = σ then (-1) ^ (k : ℕ) * L.faceTransport ρ k i j else 0
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun k _ => ?_
  change (if (faceEquiv hF q σ).1 = (faceEquiv hF (q + 1) ρ).1.erase (ρ.1 k) then
      (-1) ^ ((faceEquiv hF (q + 1) ρ).1.filter (· < ρ.1 k)).card *
        transition L (faceEquiv hF q σ).1 (faceEquiv hF (q + 1) ρ).1 j i else 0) = _
  simp only [hiff, hcount]
  split_ifs with h
  · subst h
    congr 1
    rw [transition, dif_pos ⟨hne _, hne _⟩, Matrix.transpose_apply, min'_faceEquiv, min'_faceEquiv,
      Canon.OrderedFace.face_apply, Canon.SimplicialLocalSystem.faceTransport]
    split_ifs with hk
    · subst hk
      rfl
    · rw [Fin.succAbove_ne_zero_zero hk, L.transport_eq_one _ _ fun h => lt_irrefl _ h.1]
      rfl
  · rfl

/-- The pairs of a face and a coordinate. -/
def pairEquiv (hF : ∀ s, s ∈ F ↔ s ∈ K.faces) (r q : ℕ) :
    Canon.OrderedFace K q × Fin r ≃ Face F q × Fin r :=
  (faceEquiv hF q).prodCongr (Equiv.refl _)

/-- The boundary of the proofs is the transpose of the official coboundary. -/
theorem boundary_eq_submatrix (hF : ∀ s, s ∈ F ↔ s ∈ K.faces)
    (L : Canon.SimplicialLocalSystem K ℝ r) (q : ℕ) :
    L.boundary q = (coboundary F (transition L) (q + 1) q)ᵀ.submatrix
      (pairEquiv hF r q) (pairEquiv hF r (q + 1)) := by
  ext a b
  exact (coboundary_transition hF L q a b).symm

/-- The coboundaries of a local system compose to zero. -/
theorem coboundary_transition_mul (hF : ∀ s, s ∈ F ↔ s ∈ K.faces)
    (L : Canon.SimplicialLocalSystem K ℝ r) (q : ℕ) :
    coboundary F (transition L) (q + 2) (q + 1) * coboundary F (transition L) (q + 1) q = 0 := by
  have h0 := L.boundary_mul q
  rw [boundary_eq_submatrix hF, boundary_eq_submatrix hF, Matrix.submatrix_mul_equiv,
    ← Matrix.transpose_mul] at h0
  ext a b
  have h1 := congrFun (congrFun h0 ((pairEquiv hF r q).symm b)) ((pairEquiv hF r (q + 2)).symm a)
  rwa [Matrix.submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1

/-- The pairs of a face and a coordinate, in the order of the proofs. -/
def pairIndex (hF : ∀ s, s ∈ F ↔ s ∈ K.faces) (L : Canon.SimplicialLocalSystem K ℝ r) (q : ℕ) :
    Face F q × Fin r ≃ Fin (L.chainComplex.rank q) :=
  (pairEquiv hF r q).symm.trans (Canon.SimplicialLocalSystem.index q)

/-- In the standard bases the official complex has the matrices of the complex of the proofs. -/
theorem d_chainBasis (hF : ∀ s, s ∈ F ↔ s ∈ K.faces) (L : Canon.SimplicialLocalSystem K ℝ r)
    (q : ℕ) (j : Fin (L.chainComplex.rank (q + 1))) :
    ((chainComplex F (transition L) (coboundary_transition_mul hF L)).d (q + 1) q).hom
        (chainBasis F (transition L) (coboundary_transition_mul hF L) (pairIndex hF L) (q + 1) j) =
      ∑ k, L.chainComplex.differential q k j •
        chainBasis F (transition L) (coboundary_transition_mul hF L) (pairIndex hF L) q k := by
  have h1 : ∀ q j, chainBasis F (transition L) (coboundary_transition_mul hF L) (pairIndex hF L) q j
      = Pi.single ((pairIndex hF L q).symm j) (1 : ℝ) := fun q j =>
    Torsion.matrixBasis_apply _ _ _ _ _
  refine (Torsion.matrixComplex_d_apply _ _ q _).trans ?_
  refine (congrArg _ (h1 (q + 1) j)).trans ?_
  simp only [h1]
  have key : (coboundary F (transition L) (q + 1) q)ᵀ.mulVec
      (Pi.single ((pairIndex hF L (q + 1)).symm j) (1 : ℝ)) =
      ∑ k, L.chainComplex.differential q k j •
        (Pi.single ((pairIndex hF L q).symm k) (1 : ℝ) : Face F q × Fin r → ℝ) := by
    ext x
    rw [Matrix.mulVec_single_one, Finset.sum_apply,
      Finset.sum_eq_single (pairIndex hF L q x) (fun k _ hk => ?_) (by simp)]
    · have h2 := congrFun (congrFun (boundary_eq_submatrix hF L q) ((pairEquiv hF r q).symm x))
        ((Canon.SimplicialLocalSystem.index (q + 1)).symm j)
      rw [Matrix.submatrix_apply, Equiv.apply_symm_apply] at h2
      simp only [Equiv.symm_apply_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      exact h2.symm.trans (congrArg (fun y => L.boundary q y _) (Equiv.symm_apply_apply _ _).symm)
    · rw [Pi.smul_apply, Pi.single_eq_of_ne, smul_zero]
      rintro rfl
      exact hk (Equiv.apply_symm_apply _ _).symm
  exact key

/-- The chains with coefficients in a local system are acyclic in the proofs exactly when the
official complex of its transition matrices is acyclic. -/
theorem acyclic_iff (hF : ∀ s, s ∈ F ↔ s ∈ K.faces) (L : Canon.SimplicialLocalSystem K ℝ r) :
    (chainComplex F (transition L) (coboundary_transition_mul hF L)).Acyclic ↔
      L.chainComplex.IsAcyclic :=
  Canon.BasedChainComplex.Coordinates.acyclic_iff (d_chainBasis hF L)

/-- The torsion of the proofs is the official torsion in the standard bases. -/
theorem acyclicTorsion_eq (hF : ∀ s, s ∈ F ↔ s ∈ K.faces) (L : Canon.SimplicialLocalSystem K ℝ r)
    (h : L.chainComplex.IsAcyclic) :
    Torsion.acyclicTorsion (chainComplex F (transition L) (coboundary_transition_mul hF L))
      (chainBasis F (transition L) (coboundary_transition_mul hF L) (pairIndex hF L)) =
        h.torsion :=
  Canon.BasedChainComplex.Coordinates.acyclicTorsion_eq (d_chainBasis hF L) h

section Change

variable {g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) ℝ}
  {D : Matrix (Fin r) (Fin r) ℝ}

open scoped Kronecker

/-- A change of basis that is the same on all faces conjugates the coboundaries. -/
theorem kronecker_mul_coboundary (L : Canon.SimplicialLocalSystem K ℝ r)
    (hg : ∀ s ∈ F, ∀ s' ∈ F, s ⊆ s' → (g s s')ᵀ * D = D * (transition L s s')ᵀ) (q : ℕ) :
    ((1 : Matrix (Face F q) (Face F q) ℝ) ⊗ₖ D) * (coboundary F (transition L) (q + 1) q)ᵀ =
      (coboundary F g (q + 1) q)ᵀ * ((1 : Matrix (Face F (q + 1)) (Face F (q + 1)) ℝ) ⊗ₖ D) := by
  have hc : ∀ (t : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) ℝ)
      (a : Face F (q + 1)) (b : Face F q) (i j : Fin r),
      coboundary F t (q + 1) q (a, i) (b, j) =
        (∑ v ∈ a.1, if b.1 = a.1.erase v then (-1 : ℝ) ^ (a.1.filter (· < v)).card else 0) *
          t b.1 a.1 i j := fun t a b i j => by
    rw [coboundary, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
  ext ⟨b, i⟩ ⟨a, j⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Finset.sum_eq_single b (fun b' _ hb => by simp [Matrix.one_apply_ne hb.symm]) (by simp),
    Finset.sum_eq_single a (fun a' _ ha => by simp [Matrix.one_apply_ne ha]) (by simp)]
  simp only [Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul, Matrix.transpose_apply, hc]
  by_cases hba : b.1 ⊆ a.1
  · have h := congrFun (congrFun (hg b.1 b.2.1 a.1 a.2.1 hba) i) j
    rw [Matrix.mul_apply, Matrix.mul_apply] at h
    simp only [Matrix.transpose_apply] at h
    simp only [mul_assoc, mul_left_comm (D _ _), ← Finset.mul_sum, h]
  · rw [Finset.sum_eq_zero fun v _ => if_neg fun h : b.1 = a.1.erase v =>
      hba (h.trans_subset (Finset.erase_subset _ _))]
    simp

/-- **The torsion of a local system.**  Let the transition matrices `g` of the official torsion
be those of a local system `L` of the proofs after a change `D` of the basis.  Then the two
complexes are acyclic together, and the official value is the inverse of the absolute value of
the torsion of the proofs. -/
theorem acyclic_iff_and_value_eq (hF : ∀ s, s ∈ F ↔ s ∈ K.faces)
    (L : Canon.SimplicialLocalSystem K ℝ r)
    (hd : ∀ q, coboundary F g (q + 2) (q + 1) * coboundary F g (q + 1) q = 0)
    (hD : IsUnit D.det)
    (hg : ∀ s ∈ F, ∀ s' ∈ F, s ⊆ s' → (g s s')ᵀ * D = D * (transition L s s')ᵀ) :
    ((∀ q, (laplacian F g q).det ≠ 0) ↔ L.chainComplex.IsAcyclic) ∧
      ∀ h : L.chainComplex.IsAcyclic, value (k := 0) F g 0 = |h.torsion|⁻¹ := by
  have hrank : ∀ i, N < i → L.chainComplex.rank i = 0 := L.chainComplex.rank_eq_zero
  have hconj := Torsion.acyclicTorsion_matrixComplex_conj
    (ι := fun q => Face F q × Fin r) (fun q => (coboundary F g (q + 1) q)ᵀ)
    (fun q => by rw [← Matrix.transpose_mul, hd q, Matrix.transpose_zero])
    (fun q => (coboundary F (transition L) (q + 1) q)ᵀ)
    (fun q => by rw [← Matrix.transpose_mul, coboundary_transition_mul hF L q,
      Matrix.transpose_zero])
    (fun q => (1 : Matrix (Face F q) (Face F q) ℝ) ⊗ₖ D) (fun q => by
      rw [Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul]
      exact hD.pow _) (kronecker_mul_coboundary L hg) (pairIndex hF L) N hrank
  set c : ℝ := ∏ i ∈ Finset.range (N + 1),
    ((1 : Matrix (Face F i) (Face F i) ℝ) ⊗ₖ D).det ^ ((-1 : ℤ) ^ i) with hc
  have hdet : ∀ i, ((1 : Matrix (Face F i) (Face F i) ℝ) ⊗ₖ D).det =
      D.det ^ Fintype.card (Face F i) := fun i => by
    rw [Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul]
  have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (by
    rw [hdet]
    exact pow_ne_zero _ hD.ne_zero)
  have hiff : (chainComplex F g hd).Acyclic ↔ L.chainComplex.IsAcyclic := by
    rw [← acyclic_iff hF, ← not_iff_not,
      ← Torsion.acyclicTorsion_eq_zero_iff (chainBasis F g hd (pairIndex hF L)) N hrank,
      ← Torsion.acyclicTorsion_eq_zero_iff (chainBasis F (transition L)
        (coboundary_transition_mul hF L) (pairIndex hF L)) N hrank]
    exact (hconj.symm ▸ (mul_eq_zero_iff_left hc0)).symm
  refine ⟨(acyclic_chainComplex_iff F g hd).symm.trans hiff, fun h => ?_⟩
  have hq := (acyclic_chainComplex_iff F g hd).1 (hiff.2 h)
  have hc1 : c = 1 := by
    by_cases hr : r = 0
    · subst hr
      exact Finset.prod_eq_one fun i _ => by rw [hdet, Matrix.det_isEmpty, one_pow, one_zpow]
    · have hp : ∀ m, ∏ i ∈ Finset.range m,
          ((1 : Matrix (Face F i) (Face F i) ℝ) ⊗ₖ D).det ^ ((-1 : ℤ) ^ i) =
            D.det ^ ∑ i ∈ Finset.range m, (-1 : ℤ) ^ i * (Fintype.card (Face F i) : ℤ) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.prod_range_succ, Finset.sum_range_succ, zpow_add₀ hD.ne_zero, ih, hdet,
            ← zpow_natCast, ← zpow_mul, mul_comm (Fintype.card (Face F m) : ℤ)]
      rw [hc, hp, sum_neg_one_pow_card_face_of_det_ne_zero F g hd hq hr, zpow_zero]
  rw [value_eq_inv_abs_acyclicTorsion F g hd hq (pairIndex hF L), ← acyclicTorsion_eq hF L h]
  exact congrArg (fun x => |x|⁻¹) ((one_mul _).symm.trans (hc1 ▸ hconj.symm))

end Change

end Published3.Links.LocalSystem
