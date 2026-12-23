import Canon.Other.Proofs.Lemmas.Manifold.Torsion.UnitTransfer
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Completed bases that are triangular with integral diagonal blocks

A chain map with integral coefficients between based complexes over a commutative ring, completed
by integral chains, has the same unit determinant in every extension of scalars when the
differential is integral within each level and only moves to lower levels otherwise, and the
integral families of each level span the basis vectors of that level.
-/

noncomputable section

open Matrix Finset

namespace Canon

/-- A matrix that differs from one with a level preserving right inverse by entries that lower the
level has the same determinant. -/
theorem det_add_eq_of_levels {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M S Q : Matrix ι ι R) (rowLev colLev : ι → ℕ) (hQ : M * Q = 1)
    (hS : ∀ i j, S i j ≠ 0 → rowLev i < colLev j)
    (hQl : ∀ j k, Q j k ≠ 0 → colLev j = rowLev k) : (M + S).det = M.det := by
  have hSQ : ∀ i k, rowLev k ≤ rowLev i → (S * Q) i k = 0 := fun i k hik => by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_contra h
    have h1 := hS i j (left_ne_zero_of_mul h)
    rw [hQl j k (right_ne_zero_of_mul h)] at h1
    exact hik.not_gt h1
  have ht : (1 + S * Q).BlockTriangular rowLev := fun i k hki => by
    rw [Matrix.add_apply, hSQ i k hki.le, add_zero, one_apply_ne]
    rintro rfl
    exact lt_irrefl _ hki
  have h1 : ((M + S) * Q).det = 1 := by
    rw [add_mul, hQ, ht.det]
    refine Finset.prod_eq_one fun c _ => ?_
    rw [show (1 + S * Q).toSquareBlock rowLev c = 1 from ?_, det_one]
    ext i k
    simp only [toSquareBlock_def, of_apply, Matrix.add_apply,
      hSQ i.1 k.1 (i.2.trans k.2.symm).ge, add_zero, one_apply, Subtype.ext_iff]
  have h2 : (M * Q).det = 1 := by rw [hQ, det_one]
  rw [det_mul] at h1 h2
  calc (M + S).det = (M + S).det * (M.det * Q.det) := by rw [h2, mul_one]
    _ = (M + S).det * Q.det * M.det := by ring
    _ = M.det := by rw [h1, one_mul]

namespace BasedChainComplex

variable {A : Type*} [CommRing A] {C D : BasedChainComplex A} {r : ℕ → ℕ}

/-- Integral chains in the places of the added chains of a degree. -/
def integralTops (u : ∀ i, Fin (r i) → Fin (D.rank (i + 1)) → ℤ) :
    ∀ i, Fin (pairTops r i) → Fin (D.rank i) → ℤ
  | 0 => Fin.elim0
  | i + 1 => u i

/-- The levels of the added chains of a degree. -/
def topLevel (lev : ∀ i, Fin (r i) → ℕ) : ∀ i, Fin (pairTops r i) → ℕ
  | 0 => Fin.elim0
  | i + 1 => lev i

variable (N : ∀ i, Matrix (Fin (D.rank i)) (Fin (D.rank (i + 1))) ℤ)
  (f : ∀ i, Matrix (Fin (D.rank i)) (Fin (C.rank i)) ℤ)
  (u : ∀ i, Fin (r i) → Fin (D.rank (i + 1)) → ℤ)

/-- The integral candidate basis of a degree. -/
def integralFamily (i : ℕ) :
    (Fin (r i) ⊕ Fin (C.rank i)) ⊕ Fin (pairTops r i) → Fin (D.rank i) → ℤ :=
  Sum.elim (Sum.elim (fun j => N i *ᵥ u i j) fun k => (f i).col k) (integralTops u i)

/-- The levels of the candidate basis of a degree. -/
def familyLevel (lev : ∀ i, Fin (r i) → ℕ) (levC : ∀ i, Fin (C.rank i) → ℕ) (i : ℕ) :
    (Fin (r i) ⊕ Fin (C.rank i)) ⊕ Fin (pairTops r i) → ℕ :=
  Sum.elim (Sum.elim (lev i) (levC i)) (topLevel lev i)

/-- The integral candidate basis of a degree as the columns of a square matrix. -/
def integralMatrix (hrank : ∀ i, D.rank i = C.expandRank r i) (i : ℕ) :
    Matrix (Fin (C.expandRank r i)) (Fin (C.expandRank r i)) ℤ :=
  Matrix.of fun l k => integralFamily N f u i (C.expandPart r i k) (Fin.cast (hrank i).symm l)

variable (hrank : ∀ i, D.rank i = C.expandRank r i) (ℓ : ∀ i, Fin (D.rank i) → ℕ)
  (lev : ∀ i, Fin (r i) → ℕ) (levC : ∀ i, Fin (C.rank i) → ℕ)

/-- Families that span the basis vectors level by level have a level preserving integral right
inverse. -/
theorem exists_integralMatrix_mul_eq_one
    (hspan : ∀ i l, (Pi.single l 1 : Fin (D.rank i) → ℤ) ∈ Submodule.span ℤ
      (integralFamily N f u i '' {k | familyLevel lev levC i k = ℓ i l})) (i : ℕ) :
    ∃ Q, integralMatrix N f u hrank i * Q = 1 ∧ ∀ k l, Q k l ≠ 0 →
      familyLevel lev levC i (C.expandPart r i k) = ℓ i (Fin.cast (hrank i).symm l) := by
  classical
  choose q hq hql using fun l => (Finsupp.mem_span_image_iff_linearCombination ℤ).1 (hspan i l)
  refine ⟨Matrix.of fun k l => q (Fin.cast (hrank i).symm l) (C.expandPart r i k), ?_,
    fun k l hkl => (Finsupp.mem_supported ℤ _).1 (hq _) (Finsupp.mem_support_iff.2 hkl)⟩
  ext l l'
  have h := congrFun (hql (Fin.cast (hrank i).symm l')) (Fin.cast (hrank i).symm l)
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
    Finset.sum_apply] at h
  rw [Matrix.mul_apply, ← (C.expandPart r i).symm.sum_comp]
  simp only [integralMatrix, Matrix.of_apply, Equiv.apply_symm_apply]
  refine Eq.trans ?_ (h.trans ?_)
  · exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · simp [Pi.single_apply, Matrix.one_apply, Fin.ext_iff]

/-- The integral candidate bases have unit determinants. -/
theorem isUnit_det_integralMatrix
    (hspan : ∀ i l, (Pi.single l 1 : Fin (D.rank i) → ℤ) ∈ Submodule.span ℤ
      (integralFamily N f u i '' {k | familyLevel lev levC i k = ℓ i l})) (i : ℕ) :
    IsUnit (integralMatrix N f u hrank i).det := by
  obtain ⟨Q, hQ, -⟩ := exists_integralMatrix_mul_eq_one N f u hrank ℓ lev levC hspan i
  exact IsUnit.of_mul_eq_one _ ((det_mul _ _).symm.trans (by rw [hQ, det_one]))

/-- In every extension of scalars to a field the candidate bases have the determinants of the
integral ones. -/
theorem det_completedMatrix
    (hN : ∀ i l m, ℓ (i + 1) m ≤ ℓ i l → D.differential i l m = N i l m)
    (hu : ∀ i j m, u i j m ≠ 0 → ℓ (i + 1) m = lev i j)
    (hspan : ∀ i l, (Pi.single l 1 : Fin (D.rank i) → ℤ) ∈ Submodule.span ℤ
      (integralFamily N f u i '' {k | familyLevel lev levC i k = ℓ i l}))
    {F : Type*} [Field F] (ψ : A →+* F) (i : ℕ) :
    (completedMatrix (C := C.baseChange ψ) (D := D.baseChange ψ)
      (fun i => ((f i).map (Int.cast : ℤ → F)).mulVecLin) (fun i j m => (u i j m : F))
      hrank i).det = ((integralMatrix N f u hrank i).det : F) := by
  classical
  obtain ⟨Q, hQ, hQl⟩ := exists_integralMatrix_mul_eq_one N f u hrank ℓ lev levC hspan i
  set c := Int.castRingHom F
  let T : Matrix (Fin (C.expandRank r i)) (Fin (C.expandRank r i)) F :=
    completedMatrix (C := C.baseChange ψ) (D := D.baseChange ψ)
      (fun i => ((f i).map (Int.cast : ℤ → F)).mulVecLin) (fun i j m => (u i j m : F)) hrank i
  change T.det = _
  set M := integralMatrix N f u hrank i
  have key := det_add_eq_of_levels (M.map c) (T - M.map c) (Q.map c)
    (fun l => ℓ i (Fin.cast (hrank i).symm l))
    (fun k => familyLevel lev levC i (C.expandPart r i k))
    (by rw [← Matrix.map_mul, hQ, Matrix.map_one _ (map_zero c) (map_one c)])
    (fun l k hlk => ?_) fun k l hkl => hQl k l fun h => hkl (by rw [Matrix.map_apply, h, map_zero])
  · rw [add_sub_cancel] at key
    rw [key]
    exact (RingHom.map_det c M).symm
  · refine by_contra fun hn => hlk (sub_eq_zero.2 ?_)
    show completedFamily (C := C.baseChange ψ) (D := D.baseChange ψ)
      (fun i => ((f i).map (Int.cast : ℤ → F)).mulVecLin) (fun i j m => (u i j m : F)) i
        (C.expandPart r i k) (Fin.cast (hrank i).symm l) =
      ((integralFamily N f u i (C.expandPart r i k) _ : ℤ) : F)
    change ¬ ℓ i _ < familyLevel lev levC i (C.expandPart r i k) at hn
    revert hn
    rcases C.expandPart r i k with (j | k) | j <;> intro hn
    · show ((D.differential i).map ψ *ᵥ fun m => (u i j m : F)) _ = ((N i *ᵥ u i j) _ : ℤ)
      simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rcases eq_or_ne (u i j m) 0 with h0 | h0
      · simp [h0]
      · exact congrArg (· * ((u i j m : ℤ) : F))
          ((congrArg ψ (hN i _ m (by rw [hu i j m h0]; exact not_lt.1 hn))).trans (map_intCast ψ _))
    · show ((f i).map (Int.cast : ℤ → F) *ᵥ Pi.single k 1) _ = _
      rw [Matrix.mulVec_single_one]
      rfl
    · cases i with
      | zero => exact j.elim0
      | succ i => rfl

/-- An integral chain map stays a chain map in every extension of scalars. -/
theorem d_integralMap (hf : ∀ i, D.differential i * (f (i + 1)).map (Int.cast : ℤ → A) =
      (f i).map Int.cast * C.differential i)
    {K : Type*} [Field K] (ψ : A →+* K) (i : ℕ) (x : Fin (C.rank (i + 1)) → K) :
    (D.baseChange ψ).d i (((f (i + 1)).map (Int.cast : ℤ → K)).mulVecLin x) =
      ((f i).map (Int.cast : ℤ → K)).mulVecLin ((C.baseChange ψ).d i x) := by
  have h : ∀ k, (f k).map (Int.cast : ℤ → K) = ((f k).map (Int.cast : ℤ → A)).map ψ := fun k => by
    rw [Matrix.map_map]
    exact congrArg _ (funext fun m => (map_intCast ψ m).symm)
  show (D.differential i).map ψ *ᵥ ((f (i + 1)).map Int.cast *ᵥ x) =
    (f i).map Int.cast *ᵥ ((C.differential i).map ψ *ᵥ x)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h, h, ← Matrix.map_mul, ← Matrix.map_mul, hf]

/-- A unit determinant is not zero in a field. -/
theorem intCast_units_ne_zero {K : Type*} [Field K] (u : ℤˣ) : ((u : ℤ) : K) ≠ 0 :=
  (Units.map (Int.castRingHom K).toMonoidHom u).ne_zero

/-- A signed alternating product of units, cast to a field. -/
theorem intCast_units_prod_zpow {K : Type*} [Field K] (s : Finset ℕ) (d : ℕ → ℤˣ) (e : ℕ → ℤ)
    (m : ℕ) : ((((∏ i ∈ s, d i ^ e i) * (-1) ^ m : ℤˣ) : ℤ) : K) =
      (∏ i ∈ s, ((d i : ℤ) : K) ^ e i) * (-1) ^ m := by
  show ((Units.map (Int.castRingHom K).toMonoidHom ((∏ i ∈ s, d i ^ e i) * (-1) ^ m) : Kˣ) : K) = _
  simp [map_prod, map_zpow, Units.val_zpow_eq_zpow_val]

/-- Completed bases with the same unit determinants preserve the product of the sign of the
sign-refined real torsion and the torsion over a field. -/
theorem sign_mul_torsion_completed {L : ℕ}
    (hL : C.length ≤ L) (hD : D.length ≤ L) (hr : ∀ i, L ≤ i → r i = 0)
    (hev : Even (∑ i ∈ range (C.length + 1), C.rank i))
    (hf : ∀ i, D.differential i * (f (i + 1)).map (Int.cast : ℤ → A) =
      (f i).map Int.cast * C.differential i)
    (d : ℕ → ℤˣ) {F : Type*} [Field F] (ρ : A →+* ℝ) (g : A →+* F)
    (hρ : ∀ i, (completedMatrix (C := C.baseChange ρ) (D := D.baseChange ρ)
      (fun i => ((f i).map (Int.cast : ℤ → ℝ)).mulVecLin) (fun i j m => (u i j m : ℝ))
      hrank i).det = ((d i : ℤ) : ℝ))
    (hg : ∀ i, (completedMatrix (C := C.baseChange g) (D := D.baseChange g)
      (fun i => ((f i).map (Int.cast : ℤ → F)).mulVecLin) (fun i j m => (u i j m : F))
      hrank i).det = ((d i : ℤ) : F))
    (hb : (C.baseChange ρ).HomologyBasis) (hC : (C.baseChange g).IsAcyclic) :
    ∃ hDg : (D.baseChange g).IsAcyclic,
      ((SignType.sign ((D.baseChange ρ).signRefinedTorsion
          (completedBasis (fun i => ((f i).map (Int.cast : ℤ → ℝ)).mulVecLin)
            (fun i j m => (u i j m : ℝ)) hrank
            (fun i => (hρ i).symm ▸ intCast_units_ne_zero (d i)) (C := C.baseChange ρ)
            (D := D.baseChange ρ) hL hr (d_integralMap f hf ρ) hb)) : ℤ) : F) * hDg.torsion =
        ((SignType.sign ((C.baseChange ρ).signRefinedTorsion hb) : ℤ) : F) * hC.torsion := by
  have hnR := fun i => (hρ i).symm ▸ intCast_units_ne_zero (K := ℝ) (d i)
  have hnF := fun i => (hg i).symm ▸ intCast_units_ne_zero (K := F) (d i)
  have hDg := (isAcyclic_iff_completed (C := C.baseChange g) (D := D.baseChange g) _ _ hrank hnF
    hL hr (d_integralMap f hf g)).2 hC
  refine ⟨hDg, ?_⟩
  set σ : ℤˣ := (∏ i ∈ range (L + 1), d i ^ ((-1 : ℤ) ^ (i + 1))) *
    (-1) ^ (∑ i ∈ range (L + 1), r i * ∑ j ∈ range (i + 1), C.rank j) with hσ
  have hR := signRefinedTorsion_completed (C := C.baseChange ρ) (D := D.baseChange ρ)
    _ _ hrank hnR hL hr (d_integralMap f hf ρ) hD hev hb
  have hF := signRefinedTorsion_completed (C := C.baseChange g) (D := D.baseChange g)
    _ _ hrank hnF hL hr (d_integralMap f hf g) hD hev hC.homologyBasis
  have hbd : completedBasis (C := C.baseChange g) (D := D.baseChange g)
      (fun i => ((f i).map (Int.cast : ℤ → F)).mulVecLin) (fun i j m => (u i j m : F))
      hrank hnF hL hr (d_integralMap f hf g) hC.homologyBasis = hDg.homologyBasis :=
    hDg.homologyBasis_eq _
  rw [hbd] at hF
  simp only [hρ] at hR
  simp only [hg] at hF
  have hsg : ∀ (E : BasedChainComplex F) (hE : E.IsAcyclic),
      E.signRefinedTorsion hE.homologyBasis = hE.torsion := fun E hE => by
    simp [signRefinedTorsion, signExponent, betti_eq_zero hE, IsAcyclic.torsion]
  rw [hsg, hsg] at hF
  have hR' := hR.trans (congrArg (· * _) (intCast_units_prod_zpow _ d _ _).symm)
  have hF' := hF.trans (congrArg (· * _) (intCast_units_prod_zpow _ d _ _).symm)
  change _ = ((σ : ℤ) : ℝ) * _ at hR'
  change _ = ((σ : ℤ) : F) * _ at hF'
  rw [hR', hF']
  rcases Int.units_eq_one_or σ with h | h <;> simp [h, Left.sign_neg]

end BasedChainComplex

end Canon
