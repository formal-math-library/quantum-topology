import Canon.Other.Proofs.Lemmas.Manifold.Torsion.ChangeOfBases

/-!
# The torsion under a change of bases by scalars

The effect on the torsion of multiplying basis vectors by units, and on the sign-refined torsion
of reversing one class of a homology basis.
-/

noncomputable section

namespace Canon.BasedChainComplex

open Module

variable {F : Type*} [Field F] (C : BasedChainComplex F)

theorem le_length_of_betti {i : ℕ} (j : Fin (C.betti i)) : i ≤ C.length := by
  by_contra h
  have h0 := C.rank_eq_zero i (not_le.mp h)
  have h1 := C.rank_eq i
  have := j.2
  omega

variable {C} in
/-- Reversing one class of a basis of the homology reverses the torsion. -/
theorem torsion_of_neg_class {hb hb' : C.HomologyBasis} (i₀ : ℕ) (j₀ : Fin (C.betti i₀))
    (hne : ∀ i, i ≠ i₀ → hb' i = hb i) (hj : ∀ j, j ≠ j₀ → hb' i₀ j = hb i₀ j)
    (hneg : hb' i₀ j₀ = -hb i₀ j₀) : C.torsion hb' = -C.torsion hb := by
  classical
  rw [torsion_eq_prod_det_mul hb hb', ← neg_one_mul (C.torsion hb)]
  congr 1
  rw [Finset.prod_eq_single_of_mem i₀
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (C.le_length_of_betti j₀)))
    fun i _ hi => by rw [hne i hi, Basis.det_self, _root_.one_zpow]]
  have e : (hb' i₀ : Fin (C.betti i₀) → C.Homology i₀) =
      Function.update (hb i₀) j₀ ((-1 : F) • hb i₀ j₀) := by
    funext j
    rcases eq_or_ne j j₀ with rfl | hj' <;> simp_all
  rw [e, AlternatingMap.map_update_smul, Function.update_eq_self, Basis.det_self, smul_eq_mul,
    mul_one]
  rcases neg_one_pow_eq_or ℤ (i₀ + 1) with h | h <;> simp [h]

theorem signRefinedTorsion_of_neg_class {hb hb' : C.HomologyBasis} (i₀ : ℕ)
    (j₀ : Fin (C.betti i₀)) (hne : ∀ i, i ≠ i₀ → hb' i = hb i)
    (hj : ∀ j, j ≠ j₀ → hb' i₀ j = hb i₀ j) (hneg : hb' i₀ j₀ = -hb i₀ j₀) :
    C.signRefinedTorsion hb' = -C.signRefinedTorsion hb := by
  rw [signRefinedTorsion, signRefinedTorsion, torsion_of_neg_class i₀ j₀ hne hj hneg, mul_neg]

/-- The complex written in the bases whose vectors are multiplied by units. -/
def scale (u : ∀ i, Fin (C.rank i) → Fˣ) : BasedChainComplex F where
  length := C.length
  rank := C.rank
  rank_eq_zero := C.rank_eq_zero
  differential i := Matrix.of fun k j =>
    ((u i k)⁻¹ : Fˣ) * C.differential i k j * (u (i + 1) j : F)
  differential_mul i := by
    ext k j
    have h := congrFun (congrFun (C.differential_mul i) k) j
    simp only [Matrix.mul_apply, Matrix.zero_apply] at h ⊢
    have hterm : ∀ l, (((u i k)⁻¹ : Fˣ) * C.differential i k l * (u (i + 1) l : F)) *
        (((u (i + 1) l)⁻¹ : Fˣ) * C.differential (i + 1) l j * (u (i + 2) j : F))
        = ((u i k)⁻¹ : Fˣ) * (u (i + 2) j : F) *
          (C.differential i k l * C.differential (i + 1) l j) := fun l => by
      rw [Units.val_inv_eq_inv_val (u (i + 1) l)]
      field_simp
    simp only [Matrix.of_apply, hterm, ← Finset.mul_sum, h, mul_zero]

variable (u : ∀ i, Fin (C.rank i) → Fˣ)

/-- The change of coordinates to the scaled bases. -/
def scaleEquiv (i : ℕ) : C.Chains i ≃ₗ[F] (C.scale u).Chains i :=
  LinearEquiv.piCongrRight fun k => LinearEquiv.smulOfUnit (u i k)⁻¹

theorem d_scaleEquiv (i : ℕ) (x : C.Chains (i + 1)) :
    (C.scale u).d i (C.scaleEquiv u (i + 1) x) = C.scaleEquiv u i (C.d i x) := by
  funext k
  change ∑ j, ((u i k)⁻¹ : Fˣ) * C.differential i k j * (u (i + 1) j : F) *
      (((u (i + 1) j)⁻¹ : Fˣ) * x j) = ((u i k)⁻¹ : Fˣ) * ∑ j, C.differential i k j * x j
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Units.val_inv_eq_inv_val (u (i + 1) j)]
  field_simp

theorem isAcyclic_scale_iff : (C.scale u).IsAcyclic ↔ C.IsAcyclic :=
  (isAcyclic_iff_of_equiv (C.scaleEquiv u) (C.d_scaleEquiv u)).symm

variable {C u} in
/-- Multiplying basis vectors by units multiplies the torsion of an acyclic complex by their
alternating product. -/
theorem torsion_scale (h : C.IsAcyclic) (h' : (C.scale u).IsAcyclic) :
    h'.torsion
      = (∏ i ∈ Finset.range (C.length + 1), (∏ k, (u i k : F)) ^ ((-1 : ℤ) ^ i)) * h.torsion := by
  classical
  rw [IsAcyclic.torsion, IsAcyclic.torsion,
    ← h'.homologyBasis_eq (mapHomologyBasis _ (C.d_scaleEquiv u) h.homologyBasis),
    torsion_mapHomologyBasis (C.scaleEquiv u) (C.d_scaleEquiv u) h.homologyBasis (L := C.length)
      le_rfl le_rfl]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have hM : LinearMap.toMatrix' (castEndomorphism (C.scaleEquiv u) i)
      = Matrix.diagonal fun k => (((u i k)⁻¹ : Fˣ) : F) := by
    ext m j
    rw [LinearMap.toMatrix'_apply, Matrix.diagonal_apply]
    change ((u i m)⁻¹ : Fˣ) * (Pi.single j 1 : C.Chains i) m = _
    simp [Pi.single_apply]
  rw [← LinearMap.det_toMatrix', hM, Matrix.det_diagonal,
    Finset.prod_congr rfl fun k _ => Units.val_inv_eq_inv_val (u i k), Finset.prod_inv_distrib,
    inv_zpow', pow_succ, mul_neg_one, neg_neg]

end Canon.BasedChainComplex

end
