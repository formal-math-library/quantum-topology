import Canon.Surface.CoreCocycle

/-!
# Independence of the symplectic basis

Meyer's signature of two matrices does not change under conjugation by a symplectic matrix, and
two symplectic bases of the homology of a surface differ by one.  So the signature of two mapping
classes, and with it the core cocycle of the Casson invariant, does not depend on the symplectic
basis.

## Main results

* `Surface.homologySignature_eq_of_isSymplecticBasis`: Meyer's signature of two mapping classes is
  the same in any two symplectic bases.
* `Surface.coreCocycle_eq_of_isSymplecticBasis`: so is the core cocycle.
-/

open scoped Manifold ContDiff
open CategoryTheory AlgebraicTopology

noncomputable section

namespace Matrix

variable {l : Type*} [Fintype l] [DecidableEq l]

/-- A symplectic matrix keeps the standard form. -/
theorem meyerSymplecticForm_mulVec_symplectic (C : symplecticGroup l ℝ) (v w : l ⊕ l → ℝ) :
    meyerSymplecticForm l ((C : Matrix (l ⊕ l) (l ⊕ l) ℝ) *ᵥ v)
        ((C : Matrix (l ⊕ l) (l ⊕ l) ℝ) *ᵥ w) = meyerSymplecticForm l v w := by
  simp only [meyerSymplecticForm, toBilin'_apply']
  rw [mulVec_mulVec, dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, ← dotProduct_mulVec,
    Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, SymplecticGroup.mem_iff'.1 C.2]

/-- **Meyer's signature is invariant under conjugation by a symplectic matrix.** -/
theorem meyerSignature_conj_symplectic (A B C : symplecticGroup l ℝ) :
    meyerSignature (C * A * C⁻¹) (C * B * C⁻¹) = meyerSignature A B := by
  set c := symplecticToGL l C with hc
  set a := symplecticToGL l A with ha
  set b := symplecticToGL l B with hb
  let e : (l ⊕ l → ℝ) ≃ₗ[ℝ] (l ⊕ l → ℝ) :=
    LinearEquiv.ofLinearMap (Matrix.mulVecLin (c : Matrix (l ⊕ l) (l ⊕ l) ℝ))
      (Matrix.mulVecLin ((c⁻¹ : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ))
      (by rw [← mulVecLin_mul, Units.mul_inv, mulVecLin_one])
      (by rw [← mulVecLin_mul, Units.inv_mul, mulVecLin_one])
  have key : ∀ (M : GL (l ⊕ l) ℝ) (x : l ⊕ l → ℝ),
      ((c * M * c⁻¹ : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) *ᵥ e x =
        e ((M : Matrix (l ⊕ l) (l ⊕ l) ℝ) *ᵥ x) := by
    intro M x
    change _ *ᵥ ((c : Matrix (l ⊕ l) (l ⊕ l) ℝ) *ᵥ x) =
      (c : Matrix (l ⊕ l) (l ⊕ l) ℝ) *ᵥ _
    rw [mulVec_mulVec, mulVec_mulVec, Units.val_mul, Units.val_mul, mul_assoc, Units.inv_mul,
      mul_one]
  have hdom : ∀ p : (l ⊕ l → ℝ) × (l ⊕ l → ℝ),
      (e.prodCongr e) p ∈ meyerDomain (c * a * c⁻¹) (c * b * c⁻¹) ↔ p ∈ meyerDomain a b := by
    intro p
    simp only [meyerDomain, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, mulVecLin_apply, LinearEquiv.prodCongr_apply,
      sub_mulVec, one_mulVec]
    rw [show (c * a * c⁻¹)⁻¹ = c * a⁻¹ * c⁻¹ by group, key, key, ← map_sub, ← map_sub, ← map_add,
      LinearEquiv.map_eq_zero_iff]
  have hmap : (meyerDomain a b).map (e.prodCongr e).toLinearMap =
      meyerDomain (c * a * c⁻¹) (c * b * c⁻¹) := by
    ext q
    rw [Submodule.mem_map_equiv, ← hdom, LinearEquiv.apply_symm_apply]
  have he : (meyerPairing a b).toQuadraticMap.Equivalent
      (meyerPairing (c * a * c⁻¹) (c * b * c⁻¹)).toQuadraticMap :=
    ⟨{ toLinearEquiv := LinearEquiv.ofSubmodules (e.prodCongr e) _ _ hmap
       map_app' := fun p => by
        change meyerSymplecticForm l (e p.1.1 + e p.1.2)
            ((1 - ((c * b * c⁻¹ : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ)) *ᵥ e p.1.2) =
          meyerSymplecticForm l (p.1.1 + p.1.2)
            ((1 - (b : Matrix (l ⊕ l) (l ⊕ l) ℝ)) *ᵥ p.1.2)
        rw [sub_mulVec, sub_mulVec, one_mulVec, one_mulVec, key, ← map_sub, ← map_add]
        exact meyerSymplecticForm_mulVec_symplectic C _ _ }⟩
  rw [meyerSignature, meyerSignature, map_mul, map_mul, map_mul, map_mul, map_inv, ← hc, ← ha,
    ← hb, he.sigPos_eq, he.sigNeg_eq]

end Matrix

namespace Surface

/-- The intersection form is unique. -/
theorem isHomologyIntersectionForm_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]
    {o : Manifold.Orientation I S} {k : ℕ}
    {Q Q' : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
    (hQ : Manifold.IsHomologyIntersectionForm o Q)
    (hQ' : Manifold.IsHomologyIntersectionForm o Q') : Q = Q' := by
  obtain ⟨⟨μ, hμ, hcap⟩, hval⟩ := hQ
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  obtain ⟨α, hα⟩ := hcap x
  obtain ⟨β, hβ⟩ := hcap y
  rw [hval μ α β x y hμ hα hβ, hQ'.2 μ α β x y hμ hα hβ]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type} [TopologicalSpace S] [ChartedSpace H S]
  {g : ℕ}
  {b b' : Module.Basis (Fin g ⊕ Fin g) ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}

omit [FiniteDimensional ℝ E] in
/-- The matrix from one symplectic basis to another is symplectic. -/
theorem toMatrix_mem_symplecticGroup_of_isSymplecticBasis [IsManifold I 1 S]
    {o : Manifold.Orientation I S} (hb : IsSymplecticBasis o b) (hb' : IsSymplecticBasis o b') :
    b'.toMatrix b ∈ Matrix.symplecticGroup (Fin g) ℤ := by
  obtain ⟨Q, hQ, hv⟩ := hb
  obtain ⟨Q', hQ', hv'⟩ := hb'
  obtain rfl := isHomologyIntersectionForm_eq hQ hQ'
  have h : LinearMap.BilinForm.toMatrix b Q = -Matrix.J (Fin g) ℤ := by
    ext i j; rw [LinearMap.BilinForm.toMatrix_apply, hv]; rfl
  have h' : LinearMap.BilinForm.toMatrix b' Q = -Matrix.J (Fin g) ℤ := by
    ext i j; rw [LinearMap.BilinForm.toMatrix_apply, hv']; rfl
  have e := LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b' b Q
  rw [h, h', Matrix.mul_neg, Matrix.neg_mul, neg_inj] at e
  exact SymplecticGroup.mem_iff'.2 e

/-- **Meyer's signature of two mapping classes does not depend on the symplectic basis.** -/
theorem homologySignature_eq_of_isSymplecticBasis [IsManifold I 1 S]
    {o : Manifold.Orientation I S} (hb : IsSymplecticBasis o b) (hb' : IsSymplecticBasis o b')
    (p : HomeoMod o (∅ : Set S) × HomeoMod o (∅ : Set S)) :
    HomeoMod.homologySignature o b p = HomeoMod.homologySignature o b' p := by
  have hP : (b'.toMatrix b).map (Int.castRingHom ℝ) ∈ Matrix.symplecticGroup (Fin g) ℝ := by
    have hJ : (Matrix.J (Fin g) ℤ).map (Int.castRingHom ℝ) = Matrix.J (Fin g) ℝ := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, Matrix.one_apply]
    have h := congrArg (Int.castRingHom ℝ).mapMatrix
      (SymplecticGroup.mem_iff.1 (toMatrix_mem_symplecticGroup_of_isSymplecticBasis hb hb'))
    rw [map_mul, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
      RingHom.mapMatrix_apply, Matrix.transpose_map, hJ] at h
    exact SymplecticGroup.mem_iff.2 h
  set C : Matrix.symplecticGroup (Fin g) ℝ := ⟨_, hP⟩ with hC
  have key : ∀ φ : HomeoMod o (∅ : Set S), realHomologyMatrix o b' φ =
      Matrix.symplecticToGL (Fin g) C * realHomologyMatrix o b φ *
        (Matrix.symplecticToGL (Fin g) C)⁻¹ := by
    intro φ
    rw [eq_mul_inv_iff_mul_eq]
    refine Units.ext ?_
    change (LinearMap.toMatrix b' b' (HomeoMod.homologyAction o φ)).map (Int.castRingHom ℝ) *
        (b'.toMatrix b).map (Int.castRingHom ℝ) =
      (b'.toMatrix b).map (Int.castRingHom ℝ) *
        (LinearMap.toMatrix b b (HomeoMod.homologyAction o φ)).map (Int.castRingHom ℝ)
    rw [← Matrix.map_mul, ← Matrix.map_mul, basis_toMatrix_mul_linearMap_toMatrix,
      linearMap_toMatrix_mul_basis_toMatrix]
  have hmem : ∀ φ : HomeoMod o (∅ : Set S),
      ((realHomologyMatrix o b' φ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) ∈
          Matrix.symplecticGroup (Fin g) ℝ) ↔
        ((realHomologyMatrix o b φ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) ∈
          Matrix.symplecticGroup (Fin g) ℝ) := by
    intro φ
    constructor <;> intro h
    · have hx : realHomologyMatrix o b φ = (Matrix.symplecticToGL (Fin g) C)⁻¹ *
          realHomologyMatrix o b' φ * Matrix.symplecticToGL (Fin g) C := by rw [key]; group
      rw [hx, ← map_inv]
      exact mul_mem (mul_mem (C⁻¹).2 h) C.2
    · rw [key, ← map_inv]
      exact mul_mem (mul_mem C.2 h) (C⁻¹).2
  obtain ⟨φ, ψ⟩ := p
  unfold HomeoMod.homologySignature
  by_cases h : (realHomologyMatrix o b φ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) ∈
        Matrix.symplecticGroup (Fin g) ℝ ∧
      (realHomologyMatrix o b ψ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) ∈
        Matrix.symplecticGroup (Fin g) ℝ
  · rw [dif_pos h, dif_pos ⟨(hmem φ).2 h.1, (hmem ψ).2 h.2⟩,
      ← Matrix.meyerSignature_conj_symplectic ⟨_, h.1⟩ ⟨_, h.2⟩ C]
    congr 1 <;> refine Subtype.ext ?_ <;> simp only [key, ← map_inv] <;> rfl
  · rw [dif_neg h, dif_neg fun h' => h ⟨(hmem φ).1 h'.1, (hmem ψ).1 h'.2⟩]

/-- **The core cocycle does not depend on the symplectic basis.** -/
theorem coreCocycle_eq_of_isSymplecticBasis [IsManifold I ∞ S] {o : Manifold.Orientation I S}
    {Q : LinearMap.BilinForm ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
    (hQ : Manifold.IsHomologyIntersectionForm o Q)
    (hb : IsSymplecticBasis o b) (hb' : IsSymplecticBasis o b')
    (k : groupCohomology.cocycles₁
      (Rep.of ((HomeoMod.homologyAction o).comp (Mod.toHomeoMod o (∅ : Set S))))) :
    coreCocycle o hQ hb k = coreCocycle o hQ hb' k := by
  funext p
  rw [coreCocycle, coreCocycle, homologySignature_eq_of_isSymplecticBasis hb hb']

end Surface

end
