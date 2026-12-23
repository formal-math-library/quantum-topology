/-
The torsion of twisted exact augmented complexes in bases of given classes.
-/
import Canon.Lemmas.Torsion.ExactBlocksIso

/-!
# Classes in degrees one and two

Let the homology of the blocks of two exact augmented complexes over a ring live in degrees one
and two, and let a chain map carry the given cycles of one to scalar multiples of those of the
other, the two scalars of a cycle differing at most by a sign.  Then the torsions in the bases of
these cycles have the same square.

* `Torsion.homologyMap_homologyπ_eq_smul`: the image of a class.
* `Torsion.exists_basis_of_bijective`: classes with multiples of a basis as images form a basis.
* `Torsion.torsion_sq_eq_of_classes`: the torsions.
* `Torsion.exists_homology_basis_of_classes`: the classes form a basis.
-/

open CategoryTheory Matrix

namespace Torsion

universe u

/-- A chain map carries a class to a multiple of another if it does so up to a boundary. -/
theorem homologyMap_homologyπ_eq_smul {F : Type u} [Field F] {C C' : ChainComplex (ModuleCat F) ℕ}
    (f : C' ⟶ C) (i : ℕ) (z : C'.cycles i) (y : C.cycles i) (r : F) (w : C.X (i + 1))
    (hw : (C.d (i + 1) i).hom w =
      (f.f i).hom ((C'.iCycles i).hom z) - r • (C.iCycles i).hom y) :
    (HomologicalComplex.homologyMap f i).hom ((C'.homologyπ i).hom z) =
      r • (C.homologyπ i).hom y := by
  rw [← homologyπ_cyclesMap_apply, ← map_smul, ← sub_eq_zero, ← map_sub]
  refine (homologyπ_eq_zero_iff C i _).2 ⟨w, ?_⟩
  rw [map_sub, map_smul, iCycles_cyclesMap_apply, hw]

/-- Vectors that a bijection carries to non-zero multiples of a basis form a basis. -/
theorem exists_basis_of_bijective {F : Type u} [Field F] {V W : Type*} [AddCommGroup V]
    [Module F V] [AddCommGroup W] [Module F W] (g : V →ₗ[F] W) (hg : Function.Bijective g)
    {κ : Type*} (b : Module.Basis κ F W) (x : κ → V) (w : κ → F) (hw : ∀ j, w j ≠ 0)
    (hx : ∀ j, g (x j) = w j • b j) : ∃ b' : Module.Basis κ F V, ⇑b' = x := by
  refine ⟨(b.unitsSMul fun j => Units.mk0 (w j) (hw j)).map
    (LinearEquiv.ofBijective g hg).symm, funext fun j => ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.unitsSMul_apply, LinearEquiv.symm_apply_eq]
  exact (hx j).symm

variable {Λ : Type*} [Ring Λ] {F : Type} [Field F] {k : ℕ}
  (Φ : Λ →+* Matrix (Fin k) (Fin k) F) (Ψ : Λ →+* Matrix (Fin k) (Fin k) GaussianInt)
  (φ : GaussianInt →+* F) (Q : Matrix (Fin k) (Fin k) F)

/-- **The torsions in bases of corresponding classes have the same square.** -/
theorem torsion_sq_eq_of_classes {c : Fin k → Bool} (hΨ : ∀ x, IsParityTriangular c c (Ψ x))
    (hQ : ∀ x, (Ψ x).map φ * Q = Q * Φ x) (hdet : Q.det = 1 ∨ Q.det = -1) (ε : Λ →+* ℤ)
    {ι ι' : ℕ → Type} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] [∀ n, Fintype (ι' n)]
    [∀ n, DecidableEq (ι' n)] {D : ∀ n, Matrix (ι n) (ι (n + 1)) Λ}
    {D' : ∀ n, Matrix (ι' n) (ι' (n + 1)) Λ} (hD : IsAugmentedExact ε D)
    (hD' : IsAugmentedExact ε D') (f : ∀ n, Matrix (ι n) (ι' n) Λ)
    (hf : ∀ n, D n * f (n + 1) = f n * D' n) (hf0 : ∀ q, ∑ p, ε (f 0 p q) = 1) {N N' : ℕ → ℕ}
    (e : ∀ n, ι n × Fin k ≃ Fin (N n)) (e' : ∀ n, ι' n × Fin k ≃ Fin (N' n)) {n : ℕ}
    (h : ∀ i, Module.Basis (Fin (if i = 1 ∨ i = 2 then n else 0)) F ((matrixComplex
      (fun n => Matrix.comp _ _ _ _ F ((D n).map Φ))
      (comp_map_mul_eq_zero Φ D hD.mul_succ)).homology i))
    (h' : ∀ i, Module.Basis (Fin (if i = 1 ∨ i = 2 then n else 0)) F ((matrixComplex
      (fun n => Matrix.comp _ _ _ _ F ((D' n).map Φ))
      (comp_map_mul_eq_zero Φ D' hD'.mul_succ)).homology i))
    (y₁ : Fin n → (matrixComplex (fun n => Matrix.comp _ _ _ _ F ((D n).map Φ))
      (comp_map_mul_eq_zero Φ D hD.mul_succ)).cycles 1)
    (y₂ : Fin n → (matrixComplex (fun n => Matrix.comp _ _ _ _ F ((D n).map Φ))
      (comp_map_mul_eq_zero Φ D hD.mul_succ)).cycles 2)
    (z₁ : Fin n → (matrixComplex (fun n => Matrix.comp _ _ _ _ F ((D' n).map Φ))
      (comp_map_mul_eq_zero Φ D' hD'.mul_succ)).cycles 1)
    (z₂ : Fin n → (matrixComplex (fun n => Matrix.comp _ _ _ _ F ((D' n).map Φ))
      (comp_map_mul_eq_zero Φ D' hD'.mul_succ)).cycles 2)
    (Y₁ : Fin n → ι 1 × Fin k → F) (Y₂ : Fin n → ι 2 × Fin k → F)
    (Z₁ : Fin n → ι' 1 × Fin k → F) (Z₂ : Fin n → ι' 2 × Fin k → F)
    (hy₁' : ∀ j, ((matrixComplex _ (comp_map_mul_eq_zero Φ D hD.mul_succ)).iCycles 1).hom (y₁ j) =
      Y₁ j)
    (hy₂' : ∀ j, ((matrixComplex _ (comp_map_mul_eq_zero Φ D hD.mul_succ)).iCycles 2).hom (y₂ j) =
      Y₂ j)
    (hz₁' : ∀ j, ((matrixComplex _ (comp_map_mul_eq_zero Φ D' hD'.mul_succ)).iCycles 1).hom (z₁ j) =
      Z₁ j)
    (hz₂' : ∀ j, ((matrixComplex _ (comp_map_mul_eq_zero Φ D' hD'.mul_succ)).iCycles 2).hom (z₂ j) =
      Z₂ j)
    (hy₁ : ∀ j, ((matrixComplex _ (comp_map_mul_eq_zero Φ D hD.mul_succ)).homologyπ 1).hom (y₁ j) =
      h 1 (Fin.cast (by simp) j))
    (hy₂ : ∀ j, ((matrixComplex _ (comp_map_mul_eq_zero Φ D hD.mul_succ)).homologyπ 2).hom (y₂ j) =
      h 2 (Fin.cast (by simp) j))
    (hz₁ : ∀ j, ((matrixComplex _ (comp_map_mul_eq_zero Φ D' hD'.mul_succ)).homologyπ 1).hom
      (z₁ j) = h' 1 (Fin.cast (by simp) j))
    (hz₂ : ∀ j, ((matrixComplex _ (comp_map_mul_eq_zero Φ D' hD'.mul_succ)).homologyπ 2).hom
      (z₂ j) = h' 2 (Fin.cast (by simp) j))
    (s s' : Fin n → F) (hs : ∀ j, s j ≠ 0) (hs' : ∀ j, s' j = s j ∨ s' j = -s j)
    (h₁ : ∀ j, ∃ w : ι 2 × Fin k → F, Matrix.comp _ _ _ _ F ((D 1).map Φ) *ᵥ w =
      Matrix.comp _ _ _ _ F ((f 1).map Φ) *ᵥ Z₁ j - s j • Y₁ j)
    (h₂ : ∀ j, ∃ w : ι 3 × Fin k → F, Matrix.comp _ _ _ _ F ((D 2).map Φ) *ᵥ w =
      Matrix.comp _ _ _ _ F ((f 2).map Φ) *ᵥ Z₂ j - s' j • Y₂ j)
    (m : ℕ) (hm2 : 2 ≤ m) (hm : ∀ i, m < i → IsEmpty (ι i)) (hm' : ∀ i, m < i → IsEmpty (ι' i)) :
    torsion _ (matrixBasis (fun n => Matrix.comp _ _ _ _ F ((D' n).map Φ))
        (comp_map_mul_eq_zero Φ D' hD'.mul_succ) e') h' ^ 2 =
      torsion _ (matrixBasis (fun n => Matrix.comp _ _ _ _ F ((D n).map Φ))
        (comp_map_mul_eq_zero Φ D hD.mul_succ) e) h ^ 2 := by
  classical
  let v : ∀ i, Fin (if i = 1 ∨ i = 2 then n else 0) → F := fun i j =>
    if hi : i = 1 ∨ i = 2 then (if i = 1 then s else s') (Fin.cast (if_pos hi) j) else 1
  have key := exists_torsion_sq_eq_of_isAugmentedExact Φ Ψ φ Q hΨ hQ hdet ε hD hD' f hf hf0 e e' h
    h' (fun i => diagonal (v i)) ?_ m hm hm'
  · rw [key, mul_pow]
    have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.range (m + 1) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_range]
      omega
    have hone : ∀ i ∈ Finset.range (m + 1), i ∉ ({1, 2} : Finset ℕ) →
        (diagonal (v i)).det ^ ((-1 : ℤ) ^ (i + 1)) = 1 := fun i _ hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      simp [v, hi]
    have hv1 : (diagonal (v 1)).det = ∏ j, s j := by
      rw [det_diagonal]
      exact Fintype.prod_equiv (finCongr (by simp)) _ _ fun j => by simp [v]
    have hv2 : (diagonal (v 2)).det = ∏ j, s' j := by
      rw [det_diagonal]
      exact Fintype.prod_equiv (finCongr (by simp)) _ _ fun j => by simp [v]
    have hsq : (∏ j, s' j) ^ 2 = (∏ j, s j) ^ 2 := by
      rw [← Finset.prod_pow, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun j _ => by rcases hs' j with e | e <;> simp [e]
    rw [← Finset.prod_subset hsub hone, Finset.prod_pair (by decide), hv1, hv2]
    norm_num
    rw [mul_pow, inv_pow, hsq, mul_inv_cancel₀ (pow_ne_zero 2
      (Finset.prod_ne_zero_iff.2 fun j _ => hs j)), one_mul]
  · intro i j
    rw [Finset.sum_eq_single j (fun l _ hl => by rw [diagonal_apply_ne _ hl, zero_smul])
      (fun hn => absurd (Finset.mem_univ j) hn), diagonal_apply_eq]
    by_cases hi : i = 1 ∨ i = 2
    · rcases hi with rfl | rfl
      · obtain ⟨j, rfl⟩ : ∃ j' : Fin n, Fin.cast (by simp) j' = j :=
          ⟨Fin.cast (by simp) j, Fin.ext rfl⟩
        obtain ⟨w, hw⟩ := h₁ j
        rw [← hz₁ j, ← hy₁ j, show v 1 (Fin.cast (by simp) j) = s j by simp [v]]
        refine homologyMap_homologyπ_eq_smul _ 1 _ _ _ w ?_
        rw [hy₁', hz₁']
        exact (matrixComplex_d_apply (fun n => Matrix.comp _ _ _ _ F ((D n).map Φ))
          (comp_map_mul_eq_zero Φ D hD.mul_succ) 1 w).trans hw
      · obtain ⟨j, rfl⟩ : ∃ j' : Fin n, Fin.cast (by simp) j' = j :=
          ⟨Fin.cast (by simp) j, Fin.ext rfl⟩
        obtain ⟨w, hw⟩ := h₂ j
        rw [← hz₂ j, ← hy₂ j, show v 2 (Fin.cast (by simp) j) = s' j by simp [v]]
        refine homologyMap_homologyπ_eq_smul _ 2 _ _ _ w ?_
        rw [hy₂', hz₂']
        exact (matrixComplex_d_apply (fun n => Matrix.comp _ _ _ _ F ((D n).map Φ))
          (comp_map_mul_eq_zero Φ D hD.mul_succ) 2 w).trans hw
    · exact (Fin.cast (if_neg hi) j).elim0

omit φ Ψ Q in
/-- **Classes carried to non-zero multiples of a basis form a basis.** -/
theorem exists_homology_basis_of_classes (ε : Λ →+* ℤ) {ι ι' : ℕ → Type} [∀ n, Fintype (ι n)]
    [∀ n, DecidableEq (ι n)] [∀ n, Fintype (ι' n)] [∀ n, DecidableEq (ι' n)]
    {D : ∀ n, Matrix (ι n) (ι (n + 1)) Λ} {D' : ∀ n, Matrix (ι' n) (ι' (n + 1)) Λ}
    (hD : IsAugmentedExact ε D) (hD' : IsAugmentedExact ε D') (f : ∀ n, Matrix (ι n) (ι' n) Λ)
    (hf : ∀ n, D n * f (n + 1) = f n * D' n) (hf0 : ∀ q, ∑ p, ε (f 0 p q) = 1) {n : ℕ}
    (h : ∀ i, Module.Basis (Fin (if i = 1 ∨ i = 2 then n else 0)) F ((matrixComplex
      (fun n => Matrix.comp _ _ _ _ F ((D n).map Φ))
      (comp_map_mul_eq_zero Φ D hD.mul_succ)).homology i))
    (y₁ : Fin n → (matrixComplex (fun n => Matrix.comp _ _ _ _ F ((D n).map Φ))
      (comp_map_mul_eq_zero Φ D hD.mul_succ)).cycles 1)
    (y₂ : Fin n → (matrixComplex (fun n => Matrix.comp _ _ _ _ F ((D n).map Φ))
      (comp_map_mul_eq_zero Φ D hD.mul_succ)).cycles 2)
    (z₁ : Fin n → (matrixComplex (fun n => Matrix.comp _ _ _ _ F ((D' n).map Φ))
      (comp_map_mul_eq_zero Φ D' hD'.mul_succ)).cycles 1)
    (z₂ : Fin n → (matrixComplex (fun n => Matrix.comp _ _ _ _ F ((D' n).map Φ))
      (comp_map_mul_eq_zero Φ D' hD'.mul_succ)).cycles 2)
    (Y₁ : Fin n → ι 1 × Fin k → F) (Y₂ : Fin n → ι 2 × Fin k → F)
    (Z₁ : Fin n → ι' 1 × Fin k → F) (Z₂ : Fin n → ι' 2 × Fin k → F)
    (hy₁' : ∀ j, ((matrixComplex _ (comp_map_mul_eq_zero Φ D hD.mul_succ)).iCycles 1).hom (y₁ j) =
      Y₁ j)
    (hy₂' : ∀ j, ((matrixComplex _ (comp_map_mul_eq_zero Φ D hD.mul_succ)).iCycles 2).hom (y₂ j) =
      Y₂ j)
    (hz₁' : ∀ j, ((matrixComplex _ (comp_map_mul_eq_zero Φ D' hD'.mul_succ)).iCycles 1).hom (z₁ j) =
      Z₁ j)
    (hz₂' : ∀ j, ((matrixComplex _ (comp_map_mul_eq_zero Φ D' hD'.mul_succ)).iCycles 2).hom (z₂ j) =
      Z₂ j)
    (hy₁ : ∀ j, ((matrixComplex _ (comp_map_mul_eq_zero Φ D hD.mul_succ)).homologyπ 1).hom (y₁ j) =
      h 1 (Fin.cast (by simp) j))
    (hy₂ : ∀ j, ((matrixComplex _ (comp_map_mul_eq_zero Φ D hD.mul_succ)).homologyπ 2).hom (y₂ j) =
      h 2 (Fin.cast (by simp) j))
    (s s' : Fin n → F) (hs : ∀ j, s j ≠ 0) (hs' : ∀ j, s' j ≠ 0)
    (h₁ : ∀ j, ∃ w : ι 2 × Fin k → F, Matrix.comp _ _ _ _ F ((D 1).map Φ) *ᵥ w =
      Matrix.comp _ _ _ _ F ((f 1).map Φ) *ᵥ Z₁ j - s j • Y₁ j)
    (h₂ : ∀ j, ∃ w : ι 3 × Fin k → F, Matrix.comp _ _ _ _ F ((D 2).map Φ) *ᵥ w =
      Matrix.comp _ _ _ _ F ((f 2).map Φ) *ᵥ Z₂ j - s' j • Y₂ j) :
    ∃ h' : ∀ i, Module.Basis (Fin (if i = 1 ∨ i = 2 then n else 0)) F ((matrixComplex
      (fun n => Matrix.comp _ _ _ _ F ((D' n).map Φ))
      (comp_map_mul_eq_zero Φ D' hD'.mul_succ)).homology i),
      (∀ j, ((matrixComplex _ (comp_map_mul_eq_zero Φ D' hD'.mul_succ)).homologyπ 1).hom (z₁ j) =
        h' 1 (Fin.cast (by simp) j)) ∧
      ∀ j, ((matrixComplex _ (comp_map_mul_eq_zero Φ D' hD'.mul_succ)).homologyπ 2).hom (z₂ j) =
        h' 2 (Fin.cast (by simp) j) := by
  classical
  have hg := bijective_homologyMap_of_isAugmentedExact Φ ε hD hD' f hf hf0
  obtain ⟨b₁, hb₁⟩ := exists_basis_of_bijective _ (hg 1) (h 1)
    (fun l => ((matrixComplex _ (comp_map_mul_eq_zero Φ D' hD'.mul_succ)).homologyπ 1).hom
      (z₁ (Fin.cast (by simp) l))) (fun l => s (Fin.cast (by simp) l)) (fun l => hs _) fun l => by
    obtain ⟨j, rfl⟩ : ∃ j' : Fin n, Fin.cast (by simp) j' = l :=
      ⟨Fin.cast (by simp) l, Fin.ext rfl⟩
    obtain ⟨w, hw⟩ := h₁ j
    rw [← hy₁ j]
    refine homologyMap_homologyπ_eq_smul _ 1 (z₁ j) (y₁ j) (s j) w ?_
    rw [hy₁', hz₁']
    exact (matrixComplex_d_apply (fun n => Matrix.comp _ _ _ _ F ((D n).map Φ))
      (comp_map_mul_eq_zero Φ D hD.mul_succ) 1 w).trans hw
  obtain ⟨b₂, hb₂⟩ := exists_basis_of_bijective _ (hg 2) (h 2)
    (fun l => ((matrixComplex _ (comp_map_mul_eq_zero Φ D' hD'.mul_succ)).homologyπ 2).hom
      (z₂ (Fin.cast (by simp) l))) (fun l => s' (Fin.cast (by simp) l)) (fun l => hs' _) fun l => by
    obtain ⟨j, rfl⟩ : ∃ j' : Fin n, Fin.cast (by simp) j' = l :=
      ⟨Fin.cast (by simp) l, Fin.ext rfl⟩
    obtain ⟨w, hw⟩ := h₂ j
    rw [← hy₂ j]
    refine homologyMap_homologyπ_eq_smul _ 2 (z₂ j) (y₂ j) (s' j) w ?_
    rw [hy₂', hz₂']
    exact (matrixComplex_d_apply (fun n => Matrix.comp _ _ _ _ F ((D n).map Φ))
      (comp_map_mul_eq_zero Φ D hD.mul_succ) 2 w).trans hw
  refine ⟨Function.update (Function.update
    (fun i => (h i).map (LinearEquiv.ofBijective _ (hg i)).symm) 1 b₁) 2 b₂, fun j => ?_,
    fun j => ?_⟩
  · rw [Function.update_of_ne (by decide), Function.update_self, hb₁]
    simp
  · rw [Function.update_self, hb₂]
    simp

end Torsion
