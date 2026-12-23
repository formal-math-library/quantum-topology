import Canon.LinearAlgebraicGroup.Basic.Sanity
import Canon.NumberTheory.Automorphic.LocallySymmetric.Langlands
import Canon.NumberTheory.Automorphic.LocallySymmetric.Neat.Sanity
import Canon.Lemmas.LinearAlgebraicGroup.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

noncomputable section

open CategoryTheory TensorProduct LinearAlgebraicGroup LocallySymmetricNeat.Sanity
open scoped Matrix Polynomial LaurentPolynomial

namespace ComplementaryLemmas.LanglandsDecomposition

section General

/-- The unipotent radical consists of unipotent matrices. -/
theorem isUnipotent_of_mem_unipotentRadical :
    ∀ {N : ℕ} {G L : LinearAlgebraicGroup N} {K : MaximalCompactSubgroup (G.points ℝ)}
      {P : Subgroup (G.points ℝ)} (D : G.LanglandsDecomposition K P L) {u : G.points ℝ},
        u ∈ D.unipotentRadical → IsUnipotent ((u : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) := by
  rintro _ _ _ _ _ D _ ⟨p, hp, rfl⟩
  exact D.isUnipotent p hp

variable {N : ℕ} {G L : LinearAlgebraicGroup N} {K : MaximalCompactSubgroup (G.points ℝ)}
  {P : Subgroup (G.points ℝ)} (D : G.LanglandsDecomposition K P L)

/-- Every element of the parabolic subgroup is a product `u a m` in exactly one way. -/
theorem existsUnique_factors {p : G.points ℝ} (hp : p ∈ P) :
    ∃! x : D.unipotentRadical × D.splitPart × D.reductivePart,
      (x.1 : G.points ℝ) * x.2.1 * x.2.2 = p := by
  set q : P := ⟨p, hp⟩ with hq
  set a : L.splitComponent := D.splitProj (D.levi q) with ha
  have hm : (a : L.points ℝ)⁻¹ * D.levi q ∈ L.sqCharacterKernel := by
    rw [← D.splitProj_eq_one, map_mul, map_inv, D.splitProj_coe, ← ha, inv_mul_cancel]
  have hu : q * (D.lift (D.levi q))⁻¹ ∈ D.levi.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, D.levi_lift, mul_inv_cancel]
  refine ⟨⟨⟨_, Subgroup.mem_map_of_mem P.subtype hu⟩,
    ⟨_, Subgroup.mem_map_of_mem (P.subtype.comp D.lift) a.2⟩,
    ⟨_, Subgroup.mem_map_of_mem (P.subtype.comp D.lift) hm⟩⟩, ?_, ?_⟩
  · change P.subtype (q * (D.lift (D.levi q))⁻¹) * P.subtype (D.lift a) *
      P.subtype (D.lift ((a : L.points ℝ)⁻¹ * D.levi q)) = P.subtype q
    rw [mul_assoc, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel_left, inv_mul_cancel_right]
  · rintro ⟨⟨_, u, hu', rfl⟩, ⟨_, b, hb, rfl⟩, ⟨_, m, hm', rfl⟩⟩ h
    have h' : u * D.lift b * D.lift m = q := Subtype.ext h
    have hl : D.levi q = b * m := by
      rw [← h', map_mul, map_mul, D.levi_lift, D.levi_lift, MonoidHom.mem_ker.1 hu', one_mul]
    have hab : (a : L.points ℝ) = b := by
      rw [ha, hl, map_mul, (D.splitProj_eq_one m).2 hm', mul_one]
      exact congrArg Subtype.val (D.splitProj_coe ⟨b, hb⟩)
    have hmm : m = (a : L.points ℝ)⁻¹ * D.levi q := by rw [hl, hab, inv_mul_cancel_left]
    have huu : u = q * (D.lift (D.levi q))⁻¹ := by
      rw [hl, ← h', map_mul, mul_assoc u, mul_inv_cancel_right]
    refine Prod.ext (Subtype.ext (congrArg P.subtype huu)) (Prod.ext (Subtype.ext ?_)
      (Subtype.ext ?_))
    · exact congrArg (P.subtype.comp D.lift) hab.symm
    · exact congrArg (P.subtype.comp D.lift) hmm

/-- The elements of the maximal compact subgroup that lie in the parabolic subgroup lie in its
reductive part. -/
theorem inf_le_reductivePart : K.toSubgroup ⊓ P ≤ D.reductivePart := by
  rintro p ⟨hK, hP⟩
  obtain ⟨m, hm, h⟩ := D.inf_le ⟨p, hP⟩ hK
  exact ⟨m, hm, congrArg Subtype.val h⟩

end General

/-- The diagonal matrices with invertible entries. -/
def diagonalMatrix (A : Type) [CommRing A] : (Fin 2 → Aˣ) →* GL (Fin 2) A :=
  (Units.map (Matrix.diagonalRingHom (Fin 2) A).toMonoidHom).comp
    (MulEquiv.piUnits (M := fun _ : Fin 2 => A)).symm.toMonoidHom

theorem coe_diagonalMatrix {A : Type} [CommRing A] (d : Fin 2 → Aˣ) :
    (diagonalMatrix A d : Matrix (Fin 2) (Fin 2) A) = Matrix.diagonal fun i => (d i : A) :=
  rfl

/-- An invertible matrix of size two without entries off the diagonal has a diagonal inverse. -/
theorem inv_apply_eq_zero {A : Type} [CommRing A] {g : GL (Fin 2) A}
    (h : ∀ i j, i ≠ j → (g : Matrix (Fin 2) (Fin 2) A) i j = 0) (i j : Fin 2) (hij : i ≠ j) :
    ((g⁻¹ : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) i j = 0 := by
  have h01 := h 0 1 zero_ne_one
  have h10 := h 1 0 one_ne_zero
  rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp_all

/-- The diagonal torus of `GL₂`. -/
def diagonalTorus : LinearAlgebraicGroup 2 where
  eqns := {f | ∃ i j, i ≠ j ∧ f = MvPolynomial.X (i, j)}
  isSubgroup A _ _ := by
    refine ⟨{ carrier := {g | ∀ i j, i ≠ j → (g : Matrix (Fin 2) (Fin 2) A) i j = 0}
              one_mem' := fun i j hij => Matrix.one_apply_ne hij
              mul_mem' := ?_
              inv_mem' := fun h => inv_apply_eq_zero h }, fun g => ?_⟩
    · intro a b ha hb i j hij
      have hi : ∀ k, a.1 i k * b.1 k j = 0 := by
        intro k
        by_cases hk : i = k
        · rw [hb k j (hk ▸ hij), mul_zero]
        · rw [ha i k hk, zero_mul]
      rw [Units.val_mul, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ => hi k
    · constructor
      · rintro h f ⟨i, j, hij, rfl⟩
        rw [MvPolynomial.aeval_X]
        exact h i j hij
      · intro h i j hij
        have := h _ ⟨i, j, hij, rfl⟩
        rwa [MvPolynomial.aeval_X] at this

theorem mem_diagonalTorus {A : Type} [CommRing A] [Algebra ℚ A] {g : GL (Fin 2) A} :
    g ∈ diagonalTorus.points A ↔
      ∀ i j, i ≠ j → (g : Matrix (Fin 2) (Fin 2) A) i j = 0 := by
  constructor
  · intro h i j hij
    have := h _ ⟨i, j, hij, rfl⟩
    rwa [MvPolynomial.aeval_X] at this
  · rintro h f ⟨i, j, hij, rfl⟩
    rw [MvPolynomial.aeval_X]
    exact h i j hij

/-- The isomorphism of `ℚ ⊗ A` with `A` is natural in the algebra `A`. -/
theorem lid_map {A B : CommAlgCat.{0} ℚ} (f : A ⟶ B) (x : ℚ ⊗[ℚ] A) :
    Algebra.TensorProduct.lid ℚ B (Algebra.TensorProduct.map (AlgHom.id ℚ ℚ) f.hom x) =
      f.hom (Algebra.TensorProduct.lid ℚ A x) := by
  have h : (Algebra.TensorProduct.lid ℚ B).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id ℚ ℚ) f.hom) =
        f.hom.comp (Algebra.TensorProduct.lid ℚ A).toAlgHom := by
    ext
    simp
  exact DFunLike.congr_fun h x

/-- The diagonal matrix with the entries `t` and `1`. -/
def firstDiagonal (A : Type) [CommRing A] : Aˣ →* GL (Fin 2) A :=
  (diagonalMatrix A).comp (MonoidHom.mulSingle (fun _ => Aˣ) 0)

theorem coe_firstDiagonal {A : Type} [CommRing A] (t : Aˣ) :
    (firstDiagonal A t : Matrix (Fin 2) (Fin 2) A) = !![(t : A), 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [firstDiagonal, coe_diagonalMatrix]

/-- The cocharacter `t ↦ diag(t, 1)` of `GL₂`. -/
def firstCocharacter : AlgebraicTorus.weilRestrictionGm (F := ℚ) ℚ ⋙
    forget₂ CommGrpCat GrpCat ⟶ (glGroup 2).toGroupFunctor where
  app A := GrpCat.ofHom (((firstDiagonal A).comp
    (Units.map (Algebra.TensorProduct.lid ℚ A : ℚ ⊗[ℚ] A →* A))).codRestrict
      ((glGroup 2).points A) fun _ => mem_glGroup _ _)
  naturality A B f := by
    refine GrpCat.hom_ext (MonoidHom.ext fun t => Subtype.ext (Units.ext ?_))
    change (firstDiagonal B (Units.map (Algebra.TensorProduct.lid ℚ B : ℚ ⊗[ℚ] B →* B)
        (Units.map (Algebra.TensorProduct.map (AlgHom.id ℚ ℚ) f.hom : ℚ ⊗[ℚ] A →* ℚ ⊗[ℚ] B)
          t)) : Matrix (Fin 2) (Fin 2) B) =
      f.hom.toRingHom.mapMatrix
        (firstDiagonal A (Units.map (Algebra.TensorProduct.lid ℚ A : ℚ ⊗[ℚ] A →* A) t) :
          Matrix (Fin 2) (Fin 2) A)
    rw [coe_firstDiagonal, coe_firstDiagonal]
    ext i j
    fin_cases i <;> fin_cases j
    · exact lid_map f _
    · exact (map_zero f.hom).symm
    · exact (map_zero f.hom).symm
    · exact (map_one f.hom).symm

/-- The Levi subgroup of the first cocharacter is the diagonal torus. -/
theorem diagonalTorus_points (A : CommAlgCat.{0} ℚ) :
    diagonalTorus.points A =
      (AlgebraicGroup.cocharacterLevi firstCocharacter A).map ((glGroup 2).points A).subtype := by
  ext g
  rw [mem_diagonalTorus]
  constructor
  · intro h
    refine ⟨⟨g, mem_glGroup _ _⟩, fun S f t => Subtype.ext (Units.ext ?_), rfl⟩
    change f.hom.toRingHom.mapMatrix (g : Matrix (Fin 2) (Fin 2) A) *
        (firstDiagonal S (Units.map (Algebra.TensorProduct.lid ℚ S : ℚ ⊗[ℚ] S →* S) t) :
          Matrix (Fin 2) (Fin 2) S) =
      (firstDiagonal S (Units.map (Algebra.TensorProduct.lid ℚ S : ℚ ⊗[ℚ] S →* S) t) :
          Matrix (Fin 2) (Fin 2) S) * f.hom.toRingHom.mapMatrix (g : Matrix (Fin 2) (Fin 2) A)
    rw [coe_firstDiagonal]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, h 0 1 zero_ne_one, h 1 0 one_ne_zero, mul_comm]
  · rintro ⟨g, hg, rfl⟩
    let t : (ℚ ⊗[ℚ] A)ˣ := Units.map (algebraMap ℚ (ℚ ⊗[ℚ] A)).toMonoidHom two
    have h := congrArg (fun x : (glGroup 2).points A => ((x : GL (Fin 2) A) :
      Matrix (Fin 2) (Fin 2) A)) (hg A (𝟙 A) t).eq
    change ((g : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) *
        (firstDiagonal A (Units.map (Algebra.TensorProduct.lid ℚ A : ℚ ⊗[ℚ] A →* A) t) :
          Matrix (Fin 2) (Fin 2) A) =
      (firstDiagonal A (Units.map (Algebra.TensorProduct.lid ℚ A : ℚ ⊗[ℚ] A →* A) t) :
          Matrix (Fin 2) (Fin 2) A) * ((g : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) at h
    rw [coe_firstDiagonal] at h
    have ht : ((Units.map (Algebra.TensorProduct.lid ℚ A : ℚ ⊗[ℚ] A →* A) t : (A : Type)ˣ) : A) =
        algebraMap ℚ A 2 := by
      exact (Algebra.TensorProduct.lid ℚ A).toAlgHom.commutes 2
    rw [ht] at h
    have h01 := congrFun (congrFun h 0) 1
    have h10 := congrFun (congrFun h 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul,
      zero_add, add_zero, mul_one, one_mul, map_ofNat] at h01 h10
    have e01 : ((g : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) 0 1 = 0 := by
      linear_combination -h01
    have e10 : ((g : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) 1 0 = 0 := by
      linear_combination h10
    intro i j hij
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, e01, e10, absurd rfl hij]

/-- The upper triangular matrices. -/
def borel : Subgroup ((glGroup 2).points ℝ) where
  carrier := {g | ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0}
  one_mem' := Matrix.one_apply_ne one_ne_zero
  mul_mem' {a b} ha hb := by
    change ((a : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 at ha
    change ((b : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 at hb
    change (((a : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
      ((b : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) 1 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, ha, hb, zero_mul, mul_zero, add_zero]
  inv_mem' {a} ha := by
    change ((a : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 at ha
    change (((a : GL (Fin 2) ℝ)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0
    rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two]
    simp [ha]

/-- The upper triangular matrices are the parabolic subgroup of the first cocharacter. -/
theorem borel_eq :
    borel = AlgebraicGroup.cocharacterParabolic firstCocharacter (.of ℚ ℝ) := by
  let τ : (glGroup 2).points ℝ[T;T⁻¹] :=
    (firstCocharacter.app (.of ℚ ℝ[T;T⁻¹])).hom (Units.map (Algebra.TensorProduct.includeRight
      (R := ℚ) (A := ℚ) (B := ℝ[T;T⁻¹])).toMonoidHom (LaurentPolynomial.isUnit_T 1).unit)
  have hτ : ((τ : GL (Fin 2) ℝ[T;T⁻¹]) : Matrix (Fin 2) (Fin 2) ℝ[T;T⁻¹]) =
      !![LaurentPolynomial.T 1, 0; 0, 1] := by
    refine (coe_firstDiagonal _).trans ?_
    congr 3
    exact one_smul ℚ (LaurentPolynomial.T 1 : ℝ[T;T⁻¹])
  ext g
  change g ∈ borel ↔ ∃ q : (glGroup 2).points ℝ[X],
    (glGroup 2).pointsMap ((Polynomial.toLaurentAlg (R := ℝ)).restrictScalars ℚ) q =
      τ * (glGroup 2).pointsMap (IsScalarTower.toAlgHom ℚ ℝ ℝ[T;T⁻¹]) g * τ⁻¹
  simp only [eq_mul_inv_iff_mul_eq]
  constructor
  · intro h
    replace h : ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := h
    have hd : IsUnit (!![Polynomial.C (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0),
        Polynomial.X * Polynomial.C (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1);
        0, Polynomial.C (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1)] :
          Matrix (Fin 2) (Fin 2) ℝ[X]).det := by
      have hg := Matrix.isUnits_det_units (g : GL (Fin 2) ℝ)
      rw [Matrix.det_fin_two, h, mul_zero, sub_zero] at hg
      rw [Matrix.det_fin_two_of, mul_zero, sub_zero, ← map_mul]
      exact hg.map Polynomial.C
    refine ⟨⟨Matrix.GeneralLinearGroup.mk'' _ hd, mem_glGroup _ _⟩, Subtype.ext (Units.ext ?_)⟩
    change Matrix.map (!![Polynomial.C (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0),
        Polynomial.X * Polynomial.C (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1);
        0, Polynomial.C (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1)] :
          Matrix (Fin 2) (Fin 2) ℝ[X]) (Polynomial.toLaurent (R := ℝ)) *
        ((τ : GL (Fin 2) ℝ[T;T⁻¹]) : Matrix (Fin 2) (Fin 2) ℝ[T;T⁻¹]) =
      ((τ : GL (Fin 2) ℝ[T;T⁻¹]) : Matrix (Fin 2) (Fin 2) ℝ[T;T⁻¹]) *
        Matrix.map ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) (algebraMap ℝ ℝ[T;T⁻¹])
    rw [hτ]
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.map_apply]
    fin_cases i <;> fin_cases j
    · simp
    · simp
    · simp [h]
    · simp
  · rintro ⟨q, hq⟩
    have h := congrArg (fun x : (glGroup 2).points ℝ[T;T⁻¹] => ((x : GL (Fin 2) ℝ[T;T⁻¹]) :
      Matrix (Fin 2) (Fin 2) ℝ[T;T⁻¹]) 1 0) hq
    change (Matrix.map ((q : GL (Fin 2) ℝ[X]) : Matrix (Fin 2) (Fin 2) ℝ[X])
          (Polynomial.toLaurent (R := ℝ)) *
        ((τ : GL (Fin 2) ℝ[T;T⁻¹]) : Matrix (Fin 2) (Fin 2) ℝ[T;T⁻¹])) 1 0 =
      (((τ : GL (Fin 2) ℝ[T;T⁻¹]) : Matrix (Fin 2) (Fin 2) ℝ[T;T⁻¹]) *
        Matrix.map ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) (algebraMap ℝ ℝ[T;T⁻¹])) 1 0 at h
    rw [hτ, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul, zero_add, add_zero,
      one_mul] at h
    have h0 : ((q : GL (Fin 2) ℝ[X]) : Matrix (Fin 2) (Fin 2) ℝ[X]) 1 0 * Polynomial.X =
        Polynomial.C (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0) := by
      apply Polynomial.toLaurent_injective
      rw [map_mul, Polynomial.toLaurent_X, Polynomial.toLaurent_C]
      exact h
    have h1 := congrArg (Polynomial.eval 0) h0
    rw [Polynomial.eval_mul, Polynomial.eval_X, mul_zero, Polynomial.eval_C] at h1
    exact h1.symm

/-- The transpose of the inverse. -/
def inverseTranspose : (glGroup 2).points ℝ ≃* (glGroup 2).points ℝ where
  toFun g := ⟨⟨((g : GL (Fin 2) ℝ)⁻¹).1ᵀ, (g : GL (Fin 2) ℝ).1ᵀ, by
    rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one], by
    rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩, mem_glGroup _ _⟩
  invFun g := ⟨⟨((g : GL (Fin 2) ℝ)⁻¹).1ᵀ, (g : GL (Fin 2) ℝ).1ᵀ, by
    rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one], by
    rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩, mem_glGroup _ _⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' a b := Subtype.ext (Units.ext (by
    change (((a : GL (Fin 2) ℝ) * (b : GL (Fin 2) ℝ))⁻¹).1ᵀ =
      ((a : GL (Fin 2) ℝ)⁻¹).1ᵀ * ((b : GL (Fin 2) ℝ)⁻¹).1ᵀ
    rw [mul_inv_rev, Units.val_mul, Matrix.transpose_mul]))

/-- An invertible matrix is fixed by the transpose of the inverse exactly when it is orthogonal. -/
theorem inverseTranspose_eq_self {g : (glGroup 2).points ℝ} :
    inverseTranspose g = g ↔ g.1.1 * g.1.1ᵀ = 1 := by
  constructor
  · intro h
    have h' : (g.1⁻¹).1ᵀ = g.1.1 := congrArg (fun x : (glGroup 2).points ℝ => x.1.1) h
    have h2 : g.1.1ᵀ = (g.1⁻¹).1 := by rw [← h', Matrix.transpose_transpose]
    rw [h2, Units.mul_inv]
  · intro h
    refine Subtype.ext (Units.ext ?_)
    change (g.1⁻¹).1ᵀ = g.1.1
    rw [Units.inv_eq_of_mul_eq_one_right h, Matrix.transpose_transpose]

/-- The orthogonal matrices form a compact set. -/
theorem isCompact_orthogonal :
    IsCompact {g : (glGroup 2).points ℝ | inverseTranspose g = g} := by
  have hS : IsCompact {M : Matrix (Fin 2) (Fin 2) ℝ | M * Mᵀ = 1} := by
    refine (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).matrix.of_isClosed_subset ?_ ?_
    · exact isClosed_eq (by fun_prop) continuous_const
    · intro M hM i j
      have h := congrFun (congrFun hM i) i
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h
      simp only [Matrix.transpose_apply] at h
      rw [Set.mem_Icc, ← abs_le, ← sq_le_one_iff_abs_le_one]
      fin_cases j
      · change M i 0 ^ 2 ≤ 1
        nlinarith [sq_nonneg (M i 1)]
      · change M i 1 ^ 2 ≤ 1
        nlinarith [sq_nonneg (M i 0)]
  have hS' : CompactSpace {M : Matrix (Fin 2) (Fin 2) ℝ | M * Mᵀ = 1} :=
    isCompact_iff_compactSpace.1 hS
  let e : {M : Matrix (Fin 2) (Fin 2) ℝ | M * Mᵀ = 1} → (glGroup 2).points ℝ := fun M =>
    ⟨⟨M.1, M.1ᵀ, M.2, mul_eq_one_comm.1 M.2⟩, mem_glGroup _ _⟩
  have he : Continuous e := by
    refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨?_, ?_⟩) _
    · exact continuous_subtype_val
    · exact continuous_subtype_val.matrix_transpose
  convert isCompact_range he using 1
  ext g
  rw [Set.mem_ofPred_eq, inverseTranspose_eq_self]
  exact ⟨fun h => ⟨⟨g.1.1, h⟩, Subtype.ext (Units.ext rfl)⟩, by rintro ⟨M, rfl⟩; exact M.2⟩

/-- The powers of a number that stay below a bound. -/
theorem le_one_of_forall_pow_le {r C : ℝ} (h : ∀ n : ℕ, r ^ n ≤ C) : r ≤ 1 := by
  by_contra hr
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (not_le.1 hr)
  exact absurd (h n) (not_le.2 hn)

/-- A continuous function is bounded on a compact subgroup. -/
theorem exists_bound {K : Subgroup ((glGroup 2).points ℝ)}
    (hK : IsCompact (K : Set ((glGroup 2).points ℝ)))
    {f : (glGroup 2).points ℝ → ℝ} (hf : Continuous f) : ∃ C, ∀ x ∈ K, f x ≤ C := by
  obtain ⟨C, hC⟩ := (hK.image hf).bddAbove
  exact ⟨C, fun x hx => hC ⟨x, hx, rfl⟩⟩

/-- The elements of a compact subgroup of `GL₂(ℝ)` have determinant one or minus one. -/
theorem det_sq_eq_one {K : Subgroup ((glGroup 2).points ℝ)}
    (hK : IsCompact (K : Set ((glGroup 2).points ℝ)))
    {x : (glGroup 2).points ℝ} (hx : x ∈ K) : x.1.1.det ^ 2 = 1 := by
  have hf : Continuous fun x : (glGroup 2).points ℝ => x.1.1.det ^ 2 :=
    ((Units.continuous_val.comp continuous_subtype_val).matrix_det).pow 2
  obtain ⟨C, hC⟩ := exists_bound hK hf
  have key : ∀ y ∈ K, y.1.1.det ^ 2 ≤ 1 := fun y hy => le_one_of_forall_pow_le (C := C) fun n => by
    have h := hC (y ^ n) (K.pow_mem hy n)
    have h2 : (y ^ n).1.1 = y.1.1 ^ n := rfl
    rwa [h2, Matrix.det_pow, ← pow_mul, mul_comm n 2, pow_mul] at h
  have h1 := key x hx
  have h2 := key x⁻¹ (K.inv_mem hx)
  have h3 : x.1.1.det * (x⁻¹).1.1.det = 1 := by
    have : x.1.1 * (x⁻¹).1.1 = 1 := Units.mul_inv x.1
    rw [← Matrix.det_mul, this, Matrix.det_one]
  have h4 : x.1.1.det ^ 2 * (x⁻¹).1.1.det ^ 2 = 1 := by rw [← mul_pow, h3, one_pow]
  nlinarith [sq_nonneg x.1.1.det, sq_nonneg (x⁻¹).1.1.det]

/-- An element of determinant one in a compact subgroup of `GL₂(ℝ)` has diagonal entries whose sum
is at most two. -/
theorem add_le_two {K : Subgroup ((glGroup 2).points ℝ)}
    (hK : IsCompact (K : Set ((glGroup 2).points ℝ)))
    {x : (glGroup 2).points ℝ} (hx : x ∈ K) (hd : x.1.1.det = 1) : x.1.1 0 0 + x.1.1 1 1 ≤ 2 := by
  have hf : Continuous fun x : (glGroup 2).points ℝ => x.1.1 0 0 + x.1.1 1 1 :=
    ((Units.continuous_val.comp continuous_subtype_val).matrix_elem 0 0).add
      ((Units.continuous_val.comp continuous_subtype_val).matrix_elem 1 1)
  obtain ⟨C, hC⟩ := exists_bound hK hf
  by_contra h
  rw [not_le] at h
  have key : ∀ n : ℕ, ∃ y ∈ K, y.1.1.det = 1 ∧
      2 + (x.1.1 0 0 + x.1.1 1 1 - 2) * 4 ^ n ≤ y.1.1 0 0 + y.1.1 1 1 := by
    intro n
    induction n with
    | zero => exact ⟨x, hx, hd, by linarith⟩
    | succ n ih =>
      obtain ⟨y, hy, hyd, hyn⟩ := ih
      refine ⟨y * y, K.mul_mem hy hy, ?_, ?_⟩
      · change (y.1.1 * y.1.1).det = 1
        rw [Matrix.det_mul, hyd, one_mul]
      · change _ ≤ (y.1.1 * y.1.1) 0 0 + (y.1.1 * y.1.1) 1 1
        rw [Matrix.det_fin_two] at hyd
        rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, pow_succ]
        have hp : 0 ≤ (x.1.1 0 0 + x.1.1 1 1 - 2) * 4 ^ n := by
          have : (0 : ℝ) ≤ 4 ^ n := by positivity
          exact mul_nonneg (by linarith) this
        nlinarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((C - 2) / (x.1.1 0 0 + x.1.1 1 1 - 2))
    (show (1 : ℝ) < 4 by norm_num)
  obtain ⟨y, hy, -, hyn⟩ := key n
  have h5 := hC y hy
  rw [div_lt_iff₀ (by linarith)] at hn
  linarith

/-- Every invertible matrix of size two is a rotation times a symmetric matrix. -/
theorem exists_rotation (g : (glGroup 2).points ℝ) :
    ∃ k : (glGroup 2).points ℝ, k.1.1 * k.1.1ᵀ = 1 ∧ (k * g).1.1 0 1 = (k * g).1.1 1 0 := by
  obtain ⟨c, s, h1, h2⟩ : ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧
      c * (g.1.1 0 1 - g.1.1 1 0) = s * (g.1.1 0 0 + g.1.1 1 1) := by
    by_cases h0 : (g.1.1 0 0 + g.1.1 1 1) ^ 2 + (g.1.1 0 1 - g.1.1 1 0) ^ 2 = 0
    · have ha := sq_nonneg (g.1.1 0 0 + g.1.1 1 1)
      have hb := sq_nonneg (g.1.1 0 1 - g.1.1 1 0)
      have ha' : g.1.1 0 0 + g.1.1 1 1 = 0 := by nlinarith
      have hb' : g.1.1 0 1 - g.1.1 1 0 = 0 := by nlinarith
      exact ⟨1, 0, by norm_num, by rw [ha', hb']; ring⟩
    · have hp : 0 < (g.1.1 0 0 + g.1.1 1 1) ^ 2 + (g.1.1 0 1 - g.1.1 1 0) ^ 2 :=
        lt_of_le_of_ne (by positivity) (Ne.symm h0)
      have hr := Real.sq_sqrt hp.le
      have hr0 := (Real.sqrt_pos.2 hp).ne'
      set r := Real.sqrt ((g.1.1 0 0 + g.1.1 1 1) ^ 2 + (g.1.1 0 1 - g.1.1 1 0) ^ 2)
      refine ⟨(g.1.1 0 0 + g.1.1 1 1) / r, (g.1.1 0 1 - g.1.1 1 0) / r, ?_, by ring⟩
      rw [div_pow, div_pow, ← add_div, hr, div_self h0]
  have hk : (!![c, -s; s, c] : Matrix (Fin 2) (Fin 2) ℝ) * !![c, -s; s, c]ᵀ = 1 := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  refine ⟨⟨⟨!![c, -s; s, c], !![c, -s; s, c]ᵀ, hk, mul_eq_one_comm.1 hk⟩, mem_glGroup _ _⟩, hk, ?_⟩
  change ((!![c, -s; s, c] : Matrix (Fin 2) (Fin 2) ℝ) * g.1.1) 0 1 =
    ((!![c, -s; s, c] : Matrix (Fin 2) (Fin 2) ℝ) * g.1.1) 1 0
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linarith

/-- The orthogonal group is a maximal compact subgroup of `GL₂(ℝ)`. -/
def orthogonal : MaximalCompactSubgroup ((glGroup 2).points ℝ) where
  toSubgroup := inverseTranspose.toMonoidHom.eqLocus (MonoidHom.id _)
  isCompact := isCompact_orthogonal
  maximal K hK hle g hg := by
    obtain ⟨k, hk, hs⟩ := exists_rotation g
    have hkK : k ∈ K := hle (inverseTranspose_eq_self.2 hk)
    have hb := K.mul_mem hkK hg
    set b := k * g with hb'
    have hd : (b * b).1.1.det = 1 := by
      change (b.1.1 * b.1.1).det = 1
      rw [Matrix.det_mul, ← sq, det_sq_eq_one hK hb]
    have hle := add_le_two hK (K.mul_mem hb hb) hd
    have hbb : b.1.1 * b.1.1 = 1 := by
      change (b.1.1 * b.1.1) 0 0 + (b.1.1 * b.1.1) 1 1 ≤ 2 at hle
      change (b.1.1 * b.1.1).det = 1 at hd
      rw [Matrix.det_fin_two] at hd
      have h01 : (b.1.1 * b.1.1) 0 1 = (b.1.1 * b.1.1) 1 0 := by
        rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, hs]
        ring
      have h00 : 0 ≤ (b.1.1 * b.1.1) 0 0 := by
        rw [Matrix.mul_apply, Fin.sum_univ_two, hs]
        exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
      have h11 : 0 ≤ (b.1.1 * b.1.1) 1 1 := by
        rw [Matrix.mul_apply, Fin.sum_univ_two, hs]
        exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
      set M := b.1.1 * b.1.1
      have e : (M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 ^ 2 ≤ 0 := by
        rw [← h01] at hd
        nlinarith
      have e1 : M 0 1 = 0 := by nlinarith [sq_nonneg (M 0 0 - M 1 1), sq_nonneg (M 0 1)]
      have e2 : M 0 0 = M 1 1 := by nlinarith [sq_nonneg (M 0 0 - M 1 1), sq_nonneg (M 0 1)]
      have e3 : M 0 0 = 1 := by
        rw [← h01, e1, ← e2] at hd
        nlinarith
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j
      exacts [e3, e1, h01.symm.trans e1, e2.symm.trans e3]
    have hbt : b.1.1ᵀ = b.1.1 := by
      refine Matrix.ext fun i j => ?_
      rw [Matrix.transpose_apply]
      fin_cases i <;> fin_cases j
      exacts [rfl, hs.symm, hs, rfl]
    refine inverseTranspose_eq_self.2 (mul_eq_one_comm.1 ?_)
    have hbk : b.1.1 = k.1.1 * g.1.1 := rfl
    have h := hbb
    nth_rw 1 [← hbt] at h
    rw [hbk, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc k.1.1ᵀ,
      mul_eq_one_comm.1 hk, Matrix.one_mul] at h
    exact h

/-- The points of the diagonal torus are the pairs of invertible elements. -/
def torusPoint (A : Type) [CommRing A] [Algebra ℚ A] :
    (Fin 2 → Aˣ) →* diagonalTorus.points A :=
  (diagonalMatrix A).codRestrict _ fun _ => mem_diagonalTorus.2 fun _ _ hij =>
    Matrix.diagonal_apply_ne _ hij

/-- A diagonal entry of a point of the diagonal torus. -/
def entry (A : Type) [CommRing A] [Algebra ℚ A] (i : Fin 2) : diagonalTorus.points A →* Aˣ :=
  MonoidHom.toHomUnits
    { toFun := fun g => g.1.1 i i
      map_one' := Matrix.one_apply_eq i
      map_mul' := fun g h => by
        have hg := mem_diagonalTorus.1 g.2
        change (g.1.1 * h.1.1) i i = g.1.1 i i * h.1.1 i i
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_single i (fun j _ hj => by rw [hg i j hj.symm, zero_mul])
          fun hi => absurd (Finset.mem_univ i) hi }

theorem torusPoint_entry {A : Type} [CommRing A] [Algebra ℚ A] (g : diagonalTorus.points A) :
    torusPoint A (fun i => entry A i g) = g := by
  refine Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))
  change Matrix.diagonal (fun i => g.1.1 i i) i j = g.1.1 i j
  by_cases hij : i = j
  · rw [hij, Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ hij, mem_diagonalTorus.1 g.2 i j hij]

theorem entry_torusPoint {A : Type} [CommRing A] [Algebra ℚ A] (d : Fin 2 → Aˣ) (i : Fin 2) :
    entry A i (torusPoint A d) = d i :=
  Units.ext (Matrix.diagonal_apply_eq (fun i => (d i : A)) i)

theorem torus_mul_comm {A : Type} [CommRing A] [Algebra ℚ A] (g h : diagonalTorus.points A) :
    g * h = h * g := by
  rw [← torusPoint_entry g, ← torusPoint_entry h, ← map_mul, mul_comm, map_mul]

/-- The cocharacter of the diagonal torus with the values `t` in one entry and `1` in the other. -/
def torusCocharacter (i : Fin 2) :
    AlgebraicGroup.CentralCocharacter (F := ℚ) diagonalTorus.toGroupFunctor where
  app R := ((torusPoint (ℚ ⊗[ℚ] R)).comp (MonoidHom.mulSingle (fun _ => (ℚ ⊗[ℚ] R)ˣ) i)).comp
    (Units.map (Algebra.TensorProduct.includeRight : (R : Type) →ₐ[ℚ] ℚ ⊗[ℚ] R).toMonoidHom)
  naturality {R S} f t := by
    refine Subtype.ext (Units.ext (Matrix.ext fun a b => ?_))
    change Algebra.TensorProduct.map (AlgHom.id ℚ ℚ) f.hom (Matrix.diagonal (fun j =>
        ((MonoidHom.mulSingle (fun _ => (ℚ ⊗[ℚ] R)ˣ) i (Units.map
          (Algebra.TensorProduct.includeRight : (R : Type) →ₐ[ℚ] ℚ ⊗[ℚ] R).toMonoidHom t) j :
            (ℚ ⊗[ℚ] R)ˣ) : ℚ ⊗[ℚ] R)) a b) =
      Matrix.diagonal (fun j => ((MonoidHom.mulSingle (fun _ => (ℚ ⊗[ℚ] S)ˣ) i (Units.map
          (Algebra.TensorProduct.includeRight : (S : Type) →ₐ[ℚ] ℚ ⊗[ℚ] S).toMonoidHom
            (Units.map (f.hom : R →* S) t)) j : (ℚ ⊗[ℚ] S)ˣ) : ℚ ⊗[ℚ] S)) a b
    by_cases hab : a = b
    · subst hab
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
      by_cases hai : a = i
      · subst hai
        rw [MonoidHom.mulSingle_apply, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same,
          Pi.mulSingle_eq_same]
        rfl
      · rw [MonoidHom.mulSingle_apply, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hai,
          Pi.mulSingle_eq_of_ne hai]
        exact map_one _
    · rw [Matrix.diagonal_apply_ne _ hab, Matrix.diagonal_apply_ne _ hab, map_zero]
  app_mem_center _ _ := ⟨trivial, fun _ _ _ _ => torus_mul_comm _ _⟩

/-- The character of the diagonal torus that gives a diagonal entry. -/
def torusCharacter (i : Fin 2) : AlgebraicGroup.Character diagonalTorus.toGroupFunctor where
  app R := entry R i
  naturality _ _ := rfl

/-- The split component of the diagonal torus consists of the points with positive entries. -/
theorem mem_splitComponent {g : diagonalTorus.points ℝ} :
    g ∈ diagonalTorus.splitComponent ↔ ∀ i, 0 < (entry ℝ i g : ℝ) := by
  constructor
  · intro hg i
    have hle : diagonalTorus.splitComponent ≤ (Units.posSubgroup ℝ).comap (entry ℝ i) := by
      refine Subgroup.map_le_iff_le_comap.mpr ((Subgroup.closure_le _).mpr ?_)
      rintro _ ⟨c, t, ht, rfl⟩
      let s : ℝˣ := Units.mk0 (Real.sqrt t) (Real.sqrt_pos.mpr ht).ne'
      have hts : t = s * s := Units.ext (by simp only [Units.val_mul, Units.val_mk0,
        Real.mul_self_sqrt ht.le, s])
      have key : ∀ x, entry ℝ i (diagonalTorus.pointsMap (A := CommAlgCat.of ℚ (ℚ ⊗[ℚ] ℝ))
          (Algebra.TensorProduct.lid ℚ ℝ).toAlgHom (x * x)) ∈ Units.posSubgroup ℝ := fun x => by
        rw [map_mul, map_mul, Units.mem_posSubgroup, Units.val_mul]
        exact mul_self_pos.mpr (Units.ne_zero _)
      rw [hts, map_mul]
      exact key _
    exact (Units.mem_posSubgroup _).mp (Subgroup.mem_comap.mp (hle hg))
  · intro h
    have key : ∀ i, torusPoint ℝ (Pi.mulSingle i (entry ℝ i g)) ∈ diagonalTorus.splitComponent := by
      intro i
      refine ⟨(torusCocharacter i).app (.of ℚ ℝ) (entry ℝ i g), Subgroup.subset_closure
        ⟨torusCocharacter i, entry ℝ i g, h i, rfl⟩, Subtype.ext (Units.ext (Matrix.ext
          fun a b => ?_))⟩
      change Algebra.TensorProduct.lid ℚ ℝ (Matrix.diagonal (fun j =>
          ((MonoidHom.mulSingle (fun _ => (ℚ ⊗[ℚ] ℝ)ˣ) i (Units.map
            (Algebra.TensorProduct.includeRight : ℝ →ₐ[ℚ] ℚ ⊗[ℚ] ℝ).toMonoidHom
              (entry ℝ i g)) j : (ℚ ⊗[ℚ] ℝ)ˣ) : ℚ ⊗[ℚ] ℝ)) a b) =
        Matrix.diagonal (fun j => ((Pi.mulSingle i (entry ℝ i g) : Fin 2 → ℝˣ) j : ℝ)) a b
      by_cases hab : a = b
      · subst hab
        rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, MonoidHom.mulSingle_apply]
        by_cases hai : a = i
        · subst hai
          rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
          exact one_smul ℚ (entry ℝ a g : ℝ)
        · rw [Pi.mulSingle_eq_of_ne hai, Pi.mulSingle_eq_of_ne hai]
          exact map_one _
      · rw [Matrix.diagonal_apply_ne _ hab, Matrix.diagonal_apply_ne _ hab, map_zero]
    have hprod : g = torusPoint ℝ (Pi.mulSingle 0 (entry ℝ 0 g)) *
        torusPoint ℝ (Pi.mulSingle 1 (entry ℝ 1 g)) := by
      conv_lhs => rw [← torusPoint_entry g]
      rw [← map_mul]
      congr 1
      funext i
      fin_cases i <;> simp
    rw [hprod]
    exact mul_mem (key 0) (key 1)

/-- The common kernel of the squares of the characters of the diagonal torus. -/
theorem mem_sqCharacterKernel {g : diagonalTorus.points ℝ} :
    g ∈ diagonalTorus.sqCharacterKernel ↔ ∀ i, entry ℝ i g ^ 2 = 1 := by
  constructor
  · intro h i
    exact Subgroup.mem_iInf.1 h (torusCharacter i)
  · intro h
    have hg : g * g = 1 := by
      rw [← torusPoint_entry g, ← map_mul]
      refine (congrArg (torusPoint ℝ) (funext fun i => ?_)).trans (map_one (torusPoint ℝ))
      exact (sq _).symm.trans (h i)
    refine Subgroup.mem_iInf.2 fun χ => ?_
    exact (sq _).trans ((map_mul (χ.app (.of ℚ ℝ)) g g).symm.trans
      ((congrArg (χ.app (.of ℚ ℝ)) hg).trans (map_one _)))

/-- The group `GL n ℂ` is connected. -/
theorem isConnected_univ {n : Type*} [Fintype n] [DecidableEq n] :
    IsConnected (Set.univ : Set (GL n ℂ)) := by
  refine ⟨⟨1, trivial⟩, isPreconnected_of_forall 1 fun g _ => ?_⟩
  let p : Polynomial ℂ := (1 + (Polynomial.X : Polynomial ℂ) •
    ((g : Matrix n n ℂ) - 1).map (Polynomial.C : ℂ → Polynomial ℂ)).det
  have hp : ∀ z, p.eval z = (1 + z • ((g : Matrix n n ℂ) - 1)).det := by
    intro z
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
      ring
  have hp0 : p ≠ 0 := by
    intro h
    have h0 := hp 0
    rw [h] at h0
    simp at h0
  have hfin : {z : ℂ | p.IsRoot z}.Finite := Polynomial.finite_setOfPred_isRoot hp0
  have hconn : IsPreconnected {z : ℂ | p.IsRoot z}ᶜ :=
    (hfin.countable.isPathConnected_compl_of_one_lt_rank (by simp)).isConnected.isPreconnected
  have : PreconnectedSpace ↥({z : ℂ | p.IsRoot z}ᶜ) := isPreconnected_iff_preconnectedSpace.1 hconn
  have hne : ∀ z : ↥({z : ℂ | p.IsRoot z}ᶜ), (1 + (z : ℂ) • ((g : Matrix n n ℂ) - 1)).det ≠ 0 :=
    fun z => by rw [← hp]; exact z.2
  let e : ↥({z : ℂ | p.IsRoot z}ᶜ) → GL n ℂ := fun z =>
    ⟨1 + (z : ℂ) • ((g : Matrix n n ℂ) - 1),
      ((1 + (z : ℂ) • ((g : Matrix n n ℂ) - 1)).det)⁻¹ •
        (1 + (z : ℂ) • ((g : Matrix n n ℂ) - 1)).adjugate, by
        rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ (hne z), one_smul], by
        rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ (hne z), one_smul]⟩
  have hM : Continuous fun z : ↥({z : ℂ | p.IsRoot z}ᶜ) => 1 + (z : ℂ) • ((g : Matrix n n ℂ) - 1) :=
    continuous_const.add (continuous_subtype_val.smul continuous_const)
  have he : Continuous e := Units.continuous_iff.2
    ⟨hM, (hM.matrix_det.inv₀ hne).smul hM.matrix_adjugate⟩
  refine ⟨Set.range e, Set.subset_univ _, ⟨⟨0, ?_⟩, ?_⟩, ⟨⟨1, ?_⟩, ?_⟩, isPreconnected_range he⟩
  · change p.eval 0 ≠ 0
    rw [hp, zero_smul, add_zero, Matrix.det_one]
    exact one_ne_zero
  · refine Units.ext ?_
    change 1 + (0 : ℂ) • ((g : Matrix n n ℂ) - 1) = 1
    rw [zero_smul, add_zero]
  · change p.eval 1 ≠ 0
    rw [hp, one_smul, add_sub_cancel]
    exact (Matrix.isUnits_det_units g).ne_zero
  · refine Units.ext ?_
    change 1 + (1 : ℂ) • ((g : Matrix n n ℂ) - 1) = g
    rw [one_smul, add_sub_cancel]

/-- The absolute value of an invertible real number. -/
def absUnit : ℝˣ →* ℝˣ :=
  Units.map (absHom : ℝ →*₀ ℝ).toMonoidHom

/-- The projection of the diagonal torus onto its split component. -/
def absEntries : diagonalTorus.points ℝ →* diagonalTorus.splitComponent :=
  ((torusPoint ℝ).comp (MonoidHom.pi fun i => absUnit.comp (entry ℝ i))).codRestrict _ fun g =>
    mem_splitComponent.2 fun i => by
      rw [MonoidHom.comp_apply, entry_torusPoint]
      exact abs_pos.2 (entry ℝ i g).ne_zero

/-- The diagonal entries of an invertible upper triangular matrix do not vanish. -/
theorem diagonal_ne_zero (g : borel) : g.1.1.1 0 0 ≠ 0 ∧ g.1.1.1 1 1 ≠ 0 := by
  have hg := (Matrix.isUnits_det_units g.1.1).ne_zero
  have h10 : g.1.1.1 1 0 = 0 := g.2
  rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hg
  exact mul_ne_zero_iff.1 hg

/-- The diagonal entries of an upper triangular matrix. -/
def borelProj : borel →* diagonalTorus.points ℝ where
  toFun g := torusPoint ℝ ![Units.mk0 _ (diagonal_ne_zero g).1, Units.mk0 _ (diagonal_ne_zero g).2]
  map_one' := by
    rw [← map_one (torusPoint ℝ)]
    congr 1
    funext i
    fin_cases i <;> exact Units.ext (Matrix.one_apply_eq _)
  map_mul' a b := by
    rw [← map_mul]
    congr 1
    have ha : a.1.1.1 1 0 = 0 := a.2
    have hb : b.1.1.1 1 0 = 0 := b.2
    have h0 : (a.1.1.1 * b.1.1.1) 0 0 = a.1.1.1 0 0 * b.1.1.1 0 0 := by
      rw [Matrix.mul_apply, Fin.sum_univ_two, hb, mul_zero, add_zero]
    have h1 : (a.1.1.1 * b.1.1.1) 1 1 = a.1.1.1 1 1 * b.1.1.1 1 1 := by
      rw [Matrix.mul_apply, Fin.sum_univ_two, ha, zero_mul, zero_add]
    funext i
    fin_cases i
    exacts [Units.ext h0, Units.ext h1]

/-- The Langlands decomposition of the group of upper triangular matrices. -/
def langlandsBorel : (glGroup 2).LanglandsDecomposition orthogonal borel diagonalTorus where
  isReductive := by
    have h : (glGroup 2).points ℂ = ⊤ := by
      ext g
      exact iff_of_true (mem_glGroup _ _) trivial
    rw [h]
    exact BasicSanity.isReductive_top
  isConnected := by
    have h : ((glGroup 2).points ℂ : Set (GL (Fin 2) ℂ)) = Set.univ := by
      ext g
      exact iff_of_true (mem_glGroup _ _) trivial
    rw [h]
    exact isConnected_zariskiTopology isConnected_univ
  exists_cocharacter := ⟨firstCocharacter, borel_eq, diagonalTorus_points⟩
  levi := borelProj
  levi_eq p l h := by
    rw [← torusPoint_entry l]
    refine congrArg (torusPoint ℝ) (funext fun i => ?_)
    have h' : p.1.1.1 = l.1.1 := congrArg Units.val h
    fin_cases i
    exacts [Units.ext (congrFun (congrFun h' 0) 0), Units.ext (congrFun (congrFun h' 1) 1)]
  isUnipotent p hp := by
    have h00 : p.1.1.1 0 0 = 1 := congrArg (fun x : diagonalTorus.points ℝ => x.1.1 0 0) hp
    have h11 : p.1.1.1 1 1 = 1 := congrArg (fun x : diagonalTorus.points ℝ => x.1.1 1 1) hp
    have h10 : p.1.1.1 1 0 = 0 := p.2
    refine ⟨2, Matrix.ext fun i j => ?_⟩
    rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [h00, h11, h10]
  cartan := inverseTranspose
  cartan_cartan _ := rfl
  cartan_regular i j := by
    refine ⟨fun g => (g⁻¹).1 j i, ?_, fun _ => rfl⟩
    have h : (fun g : GL (Fin 2) ℝ => (g⁻¹).1 j i) = (fun g => (g.1.det)⁻¹) *
        fun g => g.1.adjugate j i := by
      funext g
      rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv']
      rfl
    rw [h]
    refine mul_mem (det_inv_mem_regularFunctions ℝ) ?_
    simp only [Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j
    exacts [entry_mem_regularFunctions ℝ 1 1, neg_mem (entry_mem_regularFunctions ℝ 1 0),
      neg_mem (entry_mem_regularFunctions ℝ 0 1), entry_mem_regularFunctions ℝ 0 0]
  cartan_eq_self _ := Iff.rfl
  lift := ((Subgroup.inclusion (fun _ _ => mem_glGroup _ _ : diagonalTorus.points ℝ ≤
    (glGroup 2).points ℝ))).codRestrict _ fun l => mem_diagonalTorus.1 l.2 1 0 one_ne_zero
  levi_lift l := by
    refine Eq.trans (congrArg (torusPoint ℝ) (funext fun i => ?_)) (torusPoint_entry l)
    fin_cases i <;> exact Units.ext rfl
  cartan_lift l := by
    refine ⟨l⁻¹, Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))⟩
    change (l⁻¹).1.1 j i = (l⁻¹).1.1 i j
    by_cases hij : i = j
    · rw [hij]
    · rw [mem_diagonalTorus.1 (l⁻¹).2 i j hij, mem_diagonalTorus.1 (l⁻¹).2 j i (Ne.symm hij)]
  splitProj := absEntries
  splitProj_coe a := by
    refine Subtype.ext (Eq.trans (congrArg (torusPoint ℝ) (funext fun i => ?_))
      (torusPoint_entry a.1))
    exact Units.ext (abs_of_pos (mem_splitComponent.1 a.2 i))
  splitProj_eq_one l := by
    rw [mem_sqCharacterKernel]
    constructor
    · intro h i
      have h1 := congrArg (fun x : diagonalTorus.splitComponent => entry ℝ i x.1) h
      have h2 : |(entry ℝ i l : ℝ)| = 1 :=
        (congrArg Units.val (entry_torusPoint _ i)).symm.trans (congrArg Units.val
          (h1.trans (map_one (entry ℝ i))))
      exact Units.ext (by rw [Units.val_pow_eq_pow_val, ← sq_abs, h2, one_pow, Units.val_one])
    · intro h
      refine Subtype.ext (Eq.trans (congrArg (torusPoint ℝ) (funext fun i => ?_))
        (map_one (torusPoint ℝ)))
      exact Units.ext ((pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).1
        ((sq_abs _).trans (congrArg Units.val (h i))))
  inf_le p hp := by
    have h := inverseTranspose_eq_self.1 hp
    have h10 : p.1.1.1 1 0 = 0 := p.2
    have h11 := congrFun (congrFun h 1) 1
    have h01 := congrFun (congrFun h 0) 1
    have h00 := congrFun (congrFun h 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_two] at h11 h01 h00
    simp only [Matrix.transpose_apply, h10, mul_zero, zero_add, Matrix.one_apply_eq,
      Matrix.one_apply_ne zero_ne_one] at h11 h01 h00
    have e01 := (mul_eq_zero.1 h01).resolve_right (diagonal_ne_zero p).2
    rw [e01, mul_zero, add_zero] at h00
    refine ⟨borelProj p, mem_sqCharacterKernel.2 fun i => ?_,
      Subtype.ext (Subtype.ext (Units.ext (Matrix.ext fun i j => ?_)))⟩
    · rw [sq]
      fin_cases i
      exacts [Units.ext h00, Units.ext h11]
    · fin_cases i <;> fin_cases j
      exacts [rfl, e01.symm, h10.symm, rfl]

/-- The unipotent radical of the group of upper triangular matrices. -/
theorem mem_unipotentRadical_langlandsBorel {g : (glGroup 2).points ℝ} :
    g ∈ langlandsBorel.unipotentRadical ↔ g.1.1 0 0 = 1 ∧ g.1.1 1 1 = 1 ∧ g.1.1 1 0 = 0 := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨congrArg (fun x : diagonalTorus.points ℝ => x.1.1 0 0) hp,
      congrArg (fun x : diagonalTorus.points ℝ => x.1.1 1 1) hp, p.2⟩
  · rintro ⟨h0, h1, h⟩
    refine ⟨⟨g, h⟩, (congrArg (torusPoint ℝ) (funext fun i => ?_)).trans (map_one (torusPoint ℝ)),
      rfl⟩
    fin_cases i
    exacts [Units.ext h0, Units.ext h1]

/-- The split part of the group of upper triangular matrices. -/
theorem mem_splitPart_langlandsBorel {g : (glGroup 2).points ℝ} :
    g ∈ langlandsBorel.splitPart ↔
      0 < g.1.1 0 0 ∧ 0 < g.1.1 1 1 ∧ g.1.1 0 1 = 0 ∧ g.1.1 1 0 = 0 := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨mem_splitComponent.1 ha 0, mem_splitComponent.1 ha 1,
      mem_diagonalTorus.1 a.2 0 1 zero_ne_one, mem_diagonalTorus.1 a.2 1 0 one_ne_zero⟩
  · rintro ⟨h0, h1, h01, h10⟩
    refine ⟨⟨g.1, mem_diagonalTorus.2 fun i j hij => ?_⟩, mem_splitComponent.2 fun i => ?_, rfl⟩
    · fin_cases i <;> fin_cases j
      exacts [absurd rfl hij, h01, h10, absurd rfl hij]
    · fin_cases i
      exacts [h0, h1]

/-- The reductive part of the group of upper triangular matrices. -/
theorem mem_reductivePart_langlandsBorel {g : (glGroup 2).points ℝ} :
    g ∈ langlandsBorel.reductivePart ↔
      g.1.1 0 0 ^ 2 = 1 ∧ g.1.1 1 1 ^ 2 = 1 ∧ g.1.1 0 1 = 0 ∧ g.1.1 1 0 = 0 := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨congrArg Units.val (mem_sqCharacterKernel.1 ha 0),
      congrArg Units.val (mem_sqCharacterKernel.1 ha 1),
      mem_diagonalTorus.1 a.2 0 1 zero_ne_one, mem_diagonalTorus.1 a.2 1 0 one_ne_zero⟩
  · rintro ⟨h0, h1, h01, h10⟩
    refine ⟨⟨g.1, mem_diagonalTorus.2 fun i j hij => ?_⟩, mem_sqCharacterKernel.2 fun i => ?_, rfl⟩
    · fin_cases i <;> fin_cases j
      exacts [absurd rfl hij, h01, h10, absurd rfl hij]
    · fin_cases i
      exacts [Units.ext h0, Units.ext h1]

end ComplementaryLemmas.LanglandsDecomposition

end
