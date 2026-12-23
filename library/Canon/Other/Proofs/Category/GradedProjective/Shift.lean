import Canon.Other.Proofs.Category.GradedProjective

/-!
# Shifts of graded projective modules

The shift `P ↦ P{n}` is a self-equivalence of finitely generated graded projective modules, and
`q` acts by it on the Grothendieck group.

## Main definitions

* `Canon.GradedProjective.shift n`: the shift `P ↦ P{n}`.
* `Canon.GradedProjective.K0.action 𝒜`: the action of `ℤ[q, q⁻¹]` on `K0 𝒜`.
-/

noncomputable section

namespace Canon

open CategoryTheory

universe u v

namespace GradedProjective

variable {k : Type v} [CommRing k] {A : Type u} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [SetLike.GradedMonoid 𝒜] {X Y Z : GradedProjective 𝒜}

/-- The map given by a homogeneous matrix that is fixed by both idempotents. -/
def homMk (M : Matrix X.index Y.index A) (hM : ∀ i j, M i j ∈ 𝒜 (X.deg i - Y.deg j))
    (hX : X.idem * M = M) (hY : M * Y.idem = M) : X ⟶ Y :=
  ⟨M, hM, hX, hY⟩

@[simp] lemma matrix_homMk (M : Matrix X.index Y.index A)
    (hM : ∀ i j, M i j ∈ 𝒜 (X.deg i - Y.deg j)) (hX : X.idem * M = M) (hY : M * Y.idem = M) :
    matrix (homMk M hM hX hY) = M := rfl

/-- Two presentations that differ by a bijection of the index types are isomorphic. -/
def isoOfEquiv (σ : X.index ≃ Y.index) (hdeg : ∀ i, Y.deg (σ i) = X.deg i)
    (hidem : Y.idem = X.idem.submatrix σ.symm σ.symm) : X ≅ Y where
  hom := homMk (X.idem.submatrix id σ.symm)
    (fun i j => by
      have h : Y.deg j = X.deg (σ.symm j) := by rw [← hdeg, σ.apply_symm_apply]
      rw [h]
      exact X.idem_mem i (σ.symm j))
    (by
      rw [← Matrix.submatrix_id_id X.idem, ← Equiv.coe_refl, Matrix.submatrix_mul_equiv,
        Equiv.coe_refl, Matrix.submatrix_id_id, X.idem_mul_idem])
    (by rw [hidem, Matrix.submatrix_mul_equiv, X.idem_mul_idem])
  inv := homMk (X.idem.submatrix σ.symm id)
    (fun j i => by
      have h : Y.deg j = X.deg (σ.symm j) := by rw [← hdeg, σ.apply_symm_apply]
      rw [h]
      exact X.idem_mem (σ.symm j) i)
    (by rw [hidem, Matrix.submatrix_mul_equiv, X.idem_mul_idem])
    (by
      rw [← Matrix.submatrix_id_id X.idem, ← Equiv.coe_refl, Matrix.submatrix_mul_equiv,
        Equiv.coe_refl, Matrix.submatrix_id_id, X.idem_mul_idem])
  hom_inv_id := hom_ext <| by
    simp only [matrix_comp, matrix_homMk, matrix_id, Matrix.submatrix_mul_equiv,
      X.idem_mul_idem, Matrix.submatrix_id_id]
  inv_hom_id := hom_ext <| by
    simp only [matrix_comp, matrix_homMk, matrix_id]
    rw [← Equiv.coe_refl, Matrix.submatrix_mul_equiv, X.idem_mul_idem, hidem]

variable (X)

/-- The shift `P ↦ P{n}`, which raises degrees by `n`.

-/
@[simps obj_index obj_deg obj_idem]
def shift (n : ℤ) : GradedProjective 𝒜 ⥤ GradedProjective 𝒜 where
  obj X :=
    { index := X.index
      deg := fun i => X.deg i + n
      idem := X.idem
      idem_mem := fun i j => by rw [add_sub_add_right_eq_sub]; exact X.idem_mem i j
      idem_mul_idem := X.idem_mul_idem }
  map {X Y} f :=
    ⟨matrix (X := X) (Y := Y) f,
      fun i j => (add_sub_add_right_eq_sub (X.deg i) (Y.deg j) n).symm ▸ matrix_mem f i j,
      idem_mul_matrix f, matrix_mul_idem f⟩

@[simp] lemma matrix_shift_map (n : ℤ) {X Y : GradedProjective 𝒜} (f : X ⟶ Y) :
    matrix ((shift n).map f) = matrix f := rfl

instance (n : ℤ) : (shift (𝒜 := 𝒜) n).Additive where

/-- The isomorphism `P{m}{n} ≅ P{l}` for `l = m + n`. -/
def shiftShiftIso (m n l : ℤ) (h : l = m + n) :
    (shift n).obj ((shift m).obj X) ≅ (shift l).obj X :=
  isoOfEquiv (X := (shift n).obj ((shift m).obj X)) (Y := (shift l).obj X) (Equiv.refl X.index)
    (fun i => show X.deg i + l = X.deg i + m + n by rw [h, add_assoc])
    (Matrix.submatrix_id_id X.idem).symm

/-- The isomorphism `P{0} ≅ P`. -/
def shiftZeroIso : (shift 0).obj X ≅ X :=
  isoOfEquiv (X := (shift 0).obj X) (Y := X) (Equiv.refl X.index)
    (fun i => (add_zero (X.deg i)).symm) (Matrix.submatrix_id_id X.idem).symm

/-- The shift by `n` as a self-equivalence. -/
def shiftEquivalence (n : ℤ) : GradedProjective 𝒜 ≌ GradedProjective 𝒜 :=
  CategoryTheory.Equivalence.mk (shift n) (shift (-n))
    (NatIso.ofComponents
      (fun X => (shiftZeroIso X).symm ≪≫ (shiftShiftIso X n (-n) 0 (by omega)).symm)
      (fun {X Y} f => hom_ext <|
        show matrix f * (Y.idem * Y.idem) = X.idem * X.idem * matrix f by simp [idem_mul_idem]))
    (NatIso.ofComponents
      (fun X => shiftShiftIso X (-n) n 0 (by omega) ≪≫ shiftZeroIso X)
      (fun {X Y} f => hom_ext <|
        show matrix f * (Y.idem * Y.idem) = X.idem * X.idem * matrix f by simp [idem_mul_idem]))

@[simp] lemma shiftEquivalence_functor (n : ℤ) :
    (shiftEquivalence (𝒜 := 𝒜) n).functor = shift n := rfl

instance (n : ℤ) : (shiftEquivalence (𝒜 := 𝒜) n).functor.Additive :=
  inferInstanceAs (shift (𝒜 := 𝒜) n).Additive

variable (𝒜)

/-- The action of Laurent polynomials on the Grothendieck group, `q` acting by the shift by one.

-/
def K0.action : LaurentPolynomial ℤ →+* AddMonoid.End (K0 𝒜) :=
  SplitK0.laurentAction (shiftEquivalence (𝒜 := 𝒜) 1)

instance : Module (LaurentPolynomial ℤ) (K0 𝒜) := Module.compHom (K0 𝒜) (K0.action 𝒜)

variable {𝒜 X}

/-- `q ^ n [P] = [P{n}]`. -/
lemma K0.T_smul_of (n : ℤ) (X : GradedProjective 𝒜) :
    (LaurentPolynomial.T n : LaurentPolynomial ℤ) • K0.of X = K0.of ((shift n).obj X) := by
  show SplitK0.laurentAction (shiftEquivalence (𝒜 := 𝒜) 1) (LaurentPolynomial.T n) (SplitK0.of X) =
    SplitK0.of ((shift n).obj X)
  rw [SplitK0.laurentAction_T]
  induction n using Int.induction_on generalizing X with
  | zero => exact SplitK0.of_eq_of_iso (shiftZeroIso X).symm
  | succ m ih =>
    rw [zpow_add_one, Units.val_mul]
    refine ((congrArg _ (SplitK0.map_of (shift 1) X)).trans (ih ((shift 1).obj X))).trans ?_
    exact SplitK0.of_eq_of_iso (shiftShiftIso X 1 m (m + 1) (add_comm _ _))
  | pred m ih =>
    rw [zpow_sub_one, Units.val_mul]
    refine ((congrArg _ (SplitK0.map_of (shift (-1)) X)).trans (ih ((shift (-1)).obj X))).trans ?_
    exact SplitK0.of_eq_of_iso (shiftShiftIso X (-1) (-m) (-m - 1) (by omega))

/-- An additive homomorphism that turns the shift by `n` into `σ (q ^ n)` on classes is
`σ`-semilinear. -/
lemma K0.map_smul_of_shift' {M : Type*} [AddCommGroup M] [Module (LaurentPolynomial ℤ) M]
    (σ : LaurentPolynomial ℤ →+* LaurentPolynomial ℤ) (f : K0 𝒜 →+ M)
    (h : ∀ (n : ℤ) (X : GradedProjective 𝒜),
      f (K0.of ((shift n).obj X)) = σ (LaurentPolynomial.T n) • f (K0.of X))
    (c : LaurentPolynomial ℤ) (x : K0 𝒜) : f (c • x) = σ c • f x := by
  have hT (n : ℤ) : f ((LaurentPolynomial.T n : LaurentPolynomial ℤ) • x) =
      σ (LaurentPolynomial.T n) • f x := by
    refine DFunLike.congr_fun (SplitK0.hom_ext (f := f.comp (DistribSMul.toAddMonoidHom (K0 𝒜)
      (LaurentPolynomial.T n : LaurentPolynomial ℤ))) (g := (DistribSMul.toAddMonoidHom M
      (σ (LaurentPolynomial.T n))).comp f) fun Y => ?_) x
    exact (congrArg f (K0.T_smul_of n Y)).trans (h n Y)
  induction c using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_smul, map_add, hp, hq, map_add, add_smul]
  | C_mul_T n a =>
    rw [eq_intCast LaurentPolynomial.C a, map_mul, map_intCast, mul_smul, mul_smul,
      Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul, hT]

/-- An additive homomorphism that commutes with the shifts on classes is linear. -/
lemma K0.map_smul_of_shift {M : Type*} [AddCommGroup M] [Module (LaurentPolynomial ℤ) M]
    (f : K0 𝒜 →+ M)
    (h : ∀ (n : ℤ) (X : GradedProjective 𝒜),
      f (K0.of ((shift n).obj X)) = (LaurentPolynomial.T n : LaurentPolynomial ℤ) • f (K0.of X))
    (c : LaurentPolynomial ℤ) (x : K0 𝒜) : f (c • x) = c • f x :=
  K0.map_smul_of_shift' (RingHom.id _) f h c x

end GradedProjective

end Canon
