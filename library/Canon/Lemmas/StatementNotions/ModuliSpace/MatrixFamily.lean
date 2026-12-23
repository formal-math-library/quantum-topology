import Canon.Lemmas.StatementNotions.ModuliSpace.ScaledFunction
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Matrices of functions up to conjugation

The square matrices of functions on schemes over a field, with the maps of schemes under which they
are conjugate, are the families of modules of a fixed length over the polynomial ring.

## Main definitions

* `StatementNotions.MatrixFamily k n`: the category of these families.
* `StatementNotions.MatrixFamily.toBase`: its projection to schemes.
* `StatementNotions.MatrixFamily.charpolyCoeff k n i`: the map to the affine line that is given by a
  coefficient of the characteristic polynomial.
* `StatementNotions.MatrixFamily.rees b A d`: the family over the affine line that belongs to a module
  with a filtration.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Matrix

noncomputable section

namespace StatementNotions

variable {k : Type u} [Field k] {n : ℕ}

variable (k n) in
/-- A square matrix of functions on a scheme over `k`, read up to conjugation. -/
structure MatrixFamily where
  /-- The scheme. -/
  base : Over (Spec (CommRingCat.of k))
  /-- The matrix. -/
  val : Matrix (Fin n) (Fin n) Γ(base.left, ⊤)

namespace MatrixFamily

/-- The inverse image of a matrix of functions along a map of schemes over `k`. -/
def pull {S T : Over (Spec (CommRingCat.of k))} (f : S ⟶ T) :
    Matrix (Fin n) (Fin n) Γ(T.left, ⊤) →+* Matrix (Fin n) (Fin n) Γ(S.left, ⊤) :=
  (pullFunction f).mapMatrix

@[simp]
theorem pull_id (S : Over (Spec (CommRingCat.of k))) (A : Matrix (Fin n) (Fin n) Γ(S.left, ⊤)) :
    pull (𝟙 S) A = A :=
  Matrix.ext fun i j => pullFunction_id S (A i j)

@[simp]
theorem pull_comp {S T U : Over (Spec (CommRingCat.of k))} (f : S ⟶ T) (g : T ⟶ U)
    (A : Matrix (Fin n) (Fin n) Γ(U.left, ⊤)) : pull (f ≫ g) A = pull f (pull g A) :=
  Matrix.ext fun i j => pullFunction_comp f g (A i j)

/-- A map of schemes under which the matrices are conjugate. -/
@[ext]
structure Hom (a b : MatrixFamily k n) where
  /-- The map of schemes. -/
  map : a.base ⟶ b.base
  /-- The matrix that conjugates. -/
  unit : (Matrix (Fin n) (Fin n) Γ(a.base.left, ⊤))ˣ
  /-- The matrices are conjugate. -/
  pull_val : pull map b.val * unit.val = unit.val * a.val

instance : Category (MatrixFamily k n) where
  Hom := Hom
  id a := ⟨𝟙 _, 1, by simp⟩
  comp f g := ⟨f.map ≫ g.map, Units.map (pull f.map).toMonoidHom g.unit * f.unit, by
    have h := congrArg (pull f.map) g.pull_val
    rw [map_mul, map_mul] at h
    rw [pull_comp, Units.val_mul, mul_assoc _ _ (_ : Matrix _ _ _), ← f.pull_val, ← mul_assoc,
      ← mul_assoc]
    exact congrArg (· * _) h⟩
  id_comp f := Hom.ext (Category.id_comp _) (Units.ext (by simp))
  comp_id f := Hom.ext (Category.comp_id _) (Units.ext (by simp))
  assoc f g h := Hom.ext (Category.assoc _ _ _) (Units.ext (by simp [mul_assoc]))

/-- The projection to the schemes. -/
def toBase : MatrixFamily k n ⥤ Over (Spec (CommRingCat.of k)) where
  obj a := a.base
  map f := f.map

/-- Every map of matrices is cartesian. -/
instance isStronglyCartesian_toBase {a b : MatrixFamily k n} (f : a ⟶ b) :
    toBase.IsStronglyCartesian (toBase.map f) f :=
  isStronglyCartesian_of_existsUnique f fun d h (g : d.base ⟶ a.base) (hg : g ≫ f.map = h.map) => by
    let v := Units.map (pull g).toMonoidHom f.unit
    have hv : pull g a.val * (v⁻¹ * h.unit).val = (v⁻¹ * h.unit).val * d.val := by
      have h₁ : pull h.map b.val * v.val = v.val * pull g a.val := by
        rw [← hg, pull_comp]
        exact (map_mul (pull g) _ _).symm.trans ((congrArg _ f.pull_val).trans (map_mul _ _ _))
      rw [Units.val_mul, mul_assoc _ _ d.val, ← h.pull_val, ← mul_assoc, ← mul_assoc]
      congr 1
      rw [Units.eq_inv_mul_iff_mul_eq, ← mul_assoc, ← h₁, Units.mul_inv_cancel_right]
    refine ⟨⟨g, v⁻¹ * h.unit, hv⟩, ⟨rfl, Hom.ext hg (mul_inv_cancel_left v h.unit)⟩, ?_⟩
    rintro χ ⟨rfl, hχ⟩
    exact Hom.ext rfl (eq_inv_mul_of_mul_eq (congrArg Hom.unit hχ))

/-- Conjugate matrices have the same characteristic polynomial. -/
theorem map_charpoly {a b : MatrixFamily k n} (f : a ⟶ b) :
    b.val.charpoly.map (pullFunction f.map) = a.val.charpoly := by
  have h : pull f.map b.val = f.unit.val * a.val * f.unit⁻¹.val :=
    (Units.eq_mul_inv_iff_mul_eq _).2 f.pull_val
  rw [← Matrix.charpoly_map, ← a.val.charpoly_units_conj f.unit, ← Matrix.coe_units_inv, ← h]
  rfl

variable (k n) in
/-- A coefficient of the characteristic polynomial, as a map of the families to the affine line. -/
def charpolyCoeff (i : ℕ) : Cocone (toBase (k := k) (n := n)) where
  pt := Over.mk (𝔸(PUnit; Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k))
  ι :=
    { app := fun a => Over.homMk
        (AffineSpace.homOfVector a.base.hom fun _ => a.val.charpoly.coeff i)
        (AffineSpace.homOfVector_over _ _)
      naturality := fun a b f => Over.OverMorphism.ext <| by
        have h : pullFunction f.map (b.val.charpoly.coeff i) = a.val.charpoly.coeff i := by
          rw [← map_charpoly f, Polynomial.coeff_map]
        have h' := AffineSpace.comp_homOfVector (fun _ : PUnit => b.val.charpoly.coeff i)
          f.map.left b.base.hom
        rw [Over.w f.map] at h'
        refine h'.trans (Eq.trans ?_ (Category.comp_id _).symm)
        exact congrArg _ (funext fun _ => h) }

section Diagonal

variable {R : Type*} [CommRing R]

/-- A diagonal matrix of units. -/
def diagonalUnit (u : Fin n → Rˣ) : (Matrix (Fin n) (Fin n) R)ˣ where
  val := diagonal fun i => u i
  inv := diagonal fun i => ↑(u i)⁻¹
  val_inv := by simp
  inv_val := by simp

/-- Conjugation by powers of a unit multiplies the entries of a block triangular matrix by powers of
the unit. -/
theorem mul_diagonalUnit {A : Matrix (Fin n) (Fin n) R} {d : Fin n → ℕ} (hA : A.BlockTriangular d)
    (u : Rˣ) : A * (diagonalUnit fun i => u ^ d i).val =
      (diagonalUnit fun i => u ^ d i).val * .of fun i j => (u : R) ^ (d j - d i) * A i j := by
  ext i j
  rw [diagonalUnit, mul_diagonal, diagonal_mul, of_apply, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, ← mul_assoc]
  obtain hij | hij := lt_or_ge (d j) (d i)
  · rw [hA hij, mul_zero, zero_mul]
  · rw [pow_mul_pow_sub _ hij, mul_comm]

/-- A permutation matrix. -/
def permUnit (σ : Equiv.Perm (Fin n)) : (Matrix (Fin n) (Fin n) R)ˣ where
  val := (1 : Matrix (Fin n) (Fin n) R).submatrix id σ
  inv := (1 : Matrix (Fin n) (Fin n) R).submatrix σ id
  val_inv := by rw [submatrix_mul_equiv, mul_one, submatrix_id_id]
  inv_val := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]

/-- Conjugation by a permutation matrix permutes the entries of a diagonal matrix. -/
theorem diagonal_mul_permUnit (x : Fin n → R) (σ : Equiv.Perm (Fin n)) :
    diagonal x * (permUnit σ).val = (permUnit σ).val * diagonal (x ∘ σ) := by
  ext i j
  have h : (permUnit σ : (Matrix (Fin n) (Fin n) R)ˣ).val i j = if i = σ j then 1 else 0 :=
    one_apply
  rw [diagonal_mul, mul_diagonal, h, Function.comp_apply]
  split_ifs with hij
  · rw [hij, mul_comm]
  · rw [mul_zero, zero_mul]

open Polynomial in
/-- A product of linear factors determines the roots up to order. -/
theorem exists_perm_of_prod_eq [IsDomain R] {x y : Fin n → R}
    (h : ∏ i, (X - C (x i)) = ∏ i, (X - C (y i))) :
    ∃ σ : Equiv.Perm (Fin n), x ∘ σ = y := by
  classical
  have h' : Finset.univ.val.map x = Finset.univ.val.map y := by
    have e (z : Fin n → R) : (∏ i, (X - C (z i))).roots = Finset.univ.val.map z := by
      rw [← roots_multiset_prod_X_sub_C (Finset.univ.val.map z), Multiset.map_map]
      rfl
    rw [← e, ← e, h]
  have c (r : R) : Nonempty ({i // y i = r} ≃ {i // x i = r}) := by
    refine ⟨Fintype.equivOfCardEq ?_⟩
    have := congrArg (Multiset.count r) h'
    rw [Multiset.count_map, Multiset.count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [Finset.card, eq_comm] using this.symm
  exact ⟨Equiv.ofFiberEquiv fun r => (c r).some, funext (Equiv.ofFiberEquiv_map _)⟩

end Diagonal

section Filtered

variable {K : Type u} [Field K] (b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k))
  (A : Matrix (Fin n) (Fin n) Γ(Spec (CommRingCat.of K), ⊤)) (d : Fin n → ℕ)

/-- A matrix of elements of the field `K`, over the point with coordinates in `K`. -/
abbrev fieldPoint : MatrixFamily k n := ⟨Over.mk b, A⟩

/-- The family over the affine line in which every entry of the matrix is multiplied by the power of
the coordinate by which it lowers the level `d`. -/
abbrev rees : MatrixFamily k n :=
  ⟨Over.mk (𝔸(PUnit; Spec (CommRingCat.of K)) ↘ Spec (CommRingCat.of K) ≫ b), .of fun i j =>
    AffineSpace.coord _ ⟨⟩ ^ (d j - d i) *
      (𝔸(PUnit; Spec (CommRingCat.of K)) ↘ Spec (CommRingCat.of K)).appTop (A i j)⟩

/-- The part of the family over the open set of the affine line where the coordinate is a unit. -/
abbrev unitRees : MatrixFamily k n :=
  let L := 𝔸(PUnit; Spec (CommRingCat.of K))
  let j := (L.basicOpen (AffineSpace.coord (Spec (CommRingCat.of K)) PUnit.unit)).ι
  ⟨Over.mk (j ≫ L ↘ Spec (CommRingCat.of K) ≫ b), (rees b A d).val.map j.appTop⟩

/-- The part over the open set belongs to the family. -/
def unitReesι : unitRees b A d ⟶ rees b A d where
  map := Over.homMk (Scheme.Opens.ι _)
  unit := 1
  pull_val := (mul_one _).trans (one_mul _).symm

variable {A d} in
/-- Where the coordinate is invertible, the family of a block triangular matrix is constant. -/
def unitReesToPoint (hA : A.BlockTriangular d) : unitRees b A d ⟶ fieldPoint b A where
  map := Over.homMk (Scheme.Opens.ι _ ≫ 𝔸(PUnit; Spec (CommRingCat.of K)) ↘ Spec (CommRingCat.of K))
    (Category.assoc _ _ _)
  unit := diagonalUnit fun i => (ScaledFunction.isUnit_coord K).unit ^ d i
  pull_val := by
    let L := 𝔸(PUnit; Spec (CommRingCat.of K))
    let o := (L.basicOpen (AffineSpace.coord (Spec (CommRingCat.of K)) PUnit.unit)).ι
    have h : A.map (o ≫ L ↘ Spec (CommRingCat.of K)).appTop =
        A.map fun a => o.appTop ((L ↘ Spec (CommRingCat.of K)).appTop a) := by
      rw [Scheme.Hom.comp_appTop]
      rfl
    have h' : (unitRees b A d).val = .of fun i j =>
        o.appTop (AffineSpace.coord _ ⟨⟩) ^ (d j - d i) *
          o.appTop ((L ↘ Spec (CommRingCat.of K)).appTop (A i j)) := by
      ext i j
      rw [of_apply, ← map_pow, ← map_mul]
      rfl
    have hA' : (A.map fun a =>
        o.appTop ((L ↘ Spec (CommRingCat.of K)).appTop a)).BlockTriangular d := fun i j hij => by
      rw [map_apply, hA hij, map_zero, map_zero]
    have e := mul_diagonalUnit hA' (ScaledFunction.isUnit_coord K).unit
    rw [← h] at e
    rw [h']
    exact e

/-- The block diagonal part of a matrix. -/
def blockDiagonalPart {R : Type*} [Zero R] (A : Matrix (Fin n) (Fin n) R) (d : Fin n → ℕ) :
    Matrix (Fin n) (Fin n) R :=
  .of fun i j => if d i = d j then A i j else 0

variable {A d} in
/-- Where the coordinate vanishes, the matrix is block diagonal. -/
def blockDiagonalToRees (hA : A.BlockTriangular d) :
    fieldPoint b (blockDiagonalPart A d) ⟶ rees b A d where
  map := Over.homMk (AffineSpace.homOfVector (𝟙 _) fun _ => 0)
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ b) (AffineSpace.homOfVector_over _ _)).trans (Category.id_comp b)))
  unit := 1
  pull_val := by
    let z : Spec (CommRingCat.of K) ⟶ 𝔸(PUnit; Spec (CommRingCat.of K)) :=
      AffineSpace.homOfVector (𝟙 _) fun _ => 0
    have h₀ : z.appTop (AffineSpace.coord _ ⟨⟩) = 0 := AffineSpace.homOfVector_appTop_coord _ _ _
    have h₁ (a : Γ(Spec (CommRingCat.of K), ⊤)) :
        z.appTop ((𝔸(PUnit; Spec (CommRingCat.of K)) ↘ Spec (CommRingCat.of K)).appTop a) = a := by
      have h : z ≫ 𝔸(PUnit; Spec (CommRingCat.of K)) ↘ Spec (CommRingCat.of K) = 𝟙 _ :=
        AffineSpace.homOfVector_over _ _
      exact (ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop z _) a).symm.trans
        ((congrArg (fun f => f.appTop a) h).trans (by simp))
    have h : (rees b A d).val.map z.appTop = blockDiagonalPart A d := by
      ext i j
      have h' : z.appTop ((rees b A d).val i j) = 0 ^ (d j - d i) * A i j := by
        rw [← h₀, ← map_pow]
        exact (map_mul _ _ _).trans (congrArg (_ * ·) (h₁ _))
      refine h'.trans ?_
      rw [blockDiagonalPart, of_apply]
      obtain hij | hij | hij := lt_trichotomy (d i) (d j)
      · rw [if_neg hij.ne, zero_pow (Nat.sub_ne_zero_of_lt hij), zero_mul]
      · rw [if_pos hij, hij, Nat.sub_self, pow_zero, one_mul]
      · rw [if_neg hij.ne', hA hij, mul_zero]
    exact (mul_one _).trans (h.trans (one_mul _).symm)

/-- The order of the entries of a diagonal matrix is of no account. -/
def diagonalCompHom (x : Fin n → Γ(Spec (CommRingCat.of K), ⊤)) (σ : Equiv.Perm (Fin n)) :
    fieldPoint b (diagonal (x ∘ σ)) ⟶ fieldPoint b (diagonal x) where
  map := 𝟙 _
  unit := permUnit σ
  pull_val := (congrArg (· * _) (pull_id _ _)).trans (diagonal_mul_permUnit x σ)

end Filtered

end MatrixFamily

end StatementNotions
