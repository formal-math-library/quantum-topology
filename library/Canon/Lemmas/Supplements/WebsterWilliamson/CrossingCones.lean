import Canon.Lemmas.Supplements.WebsterWilliamson.ConeStalks
import Canon.Lemmas.Supplements.WebsterWilliamson.CrossingMinor
import Canon.Lemmas.Supplements.WebsterWilliamson.SchurComplement

/-!
# The minors of the crossings of a labelled diagram near a point

Near every point of the space of a labelled diagram the minor of a crossing is, up to units, the
determinant of a smaller matrix of functions that vanish at the point: a Schur complement. So the
product of the minors of some crossings is described by a cone.

## Main definitions and results

* `Supplements.WebsterWilliamson.crossingFunction k s`: the product of the minors.
* `Supplements.WebsterWilliamson.crossingCone k e e'`: the cone.
* `Supplements.WebsterWilliamson.exists_isApex_crossingCone`: every point lies at the apex of such
  a cone.
-/

open Matrix WebsterWilliamson LabelledDiagram QuotientStack

noncomputable section

namespace Supplements.WebsterWilliamson

section Matrices

variable {A m n : Type*} [CommRing A] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- An invertible matrix lifts along a nilpotent ideal, with any lift of its entries. -/
theorem exists_map_eq_of_isNilpotent {I : Ideal A} (hI : IsNilpotent I) {x : GL n (A ⧸ I)}
    {M : Matrix n n A} (hM : M.map (Ideal.Quotient.mk I) = x) :
    ∃ y : GL n A, y.1 = M ∧ GeneralLinearGroup.map (Ideal.Quotient.mk I) y = x := by
  have h : IsUnit M.det := by
    refine hI.isUnit_quotient_mk_iff.1 ?_
    rw [RingHom.map_det]
    exact (isUnit_iff_isUnit_det _).1 ((congr_arg IsUnit hM).mpr x.isUnit)
  exact ⟨nonsingInvUnit M h, rfl, Units.ext hM⟩

/-- Other orders of the rows and of the columns change the determinant of a matrix by units. -/
theorem associated_det_submatrix_equiv (e e' : m ≃ n) (M : Matrix n n A) :
    Associated (M.submatrix e e').det M.det := by
  have h : M.submatrix e e' = (M.submatrix e e).submatrix id (e'.trans e.symm) := by
    ext
    simp
  rw [h, det_permute', det_submatrix_equiv_self]
  exact associated_unit_mul_left _ _ ((Equiv.Perm.sign _).isUnit.map (Int.castRingHom A))

/-- The determinant of a matrix of linear forms is a homogeneous polynomial. -/
theorem isHomogeneous_det {σ : Type*} {M : Matrix n n (MvPolynomial σ A)}
    (hM : ∀ p q, (M p q).IsHomogeneous 1) : M.det.IsHomogeneous (Fintype.card n) := by
  rw [det_apply]
  refine .sum _ _ _ fun τ _ ↦ ?_
  have h : (∏ i, M (τ i) i).IsHomogeneous (Fintype.card n) := by
    simpa using MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun _ ↦ 1) fun i _ ↦ hM (τ i) i
  rw [Units.smul_def]
  exact zsmul_mem (K := MvPolynomial.homogeneousSubmodule σ A _) h _

end Matrices

attribute [local instance] Fintype.ofFinite

variable {D : LabelledDiagram} {k : Type} [Field k]

variable (k) in
/-- The product of the minors of the crossings in a set. -/
def crossingFunction (s : Set D.Crossing) : SemiInvariant (diagramStack D k) :=
  ⟨fun _ _ _ x ↦ ∏ c : s, minor c.1 x, fun _ _ _ _ _ _ f x ↦
    (map_prod f _ _).trans (Finset.prod_congr rfl fun c _ ↦ map_minor c.1 f x), fun _ _ _ g x ↦
      Associated.prod _ _ _ fun c _ ↦ associated_minor c.1 g x⟩

variable {s : Set D.Crossing} {m r : s → ℕ}
  (e e' : ∀ c, Fin (m c) ⊕ Fin (r c) ≃ Fin (D.label (D.ending (.inr (c.1, 1)))))

/-- The rows of the minor of a crossing, in the order `e`. -/
def minorRows (c : s) : Fin (m c) ⊕ Fin (r c) ↪ Fin (D.rank (.inr c.1)) :=
  (e c).toEmbedding.trans (Fin.natAddEmb (D.label (D.ending (.inr (c.1, 0)))))

/-- The columns of the minor of a crossing, in the order `e`. -/
def minorColumns (c : s) : Fin (m c) ⊕ Fin (r c) ↪ Fin (D.rank (.inr c.1)) :=
  (e c).toEmbedding.trans (Fin.castLEEmb (Nat.le_add_left _ _))

/-- The matrix whose determinant is the minor of a crossing, with its rows in the order `e` and its
columns in the order `e'`. -/
def minorMatrix {A : Type} [CommRing A] (x : D.VertexSpace A) (c : s) :
    Matrix (Fin (m c) ⊕ Fin (r c)) (Fin (m c) ⊕ Fin (r c)) A :=
  (x (.inr c.1)).1.submatrix (minorRows e c) (minorColumns e' c)

/-- The determinant of this matrix is the minor, up to its sign. -/
theorem associated_det_minorMatrix {A : Type} [CommRing A] (x : D.VertexSpace A) (c : s) :
    Associated (minorMatrix e e' x c).det (minor c.1 x) :=
  associated_det_submatrix_equiv (e c) (e' c)
    ((x (.inr c.1)).1.submatrix (Fin.natAdd _) (Fin.castLE (Nat.le_add_left _ _)))

/-- Points lift along ideals with square zero, with any lift of the Schur complements. -/
theorem exists_schur_minorMatrix_eq {B : Type} [CommRing B] [Algebra k B] {I : Ideal B}
    (hI : I ^ 2 = ⊥) {y : (diagramStack D k).Points (B ⧸ I)}
    (hy : ∀ c, IsUnit (minorMatrix e e' (A := B ⧸ I) y c).toBlocks₁₁.det)
    {w : ∀ c, Matrix (Fin (r c)) (Fin (r c)) B}
    (hw : ∀ c, (w c).map (Ideal.Quotient.mk I) = schur (minorMatrix e e' (A := B ⧸ I) y c)) :
    ∃ y' : (diagramStack D k).Points B, mapPoint (Ideal.Quotient.mkₐ k I) y' = y ∧
      ∀ c, schur (minorMatrix e e' (A := B) y' c) = w c := by
  classical
  let x : D.VertexSpace (B ⧸ I) := y
  have h₀ (v) : ∃ g : GL (Fin (D.rank v)) B,
      GeneralLinearGroup.map (Ideal.Quotient.mk I) g = x v := by
    obtain ⟨g, -, hg⟩ := exists_map_eq_of_isNilpotent (M := .of fun i j ↦
      (Ideal.Quotient.mk_surjective (x v i j)).choose) ⟨2, hI⟩ (Matrix.ext fun i j ↦
        (Ideal.Quotient.mk_surjective (x v i j)).choose_spec)
    exact ⟨g, hg⟩
  have h₁ (c : s) : ∃ g : GL (Fin (D.rank (.inr c.1))) B,
      GeneralLinearGroup.map (Ideal.Quotient.mk I) g = x (.inr c.1) ∧
        schur (g.1.submatrix (minorRows e c) (minorColumns e' c)) = w c := by
    obtain ⟨M, hM, hM'⟩ := exists_lift_schur hI (minorRows e c) (minorColumns e' c) (hy c) (hw c)
    obtain ⟨g, rfl, hg⟩ := exists_map_eq_of_isNilpotent ⟨2, hI⟩ hM
    exact ⟨g, hg, hM'⟩
  choose g₀ hg₀ using h₀
  choose g hg hgw using h₁
  let y' : D.VertexSpace B
    | .inl v => g₀ (.inl v)
    | .inr c => if hc : c ∈ s then g ⟨c, hc⟩ else g₀ (.inr c)
  have hy' (c : s) : y' (.inr c.1) = g c := dif_pos c.2
  refine ⟨y', funext fun v ↦ ?_, fun c ↦ ?_⟩
  · match v with
    | .inl v => exact hg₀ (.inl v)
    | .inr c =>
      by_cases hc : c ∈ s
      · exact (congr_arg (GeneralLinearGroup.map (Ideal.Quotient.mk I)) (hy' ⟨c, hc⟩)).trans
          (hg ⟨c, hc⟩)
      · exact (congr_arg (GeneralLinearGroup.map (Ideal.Quotient.mk I)) (dif_neg hc)).trans
          (hg₀ (.inr c))
  · refine .trans ?_ (hgw c)
    rw [← hy' c]
    rfl

variable (k) in
/-- Where blocks of the matrices of the minors are invertible, the product of the minors is, up to
units, the product of the determinants of the Schur complements. -/
def crossingCone : ConeModel (crossingFunction k s) where
  ι := Σ c, Fin (r c) × Fin (r c)
  z A _ _ x i := schur (minorMatrix e e' (A := A) x i.1) i.2.1 i.2.2
  a A _ _ x := ∏ c, (minorMatrix e e' (A := A) x c).toBlocks₁₁.det
  isSmoothMap :=
    { map_z f x i := congr($(map_schur f.toRingHom (minorMatrix e e' x i.1)) i.2.1 i.2.2)
      map_a f x := (map_prod f _ _).trans (Finset.prod_congr rfl fun c _ ↦ f.toRingHom.map_det _)
      exists_lift hI _ hy w hw := by
        obtain ⟨y', hy', h⟩ := exists_schur_minorMatrix_eq e e' (k := k) hI
          (IsUnit.prod_univ_iff.1 hy) (w := fun c ↦ .of fun p q ↦ w ⟨c, p, q⟩) fun c ↦
            Matrix.ext fun p q ↦ hw ⟨c, p, q⟩
        exact ⟨y', hy', funext fun i ↦ congr($(h i.1) i.2.1 i.2.2)⟩ }
  g := ∏ c, (Matrix.of fun p q ↦ MvPolynomial.X ⟨c, p, q⟩).det
  d := ∑ c, r c
  isHomogeneous := .prod _ _ _ fun c _ ↦ (Fintype.card_fin (r c)).subst
    (isHomogeneous_det fun _ _ ↦ MvPolynomial.isHomogeneous_X _ _)
  associated {A _ _ y} hy := by
    rw [map_prod]
    refine Associated.prod _ _ _ fun c _ ↦ ?_
    rw [AlgHom.map_det]
    exact .trans (.of_eq (congr_arg det (Matrix.ext fun p q ↦ MvPolynomial.aeval_X _ _)))
      ((associated_det_schur (IsUnit.prod_univ_iff.1 hy c)).trans
        (associated_det_minorMatrix e e' (A := A) y c))

variable (s) in
/-- Every point lies at the apex of a cone: at the point, the chosen blocks of the matrices of the
minors have the same ranks as these matrices. -/
theorem exists_isApex_crossingCone {R : Type} [CommRing R] [Algebra k R]
    (x : (diagramStack D k).Points R) (P : PrimeSpectrum R) : ∃ (m r : s → ℕ)
      (e e' : ∀ c, Fin (m c) ⊕ Fin (r c) ≃ Fin (D.label (D.ending (.inr (c.1, 1))))),
        (crossingCone k e e').IsApex x P := by
  let K := P.asIdeal.ResidueField
  let f : R →ₐ[k] K := IsScalarTower.toAlgHom k R K
  let N (c : s) : Matrix _ _ K := ((x : D.VertexSpace R) (.inr c.1)).1.submatrix (Fin.natAdd _)
    (Fin.castLE (Nat.le_add_left _ _)) |>.map f
  choose m r e e' h h' using fun c ↦ exists_schur_eq_zero (N c)
  refine ⟨m, r, e, e', ?_, fun i ↦ ?_⟩
  · rw [← Ideal.algebraMap_residueField_eq_zero]
    exact fun h₀ ↦ Finset.prod_ne_zero_iff.2 (fun c _ ↦ h c)
      (((crossingCone k e e').isSmoothMap.map_a f x).symm.trans h₀)
  · rw [← Ideal.algebraMap_residueField_eq_zero]
    exact ((crossingCone k e e').isSmoothMap.map_z f x i).trans congr($(h' i.1) i.2.1 i.2.2)

end Supplements.WebsterWilliamson
