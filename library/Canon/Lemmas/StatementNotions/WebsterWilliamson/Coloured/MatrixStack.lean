import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WebAtlas
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenInclusion

/-!
# The square matrices up to row and column operations

The matrix of a coloured crossing has a square block below the diagonal. The crossing lies in the
open cell if this block is invertible. So a crossing gives a map to the quotient of the square
matrices by the invertible matrices on both sides.

## Main definitions

* `WebsterWilliamson.matrixStack m k`: the quotient stack of the square matrices.
* `WebsterWilliamson.matrixStack.determinant`: the determinant, a semi-invariant function.
* `WebsterWilliamson.Web.Corner W m`: a square block of the matrix of a vertex.
* `WebsterWilliamson.Web.Corner.map`: the map to the quotient stack of the square matrices.

## Main results

* `WebsterWilliamson.Web.Corner.isSmooth_map`
-/

open CategoryTheory Matrix

noncomputable section

namespace WebsterWilliamson

variable {N m : ℕ}

/-- The quotient stack of the square matrices. An invertible matrix acts from the left, and another
one from the right. -/
def matrixStack (m : ℕ) (k : Type) [CommRing k] : QuotientStack k :=
  QuotientStack.mk
    { obj A := .of (GL (Fin m) A × GL (Fin m) A)
      map f := GrpCat.ofHom ((GeneralLinearGroup.map f.hom.toRingHom).prodMap
        (GeneralLinearGroup.map f.hom.toRingHom)) }
    { obj A := Matrix (Fin m) (Fin m) A
      map f := ↾fun x ↦ x.map f.hom }
    (fun A ↦
      { smul t x := t.1.1 * x * (t.2⁻¹).1
        one_smul x := by
          change (1 : Matrix (Fin m) (Fin m) A) * x * (1⁻¹ : GL (Fin m) A).1 = x
          rw [inv_one, one_mul]
          exact mul_one x
        mul_smul t u x := by
          change (t.1 * u.1).1 * x * ((t.2 * u.2)⁻¹).1 = t.1.1 * (u.1.1 * x * (u.2⁻¹).1) * (t.2⁻¹).1
          rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul]
          simp only [mul_assoc] })
    (fun {A B} f t x ↦ by
      let u : GL (Fin m) A × GL (Fin m) A := t
      let y : Matrix (Fin m) (Fin m) A := x
      change (u.1.1 * y * (u.2⁻¹).1).map f.hom.toRingHom = _
      rw [Matrix.map_mul, Matrix.map_mul]
      exact congrArg (_ * ·) congr(($(map_inv (GeneralLinearGroup.map f.hom.toRingHom) u.2)).1))

namespace matrixStack

variable {k : Type} [CommRing k] (A : Type) [CommRing A] [Algebra k A]

/-- The points of the space are the square matrices. -/
def points : (matrixStack m k).Points A ≃ Matrix (Fin m) (Fin m) A := .refl _

/-- The points of the group are the pairs of invertible matrices. -/
def group : (matrixStack m k).Group A ≃* GL (Fin m) A × GL (Fin m) A := .refl _

variable {A}

theorem points_smul (t : (matrixStack m k).Group A) (x : (matrixStack m k).Points A) :
    points A (t • x) = (group A t).1.1 * points A x * ((group A t).2⁻¹).1 := rfl

theorem surjective_mapGroup {I : Ideal A} (hI : I ^ 2 = ⊥) : Function.Surjective
    (QuotientStack.mapGroup (S := matrixStack m k) (Ideal.Quotient.mkₐ k I)) := by
  have h (g : GL (Fin m) (A ⧸ I)) :
      ∃ g' : GL (Fin m) A, GeneralLinearGroup.map (Ideal.Quotient.mk I) g' = g := by
    choose M hM using fun p q ↦ Ideal.Quotient.mk_surjective (g.1 p q)
    have hM' : (Matrix.of M).map (Ideal.Quotient.mk I) = g.1 := Matrix.ext hM
    obtain ⟨g', hg'⟩ := isUnit_of_map_eq hI hM'
    refine ⟨g', Units.ext ?_⟩
    rw [← hM', ← hg']
    rfl
  intro t
  obtain ⟨g, hg⟩ := h (group _ t).1
  obtain ⟨g', hg'⟩ := h (group _ t).2
  exact ⟨(group A).symm (g, g'), (group _).injective (Prod.ext hg hg')⟩

variable (m k) in
/-- The determinant of a square matrix, as a semi-invariant function. -/
def determinant : QuotientStack.SemiInvariant (matrixStack m k) :=
  ⟨fun A _ _ x ↦ (points A x).det, fun A B _ _ _ _ f x ↦ f.toRingHom.map_det _, fun A _ _ t x ↦ by
    change Associated (points A (t • x)).det (points A x).det
    rw [points_smul, det_mul, det_mul, mul_right_comm]
    exact associated_unit_mul_left _ _ (((isUnit_iff_isUnit_det _).1 (group A t).1.isUnit).mul
      ((isUnit_iff_isUnit_det _).1 ((group A t).2⁻¹).isUnit))⟩

end matrixStack

/-- A block of a product of matrices is the product of two blocks, if the other summands are
zero. -/
theorem submatrix_mul_of_eq_zero {A : Type*} [CommRing A] (M x : Matrix (Fin N) (Fin N) A)
    (r s c : Fin m ↪ Fin N) (h : ∀ i j, ∀ q ∉ Set.range s, M (r i) q * x q (c j) = 0) :
    (M * x).submatrix r c = M.submatrix r s * x.submatrix s c := by
  ext i j
  simp only [submatrix_apply, mul_apply]
  exact (Fintype.sum_of_injective s s.injective _ _ (fun q hq ↦ h i j q hq) fun _ ↦ rfl).symm

namespace blockSubgroup

variable {b : Fin N → Fin N} (A : Type*) [CommRing A] (r : Fin m ↪ Fin N)
  (hr : ∀ i q, b (r i) = b q → q ∈ Set.range r)

/-- The square block of a block diagonal matrix whose indices are a union of blocks. -/
def corner : blockSubgroup b A →* GL (Fin m) A :=
  MonoidHom.toHomUnits
    { toFun g := g.1.1.submatrix r r
      map_one' := submatrix_one_embedding r
      map_mul' g _ := submatrix_mul_of_eq_zero _ _ r r r fun i _ q hq ↦ by
        rw [g.2 _ _ fun h ↦ hq (hr i q h), zero_mul] }

end blockSubgroup

namespace Web

variable (W : Web N)

/-- A square block, with `m` rows and `m` columns, of the matrix of a vertex. Its rows are all those
of some blocks of the edge on the left of the vertex, and its columns all those of some blocks of
the edge on the right. -/
structure Corner (m : ℕ) where
  /-- The vertex. -/
  vertex : W.Vertex
  /-- The rows. -/
  row : Fin m ↪ Fin N
  /-- The columns. -/
  col : Fin m ↪ Fin N
  exists_row (i : Fin m) (q : Fin N) :
    W.edge (W.left vertex) (row i) = W.edge (W.left vertex) q → q ∈ Set.range row
  exists_col (i : Fin m) (q : Fin N) :
    W.edge (W.right vertex) (col i) = W.edge (W.right vertex) q → q ∈ Set.range col
  vertex_eq (i j : Fin m) : W.vertex vertex (row i) = W.vertex vertex (col j)

namespace Corner

variable {W} (κ : W.Corner m) (k : Type) [CommRing k]

/-- The map to the quotient stack of the square matrices that a square block gives. -/
def map : QuotientStack.Map (W.stack k) (matrixStack m k) where
  onGroup A _ _ := (matrixStack.group A).symm.toMonoidHom.comp <|
    (((blockSubgroup.corner A κ.row κ.exists_row).comp (Pi.evalMonoidHom _ _)).prod
      ((blockSubgroup.corner A κ.col κ.exists_col).comp (Pi.evalMonoidHom _ _))).comp
        (W.group A).toMonoidHom
  onPoints {A} _ _ x := (matrixStack.points A).symm
    ((W.points A x κ.vertex).1.1.submatrix κ.row κ.col)
  onGroup_mapGroup _ _ := Prod.ext (Units.ext rfl) (Units.ext rfl)
  onPoints_mapPoint _ _ := rfl
  onPoints_smul {A} _ _ t x := (matrixStack.points A).injective <| by
    let g := W.group A t (W.left κ.vertex)
    let g' := (W.group A t (W.right κ.vertex))⁻¹
    let y := (W.points A x κ.vertex).1.1
    change (g.1.1 * y * g'.1.1).submatrix κ.row κ.col = g.1.1.submatrix κ.row κ.row *
      y.submatrix κ.row κ.col * ((blockSubgroup.corner A κ.col κ.exists_col _)⁻¹).1
    rw [← map_inv, mul_assoc, submatrix_mul_of_eq_zero _ _ _ κ.row, submatrix_mul_of_eq_zero _ _ _
      κ.col, mul_assoc]
    · rfl
    · intro i j q hq
      rw [g'.2 q _ fun h ↦ hq (κ.exists_col j q h.symm), mul_zero]
    · intro i j q hq
      rw [g.2 _ q fun h ↦ hq (κ.exists_row i q h), zero_mul]

/-- The map to the quotient stack of the square matrices is smooth. -/
theorem isSmooth_map : (κ.map k).IsSmooth := by
  classical
  refine QuotientStack.Map.IsSmooth.of_exists_lift (fun A _ _ I hI x y hxy ↦ ?_)
    fun A _ _ I ↦ matrixStack.surjective_mapGroup
  choose z hz using fun a ↦ blockSubgroup.surjective_map (W.vertex a) hI (W.points _ x a)
  let y' := matrixStack.points A y
  let M : Matrix (Fin N) (Fin N) A := fun p q ↦
    if h : ∃ i : Fin m × Fin m, κ.row i.1 = p ∧ κ.col i.2 = q then y' h.choose.1 h.choose.2
    else (z κ.vertex).1.1 p q
  have hM (i j : Fin m) : M (κ.row i) (κ.col j) = y' i j := by
    have h : ∃ i' : Fin m × Fin m, κ.row i'.1 = κ.row i ∧ κ.col i'.2 = κ.col j := ⟨(i, j), rfl, rfl⟩
    refine (dif_pos h).trans ?_
    rw [κ.row.injective h.choose_spec.1, κ.col.injective h.choose_spec.2]
  have hM' (p q : Fin N) (h : ¬ ∃ i : Fin m × Fin m, κ.row i.1 = p ∧ κ.col i.2 = q) :
    M p q = (z κ.vertex).1.1 p q := dif_neg h
  obtain ⟨g, hg, hg'⟩ := blockSubgroup.exists_map_eq hI (M := M) (g := W.points _ x κ.vertex) (by
    ext p q
    by_cases h : ∃ i : Fin m × Fin m, κ.row i.1 = p ∧ κ.col i.2 = q
    · obtain ⟨i, rfl, rfl⟩ := h
      exact (congrArg _ (hM i.1 i.2)).trans congr(($hxy : Matrix _ _ _) i.1 i.2).symm
    · exact (congrArg _ (hM' p q h)).trans congr(($(hz κ.vertex)).1.1 p q)) fun p q h ↦ by
    rw [hM' p q fun ⟨i, hp, hq⟩ ↦ h (hp ▸ hq ▸ κ.vertex_eq i.1 i.2)]
    exact (z κ.vertex).2 p q h
  refine ⟨(W.points A).symm (Function.update z κ.vertex g), (W.points _).injective
    (funext fun a ↦ ?_), (matrixStack.points A).injective (Matrix.ext fun i j ↦ ?_)⟩
  · change blockSubgroup.map _ _ (Function.update z κ.vertex g a) = _
    obtain rfl | h := eq_or_ne a κ.vertex
    · rw [Function.update_self]
      exact hg'
    · rw [Function.update_of_ne h]
      exact hz a
  · change (Function.update z κ.vertex g κ.vertex).1.1 (κ.row i) (κ.col j) = _
    rw [Function.update_self, hg, hM]

end Corner

end Web

end WebsterWilliamson
