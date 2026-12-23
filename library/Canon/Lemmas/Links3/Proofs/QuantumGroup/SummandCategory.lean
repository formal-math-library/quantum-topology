/-
The category of the summands of finite sums of shifted objects.
-/
import Canon.Lemmas.Checks.JonesStability.LowestMonomial
import Canon.Lemmas.QuantumGroup.Positivity.Objects.Decomposition
import Canon.Published3.Category.GradedMultiplicity
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# The multiplicities of a decomposition are graded multiplicities

The summands of finite sums of shifted objects form an additive category with shifts, whose
homomorphisms are those of degree zero.  A decomposition of a summand by a family is a direct sum
decomposition in this category, and its multiplicities are the graded multiplicities.

## Main result

* `Published3.Links.SummandCategory.isGradedMultiplicity_iff`
-/

open CategoryTheory Limits
open scoped LaurentPolynomial

noncomputable section

namespace Published3.Links.SummandCategory

open QuantumGroup QuantumGroup.PositivityRoute Summand

variable {O A : Type} [Ring A] [Algebra ℝ A] {H : GradedHoms O A}

/-- The summands and their homomorphisms of degree zero. -/
instance : Category (Summand H) where
  Hom X Y := X.corner Y 0
  id X := ⟨X.idem, X.idem_mem_corner⟩
  comp f g := ⟨g.1 * f.1, mem_corner_of_eq (mul_mem_corner f.2 g.2) (add_zero 0)⟩
  id_comp f := Subtype.ext (mul_idem f.2)
  comp_id f := Subtype.ext (idem_mul f.2)
  assoc _ _ _ := Subtype.ext (Matrix.mul_assoc _ _ _).symm

variable {X Y Z : Summand H}

/-- The matrix of a homomorphism. -/
def mat (f : X ⟶ Y) : Matrix Y.Index X.Index A :=
  Subtype.val (p := (· ∈ X.corner Y 0)) f

/-- A matrix of degree zero as a homomorphism. -/
def ofMat (f : Matrix Y.Index X.Index A) (hf : f ∈ X.corner Y 0) : X ⟶ Y :=
  Subtype.mk (p := (· ∈ X.corner Y 0)) f hf

/-- The matrix of a homomorphism has degree zero. -/
theorem mat_mem (f : X ⟶ Y) : mat f ∈ X.corner Y 0 :=
  Subtype.property (p := (· ∈ X.corner Y 0)) f

@[simp]
theorem mat_id (X : Summand H) : mat (𝟙 X) = X.idem := rfl

@[simp]
theorem mat_comp (f : X ⟶ Y) (g : Y ⟶ Z) : mat (f ≫ g) = mat g * mat f := rfl

/-- A homomorphism is determined by its matrix. -/
theorem hom_ext {f g : X ⟶ Y} (h : mat f = mat g) : f = g :=
  Subtype.ext h

/-- Homomorphisms are added as matrices. -/
instance : Preadditive (Summand H) where
  homGroup X Y := inferInstanceAs (AddCommGroup (X.corner Y 0))
  add_comp _ _ _ f f' g := hom_ext (Matrix.mul_add (mat g) (mat f) (mat f'))
  comp_add _ _ _ f g g' := hom_ext (Matrix.add_mul (mat g) (mat g') (mat f))

@[simp]
theorem mat_add (f g : X ⟶ Y) : mat (f + g) = mat f + mat g := rfl

@[simp]
theorem mat_zero : mat (0 : X ⟶ Y) = 0 := rfl

/-- The direct sum of two summands. -/
abbrev sum (X Y : Summand H) : Summand H where
  Index := X.Index ⊕ Y.Index
  obj := Sum.elim X.obj Y.obj
  shift := Sum.elim X.shift Y.shift
  idem := Matrix.fromBlocks X.idem 0 0 Y.idem
  idem_mem := by
    rintro (i | i) (j | j)
    · exact X.idem_mem i j
    · exact zero_mem _
    · exact zero_mem _
    · exact Y.idem_mem i j
  idem_mul_idem := by
    rw [Matrix.fromBlocks_multiply]
    simp [X.idem_mul_idem, Y.idem_mul_idem]

/-- The inclusions and projections of a direct sum. -/
abbrev sumBicone (X Y : Summand H) : BinaryBicone X Y where
  pt := sum X Y
  fst := ofMat (Matrix.fromCols X.idem 0) (by
    refine ⟨?_, ?_, ?_⟩
    · rintro i (j | j)
      · exact X.idem_mem_corner.1 i j
      · exact zero_mem _
    · rw [Matrix.mul_fromCols, X.idem_mul_idem, Matrix.mul_zero]
    · rw [Matrix.fromCols_mul_fromBlocks]
      simp [X.idem_mul_idem])
  snd := ofMat (Matrix.fromCols 0 Y.idem) (by
    refine ⟨?_, ?_, ?_⟩
    · rintro i (j | j)
      · exact zero_mem _
      · exact Y.idem_mem_corner.1 i j
    · rw [Matrix.mul_fromCols, Y.idem_mul_idem, Matrix.mul_zero]
    · rw [Matrix.fromCols_mul_fromBlocks]
      simp [Y.idem_mul_idem])
  inl := ofMat (Matrix.fromRows X.idem 0) (by
    refine ⟨?_, ?_, ?_⟩
    · rintro (i | i) j
      · exact X.idem_mem_corner.1 i j
      · exact zero_mem _
    · rw [Matrix.fromBlocks_mul_fromRows]
      simp [X.idem_mul_idem]
    · rw [Matrix.fromRows_mul, X.idem_mul_idem, Matrix.zero_mul])
  inr := ofMat (Matrix.fromRows 0 Y.idem) (by
    refine ⟨?_, ?_, ?_⟩
    · rintro (i | i) j
      · exact zero_mem _
      · exact Y.idem_mem_corner.1 i j
    · rw [Matrix.fromBlocks_mul_fromRows]
      simp [Y.idem_mul_idem]
    · rw [Matrix.fromRows_mul, Y.idem_mul_idem, Matrix.zero_mul])
  inl_fst := hom_ext ((Matrix.fromCols_mul_fromRows _ _ _ _).trans (by simp [X.idem_mul_idem]))
  inl_snd := hom_ext ((Matrix.fromCols_mul_fromRows _ _ _ _).trans (by simp))
  inr_fst := hom_ext ((Matrix.fromCols_mul_fromRows _ _ _ _).trans (by simp))
  inr_snd := hom_ext ((Matrix.fromCols_mul_fromRows _ _ _ _).trans (by simp [Y.idem_mul_idem]))

/-- Any two summands have a direct sum. -/
instance : HasBinaryBiproducts (Summand H) where
  has_binary_biproduct X Y := hasBinaryBiproduct_of_total (sumBicone X Y) (hom_ext (by
    change Matrix.fromRows X.idem 0 * Matrix.fromCols X.idem 0 +
      Matrix.fromRows 0 Y.idem * Matrix.fromCols 0 Y.idem = Matrix.fromBlocks X.idem 0 0 Y.idem
    rw [Matrix.fromRows_mul_fromCols, Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_add]
    simp [X.idem_mul_idem, Y.idem_mul_idem]))

/-- The summand without indices. -/
abbrev empty (H : GradedHoms O A) : Summand H where
  Index := Empty
  obj := Empty.elim
  shift := Empty.elim
  idem := 0
  idem_mem i := i.elim
  idem_mul_idem := Matrix.mul_zero _

/-- The summand without indices is a zero object. -/
instance : HasZeroObject (Summand H) where
  zero := ⟨empty H, (IsZero.iff_id_eq_zero _).2 (hom_ext rfl)⟩

/-- Finitely many summands have a direct sum. -/
instance : HasFiniteBiproducts (Summand H) :=
  have : HasFiniteProducts (Summand H) := hasFiniteProducts_of_has_binary_and_terminal
  HasFiniteBiproducts.of_hasFiniteProducts

/-! ### Shifts -/

/-- A summand with its shifts raised. -/
abbrev shiftObj (a : ℤ) (X : Summand H) : Summand H where
  Index := X.Index
  obj := X.obj
  shift i := X.shift i + a
  idem := X.idem
  idem_mem i j := H.mem_of_eq (X.idem_mem i j) (by ring)
  idem_mul_idem := X.idem_mul_idem

/-- A shift of the source raises the degrees of the homomorphisms. -/
theorem mem_corner_shiftObj_left {a N : ℤ} {f : Matrix Y.Index X.Index A} :
    f ∈ (shiftObj a X).corner Y N ↔ f ∈ X.corner Y (N + a) :=
  and_congr_left' (forall₂_congr fun i j => by
    rw [show N + (X.shift j + a) - Y.shift i = N + a + X.shift j - Y.shift i by ring])

/-- A shift of the target lowers the degrees of the homomorphisms. -/
theorem mem_corner_shiftObj_right {a N : ℤ} {f : Matrix Y.Index X.Index A} :
    f ∈ X.corner (shiftObj a Y) N ↔ f ∈ X.corner Y (N - a) :=
  and_congr_left' (forall₂_congr fun i j => by
    rw [show N + X.shift j - (Y.shift i + a) = N - a + X.shift j - Y.shift i by ring])

/-- The functor that raises the shifts. -/
abbrev shiftBy (a : ℤ) : Summand H ⥤ Summand H where
  obj := shiftObj a
  map {X Y} f := ofMat (X := shiftObj a X) (Y := shiftObj a Y) (mat (X := X) (Y := Y) f)
    (mem_corner_shiftObj_left.2 (mem_corner_shiftObj_right.2
      (mem_corner_of_eq (mat_mem f) (by ring))))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The identity of a summand, between two shifts of it by the same amount. -/
theorem mat_eqToHom {a b : ℤ} (h : a = b) (h' : shiftObj a X = shiftObj b X) :
    mat (eqToHom h') = X.idem := by
  subst h
  rfl

/-- A shift by zero changes nothing. -/
def shiftZero (X : Summand H) : shiftObj 0 X ≅ X where
  hom := ofMat (X := shiftObj 0 X) (Y := X) X.idem
    ⟨fun i j => H.mem_of_eq (X.idem_mem i j) (by ring), X.idem_mul_idem, X.idem_mul_idem⟩
  inv := ofMat (X := X) (Y := shiftObj 0 X) X.idem
    ⟨fun i j => H.mem_of_eq (X.idem_mem i j) (by ring), X.idem_mul_idem, X.idem_mul_idem⟩
  hom_inv_id := hom_ext X.idem_mul_idem
  inv_hom_id := hom_ext X.idem_mul_idem

/-- A shift by a sum is a composite of shifts. -/
def shiftAdd (X : Summand H) (a b : ℤ) : shiftObj (a + b) X ≅ shiftObj b (shiftObj a X) where
  hom := ofMat (X := shiftObj (a + b) X) (Y := shiftObj b (shiftObj a X)) X.idem
    ⟨fun i j => H.mem_of_eq (X.idem_mem i j) (by ring), X.idem_mul_idem, X.idem_mul_idem⟩
  inv := ofMat (X := shiftObj b (shiftObj a X)) (Y := shiftObj (a + b) X) X.idem
    ⟨fun i j => H.mem_of_eq (X.idem_mem i j) (by ring), X.idem_mul_idem, X.idem_mul_idem⟩
  hom_inv_id := hom_ext X.idem_mul_idem
  inv_hom_id := hom_ext X.idem_mul_idem

/-- The shifts form an action of the integers. -/
def shiftCore : ShiftMkCore (Summand H) ℤ where
  F := shiftBy
  zero := NatIso.ofComponents shiftZero fun f =>
    hom_ext ((idem_mul (mat_mem f)).trans (mul_idem (mat_mem f)).symm)
  add a b := NatIso.ofComponents (fun X => shiftAdd X a b) fun f =>
    hom_ext ((idem_mul (mat_mem f)).trans (mul_idem (mat_mem f)).symm)
  assoc_hom_app a b c X := by
    refine hom_ext ?_
    rw [mat_comp, mat_comp, mat_comp, mat_eqToHom (add_assoc a b c)]
    change X.idem * X.idem = X.idem * X.idem * X.idem
    rw [X.idem_mul_idem, X.idem_mul_idem]
  zero_add_hom_app a X := by
    refine hom_ext ?_
    rw [mat_comp, mat_eqToHom (zero_add a)]
    exact X.idem_mul_idem.symm
  add_zero_hom_app a X := by
    refine hom_ext ?_
    rw [mat_comp, mat_eqToHom (add_zero a)]
    exact X.idem_mul_idem.symm

/-- The summands with their shifts. -/
instance : HasShift (Summand H) ℤ := hasShiftMk _ _ shiftCore

/-! ### Decompositions -/

variable {J : Type} {P : J → Summand H}

/-- The matrix of a sum of homomorphisms. -/
theorem mat_sum {K : Type} (t : Finset K) (f : K → (X ⟶ Y)) :
    mat (∑ k ∈ t, f k) = ∑ k ∈ t, mat (f k) :=
  map_sum (⟨⟨mat, mat_zero⟩, mat_add⟩ : (X ⟶ Y) →+ Matrix Y.Index X.Index A) f t

/-- The terms of a decomposition as shifted members of the family. -/
abbrev term {K : Type} (P : J → Summand H) (s : K → J × ℤ) (k : K) : Summand H :=
  shiftObj (s k).2 (P (s k).1)

/-- An isomorphism with a direct sum of shifted members of a family is a decomposition. -/
abbrev ofIso {K : Type} [Fintype K] (s : K → J × ℤ) (e : X ≅ ⨁ term P s) :
    Decomposition P X where
  Index := K
  index j := (s j).1
  shift j := (s j).2
  incl j := mat (X := term P s j) (biproduct.ι (term P s) j ≫ e.inv)
  proj j := mat (Y := term P s j) (e.hom ≫ biproduct.π (term P s) j)
  incl_mem j := mem_corner_of_eq (mem_corner_shiftObj_left.1 (mat_mem _)) (zero_add _)
  proj_mem j := mem_corner_of_eq (mem_corner_shiftObj_right.1 (mat_mem _)) (zero_sub _)
  proj_mul_incl_self j := by
    rw [← mat_comp, Category.assoc, e.inv_hom_id_assoc, biproduct.ι_π_self]
    rfl
  proj_mul_incl j k h := by
    rw [← mat_comp, Category.assoc, e.inv_hom_id_assoc, biproduct.ι_π_ne _ h.symm]
    rfl
  sum_incl_mul_proj := by
    simp_rw [← mat_comp, Category.assoc]
    rw [← mat_sum, ← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π _ _)]
    rw [← Preadditive.sum_comp, biproduct.total, Category.id_comp, e.hom_inv_id]
    rfl

/-- The kinds and the shifts of the terms of a decomposition. -/
abbrev kind (d : Decomposition P X) (k : d.Index) : J × ℤ := (d.index k, d.shift k)

/-- A decomposition is an isomorphism with the direct sum of its terms. -/
def toIso (d : Decomposition P X) : X ≅ ⨁ term P (kind d) where
  hom := biproduct.lift fun k => ofMat (Y := term P (kind d) k) (d.proj k)
    (mem_corner_shiftObj_right.2 (mem_corner_of_eq (d.proj_mem k) (zero_sub _).symm))
  inv := biproduct.desc fun k => ofMat (X := term P (kind d) k) (d.incl k)
    (mem_corner_shiftObj_left.2 (mem_corner_of_eq (d.incl_mem k) (zero_add _).symm))
  hom_inv_id := by
    rw [biproduct.lift_desc]
    refine hom_ext ?_
    rw [mat_sum]
    exact d.sum_incl_mul_proj
  inv_hom_id := by
    refine biproduct.hom_ext' _ _ fun j => biproduct.hom_ext _ _ fun k => ?_
    rw [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, Category.comp_id]
    by_cases h : j = k
    · subst h
      rw [biproduct.ι_π_self]
      exact hom_ext (d.proj_mul_incl_self j)
    · rw [biproduct.ι_π_ne _ h]
      exact hom_ext (d.proj_mul_incl k j (Ne.symm h))

/-! ### Multiplicities -/

open LinkPoly in
/-- The multiplicities of a decomposition count its terms by kind and shift. -/
theorem multiplicity_eq_toRatFunc_iff (d : Decomposition P X) (m : J → ℤ[T;T⁻¹]) :
    (∀ i, d.multiplicity i = toRatFunc (m i)) ↔
      ∀ i a, (m i).coeff a = Nat.card {k // kind d k = (i, a)} := by
  classical
  let p : J → ℤ[T;T⁻¹] := fun i => ∑ k, if d.index k = i then LaurentPolynomial.T (d.shift k) else 0
  have hp : ∀ i, d.multiplicity i = toRatFunc (p i) := fun i => by
    rw [Decomposition.multiplicity, Finsupp.finsetSum_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finsupp.single_apply, apply_ite toRatFunc, map_zero, toRatFunc, LaurentPolynomial.eval₂_T]
    congr 1
    simp
  have hc : ∀ i a, (p i).coeff a = Nat.card {k // kind d k = (i, a)} := fun i a => by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, AddMonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h1 : d.index k = i <;> by_cases h2 : d.shift k = a <;> simp [Prod.ext_iff, h1, h2]
  refine forall_congr' fun i => ?_
  rw [hp, Checks.JonesStability.toRatFunc_injective.eq_iff, LaurentPolynomial.ext_iff]
  exact forall_congr' fun a => by rw [← hc, eq_comm]

/-- **The multiplicities of the decompositions of a summand are its graded multiplicities.** -/
theorem isGradedMultiplicity_iff {m : J → ℤ[T;T⁻¹]} :
    IsGradedMultiplicity P X m ↔
      ∃ d : Decomposition P X, ∀ i, d.multiplicity i = LinkPoly.toRatFunc (m i) := by
  simp_rw [multiplicity_eq_toRatFunc_iff]
  constructor
  · rintro ⟨n, s, ⟨e⟩, h⟩
    exact ⟨ofIso s e, h⟩
  · rintro ⟨d, h⟩
    let e := Fintype.equivFin d.Index
    refine ⟨_, fun j => kind d (e.symm j),
      ⟨toIso d ≪≫ (biproduct.reindex e.symm (term P (kind d))).symm⟩, fun i a => ?_⟩
    rw [h]
    exact congrArg _ (Nat.card_congr (e.subtypeEquiv fun k => by simp))

end Published3.Links.SummandCategory
