import Canon.Lemmas.StatementNotions.WebsterWilliamson.AlgebraicQuotient
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.ParabolicStack

/-!
# Quotients by groups of triangular matrices

The invertible upper triangular block matrices are an affine algebraic group: its points have free
entries in the blocks and above them, with an invertible determinant. So their quotients are
algebraic.

## Main results

* `WebsterWilliamson.parabolicSubgroup.exists_corepresentableBy`: the upper triangular block
  matrices are an affine algebraic group.
* `WebsterWilliamson.parabolicStack.isAlgebraic`: the quotient of the closures of the Bruhat cells
  of a braid word is algebraic.
-/

open CategoryTheory Matrix

noncomputable section

namespace WebsterWilliamson

variable {n : ℕ} {ι : Type}

namespace parabolicSubgroup

/-- The places in and above the blocks of a family of block matrices. -/
abbrev Place (b : ι → Fin n → Fin n) : Type :=
  {p : ι × Fin n × Fin n // b p.1 p.2.1 ≤ b p.1 p.2.2}

variable {b : ι → Fin n → Fin n} {A B : Type*} [CommRing A] [CommRing B]

/-- The upper triangular block matrices with the given entries. -/
def ofEntries (v : Place b → A) (i : ι) : Matrix (Fin n) (Fin n) A :=
  .of fun p q ↦ if h : b i p ≤ b i q then v ⟨(i, p, q), h⟩ else 0

theorem ofEntries_apply (v : Place b → A) (p : Place b) :
    ofEntries v p.1.1 p.1.2.1 p.1.2.2 = v p :=
  dif_pos p.2

theorem blockTriangular_ofEntries (v : Place b → A) (i : ι) :
    BlockTriangular (ofEntries v i) (b i) := fun _ _ h ↦
  dif_neg h.not_ge

theorem map_ofEntries (f : A →+* B) (v : Place b → A) (i : ι) :
    (ofEntries v i).map f = ofEntries (fun p ↦ f (v p)) i := by
  ext p q
  simp only [ofEntries, map_apply, of_apply]
  split_ifs <;> simp

theorem ofEntries_entries (y : ∀ i, parabolicSubgroup (b i) A) (i : ι) :
    ofEntries (fun p : Place b ↦ (y p.1.1).1.1 p.1.2.1 p.1.2.2) i = (y i).1.1 := by
  ext p q
  simp only [ofEntries, of_apply]
  split_ifs with h
  · rfl
  · exact ((y i).2 (not_le.1 h)).symm

variable (b) (k : Type) [Field k]

/-- The points of a product of groups of upper triangular block matrices. -/
def points : CommAlgCat.{0} k ⥤ GrpCat.{0} where
  obj A := .of (∀ i, parabolicSubgroup (b i) A)
  map f := GrpCat.ofHom (MonoidHom.pi fun i ↦
    (parabolicSubgroup.map _ f.hom.toRingHom).comp (Pi.evalMonoidHom _ i))

variable [Fintype ι]

/-- The product of the determinants of the universal matrices. -/
def determinant : MvPolynomial (Place b) k :=
  ∏ i, (ofEntries (MvPolynomial.X (σ := Place b)) i).det

variable {b k} in
theorem isUnit_map_determinant (f : MvPolynomial (Place b) k →+* B) :
    IsUnit (f (determinant b k)) ↔ ∀ i, IsUnit (ofEntries (fun p ↦ f (.X p)) i).det := by
  rw [determinant, map_prod, IsUnit.prod_univ_iff]
  exact forall_congr' fun i ↦ by rw [f.map_det, RingHom.mapMatrix_apply, map_ofEntries]

/-- The upper triangular block matrices are an affine algebraic group. -/
theorem exists_corepresentableBy : ∃ H : CommAlgCat.{0} k, Algebra.Smooth k H ∧
    Algebra.FiniteType k H ∧ Nonempty ((points b k ⋙ forget GrpCat).CorepresentableBy H) := by
  let H := Localization.Away (determinant b k)
  let x (p : Place b) : H := algebraMap (MvPolynomial (Place b) k) _ (.X p)
  have hx (i) : IsUnit (ofEntries x i).det :=
    (isUnit_map_determinant (algebraMap _ H)).1 (IsLocalization.Away.algebraMap_isUnit _) i
  refine ⟨.of k H, ?_, ?_, ⟨corepresentableByOfExistsUnique
    (fun i ↦ ⟨.mk'' _ (hx i), blockTriangular_ofEntries _ i⟩ : ∀ i, parabolicSubgroup (b i) H)
    fun B (y : ∀ i, parabolicSubgroup (b i) B) ↦ ?_⟩⟩
  · show Algebra.Smooth k H
    have : Algebra.Smooth k (MvPolynomial (Place b) k) := ⟨inferInstance, inferInstance⟩
    have : Algebra.Smooth (MvPolynomial (Place b) k) H := .of_isLocalization_Away (determinant b k)
    exact .comp k (MvPolynomial (Place b) k) H
  · show Algebra.FiniteType k H
    infer_instance
  · let v (p : Place b) : B := (y p.1.1).1.1 p.1.2.1 p.1.2.2
    let f : MvPolynomial (Place b) k →ₐ[k] B := MvPolynomial.aeval v
    have h : IsUnit (f (determinant b k)) := by
      refine (isUnit_map_determinant f.toRingHom).2 fun i ↦ ?_
      have e (p : Place b) : f.toRingHom (.X p) = v p := MvPolynomial.aeval_X ..
      simp_rw [e]
      rw [ofEntries_entries y i]
      exact (isUnit_iff_isUnit_det _).1 (y i).1.isUnit
    let g : H →ₐ[k] B := IsLocalization.liftAlgHom (M := Submonoid.powers (determinant b k))
      (f := f) (by
        rintro ⟨_, n, rfl⟩
        simpa using h.pow n)
    have hg (p : Place b) : g (x p) = v p :=
      (IsLocalization.lift_eq _ _).trans (MvPolynomial.aeval_X ..)
    refine ⟨CommAlgCat.ofHom g, funext fun i ↦ Subtype.ext (Units.ext ?_), fun g' hg' ↦ ?_⟩
    · refine (map_ofEntries g.toRingHom x i).trans ?_
      rw [← ofEntries_entries y i]
      exact congrArg (ofEntries · i) (funext hg)
    · refine CommAlgCat.hom_ext (Localization.algHom_ext _ (MvPolynomial.algHom_ext fun p ↦ ?_))
      refine Eq.trans ?_ (hg p).symm
      have h' := congr(($hg' p.1.1).1.1 p.1.2.1 p.1.2.2)
      exact (congrArg g'.hom (ofEntries_apply x p)).symm.trans h'

end parabolicSubgroup

open parabolicSubgroup

variable (k : Type) [Field k]

/-- The product of the closures of the Bruhat cells of a braid word and of one copy of the group of
the upper triangular matrices, modulo copies of this group, is algebraic. -/
instance parabolicStack.isAlgebraic (w : List (Fin (n - 1) × Bool)) :
    (parabolicStack w k).IsAlgebraic := by
  obtain ⟨H, _, -, ⟨h⟩⟩ := exists_corepresentableBy (fun _ : Fin (w.length + 1) ↦ id) k (n := n)
  obtain ⟨A, -, _, ⟨h'⟩⟩ := exists_corepresentableBy (levelBlocks w) k
  exact .of_corepresentableBy h h'

end WebsterWilliamson
