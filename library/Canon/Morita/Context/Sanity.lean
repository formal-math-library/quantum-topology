/-
Tests for Morita contexts and their morphisms: the identity context of the complex `2 × 2`
matrices, the two pairings and their associativity, the comparison with the adjoint
equivalences of Mathlib, the inverse and the composite, an algebra with no Morita context to
the rationals, the Morita context between the rationals and the `2 × 2` rational matrices,
the automorphisms `(-1, -1)` and `(-1, 1)` of an identity context, and the comparison with the
Morita contexts between monoid objects of a monoidal category and their morphisms.
-/
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Ring.PUnit
import Mathlib.Data.Matrix.Basic
import Canon.Lemmas.Morita.MatrixContext
import Canon.Lemmas.Morita.ToBimod
import Canon.Morita.Context
import Canon.Morita.ContextOps

namespace Morita.ContextSanity

open CategoryTheory Bicategory MulOpposite Bimodule
open scoped Matrix TensorProduct

attribute [local instance] Bimod.monBicategory

/-- In the identity Morita context of `A`, the map `ε` is the multiplication `a ⊗ b ↦ a b` and
`η` is `b ↦ 1 ⊗ b`. -/
theorem refl_counit_unit (k : Type) [CommRing k] (A : Alg2 k) (a b : A) :
    (Context.refl A).counit.hom (tmul (𝟙 A : A ⟶ A).str (𝟙 A : A ⟶ A).str a b) = a * b ∧
      (Context.refl A).unit.hom b = tmul (𝟙 A : A ⟶ A).str (𝟙 A : A ⟶ A).str (1 : A) b :=
  ⟨rfl, rfl⟩

/-- The algebra of complex `2 × 2` matrices. -/
abbrev matrixComplex : Alg2 ℂ :=
  Alg2.of ℂ (Matrix (Fin 2) (Fin 2) ℂ)

/-- The Morita context of the complex `2 × 2` matrices with themselves: both bimodules are the
matrices, `ε` is the multiplication and `η⁻¹` is the multiplication. -/
theorem refl_matrixComplex (a b : Matrix (Fin 2) (Fin 2) ℂ) :
    (Context.refl matrixComplex).M = 𝟙 matrixComplex ∧
      (Context.refl matrixComplex).N = 𝟙 matrixComplex ∧
      (Context.refl matrixComplex).counit.hom
        (tmul (𝟙 matrixComplex : matrixComplex ⟶ matrixComplex).str
          (𝟙 matrixComplex : matrixComplex ⟶ matrixComplex).str a b) = a * b ∧
      (Context.refl matrixComplex).unit.inv
        (tmul (𝟙 matrixComplex : matrixComplex ⟶ matrixComplex).str
          (𝟙 matrixComplex : matrixComplex ⟶ matrixComplex).str a b) = a * b :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The two pairings `(n, m) = ε (n ⊗ m)` and `[m, n] = η⁻¹ (m ⊗ n)` of a Morita context are
associative: `m · (n, m') = [m, n] · m'` and `(n, m) · n' = n · [m, n']`. -/
theorem pairing_assoc (k : Type) [CommRing k] (A B : Alg2 k) (c : Context A B)
    (m m' : c.M.carrier) (n n' : c.N.carrier) :
    c.M.str.rsmul (op (c.counit.hom (tmul c.N.str c.M.str n m'))) m =
        c.M.str.lsmul (c.unit.inv (tmul c.M.str c.N.str m n)) m' ∧
      c.N.str.lsmul (c.counit.hom (tmul c.N.str c.M.str n m)) n' =
        c.N.str.rsmul (op (c.unit.inv (tmul c.M.str c.N.str m n'))) n :=
  ⟨c.rsmul_counit m n m', c.lsmul_counit n m n'⟩

/-- The adjoint equivalence from `B` to `A` in the Morita bicategory, in the sense of Mathlib,
given by a Morita context between `A` and `B`. -/
def toEquivalence {k : Type} [CommRing k] {A B : Alg2 k} (c : Context A B) :
    Bicategory.Equivalence B A where
  hom := c.M
  inv := c.N
  unit := c.unit
  counit := c.counit
  left_triangle := by
    ext1
    simp only [leftZigzagIso_hom, leftZigzag, bicategoricalComp, Iso.trans_hom, Iso.symm_hom]
    rw [← c.left_triangle]
    simp [BicategoricalCoherence.iso]

/-- The Morita context between `A` and `B` given by an adjoint equivalence from `B` to `A` in
the Morita bicategory, in the sense of Mathlib. -/
def ofEquivalence {k : Type} [CommRing k] {A B : Alg2 k} (e : Bicategory.Equivalence B A) :
    Context A B where
  M := e.hom
  N := e.inv
  unit := e.unit
  counit := e.counit
  left_triangle := by
    have h := congrArg (· ≫ (ρ_ e.hom).hom) e.left_triangle_hom
    simpa [leftZigzag, bicategoricalComp, BicategoricalCoherence.iso] using h
  right_triangle := by
    have h := congrArg (· ≫ (λ_ e.inv).hom) e.right_triangle_hom
    simpa [rightZigzag, bicategoricalComp, BicategoricalCoherence.iso] using h

/-- The Morita contexts between `A` and `B` are the adjoint equivalences from `B` to `A` in the
Morita bicategory. -/
theorem ofEquivalence_toEquivalence (k : Type) [CommRing k] (A B : Alg2 k) (c : Context A B)
    (e : Bicategory.Equivalence B A) :
    ofEquivalence (toEquivalence c) = c ∧ toEquivalence (ofEquivalence e) = e :=
  ⟨rfl, rfl⟩

/-- The inverse of a Morita context exchanges the two bimodules and inverts `ε` and `η`; the
inverse of the inverse is the given context. -/
theorem symm_data (k : Type) [CommRing k] (A B : Alg2 k) (c : Context A B) :
    c.symm.M = c.N ∧ c.symm.N = c.M ∧ c.symm.counit = c.unit.symm ∧
      c.symm.unit = c.counit.symm ∧ c.symm.symm = c :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The pairings of the composite of two Morita contexts:
`(n ⊗ n', m' ⊗ m) = (n, (n', m') · m)` and `[m' ⊗ m, n ⊗ n'] = [m', [m, n] · n']`. -/
theorem comp_pairings (k : Type) [CommRing k] (A B C : Alg2 k) (c : Context A B)
    (d : Context B C) (n : c.N.carrier) (n' : d.N.carrier) (m' : d.M.carrier) (m : c.M.carrier) :
    (c.comp d).M = d.M ≫ c.M ∧ (c.comp d).N = c.N ≫ d.N ∧
      (c.comp d).counit.hom (tmul (c.N ≫ d.N).str (d.M ≫ c.M).str (tmul c.N.str d.N.str n n')
          (tmul d.M.str c.M.str m' m)) =
        c.counit.hom (tmul c.N.str c.M.str n
          (c.M.str.lsmul (d.counit.hom (tmul d.N.str d.M.str n' m')) m)) ∧
      (c.comp d).unit.inv (tmul (d.M ≫ c.M).str (c.N ≫ d.N).str (tmul d.M.str c.M.str m' m)
          (tmul c.N.str d.N.str n n')) =
        d.unit.inv (tmul d.M.str d.N.str m'
          (d.N.str.lsmul (c.unit.inv (tmul c.M.str c.N.str m n)) n')) :=
  ⟨rfl, rfl, Context.compCounit_hom_tmul c d n n' m' m, Context.compUnitInv_hom_tmul c d m' m n n'⟩

/-- There is no Morita context between the rationals and the zero algebra. -/
theorem isEmpty_context_rat_punit : IsEmpty (Context (Alg2.of ℚ ℚ) (Alg2.of ℚ PUnit)) := by
  refine ⟨fun c => ?_⟩
  have hM : ∀ m : c.M.carrier, m = 0 := fun m => by
    have h₁ : c.M.str.lsmul (1 : PUnit) m = m := by rw [map_one]; rfl
    have h₀ : c.M.str.lsmul (0 : PUnit) m = 0 := by rw [map_zero]; rfl
    exact h₁.symm.trans h₀
  have hz : ∀ z : (c.N ≫ c.M).carrier, z = 0 := fun z => by
    induction z using Tensor.induction_on with
    | zero => rfl
    | tmul n m => rw [hM m, map_zero]
    | add z w hz hw => rw [hz, hw, add_zero]
  have h1 : c.counit.hom (c.counit.inv (1 : ℚ)) = (1 : ℚ) :=
    Alg2.inv_hom_apply c.counit (1 : ℚ)
  rw [hz (c.counit.inv (1 : ℚ)), map_zero] at h1
  exact zero_ne_one (α := ℚ) h1

/-- There is no Morita context between the zero algebra and the rationals either: both `ε` and `η`
are isomorphisms. -/
theorem isEmpty_context_punit_rat : IsEmpty (Context (Alg2.of ℚ PUnit) (Alg2.of ℚ ℚ)) :=
  ⟨fun c => isEmpty_context_rat_punit.false c.symm⟩

/-- The rational numbers and the algebra of `2 × 2` rational matrices are joined by a Morita
context, that of the column vectors and the row vectors, although they are not isomorphic as
algebras. -/
theorem nonempty_context_rat_matrix :
    Nonempty (Context (Alg2.of ℚ ℚ) (Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))) ∧
      IsEmpty (ℚ ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) := by
  refine ⟨⟨Context.matrix ℚ (Fin 2)⟩, ⟨fun e => ?_⟩⟩
  have h : (!![0, 1; 0, 0] * !![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ) =
      !![0, 0; 1, 0] * !![0, 1; 0, 0] :=
    e.symm.injective (by rw [map_mul, map_mul, mul_comm])
  have h₁ := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h₁

/-- In the Morita context between a commutative ring `k` and the matrix algebra `M_ι(k)`, the
map `ε` sends a row and a column to their product `v ⬝ᵥ w` in `k`, and `η⁻¹` sends a column and
a row to their product, the matrix with entries `w i * v j`. -/
theorem matrix_pairings (k : Type) [CommRing k] (ι : Type) [Fintype ι] [DecidableEq ι]
    [Inhabited ι] (v w : ι → k) :
    (Context.matrix k ι).counit.hom
        (tmul (Context.matrix k ι).N.str (Context.matrix k ι).M.str v w) = v ⬝ᵥ w ∧
      (Context.matrix k ι).unit.inv
        (tmul (Context.matrix k ι).M.str (Context.matrix k ι).N.str w v) =
          Matrix.vecMulVec w v :=
  ⟨rfl, rfl⟩

/-- The map `x ↦ -x` of a bimodule to itself. -/
def negHom {k : Type} [CommRing k] {A B : Alg2 k} (M : A ⟶ B) : M ⟶ M :=
  BimoduleCat.Hom.mk' (-LinearMap.id)
    ⟨fun a x => by simp only [LinearMap.neg_apply, LinearMap.id_coe, id_eq, map_neg],
      fun b x => by simp only [LinearMap.neg_apply, LinearMap.id_coe, id_eq, map_neg]⟩

@[simp]
theorem negHom_apply {k : Type} [CommRing k] {A B : Alg2 k} (M : A ⟶ B) (x : M.carrier) :
    negHom M x = -x :=
  rfl

/-- The pair `(-1, -1)` is an automorphism of the identity Morita context of the complex
`2 × 2` matrices. -/
theorem exists_hom_neg_neg :
    ∃ p : Context.Hom (Context.refl matrixComplex) (Context.refl matrixComplex),
      (∀ x, p.f x = -x) ∧ ∀ x, p.g x = -x := by
  refine ⟨⟨negHom _, negHom _, ?_, ?_⟩, fun x => rfl, fun x => rfl⟩
  · refine Alg2.hom₂_ext_apply fun x => ?_
    show tmul (regular ℂ (Matrix (Fin 2) (Fin 2) ℂ)) (regular ℂ (Matrix (Fin 2) (Fin 2) ℂ))
        (-(1 : Matrix (Fin 2) (Fin 2) ℂ)) (-x) =
      tmul (regular ℂ (Matrix (Fin 2) (Fin 2) ℂ)) (regular ℂ (Matrix (Fin 2) (Fin 2) ℂ))
        (1 : Matrix (Fin 2) (Fin 2) ℂ) x
    simp only [map_neg, LinearMap.neg_apply, neg_neg]
  · refine Alg2.hom₂_ext₂ fun x y => ?_
    exact @neg_mul_neg (Matrix (Fin 2) (Fin 2) ℂ) _ _ x y

/-- The pair `(-1, 1)` is not a morphism of the identity Morita context of the complex `2 × 2`
matrices to itself. -/
theorem not_exists_hom_neg_id :
    ¬ ∃ p : Context.Hom (Context.refl matrixComplex) (Context.refl matrixComplex),
      (∀ x, p.f x = -x) ∧ ∀ x, p.g x = x := by
  rintro ⟨p, hf, hg⟩
  have e₁ : p.f (1 : Matrix (Fin 2) (Fin 2) ℂ) = -(1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    hf (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have e₂ : p.g (1 : Matrix (Fin 2) (Fin 2) ℂ) = (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    hg (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have h : @HMul.hMul (Matrix (Fin 2) (Fin 2) ℂ) (Matrix (Fin 2) (Fin 2) ℂ) _ _
      (p.g (1 : Matrix (Fin 2) (Fin 2) ℂ)) (p.f (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) * 1 :=
    Context.Hom.counit_apply p (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ)
  rw [e₁, e₂, one_mul, one_mul] at h
  have h' := congrFun (congrFun h 0) 0
  simp only [Matrix.neg_apply, Matrix.one_apply_eq] at h'
  have h2 : (2 : ℂ) = 0 := by
    rw [← one_add_one_eq_two]
    nth_rewrite 1 [← h']
    exact neg_add_cancel 1
  exact two_ne_zero h2

/-- The pair of identity maps is a morphism from every Morita context to itself. -/
theorem exists_hom_id (k : Type) [CommRing k] (A B : Alg2 k) (c : Context A B) :
    ∃ p : Context.Hom c c, p.f = 𝟙 c.M ∧ p.g = 𝟙 c.N :=
  ⟨𝟙 c, rfl, rfl⟩

/-- The componentwise composite of two morphisms of Morita contexts is a morphism. -/
theorem exists_hom_comp (k : Type) [CommRing k] (A B : Alg2 k) (c c' c'' : Context A B)
    (p : Context.Hom c c') (q : Context.Hom c' c'') :
    ∃ r : Context.Hom c c'', r.f = p.f ≫ q.f ∧ r.g = p.g ≫ q.g :=
  ⟨CategoryStruct.comp (obj := Context A B) p q, rfl, rfl⟩

/-- A morphism `(f, g)` of Morita contexts preserves the two pairings:
`(g n, f m) = (n, m)` and `[f m, g n] = [m, n]`. -/
theorem hom_pairings (k : Type) [CommRing k] (A B : Alg2 k) (c c' : Context A B)
    (p : Context.Hom c c') (m : c.M.carrier) (n : c.N.carrier) :
    c'.counit.hom (tmul c'.N.str c'.M.str (p.g n) (p.f m)) =
        c.counit.hom (tmul c.N.str c.M.str n m) ∧
      c'.unit.inv (tmul c'.M.str c'.N.str (p.f m) (p.g n)) =
        c.unit.inv (tmul c.M.str c.N.str m n) :=
  ⟨Context.Hom.counit_apply p n m, Context.Hom.unit_inv_apply p m n⟩

/-- The identity morphism of a Morita context is the pair of identities, and morphisms are
composed componentwise. -/
theorem hom_id_comp (k : Type) [CommRing k] (A B : Alg2 k) (c c' c'' : Context A B) (p : c ⟶ c')
    (q : c' ⟶ c'') :
    Context.Hom.f (𝟙 c) = 𝟙 c.M ∧ Context.Hom.g (𝟙 c) = 𝟙 c.N ∧
      Context.Hom.f (p ≫ q) = Context.Hom.f p ≫ Context.Hom.f q ∧
      Context.Hom.g (p ≫ q) = Context.Hom.g p ≫ Context.Hom.g q :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The first map of a morphism of Morita contexts is bijective: both contexts have the same
pairings. -/
theorem bijective_hom_f (k : Type) [CommRing k] (A B : Alg2 k) (c c' : Context A B)
    (p : Context.Hom c c') : Function.Bijective fun m : c.M.carrier => (p.f m : c'.M.carrier) := by
  constructor
  · intro x y h
    have hz : ∀ z : (c.N ≫ c.M).carrier,
        c.M.str.rsmul (op (c.counit.hom z)) x = c.M.str.rsmul (op (c.counit.hom z)) y := fun z => by
      induction z using Tensor.induction_on with
      | zero => simp
      | tmul n m =>
        rw [c.rsmul_counit, c.rsmul_counit, ← Context.Hom.unit_inv_apply p,
          ← Context.Hom.unit_inv_apply p, show p.f x = p.f y from h]
      | add z w hz hw => simp only [map_add, MulOpposite.op_add, LinearMap.add_apply, hz, hw]
    simpa using hz (c.counit.inv (1 : A.carrier))
  · intro x
    have hz : ∀ z : (c.N ≫ c.M).carrier,
        ∃ m : c.M.carrier, p.f m = c'.M.str.rsmul (op (c.counit.hom z)) x := fun z => by
      induction z using Tensor.induction_on with
      | zero => exact ⟨0, by simp⟩
      | tmul n m =>
        exact ⟨c.M.str.lsmul (c'.unit.inv (tmul c'.M.str c'.N.str x (p.g n))) m, by
          rw [← Context.Hom.counit_apply p, c'.rsmul_counit, Alg2.map_lsmul]⟩
      | add z w hz hw =>
        obtain ⟨m, hm⟩ := hz
        obtain ⟨n, hn⟩ := hw
        exact ⟨m + n, by simp only [map_add, MulOpposite.op_add, LinearMap.add_apply, hm, hn]⟩
    simpa using hz (c.counit.inv (1 : A.carrier))

/-- Link with `CategoryTheory.MoritaContext`, the Morita contexts between monoid objects of a
monoidal category. A Morita context `c` between two `k`-algebras gives the Morita context
`c.toMoritaContext` between their monoid objects of `k`-modules: its two bimodule objects are
the bimodules of `c` with their four actions, its counit sends the class of `n ⊗ m` to
`ε (n ⊗ m)`, and the inverse of its unit sends the class of `m ⊗ n` to `η⁻¹ (m ⊗ n)`. -/
theorem toMoritaContext_data (k : Type) [CommRing k] (A B : Alg2 k) (c : Context A B) (a : A)
    (b : B) (m : c.M.carrier) (n : c.N.carrier) :
    c.toMoritaContext.M.actLeft (b ⊗ₜ[k] m) = c.M.str.lsmul b m ∧
      c.toMoritaContext.M.actRight (m ⊗ₜ[k] a) = c.M.str.rsmul (op a) m ∧
      c.toMoritaContext.N.actLeft (a ⊗ₜ[k] n) = c.N.str.lsmul a n ∧
      c.toMoritaContext.N.actRight (n ⊗ₜ[k] b) = c.N.str.rsmul (op b) n ∧
      c.toMoritaContext.adj.counit.hom
          (bimodπ c.toMoritaContext.N c.toMoritaContext.M (n ⊗ₜ[k] m)) =
        c.counit.hom (tmul c.N.str c.M.str n m) ∧
      (inv c.toMoritaContext.adj.unit).hom
          (bimodπ c.toMoritaContext.M c.toMoritaContext.N (m ⊗ₜ[k] n)) =
        c.unit.inv (tmul c.M.str c.N.str m n) := by
  refine ⟨rfl, rfl, rfl, rfl, Context.bimodCounit_hom_bimodπ c n m, ?_⟩
  have h : inv c.toMoritaContext.adj.unit = (Context.bimodUnit c).inv :=
    IsIso.Iso.inv_hom (Context.bimodUnit c)
  rw [h]
  exact Context.bimodUnit_inv_bimodπ c m n

/-- Link with `CategoryTheory.MoritaContext.Hom`, the morphisms of Morita contexts between
monoid objects of a monoidal category. A morphism `(f, g)` of Morita contexts between two
`k`-algebras is a morphism in that sense between the corresponding Morita contexts of monoid
objects of `k`-modules, with the same two maps. -/
theorem toMoritaContextHom_apply (k : Type) [CommRing k] (A B : Alg2 k) (c c' : Context A B)
    (p : Context.Hom c c') (m : c.M.carrier) (n : c.N.carrier) :
    p.toMoritaContextHom.f.hom m = p.f m ∧ p.toMoritaContextHom.g.hom n = p.g n :=
  ⟨rfl, rfl⟩

/-- Conversely, every morphism in the sense of `CategoryTheory.MoritaContext.Hom` between the
Morita contexts of monoid objects of `k`-modules given by two Morita contexts `c` and `c'`
between `k`-algebras comes from exactly one morphism of Morita contexts from `c` to `c'`: the
two notions of a morphism agree. -/
theorem existsUnique_toMoritaContextHom (k : Type) [CommRing k] (A B : Alg2 k)
    (c c' : Context A B) (q : c.toMoritaContext.Hom c'.toMoritaContext) :
    ∃! p : Context.Hom c c', p.toMoritaContextHom = q :=
  (Context.homEquiv c c').bijective.existsUnique q

end Morita.ContextSanity
