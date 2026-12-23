import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Simple
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Canon.Other.Proofs.Lemmas.Category.Split.Abelian

/-!
# Finite-dimensional graded vector spaces by homogeneous bases

`GradedVect k ι` is the category of finite-dimensional `ι`-graded vector spaces over `k`: an object
is a finite homogeneous basis, that is a finite type with a degree in `ι` for each element, and a
morphism is a matrix that preserves degrees. It is the semisimple category whose simple objects are
indexed by `ι`, and the underlying category of pointed and of Tambara–Yamagami fusion categories.

Morphisms act on row vectors: the matrix of `f ≫ g` is the product of those of `f` and of `g`.
-/

namespace Canon

open CategoryTheory Limits

universe v u

/-- A finite-dimensional vector space over `k` graded by a set `ι`, given by a homogeneous basis:
a finite type of basis vectors, each with its degree in `ι`. The space is the direct sum of its
graded pieces, and the piece of degree `i` has as basis the vectors of degree `i`. The linear maps
that preserve degrees, as matrices in these bases, make these spaces the category
`GradedVect.category`.



-/
structure GradedVect (k : Type v) (ι : Type u) where
  /-- The basis vectors. -/
  Index : Type u
  [fintype : Fintype Index]
  /-- The degree of a basis vector. -/
  degree : Index → ι

namespace GradedVect

instance instFintypeIndex {k : Type v} {ι : Type u} (X : GradedVect k ι) : Fintype X.Index :=
    X.fintype

section CommRing

variable {k : Type v} [CommRing k] {ι : Type u}

/-- The matrices between two homogeneous bases that preserve degrees: the entry at a pair of basis
vectors of different degrees vanishes. -/
def homSubmodule (X Y : GradedVect k ι) : Submodule k (Matrix X.Index Y.Index k) where
  carrier := {M | ∀ s t, X.degree s ≠ Y.degree t → M s t = 0}
  add_mem' hM hN s t hst := by simp [Matrix.add_apply, hM s t hst, hN s t hst]
  zero_mem' _ _ _ := rfl
  smul_mem' c _ hM s t hst := by simp [Matrix.smul_apply, hM s t hst]

/-- The product of two matrices that preserve degrees preserves degrees. -/
theorem mul_mem_homSubmodule {X Y Z : GradedVect k ι} {M : Matrix X.Index Y.Index k}
    {N : Matrix Y.Index Z.Index k} (hM : M ∈ homSubmodule X Y) (hN : N ∈ homSubmodule Y Z) :
    M * N ∈ homSubmodule X Z := fun s u h => Finset.sum_eq_zero fun t _ => by
  rcases eq_or_ne (X.degree s) (Y.degree t) with hst | hst
  · simp [hN t u (hst ▸ h)]
  · simp [hM s t hst]

open scoped Classical in
/-- The identity matrix preserves degrees. -/
theorem one_mem_homSubmodule (X : GradedVect k ι) :
    (1 : Matrix X.Index X.Index k) ∈ homSubmodule X X :=
  fun _ _ h => Matrix.one_apply_ne fun e => h (congrArg X.degree e)

/-- A matrix whose entries between different degrees vanish preserves degrees. -/
theorem of_mem_homSubmodule {X Y : GradedVect k ι} {M : X.Index → Y.Index → k}
    (h : ∀ s t, X.degree s ≠ Y.degree t → M s t = 0) : Matrix.of M ∈ homSubmodule X Y :=
  h

open scoped Classical in
/-- The category of finite-dimensional `ι`-graded vector spaces: a morphism is a linear map that
preserves degrees, given by its matrix in the homogeneous bases, acting on row vectors, so that a
composite `f ≫ g` has the product of the matrix of `f` and that of `g`.


-/
noncomputable instance category : Category.{max u v} (GradedVect k ι) where
  Hom X Y := homSubmodule X Y
  id X := ⟨1, one_mem_homSubmodule X⟩
  comp f g := ⟨f.1 * g.1, mul_mem_homSubmodule f.2 g.2⟩
  id_comp _ := Subtype.ext (Matrix.one_mul _)
  comp_id _ := Subtype.ext (Matrix.mul_one _)
  assoc _ _ _ := Subtype.ext (Matrix.mul_assoc _ _ _)

variable {X Y Z : GradedVect k ι}

theorem mem_homSubmodule {M : Matrix X.Index Y.Index k} :
    M ∈ homSubmodule X Y ↔ ∀ s t, X.degree s ≠ Y.degree t → M s t = 0 := Iff.rfl

/-- The matrix of a morphism. -/
def matrix (f : X ⟶ Y) : Matrix X.Index Y.Index k := f.1

/-- The morphism with the given matrix entries, which preserve degrees. -/
def homMk (M : X.Index → Y.Index → k)
    (h : ∀ s t, X.degree s ≠ Y.degree t → M s t = 0) : X ⟶ Y :=
  ⟨Matrix.of M, of_mem_homSubmodule h⟩

@[simp]
theorem matrix_homMk (M : X.Index → Y.Index → k) (h) (s : X.Index) (t : Y.Index) :
    matrix (homMk M h) s t = M s t := rfl

theorem matrix_eq_zero (f : X ⟶ Y) {s : X.Index} {t : Y.Index} (h : X.degree s ≠ Y.degree t) :
    matrix f s t = 0 := f.2 s t h

theorem degree_eq_of_matrix_ne_zero (f : X ⟶ Y) {s : X.Index} {t : Y.Index}
    (h : matrix f s t ≠ 0) : X.degree s = Y.degree t :=
  by_contra fun hne => h (matrix_eq_zero f hne)

@[ext]
theorem hom_ext {f g : X ⟶ Y} (h : ∀ s t, matrix f s t = matrix g s t) : f = g :=
  Subtype.ext (Matrix.ext h)

theorem matrix_injective : Function.Injective (matrix : (X ⟶ Y) → Matrix X.Index Y.Index k) :=
  Subtype.val_injective

theorem matrix_id [DecidableEq X.Index] : matrix (𝟙 X) = 1 := by
  ext s t
  simp only [matrix, CategoryStruct.id, Matrix.one_apply]
  congr

open scoped Classical in
theorem matrix_id_apply (s t : X.Index) : matrix (𝟙 X) s t = if s = t then 1 else 0 := by
  rw [matrix_id]
  exact Matrix.one_apply

@[simp]
theorem matrix_comp (f : X ⟶ Y) (g : Y ⟶ Z) : matrix (f ≫ g) = matrix f * matrix g := rfl

noncomputable instance preadditive : Preadditive (GradedVect k ι) where
  homGroup X Y := inferInstanceAs (AddCommGroup (homSubmodule X Y))
  add_comp _ _ _ _ _ _ := Subtype.ext (Matrix.add_mul _ _ _)
  comp_add _ _ _ _ _ _ := Subtype.ext (Matrix.mul_add _ _ _)

noncomputable instance linear : Linear k (GradedVect k ι) where
  homModule X Y := inferInstanceAs (Module k (homSubmodule X Y))
  smul_comp _ _ _ _ _ _ := Subtype.ext (Matrix.smul_mul _ _ _)
  comp_smul _ _ _ _ _ _ := Subtype.ext (Matrix.mul_smul _ _ _)

@[simp] theorem matrix_zero : matrix (0 : X ⟶ Y) = 0 := rfl

@[simp] theorem matrix_add (f g : X ⟶ Y) : matrix (f + g) = matrix f + matrix g := rfl

@[simp] theorem matrix_sub (f g : X ⟶ Y) : matrix (f - g) = matrix f - matrix g := rfl

@[simp] theorem matrix_smul (c : k) (f : X ⟶ Y) : matrix (c • f) = c • matrix f := rfl

/-- Taking matrices, as a linear map. -/
def matrixLinearMap (X Y : GradedVect k ι) : (X ⟶ Y) →ₗ[k] Matrix X.Index Y.Index k where
  toFun := matrix
  map_add' := matrix_add
  map_smul' := matrix_smul

@[simp]
theorem matrix_sum {α : Type*} (s : Finset α) (f : α → (X ⟶ Y)) :
    matrix (∑ a ∈ s, f a) = ∑ a ∈ s, matrix (f a) :=
  map_sum (matrixLinearMap X Y) f s

/-- The direct sum of a finite family of based graded spaces: the disjoint union of the bases. -/
abbrev sigmaObj {J : Type u} [Fintype J] (f : J → GradedVect k ι) : GradedVect k ι :=
  { Index := Σ j, (f j).Index, degree := fun p => (f p.1).degree p.2 }

open scoped Classical in
/-- The projection of a direct sum to one summand. -/
noncomputable def sigmaπ {J : Type u} [Fintype J] (f : J → GradedVect k ι) (j : J) :
    sigmaObj f ⟶ f j :=
  homMk (fun p t => if p = ⟨j, t⟩ then 1 else 0) fun p t h =>
    if_neg fun e => h (by rw [e])

open scoped Classical in
/-- The inclusion of one summand into a direct sum. -/
noncomputable def sigmaι {J : Type u} [Fintype J] (f : J → GradedVect k ι) (j : J) :
    f j ⟶ sigmaObj f :=
  homMk (fun t p => if p = ⟨j, t⟩ then 1 else 0) fun t p h =>
    if_neg fun e => h (by rw [e])

@[simp]
theorem sigmaι_comp_sigmaπ_self {J : Type u} [Fintype J] (f : J → GradedVect k ι) (j : J) :
    sigmaι f j ≫ sigmaπ f j = 𝟙 (f j) := by
  classical
  ext s t
  rw [matrix_id]
  simp [sigmaι, sigmaπ, Matrix.mul_apply, Matrix.one_apply, eq_comm]

theorem sigmaι_comp_sigmaπ_of_ne {J : Type u} [Fintype J] (f : J → GradedVect k ι) {j j' : J}
    (h : j ≠ j') : sigmaι f j ≫ sigmaπ f j' = 0 := by
  classical
  ext s t
  simp [sigmaι, sigmaπ, Matrix.mul_apply]
  exact fun e => absurd e.symm h

open scoped Classical in
/-- The disjoint union of bases, with its projections and inclusions, is a bicone. -/
noncomputable def sigmaBicone {J : Type u} [Fintype J] (f : J → GradedVect k ι) : Bicone f where
  pt := sigmaObj f
  π := sigmaπ f
  ι := sigmaι f
  ι_π j j' := by
    split_ifs with h
    · subst h
      exact sigmaι_comp_sigmaπ_self f j
    · exact sigmaι_comp_sigmaπ_of_ne f h

theorem sum_sigmaπ_comp_sigmaι {J : Type u} [Fintype J] (f : J → GradedVect k ι) :
    ∑ j, sigmaπ f j ≫ sigmaι f j = 𝟙 (sigmaObj f) := by
  classical
  ext p q
  rw [matrix_id]
  simp only [matrix_sum, matrix_comp, sigmaπ, sigmaι, Matrix.sum_apply, Matrix.mul_apply,
    matrix_homMk, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_sigma', Finset.univ_sigma_univ]
  simp [Matrix.one_apply, eq_comm]

instance hasFiniteBiproducts : HasFiniteBiproducts (GradedVect k ι) where
  out n :=
    haveI : HasBiproductsOfShape (ULift.{u} (Fin n)) (GradedVect k ι) :=
      ⟨fun _ => hasBiproduct_of_total (sigmaBicone _) (sum_sigmaπ_comp_sigmaι _)⟩
    hasBiproductsOfShape_of_equiv (C := GradedVect k ι) Equiv.ulift.symm

instance hasFiniteProducts : HasFiniteProducts (GradedVect k ι) :=
  hasFiniteProducts_of_hasFiniteBiproducts _

instance hasZeroObject : HasZeroObject (GradedVect k ι) :=
  let zero : GradedVect k ι := { Index := PEmpty.{u + 1}, degree := fun e => e.elim }
  ⟨zero, ⟨fun _ => ⟨⟨⟨0⟩, fun _ => hom_ext fun s _ => s.elim⟩⟩,
    fun _ => ⟨⟨⟨0⟩, fun _ => hom_ext fun _ t => t.elim⟩⟩⟩⟩

/-- The one-dimensional graded space concentrated in degree `i`: a single basis vector. -/
abbrev single (i : ι) : GradedVect k ι := { Index := PUnit.{u + 1}, degree := fun _ => i }

/-- The number of basis vectors of degree `i`: the dimension of the graded piece of degree `i`. -/
noncomputable def multiplicity (X : GradedVect k ι) (i : ι) : ℕ :=
  Nat.card {s : X.Index // X.degree s = i}

end CommRing

section Field

variable {k : Type v} [Field k] {ι : Type u}

instance finite_hom (X Y : GradedVect k ι) : Module.Finite k (X ⟶ Y) :=
  Module.Finite.of_injective (matrixLinearMap X Y) matrix_injective

/-- Every morphism of based graded spaces has a generalised inverse. -/
theorem exists_generalisedInverse {X Y : GradedVect k ι} (f : X ⟶ Y) :
    ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
  classical
  set T : (X.Index → k) →ₗ[k] (Y.Index → k) := Matrix.toLinearMapRight' (matrix f) with hT
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective T.rangeRestrict
    T.range_rangeRestrict
  obtain ⟨S, hS⟩ := LinearMap.exists_extend s
  set g : Matrix Y.Index X.Index k := Matrix.toLinearMapRight'.symm S with hg
  have key : matrix f * g * matrix f = matrix f := by
    apply (Matrix.toLinearMapRight' (R := k)).injective
    rw [Matrix.toLinearMapRight'_mul, Matrix.toLinearMapRight'_mul, ← hT, hg,
      LinearEquiv.apply_symm_apply]
    refine LinearMap.ext fun x => ?_
    have h1 : S (T x) = s (T.rangeRestrict x) := LinearMap.congr_fun hS (T.rangeRestrict x)
    have h2 := congrArg Subtype.val (LinearMap.congr_fun hs (T.rangeRestrict x))
    simp only [LinearMap.comp_apply]
    rw [h1]
    simpa using h2
  refine ⟨homMk (fun t s => if Y.degree t = X.degree s then g t s else 0)
    fun t s h => if_neg h, ?_⟩
  ext s v
  rw [matrix_comp, matrix_comp, ← Matrix.mul_assoc]
  by_cases hsv : X.degree s = Y.degree v
  · refine Eq.trans ?_ (congrFun (congrFun key s) v)
    simp only [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ => ?_
    by_cases h1 : matrix f s t = 0
    · simp [h1]
    by_cases h2 : matrix f u v = 0
    · simp [h2]
    rw [matrix_homMk, if_pos]
    rw [← degree_eq_of_matrix_ne_zero f h1, hsv, degree_eq_of_matrix_ne_zero f h2]
  · rw [matrix_eq_zero f hsv]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun t _ => ?_
    by_cases h1 : matrix f s t = 0
    · simp [h1]
    by_cases h2 : matrix f u v = 0
    · simp [h2]
    rw [matrix_homMk, if_neg]
    · simp
    · intro h3
      exact hsv ((degree_eq_of_matrix_ne_zero f h1).trans
        (h3.trans (degree_eq_of_matrix_ne_zero f h2)))

/-- The rows of a matrix contain a basis of their span. -/
theorem exists_linearIndependent_rows {m n : Type u} [Fintype m] [DecidableEq m]
    (M : Matrix m n k) :
    ∃ S : Finset m, (∀ t, ∃ c : {s // s ∈ S} → k, ∀ u, M t u = ∑ s, c s * M s.1 u) ∧
      ∀ A : Matrix {s // s ∈ S} {s // s ∈ S} k,
        (A * Matrix.of fun s u => M s.1 u) = (Matrix.of fun s u => M s.1 u) → A = 1 := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' k (fun t => M t)
  have : Fintype κ := Fintype.ofInjective a ha
  refine ⟨Finset.univ.image a, fun t => ?_, fun A hA => ?_⟩
  · have ht :
      M t ∈ Submodule.span k (Set.range fun s : {s // s ∈ Finset.univ.image a} => M s.1) := by
      have h1 : M t ∈ Submodule.span k (Set.range ((fun t => M t) ∘ a)) :=
        hspan ▸ Submodule.subset_span ⟨t, rfl⟩
      refine Submodule.span_mono ?_ h1
      rintro _ ⟨x, rfl⟩
      exact ⟨⟨a x, by simp⟩, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 ht
    exact ⟨c, fun u => by rw [← hc]; simp⟩
  · have hb : ∀ s : {s // s ∈ Finset.univ.image a}, ∃ x, a x = s.1 := fun s =>
      let ⟨x, _, hx⟩ := Finset.mem_image.1 s.2
      ⟨x, hx⟩
    choose b hb using hb
    have hli' : LinearIndependent k fun s : {s // s ∈ Finset.univ.image a} => M s.1 := by
      have hbinj : Function.Injective b := fun s t h =>
        Subtype.ext (by rw [← hb s, ← hb t, h])
      simpa [Function.comp_def, hb] using hli.comp b hbinj
    ext s t
    have := Fintype.linearIndependent_iff.1 hli' (fun t => A s t - (1 : Matrix _ _ k) s t) ?_ t
    · exact sub_eq_zero.1 this
    · funext u
      have := congrFun (congrFun hA s) u
      simp only [Matrix.mul_apply, Matrix.of_apply] at this
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
        Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        this, Pi.zero_apply, sub_self]

/-- Idempotents split: the rows of an idempotent matrix contain a homogeneous basis of its
image. -/
instance isIdempotentComplete : IsIdempotentComplete (GradedVect k ι) where
  idempotents_split X p hp := by
    classical
    have hp' : matrix p * matrix p = matrix p := by rw [← matrix_comp, hp]
    obtain ⟨S, hS, hli⟩ := exists_linearIndependent_rows (matrix p)
    choose c hc using hS
    let Y : GradedVect k ι := { Index := {s // s ∈ S}, degree := fun s => X.degree s.1 }
    let i : Y ⟶ X := homMk (fun s u => matrix p s.1 u) fun s u h => matrix_eq_zero p h
    let e : X ⟶ Y := homMk (fun t s => if X.degree t = X.degree s.1 then c t s else 0)
      fun t s h => if_neg h
    have hei : e ≫ i = p := by
      ext t u
      simp only [matrix_comp, Matrix.mul_apply, e, i, matrix_homMk]
      by_cases htu : X.degree t = X.degree u
      · rw [hc t u]
        refine Finset.sum_congr rfl fun s _ => ?_
        split_ifs with hts
        · rfl
        · rw [matrix_eq_zero p (fun h => hts (htu.trans h.symm))]
          simp
      · rw [matrix_eq_zero p htu]
        refine Finset.sum_eq_zero fun s _ => ?_
        split_ifs with hts
        · rw [matrix_eq_zero p (fun h => htu (hts.trans h)), mul_zero]
        · rw [zero_mul]
    refine ⟨Y, i, e, ?_, hei⟩
    have key : matrix i * matrix e * matrix i = matrix i := by
      rw [Matrix.mul_assoc, ← matrix_comp e i, hei]
      ext s u
      exact congrFun (congrFun hp' s.1) u
    ext s t
    rw [matrix_id]
    convert congrFun (congrFun (hli (matrix i * matrix e) key) s) t
    rw [matrix_comp]

noncomputable instance abelian : Abelian (GradedVect k ι) :=
  abelianOfGeneralisedInverse _ exists_generalisedInverse

end Field

end GradedVect

end Canon
