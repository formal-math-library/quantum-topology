import Canon.MatrixFactorization.Complex
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.Additive

/-!
# Splittings of the terms of a cochain complex

A `Splitting` of a cochain complex over a preadditive category writes every term as the direct
sum of those of finitely many objects that sit in that degree, by inclusions and projections. The
differential then becomes a matrix `Splitting.mat` of maps between the summands, whose square is
zero (`Splitting.mat_comp_mat`).

Splittings are carried along additive functors (`Splitting.map`) and bijections of the index type
(`Splitting.reindex`). Complexes with one and two terms are split (`Splitting.single`,
`Splitting.double`), and so is the tensor product of two split complexes of graded
factorizations (`Splitting.tensor`), with the Leibniz rule for the matrix
(`Splitting.tensor_mat`). `Splitting.cons` is the case of a first factor with two summands and a
second factor split over the vertices of a cube.
-/

open CategoryTheory

universe v u v' u'

namespace MatrixFactorization

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A splitting of a cochain complex `X`: objects `obj t`, each sitting in one degree `deg t`,
with inclusions into and projections from the terms of `X` that vanish in the other degrees and
make the term of degree `k` the direct sum of the objects of degree `k`. -/
structure Splitting (X : CochainComplex C ℤ) (T : Type) [Fintype T] where
  /-- the summands -/
  obj : T → C
  /-- the cohomological degree in which a summand sits -/
  deg : T → ℤ
  /-- the inclusion of a summand -/
  ι : ∀ (k : ℤ) (t : T), obj t ⟶ X.X k
  /-- the projection onto a summand -/
  π : ∀ (k : ℤ) (t : T), X.X k ⟶ obj t
  /-- the inclusion of a summand followed by its projection is the identity -/
  ι_π_self : ∀ t, ι (deg t) t ≫ π (deg t) t = 𝟙 (obj t)
  /-- the inclusion of a summand followed by the projection onto another one is zero -/
  ι_π_of_ne : ∀ k t t', t ≠ t' → ι k t ≫ π k t' = 0
  /-- the inclusions vanish away from the degree of the summand -/
  ι_eq_zero : ∀ k t, k ≠ deg t → ι k t = 0
  /-- the projections vanish away from the degree of the summand -/
  π_eq_zero : ∀ k t, k ≠ deg t → π k t = 0
  /-- the idempotents of the summands add up to the identity -/
  sum_π_ι : ∀ k, ∑ t, π k t ≫ ι k t = 𝟙 (X.X k)

namespace Splitting

variable {X : CochainComplex C ℤ} {T : Type} [Fintype T] (S : Splitting X T)

/-- The matrix entries of the differential. -/
def mat (t t' : T) : S.obj t ⟶ S.obj t' :=
  S.ι (S.deg t) t ≫ X.d (S.deg t) (S.deg t + 1) ≫ S.π (S.deg t + 1) t'

/-- The identity of a summand, or zero between two different summands. -/
def delta (t t' : T) : S.obj t ⟶ S.obj t' :=
  S.ι (S.deg t) t ≫ S.π (S.deg t) t'

/-- The comparison map of a summand with itself is the identity. -/
theorem delta_self (t : T) : S.delta t t = 𝟙 (S.obj t) :=
  S.ι_π_self t

/-- The comparison map between two different summands is zero. -/
theorem delta_of_ne {t t' : T} (h : t ≠ t') : S.delta t t' = 0 :=
  S.ι_π_of_ne _ _ _ h

/-- The inclusion of a summand followed by its projection is the identity, in any degree equal to
the degree of the summand. -/
theorem ι_π_self' {k : ℤ} {t : T} (h : k = S.deg t) : S.ι k t ≫ S.π k t = 𝟙 (S.obj t) := by
  subst h
  exact S.ι_π_self t

/-- Transporting between equal degrees does not change an inclusion followed by a projection. -/
theorem ι_eqToHom_π {a a' : ℤ} (h : a = a') (t t' : T) :
    S.ι a t ≫ eqToHom (congrArg X.X h) ≫ S.π a' t' = S.ι a t ≫ S.π a t' := by
  subst h
  simp

/-- The matrix entry of the differential, computed in any degree equal to the degree of the
source summand. -/
theorem mat_eq {k : ℤ} {t : T} (h : k = S.deg t) (t' : T) :
    S.mat t t' = S.ι k t ≫ X.d k (k + 1) ≫ S.π (k + 1) t' := by
  subst h
  rfl

/-- A matrix entry of the differential vanishes unless the degree goes up by one. -/
theorem mat_eq_zero {t t' : T} (h : S.deg t' ≠ S.deg t + 1) : S.mat t t' = 0 := by
  unfold mat
  rw [S.π_eq_zero _ _ (Ne.symm h), Limits.comp_zero, Limits.comp_zero]

/-- The differential on a summand is the sum of its matrix entries followed by the inclusions. -/
theorem ι_d (k : ℤ) (t : T) :
    S.ι k t ≫ X.d k (k + 1) = ∑ t', S.mat t t' ≫ S.ι (k + 1) t' := by
  by_cases h : k = S.deg t
  · calc S.ι k t ≫ X.d k (k + 1) = (S.ι k t ≫ X.d k (k + 1)) ≫ 𝟙 _ := (Category.comp_id _).symm
      _ = ∑ t', S.mat t t' ≫ S.ι (k + 1) t' := by
        rw [← S.sum_π_ι, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun t' _ => ?_
        rw [S.mat_eq h]
        simp only [Category.assoc]
  · rw [S.ι_eq_zero k t h, Limits.zero_comp]
    symm
    refine Finset.sum_eq_zero fun t' _ => ?_
    by_cases h' : S.deg t' = S.deg t + 1
    · rw [S.ι_eq_zero (k + 1) t' (by omega), Limits.comp_zero]
    · rw [S.mat_eq_zero h', Limits.zero_comp]

/-- The component of the differential into a summand is the sum of the projections followed by
the matrix entries. -/
theorem d_π (k : ℤ) (t' : T) :
    X.d k (k + 1) ≫ S.π (k + 1) t' = ∑ t, S.π k t ≫ S.mat t t' := by
  calc X.d k (k + 1) ≫ S.π (k + 1) t' = 𝟙 _ ≫ X.d k (k + 1) ≫ S.π (k + 1) t' :=
        (Category.id_comp _).symm
    _ = ∑ t, S.π k t ≫ S.mat t t' := by
      rw [← S.sum_π_ι, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases h : k = S.deg t
      · rw [S.mat_eq h]
        simp only [Category.assoc]
      · rw [S.π_eq_zero k t h]
        simp only [Limits.zero_comp]

/-- The matrix of the differential squares to zero. -/
theorem mat_comp_mat (t t'' : T) : ∑ t', S.mat t t' ≫ S.mat t' t'' = 0 := by
  have h := S.ι_d (S.deg t) t
  have h2 := congrArg (fun f => f ≫ X.d (S.deg t + 1) (S.deg t + 1 + 1) ≫
    S.π (S.deg t + 1 + 1) t'') h
  simp only [Category.assoc, HomologicalComplex.d_comp_d_assoc, Limits.zero_comp,
    Limits.comp_zero, Preadditive.sum_comp] at h2
  rw [h2]
  refine Finset.sum_congr rfl fun t' _ => ?_
  by_cases h' : S.deg t' = S.deg t + 1
  · rw [S.mat_eq h'.symm (t := t')]
  · rw [S.mat_eq_zero h', Limits.zero_comp, Limits.zero_comp]

/-- The image of a splitting under an additive functor. -/
def map {D : Type u'} [Category.{v'} D] [Preadditive D] (G : C ⥤ D) [G.Additive] :
    Splitting ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj X) T where
  obj t := G.obj (S.obj t)
  deg := S.deg
  ι k t := G.map (S.ι k t)
  π k t := G.map (S.π k t)
  ι_π_self t := by
    show G.map _ ≫ G.map _ = _
    rw [← G.map_comp, S.ι_π_self, G.map_id]
  ι_π_of_ne k t t' h := by
    show G.map _ ≫ G.map _ = _
    rw [← G.map_comp, S.ι_π_of_ne k t t' h, G.map_zero]
  ι_eq_zero k t h := (congrArg G.map (S.ι_eq_zero k t h)).trans (G.map_zero _ _)
  π_eq_zero k t h := (congrArg G.map (S.π_eq_zero k t h)).trans (G.map_zero _ _)
  sum_π_ι k := by
    show ∑ t, G.map (S.π k t) ≫ G.map (S.ι k t) = 𝟙 (G.obj (X.X k))
    simp only [← G.map_comp]
    rw [← G.map_sum, S.sum_π_ι, G.map_id]

/-- The matrix entries of the image of a splitting under an additive functor are the images of
the matrix entries. -/
theorem map_mat {D : Type u'} [Category.{v'} D] [Preadditive D] (G : C ⥤ D) [G.Additive]
    (t t' : T) : (S.map G).mat t t' = G.map (S.mat t t') := by
  show G.map (S.ι (S.deg t) t) ≫ G.map (X.d (S.deg t) (S.deg t + 1)) ≫
    G.map (S.π (S.deg t + 1) t') = G.map (_ ≫ _ ≫ _)
  rw [G.map_comp, G.map_comp]

/-- Reindexing the summands of a splitting along a bijection. -/
def reindex {T' : Type} [Fintype T'] (e : T ≃ T') : Splitting X T' where
  obj t := S.obj (e.symm t)
  deg t := S.deg (e.symm t)
  ι k t := S.ι k (e.symm t)
  π k t := S.π k (e.symm t)
  ι_π_self t := S.ι_π_self _
  ι_π_of_ne k t t' h := S.ι_π_of_ne k _ _ fun h' => h (e.symm.injective h')
  ι_eq_zero k t h := S.ι_eq_zero k _ h
  π_eq_zero k t h := S.π_eq_zero k _ h
  sum_π_ι k := by
    rw [← S.sum_π_ι k]
    exact Equiv.sum_comp e.symm fun t => S.π k t ≫ S.ι k t

end Splitting

section double

variable [Limits.HasZeroObject C] {X₀ X₁ : C} (f : X₀ ⟶ X₁) {i₀ i₁ : ℤ}
  (h : (ComplexShape.up ℤ).Rel i₀ i₁)

/-- The splitting of a complex with two terms. -/
noncomputable def Splitting.double :
    Splitting (HomologicalComplex.double f h) Bool where
  obj b := if b then X₁ else X₀
  deg b := if b then i₁ else i₀
  ι k b := match b with
    | false => if hk : k = i₀ then
        (HomologicalComplex.doubleXIso₀ f h).inv ≫
          eqToHom (congrArg (HomologicalComplex.double f h).X hk.symm) else 0
    | true => if hk : k = i₁ then
        (HomologicalComplex.doubleXIso₁ f h (by simp at h; omega)).inv ≫
          eqToHom (congrArg (HomologicalComplex.double f h).X hk.symm) else 0
  π k b := match b with
    | false => if hk : k = i₀ then
        eqToHom (congrArg (HomologicalComplex.double f h).X hk) ≫
          (HomologicalComplex.doubleXIso₀ f h).hom else 0
    | true => if hk : k = i₁ then
        eqToHom (congrArg (HomologicalComplex.double f h).X hk) ≫
          (HomologicalComplex.doubleXIso₁ f h (by simp at h; omega)).hom else 0
  ι_π_self b := by
    cases b <;> simp
  ι_π_of_ne k b b' hb := by
    have hne : i₀ ≠ i₁ := by simp at h; omega
    cases b <;> cases b'
    · exact absurd rfl hb
    · by_cases h0 : k = i₀
      · have h1 : k ≠ i₁ := fun h1 => hne (h0.symm.trans h1)
        simp only [h1, dite_false, Limits.comp_zero]
      · simp only [h0, dite_false, Limits.zero_comp]
    · by_cases h0 : k = i₀
      · have h1 : k ≠ i₁ := fun h1 => hne (h0.symm.trans h1)
        simp only [h1, dite_false, Limits.zero_comp]
      · simp only [h0, dite_false, Limits.comp_zero]
    · exact absurd rfl hb
  ι_eq_zero k b hk := by
    cases b <;> simp at hk ⊢ <;> exact fun h' => absurd h' hk
  π_eq_zero k b hk := by
    cases b <;> simp at hk ⊢ <;> exact fun h' => absurd h' hk
  sum_π_ι k := by
    have hne : i₀ ≠ i₁ := by simp at h; omega
    rw [Fintype.sum_bool]
    by_cases h0 : k = i₀
    · subst h0
      simp [hne]
    · by_cases h1 : k = i₁
      · subst h1
        simp [h0]
      · simp only [h0, h1, dite_false, Limits.comp_zero, add_zero]
        exact ((HomologicalComplex.isZero_double_X f h k h0 h1).eq_of_src _ _)

/-- The one possibly nonzero matrix entry of a complex with two terms is its differential. -/
theorem Splitting.double_mat_false_true :
    (Splitting.double f h).mat false true = f := by
  have hne : i₀ ≠ i₁ := by simp at h; omega
  have h1 : i₀ + 1 = i₁ := by simpa using h
  rw [(Splitting.double f h).mat_eq (k := i₀) rfl]
  subst h1
  simp [Splitting.double, HomologicalComplex.double_d f h hne]

/-- All other matrix entries of a complex with two terms vanish. -/
theorem Splitting.double_mat_of_ne {b b' : Bool} (hb : ¬ (b = false ∧ b' = true)) :
    (Splitting.double f h).mat b b' = 0 := by
  have h1 : i₀ + 1 = i₁ := by simpa using h
  refine (Splitting.double f h).mat_eq_zero ?_
  cases b <;> cases b' <;> simp [Splitting.double] at hb ⊢
  all_goals omega

end double

section single

variable [Limits.HasZeroObject C] (A : C) (j : ℤ)

/-- The splitting of a complex with one term. -/
noncomputable def Splitting.single :
    Splitting ((HomologicalComplex.single C (ComplexShape.up ℤ) j).obj A) Unit where
  obj _ := A
  deg _ := j
  ι k _ := if hk : k = j then
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) j A).inv ≫
        eqToHom (congrArg ((HomologicalComplex.single C (ComplexShape.up ℤ) j).obj A).X hk.symm)
    else 0
  π k _ := if hk : k = j then
      eqToHom (congrArg ((HomologicalComplex.single C (ComplexShape.up ℤ) j).obj A).X hk) ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) j A).hom
    else 0
  ι_π_self _ := by simp
  ι_π_of_ne k t t' ht := absurd rfl ht
  ι_eq_zero k _ hk := dif_neg hk
  π_eq_zero k _ hk := dif_neg hk
  sum_π_ι k := by
    rw [Fintype.sum_unique]
    by_cases hk : k = j
    · subst hk
      simp
    · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) j A k hk).eq_of_src _ _

end single

namespace GradedFactorization

variable {ι : Type} {n : ℕ} {w w₁ w₂ : MvPolynomial ι ℚ}

section directSum

variable {J : Type} [DecidableEq J] (F : J → GradedFactorization ι n w)

/-- The projection of a direct sum of graded factorizations onto a summand. -/
noncomputable def directSumπ (j : J) : directSum F ⟶ F j :=
  directSumDesc F fun j' => if h : j' = j then eqToHom (congrArg F h) else 0

/-- The inclusion of a summand of a direct sum followed by its projection is the identity. -/
theorem directSumι_π_self (j : J) : directSumι F j ≫ directSumπ F j = 𝟙 (F j) := by
  rw [directSumπ, directSumι_desc, dif_pos rfl, eqToHom_refl]

/-- The inclusion of a summand of a direct sum followed by the projection onto another summand is
zero. -/
theorem directSumι_π_of_ne {j j' : J} (h : j ≠ j') : directSumι F j ≫ directSumπ F j' = 0 := by
  rw [directSumπ, directSumι_desc, dif_neg h]

end directSum

/-- The tensor product of homomorphisms is additive over finite sums in the first argument. -/
theorem tensorMap_sum_left {M M' : GradedFactorization ι n w₁} {N N' : GradedFactorization ι n w₂}
    {α : Type} (s : Finset α) (f : α → (M ⟶ M')) (g : N ⟶ N') :
    tensorMap (∑ a ∈ s, f a) g = ∑ a ∈ s, tensorMap (f a) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tensorMap_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, tensorMap_add_left, ih]

/-- The tensor product of homomorphisms is additive over finite sums in the second argument. -/
theorem tensorMap_sum_right {M M' : GradedFactorization ι n w₁}
    {N N' : GradedFactorization ι n w₂} {α : Type} (s : Finset α) (f : M ⟶ M')
    (g : α → (N ⟶ N')) :
    tensorMap f (∑ a ∈ s, g a) = ∑ a ∈ s, tensorMap f (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tensorMap_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, tensorMap_add_right, ih]

end GradedFactorization

section tensor

open GradedFactorization

variable {ι : Type} {n : ℕ} {w₁ w₂ : MvPolynomial ι ℚ}
  {X : CochainComplex (GradedFactorization ι n w₁) ℤ}
  {Y : CochainComplex (GradedFactorization ι n w₂) ℤ}

/-- A tensor product of maps into two terms, included into a term of the tensor product complex
and projected onto a summand, followed by a tensor product of maps: the composite of the tensor
products when the summands agree, and zero otherwise. -/
theorem tensorMap_directSumι_π {k a b a' b' : ℤ} (h : a + b = k) (h' : a' + b' = k)
    {A A' : GradedFactorization ι n w₁} {B B' : GradedFactorization ι n w₂}
    (f : A ⟶ X.X a) (g : B ⟶ Y.X b) (f' : X.X a' ⟶ A') (g' : Y.X b' ⟶ B') :
    tensorMap f g ≫ directSumι (tensorComplexSummand X Y k) ⟨(a, b), h⟩ ≫
        directSumπ (tensorComplexSummand X Y k) ⟨(a', b'), h'⟩ ≫ tensorMap f' g'
      = if ha : a = a' then
          tensorMap (f ≫ eqToHom (congrArg X.X ha) ≫ f')
            (g ≫ eqToHom (congrArg Y.X (show b = b' by omega)) ≫ g')
        else 0 := by
  split_ifs with ha
  · subst ha
    obtain rfl : b = b' := by omega
    rw [← Category.assoc (directSumι _ _), directSumι_π_self, Category.id_comp, ← tensorMap_comp]
    simp
  · rw [← Category.assoc (directSumι _ _), directSumι_π_of_ne, Limits.zero_comp,
      Limits.comp_zero]
    intro e
    exact ha (congrArg (fun p => p.1.1) e)

namespace Splitting

variable {T₁ T₂ : Type} [Fintype T₁] [Fintype T₂] (S₁ : Splitting X T₁) (S₂ : Splitting Y T₂)

/-- Transporting between equal degrees before a projection can be dropped. -/
theorem comp_eqToHom_π {C : Type u} [Category.{v} C] [Preadditive C] {Z : CochainComplex C ℤ}
    {T : Type} [Fintype T] (S : Splitting Z T) {a a' : ℤ} (h : a = a') {A : C} (f : A ⟶ Z.X a)
    (t' : T) : f ≫ eqToHom (congrArg Z.X h) ≫ S.π a' t' = f ≫ S.π a t' := by
  subst h
  simp

/-- The inclusion of a summand of the tensor product of two split complexes. -/
noncomputable def tensorι (k : ℤ) (t : T₁ × T₂) :
    (S₁.obj t.1).tensor (S₂.obj t.2) ⟶ tensorComplexX X Y k :=
  tensorMap (S₁.ι (S₁.deg t.1) t.1) (S₂.ι (k - S₁.deg t.1) t.2) ≫
    directSumι (tensorComplexSummand X Y k) ⟨(S₁.deg t.1, k - S₁.deg t.1), by simp⟩

/-- The projection onto a summand of the tensor product of two split complexes. -/
noncomputable def tensorπ (k : ℤ) (t : T₁ × T₂) :
    tensorComplexX X Y k ⟶ (S₁.obj t.1).tensor (S₂.obj t.2) :=
  directSumπ (tensorComplexSummand X Y k) ⟨(S₁.deg t.1, k - S₁.deg t.1), by simp⟩ ≫
    tensorMap (S₁.π (S₁.deg t.1) t.1) (S₂.π (k - S₁.deg t.1) t.2)

/-- The inclusion of a summand of the tensor product, with any second degree making the degrees
add up. -/
theorem tensorι_eq {k b : ℤ} (t : T₁ × T₂) (h : S₁.deg t.1 + b = k) :
    tensorι S₁ S₂ k t = tensorMap (S₁.ι (S₁.deg t.1) t.1) (S₂.ι b t.2) ≫
      directSumι (tensorComplexSummand X Y k) ⟨(S₁.deg t.1, b), h⟩ := by
  obtain rfl : b = k - S₁.deg t.1 := by omega
  rfl

/-- The projection onto a summand of the tensor product, with any second degree making the
degrees add up. -/
theorem tensorπ_eq {k b : ℤ} (t : T₁ × T₂) (h : S₁.deg t.1 + b = k) :
    tensorπ S₁ S₂ k t = directSumπ (tensorComplexSummand X Y k) ⟨(S₁.deg t.1, b), h⟩ ≫
      tensorMap (S₁.π (S₁.deg t.1) t.1) (S₂.π b t.2) := by
  obtain rfl : b = k - S₁.deg t.1 := by omega
  rfl

/-- On a summand of a term of the tensor product complex, the idempotent of a pair of summands is
the tensor product of the idempotents of the two summands. -/
theorem directSumι_tensorπ_tensorι {k i j : ℤ} (hp : i + j = k) (t : T₁ × T₂) :
    directSumι (tensorComplexSummand X Y k) ⟨(i, j), hp⟩ ≫ tensorπ S₁ S₂ k t ≫ tensorι S₁ S₂ k t
      = tensorMap (S₁.π i t.1 ≫ S₁.ι i t.1) (S₂.π j t.2 ≫ S₂.ι j t.2) ≫
        directSumι (tensorComplexSummand X Y k) ⟨(i, j), hp⟩ := by
  by_cases h1 : i = S₁.deg t.1
  · subst h1
    rw [tensorπ_eq S₁ S₂ t hp, tensorι_eq S₁ S₂ t hp, Category.assoc,
      ← Category.assoc (directSumι _ _), directSumι_π_self, Category.id_comp, ← Category.assoc,
      ← tensorMap_comp]
  · rw [S₁.π_eq_zero i t.1 h1, Limits.zero_comp, tensorMap_zero_left, Limits.zero_comp, tensorπ,
      Category.assoc, ← Category.assoc (directSumι _ _), directSumι_π_of_ne, Limits.zero_comp]
    intro e
    exact h1 (congrArg (fun p => p.1.1) e)

/-- The inclusion of a summand of the tensor product followed by its projection is the identity. -/
theorem tensorι_tensorπ_self (t : T₁ × T₂) :
    tensorι S₁ S₂ (S₁.deg t.1 + S₂.deg t.2) t ≫ tensorπ S₁ S₂ (S₁.deg t.1 + S₂.deg t.2) t
      = 𝟙 ((S₁.obj t.1).tensor (S₂.obj t.2)) := by
  rw [tensorι_eq S₁ S₂ t rfl, tensorπ_eq S₁ S₂ t rfl, Category.assoc, tensorMap_directSumι_π,
    dif_pos rfl]
  simp only [eqToHom_refl, Category.id_comp]
  rw [S₁.ι_π_self, S₂.ι_π_self, tensorMap_id]

/-- The inclusion of a summand of the tensor product followed by the projection onto another one
is zero. -/
theorem tensorι_tensorπ_of_ne (k : ℤ) {t t' : T₁ × T₂} (h : t ≠ t') :
    tensorι S₁ S₂ k t ≫ tensorπ S₁ S₂ k t' = 0 := by
  rw [tensorι, tensorπ, Category.assoc, tensorMap_directSumι_π]
  split_ifs with ha
  · rw [S₁.ι_eqToHom_π ha,
      S₂.ι_eqToHom_π (show k - S₁.deg t.1 = k - S₁.deg t'.1 by omega)]
    by_cases h1 : t.1 = t'.1
    · have h2 : t.2 ≠ t'.2 := fun h2 => h (Prod.ext h1 h2)
      rw [S₂.ι_π_of_ne _ _ _ h2, tensorMap_zero_right]
    · rw [S₁.ι_π_of_ne _ _ _ h1, tensorMap_zero_left]
  · rfl

/-- The idempotents of the summands of the tensor product add up to the identity. -/
theorem sum_tensorπ_tensorι (k : ℤ) :
    ∑ t, tensorπ S₁ S₂ k t ≫ tensorι S₁ S₂ k t = 𝟙 (tensorComplexX X Y k) := by
  refine directSum_hom_ext _ fun p => ?_
  obtain ⟨⟨i, j⟩, hp⟩ := p
  simp only at hp
  rw [Preadditive.comp_sum]
  refine Eq.trans (Finset.sum_congr rfl fun t _ =>
    directSumι_tensorπ_tensorι S₁ S₂ hp t) ?_
  rw [← Preadditive.sum_comp, Fintype.sum_prod_type]
  have e : ∑ t₁ : T₁, ∑ t₂ : T₂, tensorMap (S₁.π i t₁ ≫ S₁.ι i t₁) (S₂.π j t₂ ≫ S₂.ι j t₂)
      = tensorMap (𝟙 (X.X i)) (𝟙 (Y.X j)) := by
    rw [← S₁.sum_π_ι i, ← S₂.sum_π_ι j, tensorMap_sum_left]
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    rw [tensorMap_sum_right]
  rw [e, tensorMap_id, Category.id_comp]
  exact (Category.comp_id _).symm

/-- The splitting of the tensor product of two split complexes of graded factorizations. -/
noncomputable def tensor : Splitting (tensorComplex X Y) (T₁ × T₂) where
  obj t := (S₁.obj t.1).tensor (S₂.obj t.2)
  deg t := S₁.deg t.1 + S₂.deg t.2
  ι := tensorι S₁ S₂
  π := tensorπ S₁ S₂
  ι_π_self t := tensorι_tensorπ_self S₁ S₂ t
  ι_π_of_ne k _ _ h := tensorι_tensorπ_of_ne S₁ S₂ k h
  ι_eq_zero k t h := by
    show tensorι S₁ S₂ k t = 0
    rw [tensorι, S₂.ι_eq_zero _ _ (by omega), tensorMap_zero_right, Limits.zero_comp]
  π_eq_zero k t h := by
    show tensorπ S₁ S₂ k t = 0
    rw [tensorπ, S₂.π_eq_zero _ _ (by omega), tensorMap_zero_right, Limits.comp_zero]
  sum_π_ι k := sum_tensorπ_tensorι S₁ S₂ k

/-- The matrix of the differential of the tensor product of two split complexes: the Leibniz
rule, with the sign of the degree of the first summand. -/
theorem tensor_mat (t t' : T₁ × T₂) :
    (S₁.tensor S₂).mat t t' = tensorMap (S₁.mat t.1 t'.1) (S₂.delta t.2 t'.2)
      + ((S₁.deg t.1).negOnePow : ℤ) • tensorMap (S₁.delta t.1 t'.1) (S₂.mat t.2 t'.2) := by
  have e1 : (S₁.tensor S₂).mat t t' = tensorι S₁ S₂ (S₁.deg t.1 + S₂.deg t.2) t ≫
      tensorComplexD X Y (S₁.deg t.1 + S₂.deg t.2) ≫
        tensorπ S₁ S₂ (S₁.deg t.1 + S₂.deg t.2 + 1) t' :=
    congrArg (fun f : tensorComplexX X Y (S₁.deg t.1 + S₂.deg t.2) ⟶
        tensorComplexX X Y (S₁.deg t.1 + S₂.deg t.2 + 1) =>
      tensorι S₁ S₂ (S₁.deg t.1 + S₂.deg t.2) t ≫ f ≫
        tensorπ S₁ S₂ (S₁.deg t.1 + S₂.deg t.2 + 1) t')
      (tensorComplex_d X Y (S₁.deg t.1 + S₂.deg t.2))
  rw [e1, tensorι_eq S₁ S₂ t rfl, Category.assoc, ← Category.assoc (directSumι _ _),
    directSumι_tensorComplexD, Preadditive.add_comp, Preadditive.comp_add,
    Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc, Category.assoc,
    ← Category.assoc (tensorMap _ _) (tensorMap _ _), ← tensorMap_comp,
    ← Category.assoc (tensorMap _ _) (tensorMap _ _), ← tensorMap_comp, tensorπ,
    tensorMap_directSumι_π, tensorMap_directSumι_π]
  congr 1
  · split_ifs with ha
    · rw [Category.assoc, Category.assoc, comp_eqToHom_π S₁ ha, comp_eqToHom_π S₂
        (show S₂.deg t.2 = S₁.deg t.1 + S₂.deg t.2 + 1 - S₁.deg t'.1 by omega),
        Category.id_comp]
      rfl
    · rw [S₁.mat_eq_zero (fun h => ha h.symm), tensorMap_zero_left]
  · congr 1
    split_ifs with ha
    · rw [Category.assoc, Category.assoc, comp_eqToHom_π S₁ ha, comp_eqToHom_π S₂
        (show S₂.deg t.2 + 1 = S₁.deg t.1 + S₂.deg t.2 + 1 - S₁.deg t'.1 by omega),
        Category.id_comp]
      rfl
    · have hne : t.1 ≠ t'.1 := fun h => ha (congrArg S₁.deg h)
      rw [S₁.delta_of_ne hne, tensorMap_zero_left]

end Splitting

end tensor

section cons

open GradedFactorization

variable {ι : Type} {n : ℕ} {w₁ w₂ : MvPolynomial ι ℚ}
  {X : CochainComplex (GradedFactorization ι n w₁) ℤ}
  {Y : CochainComplex (GradedFactorization ι n w₂) ℤ}

/-- A vertex of a cube with one more coordinate is a first coordinate and a vertex of the
smaller cube. -/
def consEquiv (m : ℕ) : Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun t := (t 0, Fin.tail t)
  left_inv p := by simp
  right_inv t := Fin.cons_self_tail t

/-- The vertices of the cube of dimension one. -/
def oneEquiv : Bool ≃ (Fin 1 → Bool) where
  toFun b := fun _ => b
  invFun t := t 0
  left_inv b := rfl
  right_inv t := funext fun i => by rw [Subsingleton.elim i 0]

/-- The cube of dimension zero has one vertex. -/
def zeroEquiv : Unit ≃ (Fin 0 → Bool) where
  toFun _ := Fin.elim0
  invFun _ := ()
  left_inv _ := rfl
  right_inv _ := funext fun i => i.elim0

/-- A pair of the point and a vertex of the cube of dimension zero. -/
def unitConsEquiv : Unit × (Fin 0 → Bool) ≃ (Fin 0 → Bool) where
  toFun p := p.2
  invFun t := ((), t)
  left_inv _ := rfl
  right_inv _ := rfl

namespace Splitting

variable {m : ℕ} (SP : Splitting X Bool) (S' : Splitting Y (Fin m → Bool))

/-- The splitting of the tensor product of a complex split into two summands and a complex
split into a cube of summands: a cube of one more dimension. -/
noncomputable def cons : Splitting (tensorComplex X Y) (Fin (m + 1) → Bool) :=
  (SP.tensor S').reindex (consEquiv m)

/-- The matrix of the cube with one more coordinate: the Leibniz rule. -/
theorem cons_mat (b b' : Bool) (t t' : Fin m → Bool) :
    (SP.cons S').mat (Fin.cons b t) (Fin.cons b' t') = tensorMap (SP.mat b b') (S'.delta t t')
      + ((SP.deg b).negOnePow : ℤ) • tensorMap (SP.delta b b') (S'.mat t t') :=
  tensor_mat SP S' (b, t) (b', t')

/-- An edge of the cube in the new coordinate is the edge of the first complex tensored with the
identity. -/
theorem cons_mat_of_ne {b b' : Bool} (hb : b ≠ b') (t : Fin m → Bool) :
    (SP.cons S').mat (Fin.cons b t) (Fin.cons b' t)
      = tensorMap (SP.mat b b') (𝟙 (S'.obj t)) := by
  rw [cons_mat, SP.delta_of_ne hb, tensorMap_zero_left, smul_zero, add_zero, S'.delta_self]

/-- A matrix entry of the cube that does not change the new coordinate is, up to the sign of the
degree, the identity tensored with the matrix entry of the smaller cube. -/
theorem cons_mat_of_eq {b : Bool} (hb : SP.mat b b = 0) (t t' : Fin m → Bool) :
    (SP.cons S').mat (Fin.cons b t) (Fin.cons b t')
      = ((SP.deg b).negOnePow : ℤ) • tensorMap (𝟙 (SP.obj b)) (S'.mat t t') := by
  rw [cons_mat, hb, tensorMap_zero_left, zero_add, SP.delta_self]

end Splitting

end cons

end MatrixFactorization
