import Canon.Lemmas.Semisimple.SchurFamily
import Canon.Lemmas.Semisimple.SchurMultiplicity
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.Data.Matrix.Basic
import Mathlib.CategoryTheory.Endomorphism
import Canon.TensorCat.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Semisimplicity of the image of a full functor

* `isSemisimple_of_forall_decomposition`: a linear category in which every object is a finite
  direct sum of members of a Hom-orthogonal family of nonzero objects with scalar endomorphisms
  is semisimple, the members of the family are its simple objects up to isomorphism, and they
  are pairwise not isomorphic.
* `schur_of_full`: the hypotheses of the first result for the target `D` of a full functor
  `G : C ⥤ D`, from data in `C`: endomorphisms `e i` whose images split in `D`, with
  `e i ≫ x ≫ e j` killed by `G` for `i ≠ j`, the image of `e i ≫ x ≫ e i` a multiple of the image
  of `e i`, and the image of every identity a finite sum of images of morphisms `u ≫ e i ≫ v`.

The second result is the formal part of the semisimplicity of a quotient of a linear category by
an ideal (or of its Karoubi envelope) when a resolution of the identity modulo the ideal is
known in the category itself.

The file begins with the two tools of the proof: decompositions from resolutions of the identity
(`Decomposition.nonempty_of_sum_comp_eq_id`) and the endomorphism ring of a decomposed object
(`Decomposition.isSemisimpleRing_end`).
-/

/-!
## Decompositions from resolutions of the identity

Let `X : I → C` be a Hom-orthogonal family of objects with scalar endomorphisms in a category
that is linear over a field. If the identity of an object `Z` is a finite sum
`∑ t, p t ≫ i t` of morphisms that factor through members of the family, with no orthogonality
assumed between the factorisations and no ambient direct sum, then `Z` is a finite direct sum
of members of the family (`Decomposition.nonempty_of_sum_comp_eq_id`). The proof peels one
summand at a time off an idempotent (`exists_orthonormal_of_sum_comp_of_finset`).
-/

namespace CategoryTheory.Semisimple

open Limits

universe v u w

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
variable {I : Type w} {X : I → C}

/-- A finite orthonormal system of morphisms `a t : X (idx t) ⟶ Z`, `b t : Z ⟶ X (idx t)` whose
idempotents `b t ≫ a t` sum to the identity of `Z` is a decomposition of `Z`. -/
theorem Decomposition.nonempty_of_orthonormal {Z : C} {T : Type*} [Fintype T] (idx : T → I)
    (a : ∀ t, X (idx t) ⟶ Z) (b : ∀ t, Z ⟶ X (idx t)) (hab : ∀ t, a t ≫ b t = 𝟙 (X (idx t)))
    (hab' : ∀ t t', t ≠ t' → a t ≫ b t' = 0) (hsum : ∑ t, b t ≫ a t = 𝟙 Z) :
    Nonempty (Decomposition X Z) := by
  let ε : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  refine ⟨{
    n := Fintype.card T
    idx := fun j => idx (ε.symm j)
    ι := fun j => a (ε.symm j)
    π := fun j => b (ε.symm j)
    ι_π := fun j => hab _
    ι_π_ne := fun j j' h => hab' _ _ fun h' => h (ε.symm.injective h')
    total := ?_ }⟩
  rw [← hsum]
  exact Equiv.sum_comp ε.symm fun t => b t ≫ a t

/-- Let `q` be an idempotent endomorphism of `Z` that is a sum `∑ t ∈ s, p t ≫ i t` of
morphisms through members of a Hom-orthogonal family with scalar endomorphisms. Then `q` is the
sum `∑ t, b t ≫ a t` of a finite orthonormal system `a t : X (idx' t) ⟶ Z`,
`b t : Z ⟶ X (idx' t)`. -/
theorem exists_orthonormal_of_sum_comp_of_finset (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) {Z : C} {T : Type*} (idx : T → I)
    (s : Finset T) :
    ∀ (q : Z ⟶ Z) (p : ∀ t, Z ⟶ X (idx t)) (i : ∀ t, X (idx t) ⟶ Z), q ≫ q = q →
      ∑ t ∈ s, p t ≫ i t = q →
      ∃ (T' : Type) (_ : Fintype T') (idx' : T' → I) (a : ∀ t, X (idx' t) ⟶ Z)
        (b : ∀ t, Z ⟶ X (idx' t)),
        (∀ t, a t ≫ b t = 𝟙 (X (idx' t))) ∧ (∀ t t', t ≠ t' → a t ≫ b t' = 0) ∧
          ∑ t, b t ≫ a t = q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro q p i _ hq
    refine ⟨Empty, inferInstance, Empty.elim, fun t => t.elim, fun t => t.elim,
      fun t => t.elim, fun t => t.elim, ?_⟩
    rw [← hq]
    simp
  | insert t₀ s ht₀ ih =>
    intro q p i hqq hq
    -- the sum over `s` alone
    have hs' : ∑ t ∈ s, p t ≫ i t = q - p t₀ ≫ i t₀ := by
      rw [Finset.sum_insert ht₀] at hq
      rw [← hq]; abel
    by_cases hι : i t₀ ≫ q = 0
    · -- the summand `t₀` does not contribute
      refine ih q (fun t => q ≫ p t) (fun t => i t ≫ q) hqq ?_
      have : ∑ t ∈ s, (q ≫ p t) ≫ i t ≫ q = q ≫ (∑ t ∈ s, p t ≫ i t) ≫ q := by
        rw [Preadditive.sum_comp, Preadditive.comp_sum]
        exact Finset.sum_congr rfl fun t _ => by simp only [Category.assoc]
      rw [this, hs', Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc, hι, comp_zero,
        comp_zero, sub_zero, hqq, hqq]
    · -- split off a copy of `X (idx t₀)`
      have hιq : (i t₀ ≫ q) ≫ q = i t₀ ≫ q := by rw [Category.assoc, hqq]
      have hex : ∃ t₁, (i t₀ ≫ q) ≫ p t₁ ≠ 0 := by
        by_contra hcon
        apply hι
        have h0 : ∀ t, (i t₀ ≫ q) ≫ p t = 0 := fun t => not_not.mp (not_exists.mp hcon t)
        have h1 : i t₀ ≫ q = (i t₀ ≫ q) ≫ ∑ t ∈ insert t₀ s, p t ≫ i t := by rw [hq, hιq]
        rw [h1, Preadditive.comp_sum]
        refine Finset.sum_eq_zero fun t _ => ?_
        rw [← Category.assoc, h0, zero_comp]
      obtain ⟨t₁, ht₁⟩ := hex
      have hidx : idx t₀ = idx t₁ := by
        by_contra hne
        exact ht₁ (o.eq_zero hne _)
      obtain ⟨c, hc⟩ := hs (idx t₀) ((i t₀ ≫ q) ≫ p t₁ ≫ eqToHom (congrArg X hidx.symm))
      have hc0 : c ≠ 0 := by
        rintro rfl
        apply ht₁
        rw [zero_smul] at hc
        have : (i t₀ ≫ q) ≫ p t₁ =
            ((i t₀ ≫ q) ≫ p t₁ ≫ eqToHom (congrArg X hidx.symm)) ≫
              eqToHom (congrArg X hidx) := by
          simp
        rw [this, hc, zero_comp]
      generalize p t₁ ≫ eqToHom (congrArg X hidx.symm) = w at hc
      have hcc : c⁻¹ * c = 1 := inv_mul_cancel₀ hc0
      -- the new pair
      have hab₀ : (i t₀ ≫ q) ≫ (c⁻¹ • (q ≫ w)) = 𝟙 (X (idx t₀)) := by
        rw [Linear.comp_smul, ← Category.assoc, hιq, hc, smul_smul, hcc, one_smul]
      have hqb : q ≫ (c⁻¹ • (q ≫ w)) = c⁻¹ • (q ≫ w) := by
        rw [Linear.comp_smul, ← Category.assoc, hqq]
      generalize hι' : i t₀ ≫ q = a₀ at hab₀ hιq
      generalize c⁻¹ • (q ≫ w) = b₀ at hab₀ hqb
      have hq'q' : (q - b₀ ≫ a₀) ≫ (q - b₀ ≫ a₀) = q - b₀ ≫ a₀ := by
        rw [Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_sub, hqq,
          Category.assoc b₀ a₀ q, hιq, ← Category.assoc q b₀ a₀, hqb,
          Category.assoc b₀ a₀ (b₀ ≫ a₀), ← Category.assoc a₀ b₀ a₀, hab₀, Category.id_comp]
        abel
      have ha₀q' : a₀ ≫ (q - b₀ ≫ a₀) = 0 := by
        rw [Preadditive.comp_sub, hιq, ← Category.assoc, hab₀, Category.id_comp, sub_self]
      have hq'b₀ : (q - b₀ ≫ a₀) ≫ b₀ = 0 := by
        rw [Preadditive.sub_comp, hqb, Category.assoc, hab₀, Category.comp_id, sub_self]
      have hqq' : q ≫ (q - b₀ ≫ a₀) = q - b₀ ≫ a₀ := by
        rw [Preadditive.comp_sub, hqq, ← Category.assoc, hqb]
      have hq'q : (q - b₀ ≫ a₀) ≫ q = q - b₀ ≫ a₀ := by
        rw [Preadditive.sub_comp, hqq, Category.assoc, hιq]
      have hi₀q' : i t₀ ≫ (q - b₀ ≫ a₀) = 0 := by
        rw [← hqq', ← Category.assoc, hι', ha₀q']
      obtain ⟨Q, hQ⟩ : ∃ Q, Q = q - b₀ ≫ a₀ := ⟨_, rfl⟩
      rw [← hQ] at hq'q' ha₀q' hq'b₀ hqq' hq'q hi₀q'
      have hsumQ : ∑ t ∈ s, (Q ≫ p t) ≫ i t ≫ Q = Q := by
        have h1 : ∑ t ∈ s, (Q ≫ p t) ≫ i t ≫ Q = Q ≫ (∑ t ∈ s, p t ≫ i t) ≫ Q := by
          rw [Preadditive.sum_comp, Preadditive.comp_sum]
          exact Finset.sum_congr rfl fun t _ => by simp only [Category.assoc]
        rw [h1, hs', Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc, hi₀q',
          comp_zero, comp_zero, sub_zero, hqq', hq'q']
      obtain ⟨T', hT', idx', a, b, hab, hab', hsum⟩ :=
        ih Q (fun t => Q ≫ p t) (fun t => i t ≫ Q) hq'q' hsumQ
      have hae : ∀ t, a t ≫ Q = a t := fun t => by
        rw [← hsum]; exact comp_sum_of_orthonormal idx' a b hab hab' t
      have heb : ∀ t, Q ≫ b t = b t := fun t => by
        rw [← hsum]; exact sum_comp_of_orthonormal idx' a b hab hab' t
      refine ⟨Option T', inferInstance, fun x => x.elim (idx t₀) idx',
        fun x => match x with
          | none => a₀
          | some t => a t,
        fun x => match x with
          | none => b₀
          | some t => b t, ?_, ?_, ?_⟩
      · rintro (_ | t)
        · exact hab₀
        · exact hab t
      · rintro (_ | t) (_ | t') h
        · exact absurd rfl h
        · change a₀ ≫ b t' = 0
          rw [← heb t', ← Category.assoc, ha₀q', zero_comp]
        · change a t ≫ b₀ = 0
          rw [← hae t, Category.assoc, hq'b₀, comp_zero]
        · exact hab' t t' fun h' => h (congrArg some h')
      · rw [Fintype.sum_option]
        change b₀ ≫ a₀ + ∑ t, b t ≫ a t = q
        rw [hsum, hQ]; abel

/-- **Resolutions give decompositions.** If the identity of `Z` is a finite sum
`∑ t, p t ≫ i t` with `p t : Z ⟶ X (idx t)` and `i t : X (idx t) ⟶ Z`, where `X` is a
Hom-orthogonal family of objects with scalar endomorphisms, then `Z` is a finite direct sum of
members of `X`. -/
theorem Decomposition.nonempty_of_sum_comp_eq_id (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) {Z : C} {T : Type*} [Fintype T]
    (idx : T → I) (p : ∀ t, Z ⟶ X (idx t)) (i : ∀ t, X (idx t) ⟶ Z)
    (h : ∑ t, p t ≫ i t = 𝟙 Z) : Nonempty (Decomposition X Z) := by
  obtain ⟨T', hT', idx', a, b, hab, hab', hsum⟩ :=
    exists_orthonormal_of_sum_comp_of_finset o hs idx Finset.univ (𝟙 Z) p i
      (Category.id_comp _) h
  exact Decomposition.nonempty_of_orthonormal idx' a b hab hab' hsum

end CategoryTheory.Semisimple

/-!
## The endomorphism ring of a finite direct sum of objects with scalar endomorphisms

Let `X : I → C` be a finite Hom-orthogonal family of nonzero objects with scalar endomorphisms in
a category that is linear over a field `k`, and let `Z` be a finite direct sum of members of the
family. Then the endomorphism ring of `Z` is isomorphic to the product over `i` of the rings of
square matrices over `k` indexed by the summands of type `i`
(`Decomposition.endRingHom`, with `endRingHom_injective` and `endRingHom_surjective`), hence it is
a semisimple ring (`Decomposition.isSemisimpleRing_end`).
-/

namespace CategoryTheory.Semisimple

open Limits

universe v u w

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
variable {I : Type w} {X : I → C}

namespace Decomposition

variable {Z : C}

/-- The matrix of an endomorphism `g` of a decomposed object on the summands of type `i`: the
entry at `(t, t')` is the scalar of the component of `g` from the summand `t'` to the
summand `t`. -/
noncomputable def matrixOf [DecidableEq I] (D : Decomposition X Z)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (g : Z ⟶ Z) (i : I) :
    Matrix {j : Fin D.n // D.idx j = i} {j : Fin D.n // D.idx j = i} k :=
  fun t t' => scalar hs i (D.incl i t' ≫ g ≫ D.proj i t)

/-- The entries of `matrixOf`. -/
theorem matrixOf_apply [DecidableEq I] (D : Decomposition X Z)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (g : Z ⟶ Z) (i : I)
    (t t' : {j : Fin D.n // D.idx j = i}) :
    D.matrixOf hs g i t t' = scalar hs i (D.incl i t' ≫ g ≫ D.proj i t) := rfl

/-- The endomorphism ring of a decomposed object maps to the product of the matrix rings of its
isotypic blocks. -/
noncomputable def endRingHom [Fintype I] [DecidableEq I] (D : Decomposition X Z)
    (o : HomOrthogonal X) (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (hX : ∀ i, 𝟙 (X i) ≠ 0) :
    End Z →+* (∀ i : I, Matrix {j : Fin D.n // D.idx j = i} {j : Fin D.n // D.idx j = i} k) where
  toFun g i := D.matrixOf hs g i
  map_one' := by
    funext i
    ext t t'
    rw [matrixOf_apply, End.one_def, Category.id_comp, D.incl_proj, Pi.one_apply,
      Matrix.one_apply]
    split_ifs with h1 h2 h2
    · exact scalar_id hs (hX i)
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · exact scalar_zero hs (hX i)
  map_mul' g h := by
    funext i
    ext t t'
    rw [matrixOf_apply, End.mul_def, Pi.mul_apply, Matrix.mul_apply]
    have h1 : D.incl i t' ≫ (h ≫ g) ≫ D.proj i t =
        ∑ t'' : {j : Fin D.n // D.idx j = i},
          ((D.incl i t' ≫ h) ≫ D.proj i t'') ≫ D.incl i t'' ≫ g ≫ D.proj i t := by
      rw [← D.comp_eq_sum_proj_incl o i (D.incl i t' ≫ h) (g ≫ D.proj i t)]
      simp only [Category.assoc]
    rw [h1, scalar_sum hs (hX i)]
    refine Finset.sum_congr rfl fun t'' _ => ?_
    rw [scalar_comp hs (hX i), matrixOf_apply, matrixOf_apply, mul_comm, Category.assoc]
  map_zero' := by
    funext i
    ext t t'
    rw [matrixOf_apply, zero_comp, comp_zero]
    exact scalar_zero hs (hX i)
  map_add' g h := by
    funext i
    ext t t'
    rw [matrixOf_apply, Preadditive.add_comp, Preadditive.comp_add, scalar_add hs (hX i)]
    rfl

/-- The entries of `endRingHom`. -/
theorem endRingHom_apply [Fintype I] [DecidableEq I] (D : Decomposition X Z)
    (o : HomOrthogonal X) (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (hX : ∀ i, 𝟙 (X i) ≠ 0) (g : End Z) (i : I) (t t' : {j : Fin D.n // D.idx j = i}) :
    D.endRingHom o hs hX g i t t' = scalar hs i (D.incl i t' ≫ g ≫ D.proj i t) := rfl

/-- An endomorphism of a decomposed object is determined by its matrices. -/
theorem endRingHom_injective [Fintype I] [DecidableEq I] (D : Decomposition X Z)
    (o : HomOrthogonal X) (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (hX : ∀ i, 𝟙 (X i) ≠ 0) : Function.Injective (D.endRingHom o hs hX) := by
  refine (injective_iff_map_eq_zero _).mpr fun g hg => ?_
  have h0 : ∀ i (t t' : {j : Fin D.n // D.idx j = i}), D.incl i t' ≫ g ≫ D.proj i t = 0 := by
    intro i t t'
    have h1 : D.endRingHom o hs hX g i t t' = 0 := by rw [hg]; rfl
    rw [endRingHom_apply] at h1
    rw [← scalar_smul_id hs i (D.incl i t' ≫ g ≫ D.proj i t), h1, zero_smul]
  have h2 : ∀ i (t : {j : Fin D.n // D.idx j = i}), D.incl i t ≫ g = 0 := by
    intro i t
    have := D.comp_eq_sum_proj_incl o i (D.incl i t ≫ g) (𝟙 Z)
    rw [Category.comp_id] at this
    rw [this]
    refine Finset.sum_eq_zero fun t' _ => ?_
    have h4 : (D.incl i t ≫ g) ≫ D.proj i t' = 0 := by
      rw [Category.assoc]
      exact h0 i t' t
    rw [h4, zero_comp]
  have h3 : g = (∑ i, ∑ t : {j : Fin D.n // D.idx j = i}, D.proj i t ≫ D.incl i t) ≫ g := by
    rw [D.sum_proj_incl]
    exact (Category.id_comp g).symm
  rw [h3, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [Category.assoc, h2, comp_zero]

/-- Every family of matrices is the family of matrices of an endomorphism. -/
theorem endRingHom_surjective [Fintype I] [DecidableEq I] (D : Decomposition X Z)
    (o : HomOrthogonal X) (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (hX : ∀ i, 𝟙 (X i) ≠ 0) : Function.Surjective (D.endRingHom o hs hX) := by
  intro M
  refine ⟨∑ i, ∑ t : {j : Fin D.n // D.idx j = i}, ∑ t' : {j : Fin D.n // D.idx j = i},
    M i t t' • (D.proj i t' ≫ D.incl i t), ?_⟩
  funext i₀
  ext t₀ t₀'
  rw [endRingHom_apply]
  refine scalar_eq hs (hX i₀) ?_
  have h1 : D.incl i₀ t₀' ≫ (∑ i, ∑ t : {j : Fin D.n // D.idx j = i},
      ∑ t' : {j : Fin D.n // D.idx j = i}, M i t t' • (D.proj i t' ≫ D.incl i t)) ≫
      D.proj i₀ t₀ = ∑ i, ∑ t : {j : Fin D.n // D.idx j = i},
      ∑ t' : {j : Fin D.n // D.idx j = i},
        M i t t' • ((D.incl i₀ t₀' ≫ D.proj i t') ≫ D.incl i t ≫ D.proj i₀ t₀) := by
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul,
      Category.assoc]
  rw [h1, Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single t₀]
    · rw [Finset.sum_eq_single t₀']
      · rw [D.incl_proj, D.incl_proj, if_pos rfl, if_pos rfl, Category.id_comp]
      · intro t' _ ht'
        rw [D.incl_proj, if_neg (Ne.symm ht'), zero_comp, smul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro t _ ht
      refine Finset.sum_eq_zero fun t' _ => ?_
      rw [D.incl_proj i₀ t t₀, if_neg ht, comp_zero, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i _ hi
    refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun t' _ => ?_
    rw [o.eq_zero (Ne.symm hi) (D.incl i₀ t₀' ≫ D.proj i t'), zero_comp, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Semisimplicity of endomorphism rings.** The endomorphism ring of a finite direct sum of
members of a finite Hom-orthogonal family of nonzero objects with scalar endomorphisms is a
semisimple ring: it is a finite product of matrix rings over the field. -/
theorem isSemisimpleRing_end [Finite I] (D : Decomposition X Z) (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (hX : ∀ i, 𝟙 (X i) ≠ 0) :
    IsSemisimpleRing (End Z) := by
  classical
  have := Fintype.ofFinite I
  exact (RingEquiv.ofBijective (D.endRingHom o hs hX)
    ⟨D.endRingHom_injective o hs hX, D.endRingHom_surjective o hs hX⟩).symm.isSemisimpleRing

end Decomposition

end CategoryTheory.Semisimple

namespace CategoryTheory.Semisimple

open Limits

universe v u w

variable {k : Type*} [Field k] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
variable {I : Type w} {S : I → D}

/-- **Semisimplicity from a Schur family.** Let `S` be a Hom-orthogonal family of nonzero
objects with scalar endomorphisms in a category that is linear over a field, such that every
object is a finite direct sum of members of the family. Then the category is semisimple, the
members of the family are simple and pairwise not isomorphic, and every simple object is
isomorphic to a member of the family. -/
theorem isSemisimple_of_forall_decomposition (o : HomOrthogonal S)
    (hs : ∀ i (f : S i ⟶ S i), ∃ c : k, f = c • 𝟙 (S i)) (h0 : ∀ i, 𝟙 (S i) ≠ 0)
    (hdec : ∀ Y : D, Nonempty (Decomposition S Y)) :
    TensorCat.IsSemisimple D ∧ (∀ i, Simple (S i)) ∧
      (∀ i j, Nonempty (S i ≅ S j) → i = j) ∧
      ∀ Y : D, Simple Y → ∃ i, Nonempty (Y ≅ S i) := by
  have hsimple : ∀ i, Simple (S i) := fun i => simple_of_forall_decomposition o hs hdec i (h0 i)
  refine ⟨⟨fun Y => ?_⟩, hsimple, fun i j ⟨e⟩ => ?_, fun Y hY => ?_⟩
  · obtain ⟨E⟩ := hdec Y
    obtain ⟨b, hb, hbil⟩ := E.exists_bicone
    exact TensorCat.IsSemisimpleObject.of_bicone
      ⟨E.n, fun j => S (E.idx j), b, fun j => hsimple _, hbil, ⟨eqToIso hb.symm⟩⟩
  · by_contra hij
    exact (isEmpty_iso_of_homOrthogonal o hij (h0 i)).false e
  · obtain ⟨E⟩ := hdec Y
    obtain ⟨i, ⟨e⟩⟩ := exists_iso_of_simple E
    exact ⟨i, ⟨e.symm⟩⟩

section Full

variable {C : Type*} [Category C] (G : C ⥤ D)
variable (c : I → C) (e : ∀ i, c i ⟶ c i) (ι : ∀ i, S i ⟶ G.obj (c i))
  (ρ : ∀ i, G.obj (c i) ⟶ S i)

include G in
/-- Let `G` be a full functor and let the objects `S i` be retracts of the objects `G (c i)`
whose idempotents are the images of endomorphisms `e i` of `c i`. If `G` kills
`e i ≫ x ≫ e j` for all `i ≠ j` and all `x`, then the family `S` is Hom-orthogonal. -/
theorem homOrthogonal_of_full [G.Full] (hιρ : ∀ i, ι i ≫ ρ i = 𝟙 (S i))
    (hρι : ∀ i, ρ i ≫ ι i = G.map (e i))
    (horth : ∀ i j, i ≠ j → ∀ x : c i ⟶ c j, G.map (e i ≫ x ≫ e j) = 0) : HomOrthogonal S := by
  intro i j hij
  refine ⟨fun f g => ?_⟩
  have key : ∀ f : S i ⟶ S j, f = 0 := by
    intro f
    obtain ⟨x, hx⟩ := G.map_surjective (ρ i ≫ f ≫ ι j)
    have h1 : ρ i ≫ f ≫ ι j = 0 := by
      calc ρ i ≫ f ≫ ι j = (ρ i ≫ ι i) ≫ (ρ i ≫ f ≫ ι j) ≫ (ρ j ≫ ι j) := by
            simp only [Category.assoc, reassoc_of% hιρ]
        _ = G.map (e i ≫ x ≫ e j) := by
            rw [hρι, hρι, ← hx, G.map_comp, G.map_comp]
        _ = 0 := horth i j hij x
    calc f = ι i ≫ (ρ i ≫ f ≫ ι j) ≫ ρ j := by
          simp only [Category.assoc, reassoc_of% hιρ, hιρ, Category.comp_id]
      _ = 0 := by rw [h1, zero_comp, comp_zero]
  rw [key f, key g]

include G in
/-- Let `G` be a full functor and let the objects `S i` be retracts of the objects `G (c i)`
whose idempotents are the images of endomorphisms `e i` of `c i`. If the image of
`e i ≫ x ≫ e i` is a multiple of the image of `e i` for all `x`, then the endomorphisms of `S i`
are scalars. -/
theorem exists_eq_smul_id_of_full [G.Full] (hιρ : ∀ i, ι i ≫ ρ i = 𝟙 (S i))
    (hρι : ∀ i, ρ i ≫ ι i = G.map (e i))
    (hscal : ∀ i (x : c i ⟶ c i), ∃ a : k, G.map (e i ≫ x ≫ e i) = a • G.map (e i)) (i : I)
    (f : S i ⟶ S i) : ∃ a : k, f = a • 𝟙 (S i) := by
  obtain ⟨x, hx⟩ := G.map_surjective (ρ i ≫ f ≫ ι i)
  obtain ⟨a, ha⟩ := hscal i x
  refine ⟨a, ?_⟩
  have h1 : ρ i ≫ f ≫ ι i = a • G.map (e i) := by
    calc ρ i ≫ f ≫ ι i = (ρ i ≫ ι i) ≫ (ρ i ≫ f ≫ ι i) ≫ (ρ i ≫ ι i) := by
          simp only [Category.assoc, reassoc_of% hιρ]
      _ = G.map (e i ≫ x ≫ e i) := by
          rw [hρι, ← hx, G.map_comp, G.map_comp]
      _ = a • G.map (e i) := ha
  calc f = ι i ≫ (ρ i ≫ f ≫ ι i) ≫ ρ i := by
        simp only [Category.assoc, reassoc_of% hιρ, hιρ, Category.comp_id]
    _ = a • 𝟙 (S i) := by
        rw [h1, ← hρι, Linear.smul_comp, Linear.comp_smul, Category.assoc, hιρ,
          Category.comp_id, hιρ]

include G in
/-- A retract of `G (c i)` whose idempotent is the image of `e i` is not zero when the image of
`e i` is not zero. -/
theorem id_ne_zero_of_full (hρι : ∀ i, ρ i ≫ ι i = G.map (e i))
    (hne : ∀ i, G.map (e i) ≠ 0) (i : I) : 𝟙 (S i) ≠ 0 := by
  intro h
  apply hne i
  rw [← hρι, ← Category.id_comp (ι i), h, zero_comp, comp_zero]

include G in
/-- If the image under `G` of the identity of `Z` is a finite sum of images of morphisms
`u t ≫ e (j t) ≫ v t`, where the objects `S i` are retracts of the objects `G (c i)` with
idempotents the images of the `e i` and form a Hom-orthogonal family with scalar endomorphisms,
then `G Z` is a finite direct sum of members of the family. -/
theorem Decomposition.nonempty_of_full (o : HomOrthogonal S)
    (hs : ∀ i (f : S i ⟶ S i), ∃ a : k, f = a • 𝟙 (S i))
    (hρι : ∀ i, ρ i ≫ ι i = G.map (e i)) {Z : C} {T : Type*} [Fintype T] (j : T → I)
    (u : ∀ t, Z ⟶ c (j t)) (v : ∀ t, c (j t) ⟶ Z)
    (h : G.map (𝟙 Z) = ∑ t, G.map (u t ≫ e (j t) ≫ v t)) :
    Nonempty (Decomposition S (G.obj Z)) := by
  refine Decomposition.nonempty_of_sum_comp_eq_id o hs j (fun t => G.map (u t) ≫ ρ (j t))
    (fun t => ι (j t) ≫ G.map (v t)) ?_
  rw [← G.map_id, h]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Category.assoc, ← Category.assoc (ρ (j t)), hρι, G.map_comp, G.map_comp]

include G in
/-- **Semisimplicity of the image of a full functor.** Let `G : C ⥤ D` be a full functor to a
category that is linear over a field, such that every object of `D` is a retract of an object
`G Z`. Let the objects `S i` of `D` be retracts of objects `G (c i)` whose idempotents are the
images of endomorphisms `e i` of `c i`, and suppose that `G` kills `e i ≫ x ≫ e j` for `i ≠ j`,
that the image of `e i ≫ x ≫ e i` is a multiple of the image of `e i`, that the image of `e i` is
not zero, and that the image of every identity is a finite sum of images of morphisms
`u ≫ e i ≫ v`. Then every object of `D` is a finite direct sum of members of the family `S`, which
is Hom-orthogonal with scalar endomorphisms and nonzero members. -/
theorem schur_of_full [G.Full] (hιρ : ∀ i, ι i ≫ ρ i = 𝟙 (S i))
    (hρι : ∀ i, ρ i ≫ ι i = G.map (e i))
    (horth : ∀ i j, i ≠ j → ∀ x : c i ⟶ c j, G.map (e i ≫ x ≫ e j) = 0)
    (hscal : ∀ i (x : c i ⟶ c i), ∃ a : k, G.map (e i ≫ x ≫ e i) = a • G.map (e i))
    (hne : ∀ i, G.map (e i) ≠ 0)
    (hres : ∀ Z : C, ∃ (T : Type) (_ : Fintype T) (j : T → I) (u : ∀ t, Z ⟶ c (j t))
      (v : ∀ t, c (j t) ⟶ Z), G.map (𝟙 Z) = ∑ t, G.map (u t ≫ e (j t) ≫ v t))
    (hret : ∀ Y : D, ∃ (Z : C) (i : Y ⟶ G.obj Z) (r : G.obj Z ⟶ Y), i ≫ r = 𝟙 Y) :
    HomOrthogonal S ∧ (∀ i (f : S i ⟶ S i), ∃ a : k, f = a • 𝟙 (S i)) ∧ (∀ i, 𝟙 (S i) ≠ 0) ∧
      (∀ Z : C, Nonempty (Decomposition S (G.obj Z))) ∧
      ∀ Y : D, Nonempty (Decomposition S Y) := by
  have o : HomOrthogonal S := homOrthogonal_of_full G c e ι ρ hιρ hρι horth
  have hs : ∀ i (f : S i ⟶ S i), ∃ a : k, f = a • 𝟙 (S i) :=
    exists_eq_smul_id_of_full G c e ι ρ hιρ hρι hscal
  have hZ : ∀ Z : C, Nonempty (Decomposition S (G.obj Z)) := fun Z => by
    obtain ⟨T, hT, j, u, v, h⟩ := hres Z
    exact Decomposition.nonempty_of_full G c e ι ρ o hs hρι j u v h
  refine ⟨o, hs, id_ne_zero_of_full G c e ι ρ hρι hne, hZ, fun Y => ?_⟩
  obtain ⟨Z, i, r, hir⟩ := hret Y
  obtain ⟨E⟩ := hZ Z
  exact E.nonempty_of_retract hs i r hir

end Full

end CategoryTheory.Semisimple
