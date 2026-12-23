import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Gluing
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.RowOperations
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Finite sums of factorizations up to homotopy

The finite product of factorizations, with its inclusions, is their sum up to homotopy, and gluing
is additive in both factors.
-/

noncomputable section

open CategoryTheory Limits

namespace Canon.LinkHomology.KhovanovRozansky

namespace MatrixFactorization

variable {σ : Type} {n : ℕ} {w : MvPolynomial σ ℚ} {ι : Type} [Fintype ι]

/-- The inclusion of a summand into a finite sum of factorizations. -/
def piIncl (M : ι → MatrixFactorization n w) (i : ι) : M i ⟶ pi M :=
  piLift M fun j => open Classical in if h : i = j then eqToHom (congrArg M h) else 0

lemma piIncl_piProj_self (M : ι → MatrixFactorization n w) (i : ι) :
    piIncl M i ≫ piProj M i = 𝟙 (M i) := by
  rw [piIncl, piLift_piProj, dif_pos rfl]
  rfl

lemma piIncl_piProj_ne (M : ι → MatrixFactorization n w) {i j : ι} (h : i ≠ j) :
    piIncl M i ≫ piProj M j = 0 := by
  rw [piIncl, piLift_piProj, dif_neg h]

lemma sum_piProj_piIncl (M : ι → MatrixFactorization n w) :
    ∑ i, piProj M i ≫ piIncl M i = 𝟙 (pi M) := by
  classical
  refine hom_pi_ext fun j => ?_
  rw [Preadditive.sum_comp, Category.id_comp, Finset.sum_eq_single j]
  · rw [Category.assoc, piIncl_piProj_self, Category.comp_id]
  · intro i _ h
    rw [Category.assoc, piIncl_piProj_ne M h, comp_zero]
  · exact fun h => absurd (Finset.mem_univ j) h

instance : (CategoryTheory.Quotient.functor (homotopic n w)).Additive :=
  Quotient.functor_additive _ fun _ _ f₁ f₂ g₁ g₂ h₁ h₂ => homotopic_add n w f₁ f₂ g₁ g₂ h₁ h₂

instance : HasFiniteBiproducts (CategoryTheory.Quotient (homotopic n w)) where
  out m :=
    { has_biproduct := fun f => by
        let Q := CategoryTheory.Quotient.functor (homotopic n w)
        let M : Fin m → MatrixFactorization n w := fun i => (f i).as
        refine HasBiproduct.mk ⟨
          { pt := Q.obj (pi M)
            π := fun i => Q.map (piProj M i)
            ι := fun i => Q.map (piIncl M i)
            ι_π := fun i j => ?_ }, isBilimitOfTotal _ ?_⟩
        · by_cases h : i = j
          · subst h
            rw [dif_pos rfl, ← Q.map_comp, piIncl_piProj_self, Q.map_id]
            rfl
          · rw [dif_neg h, ← Q.map_comp, piIncl_piProj_ne M h, Q.map_zero]
        · simp only [← Q.map_comp, ← Q.map_sum, sum_piProj_piIncl, Q.map_id] }

end MatrixFactorization

namespace Gluing

open MatrixFactorization

variable {n : ℕ} {σ₁ σ₂ ι σ : Type} {w₁ : MvPolynomial σ₁ ℚ} {w₂ : MvPolynomial σ₂ ℚ}
  {w : MvPolynomial σ ℚ} (Φ : Data n ι w₁ w₂ w) {M N : MatrixFactorization n w₁}
  {M' N' : MatrixFactorization n w₂}

/-- Gluing a fixed second map is additive. -/
def glueHomLeft (g : M' ⟶ N') : (M ⟶ N) →+ (glue Φ M M' ⟶ glue Φ N N') :=
  AddMonoidHom.mk' (fun f => glueHom Φ f g) fun f f' => glueHom_add_left Φ f f' g

/-- Gluing a fixed first map is additive. -/
def glueHomRight (f : M ⟶ N) : (M' ⟶ N') →+ (glue Φ M M' ⟶ glue Φ N N') :=
  AddMonoidHom.mk' (glueHom Φ f) (glueHom_add_right Φ f)

lemma glueHom_zero_left (g : M' ⟶ N') : glueHom Φ (0 : M ⟶ N) g = 0 :=
  (glueHomLeft Φ g).map_zero

lemma glueHom_zero_right (f : M ⟶ N) : glueHom Φ f (0 : M' ⟶ N') = 0 :=
  (glueHomRight Φ f).map_zero

lemma glueHom_sum {α β : Type*} (S : Finset α) (T : Finset β) (f : α → (M ⟶ N))
    (g : β → (M' ⟶ N')) :
    glueHom Φ (∑ x ∈ S, f x) (∑ y ∈ T, g y) = ∑ x ∈ S, ∑ y ∈ T, glueHom Φ (f x) (g y) :=
  (map_sum (glueHomLeft Φ _) f S).trans
    (Finset.sum_congr rfl fun x _ => map_sum (glueHomRight Φ (f x)) g T)

instance : (glueFunctor Φ).Additive where
  map_add {A B f f'} := by
    refine NatTrans.ext (funext fun X => ?_)
    obtain ⟨f₀, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective f
    obtain ⟨f₁, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective f'
    exact congrArg (CategoryTheory.Quotient.functor _).map (glueHom_add_left Φ f₀ f₁ _)

instance : (glueFunctor Φ).flip.Additive where
  map_add {A B g g'} := NatTrans.ext (funext fun X => ((glueFunctor Φ).obj X).map_add)

end Gluing

end Canon.LinkHomology.KhovanovRozansky

end
