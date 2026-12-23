/-
Fusion subcategories of solvable fusion categories are solvable.
-/
import Canon.Lemmas.Bimod.FPdimCat
import Canon.Lemmas.GaloisPresentation.Structure
import Canon.Lemmas.TensorCat.FPdimCatEquivalence
import Canon.Lemmas.TensorCat.FPdimCatLowerBound
import Canon.Lemmas.TensorCat.GradingFPdim
import Canon.Lemmas.TensorCat.SmallModel
import Canon.Lemmas.TensorCat.SolvableSubcategory.Galois
import Canon.Lemmas.TensorCat.Subcategory

/-!
# Fusion subcategories of solvable fusion categories

Every fusion subcategory of a solvable fusion category over an algebraically closed field of
characteristic zero is solvable (`TensorCat.isSolvable_fullSubcategory`). The proof is an
induction on the Frobenius–Perron dimension (`TensorCat.isHereditarilySolvable_of_FPdimCat_lt`)
through the structure theorem: a solvable fusion category that is not the vector spaces has a
faithful grading by a group of prime order `p` with solvable component of degree `1`, or a
Galois presentation at `p`; in both cases the component has dimension `1 / p` of the dimension
of the category.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k]

variable [CharZero k]

/-- A solvable fusion category of Frobenius–Perron dimension less than `2 ^ n` is hereditarily
solvable: induction on `n` through the structure theorem. -/
theorem isHereditarilySolvable_of_FPdimCat_lt (n : ℕ) :
    ∀ (A : Type (max u v)) [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
      [IsFusion k A], FPdimCat k A < 2 ^ n → IsSolvable k A → IsHereditarilySolvable k A := by
  induction n with
  | zero =>
    intro A _ _ _ _ _ hlt
    have := one_le_FPdimCat_of_isFusion k A
    norm_num at hlt
    linarith
  | succ n ih =>
    intro A _ _ _ _ _ hlt hA
    by_cases hvec : IsTensorEquivalent k A (FGModuleCat k)
    · exact IsHereditarilySolvable.of_isTensorEquivalent_vec k hA hvec
    obtain ⟨p, hp, h | h⟩ := IsSolvable.exists_grading_or_galoisPresentation k hA hvec
    · obtain ⟨γ, hγ, hsol⟩ := h
      have : Fact p.Prime := ⟨hp⟩
      have : IsFusion k (γ.component 1).FullSubcategory := hsol.1
      have hdim := Grading.card_mul_FPdimCat_component_one k γ hγ
      have hcard : Nat.card (Multiplicative (ZMod p)) = p := by simp
      rw [hcard] at hdim
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have h0 : 0 ≤ FPdimCat k (γ.component 1).FullSubcategory :=
        FrobeniusPerron.FPdimCat_nonneg k
      have hlt' : FPdimCat k (γ.component 1).FullSubcategory < 2 ^ n := by
        rw [pow_succ] at hlt
        nlinarith
      exact IsHereditarilySolvable.of_grading k inferInstance γ (ih _ hlt' hsol)
    · obtain ⟨𝔇, _, _, _, _, _, γ, _, _, _, _, _, 𝔅, z, hγ, hsol, hfrob, hconn, hfus, he, hz,
        hinv, b, ⟨hb⟩, ⟨e⟩⟩ := h
      have : Fact p.Prime := ⟨hp⟩
      have : IsFusion k (γ.component 1).FullSubcategory := hsol.1
      have hdim := Grading.card_mul_FPdimCat_component_one k γ hγ
      have hcard : Nat.card (Multiplicative (ZMod p)) = p := by simp
      rw [hcard, ← BimodCatB.FPdimCat_eq k 𝔅, ← FPdimCat_eq_of_isTensorEquivalent k he] at hdim
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have h0 : 0 ≤ FPdimCat k (γ.component 1).FullSubcategory :=
        FrobeniusPerron.FPdimCat_nonneg k
      have hlt' : FPdimCat k (γ.component 1).FullSubcategory < 2 ^ n := by
        rw [pow_succ] at hlt
        nlinarith
      have hB := IsHereditarilySolvable.bimodCat_of_galois k p hp γ hγ 𝔅 hfrob hconn hfus z hz
        hinv b hb e (ih _ hlt' hsol)
      obtain ⟨F, hM, hF, hE⟩ := he
      have := hF.1
      have := hF.2.1
      exact hB.of_fullyFaithful k F

universe v₁ u₁

/-- **Fusion subcategories of solvable fusion categories are solvable fusion categories.** -/
theorem isSolvable_fullSubcategory (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [IsFusion k C] (P : ObjectProperty C) [IsFusionSubcategory k P]
    (hC : IsSolvable k C) : IsFusion k P.FullSubcategory ∧ IsSolvable k P.FullSubcategory := by
  have hP : IsThickMonoidal P := IsFusionSubcategory.isThickMonoidal k P
  have hfus : IsFusion k P.FullSubcategory := IsThickMonoidal.isFusion_fullSubcategory k P
  refine ⟨hfus, ?_⟩
  obtain ⟨C', _, _, _, _, hC'fus, he⟩ :=
    exists_small_isFusion_isTensorEquivalent.{w, v₁, max u₁ v₁, u₁} k C
  have hC' : IsSolvable k C' := IsSolvable.of_isTensorEquivalent' k hC he
  obtain ⟨n, hn⟩ : ∃ n : ℕ, FPdimCat k C' < 2 ^ n := pow_unbounded_of_one_lt _ one_lt_two
  have hH := isHereditarilySolvable_of_FPdimCat_lt.{w, v₁, u₁} k n C' hn hC'
  obtain ⟨F, hM, hF, hE⟩ := he.symm
  have := hF.1
  have := hF.2.1
  exact hH.isSolvable_of_fullyFaithful k (P.ι ⋙ F)

end TensorCat
