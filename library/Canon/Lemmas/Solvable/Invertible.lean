/-
A solvable fusion category that is not the category of vector spaces has an invertible object
that is not the unit object.
-/
import Canon.Lemmas.TensorCat.PointedEquivalence
import Canon.Lemmas.TensorCat.GradingFPdim
import Canon.Lemmas.TensorCat.FPdimValues
import Canon.Lemmas.TensorCat.FusionCoeffBound
import Canon.Lemmas.TensorCat.FPdimCatEquivalence
import Canon.Lemmas.TensorCat.SimpleUnit
import Canon.Lemmas.TensorCat.FPdimCatLowerBound
import Canon.Lemmas.GaloisPresentation.Structure
import Canon.Lemmas.GaloisPresentation.Restriction

/-!
# Invertible objects of solvable fusion categories

A solvable fusion category `A` over an algebraically closed field of characteristic zero that
is not tensor equivalent to the category of vector spaces has an invertible object that is not
isomorphic to the unit object (Etingof, Gelaki, Nikshych and Ostrik, *Tensor categories*,
Proposition 9.8.5 (iii)).

The proof is an induction on the Frobenius–Perron dimension, through the structure theorem
`TensorCat.IsSolvable.exists_grading_or_galoisPresentation`. If `A` has a faithful grading by
a group of prime order `p` with solvable component `A₀` of degree `1`, the dimension of `A₀`
is that of `A` divided by `p`; either `A₀` is not the category of vector spaces, and an
invertible object of `A₀` that is not the unit object is one of `A`, or `A₀` has dimension
`1`, every component has dimension `1`, and a simple object of degree different from `1` has
dimension `1`, so it is invertible. If `A` has a Galois presentation, the twisted bimodule of
`TensorCat.BimodCatB.exists_res_of_galois` is invertible and not the unit object.

* `TensorCat.exists_isInvertible_of_fullSubcategory`,
  `TensorCat.exists_isInvertible_of_isTensorEquivalent`: transport of invertible objects that
  are not the unit object from fusion subcategories and along tensor equivalences.
* `TensorCat.Grading.exists_isInvertible_of_FPdimCat_component_one`: the graded case with
  trivial component of dimension `1`.
* `TensorCat.exists_isInvertible_of_isSolvable`: the theorem.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w' v₁ u₁ v₃ u₃

section Tools

variable (k : Type w') [Field k] [IsAlgClosed k] {C : Type u₁} [Category.{v₁} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]

include k in
/-- An invertible object of a fusion subcategory that is not the unit object of the
subcategory is an invertible object of the category that is not its unit object. -/
theorem exists_isInvertible_of_fullSubcategory (P : ObjectProperty C) [IsThickMonoidal P]
    (h : ∃ X : P.FullSubcategory, IsInvertible X ∧ IsEmpty (X ≅ 𝟙_ P.FullSubcategory)) :
    ∃ X : C, IsInvertible X ∧ IsEmpty (X ≅ 𝟙_ C) := by
  obtain ⟨X, hX, hX1⟩ := h
  have hfus : IsFusion k P.FullSubcategory := IsThickMonoidal.isFusion_fullSubcategory k P
  refine ⟨X.obj, ?_, ⟨fun e => hX1.false (P.fullyFaithfulι.preimageIso e)⟩⟩
  rw [FrobeniusPerron.isInvertible_iff_FPdim_eq_one k, ← FPdim_fullSubcategory k P X,
    ← FrobeniusPerron.isInvertible_iff_FPdim_eq_one k]
  exact hX

/-- A fusion category with a faithful grading by a non-trivial group whose component of
degree `1` has Frobenius–Perron dimension `1` has an invertible object that is not the unit
object: every simple object of degree different from `1`. -/
theorem Grading.exists_isInvertible_of_FPdimCat_component_one {G : Type} [Group G] [Finite G]
    (γ : Grading G C) (hγ : γ.IsFaithful) [IsFusion k (γ.component 1).FullSubcategory]
    (h1 : FPdimCat k (γ.component 1).FullSubcategory = 1) {g : G} (hg : g ≠ 1) :
    ∃ X : C, IsInvertible X ∧ IsEmpty (X ≅ 𝟙_ C) := by
  classical
  have := IsLocallyFinite.hasKernels k C
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  choose deg hdeg using fun a : SimpleClass C => γ.exists_component_of_simple a.out
  have hone : ∑ b : SimpleClass C, (if deg b = 1 then FPdim b.out ^ 2 else 0) = 1 := by
    rw [← h1, FPdimCat_fullSubcategory k (γ.component 1)]
    refine Finset.sum_congr rfl fun b _ => if_congr ⟨fun hb => ?_, fun hb => ?_⟩ rfl rfl
    · rw [← hb]
      exact hdeg b
    · exact γ.eq_of_mem_of_mem (Simple.not_isZero _) (hdeg b) hb
  obtain ⟨a, ha⟩ := γ.exists_simpleClass_of_isFaithful k hγ hdeg g
  have hsum := γ.sum_FPdim_sq_eq_one k hγ hdeg g
  rw [hone] at hsum
  have hle : FPdim a.out ^ 2 ≤ 1 := by
    rw [← hsum]
    have := Finset.single_le_sum (f := fun b : SimpleClass C =>
      if deg b = g then FPdim b.out ^ 2 else 0)
      (fun b _ => by split_ifs <;> positivity) (Finset.mem_univ a)
    simpa [ha] using this
  have hge : 1 ≤ FPdim a.out := FrobeniusPerron.one_le_FPdim k a.out (Simple.not_isZero _)
  refine ⟨a.out, (FrobeniusPerron.isInvertible_iff_FPdim_eq_one k a.out).2 (by nlinarith),
    ⟨fun e => hg ?_⟩⟩
  rw [← ha]
  exact γ.eq_of_mem_of_mem (Simple.not_isZero _) (hdeg a) (γ.of_iso e.symm γ.unit_mem)

omit [IsAlgClosed k] [IsFusion k C] in
/-- An invertible object that is not the unit object, in a category tensor equivalent to
`C`, gives one in `C`. -/
theorem exists_isInvertible_of_isTensorEquivalent {D : Type u₃} [Category.{v₃} D]
    [Preadditive D] [Linear k D] [MonoidalCategory D] (e : IsTensorEquivalent k C D)
    (h : ∃ Z : D, IsInvertible Z ∧ IsEmpty (Z ≅ 𝟙_ D)) :
    ∃ X : C, IsInvertible X ∧ IsEmpty (X ≅ 𝟙_ C) := by
  obtain ⟨F, _, -, _⟩ := e
  obtain ⟨Z, hZ, hZ1⟩ := h
  let i : F.obj (F.objPreimage Z) ≅ Z := F.objObjPreimageIso Z
  refine ⟨F.objPreimage Z, isInvertible_of_isInvertible_map F ?_, ⟨fun e' => hZ1.false
    (i.symm ≪≫ F.mapIso e' ≪≫ (Functor.Monoidal.εIso F).symm)⟩⟩
  obtain ⟨W, ⟨e₁⟩, ⟨e₂⟩⟩ := (exists_exactPairing_isIso_iff Z).1 hZ
  exact (exists_exactPairing_isIso_iff _).2
    ⟨W, ⟨whiskerRightIso i W ≪≫ e₁⟩, ⟨whiskerLeftIso W i ≪≫ e₂⟩⟩

end Tools

section Main

variable (k : Type w') [Field k] [IsAlgClosed k] [CharZero k]

/-- The induction behind `exists_isInvertible_of_isSolvable`, on a bound `2 ^ n` for the
Frobenius–Perron dimension. -/
theorem exists_isInvertible_of_isSolvable_of_lt (n : ℕ) :
    ∀ (A : Type u₁) [Category.{v₁} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
      [IsFusion k A], FPdimCat k A < 2 ^ n → IsSolvable k A →
      ¬ IsTensorEquivalent k A (FGModuleCat k) → ∃ X : A, IsInvertible X ∧ IsEmpty (X ≅ 𝟙_ A) := by
  induction n with
  | zero =>
    intro A _ _ _ _ _ hlt
    rw [pow_zero] at hlt
    exact absurd (one_le_FPdimCat_of_isFusion k A) (not_le.2 hlt)
  | succ n ih =>
    intro A _ _ _ _ _ hlt hA hvec
    obtain ⟨p, hp, ⟨γ, hγ, h0⟩ | hgal⟩ := hA.exists_grading_or_galoisPresentation k hvec
    · -- a faithful grading by a group of prime order with solvable trivial component
      have hfus : IsFusion k (γ.component 1).FullSubcategory :=
        IsThickMonoidal.isFusion_fullSubcategory k (γ.component 1)
      have hcard : Nat.card (Multiplicative (ZMod p)) = p :=
        (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod p)
      have : NeZero p := ⟨hp.ne_zero⟩
      have hdim := Grading.card_mul_FPdimCat_component_one k γ hγ
      rw [hcard] at hdim
      by_cases hv : IsTensorEquivalent k (γ.component 1).FullSubcategory (FGModuleCat k)
      · -- the trivial component is the category of vector spaces
        have h1 : FPdimCat k (γ.component 1).FullSubcategory = 1 :=
          letI : IsFusion k (FGModuleCat k) := fgModuleCat_isFusion
          (FPdimCat_eq_of_isTensorEquivalent k hv).trans (FrobeniusPerron.FPdimCat_fgModuleCat k)
        have hg : Multiplicative.ofAdd (1 : ZMod p) ≠ 1 := by
          have : Fact (1 < p) := ⟨hp.one_lt⟩
          intro h
          exact one_ne_zero (Multiplicative.ofAdd.injective h : (1 : ZMod p) = 0)
        exact Grading.exists_isInvertible_of_FPdimCat_component_one k γ hγ h1 hg
      · -- induction
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
        have h0pos : 0 ≤ FPdimCat k (γ.component 1).FullSubcategory :=
          FrobeniusPerron.FPdimCat_nonneg k
        have hlt' : FPdimCat k (γ.component 1).FullSubcategory < 2 ^ n := by
          rw [pow_succ] at hlt
          nlinarith
        exact exists_isInvertible_of_fullSubcategory k (γ.component 1)
          (ih (γ.component 1).FullSubcategory hlt' h0 hv)
    · -- a Galois presentation
      obtain ⟨𝔇, _, _, _, _, _, γ, _, _, _, _, _, 𝔅, z, hγ, -, hfrob, hconn, hfus, hequiv, hz,
        hinv, b, ⟨hb⟩, ⟨e⟩⟩ := hgal
      obtain ⟨Res, _, Z, -, hZ, hZ1, -⟩ :=
        BimodCatB.exists_res_of_galois k p hp γ hγ 𝔅 hfrob hconn hfus z hz hinv b hb e
      exact exists_isInvertible_of_isTensorEquivalent k hequiv ⟨Z, hZ, hZ1⟩

/-- **A solvable fusion category that is not the category of vector spaces has an invertible
object that is not the unit object** (Proposition 9.8.5 (iii)). -/
theorem exists_isInvertible_of_isSolvable (A : Type u₁) [Category.{v₁} A] [Preadditive A]
    [Linear k A] [MonoidalCategory A] [IsFusion k A] (hA : IsSolvable k A)
    (hvec : ¬ IsTensorEquivalent k A (FGModuleCat k)) :
    ∃ X : A, IsInvertible X ∧ IsEmpty (X ≅ 𝟙_ A) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (FPdimCat k A) (one_lt_two (α := ℝ))
  exact exists_isInvertible_of_isSolvable_of_lt k n A hn hA hvec

end Main

end TensorCat
