import Canon.ClassicalLanglands.AdjointRepresentation
import Canon.Lemmas.StatementNotions.InducedBundle.GroupHomomorphism
import Mathlib.Algebra.Lie.Semisimple.Defs

/-!
# Products of affine groups with a simple Lie algebra

If a product of affine groups with non-zero Lie algebras has a simple Lie algebra, then it has only
one factor.

## Main results

* `StatementNotions.eq_one_and_isIso_of_isSimple`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry MonObj
open HopfAlgebra

namespace StatementNotions

variable {k : Type u} [Field k]

/-- A map to a product is a homomorphism if its components are. -/
theorem isMonHom_of_isLimit {𝒞 : Type*} [Category 𝒞] [CartesianMonoidalCategory 𝒞] {J : Type*}
    {X G : 𝒞} [MonObj X] [MonObj G] {S : J → 𝒞} [∀ j, MonObj (S j)] {p : ∀ j, G ⟶ S j}
    [∀ j, IsMonHom (p j)] (hp : IsLimit (Fan.mk G p)) (f : X ⟶ G) (hf : ∀ j, IsMonHom (f ≫ p j)) :
    IsMonHom f where
  one_hom := hp.hom_ext fun ⟨j⟩ => by
    change (η ≫ f) ≫ p j = η ≫ p j
    rw [Category.assoc, IsMonHom.one_hom, IsMonHom.one_hom]
  mul_hom := hp.hom_ext fun ⟨j⟩ => by
    change (μ ≫ f) ≫ p j = ((f ⊗ₘ f) ≫ μ) ≫ p j
    rw [Category.assoc, Category.assoc, IsMonHom.mul_hom, IsMonHom.mul_hom, ← Category.assoc,
      tensorHom_comp_tensorHom]

section Affine

variable {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]

/-- The trivial homomorphism has differential zero. -/
theorem toForm_eq_zero_of_eq_one {f : A →ₐ[k] B} (hf : algHomEquivSpec f = 1)
    (ξ : PointDerivation k B) (a : A) : PointDerivation.toForm k B ξ (f a) = 0 := by
  obtain rfl : f = (1 : WithConv (A →ₐ[k] B)).ofConv :=
    algHomEquivSpec.injective (hf.trans algHomEquivSpec_one.symm)
  simp [Algebra.algebraMap_eq_smul_one, PointDerivation.toForm_one]

end Affine

variable {A : Type u} [CommRing A] [HopfAlgebra k A] {r : ℕ} {S : Fin r → Type u}
  [∀ i, CommRing (S i)] [∀ i, HopfAlgebra k (S i)]
  {p : ∀ i, (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of k)) ⟶
    (Spec (CommRingCat.of (S i))).asOver (Spec (CommRingCat.of k))} [∀ i, IsMonHom (p i)]

/-- **A product of simple groups with a simple Lie algebra has one factor.** -/
theorem eq_one_and_isIso_of_isSimple (hA : LieAlgebra.IsSimple k (PointDerivation k A))
    (hS : ∀ i, LieAlgebra.IsSimple k (PointDerivation k (S i))) (hp : IsLimit (Fan.mk _ p)) :
    r = 1 ∧ ∀ i, IsIso (p i) := by
  classical
  let G (i) := (Spec (CommRingCat.of (S i))).asOver (Spec (CommRingCat.of k))
  have hG (i) : Nontrivial (PointDerivation k (S i)) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact (hS i).non_abelian ⟨fun _ _ => Subsingleton.elim _ _⟩
  have hr : r ≠ 0 := by
    rintro rfl
    have h : 𝟙 _ = (1 : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of k)) ⟶ _) :=
      hp.hom_ext fun ⟨j⟩ => j.elim0
    refine hA.non_abelian ⟨fun ξ ζ => PointDerivation.ext fun a => ?_⟩
    exact (toForm_eq_zero_of_eq_one (algHomEquivSpec_id.trans h) _ a).trans (by simp)
  -- the inclusions of the factors
  let q (i) : ∀ j, G i ⟶ G j := Function.update (fun _ => 1) i (𝟙 (G i))
  have hq (i) : q i i = 𝟙 _ := Function.update_self _ _ _
  have hq' {i j} (h : j ≠ i) : q i j = 1 := Function.update_of_ne h _ _
  have hqm (i j) : IsMonHom (q i j) := by
    by_cases h : j = i
    · subst h
      rw [hq]
      infer_instance
    · rw [hq' h]
      exact inferInstanceAs (IsMonHom (toUnit (G i) ≫ (MonObj.one : 𝟙_ _ ⟶ G j)))
  let s (i) : G i ⟶ (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of k)) :=
    hp.lift (Fan.mk (G i) (q i))
  have hs (i j) : s i ≫ p j = q i j := hp.fac _ ⟨j⟩
  have hsm (i) : IsMonHom (s i) := isMonHom_of_isLimit hp _ fun j => by
    rw [hs]
    infer_instance
  choose π hπ using fun i => exists_bialgHom (p i)
  choose σ hσ using fun i => exists_bialgHom (s i)
  have h (i j) : algHomEquivSpec ((σ i : A →ₐ[k] S i).comp (π j : S j →ₐ[k] A)) = q i j := by
    rw [algHomEquivSpec_comp, hπ, hσ, hs]
  have hd (i) (ξ : PointDerivation k (S i)) :
      PointDerivation.map (π i) (PointDerivation.map (σ i) ξ) = ξ :=
    PointDerivation.ext fun a => congrArg (PointDerivation.toForm k (S i) ξ) (DFunLike.congr_fun
      (algHomEquivSpec.injective ((h i i).trans ((hq i).trans algHomEquivSpec_id.symm))) a)
  -- the projections are injective on Lie algebras
  have hinj (j) : Function.Injective (PointDerivation.map (π j)) := by
    refine (LieHom.ker_eq_bot _).1 ((hA.eq_bot_or_eq_top _).resolve_right fun hj => ?_)
    obtain ⟨ξ, hξ⟩ := exists_ne (0 : PointDerivation k (S j))
    have h₁ : PointDerivation.map (σ j) ξ ∈ (PointDerivation.map (π j)).ker := hj ▸ trivial
    exact hξ ((hd j ξ).symm.trans h₁)
  have hij (i j : Fin r) : j = i := by
    by_contra hne
    obtain ⟨ξ, hξ⟩ := exists_ne (0 : PointDerivation k (S i))
    have h₁ : PointDerivation.map (σ i) ξ = 0 := hinj j (PointDerivation.ext fun a =>
      (toForm_eq_zero_of_eq_one ((h i j).trans (hq' hne)) ξ a).trans (by simp))
    exact hξ ((hd i ξ).symm.trans ((congrArg _ h₁).trans (map_zero _)))
  refine ⟨le_antisymm (Fin.subsingleton_iff_le_one.1 ⟨fun i j => (hij i j).symm⟩)
    (Nat.one_le_iff_ne_zero.2 hr), fun i => ⟨s i, hp.hom_ext fun ⟨j⟩ => ?_, (hs i i).trans (hq i)⟩⟩
  obtain rfl := hij i j
  change (p j ≫ s j) ≫ p j = 𝟙 _ ≫ p j
  rw [Category.assoc, hs, hq, Category.comp_id, Category.id_comp]

end StatementNotions
