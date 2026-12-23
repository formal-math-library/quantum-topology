import Canon.Lemmas.CategoryTheory.Monoidal.PlacedSystems
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Powers.MonoidalPowers

/-!
# Tensor powers of an object with a degree

Let symmetric monoidal categories with pullback functors be given over the objects of a category.
An object over `T` with a degree gives a graded system, and the tensor powers of this system have
tuples of morphisms to `T` as indices.  On these, permutations of the factors act by permutations of
the tuples.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.powIndex`: the index of a tuple of morphisms.
* `SatakeTheory.CoarseFunctor.isUniversal_powIndex`: the projections of a power of `T` are universal.
* `SatakeTheory.CoarseFunctor.permPow_powIndex`: the action of permutations.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory BraidRep CategoryTheory.GradedSystem

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] Hom.monoid Hom.commMonoid

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}
  {U T A : S} {d : T ⟶ U} {c : 𝒜 T} [CartesianMonoidalCategory S] [MonObj U]

variable (F d c) in
/-- The index of a tuple of morphisms. -/
def powIndex : (n : ℕ) → (Fin n → (A ⟶ T)) → (tensorPow (placed F d c) n).index A
  | 0, _ => PUnit.unit
  | n + 1, p => (p 0, powIndex n fun j => p j.succ)

theorem restrict_powIndex {B : S} (f : B ⟶ A) (n : ℕ) (p : Fin n → (A ⟶ T)) :
    (tensorPow (placed F d c) n).restrict f (powIndex F d c n p) =
      powIndex F d c n fun j => f ≫ p j := by
  induction n with
  | zero => rfl
  | succ n ih => exact Prod.ext rfl (ih _)

theorem bijective_powIndex (A : S) (n : ℕ) :
    Function.Bijective (powIndex F d c (A := A) n) := by
  induction n with
  | zero => exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨Fin.elim0, rfl⟩⟩
  | succ n ih =>
    refine ⟨fun p q h => ?_, fun ⟨a, i⟩ => ?_⟩
    · have h₁ : p 0 = q 0 := congrArg Prod.fst h
      have h₂ := ih.1 (congrArg Prod.snd h :)
      exact funext (Fin.cases h₁ fun j => congrFun h₂ j)
    · obtain ⟨q, rfl⟩ := ih.2 i
      exact ⟨Fin.cons a q, rfl⟩

/-- **The projections of a power are a universal index.** -/
theorem isUniversal_powIndex {n : ℕ} {p : Fin n → (A ⟶ T)}
    (hp : ∀ {B : S} (q : Fin n → (B ⟶ T)), ∃! f : B ⟶ A, ∀ j, f ≫ p j = q j) :
    (tensorPow (placed F d c) n).IsUniversal (powIndex F d c n p) := fun B i => by
  obtain ⟨q, rfl⟩ := (bijective_powIndex B n).2 i
  obtain ⟨f, hf, hf'⟩ := hp q
  refine ⟨f, (restrict_powIndex f n p).trans (congrArg _ (funext hf)), fun g hg => hf' g ?_⟩
  exact congrFun ((bijective_powIndex B n).1 ((restrict_powIndex g n p).symm.trans hg))

variable [BraidedCategory S] [IsCommMonObj U]

theorem gen_powIndex {n : ℕ} (i : Fin n) (p : Fin (n + 1) → (A ⟶ T)) :
    (gen (placed F d c) n i).hom.index (powIndex F d c (n + 1) p) =
      powIndex F d c (n + 1) (p ∘ Equiv.swap i.castSucc i.succ) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Prod.ext (congrArg p (Equiv.swap_apply_left _ _).symm) (Prod.ext
        (congrArg p (Equiv.swap_apply_right _ _).symm) (congrArg (powIndex F d c n)
          (funext fun j => congrArg p (Equiv.swap_apply_of_ne_of_ne ?_ ?_).symm)))
      · exact Fin.succ_ne_zero _
      · exact fun h => Fin.succ_ne_zero j (Fin.succ_injective _ h)
    · have h : (fun j => p j.succ) ∘ Equiv.swap i.castSucc i.succ =
          fun j => (p ∘ Equiv.swap i.succ.castSucc i.succ.succ) j.succ := funext fun j =>
        congrArg p ((Fin.succ_injective _).swap_apply i.castSucc i.succ j).symm
      refine Prod.ext (congrArg p (Equiv.swap_apply_of_ne_of_ne ?_ ?_).symm)
        ((ih i fun j => p j.succ).trans (congrArg (powIndex F d c (n + 1)) h))
      · exact (Fin.succ_ne_zero i.castSucc).symm
      · exact (Fin.succ_ne_zero i.succ).symm

/-- **Permutations of the factors** permute the morphisms of a tuple. -/
theorem permPow_powIndex (n : ℕ) (σ : Equiv.Perm (Fin n)) (p : Fin n → (A ⟶ T)) :
    (permPow (placed F d c) n σ).hom.index (powIndex F d c n p) =
      powIndex F d c n (p ∘ σ.symm) := by
  have h1 (n : ℕ) (p : Fin n → (A ⟶ T)) : (permPow (placed F d c) n 1).hom.index
      (powIndex F d c n p) = powIndex F d c n p := by
    rw [map_one]
    rfl
  cases n with
  | zero =>
    rw [Subsingleton.elim σ 1]
    exact h1 0 p
  | succ n =>
    induction σ using perm_induction generalizing p with
    | swap i => rw [permPow_swap_castSucc, gen_powIndex, Equiv.symm_swap]
    | one => exact h1 _ p
    | mul σ τ hσ hτ =>
      rw [map_mul]
      exact (congrArg (permPow (placed F d c) (n + 1) σ).hom.index (hτ p)).trans (hσ _)

end SatakeTheory.CoarseFunctor

end
