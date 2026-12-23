import Canon.Lemmas.FurtherProofs.EmergentFermions.Delooping.Points
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BimoduleContexts
import Canon.Lemmas.StatementNotions.Supercohomology.Ising.Category
import Canon.Lemmas.StatementNotions.Supercohomology.Ising.Context
import Canon.Lemmas.StatementNotions.Supercohomology.Ising.Kappa

/-!
# The contexts of an Ising category

The charged words of an Ising category are a context of invertible bimodules over super vector
spaces on every finite set, the same between all its elements.

## Main definitions

* `StatementNotions.IsingCategory`: Ising categories over super vector spaces.
* `StatementNotions.IsingCategory.context I n`: the context on `n + 1` elements.
* `StatementNotions.IsingCategory.kappa I i`: the sign `-1`.
-/

open CategoryTheory MonoidalCategory DouglasReutter HigherFusion TensorCat Limits FurtherProofs
open EmergentFermions StepDelooping MultifusionClassification

namespace StatementNotions

/-- A small braided fusion category under super vector spaces, whose objects of charge `1` are the
super vector spaces, with one more simple object, of charge `-1`. -/
structure IsingCategory where
  /-- The objects. -/
  carrier : Type
  [category : Category.{0} carrier]
  [preadditive : Preadditive carrier]
  [linear : Linear ℂ carrier]
  [monoidal : MonoidalCategory carrier]
  [braided : BraidedCategory carrier]
  [isFusion : IsFusion ℂ carrier]
  /-- The super vector spaces. -/
  embedding : (SuperVec ℂ).1 ⥤ carrier
  [braided_embedding : embedding.Braided]
  [additive_embedding : embedding.Additive]
  [linear_embedding : embedding.Linear ℂ]
  [full_embedding : embedding.Full]
  [faithful_embedding : embedding.Faithful]
  essImage_of_hasCharge (V : carrier) : HasCharge embedding 1 V → embedding.essImage V
  /-- The simple object of charge `-1`. -/
  sigma : carrier
  simple_sigma : Simple sigma
  hasCharge_sigma : HasCharge embedding (Multiplicative.ofAdd 1) sigma
  /-- The odd line acts on this object. -/
  action : sigma ⊗ embedding.obj (superLines.line 1) ≅ sigma
  iso_line_or_iso_sigma (V : carrier) : Simple V →
    (∃ a, Nonempty (V ≅ embedding.obj (superLines.line a))) ∨ Nonempty (V ≅ sigma)
  /-- The value at the unit of the braiding of its square. -/
  value : ℂ
  value_ne_zero : value ≠ 0
  comp_braiding_unit (f : 𝟙_ carrier ⟶ sigma ⊗ sigma) : f ≫ (β_ sigma sigma).hom = value • f
  comp_braiding_line (f : embedding.obj (superLines.line 1) ⟶ sigma ⊗ sigma) :
    f ≫ (β_ sigma sigma).hom = (Complex.I * value) • f

theorem nonempty_isingCategory : Nonempty IsingCategory := by
  obtain ⟨I, _, _, _, _, _, _, j, _, _, _, _, _, h₁, σ, h₂, h₃, ⟨t⟩, h₄, r, h₅, h₆, h₇⟩ :=
    exists_ising
  exact ⟨⟨I, j, h₁, σ, h₂, h₃, t, h₄, r, h₅, h₆, h₇⟩⟩

namespace IsingCategory

variable (I : IsingCategory)

instance : Category.{0} I.carrier := I.category

instance : Preadditive I.carrier := I.preadditive

instance : Linear ℂ I.carrier := I.linear

instance : MonoidalCategory I.carrier := I.monoidal

instance : BraidedCategory I.carrier := I.braided

instance : IsFusion ℂ I.carrier := I.isFusion

instance : I.embedding.Braided := I.braided_embedding

instance : I.embedding.Additive := I.additive_embedding

instance : I.embedding.Linear ℂ := I.linear_embedding

instance : I.embedding.Full := I.full_embedding

instance : I.embedding.Faithful := I.faithful_embedding

noncomputable instance : RightRigidCategory I.carrier :=
  (IsMultitensor.rigidCategory ℂ I.carrier).toRightRigidCategory

/-- Super vector spaces as words. -/
noncomputable abbrev words : (SuperVec ℂ).1 ⥤ SignedWord I.carrier :=
  I.embedding ⋙ Delooping.toWord I.carrier

theorem hasCharge_toWord_iff (s : Multiplicative (ZMod 2)) (X : I.carrier) :
    HasCharge I.words s ((Delooping.toWord I.carrier).obj X) ↔ HasCharge I.embedding s X :=
  HasCharge.map_iff _

/-- The words of charge `1` are the super vector spaces. -/
theorem essImage_words (V : SignedWord I.carrier) (hV : HasCharge I.words 1 V) :
    I.words.essImage V := by
  have i := (SignedWord.forget I.carrier).asEquivalence.unitIso.app V
  obtain ⟨e, ⟨u⟩⟩ := I.essImage_of_hasCharge _ ((I.hasCharge_toWord_iff _ _).1 (hV.of_iso i))
  exact ⟨e, ⟨(Delooping.toWord I.carrier).mapIso u ≪≫ i.symm⟩⟩

/-- The contexts of the charged words. -/
noncomputable def context (n : ℕ) : BimoduleContext ℂ n where
  toCentralCat := chargeCat I.words (Fin (n + 1))
  isInvertible := by
    refine invertibleContext_chargeCat I.words _ I.essImage_words
      ((I.hasCharge_toWord_iff _ _).2 I.hasCharge_sigma) fun h => ?_
    have := I.simple_sigma
    refine Simple.not_isZero I.sigma ((IsZero.iff_id_eq_zero _).2
      ((Delooping.toWord I.carrier).map_injective ?_))
    rw [CategoryTheory.Functor.map_id, Functor.map_zero]
    exact (IsZero.iff_id_eq_zero _).1 h

instance : MonoidalPreadditive I.carrier := IsMultitensor.monoidalPreadditiveB (k := ℂ)

instance : MonoidalLinear ℂ I.carrier := IsMultitensor.monoidalLinear

/-- The sign `-1` as an endomorphism of an element. -/
noncomputable def kappa {n : ℕ} (i : Fin (n + 1)) : (I.context n).toCentralCat.toGrayCat.hom i i :=
  StatementNotions.kappa I.words i

theorem conjugates_kappa (n : ℕ) :
    GrayCategories.Conjugates (I.context n).toCentralCat.toGrayCat I.kappa (𝟙 _) :=
  StatementNotions.conjugates_kappa I.words

theorem half_kappa {n : ℕ} (e : (SuperVec ℂ).1) (i : Fin (n + 1)) :
    RelativeProduct.half (I.context n).toCentralCat e (I.kappa i) =
      RelativeProduct.actMap (I.context n).toCentralCat (I.kappa i)
        ((parity ℂ).natIso.hom.app e) :=
  StatementNotions.half_kappa I.words e i

end IsingCategory

end StatementNotions
