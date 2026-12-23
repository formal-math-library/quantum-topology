import Canon.Lemmas.StatementNotions.Supercohomology.PassageMaps
import Canon.Lemmas.StatementNotions.Supercohomology.TwoClasses

/-!
# Passages on contexts of super vector spaces

Let `κ` be endomorphisms of order two of the objects of a context of super vector spaces which pass
all 1-morphisms up to a fermion.  Then `κ i` is not equivalent to the unit, and every invertible
endomorphism of `i` is equivalent to one of the two.

## Main definitions

* `StatementNotions.KappaPassage.cls`: the class of `κ i`.

## Main results

* `StatementNotions.KappaPassage.areSigns`: the classes are signs.
-/

universe u v₁ u₁

open CategoryTheory Bicategory HigherFusion TensorCat Limits

noncomputable section

namespace StatementNotions

open FurtherProofs Cells RelativeProduct GrayWords
open FurtherProofs.EmergentFermions (FermionLines)
open FurtherProofs.MultifusionClassification (IsInvertible)
open ShortProofs.HigherFusion (InvertibleContext)
open UniversalMonoid (word)

theorem cell_smul_id_congr {B : LinearTwoCat.{0, u} ℂ} {a b a' b' : B} (ha : a = a') (hb : b = b')
    {f : a ⟶ b} {f' : a' ⟶ b'} (h : word f = word f') (r : ℂ) :
    cell (r • 𝟙 f) = cell (r • 𝟙 f') := by
  subst ha hb
  obtain rfl := UniversalMonoid.word_injective h
  rfl

namespace KappaPassage

variable {ι : Type} {i j : ι}

section

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [BraidedCategory E] {Y : CentralCat.{0, u} ℂ ι E} {F : FermionLines E} {w : ℂ}
  (P : KappaPassage Y F w)

theorem isInvertible_kappa (i : ι) : IsInvertible (P.kappa i) :=
  ⟨P.kappa i, eqToHom (P.mul_self i), eqToHom (P.mul_self i).symm,
    CoherentSections.isEquivalence_eqToHom _, CoherentSections.isEquivalence_eqToHom _⟩

/-- The class of `κ i`. -/
def cls (i : InvertibleClasses Y.toGrayCat) : i ⟶ i := InvertibleClasses.mk (P.isInvertible_kappa i)

theorem pass_ne_zero {x y : Y.toGrayCat.hom i j} {f : x ⟶ y} (hf : 𝟙 f ≠ 0) : P.pass f ≠ 0 := by
  intro h
  have h₁ : cell (P.pass f) = cell ((2 : ℂ) • 𝟙 (P.after f)) * cell (P.pass f) := by
    rw [← cell_comp, h, comp_zero]
  have hx (x : Y.toGrayCat.hom i j) :
      Y.toGrayCat.tensor (Y.toGrayCat.tensor (P.kappa i) x) (P.kappa j) = x := by
    rw [P.comm, Y.toGrayCat.tensor_assoc, P.mul_self, Y.toGrayCat.tensor_unit]
  have h₂ : tensorRight Y.toGrayCat (P.kappa j) (cell ((2 : ℂ) • 𝟙 (P.after f))) =
      cell ((2 : ℂ) • 𝟙 (f ≫ 𝟙 y)) := by
    refine (mapFun_smul_cell _ _ _).trans ?_
    rw [CategoryTheory.Functor.map_id]
    exact cell_smul_id_congr (hx x) (hx y)
      ((P.word_after_after f).trans (congrArg word (Bicategory.Strict.comp_id f).symm)) _
  have h₃ : left f (cell (lineOne Y F y)) =
      cell ((2 : ℂ) • 𝟙 (f ≫ 𝟙 y)) * left f (cell (lineOne Y F y)) := by
    rw [← h₂, ← P.pass_twice f]
    simp only [← mul_assoc]
    rw [← map_mul, ← h₁]
  rw [left_cell, ← cell_comp, cell_inj, Linear.smul_comp, Category.id_comp, two_smul,
    left_eq_add] at h₃
  have h₄ : 𝟙 (f ≫ 𝟙 y) = 0 := by
    rw [← (whiskerLeftIso f (lineOneIso F y)).hom_inv_id]
    exact (congrArg (· ≫ _) h₃).trans zero_comp
  exact hf (by rw [← (ρ_ f).inv_hom_id, ← Category.comp_id (ρ_ f).inv, h₄, comp_zero, zero_comp])

end

variable {X : CentralCat.{0, u} ℂ ι (SuperVec.{0} ℂ).1} {w : ℂ} (P : KappaPassage X superLines w)

/-- The unit is not equivalent to `κ i`: the passage past an equivalence `f` would be odd, but
`f ⊗ κ i` and `κ i ⊗ f` are isomorphic. -/
theorem not_isEquivalence (hi : (X.central.fn i).IsEquivalence)
    (f : X.toGrayCat.unit i ⟶ P.kappa i) : ¬ Bicategory.IsEquivalence f := fun hf => by
  let D := X.toGrayCat
  let f' : D.unit i ⟶ D.tensor (P.kappa i) (D.unit i) := f ≫ eqToHom (D.tensor_unit _).symm
  have hw : word f' = word f := by
    rw [UniversalMonoid.word_comp, UniversalMonoid.word_eqToHom, mul_one]
  let e : f' ≫ P.before f ≅ f' ≫ P.after f :=
    renameIso (D.tensor_unit _) rfl (D.interchange f f)
      (word_comp_congr ((word_unit_right D f).trans hw.symm) rfl)
      (word_comp_congr ((word_unit_left D f).trans hw.symm) (P.word_after f).symm)
  have := CoherentSections.isEquivalence_precomp
    (hf.comp (CoherentSections.isEquivalence_eqToHom (D.tensor_unit _).symm))
      (D.tensor (P.kappa i) (P.kappa i))
  let e' : P.before f ≅ P.after f := (precomp _ f').preimageIso e
  have h0 : 𝟙 f ≠ 0 := fun h => by
    obtain ⟨g, ⟨a⟩, -⟩ := hf
    have := simple_id_of_isInvertible hi (isInvertible_unit i)
    exact Simple.not_isZero (𝟙 (D.unit i))
      ((isZero_comp_left ℂ ((IsZero.iff_id_eq_zero f).2 h) g).of_iso a)
  have hd : P.degree (D.unit i) + P.degree (P.kappa i) = 1 := by
    rw [P.degree_unit, P.degree_kappa, zero_add]
  have hs := subsingleton_hom_line hi (isInvertible_tensor (P.isInvertible_kappa i)
    (P.isInvertible_kappa i)) (CoherentSections.isEquivalence_map (D.left (P.kappa i)) hf)
  rw [← hd] at hs
  exact P.pass_ne_zero h0 ((cancel_epi e'.hom).1 (hs.elim _ _))

/-- **The classes of the endomorphisms of a passage are signs** in a context of super vector
spaces. -/
theorem areSigns (hX : InvertibleContext ℂ X) (h : ∀ i, (X.central.fn i).IsEquivalence) :
    InvertibleClasses.AreSigns P.cls := fun i => by
  have hu := isInvertible_unit (D := X.toGrayCat) i
  have hκ := P.isInvertible_kappa i
  refine ⟨fun e => ?_, fun f => or_iff_not_imp_left.2 fun h₁ => ?_⟩
  · obtain ⟨f, g, ⟨a⟩, ⟨b⟩⟩ := InvertibleClasses.mk_eq_mk_iff.1 e
    exact P.not_isEquivalence (h i) g ⟨f, ⟨b.symm⟩, ⟨a.symm⟩⟩
  · obtain ⟨x, hx⟩ := f
    obtain ⟨f, hf⟩ := exists_simple_hom_unit hX (h i) hx
    obtain ⟨g, hg⟩ := exists_simple_hom_unit hX (h i) hκ
    obtain ⟨⟨r, ⟨adj⟩⟩, -⟩ := hX.hasAdjoints g
    have hr := simple_of_adjunction hX adj
    refine InvertibleClasses.mk_eq_mk_iff.2 (exists_isEquivalence_comp hX (h i) hx hu hκ f r
      (fun h' => h₁ ?_) fun h' => ?_)
    · exact InvertibleClasses.mk_eq_mk_iff.2 ⟨f, isEquivalence_of_parityRank hX (h i) hx hu f h'⟩
    · exact P.not_isEquivalence (h i) r (isEquivalence_of_parityRank hX (h i) hu hκ r h')

end KappaPassage

end StatementNotions
