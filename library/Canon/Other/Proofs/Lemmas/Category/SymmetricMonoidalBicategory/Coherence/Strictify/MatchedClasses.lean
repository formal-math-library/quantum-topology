import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Free
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.LeftUnitMatched
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.MiddleUnitMatched
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.NaturalityMatched
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.PentagonatorMatched
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.RightUnitMatched
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.StructureMatched

/-!
# Matched classes of paragraphs

For a model of a presentation, classes of paragraphs form a symmetric monoidal bicategory. A class
is matched when its value is a matched 2-cell. When moves form a congruence in which sentences
slide, matched classes are closed under the operations of that bicategory and contain its monoidal
cells. So an equation of the bicategory in which all cells but one are matched shows that the last
one is matched.

Being matched is a typeclass, so instance search shows that a pasting of matched cells is matched.

## Main definitions

* `SymmetricMonoidalComputad.ModelWords`: the bicategory of classes for one model.
* `SymmetricMonoidalComputad.LayerReading.IsSlidingReading`.
* `SymmetricMonoidalComputad.LayerReading.IsMatchedClass`.
* `SymmetricMonoidalComputad.LayerReading.HasMatchedInverse`.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData
open SymmetricMonoidalPresentation

universe w v u t g

namespace SymmetricMonoidalComputad

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
  {Q : SymmetricMonoidalPresentation.{t}} (I : Q.Model B)

/-- The bicategory of classes of paragraphs for one model. -/
abbrev ModelWords : Type t :=
  ClassWords (P := Q) (C := fun _ : PUnit.{1} => B) fun _ => I

variable {I}

/-- The value of a class. -/
def ModelWords.value {a b : ModelWords I} {f g : a ⟶ b} (η : f ⟶ g) :
    I.evalHom f ⟶ I.evalHom g :=
  Quotient.lift (fun p : Q.toSymmetricMonoidalComputad.Paragraph f g => I.toInterpretation.eval₂ p)
    (fun _ _ h => ClassWords.eval_eq h PUnit.unit) η

theorem ModelWords.value_comp {a b : ModelWords I} {f g k : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ k) :
    ModelWords.value (η ≫ θ) = ModelWords.value η ≫ ModelWords.value θ := by
  induction η using Quotient.inductionOn
  induction θ using Quotient.inductionOn
  rfl

namespace LayerReading

variable {G : List Q.Obj → List Q.Obj → Type g}
  {layerHom : ∀ {L L' : List Q.Obj}, G L L' → (nest I.obj L ⟶ nest I.obj L')}
  (R : LayerReading I.obj I.hom G layerHom)
  (P : ∀ {L L' : List Q.Obj} {p q : Layers G L L'},
    (p.eval I.obj layerHom ≅ q.eval I.obj layerHom) → Prop)

/-- The class of moves is a congruence and all sentences slide in it. -/
class IsSlidingReading : Prop where
  /-- The class of moves is a congruence. -/
  congruence : IsLayerCongruence (obj := I.obj) (hom := layerHom) P
  /-- Every sentence slides. -/
  slides {x y : Word Q.Obj} (f : Sentence Q.Hom x y) : R.Slides P f

/-- A class is matched when its value is invertible and matched. -/
class IsMatchedClass {a b : ModelWords I} {f g : a ⟶ b} (η : f ⟶ g) : Prop where
  /-- The invertible matched value. -/
  exists_iso : ∃ θ : I.evalHom f ≅ I.evalHom g,
    R.IsMatched P (f := f) (g := g) θ ∧ θ.hom = ModelWords.value η

/-- A sentence has a matched inverse: an inverse whose two comparisons are matched. -/
def HasMatchedInverse {a b : ModelWords I} (f : a ⟶ b) : Prop :=
  ∃ (f' : b ⟶ a) (u : 𝟙 a ≅ f ≫ f') (v : f' ≫ f ≅ 𝟙 b),
    R.IsMatchedClass P u.hom ∧ R.IsMatchedClass P v.hom

variable {R} {P} [hR : R.IsSlidingReading P]
variable {a b c d : ModelWords I}

instance isMatchedClass_id (f : a ⟶ b) : R.IsMatchedClass P (𝟙 f) :=
  ⟨⟨Iso.refl _, IsMatched.refl hR.congruence f, rfl⟩⟩

instance isMatchedClass_comp {f g k : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ k)
    [hη : R.IsMatchedClass P η] [hθ : R.IsMatchedClass P θ] : R.IsMatchedClass P (η ≫ θ) := by
  obtain ⟨x, hx, ex⟩ := hη.exists_iso
  obtain ⟨y, hy, ey⟩ := hθ.exists_iso
  exact ⟨⟨x ≪≫ y, hx.trans hR.congruence hy, by rw [ModelWords.value_comp, ← ex, ← ey]; rfl⟩⟩

instance isMatchedClass_refl (f : a ⟶ b) : R.IsMatchedClass P (Iso.refl f).hom :=
  isMatchedClass_id f

/-- The inverse of a matched class is matched. -/
theorem IsMatchedClass.inverse {f g : a ⟶ b} {η : f ⟶ g} {θ : g ⟶ f}
    (hη : R.IsMatchedClass P η) (e : η ≫ θ = 𝟙 f) : R.IsMatchedClass P θ := by
  obtain ⟨x, hx, ex⟩ := hη.exists_iso
  refine ⟨⟨x.symm, hx.symm hR.congruence, ?_⟩⟩
  have e' : x.hom ≫ ModelWords.value θ = 𝟙 _ := by
    rw [ex, ← ModelWords.value_comp, e]
    rfl
  rw [Iso.symm_hom, ← Category.comp_id x.inv, ← e', Iso.inv_hom_id_assoc]

instance isMatchedClass_inv {f g : a ⟶ b} (η : f ≅ g) [hη : R.IsMatchedClass P η.hom] :
    R.IsMatchedClass P η.inv :=
  hη.inverse η.hom_inv_id

/-- A factor of a matched composite behind a matched class is matched. -/
theorem IsMatchedClass.of_comp_left {f g k : a ⟶ b} {η : f ⟶ g} {θ : g ⟶ k}
    (hη : R.IsMatchedClass P η) (hθ : R.IsMatchedClass P (η ≫ θ)) : R.IsMatchedClass P θ := by
  obtain ⟨x, hx, ex⟩ := hη.exists_iso
  obtain ⟨y, hy, ey⟩ := hθ.exists_iso
  refine ⟨⟨x.symm ≪≫ y, (hx.symm hR.congruence).trans hR.congruence hy, ?_⟩⟩
  rw [Iso.trans_hom, Iso.symm_hom, ey, ModelWords.value_comp, ← ex, Iso.inv_hom_id_assoc]

/-- A factor of a matched composite in front of a matched class is matched. -/
theorem IsMatchedClass.of_comp_right {f g k : a ⟶ b} {η : f ⟶ g} {θ : g ⟶ k}
    (hθ : R.IsMatchedClass P θ) (hη : R.IsMatchedClass P (η ≫ θ)) : R.IsMatchedClass P η := by
  obtain ⟨x, hx, ex⟩ := hθ.exists_iso
  obtain ⟨y, hy, ey⟩ := hη.exists_iso
  refine ⟨⟨y ≪≫ x.symm, hy.trans hR.congruence (hx.symm hR.congruence), ?_⟩⟩
  rw [Iso.trans_hom, Iso.symm_hom, ey, ModelWords.value_comp, ← ex, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

instance isMatchedClass_whiskerLeft (f : a ⟶ b) {g k : b ⟶ c} (η : g ⟶ k)
    [hη : R.IsMatchedClass P η] : R.IsMatchedClass P (f ◁ η) := by
  obtain ⟨x, hx, ex⟩ := hη.exists_iso
  refine ⟨⟨whiskerLeftIso (I.evalHom f) x, hx.whiskerLeft hR.congruence f, ?_⟩⟩
  induction η using Quotient.inductionOn
  simp [ex]
  rfl

instance isMatchedClass_whiskerRight {f g : a ⟶ b} (η : f ⟶ g) (k : b ⟶ c)
    [hη : R.IsMatchedClass P η] : R.IsMatchedClass P (η ▷ k) := by
  obtain ⟨x, hx, ex⟩ := hη.exists_iso
  refine ⟨⟨whiskerRightIso x (I.evalHom k), hx.whiskerRight hR.congruence k, ?_⟩⟩
  induction η using Quotient.inductionOn
  simp [ex]
  rfl

instance isMatchedClass_tensorHom₂ {a' b' : ModelWords I} {f g : a ⟶ a'} {f' g' : b ⟶ b'}
    (η : f ⟶ g) (θ : f' ⟶ g') [hη : R.IsMatchedClass P η] [hθ : R.IsMatchedClass P θ] :
    R.IsMatchedClass P (tensorHom₂ η θ) := by
  obtain ⟨m, hm, em⟩ := hη.exists_iso
  obtain ⟨n, hn, en⟩ := hθ.exists_iso
  refine ⟨⟨tensorIso m n, hm.tensor hR.congruence hn, ?_⟩⟩
  induction η using Quotient.inductionOn
  induction θ using Quotient.inductionOn
  change tensorHom₂ m.hom n.hom = _
  rw [em, en]
  rfl

instance isMatchedClass_trans {f g k : a ⟶ b} (η : f ≅ g) (θ : g ≅ k)
    [hη : R.IsMatchedClass P η.hom] [hθ : R.IsMatchedClass P θ.hom] :
    R.IsMatchedClass P (η ≪≫ θ).hom :=
  isMatchedClass_comp η.hom θ.hom

instance isMatchedClass_symm {f g : a ⟶ b} (η : f ≅ g) [hη : R.IsMatchedClass P η.hom] :
    R.IsMatchedClass P η.symm.hom :=
  isMatchedClass_inv η

instance isMatchedClass_whiskerLeftIso (f : a ⟶ b) {g k : b ⟶ c} (η : g ≅ k)
    [hη : R.IsMatchedClass P η.hom] : R.IsMatchedClass P (whiskerLeftIso f η).hom :=
  isMatchedClass_whiskerLeft f η.hom

instance isMatchedClass_whiskerRightIso {f g : a ⟶ b} (η : f ≅ g) (k : b ⟶ c)
    [hη : R.IsMatchedClass P η.hom] : R.IsMatchedClass P (whiskerRightIso η k).hom :=
  isMatchedClass_whiskerRight η.hom k

instance isMatchedClass_tensorIso {a' b' : ModelWords I} {f g : a ⟶ a'} {f' g' : b ⟶ b'}
    (η : f ≅ g) (θ : f' ≅ g') [hη : R.IsMatchedClass P η.hom] [hθ : R.IsMatchedClass P θ.hom] :
    R.IsMatchedClass P (tensorIso η θ).hom :=
  isMatchedClass_tensorHom₂ η.hom θ.hom

/-! ### The monoidal cells -/

instance isMatchedClass_associator (f : a ⟶ b) (g : b ⟶ c) (k : c ⟶ d) :
    R.IsMatchedClass P (α_ f g k).hom :=
  ⟨⟨_, isMatched_compAssoc hR.congruence f g k, rfl⟩⟩

instance isMatchedClass_leftUnitor (f : a ⟶ b) : R.IsMatchedClass P (λ_ f).hom :=
  ⟨⟨_, isMatched_idComp hR.congruence f, rfl⟩⟩

instance isMatchedClass_rightUnitor (f : a ⟶ b) : R.IsMatchedClass P (ρ_ f).hom :=
  ⟨⟨_, isMatched_compId hR.congruence f, rfl⟩⟩

instance isMatchedClass_tensorId (x : ModelWords I × ModelWords I) :
    R.IsMatchedClass P (tensor.mapId x).hom :=
  ⟨⟨_, isMatched_tensorId hR.congruence x.1.word x.2.word, rfl⟩⟩

instance isMatchedClass_mapComp {x y z : ModelWords I × ModelWords I} (p : x ⟶ y) (q : y ⟶ z) :
    R.IsMatchedClass P (tensor.mapComp p q).hom :=
  ⟨⟨_, isMatched_tensorComp hR.congruence p.1 p.2 q.2 (hR.slides q.1), rfl⟩⟩

instance isMatchedClass_associatorUnit (a b c : ModelWords I) :
    R.IsMatchedClass P (associator a b c).unit.hom :=
  ⟨⟨_, isMatched_assocUnit hR.congruence a.word b.word c.word, rfl⟩⟩

instance isMatchedClass_associatorCounit (a b c : ModelWords I) :
    R.IsMatchedClass P (associator a b c).counit.hom :=
  ⟨⟨_, isMatched_assocCounit hR.congruence a.word b.word c.word, rfl⟩⟩

instance isMatchedClass_leftUnitorUnit (a : ModelWords I) :
    R.IsMatchedClass P (SymmetricMonoidalBicategoryData.leftUnitor a).unit.hom :=
  ⟨⟨_, isMatched_leftUnitorUnit hR.congruence a.word, rfl⟩⟩

instance isMatchedClass_leftUnitorCounit (a : ModelWords I) :
    R.IsMatchedClass P (SymmetricMonoidalBicategoryData.leftUnitor a).counit.hom :=
  ⟨⟨_, isMatched_leftUnitorCounit hR.congruence a.word, rfl⟩⟩

instance isMatchedClass_rightUnitorUnit (a : ModelWords I) :
    R.IsMatchedClass P (SymmetricMonoidalBicategoryData.rightUnitor a).unit.hom :=
  ⟨⟨_, isMatched_rightUnitorUnit hR.congruence a.word, rfl⟩⟩

instance isMatchedClass_rightUnitorCounit (a : ModelWords I) :
    R.IsMatchedClass P (SymmetricMonoidalBicategoryData.rightUnitor a).counit.hom :=
  ⟨⟨_, isMatched_rightUnitorCounit hR.congruence a.word, rfl⟩⟩

instance isMatchedClass_associatorNat {a' b' c' : ModelWords I} (f : a ⟶ a') (g : b ⟶ b')
    (k : c ⟶ c') : R.IsMatchedClass P (associatorNat f g k).hom :=
  ⟨⟨_, isMatched_assocNat hR.congruence f g k, rfl⟩⟩

instance isMatchedClass_leftUnitorNat (f : a ⟶ b) :
    R.IsMatchedClass P (leftUnitorNat f).hom :=
  ⟨⟨_, isMatched_leftUnitorNat hR.congruence f, rfl⟩⟩

instance isMatchedClass_rightUnitorNat (f : a ⟶ b) :
    R.IsMatchedClass P (rightUnitorNat f).hom :=
  ⟨⟨_, isMatched_rightUnitorNat hR.congruence f, rfl⟩⟩

instance isMatchedClass_pentagonator (a b c d : ModelWords I) :
    R.IsMatchedClass P (pentagonator a b c d).hom :=
  ⟨⟨_, isMatched_pentagonator hR.congruence a.word b.word c.word d.word, rfl⟩⟩

instance isMatchedClass_middleUnit (a b : ModelWords I) :
    R.IsMatchedClass P (middleUnit a b).hom :=
  ⟨⟨_, isMatched_middleUnit hR.congruence a.word b.word, rfl⟩⟩

instance isMatchedClass_leftUnit (a b : ModelWords I) :
    R.IsMatchedClass P (leftUnit a b).hom :=
  ⟨⟨_, isMatched_leftUnit hR.congruence a.word b.word, rfl⟩⟩

instance isMatchedClass_rightUnit (a b : ModelWords I) :
    R.IsMatchedClass P (rightUnit a b).hom :=
  ⟨⟨_, isMatched_rightUnit hR.congruence a.word b.word, rfl⟩⟩

/-! ### Cancellation -/

/-- A class is matched when its whiskering behind a sentence with a matched inverse is. -/
theorem IsMatchedClass.of_whiskerLeft {f : a ⟶ b} (hf : R.HasMatchedInverse P f) {g k : b ⟶ c}
    {η : g ⟶ k} (hη : R.IsMatchedClass P (f ◁ η)) : R.IsMatchedClass P η := by
  obtain ⟨f', u, v, -, hv⟩ := hf
  have e : η = (λ_ g).inv ≫ v.inv ▷ g ≫ (α_ f' f g).hom ≫ f' ◁ f ◁ η ≫ (α_ f' f k).inv ≫
      v.hom ▷ k ≫ (λ_ k).hom := by
    rw [← comp_whiskerLeft_assoc f' f η, ← whisker_exchange_assoc]
    simp
  rw [e]
  infer_instance

/-- A class is matched when its whiskering in front of a sentence with a matched inverse is. -/
theorem IsMatchedClass.of_whiskerRight {f : b ⟶ c} (hf : R.HasMatchedInverse P f) {g k : a ⟶ b}
    {η : g ⟶ k} (hη : R.IsMatchedClass P (η ▷ f)) : R.IsMatchedClass P η := by
  obtain ⟨f', u, v, hu, -⟩ := hf
  have e : η = (ρ_ g).inv ≫ g ◁ u.hom ≫ (α_ g f f').inv ≫ (η ▷ f) ▷ f' ≫ (α_ k f f').hom ≫
      k ◁ u.inv ≫ (ρ_ k).hom := by
    rw [whiskerRight_comp_symm η f f', Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id_assoc, whisker_exchange_assoc, whiskerLeft_hom_inv_assoc]
    simp
  rw [e]
  infer_instance

omit hR in
/-- A weak inverse with matched comparisons gives a matched inverse. -/
theorem HasMatchedInverse.of_weakInverse {f : a ⟶ b} {f' : b ⟶ a} (i : WeakInverse f f')
    [hu : R.IsMatchedClass P i.unit.hom] [hv : R.IsMatchedClass P i.counit.hom] :
    R.HasMatchedInverse P f :=
  ⟨f', i.unit, i.counit, hu, hv⟩

/-- An identity has a matched inverse. -/
theorem hasMatchedInverse_id (a : ModelWords I) : R.HasMatchedInverse P (𝟙 a) :=
  .of_weakInverse ⟨(λ_ _).symm, λ_ _⟩
    (hu := isMatchedClass_inv (λ_ (𝟙 a))) (hv := isMatchedClass_leftUnitor _)

/-- An associator has a matched inverse. -/
theorem hasMatchedInverse_associator (a b c : ModelWords I) :
    R.HasMatchedInverse P (associator a b c).hom :=
  .of_weakInverse (.ofEquivalence (associator a b c))

/-- An inverse associator has a matched inverse. -/
theorem hasMatchedInverse_associatorInv (a b c : ModelWords I) :
    R.HasMatchedInverse P (associator a b c).inv :=
  .of_weakInverse (WeakInverse.ofEquivalence (associator a b c)).symm

/-- A left unitor has a matched inverse. -/
theorem hasMatchedInverse_leftUnitor (a : ModelWords I) :
    R.HasMatchedInverse P (SymmetricMonoidalBicategoryData.leftUnitor a).hom :=
  .of_weakInverse (.ofEquivalence (SymmetricMonoidalBicategoryData.leftUnitor a))

/-- An inverse left unitor has a matched inverse. -/
theorem hasMatchedInverse_leftUnitorInv (a : ModelWords I) :
    R.HasMatchedInverse P (SymmetricMonoidalBicategoryData.leftUnitor a).inv :=
  .of_weakInverse (WeakInverse.ofEquivalence (SymmetricMonoidalBicategoryData.leftUnitor a)).symm

/-- A right unitor has a matched inverse. -/
theorem hasMatchedInverse_rightUnitor (a : ModelWords I) :
    R.HasMatchedInverse P (SymmetricMonoidalBicategoryData.rightUnitor a).hom :=
  .of_weakInverse (.ofEquivalence (SymmetricMonoidalBicategoryData.rightUnitor a))

/-- An inverse right unitor has a matched inverse. -/
theorem hasMatchedInverse_rightUnitorInv (a : ModelWords I) :
    R.HasMatchedInverse P (SymmetricMonoidalBicategoryData.rightUnitor a).inv :=
  .of_weakInverse (WeakInverse.ofEquivalence (SymmetricMonoidalBicategoryData.rightUnitor a)).symm

/-- A composite of sentences with matched inverses has one. -/
theorem HasMatchedInverse.comp {f : a ⟶ b} {g : b ⟶ c} (hf : R.HasMatchedInverse P f)
    (hg : R.HasMatchedInverse P g) : R.HasMatchedInverse P (f ≫ g) := by
  obtain ⟨f', u, v, hu, hv⟩ := hf
  obtain ⟨g', u', v', hu', hv'⟩ := hg
  exact .of_weakInverse ((⟨u, v⟩ : WeakInverse f f').comp ⟨u', v'⟩)

/-- A sentence related by a matched cell to one with a matched inverse has one. -/
theorem HasMatchedInverse.of_iso {f g : a ⟶ b} (hf : R.HasMatchedInverse P f) (e : f ≅ g)
    [R.IsMatchedClass P e.hom] : R.HasMatchedInverse P g := by
  obtain ⟨f', u, v, hu, hv⟩ := hf
  exact .of_weakInverse (⟨u ≪≫ whiskerRightIso e f', whiskerLeftIso f' e.symm ≪≫ v⟩ :
    WeakInverse g f')

/-- A tensor product of sentences with matched inverses has one. -/
theorem HasMatchedInverse.tensor {a' b' : ModelWords I} {f : a ⟶ a'} {g : b ⟶ b'}
    (hf : R.HasMatchedInverse P f) (hg : R.HasMatchedInverse P g) :
    R.HasMatchedInverse P (tensorHom f g) := by
  obtain ⟨f', u, v, hu, hv⟩ := hf
  obtain ⟨g', u', v', hu', hv'⟩ := hg
  exact .of_weakInverse (⟨(tensorId a b).symm ≪≫ tensorIso u u' ≪≫ (tensorComp f g f' g').symm,
    tensorComp f' g' f g ≪≫ tensorIso v v' ≪≫ tensorId a' b'⟩ :
    WeakInverse (tensorHom f g) (tensorHom f' g'))

end LayerReading

end SymmetricMonoidalComputad

end Canon
