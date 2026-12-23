import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.ClassCategory
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Pasting
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorFunctor

/-!
# 2-morphisms conjugate by pastings

Two 2-morphisms of a presented bicategory are conjugate by a class of generators when isomorphisms
pasted from the class carry one to the other. The naturality of the structure of a symmetric
monoidal bicategory says that whiskerings and tensor products of a 2-morphism which differ by
structure 1-morphisms are conjugate.

## Main definitions

* `SymmetricMonoidalPresentation.Free.IsConjugate`.

## Main results

* `SymmetricMonoidalPresentation.Free.exists_isPastingIso_of_cls`: equal classes in the restricted
  presentation give pasted isomorphisms.
* `IsConjugate.tensor_id_id`, `IsConjugate.id_tensor`, `IsConjugate.tensor_id_slide`.
-/

namespace Canon.SymmetricMonoidalPresentation.Free

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  ClassCategory

universe u

variable {P : SymmetricMonoidalPresentation.{u}} {p : GeneratorClass P}

/-- Pastings of the class are closed under identities. -/
theorem IsPastingIso.refl {a b : Free P} (f : a ⟶ b) : IsPastingIso p (Iso.refl f) :=
  ⟨.id f, .id f⟩

/-- Pastings of the class are closed under inverses. -/
theorem IsPastingIso.symm {a b : Free P} {f g : a ⟶ b} {i : f ≅ g} (h : IsPastingIso p i) :
    IsPastingIso p i.symm :=
  ⟨h.inv, h.hom⟩

/-- Pastings of the class are closed under composition. -/
theorem IsPastingIso.trans {a b : Free P} {f g k : a ⟶ b} {i : f ≅ g} {j : g ≅ k}
    (hi : IsPastingIso p i) (hj : IsPastingIso p j) : IsPastingIso p (i ≪≫ j) :=
  ⟨hi.hom.comp hj.hom, hj.inv.comp hi.inv⟩

/-- Pastings of the class are closed under whiskering on the left. -/
theorem IsPastingIso.whiskerLeft {a b c : Free P} (k : a ⟶ b) {f g : b ⟶ c} {i : f ≅ g}
    (h : IsPastingIso p i) : IsPastingIso p (whiskerLeftIso k i) :=
  ⟨h.hom.whiskerLeft k, h.inv.whiskerLeft k⟩

/-- Pastings of the class are closed under whiskering on the right. -/
theorem IsPastingIso.whiskerRight {a b c : Free P} {f g : a ⟶ b} {i : f ≅ g}
    (h : IsPastingIso p i) (k : b ⟶ c) : IsPastingIso p (whiskerRightIso i k) :=
  ⟨h.hom.whiskerRight k, h.inv.whiskerRight k⟩

/-- Pastings of the class are closed under tensor products. -/
theorem IsPastingIso.tensor {a a' b b' : Free P} {f g : a ⟶ a'} {f' g' : b ⟶ b'} {i : f ≅ g}
    {j : f' ≅ g'} (hi : IsPastingIso p i) (hj : IsPastingIso p j) :
    IsPastingIso p (tensorIso i j) :=
  ⟨hi.hom.tensor hj.hom, hi.inv.tensor hj.inv⟩

/-- A coherence cell is a pasting. -/
theorem isPastingIso_cohIso {a b : Free P} {f g : a ⟶ b}
    (c : P.toSymmetricMonoidalComputad.Coherence f g) : IsPastingIso p (cohIso c) :=
  ⟨.coh c, .cohInv c⟩

/-- The underlying 2-morphism of a tensor product of isomorphisms. -/
theorem tensorIso_hom {a a' b b' : Free P} {f f' : a ⟶ a'} {g g' : b ⟶ b'}
    (i : f ≅ f') (j : g ≅ g') : (tensorIso i j).hom = tensorHom₂ i.hom j.hom :=
  rfl

/-- The inverse of a tensor product of isomorphisms. -/
theorem tensorIso_inv {a a' b b' : Free P} {f f' : a ⟶ a'} {g g' : b ⟶ b'}
    (i : f ≅ f') (j : g ≅ g') : (tensorIso i j).inv = tensorHom₂ i.inv j.inv :=
  rfl

variable (p) in
/-- The class of a 1-morphism among the isomorphism classes of the restricted presentation. -/
abbrev classOf {a b : Free P} (f : a ⟶ b) :
    (⟨Free.mk (P := restrict p) a.word⟩ : ClassCategory (Free (restrict p))) ⟶
      ⟨Free.mk (P := restrict p) b.word⟩ :=
  cls (a := Free.mk (P := restrict p) a.word) (b := Free.mk (P := restrict p) b.word) f

/-- Equal classes give a pasted isomorphism. -/
theorem exists_isPastingIso_of_cls {a b : Free P} {f g : a ⟶ b}
    (h : classOf p f = classOf p g) : ∃ i : f ≅ g, IsPastingIso p i := by
  obtain ⟨i⟩ := ClassCategory.nonempty_iso h
  exact exists_isPastingIso i

variable (p) in
/-- Two 2-morphisms are conjugate when pasted isomorphisms carry one to the other. -/
def IsConjugate {a b : Free P} {f g f' g' : a ⟶ b} (η : f ⟶ g) (η' : f' ⟶ g') : Prop :=
  ∃ (i : f ≅ f') (j : g ≅ g'), IsPastingIso p i ∧ IsPastingIso p j ∧ η ≫ j.hom = i.hom ≫ η'

namespace IsConjugate

variable {a b c d : Free P} {f g f' g' : a ⟶ b} {η : f ⟶ g} {η' : f' ⟶ g'}

/-- A 2-morphism is conjugate to itself. -/
theorem refl (η : f ⟶ g) : IsConjugate p η η :=
  ⟨Iso.refl f, Iso.refl g, .refl f, .refl g, by simp⟩

/-- Equal 2-morphisms are conjugate. -/
theorem of_eq {θ : f ⟶ g} (h : η = θ) : IsConjugate p η θ :=
  h ▸ refl η

/-- Conjugacy is symmetric. -/
theorem symm (h : IsConjugate p η η') : IsConjugate p η' η := by
  obtain ⟨i, j, hi, hj, e⟩ := h
  exact ⟨i.symm, j.symm, hi.symm, hj.symm, by simp [Iso.comp_inv_eq, Category.assoc, e]⟩

/-- Conjugacy is transitive. -/
theorem trans {f'' g'' : a ⟶ b} {η'' : f'' ⟶ g''} (h : IsConjugate p η η')
    (h' : IsConjugate p η' η'') : IsConjugate p η η'' := by
  obtain ⟨i, j, hi, hj, e⟩ := h
  obtain ⟨i', j', hi', hj', e'⟩ := h'
  refine ⟨i ≪≫ i', j ≪≫ j', hi.trans hi', hj.trans hj', ?_⟩
  simp [reassoc_of% e, e']

/-- Conjugacy is kept by whiskering on the left. -/
theorem whiskerLeft (h : IsConjugate p η η') (k : c ⟶ a) : IsConjugate p (k ◁ η) (k ◁ η') := by
  obtain ⟨i, j, hi, hj, e⟩ := h
  exact ⟨whiskerLeftIso k i, whiskerLeftIso k j, hi.whiskerLeft k, hj.whiskerLeft k,
    by simp [← Bicategory.whiskerLeft_comp, e]⟩

/-- Conjugacy is kept by whiskering on the right. -/
theorem whiskerRight (h : IsConjugate p η η') (k : b ⟶ c) : IsConjugate p (η ▷ k) (η' ▷ k) := by
  obtain ⟨i, j, hi, hj, e⟩ := h
  exact ⟨whiskerRightIso i k, whiskerRightIso j k, hi.whiskerRight k, hj.whiskerRight k,
    by simp [← comp_whiskerRight, e]⟩

/-- Conjugacy is kept by tensor products. -/
theorem tensor {a' b' : Free P} {k l k' l' : a' ⟶ b'} {θ : k ⟶ l} {θ' : k' ⟶ l'}
    (h : IsConjugate p η η') (h' : IsConjugate p θ θ') :
    IsConjugate p (tensorHom₂ η θ) (tensorHom₂ η' θ') := by
  obtain ⟨i, j, hi, hj, e⟩ := h
  obtain ⟨i', j', hi', hj', e'⟩ := h'
  refine ⟨tensorIso i i', tensorIso j j', hi.tensor hi', hj.tensor hj', ?_⟩
  change tensorHom₂ η θ ≫ tensorHom₂ j.hom j'.hom = tensorHom₂ i.hom i'.hom ≫ tensorHom₂ η' θ'
  rw [← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp, e, e']

/-- A whiskered identity is removed. -/
theorem id_whiskerLeft (η : f ⟶ g) : IsConjugate p (𝟙 a ◁ η) η :=
  ⟨λ_ f, λ_ g, isPastingIso_cohIso (.idComp f), isPastingIso_cohIso (.idComp g), by simp⟩

/-- A whiskered identity is removed. -/
theorem whiskerRight_id (η : f ⟶ g) : IsConjugate p (η ▷ 𝟙 b) η :=
  ⟨ρ_ f, ρ_ g, isPastingIso_cohIso (.compId f), isPastingIso_cohIso (.compId g), by simp⟩

/-- Whiskering twice on the left is whiskering by the composite. -/
theorem comp_whiskerLeft (h : c ⟶ d) (k : d ⟶ a) (η : f ⟶ g) :
    IsConjugate p ((h ≫ k) ◁ η) (h ◁ (k ◁ η)) :=
  ⟨α_ h k f, α_ h k g, (isPastingIso_cohIso (.compAssoc h k f)).symm,
    (isPastingIso_cohIso (.compAssoc h k g)).symm, by simp⟩

/-- Whiskering twice on the right is whiskering by the composite. -/
theorem whiskerRight_comp (η : f ⟶ g) (h : b ⟶ c) (k : c ⟶ d) :
    IsConjugate p ((η ▷ h) ▷ k) (η ▷ (h ≫ k)) :=
  ⟨α_ f h k, α_ g h k, (isPastingIso_cohIso (.compAssoc f h k)).symm,
    (isPastingIso_cohIso (.compAssoc g h k)).symm, by simp⟩

/-- The two whiskerings commute. -/
theorem whisker_assoc (h : c ⟶ a) (η : f ⟶ g) (k : b ⟶ d) :
    IsConjugate p ((h ◁ η) ▷ k) (h ◁ (η ▷ k)) :=
  ⟨α_ h f k, α_ h g k, (isPastingIso_cohIso (.compAssoc h f k)).symm,
    (isPastingIso_cohIso (.compAssoc h g k)).symm, by simp⟩

/-- Whiskering by pasted-isomorphic 1-morphisms gives conjugates. -/
theorem congr_whiskerLeft {h h' : c ⟶ a} {i : h ≅ h'} (hi : IsPastingIso p i) (η : f ⟶ g) :
    IsConjugate p (h ◁ η) (h' ◁ η) :=
  ⟨whiskerRightIso i f, whiskerRightIso i g, hi.whiskerRight f, hi.whiskerRight g,
    whisker_exchange i.hom η⟩

/-- Whiskering by pasted-isomorphic 1-morphisms gives conjugates. -/
theorem congr_whiskerRight (η : f ⟶ g) {h h' : b ⟶ c} {i : h ≅ h'} (hi : IsPastingIso p i) :
    IsConjugate p (η ▷ h) (η ▷ h') :=
  ⟨whiskerLeftIso f i, whiskerLeftIso g i, hi.whiskerLeft f, hi.whiskerLeft g,
    (whisker_exchange η i.hom).symm⟩

/-- A 2-morphism followed by an equivalence and its inverse. -/
theorem of_cancel (η : f ⟶ g) {h : b ⟶ c} {h' : c ⟶ b} {i : 𝟙 b ≅ h ≫ h'}
    (hi : IsPastingIso p i) : IsConjugate p η ((η ▷ h) ▷ h') :=
  (whiskerRight_id η).symm.trans ((congr_whiskerRight η hi).trans (whiskerRight_comp η h h').symm)

/-- Tensoring a whiskering on the left with an identity. -/
theorem tensor_whiskerLeft (k : c ⟶ a) (η : f ⟶ g) (x : Free P) :
    IsConjugate p (tensorHom₂ (k ◁ η) (𝟙 (𝟙 x)))
      (tensorHom k (𝟙 x) ◁ tensorHom₂ η (𝟙 (𝟙 x))) := by
  refine trans (η' := tensorHom₂ (k ◁ η) (𝟙 (𝟙 x ≫ 𝟙 x)))
    ((refl (k ◁ η)).tensor ⟨(λ_ (𝟙 x)).symm, (λ_ (𝟙 x)).symm,
      (isPastingIso_cohIso (.idComp _)).symm, (isPastingIso_cohIso (.idComp _)).symm, by simp⟩) ?_
  refine symm ⟨tensorComp k (𝟙 x) f (𝟙 x), tensorComp k (𝟙 x) g (𝟙 x),
    (isPastingIso_cohIso (.tensorComp k (𝟙 x) f (𝟙 x))),
    (isPastingIso_cohIso (.tensorComp k (𝟙 x) g (𝟙 x))), ?_⟩
  have h := HomFunctor.tensorComp_natural (𝟙 k) (𝟙 (𝟙 x)) η (𝟙 (𝟙 x))
  simpa [HomFunctor.tensorHom₂_id] using h

/-- Tensoring a whiskering on the right with an identity. -/
theorem tensor_whiskerRight (η : f ⟶ g) (k : b ⟶ c) (x : Free P) :
    IsConjugate p (tensorHom₂ (η ▷ k) (𝟙 (𝟙 x)))
      (tensorHom₂ η (𝟙 (𝟙 x)) ▷ tensorHom k (𝟙 x)) := by
  refine trans (η' := tensorHom₂ (η ▷ k) (𝟙 (𝟙 x ≫ 𝟙 x)))
    ((refl (η ▷ k)).tensor ⟨(λ_ (𝟙 x)).symm, (λ_ (𝟙 x)).symm,
      (isPastingIso_cohIso (.idComp _)).symm, (isPastingIso_cohIso (.idComp _)).symm, by simp⟩) ?_
  refine symm ⟨tensorComp f (𝟙 x) k (𝟙 x), tensorComp g (𝟙 x) k (𝟙 x),
    (isPastingIso_cohIso (.tensorComp f (𝟙 x) k (𝟙 x))),
    (isPastingIso_cohIso (.tensorComp g (𝟙 x) k (𝟙 x))), ?_⟩
  have h := HomFunctor.tensorComp_natural η (𝟙 (𝟙 x)) (𝟙 k) (𝟙 (𝟙 x))
  simpa [HomFunctor.tensorHom₂_id] using h

/-- Tensoring a whiskering on the left with an identity in front. -/
theorem id_tensor_whiskerLeft (x : Free P) (k : c ⟶ a) (η : f ⟶ g) :
    IsConjugate p (tensorHom₂ (𝟙 (𝟙 x)) (k ◁ η))
      (tensorHom (𝟙 x) k ◁ tensorHom₂ (𝟙 (𝟙 x)) η) := by
  refine trans (η' := tensorHom₂ (𝟙 (𝟙 x ≫ 𝟙 x)) (k ◁ η))
    (IsConjugate.tensor ⟨(λ_ (𝟙 x)).symm, (λ_ (𝟙 x)).symm,
      (isPastingIso_cohIso (.idComp _)).symm, (isPastingIso_cohIso (.idComp _)).symm, by simp⟩
      (refl (k ◁ η))) ?_
  refine symm ⟨tensorComp (𝟙 x) k (𝟙 x) f, tensorComp (𝟙 x) k (𝟙 x) g,
    (isPastingIso_cohIso (.tensorComp (𝟙 x) k (𝟙 x) f)),
    (isPastingIso_cohIso (.tensorComp (𝟙 x) k (𝟙 x) g)), ?_⟩
  have h := HomFunctor.tensorComp_natural (𝟙 (𝟙 x)) (𝟙 k) (𝟙 (𝟙 x)) η
  simpa [HomFunctor.tensorHom₂_id] using h

/-- A 2-morphism beside a 1-morphism, with the 1-morphism after. -/
theorem tensor_id (η : f ⟶ g) (k : c ⟶ d) :
    IsConjugate p (tensorHom₂ η (𝟙 k)) (tensorHom₂ η (𝟙 (𝟙 c)) ▷ tensorHom (𝟙 b) k) := by
  refine trans (η' := tensorHom₂ (η ▷ 𝟙 b) (𝟙 (𝟙 c ≫ k)))
    ((whiskerRight_id η).symm.tensor ⟨(λ_ k).symm, (λ_ k).symm,
      (isPastingIso_cohIso (.idComp _)).symm, (isPastingIso_cohIso (.idComp _)).symm, by simp⟩) ?_
  refine symm ⟨tensorComp f (𝟙 c) (𝟙 b) k, tensorComp g (𝟙 c) (𝟙 b) k,
    (isPastingIso_cohIso (.tensorComp f (𝟙 c) (𝟙 b) k)),
    (isPastingIso_cohIso (.tensorComp g (𝟙 c) (𝟙 b) k)), ?_⟩
  have h := HomFunctor.tensorComp_natural η (𝟙 (𝟙 c)) (𝟙 (𝟙 b)) (𝟙 k)
  simpa [HomFunctor.tensorHom₂_id] using h

/-- A 2-morphism beside a 1-morphism, with the 1-morphism before. -/
theorem tensor_id' (η : f ⟶ g) (k : c ⟶ d) :
    IsConjugate p (tensorHom₂ η (𝟙 k)) (tensorHom (𝟙 a) k ◁ tensorHom₂ η (𝟙 (𝟙 d))) := by
  refine trans (η' := tensorHom₂ (𝟙 a ◁ η) (𝟙 (k ≫ 𝟙 d)))
    ((id_whiskerLeft η).symm.tensor ⟨(ρ_ k).symm, (ρ_ k).symm,
      (isPastingIso_cohIso (.compId _)).symm, (isPastingIso_cohIso (.compId _)).symm, by simp⟩) ?_
  refine symm ⟨tensorComp (𝟙 a) k f (𝟙 d), tensorComp (𝟙 a) k g (𝟙 d),
    (isPastingIso_cohIso (.tensorComp (𝟙 a) k f (𝟙 d))),
    (isPastingIso_cohIso (.tensorComp (𝟙 a) k g (𝟙 d))), ?_⟩
  have h := HomFunctor.tensorComp_natural (𝟙 (𝟙 a)) (𝟙 k) η (𝟙 (𝟙 d))
  simpa [HomFunctor.tensorHom₂_id] using h

/-- A 2-morphism slides past a 1-morphism of another factor. -/
theorem tensor_id_slide (η : f ⟶ g) (k : c ⟶ d) :
    IsConjugate p (tensorHom (𝟙 a) k ◁ tensorHom₂ η (𝟙 (𝟙 d)))
      (tensorHom₂ η (𝟙 (𝟙 c)) ▷ tensorHom (𝟙 b) k) :=
  (tensor_id' η k).symm.trans (tensor_id η k)

/-- Tensoring twice with identities is tensoring with their product, between associators. -/
theorem tensor_id_id (η : f ⟶ g) (x y : Free P) :
    IsConjugate p (tensorHom₂ (tensorHom₂ η (𝟙 (𝟙 x))) (𝟙 (𝟙 y)))
      (((associator a x y).hom ◁ tensorHom₂ η (𝟙 (𝟙 (tensorObj x y)))) ▷
        (associator b x y).inv) := by
  refine (of_cancel _ (isPastingIso_cohIso (.assocUnit b.word x.word y.word))).trans
    (IsConjugate.whiskerRight ?_ _)
  refine trans (η' := (associator a x y).hom ◁ tensorHom₂ η (tensorHom₂ (𝟙 (𝟙 x)) (𝟙 (𝟙 y))))
    ⟨_, _, (isPastingIso_cohIso (.assocNat f (𝟙 x) (𝟙 y))).symm,
      (isPastingIso_cohIso (.assocNat g (𝟙 x) (𝟙 y))).symm,
      SymmetricMonoidalBicategory.isTransformation.associatorNat_natural η (𝟙 (𝟙 x)) (𝟙 (𝟙 y))⟩ ?_
  exact ((refl η).tensor ⟨tensorId x y, tensorId x y,
    (isPastingIso_cohIso (.tensorId x.word y.word)).symm,
    (isPastingIso_cohIso (.tensorId x.word y.word)).symm,
    by simp [HomFunctor.tensorHom₂_id]⟩).whiskerLeft _

/-- A 2-morphism of the second factor is one of the first between braidings. -/
theorem id_tensor (k : c ⟶ d) (η : f ⟶ g) :
    IsConjugate p (tensorHom₂ (𝟙 k) η)
      ((braiding c a ◁ tensorHom₂ η (𝟙 k)) ▷ braiding b d) :=
  (of_cancel _ (isPastingIso_cohIso (.syllepsis d.word b.word))).trans
    (IsConjugate.whiskerRight ⟨_, _, (isPastingIso_cohIso (.braidingNat k f)).symm,
      (isPastingIso_cohIso (.braidingNat k g)).symm,
      SymmetricMonoidalBicategory.isTransformation.braidingNat_natural (𝟙 k) η⟩ _)

/-- A 2-morphism is its tensor product with the unit between unitors. -/
theorem rightUnitor_whiskerRight (η : f ⟶ g) :
    IsConjugate p (η ▷ (rightUnitor b).hom)
      ((rightUnitor a).hom ◁ tensorHom₂ η (𝟙 (𝟙 unit))) :=
  ⟨_, _, (isPastingIso_cohIso (.rightUnitorNat f)).symm,
    (isPastingIso_cohIso (.rightUnitorNat g)).symm,
    SymmetricMonoidalBicategory.isTransformation.rightUnitorNat_natural η⟩

end IsConjugate

end Canon.SymmetricMonoidalPresentation.Free
