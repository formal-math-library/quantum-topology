import Canon.HigherCat.EquivariantWeakEquivalence
import Canon.Lemmas.HigherCat.NerveEquivalence
import Canon.Lemmas.ShortProofs.WittVertices.PositiveContext

/-!
# The contexts on one object are a model of `BMF1C^ndeg(sVect)`

A weak equivalence out of a delooping on positive words is determined by its composite with the
words of one letter, so these deloopings form a left adjoint of taking endomorphisms of the unit.
Hence `omega` is a weak equivalence: the contexts on one object have the homotopy type of
`BMF1C^ndeg(sVect)`, in all degrees.

## Main results

* `ShortProofs.HigherFusion.WittVertices.bijective_compPositive`: the universal property of the
  delooping on positive words.
* `ShortProofs.HigherFusion.WittVertices.isRightAdjoint_endUnitFunctor`: taking endomorphisms of
  the unit has a left adjoint.
* `ShortProofs.HigherFusion.WittVertices.isEquivariantWeakEquivalence_omega`: `omega` is a weak
  equivalence.
-/

universe w u

open CategoryTheory Bicategory MonoidalCategory DouglasReutter HigherFusion TensorCat
  HigherFusion.LinearTwoCat

namespace ShortProofs.HigherFusion.WittVertices

variable {k : Type u} [Field k]

/-- Morphisms joined by a monoidal isomorphism with identifications as components and compatible
with the maps from `sVect` are equal. -/
theorem hom_eq_of_iso {A B : SVectNondegenerate k} {f g : A ⟶ B} (θ : f.functor ≅ g.functor)
    [NatTrans.IsMonoidal θ.hom] (h : ∀ a, f.functor.obj a = g.functor.obj a)
    (hθ : ∀ a, θ.hom.app a = eqToHom (h a))
    (hiso : ∀ e, f.iso.hom.app e = θ.hom.app (A.embedding.obj e) ≫ g.iso.hom.app e) : f = g := by
  have hF : f.functor = g.functor := CategoryTheory.Functor.ext h fun a b m => by
    have := θ.hom.naturality m
    rw [hθ, hθ] at this
    rw [← Category.assoc, ← comp_eqToHom_iff (h b)]
    exact this
  refine SVectNondegenerate.Hom.ext' hF ?_ (fun a b => ?_) fun e => ?_
  · have := NatTrans.IsMonoidal.unit (τ := θ.hom)
    rw [hθ] at this
    exact (comp_eqToHom_heq _ _).symm.trans (heq_of_eq this)
  · have := NatTrans.IsMonoidal.tensor (τ := θ.hom) a b
    rw [hθ, hθ, hθ] at this
    refine (comp_eqToHom_heq _ _).symm.trans ((heq_of_eq this).trans ?_)
    have key : ∀ {x y x' y' : B.carrier} (p : x = x') (q : y = y') {z : B.carrier}
        (m : x' ⊗ y' ⟶ z), HEq ((eqToHom p ⊗ₘ eqToHom q) ≫ m) m := by
      intro x y x' y' p q z m
      subst p; subst q
      simp
    exact key _ _ _
  · refine (heq_of_eq (hiso e)).trans ?_
    rw [hθ]
    exact eqToHom_comp_heq _ _

/-- Equal morphisms are joined by a monoidal isomorphism with identifications as components. -/
theorem exists_iso_of_eq {A B : SVectNondegenerate k} {f g : A ⟶ B} (h : f = g) :
    ∃ (θ : f.functor ≅ g.functor) (_ : NatTrans.IsMonoidal θ.hom),
      (∀ a, ∃ p, θ.hom.app a = eqToHom p) ∧
        ∀ e, f.iso.hom.app e = θ.hom.app (A.embedding.obj e) ≫ g.iso.hom.app e := by
  subst h
  exact ⟨Iso.refl _, NatTrans.IsMonoidal.id, fun _ => ⟨rfl, rfl⟩,
    fun _ => (Category.id_comp _).symm⟩

variable {A : SVectNondegenerate k} {X : WittContext.{u, u} k 0}

variable (A X) in
/-- Restriction of a weak equivalence out of the delooping on positive words to the words of one
letter. -/
noncomputable def compPositive (Φ : positiveContext A ⟶ X) : A ⟶ WittContext.endUnit X :=
  toPositiveUnit A ≫ WittContext.endUnitFunctor.map Φ

/-- The compatibility of a restriction. -/
theorem compPositive_iso (Φ : positiveContext A ⟶ X) (e : (SuperVec k).1) :
    (compPositive A X Φ).iso.hom.app e = (Φ.1.compat.iso 0).hom.app e :=
  (SVectNondegenerate.Hom.comp_iso (toPositiveUnit A) (WittContext.endUnitMap Φ) e).trans
    ((congrArg (· ≫ _) ((LinearGrayCat.Functor.endMap Φ.1.functor 0).map_id _)).trans
      (Category.id_comp _))

/-- The restriction of the extension of a morphism is that morphism. -/
theorem compPositive_positiveExtendHom (f : A ⟶ WittContext.endUnit X) :
    compPositive A X (positiveExtendHom f) = f :=
  @hom_eq_of_iso _ _ _ _ (compPositive A X (positiveExtendHom f)) f (singleExtendIso (intoUnit f))
    (singleExtendIso_isMonoidal (intoUnit f)) (singleExtend_obj (intoUnit f))
    (singleExtendIso_app (intoUnit f)) fun e => by
    refine (compPositive_iso (positiveExtendHom f) e).trans ?_
    change 𝟙 _ ≫ 𝟙 _ ≫ (𝟙 _ ≫ (singleExtendIso (intoUnit f)).hom.app (A.embedding.obj e)) ≫
      f.iso.hom.app e = _
    simp only [Category.id_comp]
    exact (Category.id_comp _).trans (Category.id_comp _)

/-- A weak equivalence out of the delooping on positive words is determined by its restriction. -/
theorem compPositive_injective : Function.Injective (compPositive A X) := by
  intro Φ Ψ h
  obtain ⟨θ, hm, happ, hiso⟩ := exists_iso_of_eq h
  have hend : LinearGrayCat.Functor.endMap Φ.1.functor 0 =
      LinearGrayCat.Functor.endMap Ψ.1.functor 0 := by
    let Φ' : positiveGray A.carrier k ⟶ X.1.toGrayCat := Φ.1.functor
    let Ψ' : positiveGray A.carrier k ⟶ X.1.toGrayCat := Ψ.1.functor
    let θ' : (single A.carrier ⋙ positiveToEndUnit k A.carrier 0) ⋙
          LinearGrayCat.Functor.endMap Φ' 0 ≅
        (single A.carrier ⋙ positiveToEndUnit k A.carrier 0) ⋙
          LinearGrayCat.Functor.endMap Ψ' 0 := θ
    have : NatTrans.IsMonoidal θ'.hom := hm
    let θ₀ : single A.carrier ⋙ onWords Φ' ≅ single A.carrier ⋙ onWords Ψ' :=
      (Functor.associator _ _ _).symm ≪≫ θ' ≪≫ Functor.associator _ _ _
    have : NatTrans.IsMonoidal θ₀.hom := by
      simp only [θ₀, Iso.trans_hom, Iso.symm_hom]
      infer_instance
    refine endMap_eq_of_single θ₀ fun a => ?_
    obtain ⟨p, hp⟩ := happ a
    exact ⟨p, (Category.id_comp _).trans ((Category.comp_id _).trans hp)⟩
  refine InducedWideCategory.Hom.ext
    (CentralCat.Hom.ext' (functor_eq_of_endMap_eq hend) fun i e => ?_)
  obtain rfl : i = 0 := Fin.eq_zero i
  have hi := hiso e
  rw [compPositive_iso, compPositive_iso] at hi
  obtain ⟨p, hp⟩ := happ (A.embedding.obj e)
  rw [hp] at hi
  exact (heq_of_eq hi).trans (eqToHom_comp_heq _ _)

/-- Weak equivalences out of the delooping on positive words are the compatible braided
equivalences to the endomorphisms of the unit. -/
theorem bijective_compPositive : Function.Bijective (compPositive A X) :=
  ⟨compPositive_injective, fun f => ⟨positiveExtendHom f, compPositive_positiveExtendHom f⟩⟩

variable (k) in
/-- Taking endomorphisms of the unit has a left adjoint, the delooping on positive words. -/
theorem isRightAdjoint_endUnitFunctor :
    (WittContext.endUnitFunctor (k := k)).IsRightAdjoint :=
  (Adjunction.adjunctionOfEquivLeft (G := WittContext.endUnitFunctor (k := k))
    (F_obj := positiveContext) (fun _ _ => Equiv.ofBijective _ bijective_compPositive)
    fun A X Y g h => by
      change toPositiveUnit A ≫ WittContext.endUnitFunctor.map (h ≫ g) =
        (toPositiveUnit A ≫ WittContext.endUnitFunctor.map h) ≫ WittContext.endUnitFunctor.map g
      rw [Functor.map_comp]
      exact (Category.assoc _ _ _).symm).isRightAdjoint

variable (k) in
/-- `omega` is a weak equivalence from the contexts on one object to `BMF1C^ndeg(sVect)`. -/
theorem isEquivariantWeakEquivalence_omega :
    HigherCat.IsEquivariantWeakEquivalence (omega k) :=
  haveI := isRightAdjoint_endUnitFunctor k
  HigherCat.isWeakEquivalence_nerveMap_of_rightAdjoint
    (Adjunction.ofIsRightAdjoint (WittContext.endUnitFunctor (k := k)))

end ShortProofs.HigherFusion.WittVertices
