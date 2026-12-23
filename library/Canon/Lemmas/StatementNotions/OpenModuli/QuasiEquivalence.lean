/-
Quasi-isomorphic dg symmetric monoidal categories have homotopy equivalent field theories.
-/
import Canon.ChainFactorization.HomotopyEquivalence
import Canon.Lemmas.ChainFactorization.DerivedExtension.BarFlat

/-!
# Field theories on quasi-isomorphic categories

Let `f : A ⟶ B` be a monoidal dg functor with invertible comparison maps that is onto on objects and
a quasi-isomorphism on complexes of morphisms, over a field of characteristic zero. Then restriction
along `f` and the derived push-forward are inverse to each other up to natural quasi-isomorphisms on
field theories. This is Theorem 4.4.3 of Costello's paper, for h-split modules.

## Main results

* `StatementNotions.OpenModuli.quasiIso_inducedEta`: the unit of the push-forward of a flat module is
  a quasi-isomorphism.
* `StatementNotions.OpenModuli.areHomotopyInverse_restrictTheory`: the theorem.
-/

universe u

noncomputable section

namespace StatementNotions.OpenModuli

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory ChainFactorization
  ChainFactorization.DerivedExtension

section Unit

variable {R : Type u} [CommRing R] {A : Type u} [Category.{u} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] {B : Type u} [Category.{u} B]
  [Preadditive B] [Linear R B] [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B]

/-- The functor `f` is a quasi-isomorphism on complexes of morphisms. -/
def IsQuasiFullyFaithful (f : DGSymmetricMonoidalFunctor R A B) : Prop :=
  ∀ a a' : A, IsHomologyIso (ChainDGCategory.d a a') (ChainDGCategory.d (f.obj a) (f.obj a'))
    (mapLinear f a a')

variable {f : DGSymmetricMonoidalFunctor R A B} (s : Splitting f)

variable (f) in
/-- The action of `f` on the morphisms to `a`. -/
def homTransformation (a : A) :
    ContravariantFunctor.Hom (homFunctor (DGSymmetricMonoidalFunctor.id R A) a)
      (homFunctor f (f.obj a)) where
  app a' := mapLinear f a' a
  app_mem h := f.map_mem h
  d_app x := f.map_d x
  app_act φ x := f.map_comp φ x

/-- For a functor that is a quasi-isomorphism on complexes of morphisms the unit of the push-forward
of a flat module is a quasi-isomorphism. -/
theorem quasiIso_inducedEta (hf : IsQuasiFullyFaithful f) {P : LeftModule.{u, u, u, u} R A}
    (hP : IsFlat P) : quasiIso (inducedEta s P) := fun a => by
  let i := DGSymmetricMonoidalFunctor.id R A
  let κ : P.obj a →ₗ[R] coendModule (homFunctor i a) P := coendClass (homFunctor i a) P a (𝟙 a)
  have hT : ∀ {C : Type u} [Category.{u} C] [Preadditive C] [Linear R C] [ChainDGCategory R C]
      [DGSymmetricMonoidalCategory R C] (h : DGSymmetricMonoidalFunctor R A C) (c : C),
      IsHomologyIso (coendD (homFunctor h c) P) (inducedComplex h (RelMorphisms.top R A) P c).d
        (coendToInduced h P c) := fun h c =>
    IsHomologyIso.of_bijective (LinearMap.ext (coendToInduced_coendD (f := h) P c))
      (bijective_coendToInduced (f := h) P c)
  have hκ : IsHomologyIso (P.d a) (coendD (homFunctor i a) P) κ := by
    refine IsHomologyIso.of_comp_left (LinearMap.ext fun x => ?_) (hT i a) ?_
    · show coendClass (homFunctor i a) P a (𝟙 a) (P.d a x) =
        coendD (homFunctor i a) P (coendClass (homFunctor i a) P a (𝟙 a) x)
      rw [coendD_coendClass (homFunctor i a) P (id_mem a),
        show (homFunctor i a).d a (𝟙 a) = 0 from ((closedDegZero A).id_mem a).2]
      simp
    · rw [show coendToInduced i P a ∘ₗ κ = inducedUnit (f := i) (RelMorphisms.top R A) P a from
        LinearMap.ext fun x => coendToInduced_class (f := i) P a a (𝟙 a) x]
      exact DerivedExtension.quasiIso_inducedEta (idSplitting R A) P
        (fun _ _ => Function.bijective_id) a
  have h := (hκ.comp (hP _ _ (homTransformation f a) fun a' => hf a' a)).comp (hT f (f.obj a))
  rwa [show coendToInduced f P (f.obj a) ∘ₗ coendMap P (homTransformation f a) ∘ₗ κ =
      inducedUnit (f := f) (RelMorphisms.top R A) P a from LinearMap.ext fun x =>
    (congrArg (coendToInduced f P (f.obj a))
        (coendMap_coendClass (homTransformation f a) a (𝟙 a) x)).trans
      ((coendToInduced_class P (f.obj a) a (f.map (𝟙 a)) x).trans
        (congrArg (fun g => inducedClass f (RelMorphisms.top R A) P (f.obj a) a g x)
          (f.map_id a)))] at h

include s in
/-- A functor with invertible comparison maps is h-split. -/
theorem isHSplit_of_splitting : f.IsHSplit := fun a a' => by
  let i : (⟨tensorObj (f.obj a) (f.obj a')⟩ : ZeroCycleCategory B) ≅ ⟨f.obj (tensorObj a a')⟩ :=
    { hom := ⟨f.μ a a', f.μ_mem a a'⟩
      inv := ⟨s.ν a a', s.ν_mem a a'⟩
      hom_inv_id := WideSubcategory.hom_ext _ (s.μ_ν a a')
      inv_hom_id := WideSubcategory.hom_ext _ (s.ν_μ a a') }
  exact ((CategoryTheory.Quotient.functor (zeroBoundaryRel B)).mapIso i).isIso_hom

end Unit

section Theory

variable {R : Type u} [Field R] {A : Type u} [Category.{u} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] {B : Type u} [Category.{u} B]
  [Preadditive B] [Linear R B] [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B]
  {f : DGSymmetricMonoidalFunctor R A B} (s : Splitting f)

include s in
/-- A module on the target of a functor onto the objects is h-split when its restriction is. -/
theorem isHSplit_of_restrict (hobj : Function.Surjective f.obj) {E : LeftModule.{u, u, u, u} R B}
    (h : IsHSplit ((restrict f).obj E)) : IsHSplit E := fun b b' => by
  obtain ⟨a, rfl⟩ := hobj b
  obtain ⟨a', rfl⟩ := hobj b'
  exact IsHomologyIso.of_comp_left (μ_comp_tensorD E (f.obj a) (f.obj a'))
    (isHomologyIso_act E (f.μ_mem a a') (isHSplit_of_splitting s a a')) (h a a')

/-- The push-forward of a flat h-split module along a functor that is onto on objects and a
quasi-isomorphism on complexes of morphisms is h-split. -/
theorem isHSplit_inducedModule (hobj : Function.Surjective f.obj) (hf : IsQuasiFullyFaithful f)
    (P : LeftModule.{u, u, u, u} R A) (hP : IsFlat P) (h : IsHSplit P) :
    IsHSplit (inducedModule s (RelMorphisms.top R A) P) :=
  isHSplit_of_restrict s hobj (isHSplit_of_quasiIso' (quasiIso_inducedEta s hf hP) h)

variable (Q : FlatResolution R A)

/-- The counit of the derived push-forward at a module. -/
def counit (E : LeftModule.{u, u, u, u} R B) :
    inducedModule s (RelMorphisms.top R A) (Q.functor.obj ((restrict f).obj E)) ⟶ E :=
  ((isPushforward_inducedModule s (Q.functor.obj ((restrict f).obj E)) E).2
    (Q.ε.app ((restrict f).obj E))).choose

theorem inducedEta_counit (E : LeftModule.{u, u, u, u} R B) :
    inducedEta s _ ≫ (restrict f).map (counit s Q E) = Q.ε.app ((restrict f).obj E) :=
  ((isPushforward_inducedModule s (Q.functor.obj ((restrict f).obj E)) E).2
    (Q.ε.app ((restrict f).obj E))).choose_spec

/-- The counit is natural. -/
theorem counit_naturality {E E' : LeftModule.{u, u, u, u} R B} (φ : E ⟶ E') :
    pushforwardMap s (Q.functor.map ((restrict f).map φ)) ≫ counit s Q E' = counit s Q E ≫ φ :=
  (isPushforward_inducedModule s (Q.functor.obj ((restrict f).obj E)) E').1 (by
    show inducedEta s _ ≫ (restrict f).map _ = inducedEta s _ ≫ (restrict f).map _
    rw [comp_restrict_map_comp, comp_restrict_map_comp, inducedEta_pushforwardMap, Category.assoc,
      inducedEta_counit, inducedEta_counit]
    exact Q.ε.naturality ((restrict f).map φ))

/-- The counit is a quasi-isomorphism. -/
theorem quasiIso_counit (hobj : Function.Surjective f.obj) (hf : IsQuasiFullyFaithful f)
    (E : LeftModule.{u, u, u, u} R B) : quasiIso (counit s Q E) := fun b => by
  obtain ⟨a, rfl⟩ := hobj b
  refine IsHomologyIso.of_comp_right (LinearMap.ext fun z => (counit s Q E).d_app z)
    (quasiIso_inducedEta s hf (Q.isFlat _) a) ?_
  have h := Q.quasiIso_ε ((restrict f).obj E) a
  rwa [← inducedEta_counit s Q E] at h

/-- **Field theories on quasi-isomorphic categories.** Restriction along a monoidal dg functor that
is onto on objects and a quasi-isomorphism on complexes of morphisms, with invertible comparison
maps, is inverse to the derived push-forward up to natural quasi-isomorphisms. -/
theorem areHomotopyInverse_restrictTheory (hobj : Function.Surjective f.obj)
    (hf : IsQuasiFullyFaithful f) :
    AreHomotopyInverse (theoryQuasiIso.{u, u, u, u} R A) (theoryQuasiIso.{u, u, u, u} R B)
      (theoryResolution Q ⋙ theoryPushforward s (isHSplit_inducedModule s hobj hf))
      (restrictTheory f (isHSplit_of_splitting s)) := by
  have hG : (theoryResolution Q ⋙ theoryPushforward s
      (isHSplit_inducedModule s hobj hf)).IsHomotopical (theoryQuasiIso R A) (theoryQuasiIso R B) :=
    fun M N φ hφ => quasiIso_pushforwardMap s (Q.isFlat _) (Q.isFlat _) (Q.quasiIso_map hφ)
  have hR : (restrictTheory f (isHSplit_of_splitting s)).IsHomotopical (theoryQuasiIso R B)
      (theoryQuasiIso R A) := fun _ _ _ hφ => quasiIso_restrict_map f hφ
  refine ⟨hG, hR, ?_, ?_⟩
  · refine Relation.EqvGen.rel _ _ ⟨fun _ _ φ hφ => hG _ (hR φ hφ), fun _ _ _ h => h,
      { app := fun E => ObjectProperty.homMk (counit s Q E.obj)
        naturality := fun E E' φ => ObjectProperty.hom_ext _ (counit_naturality s Q φ.hom) },
      fun E => quasiIso_counit s Q hobj hf E.obj⟩
  · have hT : (theoryResolution Q ⋙ (flatTheories R A).ι).IsHomotopical (theoryQuasiIso R A)
        (theoryQuasiIso R A) := fun _ _ _ hφ => Q.quasiIso_map hφ
    refine Relation.EqvGen.trans _ (theoryResolution Q ⋙ (flatTheories R A).ι) _
      (.symm _ _ (.rel _ _ ⟨hT, fun _ _ φ hφ => hR _ (hG φ hφ),
        { app := fun X => ObjectProperty.homMk (inducedEta s (Q.functor.obj X.obj))
          naturality := fun X Y φ => ObjectProperty.hom_ext _
            (inducedEta_pushforwardMap s (Q.functor.map φ.hom)).symm },
        fun X => quasiIso_inducedEta s hf (Q.isFlat X.obj)⟩))
      (.rel _ _ ⟨hT, fun _ _ _ h => h, theoryResolutionHom Q, fun X => Q.quasiIso_ε X.obj⟩)

end Theory

end StatementNotions.OpenModuli
