import Canon.Lemmas.LanglandsSpectral.HK.Family.OperationFibre

/-!
# Points of functors to chains

Let a category be cofibred in groupoids over operations and algebras, and let the points of a space
over animated algebras be its chains of objects over the reduced quotients of `π₀`.  A functor to
this category from the points of a prestack with parameters gives points of the space with the same
parameters, at the dg points of the de Rham prestack.  Such functors come from one family of objects
by any choice of its images along the maps of operations.

## Main definitions and results

* `SatakeTheory.MainEquivalence.FamilyImages`: images of a family of objects, with the functor
  `FamilyImages.functor`.
* `SatakeTheory.MainEquivalence.chainPoints`: the points with parameters of a functor.
* `SatakeTheory.MainEquivalence.map_chainPoints`: they are natural.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral

noncomputable section

namespace SatakeTheory.MainEquivalence

section Images

variable {A B C D D' I I' : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Category* D'] [Category* I] [Category* I']

/-- The maps of a functor lie over those of its composite. -/
theorem isHomLift_of_comp_eq {p : C ⥤ B} {F : D ⥤ C} {G : D ⥤ B} (h : F ⋙ p = G) {x y : D}
    (φ : x ⟶ y) : p.IsHomLift (G.map φ) (F.map φ) := by
  subst h
  exact IsHomLift.map p (F.map φ)

/-- Composites lie over composites. -/
theorem isHomLift_comp {p : C ⥤ B} {R S T : B} {f : R ⟶ S} {g : S ⟶ T} {x y z : C} {φ : x ⟶ y}
    {ψ : y ⟶ z} (h : p.IsHomLift f φ) (h' : p.IsHomLift g ψ) : p.IsHomLift (f ≫ g) (φ ≫ ψ) :=
  inferInstance

/-- Images of objects of a family along maps out of their base object `ρ`. -/
structure FamilyImages (p : C ⥤ B × A) (q : D ⥤ A) (c : D ⥤ C) {ρ : B} {Γ : I ⥤ B}
    (t : (Functor.const I).obj ρ ⟶ Γ) where
  /-- The images. -/
  obj (i : I) (x : D) : C
  /-- The maps to the images. -/
  hom (i : I) (x : D) : c.obj x ⟶ obj i x
  isHomLift (i : I) (x : D) : p.IsHomLift (Prod.mkHom (t.app i) (𝟙 (q.obj x))) (hom i x)

namespace FamilyImages

variable {p : C ⥤ B × A} {q : D ⥤ A} {c : D ⥤ C} {ρ : B} {Γ : I ⥤ B}
  {t : (Functor.const I).obj ρ ⟶ Γ} (E : FamilyImages p q c t)
  (hp : ∀ {a b : C} (φ : a ⟶ b), p.IsStronglyCocartesian (p.map φ) φ)
  (hc : c ⋙ p = Functor.prod' ((Functor.const _).obj ρ) q)

include hp hc in
theorem existsUnique_map {z z' : I × D} (φ : z ⟶ z') :
    ∃! χ : E.obj z.1 z.2 ⟶ E.obj z'.1 z'.2, p.IsHomLift ((Γ.prod q).map φ) χ ∧
      E.hom z.1 z.2 ≫ χ = c.map φ.2 ≫ E.hom z'.1 z'.2 := by
  have h₁ := E.isHomLift z.1 z.2
  have := E.isHomLift z'.1 z'.2
  have := isHomLift_of_comp_eq hc φ.2
  have : p.IsStronglyCocartesian (Prod.mkHom (t.app z.1) (𝟙 (q.obj z.2))) (E.hom z.1 z.2) := by
    have key : ∀ {R S : B × A} (f : R ⟶ S) {a b : C} (φ : a ⟶ b) [p.IsHomLift f φ],
        p.IsStronglyCocartesian f φ := by
      intro R S f a b φ _
      subst_hom_lift p f φ
      exact hp φ
    exact key _ _
  refine Functor.IsStronglyCocartesian.universal_property p
    (Prod.mkHom (t.app z.1) (𝟙 (q.obj z.2))) (E.hom z.1 z.2) ((Γ.prod q).map φ)
    ((Functor.prod' ((Functor.const _).obj ρ) q).map φ.2 ≫
      Prod.mkHom (t.app z'.1) (𝟙 (q.obj z'.2))) (Prod.ext ?_ ?_) _
  · exact (t.naturality φ.1)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- **The images are functorial** in the map and in the object. -/
def functor : I × D ⥤ C where
  obj z := E.obj z.1 z.2
  map φ := (E.existsUnique_map hp hc φ).choose
  map_id z := by
    have := E.isHomLift z.1 z.2
    have h := IsHomLift.codomain_eq p (Prod.mkHom (t.app z.1) (𝟙 (q.obj z.2))) (E.hom z.1 z.2)
    refine ((E.existsUnique_map hp hc (𝟙 z)).choose_spec.2 (𝟙 _) ⟨?_, ?_⟩).symm
    · rw [CategoryTheory.Functor.map_id]
      exact IsHomLift.id h
    · exact (Category.comp_id _).trans ((congrArg (· ≫ _) (c.map_id z.2)).trans
        (Category.id_comp _)).symm
  map_comp f g := by
    have h₁ := (E.existsUnique_map hp hc f).choose_spec.1
    have h₂ := (E.existsUnique_map hp hc g).choose_spec.1
    have := h₁.1
    have := h₂.1
    refine ((E.existsUnique_map hp hc (f ≫ g)).choose_spec.2 _ ⟨?_, ?_⟩).symm
    · rw [CategoryTheory.Functor.map_comp]
      infer_instance
    · rw [reassoc_of% h₁.2, h₂.2, ← Category.assoc]
      exact congrArg (· ≫ _) (c.map_comp f.2 g.2).symm

/-- They lie over the base. -/
theorem functor_comp : E.functor hp hc ⋙ p = Γ.prod q := by
  have h (i : I) (x : D) : p.obj (E.obj i x) = (Γ.obj i, q.obj x) :=
    have := E.isHomLift i x
    IsHomLift.codomain_eq p (Prod.mkHom (t.app i) (𝟙 (q.obj x))) (E.hom i x)
  refine CategoryTheory.Functor.ext (fun z => h z.1 z.2) fun z z' φ => ?_
  have key : ∀ {R S : B × A} {f : R ⟶ S} {a b : C} {χ : a ⟶ b} (_ : p.IsHomLift f χ)
      (ha : p.obj a = R) (hb : p.obj b = S), p.map χ = eqToHom ha ≫ f ≫ eqToHom hb.symm :=
    fun _ _ _ => IsHomLift.fac' p _ _
  exact key (E.existsUnique_map hp hc φ).choose_spec.1.1 (h z.1 z.2) (h z'.1 z'.2)

/-- The maps to the images are natural. -/
@[reassoc]
theorem hom_functor_map {z z' : I × D} (φ : z ⟶ z') :
    E.hom z.1 z.2 ≫ (E.functor hp hc).map φ = c.map φ.2 ≫ E.hom z'.1 z'.2 :=
  (E.existsUnique_map hp hc φ).choose_spec.1.2

/-- A functor over the base with the same objects, to which the maps are natural, is that of the
images. -/
theorem functor_eq {F : I × D ⥤ C} (hF : F ⋙ p = Γ.prod q)
    (ho : ∀ z, F.obj z = E.obj z.1 z.2)
    (hh : ∀ {z z'} (φ : z ⟶ z'), E.hom z.1 z.2 ≫ eqToHom (ho z).symm ≫ F.map φ =
      c.map φ.2 ≫ E.hom z'.1 z'.2 ≫ eqToHom (ho z').symm) : F = E.functor hp hc := by
  refine CategoryTheory.Functor.ext ho fun z z' φ => ?_
  have := isHomLift_of_comp_eq hF φ
  have e := (E.existsUnique_map hp hc φ).choose_spec.2
    (eqToHom (ho z).symm ≫ F.map φ ≫ eqToHom (ho z')) ⟨inferInstance, by
      rw [reassoc_of% hh φ, eqToHom_trans, eqToHom_refl, Category.comp_id]⟩
  refine Eq.trans ?_ (congrArg (fun m => eqToHom (ho z) ≫ m ≫ eqToHom (ho z').symm) e)
  simp

end FamilyImages

end Images

section Points

variable {k : Type u} [CommRing k] {P P' : ClassicalPrestack k} {I I' : Type (u + 1)}
  [Category.{0} I] [Category.{0} I'] {C : Type (u + 1)} [Category.{u} C]

variable (I) (P) in
/-- Chains of parameters and of points as chains of pairs. -/
def parameterProd : nerve I ⊗ P.points ⟶ (nerve (I × P.obj) : SSet.{u + 1}) where
  app d := ↾fun z => Functor.prod' (z.1 : ComposableArrows I d.unop.len)
    (z.2 : ComposableArrows P.obj d.unop.len)

/-- The points of a prestack under dg points of its de Rham prestack. -/
abbrev dgChain (P : ClassicalPrestack k) :
    (Prestack.dgPoints P.deRham : SSet.{u + 1}) ⟶ P.points :=
  (Prestack.dgPoints P.deRham).ι ≫ fst _ _ ≫ ClassicalPrestack.deRhamPoints P

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {p : C ⥤ Operation π × CommAlgCat.{u} k}
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  {Γ : I ⥤ Operation π} {Φ : I × P.obj ⥤ C} (hΦ : Φ ⋙ p = Γ.prod P.p)

variable (Φ) in
/-- The chains of objects of a functor with parameters. -/
abbrev parameterChains :
    nerve I ⊗ (Prestack.dgPoints P.deRham : SSet.{u + 1}) ⟶ nerve C :=
  _ ◁ dgChain P ≫ parameterProd P I ≫ nerveMap Φ

variable (P) in
theorem dgPoints_condition : (Prestack.dgPoints P.deRham).ι ≫ fst _ _ ≫ P.deRham.proj =
    Prestack.dgPoints.algebra _ ≫ toAnimated k :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.2

include hΦ in
theorem parameterChains_base : parameterChains Φ ≫
      lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
        (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)) =
    lift (fst _ _ ≫ nerveMap Γ)
        (snd _ _ ≫ (Prestack.dgPoints P.deRham).ι ≫ fst _ _ ≫ P.deRham.proj) ≫
      nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k := by
  have h : parameterProd P I ≫ nerveMap Φ ≫ nerveMap (p ⋙ CategoryTheory.Prod.snd _ _) =
      snd _ _ ≫ P.pointsProjection :=
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z =>
      congrArg (fun F => Functor.prod' z.1 z.2 ⋙ F ⋙ CategoryTheory.Prod.snd _ _) hΦ
  have h' : parameterProd P I ≫ nerveMap Φ ≫ smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _) =
      fst _ _ ≫ nerveMap Γ :=
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z =>
      congrArg (fun F => Functor.prod' z.1 z.2 ⋙ F ⋙ CategoryTheory.Prod.fst _ _) hΦ
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp only [Category.assoc, lift_fst, h', whiskerLeft_fst_assoc, whiskerLeft_fst]
  · simp only [Category.assoc, lift_snd, h, whiskerLeft_snd_assoc, whiskerLeft_snd,
      lift_snd_assoc]
    exact congrArg (fun f => snd _ _ ≫ (Prestack.dgPoints P.deRham).ι ≫ fst _ _ ≫ f)
      (isPullback_fibreProduct P.pointsProjection (animatedAlgebras.reducedPiZero k)).w

/-- **The points with parameters of a functor to chains.** -/
def chainPoints : nerve I ⊗ (Prestack.dgPoints P.deRham : SSet.{u + 1}) ⟶
    pullback a (toAnimated k) :=
  pullback.lift (hc.lift (parameterChains Φ) _ (parameterChains_base hΦ))
    (snd _ _ ≫ Prestack.dgPoints.algebra _) (by
      have h := congrArg (· ≫ snd _ _) (hc.lift_snd _ _ (parameterChains_base hΦ))
      simp only [Category.assoc, lift_snd] at h
      exact h.trans ((congrArg (_ ≫ ·) (dgPoints_condition P)).trans (Category.assoc _ _ _).symm))

/-- They lie over the operations. -/
theorem chainPoints_operation :
    chainPoints hc hΦ ≫ pullback.fst _ _ ≫ ω = fst _ _ ≫ nerveMap Γ := by
  have h := congrArg (· ≫ fst _ _) (hc.lift_snd _ _ (parameterChains_base hΦ))
  simp only [Category.assoc, lift_fst] at h
  exact (pullback.lift_fst_assoc _ _ _ _).trans h

/-- They lie over the algebras. -/
theorem chainPoints_algebra :
    chainPoints hc hΦ ≫ pullback.snd _ _ = snd _ _ ≫ Prestack.dgPoints.algebra _ :=
  pullback.lift_snd _ _ _

theorem chainPoints_toAlgebras : chainPoints hc hΦ ≫ pullback.fst _ _ ≫ a =
    snd _ _ ≫ (Prestack.dgPoints P.deRham).ι ≫ fst _ _ ≫ P.deRham.proj := by
  have h := congrArg (· ≫ snd _ _) (hc.lift_snd _ _ (parameterChains_base hΦ))
  simp only [Category.assoc, lift_snd] at h
  exact (pullback.lift_fst_assoc _ _ _ _).trans h

/-- Their chains of objects. -/
theorem chainPoints_chains : chainPoints hc hΦ ≫ pullback.fst _ _ ≫ c = parameterChains Φ :=
  (pullback.lift_fst_assoc _ _ _ _).trans (hc.lift_fst _ _ _)

/-- **They are natural** in the parameters and in the prestack. -/
theorem map_chainPoints (T : I' ⥤ I) (s : P'.toBasedCategory ⥤ᵇ P.toBasedCategory)
    {Γ' : I' ⥤ Operation π} {Φ' : I' × P'.obj ⥤ C} (hΦ' : Φ' ⋙ p = Γ'.prod P'.p)
    (hΓ : T ⋙ Γ = Γ') (h : T.prod s.toFunctor ⋙ Φ = Φ') :
    (nerveMap T ⊗ₘ Prestack.dgPointsMap (ClassicalPrestack.deRhamMap s)) ≫ chainPoints hc hΦ =
      chainPoints hc hΦ' := by
  subst hΓ h
  refine pullback.hom_ext (hc.hom_ext ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)) ?_
  · simp only [Category.assoc, chainPoints_chains]
    rfl
  · simp only [Category.assoc, chainPoints_operation, lift_fst]
    rfl
  · simp only [Category.assoc, lift_snd, chainPoints_toAlgebras]
    rfl
  · simp only [Category.assoc, chainPoints_algebra]
    rfl

end Points

end SatakeTheory.MainEquivalence

end
