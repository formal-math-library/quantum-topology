import Canon.Lemmas.MainEquivalence.Families.Proofs.ChainReadings
import Canon.Lemmas.MainEquivalence.Families.Proofs.ModuleComponents

/-!
# Readings at isomorphic chains

Isomorphic functors of chains over the operations between some tuples have isomorphic readings: they
are one functor of chains on two copies of the tuples, and the map from one copy to the other is
read as the isomorphism.  So it is natural in the tuples and in the points.

## Main definitions and results

* `CategoryTheory.onCopies`: two isomorphic functors as one functor on two copies.
* `SatakeTheory.MainEquivalence.chainReadingsIso`: isomorphic chains have isomorphic readings.
* `SatakeTheory.MainEquivalence.chainReadingsIso_moveBase`: these isomorphisms are natural.
-/

universe w u

noncomputable section

namespace CategoryTheory

variable {A A' C D : Type*} [Category* A] [Category* A'] [Category* C] [Category* D] {T₀ T₁ : A ⥤ C}
  (θ : T₀ ≅ T₁)

/-- Two isomorphic functors as one functor on two copies. -/
def onCopies : A × Codiscrete Bool ⥤ C :=
  (Prod.fst A (Codiscrete Bool) ⋙ T₀).copyObj
    (fun x => bif x.2.as then T₁.obj x.1 else T₀.obj x.1)
    fun
      | (a, ⟨true⟩) => θ.app a
      | (a, ⟨false⟩) => Iso.refl (T₀.obj a)

/-- The first copy. -/
theorem sectL_false_comp_onCopies : Prod.sectL A (⟨false⟩ : Codiscrete Bool) ⋙ onCopies θ = T₀ :=
  Functor.hext (fun _ => rfl) fun _ _ _ =>
    heq_of_eq ((Category.id_comp _).trans (Category.comp_id _))

/-- The second copy. -/
theorem sectL_true_comp_onCopies : Prod.sectL A (⟨true⟩ : Codiscrete Bool) ⋙ onCopies θ = T₁ :=
  Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq (NatIso.naturality_1 θ f)

/-- Copies of composites. -/
theorem prod_comp_onCopies (T : A' ⥤ A) {T₀' T₁' : A' ⥤ C} (θ' : T₀' ≅ T₁') (e₀ : T ⋙ T₀ = T₀')
    (e₁ : T ⋙ T₁ = T₁') (e : ∀ a, θ'.hom.app a ≍ θ.hom.app (T.obj a)) :
    T.prod (𝟭 _) ⋙ onCopies θ = onCopies θ' := by
  subst e₀ e₁
  obtain rfl : Functor.isoWhiskerLeft T θ = θ' := Iso.ext (NatTrans.ext (funext fun a =>
    (eq_of_heq (e a)).symm))
  refine Functor.hext (fun _ => rfl) ?_
  rintro ⟨a, ⟨_ | _⟩⟩ ⟨b, ⟨_ | _⟩⟩ f <;> rfl

/-- Isomorphisms over identities. -/
theorem onCopies_comp {p : C ⥤ D} {S : A ⥤ D} (h₀ : T₀ ⋙ p = S) (h₁ : T₁ ⋙ p = S)
    (hθ : ∀ a, p.IsHomLift (𝟙 (p.obj (T₀.obj a))) (θ.hom.app a)) :
    onCopies θ ⋙ p = Prod.fst _ _ ⋙ S := by
  subst h₀
  have h (a : A) : p.map (θ.hom.app a) = eqToHom (Functor.congr_obj h₁ a).symm := by
    have := hθ a
    simpa using IsHomLift.fac' p (𝟙 (p.obj (T₀.obj a))) (θ.hom.app a)
  have h' (a : A) : p.map (θ.inv.app a) = eqToHom (Functor.congr_obj h₁ a) := by
    rw [← cancel_epi (p.map (θ.hom.app a)), ← p.map_comp, θ.hom_inv_id_app, p.map_id, h,
      eqToHom_trans, eqToHom_refl]
  refine Functor.hext (fun ⟨a, ⟨b⟩⟩ => ?_) ?_
  · cases b
    exacts [rfl, Functor.congr_obj h₁ a]
  rintro ⟨a, ⟨_ | _⟩⟩ ⟨b, ⟨_ | _⟩⟩ f
  · exact heq_of_eq (congrArg p.map ((Category.id_comp _).trans (Category.comp_id _)))
  · have e : (onCopies θ ⋙ p).map f = p.map (T₀.map f.1) ≫ eqToHom (Functor.congr_obj h₁ b).symm :=
      (congrArg p.map (Category.id_comp _)).trans ((p.map_comp _ _).trans (congrArg (_ ≫ ·) (h b)))
    exact e ▸ comp_eqToHom_heq _ _
  · have e : (onCopies θ ⋙ p).map f = eqToHom (Functor.congr_obj h₁ a) ≫ p.map (T₀.map f.1) :=
      (congrArg p.map (congrArg (_ ≫ ·) (Category.comp_id _))).trans ((p.map_comp _ _).trans
        (congrArg (· ≫ _) (h' a)))
    exact e ▸ eqToHom_comp_heq _ _
  · exact (heq_of_eq (congrArg p.map (NatIso.naturality_1 θ f.1))).trans (Functor.hcongr_hom h₁ f.1)

end CategoryTheory

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral LanglandsTheory.Sections SatakeTheory.CoarseFunctor
open CategoryTheory.Functor (BaseChange)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open InfinityCat.SegalFibration (mapHo mapHo_comp)

namespace SatakeTheory.MainEquivalence

section Swap

variable {D D' S 𝒳 𝒱 𝒱' : Type*} [Category* D] [Category* D'] [Category* S] [Category* 𝒳]
  [Category* 𝒱] [Category* 𝒱'] {κ : D ⥤ S} (Q : 𝒳 ⥤ S)

/-- The objects over one copy of the bases. -/
@[reducible] def toCopy (κ : D ⥤ S) (b : Bool) :
    BaseChange κ Q ⥤ BaseChange (CategoryTheory.Prod.fst D (Codiscrete Bool) ⋙ κ) Q :=
  moveBase Q (CategoryTheory.Prod.sectL D ⟨b⟩) rfl

/-- The maps from one copy of the bases to the other one. -/
def copyHom (x : BaseChange κ Q) (b b' : Bool) : (toCopy Q κ b).obj x ⟶ (toCopy Q κ b').obj x :=
  ⟨(𝟙 x.base, ()), 𝟙 x.total, (κ.map_id x.base).symm ▸ IsHomLift.id x.obj_total⟩

/-- **The two copies of the bases** are isomorphic. -/
def copySwap (κ : D ⥤ S) : toCopy Q κ false ≅ toCopy Q κ true :=
  NatIso.ofComponents (fun x => ⟨copyHom Q x _ _, copyHom Q x _ _,
    BaseChange.Hom.ext (Prod.ext (Category.id_comp _) rfl) (Category.id_comp _),
    BaseChange.Hom.ext (Prod.ext (Category.id_comp _) rfl) (Category.id_comp _)⟩)
    fun _ => BaseChange.Hom.ext
      (Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm) rfl)
      ((Category.comp_id _).trans (Category.id_comp _).symm)

variable {Q} {F₀ F₁ : BaseChange κ Q ⥤ 𝒱}
  {R : BaseChange (CategoryTheory.Prod.fst D (Codiscrete Bool) ⋙ κ) Q ⥤ 𝒱}
  (e₀ : toCopy Q κ false ⋙ R = F₀) (e₁ : toCopy Q κ true ⋙ R = F₁)

/-- The isomorphism between the values of a functor on the two copies. -/
def copiedIso : F₀ ≅ F₁ :=
  eqToIso e₀.symm ≪≫ Functor.isoWhiskerRight (copySwap Q κ) R ≪≫ eqToIso e₁

theorem copiedIso_rfl (R : BaseChange (CategoryTheory.Prod.fst D (Codiscrete Bool) ⋙ κ) Q ⥤ 𝒱) :
    copiedIso (R := R) rfl rfl = Functor.isoWhiskerRight (copySwap Q κ) R := by
  simp [copiedIso]

/-- It lies over identities. -/
theorem isHomLift_copiedIso {V : 𝒱 ⥤ 𝒱'} {Θ : D ⥤ 𝒱'}
    (h : R ⋙ V = BaseChange.toBase _ _ ⋙ CategoryTheory.Prod.fst _ _ ⋙ Θ) (x : BaseChange κ Q) :
    V.IsHomLift (𝟙 (Θ.obj x.base)) ((copiedIso e₀ e₁).hom.app x) := by
  subst e₀ e₁
  have h₁ := isHomLift_of_comp_eq h ((copySwap Q κ).hom.app x)
  have h₂ : (BaseChange.toBase (CategoryTheory.Prod.fst D (Codiscrete Bool) ⋙ κ) Q ⋙
      CategoryTheory.Prod.fst _ _ ⋙ Θ).map ((copySwap Q κ).hom.app x) = 𝟙 _ := Θ.map_id _
  rw [copiedIso_rfl]
  exact h₂ ▸ h₁

/-- **It is natural** in the bases. -/
theorem map_copiedIso_heq {κ' : D' ⥤ S} {G : D' ⥤ D} (hκ : G ⋙ κ = κ')
    (hκ' : G.prod (𝟭 (Codiscrete Bool)) ⋙ CategoryTheory.Prod.fst _ _ ⋙ κ =
      CategoryTheory.Prod.fst _ _ ⋙ κ') {F₀' F₁' : BaseChange κ' Q ⥤ 𝒱'}
    {R' : BaseChange (CategoryTheory.Prod.fst D' (Codiscrete Bool) ⋙ κ') Q ⥤ 𝒱'} {T : 𝒱 ⥤ 𝒱'}
    (e₀' : toCopy Q κ' false ⋙ R' = F₀') (e₁' : toCopy Q κ' true ⋙ R' = F₁')
    (h : moveBase Q (G.prod (𝟭 _)) hκ' ⋙ R ⋙ T = R') {i : F₀ ≅ F₁} (hi : i = copiedIso e₀ e₁)
    {i' : F₀' ≅ F₁'} (hi' : i' = copiedIso e₀' e₁') (x : BaseChange κ' Q) :
    T.map (i.hom.app ((moveBase Q G hκ).obj x)) ≍ i'.hom.app x := by
  subst hκ e₀ e₁ e₀' e₁' h hi hi'
  have e : (moveBase Q (G.prod (𝟭 _)) hκ').map ((copySwap Q (G ⋙ κ)).hom.app x) =
      (copySwap Q κ).hom.app ((moveBase Q G rfl).obj x) :=
    BaseChange.Hom.ext (Prod.ext (G.map_id _) rfl) rfl
  rw [copiedIso_rfl, copiedIso_rfl]
  exact heq_of_eq (congrArg (fun s => T.map (R.map s)) e.symm)

end Swap

section Chains

variable {k : Type u} [Field k] [CharZero k] {O E E' : Type (u + 1)} [Category.{0} O]
  [Category.{0} E] [Category.{0} E'] {π : O ⥤ FinPtd.{u + 1}} {C : Type (u + 1)} [Category.{u} C]
  {p : C ⥤ Operation π × CommAlgCat.{u} k} {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
  {a : W ⟶ animatedAlgebras k} {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  {A : SSet.{u + 1}} {α : A ⟶ nerve O} (hα : IsCoCartesianFibration α)
  {m : A ⟶ correspondenceFamily (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd _ _)
    (moduleFamilyProj k)} (hm : m ≫ correspondenceFamily.proj _ _ _ = α) {Ψ : E ⥤ O}
  {Θ : E ⥤ FinPtd.{u + 1}} (ι : PositionEmbedding Θ (Ψ ⋙ π) (𝟭 FinPtd.{u + 1}))
  {P P' : ClassicalPrestack k} {Φ₀ Φ₁ : KeptOperation ι × P.obj ⥤ C}
  (h₀ : Φ₀ ⋙ p = (KeptOperation.toWhole ι ⋙ Operation.along Ψ π).prod P.p)
  (h₁ : Φ₁ ⋙ p = (KeptOperation.toWhole ι ⋙ Operation.along Ψ π).prod P.p) (θ : Φ₀ ≅ Φ₁)
  (hθ : ∀ z, p.IsHomLift (𝟙 (p.obj (Φ₀.obj z))) (θ.hom.app z))

variable (P) in
/-- The operations between two copies of the tuples as copies of those between the tuples. -/
def operationCopies : KeptOperation (ι.along (CategoryTheory.Prod.fst E (Codiscrete Bool))) ×
    P.obj ⥤ (KeptOperation ι × P.obj) × Codiscrete Bool :=
  Functor.prod' ((KeptOperation.along ι (CategoryTheory.Prod.fst _ _)).prod (𝟭 _))
    (Codiscrete.functor fun z => z.1.tgt.2.as)

omit [CharZero k] in
include h₀ h₁ hθ in
/-- The chains over two copies of the tuples. -/
theorem operationCopies_comp : (operationCopies ι P ⋙ onCopies θ) ⋙ p =
    (KeptOperation.toWhole (ι.along (CategoryTheory.Prod.fst E (Codiscrete Bool))) ⋙
      Operation.along (CategoryTheory.Prod.fst _ _ ⋙ Ψ) π).prod P.p :=
  congrArg (operationCopies ι P ⋙ ·) (onCopies_comp θ h₀ h₁ hθ)

/-- The readings at one of the copies. -/
theorem toCopy_chainReadings {b : Bool} {Φ : KeptOperation ι × P.obj ⥤ C}
    (h : Φ ⋙ p = (KeptOperation.toWhole ι ⋙ Operation.along Ψ π).prod P.p)
    (hb : CategoryTheory.Prod.sectL _ ⟨b⟩ ⋙ onCopies θ = Φ) : toCopy (indexFunctor α) Ψ b ⋙
      chainReadings hc hα hm _ (operationCopies_comp ι h₀ h₁ θ hθ) =
        chainReadings hc hα hm ι h := by
  have e := moveBase_chainReadings hc hα hm _ (operationCopies_comp ι h₀ h₁ θ hθ)
    (CategoryTheory.Prod.sectL E ⟨b⟩) (BasedFunctor.id _) h hb
  have e' : mapHo (pullValues (deRhamMap (BasedFunctor.id P.toBasedCategory))) = 𝟭 _ :=
    mapHo_pullValues_id P.deRham
  rw [e'] at e
  exact e

/-- **Isomorphic chains have isomorphic readings.** -/
def chainReadingsIso : chainReadings hc hα hm ι h₀ ≅ chainReadings hc hα hm ι h₁ :=
  copiedIso (toCopy_chainReadings hc hα hm ι h₀ h₁ θ hθ h₀ (sectL_false_comp_onCopies θ))
    (toCopy_chainReadings hc hα hm ι h₀ h₁ θ hθ h₁ (sectL_true_comp_onCopies θ))

theorem chainReadingsIso_eq : chainReadingsIso hc hα hm ι h₀ h₁ θ hθ =
    copiedIso (toCopy_chainReadings hc hα hm ι h₀ h₁ θ hθ h₀ (sectL_false_comp_onCopies θ))
      (toCopy_chainReadings hc hα hm ι h₀ h₁ θ hθ h₁ (sectL_true_comp_onCopies θ)) :=
  rfl

/-- The positions of readings at two copies. -/
theorem chainReadings_comp_valuePositions :
    chainReadings hc hα hm _ (operationCopies_comp ι h₀ h₁ θ hθ) ⋙ valuePositions _ =
      BaseChange.toBase _ _ ⋙ CategoryTheory.Prod.fst _ _ ⋙ Θ :=
  readPositions_index hm _ _ _ hα

/-- They lie over identities. -/
theorem isHomLift_chainReadingsIso (x : BaseChange Ψ (indexFunctor α)) :
    (valuePositions _).IsHomLift (𝟙 (Θ.obj x.base))
      ((chainReadingsIso hc hα hm ι h₀ h₁ θ hθ).hom.app x) :=
  isHomLift_copiedIso _ _ (chainReadings_comp_valuePositions hc hα hm ι h₀ h₁ θ hθ) x

variable (G : E' ⥤ E) (t : P'.toBasedCategory ⥤ᵇ P.toBasedCategory)
  {Φ₀' Φ₁' : KeptOperation (ι.along G) × P'.obj ⥤ C}
  (h₀' : Φ₀' ⋙ p = (KeptOperation.toWhole (ι.along G) ⋙ Operation.along (G ⋙ Ψ) π).prod P'.p)
  (h₁' : Φ₁' ⋙ p = (KeptOperation.toWhole (ι.along G) ⋙ Operation.along (G ⋙ Ψ) π).prod P'.p)
  {θ' : Φ₀' ≅ Φ₁'} (hθ' : ∀ z, p.IsHomLift (𝟙 (p.obj (Φ₀'.obj z))) (θ'.hom.app z))
  (e₀ : (KeptOperation.along ι G).prod t.toFunctor ⋙ Φ₀ = Φ₀')
  (e₁ : (KeptOperation.along ι G).prod t.toFunctor ⋙ Φ₁ = Φ₁')
  (e : ∀ z, θ'.hom.app z ≍ θ.hom.app (((KeptOperation.along ι G).prod t.toFunctor).obj z))

include e₀ e₁ e

/-- Moves of readings at two copies. -/
theorem moveBase_operationCopies :
    moveBase (κ := CategoryTheory.Prod.fst E (Codiscrete Bool) ⋙ Ψ)
      (κ' := CategoryTheory.Prod.fst E' (Codiscrete Bool) ⋙ G ⋙ Ψ) (indexFunctor α)
        (G.prod (𝟭 _)) rfl ⋙ chainReadings hc hα hm _ (operationCopies_comp ι h₀ h₁ θ hθ) ⋙
          mapHo (pullValues (deRhamMap t)) =
      chainReadings hc hα hm _ (operationCopies_comp (ι.along G) h₀' h₁' θ' hθ') :=
  moveBase_chainReadings hc hα hm _ (operationCopies_comp ι h₀ h₁ θ hθ) (G.prod (𝟭 _)) t
    (operationCopies_comp (ι.along G) h₀' h₁' θ' hθ')
      (congrArg (operationCopies (ι.along G) P' ⋙ ·) (prod_comp_onCopies θ _ θ' e₀ e₁ e))

/-- **They are natural** in the tuples and in the points. -/
theorem chainReadingsIso_moveBase (x : BaseChange (G ⋙ Ψ) (indexFunctor α)) :
    (mapHo (pullValues (deRhamMap t))).map ((chainReadingsIso hc hα hm ι h₀ h₁ θ hθ).hom.app
        ((moveBase (indexFunctor α) G rfl).obj x)) ≍
      (chainReadingsIso hc hα hm (ι.along G) h₀' h₁' θ' hθ').hom.app x :=
  map_copiedIso_heq _ _ _ _ _ _
    (moveBase_operationCopies hc hα hm ι h₀ h₁ θ hθ G t h₀' h₁' hθ' e₀ e₁ e)
    (chainReadingsIso_eq hc hα hm ι h₀ h₁ θ hθ)
    (chainReadingsIso_eq hc hα hm (ι.along G) h₀' h₁' θ' hθ') x

end Chains

end SatakeTheory.MainEquivalence

end
