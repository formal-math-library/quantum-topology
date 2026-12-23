import Canon.Lemmas.MainEquivalence.Families.Proofs.ImagedEquivalences
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.UnitFactors

/-!
# Comparisons of colours that act on the module

A comparison of colours gives maps of their readings at the chains of all operations by which they
act.  At a colour that is kept these are inverse images of those of what the colour becomes, along
isomorphisms that are the same for all comparisons.

## Main definition

* `SatakeTheory.MainEquivalence.MapsCorrespond`: maps that agree along isomorphisms of their ends.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_pullValues_iso`: tuples of values on isomorphic points.
* `SatakeTheory.MainEquivalence.mapsCorrespond_acting`: comparisons at a colour that is kept.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry LanglandsStatement LanglandsSpectral
  LanglandsStatement.HeckeActionOperad
open CategoryTheory.Functor (BaseChange)
open DerivedGeometry.ClassicalPrestack (deRhamMap isWeakEquivalence_fibre_deRhamMap)
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.HeckeSteps (IsKeptColour)
open SatakeTheory.ModuleFibre (mapOperation)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Correspond

variable {I C D : Type*} [Category* C] [Category* D] {A₁ A₂ B₁ B₂ E₁ E₂ : C}

/-- **Maps agree along isomorphisms of their ends**, which are the same for all of them. -/
def MapsCorrespond (f : I → (A₁ ⟶ A₂)) (g : I → (B₁ ⟶ B₂)) : Prop :=
  ∃ (e₁ : A₁ ≅ B₁) (e₂ : A₂ ≅ B₂), ∀ i, f i ≫ e₂.hom = e₁.hom ≫ g i

namespace MapsCorrespond

variable {f : I → (A₁ ⟶ A₂)} {g : I → (B₁ ⟶ B₂)} {h : I → (E₁ ⟶ E₂)}

theorem symm (w : MapsCorrespond f g) : MapsCorrespond g f :=
  let ⟨e₁, e₂, w⟩ := w
  ⟨e₁.symm, e₂.symm, fun i => (Iso.comp_inv_eq e₂).2 (((Iso.eq_inv_comp e₁).2 (w i).symm).trans
    (Category.assoc _ _ _).symm)⟩

theorem trans (w : MapsCorrespond f g) (w' : MapsCorrespond g h) : MapsCorrespond f h :=
  let ⟨e₁, e₂, w⟩ := w
  let ⟨e₁', e₂', w'⟩ := w'
  ⟨e₁ ≪≫ e₁', e₂ ≪≫ e₂', fun i => by simp [reassoc_of% w i, w' i]⟩

theorem map (w : MapsCorrespond f g) (F : C ⥤ D) :
    MapsCorrespond (fun i => F.map (f i)) fun i => F.map (g i) :=
  let ⟨e₁, e₂, w⟩ := w
  ⟨F.mapIso e₁, F.mapIso e₂, fun i => (F.map_comp _ _).symm.trans
    ((congrArg F.map (w i)).trans (F.map_comp _ _))⟩

variable (f) in
/-- Values of isomorphic functors. -/
theorem of_iso {F G : C ⥤ D} (α : F ≅ G) :
    MapsCorrespond (fun i => F.map (f i)) fun i => G.map (f i) :=
  ⟨α.app A₁, α.app A₂, fun i => α.hom.naturality (f i)⟩

theorem eq_iff (w : MapsCorrespond f g) (i j : I) : f i = f j ↔ g i = g j :=
  let ⟨e₁, e₂, w⟩ := w
  ⟨fun h => (cancel_epi e₁.hom).1 ((w i).symm.trans ((congrArg (· ≫ e₂.hom) h).trans (w j))),
    fun h => (cancel_mono e₂.hom).1 ((w i).trans ((congrArg (e₁.hom ≫ ·) h).trans (w j).symm))⟩

theorem isIso (w : MapsCorrespond f g) (i : I) [IsIso (g i)] : IsIso (f i) :=
  let ⟨_, e₂, w⟩ := w
  have : IsIso (f i ≫ e₂.hom) := w i ▸ inferInstance
  IsIso.of_isIso_comp_right (f i) e₂.hom

end MapsCorrespond

end Correspond

/-- **Tuples of values on isomorphic points** are isomorphic. -/
theorem nonempty_pullValues_iso {k : Type u} [Field k] [CharZero k] {U V : ClassicalPrestack k}
    {f f' : U.toBasedCategory ⥤ᵇ V.toBasedCategory} (α : f ⟶ f') :
    Nonempty (mapHo (pullValues (deRhamMap f)) ≅ mapHo (pullValues (deRhamMap f'))) := by
  have : (mapHo (pullValues (deRhamMap (toIsoPoints V)))).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_pullValues
      (isWeakEquivalence_fibre_deRhamMap _ fun R _ => isEquivalence_fiber_toImagePoints _ R))
  have h {g : (isoPoints V).toBasedCategory ⥤ᵇ V.toBasedCategory} :=
    pullValues_comp (deRhamMap_comp' (toIsoPoints V) g).symm
  obtain ⟨j, -⟩ := Functor.exists_iso_of_comp_eq (mapHo (pullValues (deRhamMap (toIsoPoints V))))
    ((h (g := imageFst (BasedFunctor.id V.toBasedCategory))).trans
      (h (g := imageSnd (BasedFunctor.id V.toBasedCategory))).symm)
  have h' {g : (isoPoints V).toBasedCategory ⥤ᵇ V.toBasedCategory} :=
    pullValues_comp (deRhamMap_comp' (isoLift α) g).symm
  exact ⟨eqToIso (h' (g := imageFst (BasedFunctor.id V.toBasedCategory))).symm ≪≫
    Functor.isoWhiskerRight j _ ≪≫ eqToIso h'⟩

variable {k : Type u} [Field k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳₁ 𝒳₂ : Type*} [Category* 𝒳₁] [Category* 𝒳₂] {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}}
  {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}} {R₁ : ColourReadings hlift hfac P₁}
  {R₂ : ColourReadings hlift hfac P₂} {K₁ K₁' : 𝒳₁} {K₂ K₂' : 𝒳₂}

variable (hR₁ : R₁.IsRead) (hR₂ : R₂.IsRead) {A A' : PlainOperator.{u + 1}}
  {Z Z' : HeckeActionOperad.{u + 1}} {p : A.operator ⟶ Z} {p' : A'.operator ⟶ Z'}
  (o : mapOperation p ⟶ mapOperation p') {g : A ⟶ A'} (ho : o.pre = PlainOperator.toHecke.map g)
  {i : Fin A.points.index.card} {j : Fin A'.points.index.card} (hj : IsKeptColour g j)
  (hij : (PlainOperator.colours.map g).index i = some j) (hi : (p.act i).isSome)
  (hj' : (p'.act j).isSome) (hK₁ : P₁.obj K₁ = A.points) (hK₁' : P₁.obj K₁' = A'.points)
  (hK₂ : P₂.obj K₂ = A.points) (hK₂' : P₂.obj K₂' = A'.points) {a₁ : K₁ ⟶ K₁'} {a₂ : K₂ ⟶ K₂'}
  (ha₁ : P₁.IsStronglyCocartesian (PlainOperator.colours.map g) a₁)
  (ha₂ : P₂.IsStronglyCocartesian (PlainOperator.colours.map g) a₂)

include hR₁ hR₂ ho hj hij ha₁ ha₂ in
/-- **Comparisons at a colour that is kept** are inverse images of those at what it becomes. -/
theorem mapsCorrespond_acting {I : Type*} {c : I → ColourComparison R₁ R₂ K₁ K₂}
    {d : I → ColourComparison R₁ R₂ K₁' K₂'} (h : ∀ x, (c x).Commutes (d x) a₁ a₂) :
    MapsCorrespond (fun x => (c x).acting p hi hK₁ hK₂) fun x =>
      (pullImaged (ModuleOperation.toOperation.map o)).map ((d x).acting p' hj' hK₁' hK₂') := by
  let u := ModuleOperation.toOperation.map o
  let w : (mapOperation p).toOperationObj ⟶
    Operation.identity (π := HeckeActionOperad.toFinPtd.{u + 1}) A'.operator (Fin.castAdd _ j) :=
      u ≫ toActingColour p' hj'
  let b₁ : (⟨A, K₁, hK₁⟩ : BaseChange PlainOperator.colours P₁) ⟶ ⟨A', K₁', hK₁'⟩ :=
    ⟨g, a₁, ha₁.toIsHomLift⟩
  let b₂ : (⟨A, K₂, hK₂⟩ : BaseChange PlainOperator.colours P₂) ⟶ ⟨A', K₂', hK₂'⟩ :=
    ⟨g, a₂, ha₂.toIsHomLift⟩
  have hi' : ∀ l, positionsMap (PlainOperator.toHecke.map g) l = some (Fin.castAdd _ j) →
      l = Fin.castAdd _ i := fun l hl => by
    obtain ⟨x, rfl, hx⟩ := (positionsMap_eq_castAdd _ _ _).1 hl
    obtain ⟨y, hy, -⟩ := hj
    exact congrArg _ (((hy x).1 hx).trans ((hy i).1 hij).symm)
  let f : RootTuple.single (toActingColour p hi) ⟶ RootTuple.single w :=
    RootTuple.singleHom (PlainOperator.toHecke.map g) hi'
      ((Category.id_comp _).trans (ho.symm.trans (Category.comp_id _).symm))
      ((congrArg (· ≫ (p' ≫ o.post)) ho.symm).trans o.fac)
  have e₁ := hR₁.isIso_read rfl b₁ ha₁ hj (toActingColour p hi) w f (IsHomLift.map _ b₁)
  have e₂ := hR₂.isIso_read rfl b₂ ha₂ hj (toActingColour p hi) w f (IsHomLift.map _ b₂)
  have m₁ := Functor.congr_obj (R₁.moveBase_read u)
    ⟨RootTuple.single (toActingColour p' hj'), ⟨A', K₁', hK₁'⟩, rfl⟩
  have m₂ := Functor.congr_obj (R₂.moveBase_read u)
    ⟨RootTuple.single (toActingColour p' hj'), ⟨A', K₂', hK₂'⟩, rfl⟩
  refine ⟨@asIso _ _ _ _ _ e₁ ≪≫ eqToIso m₁, @asIso _ _ _ _ _ e₂ ≪≫ eqToIso m₂, fun x => ?_⟩
  have h₁ := (h x g hK₁ hK₂ hK₁' hK₂' ha₁.toIsHomLift ha₂.toIsHomLift).map_comp_app
    (ρ := (mapOperation p).toOperationObj) rfl f rfl rfl rfl rfl (IsHomLift.map _ b₁)
      (IsHomLift.map _ b₂)
  have h₂ := (conj_eqToHom_iff_heq _ _ m₁ m₂).2 (((d x).app hK₁' hK₂').along
    (ρ := (mapOperation p).toOperationObj) (σ := (mapOperation p').toOperationObj) rfl rfl u
      (RootTuple.single (toActingColour p' hj')) rfl rfl)
  have h₃ := (congrArg (· ≫ eqToHom m₂) h₂).trans ((Category.assoc _ _ _).trans
    (congrArg (eqToHom m₁ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((eqToHom_trans _ _).trans (eqToHom_refl _ _))))))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ eqToHom m₂) h₁.symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (h₃.trans (congrArg (eqToHom m₁ ≫ ·)
      (Category.comp_id _)))).trans (Category.assoc _ _ _).symm)))

end SatakeTheory.MainEquivalence

end
