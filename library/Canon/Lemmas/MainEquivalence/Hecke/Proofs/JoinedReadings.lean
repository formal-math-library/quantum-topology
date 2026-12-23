import Canon.Lemmas.MainEquivalence.Families.Proofs.AlongReadings
import Canon.Lemmas.MainEquivalence.Families.Proofs.ComappedReadings
import Canon.Lemmas.MainEquivalence.Families.Proofs.UniversalFamilies
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ColourComparisons

/-!
# Universal readings of products of colours

An arrow with a universal reading along a map of operations keeps it if an arrow that is read as an
isomorphism follows.  An arrow from colours to one colour, with a universal reading at the chains by
which the colours act in turn, is the universal arrow to their product.

## Main results

* `SatakeTheory.MainEquivalence.ImagedReadings.ReadsUniversallyAlong.comp`
* `SatakeTheory.MainEquivalence.ImagedReadings.ReadsUniversallyAlong.comap`
* `SatakeTheory.MainEquivalence.ColourReadings.isUniversalOver_joined`
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad
open CategoryTheory.Functor (BaseChange)
open SatakeTheory.ModuleFibre (mapOperation)

noncomputable section

namespace SatakeTheory.MainEquivalence

namespace ImagedReadings

variable {k : Type u} [CommRing k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {Q : Type (u + 1)} [Category.{u} Q] {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒴 𝒴' : Type*} [Category* 𝒴] [Category* 𝒴'] {P : 𝒴 ⥤ O} {R : ImagedReadings hlift hfac P}
  {ρ σ : Operation π} {u : ρ ⟶ σ} {Y : RootTuple ρ} {Y' : RootTuple σ}
  {f : Y ⟶ (RootTuple.along u).obj Y'}

/-- **Universal readings** do not change if an arrow that is read as an isomorphism follows. -/
theorem ReadsUniversallyAlong.comp {x y z : 𝒴} {a : x ⟶ y} (h : R.ReadsUniversallyAlong u f a)
    {e : y ⟶ z} (he : P.IsHomLift ((RootTuple.operator σ).map (𝟙 Y')) e)
    (hi : ∀ h₁ h₂, IsIso ((R.read σ).map
      (⟨𝟙 Y', e, he⟩ : (⟨Y', y, h₁⟩ : BaseChange _ P) ⟶ ⟨Y', z, h₂⟩))) :
    R.ReadsUniversallyAlong u f (a ≫ e) := by
  intro hx hz h'
  have hy : P.obj y = Y'.tuple.whole :=
    @IsHomLift.domain_eq _ _ _ _ P _ _ _ _ ((RootTuple.operator σ).map (𝟙 Y')) e he
  have ha : P.IsHomLift ((RootTuple.operator ρ).map f) a := by
    have h₁ := IsHomLift.fac' P ((RootTuple.operator ρ).map f) (a ≫ e)
    have he' : P.IsHomLift (𝟙 ((RootTuple.operator σ).obj Y')) e := he
    have h₂ := IsHomLift.fac' P (𝟙 ((RootTuple.operator σ).obj Y')) e
    rw [Category.id_comp, eqToHom_trans] at h₂
    rw [P.map_comp, h₂, comp_eqToHom_iff] at h₁
    exact IsHomLift.of_fac' P _ _ hx hy (h₁.trans (by simp))
  let b : (⟨Y', y, hy⟩ : BaseChange (RootTuple.operator σ) P) ⟶ ⟨Y', z, hz⟩ := ⟨𝟙 Y', e, he⟩
  have hj : (imagedIndex hlift hfac σ).IsHomLift (𝟙 ((RootTuple.part σ).obj Y'))
      ((R.read σ).map b) := by
    rw [← (RootTuple.part σ).map_id]
    exact isHomLift_of_comp_eq (R.read_index σ) b
  refine @isUniversalOver_comp_map _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (h hx hy ha)
    (Functor.congr_obj (R.read_index ρ) ⟨Y, x, hx⟩) ((R.read σ).map b) (hi hy hz) hj ?_
  have e₁ := (comp_eqToHom_iff (Functor.congr_obj (R.moveBase_read u) ⟨Y', z, hz⟩) _ _).2
    ((Functor.congr_hom (R.moveBase_read u) b).trans (Category.assoc _ _ _).symm)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e₁.symm).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact ((R.read ρ).map_comp _ _).symm.trans
    (congrArg (R.read ρ).map (BaseChange.Hom.ext (Category.comp_id _) rfl))

/-- Universal readings of the objects of another category. -/
theorem ReadsUniversallyAlong.comap {P' : 𝒴' ⥤ O} {F : 𝒴' ⥤ 𝒴}
    {hF : ∀ {a b : 𝒴'} {S T : O} {f : S ⟶ T} {φ : a ⟶ b}, P'.IsHomLift f φ →
      P.IsHomLift f (F.map φ)} {x z : 𝒴'} {φ : x ⟶ z}
    (h : R.ReadsUniversallyAlong u f (F.map φ)) : (R.comap F hF).ReadsUniversallyAlong u f φ := by
  intro hx hz hφ
  have key : ∀ {y : 𝒴'} {S : O}, P'.obj y = S → P.obj (F.obj y) = S := fun hy =>
    have := hF (IsHomLift.id (p := P') hy)
    IsHomLift.domain_eq P (𝟙 _) (F.map (𝟙 _))
  exact h (key hx) (key hz) (hF hφ)

end ImagedReadings

variable {k : Type u} [CommRing k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {R : ColourReadings hlift hfac P}
  {C : FactorisationOperad.{u + 1}} {n : ℕ} {s : C ⟶ (heckeObject n).points} {T K : 𝒳}

/-- **Products of colours** are universal if the arrows to them have universal readings. -/
theorem ColourReadings.isUniversalOver_joined (hT : P.obj T = C)
    (hK : P.obj K = (heckeObject n).points) {a : T ⟶ K} (ha : P.IsHomLift s a)
    (h : ∀ f, R.ReadsUniversallyAlong (ModuleOperation.toOperation.map (toOneStep s))
      (Y := (RootTuple.along (toJoined s)).obj (RootTuple.inputs (joinedColours s)))
      (Y' := .single (toActingColour (heckeMap n) (i := (0 : Fin 1)) rfl)) f
      (⟨PlainOperator.besideModule.map s, a, ha⟩ : alone hT ⟶ alone hK)) :
    LanglandsSpectral.IsUniversalOver (imagedIndex hlift hfac _) (imagedIndex hlift hfac _)
      (pullImaged (ModuleOperation.toOperation.map (toOneStep s)))
      ((RootTuple.part _).map ((RootTuple.along (toJoined s)).map
        (RootTuple.operation (joinedColours s)))) (𝟙 _) (R.joined hT hK ha) := by
  have key : ∀ {Y₁ : RootTuple (joinedAction s).toOperationObj}
      (_ : Y₁ = (RootTuple.along (ModuleOperation.toOperation.map (toOneStep s))).obj
        (.single (toActingColour (heckeMap n) (i := (0 : Fin 1)) rfl)))
      (g : (RootTuple.along (toJoined s)).obj (RootTuple.inputs (joinedColours s)) ⟶ Y₁) h₁ h₂ i E,
      LanglandsSpectral.IsUniversalOver (imagedIndex hlift hfac _) (imagedIndex hlift hfac _)
        (pullImaged (ModuleOperation.toOperation.map (toOneStep s))) ((RootTuple.part _).map g)
        (𝟙 _) ((R.read _).map (⟨g, ⟨PlainOperator.besideModule.map s, a, ha⟩, i⟩ :
          (⟨_, alone hT, h₁⟩ : BaseChange _ _) ⟶ ⟨Y₁, alone hK, h₂⟩) ≫ eqToHom (E :
            _ = (pullImaged (ModuleOperation.toOperation.map (toOneStep s))).obj
              (R.letter hK))) := by
    rintro _ rfl g h₁ h₂ i E
    exact h g h₁ h₂ i
  exact key (along_toJoined s) _ _ _ _ _

end SatakeTheory.MainEquivalence

end
