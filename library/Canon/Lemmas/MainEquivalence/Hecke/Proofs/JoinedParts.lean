import Canon.Lemmas.MainEquivalence.Families.Proofs.FamilyParts
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ProductComparisons

/-!
# Products of colours on a part of the chains

Colours that act in turn are read at chains.  If the chains are carried to other ones, at which the
product of the colours is universal, then it is universal at a part of the chains as soon as the
product vanishes at all chains that do not come from this part.

## Main definitions

* `SatakeTheory.MainEquivalence.pullAlongMap`: inverse images of tuples of sheaves on objects with
  images.

## Main results

* `SatakeTheory.MainEquivalence.isUniversalOn_of_strictSquare`: universal arrows on a part.
* `SatakeTheory.MainEquivalence.ColourReadings.isUniversalOn_joined`: products of colours on a part.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry LanglandsSpectral LanglandsStatement
  LanglandsStatement.HeckeActionOperad _root_.MainEquivalence
open CategoryTheory.Functor (BaseChange)
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberProduct fiberProductFst)
open InfinityCat.Operators (IsUniversalArrow)
open InfinityCat.SegalFibration (mapHo)
open SatakeTheory.HeckeKernel (pairLift)
open SatakeTheory.ModuleFibre (mapOperation)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Along

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ Operation π × CommAlgCat.{u} k}
  {hlift' : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ}
  {hfac' : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g}
  {F : Q ⥤ C} {hF : F ⋙ p = q} {ρ σ : Operation π} {o : ρ ⟶ σ} {S T : ClassicalPrestack k}
  {j : S.toBasedCategory ⥤ᵇ (imagedPrestack q hlift hfac ρ).toBasedCategory}
  {t : T.toBasedCategory ⥤ᵇ (imagedPrestack q hlift hfac σ).toBasedCategory}
  {r : S.toBasedCategory ⥤ᵇ T.toBasedCategory} (w : j.comp (imagedAlong o) = r.comp t)

variable (hF) in
/-- Tuples of sheaves on the objects to which a functor carries objects with their images. -/
abbrev pullAlongMap (ρ : Operation π) :
    ((SSet.truncation 2).obj (ImagedTuples hlift' hfac' ρ)).HomotopyCategory ⥤
      ((SSet.truncation 2).obj (ImagedTuples hlift hfac ρ)).HomotopyCategory :=
  mapHo (pullValues (deRhamMap (imagedMap hF ρ)))

variable (hF) in
/-- These inverse images commute with those along operations. -/
theorem pullImaged_pullAlongMap : pullImaged (hlift := hlift') (hfac := hfac') o ⋙
      pullAlongMap (hlift := hlift) (hfac := hfac) hF ρ =
    pullAlongMap hF σ ⋙ pullImaged o :=
  pullImaged_restrictImaged (imagedAlong_imagedMap hF ρ o).symm

/-- **Universal arrows to inverse images along a map of operations** are universal on a part that is
embedded in the 2-fibre product, if the tensor product of their source vanishes off it. -/
theorem isUniversalOn_of_strictSquare
    (w' : (j.comp (imagedMap (hlift := hlift) (hfac := hfac) (hlift' := hlift') (hfac' := hfac')
        hF ρ)).comp (imagedAlong o) = r.comp (t.comp (imagedMap hF σ)))
    {c d : FinPtd.{u + 1}} {φ : c ⟶ d} (hd : d = FinPtd.of 1)
    {X₀ : ((SSet.truncation 2).obj (ImagedTuples hlift' hfac' ρ)).HomotopyCategory}
    {Y₀ : ((SSet.truncation 2).obj (ImagedTuples hlift' hfac' σ)).HomotopyCategory}
    {θ₀ : X₀ ⟶ (pullImaged o).obj Y₀} (hθ₀ : (imagedIndex hlift' hfac' ρ).IsHomLift φ θ₀)
    (hu : LanglandsSpectral.IsUniversalOver (imagedIndex hlift' hfac' ρ)
      (imagedIndex hlift' hfac' σ) (pullImaged o) φ (𝟙 _) θ₀)
    (hb : Prestack.IsUniversallyLeftAdjointable (deRhamMap (imagedAlong (p := p) (hlift := hlift')
      (hfac := hfac') o)))
    (hE : IsEmbeddedPart (pairLift (j.comp (imagedMap (hlift' := hlift') (hfac' := hfac') hF ρ)) r
      (eqToHom w')))
    (hP : IsSeenAtFields (fiberProduct (imagedAlong (p := p) (hlift := hlift')
      (hfac := hfac') o) (t.comp (imagedMap hF _))))
    (hM : ∀ {M : sheafColours (imagedPrestack p hlift' hfac' ρ).deRham}
      (m : X₀ ⟶ ((valueColours _).obj M).1), IsUniversalArrow (valuePositions _) m →
        (valuePositions _).IsHomLift φ m →
        ∀ y ∈ pointsOff (pairLift (j.comp (imagedMap (hlift' := hlift') (hfac' := hfac') hF ρ)) r
          (eqToHom w')), IsField ((fiberProduct _ _).p.obj y) → VanishesAt (toSkeleton M) y.fst)
    {X : ((SSet.truncation 2).obj (ImagedTuples hlift hfac ρ)).HomotopyCategory}
    {Y : ((SSet.truncation 2).obj (ImagedTuples hlift hfac σ)).HomotopyCategory}
    {θ : X ⟶ (pullImaged o).obj Y} (hX : X = (pullAlongMap hF ρ).obj X₀)
    (hY : Y = (pullAlongMap hF σ).obj Y₀)
    (hθ : θ ≍ (pullAlongMap (hlift := hlift) (hfac := hfac) hF ρ).map θ₀) :
    IsUniversalOn w φ θ := by
  have h {τ : Operation π} {Z : ClassicalPrestack k}
      (y : Z.toBasedCategory ⥤ᵇ (imagedPrestack q hlift hfac τ).toBasedCategory) :
      pullAlongMap (hlift := hlift) (hfac := hfac) (hlift' := hlift') (hfac' := hfac') hF τ ⋙
        restrictImaged y = mapHo (pullValues (deRhamMap (y.comp (imagedMap hF τ)))) :=
    pullValues_comp (deRhamMap_comp' y _).symm
  have e := Functor.congr_obj (pullImaged_pullAlongMap (hlift := hlift) (hfac := hfac)
    (hlift' := hlift') (hfac' := hfac') (o := o) hF) Y₀
  have hY' := (congrArg (pullImaged (hlift := hlift) (hfac := hfac) o).obj hY).trans e.symm
  have h₁ : (restrictImaged j).obj X =
      (mapHo (pullValues (deRhamMap (j.comp (imagedMap hF ρ))))).obj X₀ :=
    (congrArg (restrictImaged j).obj hX).trans (Functor.congr_obj (h j) X₀)
  have h₂ : (restrictImaged t).obj Y =
      (mapHo (pullValues (deRhamMap (t.comp (imagedMap hF σ))))).obj Y₀ :=
    (congrArg (restrictImaged t).obj hY).trans (Functor.congr_obj (h t) Y₀)
  have h₃ : (restrictImaged j).map θ ≍
      (restrictImaged j).map ((pullAlongMap (hlift := hlift) (hfac := hfac) hF ρ).map θ₀) :=
    map_heq _ hX hY' hθ
  have h₄ := Functor.hcongr_hom (h j) θ₀
  exact isUniversalOver_of_strictSquare w' hE hP hb hd hθ₀ hu hM h₁ h₂
    ((CategoryTheory.comp_eqToHom_heq _ _).trans (h₃.trans h₄))

end Along

section Colours

variable {k : Type u} [Field k] [CharZero k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {D : Type (u + 1)} [Category.{u} D]
  {p : D ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift' : ∀ (a : D) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : p.obj a ⟶ d), ∃ (b : D) (φ : a ⟶ b), p.IsHomLift f φ}
  {hfac' : ∀ {a b c : D} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g}
  {F : Q ⥤ D} {hF : F ⋙ p = q} {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}}
  {R : ColourReadings hlift hfac P} {R₀ : ColourReadings hlift' hfac' P}
  (hR : ∀ ρ, R₀.read ρ ⋙ pullAlongMap hF ρ = R.read ρ)
  {C : FactorisationOperad.{u + 1}} {n : ℕ} {s : C ⟶ (heckeObject n).points} {T K : 𝒳}
  (hT : P.obj T = C) (hK : P.obj K = (heckeObject n).points) {a : T ⟶ K} (ha : P.IsHomLift s a)

include hR

/-- Colours of readings that are inverse images. -/
theorem ColourReadings.letter_eq : R.letter hK = (pullAlongMap hF _).obj (R₀.letter hK) :=
  (Functor.congr_obj (hR _) _).symm

/-- Tuples of colours of readings that are inverse images. -/
theorem ColourReadings.letters_eq : R.letters hT s = (pullAlongMap hF _).obj (R₀.letters hT s) :=
  (Functor.congr_obj (hR _) _).symm

/-- Products of colours of readings that are inverse images. -/
theorem ColourReadings.joined_heq : R.joined hT hK ha ≍
    (pullAlongMap (hlift := hlift) (hfac := hfac) hF _).map (R₀.joined hT hK ha) := by
  have key : ∀ {ρ : Operation HeckeActionOperad.toFinPtd.{u + 1}} {x y : BaseChange
      (RootTuple.operator ρ) (BaseChange.toBase PlainOperator.colours P ⋙ PlainOperator.toHecke)}
      (b : x ⟶ y) {z z'} (h : (R.read ρ).obj y = z) (h' : (R₀.read ρ).obj y = z'),
        (R.read ρ).map b ≫ eqToHom h ≍
          (pullAlongMap (hlift := hlift) (hfac := hfac) hF ρ).map
            ((R₀.read ρ).map b ≫ eqToHom h') := by
    rintro ρ x y b _ _ rfl rfl
    rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.comp_id]
    exact Functor.hcongr_hom (hR ρ).symm b
  exact key _ _ _

/-- **Products of colours are universal on a part** of the chains by which the colours act in turn,
if they are so on all chains and the product vanishes off the part. -/
theorem ColourReadings.isUniversalOn_joined {U V : ClassicalPrestack k}
    {j : U.toBasedCategory ⥤ᵇ
      (imagedPrestack q hlift hfac (joinedAction s).toOperationObj).toBasedCategory}
    {t : V.toBasedCategory ⥤ᵇ
      (imagedPrestack q hlift hfac (mapOperation (heckeMap n)).toOperationObj).toBasedCategory}
    {r : U.toBasedCategory ⥤ᵇ V.toBasedCategory}
    (w : j.comp (imagedAlong (ModuleOperation.toOperation.map (toOneStep s))) = r.comp t)
    (w' : (j.comp (imagedMap (hlift := hlift) (hfac := hfac) (hlift' := hlift') (hfac' := hfac')
        hF _)).comp (imagedAlong (ModuleOperation.toOperation.map (toOneStep s))) =
      r.comp (t.comp (imagedMap hF _)))
    (hu : LanglandsSpectral.IsUniversalOver (imagedIndex hlift' hfac' _)
      (imagedIndex hlift' hfac' _) (pullImaged (ModuleOperation.toOperation.map (toOneStep s)))
      ((RootTuple.part _).map ((RootTuple.along (toJoined s)).map
        (RootTuple.operation (joinedColours s)))) (𝟙 _) (R₀.joined hT hK ha))
    (hb : Prestack.IsUniversallyLeftAdjointable (deRhamMap (imagedAlong (p := p) (hlift := hlift')
      (hfac := hfac') (ModuleOperation.toOperation.map (toOneStep s)))))
    (hE : IsEmbeddedPart (pairLift (j.comp (imagedMap (hlift' := hlift') (hfac' := hfac') hF _)) r
      (eqToHom w')))
    (hP : IsSeenAtFields (fiberProduct (imagedAlong (p := p) (hlift := hlift') (hfac := hfac')
      (ModuleOperation.toOperation.map (toOneStep s))) (t.comp (imagedMap hF _))))
    (hM : ∀ {M : sheafColours (imagedPrestack p hlift' hfac' _).deRham}
      (m : R₀.letters hT s ⟶ ((valueColours _).obj M).1), IsUniversalArrow (valuePositions _) m →
        (valuePositions _).IsHomLift ((RootTuple.part _).map ((RootTuple.along (toJoined s)).map
          (RootTuple.operation (joinedColours s)))) m →
        ∀ y ∈ pointsOff (pairLift (j.comp (imagedMap (hlift' := hlift') (hfac' := hfac') hF _)) r
          (eqToHom w')), IsField ((fiberProduct _ _).p.obj y) → VanishesAt (toSkeleton M) y.fst) :
    IsUniversalOn w ((RootTuple.part _).map ((RootTuple.along (toJoined s)).map
      (RootTuple.operation (joinedColours s)))) (R.joined hT hK ha) :=
  isUniversalOn_of_strictSquare w w' (RootTuple.part_output (joinedColours s))
    (R₀.isHomLift_joined hT hK ha) hu hb hE hP hM (ColourReadings.letters_eq hR hT)
    (ColourReadings.letter_eq hR hK) (ColourReadings.joined_heq hR hT hK ha)

end Colours

end SatakeTheory.MainEquivalence

end
