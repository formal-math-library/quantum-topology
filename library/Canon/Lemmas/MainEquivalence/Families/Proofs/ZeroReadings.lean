import Canon.Lemmas.MainEquivalence.Families.Proofs.PairedComparisons

/-!
# Objects that are read as zero

A tuple of sheaves in one position is zero if its sheaf is.  Then maps to it are determined by the
map of positions.  An object with one endomorphism is read as zero at the identity of its position
if its maps are given by their readings, and so is every object at a position where it is read as
such an object.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsZeroTuple`: tuples that are zero.
* `SatakeTheory.MainEquivalence.IsZeroTuple.eq_of_map_eq`: maps to them.
* `SatakeTheory.MainEquivalence.ImagedReadings.ReadsMaps.isZeroTuple`: objects with one endomorphism.
* `SatakeTheory.MainEquivalence.isZeroTuple_single`: objects beside a module that is read as zero.
-/

universe u

open CategoryTheory Limits InfinityCat InfinityCat.Operators DerivedGeometry LanglandsSpectral SSet
open InfinityCat.SegalFibration (mapHo)
open CategoryTheory.Functor (BaseChange)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Tuples

variable {k : Type u} [Field k] [CharZero k] {X Y : Prestack k}

/-- **A tuple in one position is zero** if its sheaf is. -/
def IsZeroTuple (w : ((truncation 2).obj (valueTensor Y).total).HomotopyCategory) : Prop :=
  ∃ N : sheafColours Y, IsZero N ∧ Nonempty (w ≅ ((valueColours Y).obj N).1)

variable {w : ((truncation 2).obj (valueTensor Y).total).HomotopyCategory}

theorem IsZeroTuple.of_iso {w' : ((truncation 2).obj (valueTensor Y).total).HomotopyCategory}
    (h : IsZeroTuple w) (i : w' ≅ w) : IsZeroTuple w' :=
  have ⟨N, hN, ⟨j⟩⟩ := h
  ⟨N, hN, ⟨i ≪≫ j⟩⟩

/-- Inverse images of zero are zero. -/
theorem IsZeroTuple.pull (h : IsZeroTuple w) (φ : X ⟶ Y) :
    IsZeroTuple ((mapHo (pullValues φ)).obj w) :=
  have ⟨N, hN, ⟨i⟩⟩ := h
  ⟨_, Tori.isZero_colourPullback φ hN, ⟨(mapHo (pullValues φ)).mapIso i ≪≫
    eqToIso (Functor.congr_obj (sheafValues_pull φ) N).symm⟩⟩

/-- **Maps to zero** are determined by the map of positions. -/
theorem IsZeroTuple.eq_of_map_eq (h : IsZeroTuple w)
    {b : ((truncation 2).obj (valueTensor Y).total).HomotopyCategory} {f g : b ⟶ w}
    (hfg : (valuePositions Y).map f = (valuePositions Y).map g) : f = g := by
  obtain ⟨N, hN, ⟨j⟩⟩ := h
  let P := valuePositions Y
  let V := (valueColours Y).obj N
  let ψ : P.obj b ⟶ FinPtd.of 1 := P.map (f ≫ j.hom) ≫ eqToHom V.2
  have hf : P.IsHomLift ψ (f ≫ j.hom) := IsHomLift.of_fac' _ _ _ rfl V.2 (by simp [ψ])
  have hg : P.IsHomLift ψ (g ≫ j.hom) := IsHomLift.of_fac' _ _ _ rfl V.2 (by simp [ψ, P, hfg])
  obtain ⟨c, l, hl⟩ := (isOperatorCategory_homotopyIndex (valueTensor Y)).exists_lift b ψ
  obtain ⟨f', ⟨hf', ef⟩, -⟩ := Functor.IsStronglyCocartesian.universal_property P ψ l (𝟙 _) ψ
    (Category.comp_id ψ).symm (f ≫ j.hom)
  obtain ⟨g', ⟨hg', eg⟩, -⟩ := Functor.IsStronglyCocartesian.universal_property P ψ l (𝟙 _) ψ
    (Category.comp_id ψ).symm (g ≫ j.hom)
  let c' : Colour (valuePositions Y) := ⟨c, IsHomLift.codomain_eq P ψ l⟩
  have key : ∀ u v : c' ⟶ V, u = v := fun u v => by
    let i := (valueColours Y).objObjPreimageIso c'
    obtain ⟨u', hu⟩ := (valueColours Y).map_surjective (i.hom ≫ u)
    obtain ⟨v', hv⟩ := (valueColours Y).map_surjective (i.hom ≫ v)
    exact (Iso.cancel_iso_hom_left i u v).1 (by rw [← hu, ← hv, hN.eq_of_tgt u' v'])
  refine (cancel_mono j.hom).1 (ef.symm.trans (Eq.trans ?_ eg))
  exact congrArg (l ≫ ·) (congrArg Subtype.val (key ⟨f', hf'⟩ ⟨g', hg'⟩))

/-- A tuple in one position is zero if it has one endomorphism. -/
theorem isZeroTuple_of_end (hw : (valuePositions Y).obj w = FinPtd.of 1)
    (h : ∀ g : w ⟶ w, (valuePositions Y).IsHomLift (𝟙 (FinPtd.of 1)) g → g = 𝟙 w) :
    IsZeroTuple w := by
  let V : Colour (valuePositions Y) := ⟨w, hw⟩
  let N := (valueColours Y).objPreimage V
  let i : (valueColours Y).obj N ≅ V := (valueColours Y).objObjPreimageIso V
  have key (u : N ⟶ N) : u = 𝟙 N := (valueColours Y).map_injective (by
    have h₁ : i.inv ≫ (valueColours Y).map u ≫ i.hom = 𝟙 V := Subtype.ext (h _ (Subtype.prop _))
    refine (Iso.cancel_iso_hom_right _ _ i).1 (((Iso.inv_comp_eq i).1 h₁).trans ?_)
    exact (Category.comp_id i.hom).trans ((Category.id_comp i.hom).symm.trans
      (congrArg (· ≫ i.hom) ((valueColours Y).map_id N).symm)))
  obtain ⟨Z, hZ⟩ := (Tori.hasZeroObject_sheafColours Y).zero
  exact ⟨N, hZ.of_iso ⟨hZ.from_ N, hZ.to_ N, key _, hZ.eq_of_src _ _⟩,
    ⟨(Functor.Fiber.fiberInclusion.mapIso i).symm⟩⟩

end Tuples

section Readings

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ O} {R : ImagedReadings hlift hfac P} {t : O}
  {r : Fin (π.obj t).card} {o : 𝒴}

/-- **Objects with one endomorphism are read as zero** at the identity of a position. -/
theorem ImagedReadings.ReadsMaps.isZeroTuple (hR : R.ReadsMaps r o o) (ho : P.obj o = t)
    (he : ∀ b : o ⟶ o, P.IsHomLift (𝟙 t) b → b = 𝟙 o) :
    IsZeroTuple ((R.read (Operation.identity t r)).obj
      ⟨RootTuple.output (Operation.identity t r), o, ho⟩) := by
  have h₁ : (RootTuple.part _).obj (RootTuple.output (Operation.identity t r)) = FinPtd.of 1 :=
    ULift.ext _ _ (PartTuple.card_ofSet_singleton (F := π) r)
  refine isZeroTuple_of_end ((Functor.congr_obj (R.read_index _)
    ⟨RootTuple.output (Operation.identity t r), o, ho⟩).trans h₁) fun g hg => ?_
  obtain ⟨b, ⟨hb, rfl⟩, -⟩ := hR ho ho g (h₁ ▸ hg)
  obtain rfl := he b hb
  exact (R.read _).map_id _

variable {X : O} {m : Fin (π.obj X).card} {φ : X ⟶ t} {A : 𝒴} {a : A ⟶ o}

/-- **Objects beside a module that is read as zero** are read as zero at its position. -/
theorem isZeroTuple_single (hm : ∀ i, InfinityCat.positionMap π φ i = some r ↔ i = m)
    (ha : P.IsHomLift φ a) (h₁ : P.obj A = X) (h₂ : P.obj o = t)
    (hc : (imagedIndex hlift hfac (operationAt φ r)).IsStronglyCocartesian
      ((RootTuple.part _).map (RootTuple.operation (operationAt φ r)))
        ((R.read _).map (⟨RootTuple.operation (operationAt φ r), a, ha⟩ :
          (⟨_, A, h₁⟩ : BaseChange _ P) ⟶ ⟨_, o, h₂⟩)))
    (hE : (pullImaged (hlift := hlift) (hfac := hfac)
      (toFirst (Category.id_comp φ) ((hm m).2 rfl))).Faithful)
    (ho : IsZeroTuple ((R.read (Operation.identity t r)).obj ⟨RootTuple.output _, o, h₂⟩))
    {ρ : Operation π} (u : ρ ⟶ Operation.identity X m) :
    IsZeroTuple ((R.read ρ).obj ⟨RootTuple.single u, A, h₁⟩) := by
  have H : ReadsPair R ⊥ φ m r (𝟙 A) a :=
    { isHomLift_left := IsHomLift.id h₁
      isHomLift_right := ha
      isIso := fun h => h.elim
      eq_of_map_eq := fun h => h.elim
      isStronglyCocartesian := fun _ _ => hc }
  let v : operationAt φ r ⟶ Operation.identity X m := toFirst (Category.id_comp φ) ((hm m).2 rfl)
  let g : RootTuple.single v ⟶ RootTuple.single (toOutput φ r) :=
    RootTuple.singleMap φ (fun j => (hm j).1) (Category.id_comp φ) (Category.comp_id φ)
  have i := H.isIso_right hm g rfl h₁ h₂ ha
  have h₀ : IsZeroTuple ((R.read _).obj ⟨RootTuple.single v, A, h₁⟩) := by
    refine IsZeroTuple.of_iso ?_ (@asIso _ _ _ _ _ i)
    rw [R.read_single h₂ (toOutput φ r)]
    exact ho.pull _
  have h₃ : (RootTuple.part _).obj (RootTuple.output (Operation.identity X m)) = FinPtd.of 1 :=
    ULift.ext _ _ (PartTuple.card_ofSet_singleton (F := π) m)
  rw [R.read_single h₁ u]
  refine IsZeroTuple.pull ?_ _
  refine isZeroTuple_of_end ((Functor.congr_obj (R.read_index _)
    ⟨RootTuple.output (Operation.identity X m), A, h₁⟩).trans h₃) fun e he => ?_
  refine (pullImaged v).map_injective ?_
  rw [R.read_single h₁ v] at h₀
  have h₄ : (imagedIndex hlift hfac _).IsHomLift (𝟙 (FinPtd.of 1)) ((pullImaged v).map e) :=
    (isHomLift_map_iff (pullImaged_index v)).2 he
  have h₅ : (imagedIndex hlift hfac _).IsHomLift (𝟙 (FinPtd.of 1))
      ((pullImaged v).map (𝟙 ((R.read (Operation.identity X m)).obj
        ⟨RootTuple.output (Operation.identity X m), A, h₁⟩))) :=
    (isHomLift_map_iff (pullImaged_index v)).2 (IsHomLift.id ((Functor.congr_obj
      (R.read_index _) ⟨RootTuple.output (Operation.identity X m), A, h₁⟩).trans h₃))
  exact h₀.eq_of_map_eq ((IsHomLift.fac' _ (𝟙 (FinPtd.of 1)) _).trans
    (IsHomLift.fac' _ (𝟙 (FinPtd.of 1)) _).symm)

end Readings

end SatakeTheory.MainEquivalence

end
