import Canon.Lemmas.MainEquivalence.Families.Proofs.RestrictedTuples
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ActingClasses
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ProductComparisons

/-!
# Colours that are trivial on a part of the chains

Let two colours go to one colour.  On a part of the chains this arrow may be read as the tensor
product of the two colours, and one of them may be the unit there.  Then comparisons of the two
colours with the same product are equal at the other one, if they are so at the unit.

## Main definitions and results

* `CategoryTheory.MonoidalCategory.eq_of_tensorHom_eq`, `InfinityCat.Operators.eq_of_comp_eq`: units
  cancel.
* `SatakeTheory.MainEquivalence.ColourComparison.acting`: comparisons of colours that act on the
  module.
* `SatakeTheory.MainEquivalence.ColourComparison.restrict_acting_eq`: comparisons with the same
  product.
-/

universe w v u

open CategoryTheory MonoidalCategory InfinityCat DerivedGeometry LanglandsStatement
  LanglandsStatement.HeckeActionOperad SatakeTheory.CoarseFunctor
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open InfinityCat.Operators (IsUniversalArrow isOperatorCategory_homotopyIndex Colours
  isUniversalArrow_of_isStronglyCocartesian ofSymMon)
open SatakeTheory.ModuleFibre (mapOperation)

noncomputable section

/-- **Units cancel**: maps are determined by their tensor product with a fixed isomorphism from a
unit. -/
theorem CategoryTheory.MonoidalCategory.eq_of_tensorHom_eq {C : Type*} [Category* C]
    [MonoidalCategory C] {x x' b b' : C} (i : b ≅ 𝟙_ C) {f g : x ⟶ x'} {r : b ⟶ b'} [IsIso r]
    (h : f ⊗ₘ r = g ⊗ₘ r) : f = g := by
  have h₁ : f ▷ b = g ▷ b := by
    rw [tensorHom_def, tensorHom_def] at h
    exact (cancel_mono _).1 h
  have h₂ : f ▷ 𝟙_ C = g ▷ 𝟙_ C := by
    rw [← cancel_epi (x ◁ i.hom), whisker_exchange, whisker_exchange, h₁]
  exact (cancel_epi (ρ_ x).hom).1 ((rightUnitor_naturality f).symm.trans
    ((congrArg (· ≫ _) h₂).trans (rightUnitor_naturality g)))

namespace InfinityCat.Operators

variable {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}} (hP : IsOperatorCategory P)

/-- The positions that an operation forgets. -/
theorem selection_eq_none_iff {a : E} {x : Colour P} {g : a ⟶ x.1} {m n : FinPtd.{w}} {α : m ⟶ n}
    (hg : P.IsHomLift α g) (k) : selection g k = none ↔
      α (Fin.cast (congrArg FinPtd.card (IsHomLift.domain_eq P α g)) k) = none := by
  obtain ⟨x, hx⟩ := x
  obtain rfl := IsHomLift.domain_eq P α g
  obtain rfl : n = FinPtd.of.{w} 1 := (IsHomLift.codomain_eq P α g).symm.trans hx
  have e : selection (x := (⟨x, hx⟩ : Colour P)) g = α :=
    ((IsHomLift.fac P α g).trans ((congrArg (· ≫ _) (eqToHom_refl _ _)).trans
      (Category.id_comp _))).symm
  exact iff_of_eq (congrArg (· k = none) e)

variable {a a' : E} {x b x' b' z : Colours hP} {p : a ⟶ x.1} {q : a ⟶ b.1} {p' : a' ⟶ x'.1}
  {q' : a' ⟶ b'.1} {m : a' ⟶ z.1} {c d e f : FinPtd.{w}} {φ : c ⟶ d} {ψ : c ⟶ e} {ψ' : c ⟶ f}

/-- **Units cancel**: maps of pairs with a fixed isomorphism from a unit as one component are
determined by the maps to the tensor product. -/
theorem eq_of_comp_eq (hp : P.IsStronglyCocartesian ψ p) (hq : P.IsStronglyCocartesian ψ' q)
    (hp' : P.IsStronglyCocartesian ψ p') (hq' : P.IsStronglyCocartesian ψ' q')
    (hm : P.IsStronglyCocartesian φ m) (hφ : ∀ k, φ k ≠ none) (hψ : ∀ k, ψ k = none ↔ ψ' k ≠ none)
    (i : b ≅ 𝟙_ _) {r : b ⟶ b'} [IsIso r] {g h : a ⟶ a'} {s t : x ⟶ x'} (hg : g ≫ p' = p ≫ s.1)
    (hg' : g ≫ q' = q ≫ r.1) (hh : h ≫ p' = p ≫ t.1) (hh' : h ≫ q' = q ≫ r.1)
    (he : g ≫ m = h ≫ m) : s = t := by
  have hd {a : E} {x b : Colours hP} {p : a ⟶ x.1} {q : a ⟶ b.1} (hp : P.IsHomLift ψ p)
      (hq : P.IsHomLift ψ' q) : Disjoint (selection p) (selection q) := fun k => by
    rw [selection_eq_none_iff hp, selection_eq_none_iff hq, hψ]
    exact (em _).symm
  have hu {a : E} {x b z : Colours hP} {p : a ⟶ x.1} {q : a ⟶ b.1} {m : a ⟶ z.1}
      (hp : P.IsHomLift ψ p) (hq : P.IsHomLift ψ' q) (hm : P.IsHomLift φ m) :
      union (selection p) (selection q) = selection m := funext fun k => by
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1
      ((not_congr (selection_eq_none_iff hm k)).2 (hφ _))
    have h : union (selection p) (selection q) k ≠ none := fun e => by
      obtain ⟨e₁, e₂⟩ := Option.or_eq_none_iff.1 e
      exact (hψ _).1 ((selection_eq_none_iff hp k).1 e₁) ((selection_eq_none_iff hq k).1 e₂)
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 h
    rw [hi, hj, Subsingleton.elim (α := Fin 1) j i]
  have H := hd hp.toIsHomLift hq.toIsHomLift
  have H' := hd hp'.toIsHomLift hq'.toIsHomLift
  let u : x' ⊗ b' ≅ z := descIso (P := P) (isUniversalArrow_combine hP H'
    (isUniversalArrow_of_isStronglyCocartesian hp') (isUniversalArrow_of_isStronglyCocartesian hq'))
    (isUniversalArrow_of_isStronglyCocartesian hm) ((selection_combine hP p' q' H').trans
      (hu hp'.toIsHomLift hq'.toIsHomLift hm.toIsHomLift))
  have hu' : combine hP p' q' H' ≫ u.hom.1 = m := fac_descIso
  have key {g : a ⟶ a'} {s : x ⟶ x'} (hg : g ≫ p' = p ≫ s.1) (hg' : g ≫ q' = q ≫ r.1) :
      combine hP p q H ≫ (s ⊗ₘ r).1 = g ≫ combine hP p' q' H' :=
    (combine_tensorMap hP p q H s r).trans ((combine_congr hP hg.symm hg'.symm _).trans
      (comp_combine hP g p' q' H').symm)
  let w : (x' ⊗ b' : Colours hP).1 ≅ z.1 :=
    (Functor.Fiber.fiberInclusion (p := P) (S := FinPtd.of.{w} 1)).mapIso u
  have hw {g : a ⟶ a'} : (g ≫ combine hP p' q' H') ≫ w.hom = g ≫ m :=
    (Category.assoc _ _ _).trans (congrArg (g ≫ ·) hu')
  refine eq_of_tensorHom_eq i (r := r) (colourHom_ext (P := P) (isUniversalArrow_combine hP H
    (isUniversalArrow_of_isStronglyCocartesian hp) (isUniversalArrow_of_isStronglyCocartesian hq))
      ?_)
  exact (key hg hg').trans (((cancel_mono w.hom).1 (hw.trans (he.trans hw.symm))).trans
    (key hh hh').symm)

end InfinityCat.Operators

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- **Restrictions keep universal arrows.** -/
theorem isStronglyCocartesian_restrictImaged {O : Type (u + 1)} [Category.{0} O]
    {π : O ⥤ FinPtd.{u + 1}} {Q : Type (u + 1)} [Category.{u} Q]
    {q : Q ⥤ Operation π × CommAlgCat.{u} k}
    {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
      ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
    {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
      q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g} {ρ : Operation π}
    {S : ClassicalPrestack k}
    {J : S.toBasedCategory ⥤ᵇ (imagedPrestack q hlift hfac ρ).toBasedCategory}
    {a b : FinPtd.{u + 1}} {f : a ⟶ b}
    {x y : ((SSet.truncation 2).obj (ImagedTuples hlift hfac ρ)).HomotopyCategory} {φ : x ⟶ y}
    (h : (imagedIndex hlift hfac ρ).IsStronglyCocartesian f φ) :
    (valuePositions S.deRham).IsStronglyCocartesian f ((restrictImaged J).map φ) :=
  ((ofSymMon (isSymmetricMonoidalFunctor_pullValues (deRhamMap J))).preservesUniversal _
    (isUniversalArrow_of_isStronglyCocartesian h)).isStronglyCocartesian
      (isHomLift_restrictImaged h.toIsHomLift)

namespace ColourComparison

variable {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳₁ 𝒳₂ : Type*} [Category* 𝒳₁] [Category* 𝒳₂] {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}}
  {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}} {R₁ : ColourReadings hlift hfac P₁}
  {R₂ : ColourReadings hlift hfac P₂} {T₁ K₁ : 𝒳₁} {T₂ K₂ : 𝒳₂}

/-- **Comparisons of colours that act on the module**, at the chains of the operation. -/
abbrev acting (c : ColourComparison R₁ R₂ K₁ K₂) {A : PlainOperator.{u + 1}}
    {Z : HeckeActionOperad.{u + 1}} (p : A.operator ⟶ Z) {i : Fin A.points.index.card}
    (hi : (p.act i).isSome) (h₁ : P₁.obj K₁ = A.points) (h₂ : P₂.obj K₂ = A.points) :
    R₁.acting p hi h₁ ⟶ R₂.acting p hi h₂ :=
  (c.app h₁ h₂).app (ρ := (mapOperation p).toOperationObj) rfl
    (RootTuple.single (toActingColour p hi)) rfl rfl

variable {C : FactorisationOperad.{u + 1}} {n : ℕ} {s : C ⟶ (heckeObject n).points}
  (hs : ∀ i, s.index i = some (0 : Fin 1)) {i j : Fin C.index.card} (hij : i ≠ j)
  (hC : ∀ x, x = i ∨ x = j) {S : ClassicalPrestack k}
  {J : S.toBasedCategory ⥤ᵇ
    (imagedPrestack q hlift hfac (joinedAction s).toOperationObj).toBasedCategory}
  {p p' : ColourComparison R₁ R₂ T₁ T₂} {d : ColourComparison R₁ R₂ K₁ K₂} {a₁ : T₁ ⟶ K₁}
  {a₂ : T₂ ⟶ K₂} (h : p.Commutes d a₁ a₂) (h' : p'.Commutes d a₁ a₂) (h₁ : P₁.obj T₁ = C)
  (h₂ : P₂.obj T₂ = C) (k₁ : P₁.obj K₁ = (heckeObject n).points)
  (k₂ : P₂.obj K₂ = (heckeObject n).points) (e₁ : P₁.IsHomLift s a₁) (e₂ : P₂.IsHomLift s a₂)
  (hu : IsUniversalArrow (valuePositions S.deRham) ((restrictImaged J).map (R₂.joined h₂ k₂ e₂)))
  {hi : ((joinedAction s).hom.act i).isSome} {hj : ((joinedAction s).hom.act j).isSome}

include hs hij hC h h' k₁ e₁ hu in
/-- **Comparisons of two colours with the same product** are equal at one of them, on a part of the
chains where the product is the tensor product and the other colour is the unit, if they are equal
at that colour. -/
theorem restrict_acting_eq (hR₁ : R₁.KeepsSelections) (hR₂ : R₂.KeepsSelections)
    (hj₀ : (restrictImaged J).map (p.acting (A := ⟨C, 0⟩) (joinedAction s).hom hj h₁ h₂) =
      (restrictImaged J).map (p'.acting (A := ⟨C, 0⟩) (joinedAction s).hom hj h₁ h₂))
    (hj₁ : IsIso ((restrictImaged J).map (p.acting (A := ⟨C, 0⟩) (joinedAction s).hom hj h₁ h₂)))
    {U : ClassicalPrestack k} {Φ : S.toBasedCategory ⥤ᵇ U.toBasedCategory}
    (hj₂ : IsClassOf Φ
      ((restrictImaged J).obj (R₁.acting (A := ⟨C, 0⟩) (joinedAction s).hom hj h₁)) 1) :
    (restrictImaged J).map (p.acting (A := ⟨C, 0⟩) (joinedAction s).hom hi h₁ h₂) =
      (restrictImaged J).map (p'.acting (A := ⟨C, 0⟩) (joinedAction s).hom hi h₁ h₂) := by
  obtain ⟨a, b, ha, hb, hab, hφ⟩ := exists_selectLetters hs hij hC hi hj
  let P := valuePositions S.deRham
  have hP : InfinityCat.Operators.IsOperatorCategory P := isOperatorCategory_homotopyIndex _
  have E := (ofSymMon (isSymmetricMonoidalFunctor_pullValues (deRhamMap J))).over_eq
  have hO {x : ((SSet.truncation 2).obj (ImagedTuples hlift hfac
      (joinedAction s).toOperationObj)).HomotopyCategory}
      (hx : (imagedIndex hlift hfac _).obj x = FinPtd.of 1) :
      P.obj ((restrictImaged J).obj x) = FinPtd.of 1 := (Functor.congr_obj E _).trans hx
  have o₁ {l} (hl : ((joinedAction s).hom.act l).isSome) :=
    hO (R₁.acting_index (A := ⟨C, 0⟩) (joinedAction s).hom hl h₁)
  have o₂ {l} (hl : ((joinedAction s).hom.act l).isSome) :=
    hO (R₂.acting_index (A := ⟨C, 0⟩) (joinedAction s).hom hl h₂)
  let x : Colours hP := ⟨_, o₁ hi⟩
  let x' : Colours hP := ⟨_, o₂ hi⟩
  let y : Colours hP := ⟨_, o₁ hj⟩
  let y' : Colours hP := ⟨_, o₂ hj⟩
  let z : Colours hP := ⟨(restrictImaged J).obj
    ((pullImaged (ModuleOperation.toOperation.map (toOneStep s))).obj (R₂.letter k₂)),
      hO ((Functor.congr_obj (pullImaged_index _) _).trans
        (R₂.acting_index (A := ⟨_, 0⟩) (heckeMap n) (i := (0 : Fin 1)) rfl k₂))⟩
  have l {p : ColourComparison R₁ R₂ T₁ T₂} {l} (hl : ((joinedAction s).hom.act l).isSome) :
      P.IsHomLift (𝟙 (FinPtd.of 1)) ((restrictImaged J).map
        (p.acting (A := ⟨C, 0⟩) (joinedAction s).hom hl h₁ h₂)) := by
    have h₀ := isHomLift_restrictImaged (j := J) ((p.app (X := ⟨C, 0⟩) h₁ h₂).isHomLift
      (ρ := (joinedAction s).toOperationObj) rfl
        (RootTuple.single (toActingColour (joinedAction s).hom hl)) rfl rfl)
    exact part_single_eq (toActingColour (joinedAction s).hom hl) ▸ h₀
  have f₁ {l} {hl : ((joinedAction s).hom.act l).isSome}
      {c : (RootTuple.along (toJoined s)).obj (RootTuple.inputs (joinedColours s)) ⟶
        RootTuple.single (toActingColour (joinedAction s).hom hl)}
      (hc : (RootTuple.operator _).map c = 𝟙 _) :=
    isStronglyCocartesian_restrictImaged (J := J)
      (hR₁ (x := ColourReadings.alone h₁) c rfl rfl (hc ▸ IsHomLift.id rfl))
  have f₂ {l} {hl : ((joinedAction s).hom.act l).isSome}
      {c : (RootTuple.along (toJoined s)).obj (RootTuple.inputs (joinedColours s)) ⟶
        RootTuple.single (toActingColour (joinedAction s).hom hl)}
      (hc : (RootTuple.operator _).map c = 𝟙 _) :=
    isStronglyCocartesian_restrictImaged (J := J)
      (hR₂ (x := ColourReadings.alone h₂) c rfl rfl (hc ▸ IsHomLift.id rfl))
  have g {p : ColourComparison R₁ R₂ T₁ T₂} {l} {hl : ((joinedAction s).hom.act l).isSome}
      {c : (RootTuple.along (toJoined s)).obj (RootTuple.inputs (joinedColours s)) ⟶
        RootTuple.single (toActingColour (joinedAction s).hom hl)}
      (hc : (RootTuple.operator _).map c = 𝟙 _) :=
    ((restrictImaged J).map_comp _ _).symm.trans ((congrArg (restrictImaged J).map
      ((p.app (X := ⟨C, 0⟩) h₁ h₂).naturality (ρ := (joinedAction s).toOperationObj) rfl c rfl rfl
        rfl rfl (hc ▸ IsHomLift.id rfl) (hc ▸ IsHomLift.id rfl)).symm).trans
          ((restrictImaged J).map_comp _ _))
  obtain ⟨N, ⟨i₀⟩, hN⟩ := hj₂
  obtain ⟨i₁⟩ : Nonempty (N ≅ 𝟙_ _) := toSkeleton_eq_toSkeleton_iff.1 (hN.trans (map_one _))
  let i₂ : y ≅ (valueColours S.deRham).obj N :=
    ⟨⟨i₀.hom, isHomLift_id_of_iso i₀ (o₁ hj) ((valueColours _).obj N).2⟩,
      ⟨i₀.inv, isHomLift_id_of_iso i₀.symm ((valueColours _).obj N).2 (o₁ hj)⟩,
        Subtype.ext i₀.hom_inv_id, Subtype.ext i₀.inv_hom_id⟩
  let r : y ⟶ y' := ⟨_, l (p := p) hj⟩
  have hr : IsIso r := ⟨⟨_, isHomLift_id_of_iso (asIso r.1).symm (o₂ hj) (o₁ hj)⟩,
    Subtype.ext (IsIso.hom_inv_id r.1), Subtype.ext (IsIso.inv_hom_id r.1)⟩
  have e := ((restrictImaged J).map_comp (p.letters s h₁ h₂) (R₂.joined h₂ k₂ e₂)).symm.trans
    ((congrArg (restrictImaged J).map ((h.joined_comp_map h₁ h₂ k₁ k₂ e₁ e₂).symm.trans
      (h'.joined_comp_map h₁ h₂ k₁ k₂ e₁ e₂))).trans ((restrictImaged J).map_comp _ _))
  exact congrArg Subtype.val (InfinityCat.Operators.eq_of_comp_eq hP (x := x) (b := y) (x' := x')
    (b' := y') (z := z) (f₁ ha) (f₁ hb) (f₂ ha) (f₂ hb)
    (hu.isStronglyCocartesian (isHomLift_restrictImaged (R₂.isHomLift_joined h₂ k₂ e₂))) hφ hab
    (i₂ ≪≫ (valueColours S.deRham).mapIso i₁ ≪≫
      (Functor.Monoidal.εIso (valueColours S.deRham)).symm) (r := r)
    (s := ⟨_, l (p := p) hi⟩) (t := ⟨_, l (p := p') hi⟩) (g ha) (g hb) (g ha)
    ((g hb).trans (congrArg (_ ≫ ·) hj₀.symm)) e)

end ColourComparison

end SatakeTheory.MainEquivalence

end
