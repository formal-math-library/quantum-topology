import Canon.Lemmas.SatakeTheory.Existence.Duals.RigidFamily

/-!
# Sums of joins of values

Let a functor of one label have values in a category whose fibres are triangulated categories with
strata.  The objects that are made from joins of its values by sums, extensions and negative shifts
form a class that is closed under joining values after its objects, as soon as this is exact and
preserves sums.  So they are the strata of the objects of a rigid class.

## Main definitions and results

* `SatakeTheory.MadeFrom`: objects made by sums, extensions and negative shifts.
* `SatakeTheory.OneLabelFunctor.IsMadeFromJoins`: objects made from joins of values.
* `SatakeTheory.OneLabelFunctor.isStratumClass_isMadeFromJoins`: they form a class of strata.
-/

universe t w v₁ u₁ v₂ u₂ v' u'

open CategoryTheory Limits MonoidalCategory Pretriangulated InfinityCat LanglandsStatement
  FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

section MadeFrom

variable {D : Type u₁} [Category.{v₁} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {E : Type u₂} [Category.{v₂} E] [HasZeroObject E] [HasShift E ℤ] [Preadditive E]
  [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]

/-- The objects made from those of a class by sums, extensions and negative shifts. -/
inductive MadeFrom (𝒬 : ObjectProperty D) : ObjectProperty D
  | of {A : D} (hA : 𝒬 A) : MadeFrom 𝒬 A
  | of_isZero {A : D} (hA : IsZero A) : MadeFrom 𝒬 A
  | of_triangle {A B C : D} {f : A ⟶ B} {g : B ⟶ C} {δ : C ⟶ A⟦(1 : ℤ)⟧}
      (hT : Triangle.mk f g δ ∈ distTriang D) (hA : MadeFrom 𝒬 A) (hC : MadeFrom 𝒬 C) :
      MadeFrom 𝒬 B
  | shift {A : D} (hA : MadeFrom 𝒬 A) : MadeFrom 𝒬 (A⟦(-1 : ℤ)⟧)
  | sum {J : Type t} {B : Discrete J ⥤ D} {c : Cocone B} (hc : IsColimit c)
      (hB : ∀ j, MadeFrom 𝒬 (B.obj j)) : MadeFrom 𝒬 c.pt

namespace MadeFrom

variable {𝒬 : ObjectProperty D}

/-- Isomorphic objects. -/
theorem of_iso {A B : D} (i : A ≅ B) (hA : MadeFrom.{t} 𝒬 A) : MadeFrom.{t} 𝒬 B := by
  obtain ⟨C, g, δ, h⟩ := distinguished_cocone_triangle i.hom
  exact .of_triangle h hA (.of_isZero (Triangle.isZero₃_of_isIso₁ _ h i.isIso_hom))

/-- A class that is closed under sums, extensions and negative shifts holds what is made from its
objects. -/
theorem le {𝒞 : ObjectProperty D} (h𝒬 : 𝒬 ≤ 𝒞) (h₀ : ∀ {A}, IsZero A → 𝒞 A)
    (h₁ : ∀ {A B C : D} {f : A ⟶ B} {g : B ⟶ C} {δ : C ⟶ A⟦(1 : ℤ)⟧},
      Triangle.mk f g δ ∈ distTriang D → 𝒞 A → 𝒞 C → 𝒞 B)
    (h₂ : ∀ {A}, 𝒞 A → 𝒞 (A⟦(-1 : ℤ)⟧))
    (h₃ : ∀ {J : Type t} {B : Discrete J ⥤ D} {c : Cocone B}, IsColimit c → (∀ j, 𝒞 (B.obj j)) →
      𝒞 c.pt) {A : D} (hA : MadeFrom.{t} 𝒬 A) : 𝒞 A := by
  induction hA with
  | of hA => exact h𝒬 _ hA
  | of_isZero hA => exact h₀ hA
  | of_triangle hT _ _ hA hC => exact h₁ hT hA hC
  | shift _ hA => exact h₂ hA
  | sum hc _ hB => exact h₃ hc hB

/-- Exact functors that preserve sums keep what is made from a class. -/
theorem map {ℛ : ObjectProperty E} {G : D ⥤ E} (hG : IsExactFunctor G)
    (hG' : ∀ J : Type t, PreservesColimitsOfShape (Discrete J) G)
    (h : ∀ {A}, 𝒬 A → MadeFrom.{t} ℛ (G.obj A)) {A : D} (hA : MadeFrom.{t} 𝒬 A) :
    MadeFrom.{t} ℛ (G.obj A) := by
  refine le (𝒞 := fun A => MadeFrom.{t} ℛ (G.obj A)) (fun A => h) (fun hA => .of_isZero (hG.isZero hA))
    (fun {A B C f g δ} hT hA hC => ?_) (fun {A} hA => ?_) (fun {J B c} hc hB => ?_) hA
  · obtain ⟨δ', h'⟩ := hG _ hT
    exact .of_triangle h' hA hC
  · obtain ⟨i⟩ := hG.nonempty_negShiftIso A
    exact .of_iso i.symm (.shift hA)
  · have := hG' J
    exact .sum (isColimitOfPreserves G hc) hB

end MadeFrom

end MadeFrom

/-- A tuple is known from the tuple with one more step. -/
theorem addStep_injective {X Y : FactorisationOperad.{w}} (h : addStep X = addStep Y) : X = Y := by
  obtain ⟨⟨n⟩, f⟩ := X
  obtain ⟨⟨m⟩, g⟩ := Y
  obtain rfl : n = m := Nat.succ_injective (congrArg (fun Z => Z.index.card) h)
  obtain ⟨-, h'⟩ := FactorisationOperad.mk.inj h
  exact congrArg _ (funext fun i => congrFun (eq_of_heq h') i.succ)

namespace OneLabelFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} {F : OneLabelFunctor C P} {hP : HasTuples P}
  {𝒯 : FactorisationOperad.{w} → Type u'} [∀ X, Category.{v'} (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]
  {T : ∀ {X Y : FactorisationOperad.{w}}, (X ⟶ Y) → 𝒯 X ⥤ 𝒯 Y} {h : HasColourStrata T}

variable (F) in
/-- The joins of values over a tuple. -/
def valueJoins (M : h.stratification.Realisation P) (X : FactorisationOperad.{w}) :
    ObjectProperty (𝒯 X) := fun A =>
  ∃ (p : ℕ) (V : Fin p → C) (f : steps p ⟶ X), F.IsValueJoin V f ((M.incl X).obj A)

variable (F) in
/-- The objects made from joins of values by sums, extensions and negative shifts. -/
def IsMadeFromJoins (M : h.stratification.Realisation P) : ObjectProperty 𝒳 := fun x =>
  ∃ (X : FactorisationOperad.{w}) (A : 𝒯 X) (i : x ≅ (M.incl X).obj A),
    P.IsHomLift (𝟙 X) i.hom ∧ MadeFrom.{t} (F.valueJoins M X) A

variable {M : h.stratification.Realisation P}

/-- The objects of a fibre that are made from joins of values. -/
theorem isMadeFromJoins_incl_iff {X : FactorisationOperad.{w}} {A : 𝒯 X} :
    IsMadeFromJoins.{t} F M ((M.incl X).obj A) ↔ MadeFrom.{t} (F.valueJoins M X) A := by
  refine ⟨fun ⟨Y, B, i, hi, hB⟩ => ?_, fun hA => ⟨X, A, Iso.refl _, ?_, hA⟩⟩
  · obtain rfl : X = Y := (M.obj_incl A).symm.trans (IsHomLift.domain_eq P (𝟙 Y) i.hom)
    have := M.isHomLift (𝟙 A)
    obtain ⟨j, -⟩ := M.exists_iso_of_isStronglyCocartesian _
      (.of_isIso P (𝟙 X) ((M.incl X).map (𝟙 A))) i.hom (.of_isIso P (𝟙 X) i.hom)
    exact .of_iso j.symm hB
  · exact IsHomLift.id (M.obj_incl A)

/-- **Objects made from joins of values form a class of strata** when joining values after objects is
exact and preserves sums. -/
theorem isStratumClass_isMadeFromJoins (hs : F.KeepsColimits.{t} hP M) :
    F.IsStratumClass hP M (IsMadeFromJoins.{t} F M) where
  of_iso {X x y} i hi := fun ⟨Y, A, j, hj, hA⟩ => by
    obtain rfl : X = Y :=
      (IsHomLift.domain_eq P (𝟙 X) i.hom).symm.trans (IsHomLift.domain_eq P (𝟙 Y) j.hom)
    exact ⟨X, A, i.symm ≪≫ j, isHomLift_comp (inferInstance : P.IsHomLift (𝟙 X) i.inv) hj
      (Category.comp_id _).symm, hA⟩
  of_isZero hA := isMadeFromJoins_incl_iff.2 (.of_isZero hA)
  shift hA := isMadeFromJoins_incl_iff.2 (.shift (isMadeFromJoins_incl_iff.1 hA))
  attach {d} hd _ {x y V l m} hx hm := by
    obtain ⟨X, A, i, hi, hA⟩ := hx
    obtain rfl : X = single d := addStep_injective
      ((F.obj_add hP (IsHomLift.domain_eq P (𝟙 X) i.hom) V).symm.trans
        (IsHomLift.domain_eq P (attachStep hd l (Equiv.swap 0 1)) m))
    obtain ⟨G, hG, hG', hm'⟩ := hs hd V l
    obtain ⟨n, hn⟩ := hm' A
    obtain ⟨e, he⟩ := exists_iso_attach M hi hm hn
    refine ⟨_, G.obj A, e, he, hA.map hG hG' fun {B} ⟨p, W, f, hB⟩ => .of ?_⟩
    obtain ⟨W', f', hB'⟩ := hB.attach (hm' B).choose_spec
    exact ⟨_, W', f', hB'⟩

/-- Objects made from joins of values belong to every class that is closed under sums and holds the
joins. -/
theorem mem_of_isMadeFromJoins {𝒞 : ∀ X, ObjectProperty (𝒯 X)} (h𝒞 : IsCoaisle T 𝒞)
    {X : FactorisationOperad.{w}} (hX : F.valueJoins M X ≤ 𝒞 X)
    (hs : ∀ {J : Type t} {B : Discrete J ⥤ 𝒯 X} {c : Cocone B}, IsColimit c →
      (∀ j, 𝒞 X (B.obj j)) → 𝒞 X c.pt) {N : 𝒯 X}
    (hN : IsMadeFromJoins.{t} F M ((M.incl X).obj N)) : 𝒞 X N :=
  (isMadeFromJoins_incl_iff.1 hN).le hX h𝒞.of_isZero h𝒞.of_triangle h𝒞.shift hs

/-- Joins of values are covered by themselves. -/
theorem IsValueJoin.isCoveredByJoins {X : FactorisationOperad.{w}} {p : ℕ} {V : Fin p → C}
    {f : steps p ⟶ X} {J : 𝒯 X} (hJ : F.IsValueJoin V f ((M.incl X).obj J)) :
    F.IsCoveredByJoins M J := fun d g _ N φ hφ => by
  have := hφ (𝟙 J) hJ
  rwa [CategoryTheory.Functor.map_id, Category.id_comp] at this

/-- Sums of objects covered by joins are so, when transport to colours preserves sums. -/
theorem isCoveredByJoins_of_isColimit {X : FactorisationOperad.{w}} {J : Type t}
    (hT : ∀ {d : FactorisationColour.{w}} {g : X ⟶ single d}, IsUnaryMap g →
      PreservesColimitsOfShape (Discrete J) (T g)) {B : Discrete J ⥤ 𝒯 X} {c : Cocone B}
    (hc : IsColimit c) (hB : ∀ j, F.IsCoveredByJoins M (B.obj j)) :
    F.IsCoveredByJoins M c.pt := fun d g hg N φ hφ => by
  have := hT hg
  refine (isColimitOfPreserves (T g) hc).hom_ext fun j => (hB j hg _ fun p V f J' k hJ' => ?_).trans
    comp_zero.symm
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ φ) ((T g).map_comp k (c.ι.app j))).symm.trans (hφ _ hJ'))

end OneLabelFunctor

end SatakeTheory

end
