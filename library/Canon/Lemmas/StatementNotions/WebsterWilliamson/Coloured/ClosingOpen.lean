import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.ClosingMaps

/-!
# Open substacks of sums of line bundles

An open substack of a quotient stack has an inverse image in a sum of line bundles, which is the sum
of the restricted line bundles. If the open substack contains the common zeros of coordinates, then
so does this inverse image.

## Main definitions

* `WebsterWilliamson.QuotientStack.OpenPart.preimage`: the inverse image of an open substack.
* `WebsterWilliamson.QuotientStack.OpenPart.Coordinates.comp`: the inverse image of coordinates.

## Main results

* `WebsterWilliamson.QuotientStack.lineSum.bijective_mapExtAddHom_map`: extensions of sheaves that
  are supported on the common zeros do not change on the open substack.
-/

universe w

open CategoryTheory Abelian Limits StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

noncomputable section

namespace StatementNotions.EtaleCohomology

universe w₁ w₂ w₃

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B]
  [Abelian C] [HasExt.{w₁} A] [HasExt.{w₂} B] [HasExt.{w₃} C] [EnoughInjectives A] (R : Type*)
  [CommRing R] [Linear R A] [Linear R B] [Linear R C] {V : A ⥤ B} [V.Additive] [V.Linear R]
  [PreservesFiniteLimits V] [PreservesFiniteColimits V] {W : B ⥤ C} [W.Additive] [W.Linear R]
  [PreservesFiniteLimits W] [PreservesFiniteColimits W] {G : A ⥤ C} [G.Additive] [G.Linear R]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G] (α : V ⋙ W ≅ G) {X M : A} {M' : B}
  (e : V.obj M ≅ M') {n : ℕ}

include R α e in
/-- If two exact functors are bijective on extensions, then so is their composite. -/
theorem bijective_mapExtAddHom_of_comp (h₁ : Function.Bijective (V.mapExtAddHom X M n))
    (h₂ : Function.Bijective (W.mapExtAddHom (V.obj X) M' n)) :
    Function.Bijective (G.mapExtAddHom X M n) := by
  let f : G.obj M ≅ W.obj M' := (α.app M).symm ≪≫ W.mapIso e
  have key := funext fun x : Ext X M n ↦ extMap_extMap R V α.hom (e := .refl _)
    (f := e) (e' := .refl _) (f' := .refl _) (e'' := (α.app X).symm) (f'' := f) (by simp)
      (by simp [f]) x
  have h₃ : Function.Bijective (extMap R G (α.app X).symm f n) := by
    rw [← key]
    exact Function.Bijective.comp
      ⟨(injective_extMap_iff R W).2 h₂.1, (surjective_extMap_iff R W).2 h₂.2⟩
      ⟨(injective_extMap_iff R V).2 h₁.1, (surjective_extMap_iff R V).2 h₁.2⟩
  exact ⟨(injective_extMap_iff R G).1 h₃.1, (surjective_extMap_iff R G).1 h₃.2⟩

end StatementNotions.EtaleCohomology

namespace WebsterWilliamson.QuotientStack

section Open

variable {k : Type} [CommRing k] {S S' : QuotientStack k} (U : OpenPart S) (φ : Map S' S)

/-- The inverse image of an open substack. -/
def OpenPart.preimage : OpenPart S' :=
  ⟨fun A _ _ ↦ ⟨{x | φ.onPoints x ∈ U.1 A}, fun g x hx ↦ by
    change φ.onPoints (g • x) ∈ U.1 A
    rw [φ.onPoints_smul]
    exact (U.1 A).smul_mem _ hx⟩, fun A _ _ x ↦ by
    obtain ⟨I, hI⟩ := U.2 A (φ.onPoints x)
    refine ⟨I, fun B _ _ f ↦ (iff_of_eq ?_).trans (hI B f)⟩
    exact congrArg (· ∈ U.1 B) (φ.onPoints_mapPoint f x)⟩

variable {U φ} {m : ℕ}

/-- The inverse images of coordinates. -/
def OpenPart.Coordinates.comp (D : U.Coordinates m) (hφ : φ.IsSmooth) :
    (U.preimage φ).Coordinates m where
  base := D.base
  weight := D.weight
  map := D.map.comp φ
  isSmooth_map := D.isSmooth_map.comp hφ
  mem x hx := D.mem (φ.onPoints x) hx

variable {N : ℕ} {θ : Fin N → Character S} {θ₀ : Fin N → Character (Weil.openSubstack U)}
  (h : ∀ i, (θ i).pullback U.inclusion = θ₀ i)

/-- The sum of the line bundles over an open substack. -/
def lineSum.toPreimage : Map (lineSum θ₀)
    (Weil.openSubstack (U.preimage (lineSum.projection θ))) where
  onGroup := (lineSum.map U.inclusion h).onGroup
  onPoints {A} _ _ x :=
    ⟨(lineSum.map U.inclusion h).onPoints x, (x.1 : (Weil.openSubstack U).Points A).2⟩
  onGroup_mapGroup := (lineSum.map U.inclusion h).onGroup_mapGroup
  onPoints_mapPoint f x := Subtype.ext ((lineSum.map U.inclusion h).onPoints_mapPoint f x)
  onPoints_smul g x := Subtype.ext ((lineSum.map U.inclusion h).onPoints_smul g x)

theorem lineSum.isAffineBundle_toPreimage : (toPreimage h).IsAffineBundle Empty := by
  refine Map.isAffineBundle_of_bijective (fun _ ↦ Function.bijective_id) fun A _ _ ↦
    ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨(⟨y.1.1, y.2⟩, y.1.2), rfl⟩⟩
  exact Prod.ext (Subtype.ext congr(($hxy).1.1)) congr(($hxy).1.2)

end Open

open Charts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]

section Square

variable {S T S' T' : QuotientStack k} {Z : Set (SemiInvariant S)} {Z' : Set (SemiInvariant S')}
  {ρ : Map T S} (hρ : ρ.IsSmooth) {ρ' : Map T' S'} (hρ' : ρ'.IsSmooth) {φ : Map S' S}
  (hφ : φ.IsSmooth) {θ : Map T' T} (hθ : θ.IsSmooth) (hZ : φ.IsPreimage Z Z') {ψ : Map T' S}
  (hψ : ψ.IsSmooth) (h₁ : φ.comp ρ' = ψ) (h₂ : ρ.comp θ = ψ)
  {X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}
  {X' : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])}
  {X₁ : Sheaf (etaleTopology S' F) (ModuleCat.{0} ℤ_[ℓ])}
  {X₁' : Sheaf (etaleTopology T' F) (ModuleCat.{0} ℤ_[ℓ])}
  {e : (inverseImage hρ ℤ_[ℓ]).obj X ≅ X'} {e₁ : (inverseImage hρ' ℤ_[ℓ]).obj X₁ ≅ X₁'}
  {g : (inverseImage hφ ℤ_[ℓ]).obj X ≅ X₁} {g' : (inverseImage hθ ℤ_[ℓ]).obj X' ≅ X₁'}
  {f : (inverseImage hψ ℤ_[ℓ]).obj X ≅ X₁'}
  (hg : (inverseImage hρ' ℤ_[ℓ]).map g.hom ≫ e₁.hom =
    (Classes.compIso F ℓ @hρ' @hφ @hψ h₁).hom.app X ≫ f.hom)
  (he : (inverseImage hθ ℤ_[ℓ]).map e.hom ≫ g'.hom =
    (Classes.compIso F ℓ @hθ @hρ @hψ h₂).hom.app X ≫ f.hom) {b : ℤ} {m : ℕ}
  (hM : ∀ n, Function.Bijective ((inverseImage hρ ℤ_[ℓ]).mapExtAddHom X (constantSheaf F ℓ Z b) n))
  (hM' : ∀ n, Function.Bijective
    ((inverseImage hρ' ℤ_[ℓ]).mapExtAddHom X₁ (constantSheaf F ℓ Z' b) n))

include hψ h₁ h₂ hg he

/-- The restriction of a class to a closed substack is natural. -/
theorem extMap_extLift_locus (y : Ext (C := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) X'
      (constantSheaf F ℓ ∅ b) m) :
    extMap ℤ_[ℓ] (inverseImage hφ ℤ_[ℓ]) g (locusIso F ℓ hφ hZ b) m
      (extLift ℤ_[ℓ] (inverseImage hρ ℤ_[ℓ]) e (constantIso F hρ ℓ b)
        (constantRestriction F ℓ (Set.empty_subset Z) b) hM m y) =
    extLift ℤ_[ℓ] (inverseImage hρ' ℤ_[ℓ]) e₁ (constantIso F hρ' ℓ b)
      (constantRestriction F ℓ (Set.empty_subset Z') b) hM' m
        (extMap ℤ_[ℓ] (inverseImage hθ ℤ_[ℓ]) g' (constantIso F hθ ℓ b) m y) := by
  let α := Classes.compIso F ℓ @hρ' @hφ @hψ h₁
  let β := Classes.compIso F ℓ @hθ @hρ @hψ h₂
  let M := constantSheaf F ℓ Z b
  let V₁ := inverseImage (F := F) hρ' ℤ_[ℓ]
  let dM : (inverseImage hψ ℤ_[ℓ]).obj M ≅ V₁.obj (constantSheaf F ℓ Z' b) :=
    (α.app M).symm ≪≫ V₁.mapIso (locusIso F ℓ hφ hZ b)
  refine extMap_extLift_eq ℤ_[ℓ] (inverseImage hρ ℤ_[ℓ]) V₁
    (inverseImage hφ ℤ_[ℓ]) (inverseImage hθ ℤ_[ℓ]) α.hom β.hom hM hM' (dM := dM)
      (gM' := β.app M ≪≫ dM) hg ?_ he rfl ?_ y
  · exact (α.hom_inv_id_app_assoc M _).symm
  · let V := inverseImage (F := F) hρ ℤ_[ℓ]
    let G := inverseImage (F := F) hφ ℤ_[ℓ]
    let G' := inverseImage (F := F) hθ ℤ_[ℓ]
    let L := constantSheaf (S := S) F ℓ ∅ b
    let r := constantRestriction F ℓ (Set.empty_subset Z) b
    let r₁ := constantRestriction F ℓ (Set.empty_subset Z') b
    have h₃ : V₁.map (constantIso F hφ ℓ b).hom ≫ (constantIso F hρ' ℓ b).hom =
        α.hom.app L ≫ (constantIso F hψ ℓ b).hom :=
      Classes.map_constantIso_compIso @hρ' @hφ @hψ h₁ b
    have h₄ : G'.map (constantIso F hρ ℓ b).hom ≫ (constantIso F hθ ℓ b).hom =
        β.hom.app L ≫ (constantIso F hψ ℓ b).hom :=
      Classes.map_constantIso_compIso @hθ @hρ @hψ h₂ b
    have h₅ : G.map r ≫ (locusIso F ℓ hφ hZ b).hom = (constantIso F hφ ℓ b).hom ≫ r₁ := rfl
    change G'.map ((constantIso F hρ ℓ b).inv ≫ V.map r) ≫ β.hom.app M ≫
      α.inv.app M ≫ V₁.map (locusIso F ℓ hφ hZ b).hom = (constantIso F hθ ℓ b).hom ≫
        (constantIso F hρ' ℓ b).inv ≫ V₁.map r₁
    have h₆ : G'.map (V.map r) ≫ β.hom.app M = β.hom.app L ≫ (inverseImage hψ ℤ_[ℓ]).map r :=
      β.hom.naturality r
    have h₇ : (inverseImage hψ ℤ_[ℓ]).map r ≫ α.inv.app M = α.inv.app L ≫ V₁.map (G.map r) :=
      α.inv.naturality r
    rw [← Iso.eq_comp_inv, Category.assoc] at h₃
    rw [G'.map_comp, Category.assoc, reassoc_of% h₆, reassoc_of% h₇, ← V₁.map_comp, h₅, V₁.map_comp,
      h₃, Category.assoc, Category.assoc, α.inv_hom_id_app_assoc, ← reassoc_of% h₄,
      ← G'.map_comp_assoc, Iso.inv_hom_id, G'.map_id, Category.id_comp]

end Square

variable [IsAlgClosed F] {S : QuotientStack k} {U : OpenPart S} {N : ℕ} {θ : Fin N → Character S}
  {θ₀ : Fin N → Character (Weil.openSubstack U)} {h : ∀ i, (θ i).pullback U.inclusion = θ₀ i}
  (hΨ : (lineSum.map U.inclusion h).IsSmooth)

/-- The extensions by the constant sheaf on a closed substack are those of the restrictions to an
open substack that contains it. -/
theorem lineSum.bijective_mapExtAddHom_map {Z : Set (SemiInvariant (lineSum θ))}
    (hZ : (U.preimage (projection θ)).ContainsZeros Z)
    (X : Sheaf (etaleTopology (lineSum θ) F) (ModuleCat.{0} ℤ_[ℓ])) (b : ℤ) (n : ℕ) :
    Function.Bijective ((inverseImage hΨ ℤ_[ℓ]).mapExtAddHom X (constantSheaf F ℓ Z b) n) := by
  have hj := isAffineBundle_toPreimage h
  let i := (U.preimage (projection θ)).inclusion
  have hi : i.IsSmooth := (U.preimage (projection θ)).isSmooth_inclusion
  have hZ' : i.IsPreimage Z ((fun c ↦ c.pullback i) '' Z) := fun A _ _ x I ↦ by
    rw [Set.forall_mem_image]
    rfl
  exact bijective_mapExtAddHom_of_comp ℤ_[ℓ] (Classes.compIso F ℓ @hj.isSmooth @hi @hΨ rfl)
    (locusIso F ℓ hi hZ' b) (hZ.bijective_mapExtAddHom X b n)
      (bijective_mapExtAddHom_constantSheaf hj _ _ b n)

end WebsterWilliamson.QuotientStack
