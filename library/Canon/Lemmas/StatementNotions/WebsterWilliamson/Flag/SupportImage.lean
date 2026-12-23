import Canon.Lemmas.StatementNotions.EtaleCohomology.ExtLift
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.Classes
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.LocusClasses
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LocusExtensions

/-!
# Direct images from an open substack that contains a closed substack

Let an open substack contain the zeros of some functions. Then a class on the open substack can be
restricted to the closed substack, and the result extends uniquely. Its product with a class of the
constant sheaf on the closed substack is the direct image.

## Main definitions

* `WebsterWilliamson.QuotientStack.supportImage`: the direct image.

## Main results

* `WebsterWilliamson.QuotientStack.supportImage_extMap`: the direct image of a restriction.
* `WebsterWilliamson.QuotientStack.supportImage_comp`,
  `WebsterWilliamson.QuotientStack.supportImage_comp_of_comp_eq`: products.
* `WebsterWilliamson.QuotientStack.extMap_supportImage`: inverse images.
-/

universe w

open CategoryTheory Abelian StatementNotions.EtaleCohomology

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts

/-- The zeros of the functions in `Z` are contained in an open substack. -/
def OpenPart.ContainsZeros {k : Type} [CommRing k] {S : QuotientStack k} (U : OpenPart S)
    (Z : Set (SemiInvariant S)) : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] (x : S.Points L), (∀ c ∈ Z, c.value x = 0) → x ∈ U.1 L

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {S : QuotientStack k} {U : OpenPart S} {Z : Set (SemiInvariant S)} (hU : U.ContainsZeros Z)

include hU in
theorem OpenPart.ContainsZeros.bijective_mapExtAddHom
    (X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (b : ℤ) (n : ℕ) :
    Function.Bijective ((inverseImage U.isSmooth_inclusion ℤ_[ℓ]).mapExtAddHom X
      (constantSheaf F ℓ Z b) n) :=
  bijective_mapExtAddHom_of_locus_subset _ _ U hU X n

section

variable {X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}
  {X' : Sheaf (etaleTopology (Weil.openSubstack U) F) (ModuleCat.{0} ℤ_[ℓ])}
  (e : (inverseImage U.isSmooth_inclusion ℤ_[ℓ]).obj X ≅ X') {b b' : ℤ} {d : ℕ}
  (τ : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ Z b)
    (constantSheaf F ℓ ∅ b') d) {m n : ℕ} (h : m + d = n)

/-- The extension of the restriction of a class to a closed substack. -/
def zerosLift (b : ℤ) (m : ℕ) : Ext (C := Sheaf (etaleTopology (Weil.openSubstack U) F)
      (ModuleCat.{0} ℤ_[ℓ])) X' (constantSheaf F ℓ ∅ b) m →ₗ[ℤ_[ℓ]]
    Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) X (constantSheaf F ℓ Z b) m :=
  extLift ℤ_[ℓ] (inverseImage U.isSmooth_inclusion ℤ_[ℓ]) e (constantIso F U.isSmooth_inclusion ℓ b)
    (constantRestriction F ℓ (Set.empty_subset Z) b) (hU.bijective_mapExtAddHom X b) m

/-- The direct image of a class for a class of the constant sheaf on a closed substack. -/
def supportImage : Ext (C := Sheaf (etaleTopology (Weil.openSubstack U) F)
      (ModuleCat.{0} ℤ_[ℓ])) X' (constantSheaf F ℓ ∅ b) m →ₗ[ℤ_[ℓ]]
    Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) X (constantSheaf F ℓ ∅ b') n :=
  τ.postcompOfLinear ℤ_[ℓ] X h ∘ₗ zerosLift hU e b m

variable {e τ h}

theorem supportImage_apply (y : Ext (C := Sheaf (etaleTopology (Weil.openSubstack U) F)
    (ModuleCat.{0} ℤ_[ℓ])) X' (constantSheaf F ℓ ∅ b) m) :
    supportImage hU e τ h y = (zerosLift hU e b m y).comp τ h :=
  rfl

/-- The direct image of the restriction of a class. -/
theorem supportImage_extMap (x : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) X
    (constantSheaf F ℓ ∅ b) m) :
    supportImage hU e τ h (extMap ℤ_[ℓ] (inverseImage U.isSmooth_inclusion ℤ_[ℓ]) e
      (constantIso F U.isSmooth_inclusion ℓ b) m x) = x.comp
        ((Ext.mk₀ (constantRestriction F ℓ (Set.empty_subset Z) b)).comp τ (zero_add d)) h := by
  rw [supportImage_apply]
  refine (congrArg (Ext.comp · τ h) (extLift_extMap ℤ_[ℓ] (inverseImage U.isSmooth_inclusion ℤ_[ℓ])
    (f := constantIso F U.isSmooth_inclusion ℓ b) x)).trans ?_
  exact Ext.comp_assoc_of_second_deg_zero ..

/-- Products from the left. -/
theorem supportImage_comp {Y : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}
    {Y' : Sheaf (etaleTopology (Weil.openSubstack U) F) (ModuleCat.{0} ℤ_[ℓ])}
    (e' : (inverseImage U.isSmooth_inclusion ℤ_[ℓ]).obj Y ≅ Y') {p q r : ℕ} (hp : p + m = q)
    (hq : q + d = r) (hr : p + n = r)
    (a : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) Y X p)
    (y : Ext (C := Sheaf (etaleTopology (Weil.openSubstack U) F) (ModuleCat.{0} ℤ_[ℓ])) X'
      (constantSheaf F ℓ ∅ b) m) :
    supportImage hU e' τ hq
      ((extMap ℤ_[ℓ] (inverseImage U.isSmooth_inclusion ℤ_[ℓ]) e' e p a).comp y hp) =
        a.comp (supportImage hU e τ h y) hr := by
  rw [supportImage_apply, supportImage_apply]
  refine (congrArg (Ext.comp · τ hq) (extLift_comp ℤ_[ℓ] (inverseImage U.isSmooth_inclusion ℤ_[ℓ])
    (f := constantIso F U.isSmooth_inclusion ℓ b) (h := hU.bijective_mapExtAddHom X b)
      (hU.bijective_mapExtAddHom Y b) hp a y)).trans ?_
  exact Ext.comp_assoc _ _ _ hp h (by lia)

/-- Products from the right. -/
theorem supportImage_comp_of_comp_eq {a a' : ℤ} {q : ℕ}
    {c : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ ∅ b)
      (constantSheaf F ℓ ∅ a) q}
    {c' : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ ∅ b')
      (constantSheaf F ℓ ∅ a') q}
    {γ : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ Z b)
      (constantSheaf F ℓ Z a) q}
    {σ : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ Z a)
      (constantSheaf F ℓ ∅ a') d}
    (hγ : (Ext.mk₀ (constantRestriction F ℓ (Set.empty_subset Z) b)).comp γ (zero_add q) =
      c.comp (Ext.mk₀ (constantRestriction F ℓ (Set.empty_subset Z) a)) (add_zero q)) {p r t : ℕ}
    (hp : q + d = p) (hσ : γ.comp σ hp = τ.comp c' (by lia)) (hr : m + q = r) (ht : r + d = t)
    (ht' : n + q = t)
    (y : Ext (C := Sheaf (etaleTopology (Weil.openSubstack U) F) (ModuleCat.{0} ℤ_[ℓ])) X'
      (constantSheaf F ℓ ∅ b) m) :
    supportImage hU e σ ht (y.comp (twistMap U.isSmooth_inclusion b a q c) hr) =
      (supportImage hU e τ h y).comp c' ht' := by
  rw [supportImage_apply, supportImage_apply]
  refine (congrArg (Ext.comp · σ ht) (comp_extLift ℤ_[ℓ] (inverseImage U.isSmooth_inclusion ℤ_[ℓ])
    (f := constantIso F U.isSmooth_inclusion ℓ b) (f₂ := constantIso F U.isSmooth_inclusion ℓ a)
      (h := hU.bijective_mapExtAddHom X b) (h₂ := hU.bijective_mapExtAddHom X a) hr hγ y)).trans ?_
  refine (Ext.comp_assoc _ _ _ hr hp (by lia)).trans ?_
  rw [hσ]
  exact (Ext.comp_assoc _ _ _ h _ (by lia)).symm

end

section Square

variable {S' : QuotientStack k} {φ : Map S' S} (hφ : φ.IsSmooth) {U' : OpenPart S'}
  {θ : Map (Weil.openSubstack U') (Weil.openSubstack U)} (hθ : θ.IsSmooth)
  {Z' : Set (SemiInvariant S')} (hZ : φ.IsPreimage Z Z') (hU' : U'.ContainsZeros Z')
  {ψ : Map (Weil.openSubstack U') S} (hψ : ψ.IsSmooth) (h₁ : φ.comp U'.inclusion = ψ)
  (h₂ : U.inclusion.comp θ = ψ) {X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}
  {X' : Sheaf (etaleTopology (Weil.openSubstack U) F) (ModuleCat.{0} ℤ_[ℓ])}
  {X₁ : Sheaf (etaleTopology S' F) (ModuleCat.{0} ℤ_[ℓ])}
  {X₁' : Sheaf (etaleTopology (Weil.openSubstack U') F) (ModuleCat.{0} ℤ_[ℓ])}
  {e : (inverseImage U.isSmooth_inclusion ℤ_[ℓ]).obj X ≅ X'}
  {e₁ : (inverseImage U'.isSmooth_inclusion ℤ_[ℓ]).obj X₁ ≅ X₁'}
  {g : (inverseImage hφ ℤ_[ℓ]).obj X ≅ X₁} {g' : (inverseImage hθ ℤ_[ℓ]).obj X' ≅ X₁'}
  {f : (inverseImage hψ ℤ_[ℓ]).obj X ≅ X₁'}
  (hg : (inverseImage U'.isSmooth_inclusion ℤ_[ℓ]).map g.hom ≫ e₁.hom =
    (Classes.compIso F ℓ @U'.isSmooth_inclusion @hφ @hψ h₁).hom.app X ≫ f.hom)
  (he : (inverseImage hθ ℤ_[ℓ]).map e.hom ≫ g'.hom =
    (Classes.compIso F ℓ @hθ @U.isSmooth_inclusion @hψ h₂).hom.app X ≫ f.hom) {b : ℤ} {m : ℕ}

include hψ h₁ h₂ hg he

/-- The restriction of a class to a closed substack is natural. -/
theorem extMap_zerosLift (y : Ext (C := Sheaf (etaleTopology (Weil.openSubstack U) F)
    (ModuleCat.{0} ℤ_[ℓ])) X' (constantSheaf F ℓ ∅ b) m) :
    extMap ℤ_[ℓ] (inverseImage hφ ℤ_[ℓ]) g (locusIso F ℓ hφ hZ b) m (zerosLift hU e b m y) =
      zerosLift hU' e₁ b m
        (extMap ℤ_[ℓ] (inverseImage hθ ℤ_[ℓ]) g' (constantIso F hθ ℓ b) m y) := by
  let α := Classes.compIso F ℓ @U'.isSmooth_inclusion @hφ @hψ h₁
  let β := Classes.compIso F ℓ @hθ @U.isSmooth_inclusion @hψ h₂
  let M := constantSheaf F ℓ Z b
  let V₁ := inverseImage (F := F) U'.isSmooth_inclusion ℤ_[ℓ]
  let dM : (inverseImage hψ ℤ_[ℓ]).obj M ≅ V₁.obj (constantSheaf F ℓ Z' b) :=
    (α.app M).symm ≪≫ V₁.mapIso (locusIso F ℓ hφ hZ b)
  refine extMap_extLift_eq ℤ_[ℓ] (inverseImage U.isSmooth_inclusion ℤ_[ℓ]) V₁
    (inverseImage hφ ℤ_[ℓ]) (inverseImage hθ ℤ_[ℓ]) α.hom β.hom (hU.bijective_mapExtAddHom X b)
      (hU'.bijective_mapExtAddHom X₁ b) (dM := dM) (gM' := β.app M ≪≫ dM) hg ?_ he rfl ?_ y
  · exact (α.hom_inv_id_app_assoc M _).symm
  · let V := inverseImage (F := F) U.isSmooth_inclusion ℤ_[ℓ]
    let G := inverseImage (F := F) hφ ℤ_[ℓ]
    let G' := inverseImage (F := F) hθ ℤ_[ℓ]
    let L := constantSheaf (S := S) F ℓ ∅ b
    let r := constantRestriction F ℓ (Set.empty_subset Z) b
    let r₁ := constantRestriction F ℓ (Set.empty_subset Z') b
    have h₃ : V₁.map (constantIso F hφ ℓ b).hom ≫ (constantIso F U'.isSmooth_inclusion ℓ b).hom =
        α.hom.app L ≫ (constantIso F hψ ℓ b).hom :=
      Classes.map_constantIso_compIso @U'.isSmooth_inclusion @hφ @hψ h₁ b
    have h₄ : G'.map (constantIso F U.isSmooth_inclusion ℓ b).hom ≫ (constantIso F hθ ℓ b).hom =
        β.hom.app L ≫ (constantIso F hψ ℓ b).hom :=
      Classes.map_constantIso_compIso @hθ @U.isSmooth_inclusion @hψ h₂ b
    have h₅ : G.map r ≫ (locusIso F ℓ hφ hZ b).hom = (constantIso F hφ ℓ b).hom ≫ r₁ := rfl
    change G'.map ((constantIso F U.isSmooth_inclusion ℓ b).inv ≫ V.map r) ≫ β.hom.app M ≫
      α.inv.app M ≫ V₁.map (locusIso F ℓ hφ hZ b).hom = (constantIso F hθ ℓ b).hom ≫
        (constantIso F U'.isSmooth_inclusion ℓ b).inv ≫ V₁.map r₁
    have h₆ : G'.map (V.map r) ≫ β.hom.app M = β.hom.app L ≫ (inverseImage hψ ℤ_[ℓ]).map r :=
      β.hom.naturality r
    have h₇ : (inverseImage hψ ℤ_[ℓ]).map r ≫ α.inv.app M = α.inv.app L ≫ V₁.map (G.map r) :=
      α.inv.naturality r
    rw [← Iso.eq_comp_inv, Category.assoc] at h₃
    rw [G'.map_comp, Category.assoc, reassoc_of% h₆, reassoc_of% h₇, ← V₁.map_comp, h₅, V₁.map_comp,
      h₃, Category.assoc, Category.assoc, α.inv_hom_id_app_assoc, ← reassoc_of% h₄,
      ← G'.map_comp_assoc, Iso.inv_hom_id, G'.map_id, Category.id_comp]

/-- The direct image is natural. -/
theorem extMap_supportImage {b' : ℤ} {d n : ℕ} (h : m + d = n)
    (τ : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ Z b)
      (constantSheaf F ℓ ∅ b') d)
    (y : Ext (C := Sheaf (etaleTopology (Weil.openSubstack U) F) (ModuleCat.{0} ℤ_[ℓ])) X'
      (constantSheaf F ℓ ∅ b) m) :
    extMap ℤ_[ℓ] (inverseImage hφ ℤ_[ℓ]) g (constantIso F hφ ℓ b') n (supportImage hU e τ h y) =
      supportImage hU' e₁ (locusTwistMap hφ hZ (.empty φ) b b' d τ) h
        (extMap ℤ_[ℓ] (inverseImage hθ ℤ_[ℓ]) g' (constantIso F hθ ℓ b) m y) := by
  rw [supportImage_apply, supportImage_apply,
    ← extMap_zerosLift hU hφ hθ hZ hU' hψ h₁ h₂ hg he]
  exact extMap_comp ℤ_[ℓ] (inverseImage hφ ℤ_[ℓ]) (locusIso F ℓ hφ hZ b) (constantIso F hφ ℓ b') _
    _ h

end Square

end WebsterWilliamson.QuotientStack
