import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.ChernProducts
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.ZeroSection

/-!
# Classes between constant sheaves on closed substacks

A smooth map of quotient stacks takes the extensions of the constant sheaves on closed substacks to
those of the constant sheaves on the inverse images.

## Main definitions

* `WebsterWilliamson.QuotientStack.Map.IsPreimage`: the zeros of functions as the inverse image of
  the zeros of others.
* `WebsterWilliamson.QuotientStack.locusTwistMap`: the inverse image of an extension.

## Main results

* `WebsterWilliamson.QuotientStack.locusTwistMap_locusTwistMap`: composites.
* `WebsterWilliamson.QuotientStack.comp_locusTwistMap`: restrictions from the whole stack.
-/

universe w

open CategoryTheory Abelian StatementNotions.EtaleCohomology

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts

section Preimage

variable {k : Type} [CommRing k] {R S T : QuotientStack k}

/-- The zeros of the functions in `Z'` are the inverse image of the zeros of those in `Z`. -/
def Map.IsPreimage (φ : Map S T) (Z : Set (SemiInvariant T)) (Z' : Set (SemiInvariant S)) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A) (I : Ideal A),
    (∀ c ∈ Z, c.value (φ.onPoints x) ∈ I) ↔ ∀ c ∈ Z', c.value x ∈ I

theorem Map.IsPreimage.empty (φ : Map S T) : φ.IsPreimage ∅ ∅ :=
  fun _ _ _ _ _ ↦ iff_of_true (fun _ h ↦ h.elim) fun _ h ↦ h.elim

theorem Map.IsPreimage.comp {φ : Map S T} {π : Map R S} {Z : Set (SemiInvariant T)}
    {Z' : Set (SemiInvariant S)} {Z'' : Set (SemiInvariant R)} (h : φ.IsPreimage Z Z')
    (h' : π.IsPreimage Z' Z'') : (φ.comp π).IsPreimage Z Z'' :=
  fun A _ _ x I ↦ (h A (π.onPoints x) I).trans (h' A x I)

end Preimage

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {R S T : QuotientStack k}

section

variable {φ : Map S T} (hφ : φ.IsSmooth) {Z Z₁ Z₂ : Set (SemiInvariant T)}
  {Z' Z₁' Z₂' : Set (SemiInvariant S)} (h : φ.IsPreimage Z Z') (h₁ : φ.IsPreimage Z₁ Z₁')
  (h₂ : φ.IsPreimage Z₂ Z₂')

variable (F ℓ) in
/-- The inverse image of the constant sheaf on a closed substack. -/
def locusIso (b : ℤ) :
    (inverseImage hφ ℤ_[ℓ]).obj (constantSheaf F ℓ Z b) ≅ constantSheaf F ℓ Z' b :=
  locallyConstantIso hφ _ fun p ↦ Set.ext fun P ↦ h p.ring p.point P.asIdeal

variable [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]

/-- The inverse image of an extension of constant sheaves on closed substacks. -/
def locusTwistMap (b b' : ℤ) (n : ℕ) :
    Ext (C := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ Z b)
      (constantSheaf F ℓ Z₁ b') n →ₗ[ℤ_[ℓ]]
    Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ Z' b)
      (constantSheaf F ℓ Z₁' b') n :=
  extMap ℤ_[ℓ] (inverseImage hφ ℤ_[ℓ]) (locusIso F ℓ hφ h b) (locusIso F ℓ hφ h₁ b') n

theorem locusTwistMap_comp {a b b' : ℤ} {m n p : ℕ}
    (x : Ext (C := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ Z a)
      (constantSheaf F ℓ Z₁ b) m)
    (y : Ext (C := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ Z₁ b)
      (constantSheaf F ℓ Z₂ b') n) (hp : m + n = p) :
    locusTwistMap hφ h h₂ a b' p (x.comp y hp) =
      (locusTwistMap hφ h h₁ a b m x).comp (locusTwistMap hφ h₁ h₂ b b' n y) hp :=
  extMap_comp ℤ_[ℓ] (inverseImage hφ ℤ_[ℓ]) (locusIso F ℓ hφ h₁ b) (locusIso F ℓ hφ h₂ b') x y hp

theorem locusTwistMap_constantRestriction (hZ : Z ⊆ Z₁) (hZ' : Z' ⊆ Z₁') (b : ℤ) :
    locusTwistMap hφ h h₁ b b 0 (Ext.mk₀ (constantRestriction F ℓ hZ b)) =
      Ext.mk₀ (constantRestriction F ℓ hZ' b) :=
  extMap_mk₀ ℤ_[ℓ] (inverseImage hφ ℤ_[ℓ]) rfl

theorem twistMap_eq_locusTwistMap (b b' : ℤ) (n : ℕ) : twistMap hφ b b' n =
    locusTwistMap (F := F) (ℓ := ℓ) hφ (.empty φ) (.empty φ) b b' n :=
  rfl

/-- The restriction of an inverse image from the whole stack. -/
theorem comp_locusTwistMap {b b' : ℤ} {n : ℕ} (z : Ext (C := Sheaf (etaleTopology T F)
      (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ Z b) (constantSheaf F ℓ ∅ b') n) :
    (Ext.mk₀ (constantRestriction F ℓ (Set.empty_subset Z') b)).comp
        (locusTwistMap hφ h (.empty φ) b b' n z) (zero_add n) =
      twistMap hφ b b' n ((Ext.mk₀ (constantRestriction F ℓ (Set.empty_subset Z) b)).comp z
        (zero_add n)) := by
  rw [twistMap_eq_locusTwistMap hφ, locusTwistMap_comp hφ (.empty φ) h (.empty φ),
    locusTwistMap_constantRestriction hφ (.empty φ) h (Set.empty_subset Z) (Set.empty_subset Z')]

end

section Composite

variable {π : Map R S} (hπ : π.IsSmooth) {φ : Map S T} (hφ : φ.IsSmooth)
  {Z Z₁ : Set (SemiInvariant T)} {Z' Z₁' : Set (SemiInvariant S)} {Z'' Z₁'' : Set (SemiInvariant R)}
  (h : φ.IsPreimage Z Z') (h₁ : φ.IsPreimage Z₁ Z₁') (h' : π.IsPreimage Z' Z'')
  (h₁' : π.IsPreimage Z₁' Z₁'')

theorem map_locusIso (h'' : (φ.comp π).IsPreimage Z Z'') (b : ℤ) :
    (inverseImage hπ ℤ_[ℓ]).map (locusIso F ℓ hφ h b).hom ≫ (locusIso F ℓ hπ h' b).hom =
      (inverseImageComp F ℓ hπ hφ).app (constantSheaf F ℓ Z b) ≫
        (locusIso F ℓ (hφ.comp hπ) h'' b).hom :=
  rfl

variable [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]

/-- The inverse images for a composite. -/
theorem locusTwistMap_locusTwistMap {ψ : Map R T} (hψ : ψ.IsSmooth) (hc : φ.comp π = ψ)
    (h'' : ψ.IsPreimage Z Z'') (h₁'' : ψ.IsPreimage Z₁ Z₁'') {b b' : ℤ} {n : ℕ}
    (x : Ext (C := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ Z b)
      (constantSheaf F ℓ Z₁ b') n) : locusTwistMap hπ h' h₁' b b' n
        (locusTwistMap hφ h h₁ b b' n x) = locusTwistMap hψ h'' h₁'' b b' n x := by
  subst hc
  exact extMap_extMap ℤ_[ℓ] (inverseImage hφ ℤ_[ℓ]) (W := inverseImage hπ ℤ_[ℓ])
    (G := inverseImage (hφ.comp hπ) ℤ_[ℓ]) (inverseImageComp F ℓ hπ hφ)
    (map_locusIso hπ hφ h h' h'' b) (map_locusIso hπ hφ h₁ h₁' h₁'' b') x

end Composite

end WebsterWilliamson.QuotientStack
