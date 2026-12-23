import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenExtensions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.PunctureClasses
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Torus.Cohomology

/-!
# Classes on the zero section of a line bundle

Let `L` be the line bundle of a character on a quotient stack. The inverse image of a sheaf has a
quotient that is supported on the zero section. If the product with the Chern class of the character
is injective, then the classes of the quotient are the multiples of this Chern class.

## Main results

* `WebsterWilliamson.QuotientStack.exists_thomQuotient`
-/

universe w

open CategoryTheory Limits Abelian StatementNotions.EtaleCohomology

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {S T U : QuotientStack k} {F : Type} [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] {ρ : Map S T} (hρ : ρ.IsSmooth)

/-- The inverse image of a sheaf for the composite of two maps. -/
def inverseImageCompIso {θ : Map T U} (hθ : θ.IsSmooth)
    (X : Sheaf (etaleTopology U F) (ModuleCat.{0} ℤ_[ℓ])) :
    (inverseImage hρ ℤ_[ℓ]).obj ((inverseImage hθ ℤ_[ℓ]).obj X) ≅
      (inverseImage (hθ.comp hρ) ℤ_[ℓ]).obj X :=
  ObjectProperty.isoMk _ (.refl _)

variable [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]

/-- The inverse image of classes for the composite of two maps. -/
theorem extMap_extMap_inverseImage {θ : Map T U} (hθ : θ.IsSmooth)
    (X : Sheaf (etaleTopology U F) (ModuleCat.{0} ℤ_[ℓ])) (b : ℤ) (n : ℕ)
    (x : Ext X (constantSheaf F ℓ ∅ b) n) :
    extMap ℤ_[ℓ] (inverseImage hρ ℤ_[ℓ]) (.refl _) (constantIso F hρ ℓ b) n
      (extMap ℤ_[ℓ] (inverseImage hθ ℤ_[ℓ]) (.refl _) (constantIso F hθ ℓ b) n x) =
        (Ext.mk₀ (inverseImageCompIso hρ hθ X).hom).comp
          (extMap ℤ_[ℓ] (inverseImage (hθ.comp hρ) ℤ_[ℓ]) (.refl _)
            (constantIso F (hθ.comp hρ) ℓ b) n x) (zero_add n) := by
  have h := extMap_extMap ℤ_[ℓ] _ (inverseImageComp F ℓ hρ hθ) (e := .refl _) (e' := .refl _)
    (e'' := (inverseImageCompIso hρ hθ X).symm) (by
      rw [Iso.refl_hom, Iso.refl_hom, CategoryTheory.Functor.map_id, Category.comp_id]
      exact (inverseImageCompIso hρ hθ X).hom_inv_id.symm) (map_constantIso hρ hθ b) x
  refine h.trans ?_
  rw [extMap_apply, extMap_apply]
  simp

/-- The inverse image of classes is natural in the sheaf. -/
theorem extMap_inverseImage_mk₀_comp {X Y : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])}
    (f : X ⟶ Y) (b : ℤ) (n : ℕ) (y : Ext Y (constantSheaf F ℓ ∅ b) n) :
    extMap ℤ_[ℓ] (inverseImage hρ ℤ_[ℓ]) (.refl _) (constantIso F hρ ℓ b) n
        ((Ext.mk₀ f).comp y (zero_add n)) =
      (Ext.mk₀ ((inverseImage hρ ℤ_[ℓ]).map f)).comp
        (extMap ℤ_[ℓ] (inverseImage hρ ℤ_[ℓ]) (.refl _) (constantIso F hρ ℓ b) n y) (zero_add n) :=
  extMap_mk₀_comp ℤ_[ℓ] _ _ ((Category.comp_id _).trans (Category.id_comp _).symm) y

variable (X : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ]))
  (hρ' : ∀ (b : ℤ) (n : ℕ), Function.Bijective
    ((inverseImage hρ ℤ_[ℓ]).mapExtAddHom X (constantSheaf F ℓ ∅ b) n))
  {χ : Character T} {φ : Map χ.puncture S} (hφ : φ.IsSmooth) (h : ρ.comp φ = χ.projection)
  (h₁ : ∀ (A : Type) [CommRing A] [Algebra k A], Function.Bijective (φ.onGroup A))
  (h₂ : ∀ (A : Type) [CommRing A] [Algebra k A],
    Function.Injective (φ.onPoints : χ.puncture.Points A → S.Points A)) (C : ChernClasses k F ℓ)
  (hχ : ∀ {b b' : ℤ} (hb : b + 1 = b') {n : ℕ} (y : Ext X (constantSheaf F ℓ ∅ b) n),
    y.comp (C.chern χ hb) rfl = 0 → y = 0)

include hρ' hφ h h₁ h₂ hχ in
/-- Let `S` be the line bundle of a character on `T`, such that the product with the Chern class is
injective on the classes of a sheaf on `T`. Then the classes of the quotient of its inverse image
that is supported on the zero section are the multiples of the Chern class. -/
theorem exists_thomQuotient :
    ∃ (Z : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (t : (inverseImage hρ ℤ_[ℓ]).obj X ⟶ Z),
      IsOpenQuotient (imagePart_of_hom (F := F) (φ := φ)) t ∧ ∀ (b' : ℤ) (n : ℕ),
        Function.Injective ((Ext.mk₀ t).precomp (constantSheaf F ℓ ∅ b') (zero_add n)) ∧
          ∀ x : Ext X (constantSheaf F ℓ ∅ b') n, (∃ z, (Ext.mk₀ t).comp z (zero_add n) =
              extMap ℤ_[ℓ] (inverseImage hρ ℤ_[ℓ]) (.refl _) (constantIso F hρ ℓ b') n x) ↔
            x = 0 ∨ ∃ (b : ℤ) (m : ℕ) (hb : b + 1 = b') (hm : m + 2 = n)
              (y : Ext X (constantSheaf F ℓ ∅ b) m), y.comp (C.chern χ hb) hm = x := by
  obtain ⟨Z, t, ht⟩ := exists_isOpenQuotient (imagePart_of_hom (F := F) (φ := φ))
    ((inverseImage hρ ℤ_[ℓ]).obj X)
  have hV := inverseImage_comp (F := F) hρ hφ χ.isSmooth_projection ℤ_[ℓ] h
  have hb (b : ℤ) (n : ℕ) := bijective_extMap hρ (.refl _) hρ' b n
  have hc {b b' : ℤ} (h : b + 1 = b') {n : ℕ} (x : Ext X (constantSheaf F ℓ ∅ b) n) :=
    extMap_comp_chern hρ (.refl _) C (χ' := χ.pullback ρ) (fun _ _ _ _ ↦ rfl) h x
  refine ⟨Z, t, ht, fun b' n ↦ ⟨?_, fun x ↦ ?_⟩⟩
  · cases n with
    | zero =>
      have := ht.epi
      exact Ext.precomp_mk₀_injective_of_epi _ t
    | succ n =>
      refine (injective_precomp_iff_of_isOpenQuotient hφ ht h₁ h₂).2 ?_
      cases n with
      | zero => exact surjective_mapExtAddHom_puncture_zero hρ (.refl _) hφ hV C b'
      | succ n =>
        refine surjective_mapExtAddHom_puncture hρ (.refl _) hρ' hφ hV C
          (χ' := χ.pullback ρ) (fun _ _ _ _ ↦ rfl) (sub_add_cancel b' 1) fun y hy ↦ ?_
        obtain ⟨y, rfl⟩ := (hb _ _).2 y
        rw [← hc, map_eq_zero_iff _ (hb _ _).1] at hy
        rw [hχ _ y hy, map_zero]
  · refine (mapExactFunctor_eq_zero_iff_of_isOpenQuotient hφ ht h₁ h₂ _).symm.trans ?_
    have key {b : ℤ} (h : b + 1 = b') {m : ℕ} (x : Ext X (constantSheaf F ℓ ∅ b') (m + 2)) :
        (extMap ℤ_[ℓ] (inverseImage hρ ℤ_[ℓ]) (.refl _) (constantIso F hρ ℓ b') _ x).mapExactFunctor
          (inverseImage hφ ℤ_[ℓ]) = 0 ↔
            ∃ y : Ext X (constantSheaf F ℓ ∅ b) m, y.comp (C.chern χ h) rfl = x := by
      refine (mapExactFunctor_puncture_eq_zero_iff hρ (.refl _) hρ' hφ hV C (χ' := χ.pullback ρ)
        (fun _ _ _ _ ↦ rfl) h _).trans ((hb b m).2.exists.trans (exists_congr fun y ↦ ?_))
      rw [← hc, (hb _ _).1.eq_iff]
    constructor
    · intro hx
      obtain hn | hn := lt_or_ge n 2
      · refine .inl ((hb _ _).1 ((injective_mapExtAddHom_puncture hρ (.refl _) hρ' hφ hV C b' hn
          (hx.trans (map_zero _).symm)).trans (map_zero _).symm))
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
        obtain ⟨y, hy⟩ := (key (sub_add_cancel b' 1) x).1 hx
        exact .inr ⟨_, m, _, rfl, y, hy⟩
    · rintro (rfl | ⟨b, m, h, rfl, y, rfl⟩)
      · rw [map_zero, Ext.mapExactFunctor_zero]
      · exact (key h _).2 ⟨y, rfl⟩

end WebsterWilliamson.QuotientStack
