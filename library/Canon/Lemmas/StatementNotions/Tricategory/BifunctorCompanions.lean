/-
Companion systems and a pseudofunctor of two variables.
-/
import Canon.Lemmas.Bicategory.Companions.Tensor

/-!
# Companions and a pseudofunctor of two variables

A pseudofunctor `T` on pairs from two bicategories with companions to a third is compatible with
them when tight morphisms and cores have values under `T` and the companion of a value is the value
of the companions, coherently. Then `T` preserves markings, canonical 2-morphisms and squares.

## Main definitions

* `StatementNotions.BifunctorCompanions K₁ K₂ K₃ T`: the compatibility.

## Main results

* `StatementNotions.BifunctorCompanions.isSquare`: values of squares are squares.
-/

universe t s w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace StatementNotions

variable {A B E : Type u} [Bicategory.{w, v} A] [Bicategory.{w, v} B] [Bicategory.{w, v} E]

/-- Compatibility of a pseudofunctor of two variables with companion systems. -/
class BifunctorCompanions (K₁ : outParam (Companions.{t, s} A))
    (K₂ : outParam (Companions.{t, s} B)) (K₃ : outParam (Companions.{t, s} E))
    (T : A × B ⥤ᵖ E) where
  /-- The value at two tight morphisms. -/
  tight {a a' : A} {b b' : B} :
    K₁.Tight a a' → K₂.Tight b b' → K₃.Tight (T.obj (a, b)) (T.obj (a', b'))
  tight_refl (a : A) (b : B) : tight (K₁.refl a) (K₂.refl b) = K₃.refl (T.obj (a, b))
  tight_trans {a a' a'' : A} {b b' b'' : B} (φ : K₁.Tight a a') (φ' : K₁.Tight a' a'')
    (ψ : K₂.Tight b b') (ψ' : K₂.Tight b' b'') :
    tight (K₁.trans φ φ') (K₂.trans ψ ψ') = K₃.trans (tight φ ψ) (tight φ' ψ')
  /-- The companion of a value is the value of the companions. -/
  iso {a a' : A} {b b' : B} (φ : K₁.Tight a a') (ψ : K₂.Tight b b') :
    T.map (K₁.companion φ ×ₘ K₂.companion ψ) ≅ K₃.companion (tight φ ψ)
  iso_id (a : A) (b : B) :
    (T.mapId (a, b)).hom ≫ (K₃.unitIso (T.obj (a, b))).hom =
      T.map₂ ((K₁.unitIso a).hom ×ₘ (K₂.unitIso b).hom) ≫ (iso (K₁.refl a) (K₂.refl b)).hom ≫
        eqToHom (congrArg K₃.companion (tight_refl a b))
  iso_comp {a a' a'' : A} {b b' b'' : B} (φ : K₁.Tight a a') (φ' : K₁.Tight a' a'')
    (ψ : K₂.Tight b b') (ψ' : K₂.Tight b' b'') :
    (T.mapComp (K₁.companion φ ×ₘ K₂.companion ψ) (K₁.companion φ' ×ₘ K₂.companion ψ')).hom ≫
        (iso φ ψ).hom ▷ T.map (K₁.companion φ' ×ₘ K₂.companion ψ') ≫
        K₃.companion (tight φ ψ) ◁ (iso φ' ψ').hom ≫
        (K₃.compIso (tight φ ψ) (tight φ' ψ')).hom =
      T.map₂ ((K₁.compIso φ φ').hom ×ₘ (K₂.compIso ψ ψ').hom) ≫
        (iso (K₁.trans φ φ') (K₂.trans ψ ψ')).hom ≫
        eqToHom (congrArg K₃.companion (tight_trans φ φ' ψ ψ'))
  /-- The value at two cores. -/
  core {a b a' b' : A} {c d c' d' : B} {f : a ⟶ b} {f' : a' ⟶ b'} {g : c ⟶ d} {g' : c' ⟶ d'} :
    K₁.Core f f' → K₂.Core g g' → K₃.Core (T.map (f ×ₘ g)) (T.map (f' ×ₘ g'))
  isOver_core {a b a' b' : A} {c d c' d' : B} {f : a ⟶ b} {f' : a' ⟶ b'} {g : c ⟶ d}
    {g' : c' ⟶ d'} {φ : K₁.Tight a a'} {ψ : K₁.Tight b b'} {φ' : K₂.Tight c c'}
    {ψ' : K₂.Tight d d'} {p : K₁.Core f f'} {q : K₂.Core g g'} : K₁.IsOver φ ψ p →
      K₂.IsOver φ' ψ' q → K₃.IsOver (tight φ φ') (tight ψ ψ') (core p q)
  cell_core {a b a' b' : A} {c d c' d' : B} {f : a ⟶ b} {f' : a' ⟶ b'} {g : c ⟶ d}
    {g' : c' ⟶ d'} {φ : K₁.Tight a a'} {ψ : K₁.Tight b b'} {φ' : K₂.Tight c c'}
    {ψ' : K₂.Tight d d'} {p : K₁.Core f f'} {q : K₂.Core g g'} (hp : K₁.IsOver φ ψ p)
    (hq : K₂.IsOver φ' ψ' q) :
    T.map (f ×ₘ g) ◁ (iso ψ ψ').hom ≫
        (K₃.cell (tight φ φ') (tight ψ ψ') (core p q) (isOver_core hp hq)).hom =
      (T.mapComp (f ×ₘ g) (K₁.companion ψ ×ₘ K₂.companion ψ')).inv ≫
        T.map₂ ((K₁.cell φ ψ p hp).hom ×ₘ (K₂.cell φ' ψ' q hq).hom) ≫
        (T.mapComp (K₁.companion φ ×ₘ K₂.companion φ') (f' ×ₘ g')).hom ≫
        (iso φ φ').hom ▷ T.map (f' ×ₘ g')

namespace BifunctorCompanions

variable {K₁ : Companions.{t, s} A} {K₂ : Companions.{t, s} B} {K₃ : Companions.{t, s} E}
  {T : A × B ⥤ᵖ E} [P : BifunctorCompanions K₁ K₂ K₃ T] {a a' a'' : A} {b b' b'' : B}

/-- The value at marked 1-morphisms is marked by the value. -/
instance marked (f : a ⟶ a') (g : b ⟶ b') [mf : K₁.Marked f] [mg : K₂.Marked g] :
    K₃.Marked (T.map (f ×ₘ g)) :=
  ⟨P.tight mf.tight mg.tight, T.map₂Iso (Iso.prod mf.iso mg.iso) ≪≫ P.iso mf.tight mg.tight⟩

/-- The marking of a value. -/
theorem iso_map (f : a ⟶ a') (g : b ⟶ b') [mf : K₁.Marked f] [mg : K₂.Marked g] :
    (Companions.Marked.iso (K := K₃) (f := T.map (f ×ₘ g))).hom =
      T.map₂ (mf.iso.hom ×ₘ mg.iso.hom) ≫ (P.iso mf.tight mg.tight).hom :=
  rfl

/-- The value at canonical 2-morphisms is canonical. -/
instance isCanonical_map₂ {f f' : a ⟶ a'} {g g' : b ⟶ b'} [mf : K₁.Marked f]
    [mf' : K₁.Marked f'] [mg : K₂.Marked g] [mg' : K₂.Marked g'] (η : f ⟶ f') (θ : g ⟶ g')
    [hη : K₁.IsCanonical η] [hθ : K₂.IsCanonical θ] :
    K₃.IsCanonical (T.map₂ (f := f ×ₘ g) (g := f' ×ₘ g') (η ×ₘ θ)) := by
  obtain ⟨u, hη⟩ := hη.out
  obtain ⟨u', hθ⟩ := hθ.out
  refine ⟨⟨congrArg₂ P.tight u u', ?_⟩⟩
  rw [iso_map, iso_map, ← PrelaxFunctor.map₂_comp_assoc, prod_comp, hη, hθ, Category.assoc]
  obtain ⟨tf', jf'⟩ := mf'
  obtain ⟨tg', jg'⟩ := mg'
  dsimp only at u u' ⊢
  subst u u'
  simp

/-- The value at canonical isomorphisms is canonical. -/
instance isCanonical_map₂Iso {f f' : a ⟶ a'} {g g' : b ⟶ b'} [K₁.Marked f] [K₁.Marked f']
    [K₂.Marked g] [K₂.Marked g'] (e : f ≅ f') (e' : g ≅ g') [K₁.IsCanonical e.hom]
    [K₂.IsCanonical e'.hom] :
    K₃.IsCanonical (T.map₂Iso (Iso.prod e e' : (f ×ₘ g : (a, b) ⟶ (a', b')) ≅ f' ×ₘ g')).hom :=
  isCanonical_map₂ e.hom e'.hom

/-- The comparison of an identity with the value at identities is canonical. -/
instance isCanonical_mapId (a : A) (b : B) :
    @Companions.IsCanonical _ _ K₃ _ _ (T.map (𝟙 a ×ₘ 𝟙 b)) (𝟙 (T.obj (a, b))) _ _
      (T.mapId (a, b)).hom := by
  refine ⟨⟨P.tight_refl a b, ?_⟩⟩
  rw [iso_map, Category.assoc]
  exact P.iso_id a b

/-- The comparison of a composite of values is canonical. -/
instance isCanonical_mapComp (f : a ⟶ a') (f' : a' ⟶ a'') (g : b ⟶ b') (g' : b' ⟶ b'')
    [mf : K₁.Marked f] [mf' : K₁.Marked f'] [mg : K₂.Marked g] [mg' : K₂.Marked g'] :
    @Companions.IsCanonical _ _ K₃ _ _ (T.map ((f ≫ f') ×ₘ (g ≫ g')))
      (T.map (f ×ₘ g) ≫ T.map (f' ×ₘ g')) _ _ (T.mapComp (f ×ₘ g) (f' ×ₘ g')).hom := by
  refine ⟨⟨P.tight_trans _ _ _ _, ?_⟩⟩
  have key : T.map₂
      ((mf.iso.hom ▷ f' ≫ K₁.companion mf.tight ◁ mf'.iso.hom) ×ₘ
        (mg.iso.hom ▷ g' ≫ K₂.companion mg.tight ◁ mg'.iso.hom)) =
      (T.mapComp (f ×ₘ g) (f' ×ₘ g')).hom ≫
        T.map₂ (mf.iso.hom ×ₘ mg.iso.hom) ▷ T.map (f' ×ₘ g') ≫
        T.map (K₁.companion mf.tight ×ₘ K₂.companion mg.tight) ◁
          T.map₂ (mf'.iso.hom ×ₘ mg'.iso.hom) ≫
        (T.mapComp (K₁.companion mf.tight ×ₘ K₂.companion mg.tight)
          (K₁.companion mf'.tight ×ₘ K₂.companion mg'.tight)).inv := by
    rw [show ((mf.iso.hom ▷ f' ≫ K₁.companion mf.tight ◁ mf'.iso.hom) ×ₘ
        (mg.iso.hom ▷ g' ≫ K₂.companion mg.tight ◁ mg'.iso.hom)) =
      (show (f ×ₘ g : (a, b) ⟶ (a', b')) ⟶
          (K₁.companion mf.tight ×ₘ K₂.companion mg.tight) from mf.iso.hom ×ₘ mg.iso.hom) ▷
          (f' ×ₘ g' : (a', b') ⟶ (a'', b'')) ≫
        (K₁.companion mf.tight ×ₘ K₂.companion mg.tight : (a, b) ⟶ (a', b')) ◁
          (show (f' ×ₘ g' : (a', b') ⟶ (a'', b'')) ⟶
            (K₁.companion mf'.tight ×ₘ K₂.companion mg'.tight) from mf'.iso.hom ×ₘ mg'.iso.hom)
      from rfl]
    rw [PrelaxFunctor.map₂_comp, T.map₂_whisker_right, T.map₂_whisker_left]
    simp
  rw [Companions.iso_comp, iso_map]
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, iso_map,
    comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  rw [← whisker_exchange_assoc]
  calc _ = ((T.mapComp (f ×ₘ g) (f' ×ₘ g')).hom ≫
        T.map₂ (mf.iso.hom ×ₘ mg.iso.hom) ▷ T.map (f' ×ₘ g') ≫
        T.map (K₁.companion mf.tight ×ₘ K₂.companion mg.tight) ◁
          T.map₂ (mf'.iso.hom ×ₘ mg'.iso.hom) ≫
        (T.mapComp (K₁.companion mf.tight ×ₘ K₂.companion mg.tight)
          (K₁.companion mf'.tight ×ₘ K₂.companion mg'.tight)).inv) ≫
        ((T.mapComp (K₁.companion mf.tight ×ₘ K₂.companion mg.tight)
          (K₁.companion mf'.tight ×ₘ K₂.companion mg'.tight)).hom ≫
        (P.iso mf.tight mg.tight).hom ▷
          T.map (K₁.companion mf'.tight ×ₘ K₂.companion mg'.tight) ≫
        K₃.companion (P.tight mf.tight mg.tight) ◁ (P.iso mf'.tight mg'.tight).hom ≫
        (K₃.compIso (P.tight mf.tight mg.tight) (P.tight mf'.tight mg'.tight)).hom) := by
          simp; rfl
    _ = _ := by
      rw [← key, P.iso_comp]
      simp only [← Category.assoc, ← PrelaxFunctor.map₂_comp, prod_comp]
      simp [Companions.iso_comp]
      rfl

/-- Values at squares are squares on the values at their cores. -/
theorem isSquare {c c' : A} {d d' : B} {e e' : B} {f : a ⟶ a'} {f' : c ⟶ c'} {g : d ⟶ d'}
    {g' : e ⟶ e'} {x : a ⟶ c} {x' : a' ⟶ c'} {y : d ⟶ e} {y' : d' ⟶ e'} {mx : K₁.Marked x}
    {mx' : K₁.Marked x'} {my : K₂.Marked y} {my' : K₂.Marked y'} {σ : f ≫ x' ≅ x ≫ f'}
    {τ : g ≫ y' ≅ y ≫ g'} {p : K₁.Core f f'} {q : K₂.Core g g'} (hσ : K₁.IsSquare σ p)
    (hτ : K₂.IsSquare τ q) :
    K₃.IsSquare ((T.mapComp (f ×ₘ g) (x' ×ₘ y')).symm ≪≫
        T.map₂Iso (Iso.prod σ τ : ((f ≫ x') ×ₘ (g ≫ y') : (a, d) ⟶ (c', e')) ≅
          (x ≫ f') ×ₘ (y ≫ g')) ≪≫ T.mapComp (x ×ₘ y) (f' ×ₘ g')) (P.core p q) := by
  obtain ⟨o₁, e₁⟩ := hσ
  obtain ⟨o₂, e₂⟩ := hτ
  refine ⟨P.isOver_core o₁ o₂, ?_⟩
  have key := mapComp_naturality T (f := f ×ₘ g) (g := f' ×ₘ g') (x := x ×ₘ y)
    (x' := x' ×ₘ y') (σ.hom ×ₘ τ.hom) (_ ×ₘ _) (_ ×ₘ _) (_ ×ₘ _) (Prod.ext e₁ e₂)
  simp only [iso_map, comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc,
    Iso.trans_hom, Iso.symm_hom]
  erw [reassoc_of% key, P.cell_core o₁ o₂]

/-- Values at globular squares are globular squares. -/
theorem isTwoCell {f f' : a ⟶ a'} {g g' : b ⟶ b'} {e : f ≅ f'} {e' : g ≅ g'} {p : K₁.Core f f'}
    {q : K₂.Core g g'} (hp : K₁.IsTwoCell e p) (hq : K₂.IsTwoCell e' q) :
    K₃.IsTwoCell (T.map₂Iso (Iso.prod e e' : (f ×ₘ g : (a, b) ⟶ (a', b')) ≅ f' ×ₘ g'))
      (P.core p q) := by
  refine (isSquare hp hq).transport (T.mapId (a, b)) (T.mapId (a', b')) ?_
  exact mapId_naturality T (e.hom ×ₘ e'.hom : (f ×ₘ g : (a, b) ⟶ (a', b')) ⟶ f' ×ₘ g')

end BifunctorCompanions

end StatementNotions
