import Canon.Lemmas.MainEquivalence.DegreeParts.ComposedActions
import Canon.Lemmas.MainEquivalence.Kernels.ActedDuals
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.EquivariantProducts
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ExteriorArrows

/-!
# Charts of exterior products with actions

Let `ε : y ⊠ M ⟶ N` be a couniversal arrow of sheaves on the product of prestacks `W` and `T`, and
`w : E ⟶ z^* y` an arrow of sheaves on a chart `z : U ⟶ W` along which the arrows from exterior
products of `y` are seen.  If `E` has the dual `E'`, then `M` is the direct image along `U` of the
inverse image of `N`, twisted by `E'`.  This holds over every base `T₁ ⟶ T`, and it respects actions
of a group on `T` and on the sheaves.

Original citation: Grothendieck, Sur quelques points d'algèbre homologique.
See more: Stacks Project, Definition 39.12.1 and Lemma 39.12.2 (after Grothendieck, 1957).

## Main results

* `SatakeTheory.MainEquivalence.exists_isDirectImage_chart`: `M` as a direct image.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal DerivedGeometry DerivedGeometry.Prestack
open LanglandsSpectral SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

/-- Maps to a prestack whose points are pairs of points of two others. -/
theorem existsUnique_hom_of_isPullback {k : Type u} [CommRing k] {Z A B X : Prestack k} {a : Z ⟶ A}
    {b : Z ⟶ B} (h : IsPullback (Hom.points a) (Hom.points b) A.proj B.proj) (f : X ⟶ A)
    (g : X ⟶ B) : ∃! φ : X ⟶ Z, φ ≫ a = f ∧ φ ≫ b = g := by
  have := isIso_prodLift_of_isPullback h
  have hl (φ : X ⟶ Z) : φ ≫ prod.lift a b = prod.lift (φ ≫ a) (φ ≫ b) :=
    prod.hom_ext (by rw [Category.assoc, prod.lift_fst, prod.lift_fst])
      (by rw [Category.assoc, prod.lift_snd, prod.lift_snd])
  refine ⟨prod.lift f g ≫ inv (prod.lift a b), ?_, ?_⟩
  · have h₁ := hl (prod.lift f g ≫ inv (prod.lift a b))
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id] at h₁
    have h₂ := congrArg (· ≫ prod.fst A B) h₁
    have h₃ := congrArg (· ≫ prod.snd A B) h₁
    simp only [prod.lift_fst, prod.lift_snd] at h₂ h₃
    exact ⟨h₂.symm, h₃.symm⟩
  · rintro φ ⟨rfl, rfl⟩
    rw [← hl, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

variable {k : Type u} [Field k] [CharZero k]

/-- Inverse images along maps that compose, as monoidal functors. -/
theorem exists_monoidal_colourPullback_of_comp {A B C : Prestack k} {σ : A ⟶ B} {s : B ⟶ C}
    {j : A ⟶ C} (h : σ ≫ s = j) : ∃ e : colourPullback s ⋙ colourPullback σ ≅ colourPullback j,
      NatTrans.IsMonoidal e.hom ∧
        ∀ X, e.inv.app X = eqToHom (Functor.congr_obj (colourPullback_of_comp h) X).symm := by
  subst h
  obtain ⟨e, he, he'⟩ := exists_colourPullback_comp σ s
  refine ⟨e, he, fun X => ?_⟩
  rw [← cancel_epi (e.hom.app X), Iso.hom_inv_id_app, (he' X).choose_spec, eqToHom_trans,
    eqToHom_refl]

namespace ActedSheaf

variable {H : Type*} [Group H] {T Z : Prestack k} {s : H → (T ⟶ T)}
  {hs : ∀ σ τ, s σ ≫ s τ = s (σ * τ)}

/-- **Inverse images of products.** -/
theorem exists_iso_tensor_pullback {v : H → (Z ⟶ Z)} (hv : ∀ σ τ, v σ ≫ v τ = v (σ * τ)) (t : Z ⟶ T)
    (ht : ∀ σ, v σ ≫ t = t ≫ s σ) (M N : ActedSheaf hs) :
    ∃ i : ((M.tensor N).pullback hv t ht).obj ≅
      ((M.pullback hv t ht).tensor (N.pullback hv t ht)).obj,
        ActedObject.IsEquivariant _ _ i.hom :=
  let i : ((M.pullback hv t ht).tensor (N.pullback hv t ht)).obj ≅
      ((M.tensor N).pullback hv t ht).obj :=
    Functor.Monoidal.μIso (colourPullback t) M.obj N.obj
  ⟨i.symm, ActedObject.IsEquivariant.inv (θ := i) (isEquivariant_μ hv t ht M N)⟩

/-- **Moving a sheaf with a dual to the other side** keeps arrows that respect the actions. -/
theorem isEquivariant_tensorLeftHomEquiv {B : Prestack k} {r : T ⟶ B} (hr : ∀ σ, s σ ≫ r = r)
    {E E' : sheafColours B} [ExactPairing E' E] {M N : ActedSheaf hs}
    {b : (colourPullback r).obj E ⊗ M.obj ⟶ N.obj}
    (hb : ((ofBase hr E).tensor M).IsEquivariant N b) :
    letI := Functor.Monoidal.mapExactPairing (colourPullback r) E' E
    M.IsEquivariant ((ofBase hr E').tensor N) (tensorLeftHomEquiv M.obj
      ((colourPullback r).obj E') ((colourPullback r).obj E) N.obj b) := fun σ => by
  obtain ⟨i, hi, hi'⟩ := exists_monoidal_colourPullback_of_comp (hr σ)
  have h := comp_map_tensorLeftHomEquiv (Y := E') i (b := b) (m := (M.move σ).hom)
    (n := (N.move σ).hom) (by
      rw [hi']
      exact (Category.assoc _ _ _).symm.trans (hb σ))
  rw [hi'] at h
  exact h

end ActedSheaf

variable {W U T Z C : Prestack k} {z : U ⟶ W} {p : Z ⟶ W} {t : Z ⟶ T} {p' : C ⟶ U} {t' : C ⟶ T}
  {ζ : C ⟶ Z} (hp : p' ≫ z = ζ ≫ p) (ht : ζ ≫ t = t')

section

variable {H : Type*} [Group H] {s : H → (T ⟶ T)} {hs : ∀ σ τ, s σ ≫ s τ = s (σ * τ)}
  {v : H → (Z ⟶ Z)} {hv : ∀ σ τ, v σ ≫ v τ = v (σ * τ)} (hvp : ∀ σ, v σ ≫ p = p)
  (hvt : ∀ σ, v σ ≫ t = t ≫ s σ) {c : H → (C ⟶ C)} (hc : ∀ σ τ, c σ ≫ c τ = c (σ * τ))
  (hcp : ∀ σ, c σ ≫ p' = p') (hct : ∀ σ, c σ ≫ t' = t' ≫ s σ) (hcζ : ∀ σ, c σ ≫ ζ = ζ ≫ v σ)

/-- Exterior products of an arrow with a sheaf respect the actions on it. -/
theorem isEquivariant_exteriorArrow {y : sheafColours W} {E : sheafColours U}
    (w : E ⟶ (colourPullback z).obj y) (M : ActedSheaf hs) :
    ((ActedSheaf.ofBase hcp E).tensor (M.pullback hc t' hct)).IsEquivariant
      (((ActedSheaf.ofBase hvp y).tensor (M.pullback hv t hvt)).pullback hc ζ hcζ)
        (exteriorArrow hp ht w M.obj) := by
  have h := Functor.congr_obj ((colourPullback_of_comp hp).trans (colourPullback_comp rfl)) y
  have h₁ : (ActedSheaf.ofBase (ht := hc) hcp E).IsEquivariant
      ((ActedSheaf.ofBase (ht := hv) hvp y).pullback hc ζ hcζ)
        (squareArrow ((colourPullback_of_comp hp).trans (colourPullback_comp rfl)) w) :=
    (ActedObject.isEquivariant_ofFixed (fun σ => colourPullback_of_comp (hcp σ)) w).comp
      (ActedObject.isEquivariant_eqToHom_ofFixed_map _ _ _ h)
  have h₂ : (M.pullback hc t' hct).IsEquivariant ((M.pullback hv t hvt).pullback hc ζ hcζ)
      (eqToHom (Functor.congr_obj (colourPullback_of_comp ht) M.obj).symm) :=
    M.isEquivariant_eqToHom_map _ _ _ (colourPullback_of_comp ht).symm
  exact (ActedSheaf.isEquivariant_tensorHom h₁ h₂).comp
    (ActedSheaf.isEquivariant_μ hc ζ hcζ (ActedSheaf.ofBase hvp y) (M.pullback hv t hvt))

/-- The chart of an exterior product over the same base. -/
theorem exists_isDirectImage_dual {y : sheafColours W} {E E' : sheafColours U} [ExactPairing E' E]
    (w : E ⟶ (colourPullback z).obj y) (M : ActedSheaf hs) (N : ActedSheaf hv)
    (hw : ∀ A : sheafColours T, Function.Bijective
      fun φ : (colourPullback p).obj y ⊗ (colourPullback t).obj A ⟶ N.obj =>
        exteriorArrow hp ht w A ≫ (colourPullback ζ).map φ)
    {ε : ((ActedSheaf.ofBase hvp y).tensor (M.pullback hv t hvt)).obj ⟶ N.obj}
    (hε : ∀ A : sheafColours T, Function.Bijective fun φ : A ⟶ M.obj =>
      (colourPullback p).obj y ◁ (colourPullback t).map φ ≫ ε)
    (hε' : ((ActedSheaf.ofBase hvp y).tensor (M.pullback hv t hvt)).IsEquivariant N ε) :
    ∃ θ : (colourPullback t').obj M.obj ⟶
        (colourPullback p').obj E' ⊗ (colourPullback ζ).obj N.obj,
      IsDirectImage t' θ ∧ (M.pullback hc t' hct).IsEquivariant
        ((ActedSheaf.ofBase hcp E').tensor (N.pullback hc ζ hcζ)) θ := by
  let := Functor.Monoidal.mapExactPairing (colourPullback p') E' E
  let T (X : sheafColours C) := tensorLeftHomEquiv X ((colourPullback p').obj E')
    ((colourPullback p').obj E) ((colourPullback ζ).obj N.obj)
  refine ⟨T _ (exteriorArrow hp ht w M.obj ≫ (colourPullback ζ).map ε), fun A => ?_,
    ActedSheaf.isEquivariant_tensorLeftHomEquiv hcp
      ((isEquivariant_exteriorArrow hp ht hvp hvt hc hcp hct hcζ w M).comp
        (hε'.map (colourPullback ζ) _))⟩
  refine Eq.mp (congrArg Function.Bijective (funext fun φ => ?_))
    ((T _).bijective.comp ((hw A).comp (hε A)))
  rw [comp_tensorLeftHomEquiv, reassoc_of% exteriorArrow_naturality hp ht w φ]
  exact congrArg (fun x => T _ (exteriorArrow hp ht w A ≫ x)) (Functor.map_comp _ _ _)

end

variable [SSet.Quasicategory (DGAlgebra k)]
  (hU : HasCompactUnits (isModuleFamily_moduleFamilyProj k) (𝟙 (DGAlgebra k)) (dgPoints.algebra U))
  (hZ : IsPullback (Hom.points p) (Hom.points t) W.proj T.proj)
  (hC : IsPullback (Hom.points p') (Hom.points t') U.proj T.proj) {T₁ Z₁ C₁ : Prestack k}
  {g : T₁ ⟶ T} {G : Z₁ ⟶ Z} {t₁ : Z₁ ⟶ T₁} (hG : G ≫ t = t₁ ≫ g) {x : C₁ ⟶ Z₁} {p₁ : C₁ ⟶ U}
  {e : C₁ ⟶ T₁} (hx : x ≫ t₁ = e) (hp₁ : p₁ ≫ z = (x ≫ G) ≫ p)
  (hC₁ : IsPullback (Hom.points p₁) (Hom.points e) U.proj T₁.proj) {H : Type*} [Group H]
  {s : H → (T ⟶ T)} {hs : ∀ σ τ, s σ ≫ s τ = s (σ * τ)} {s₁ : H → (T₁ ⟶ T₁)}
  (hs₁ : ∀ σ τ, s₁ σ ≫ s₁ τ = s₁ (σ * τ)) (hg : ∀ σ, s₁ σ ≫ g = g ≫ s σ) {v : H → (Z ⟶ Z)}
  {hv : ∀ σ τ, v σ ≫ v τ = v (σ * τ)} (hvp : ∀ σ, v σ ≫ p = p) (hvt : ∀ σ, v σ ≫ t = t ≫ s σ)
  {v₁ : H → (Z₁ ⟶ Z₁)} (hv₁ : ∀ σ τ, v₁ σ ≫ v₁ τ = v₁ (σ * τ)) (hvG : ∀ σ, v₁ σ ≫ G = G ≫ v σ)
  {r : H → (C₁ ⟶ C₁)} (hr : ∀ σ τ, r σ ≫ r τ = r (σ * τ)) (hrx : ∀ σ, r σ ≫ x = x ≫ v₁ σ)
  (hre : ∀ σ, r σ ≫ e = e ≫ s₁ σ) {C₂ : Prestack k} {ρ : C₁ ⟶ C₂} {p₂ : C₂ ⟶ U} (hρ₂ : ρ ≫ p₂ = p₁)
  (hρ : ∀ σ, r σ ≫ ρ = ρ)

include hU hZ hC hG hx hp₁ hC₁ hρ₂

/-- **The chart of an exterior product, with an action**: if `ε : y ⊠ M ⟶ N` is couniversal and
respects the actions over `T`, then over `T₁ ⟶ T` the sheaf `M` is the direct image of `N` on the
chart, twisted by `E'`, and this respects the actions. -/
theorem exists_isDirectImage_chart {y : sheafColours W} {E E' : sheafColours U} [ExactPairing E' E]
    (w : E ⟶ (colourPullback z).obj y) (M : ActedSheaf hs) (N : ActedSheaf hv)
    (hw : ∀ A : sheafColours T, Function.Bijective
      fun φ : (colourPullback p).obj y ⊗ (colourPullback t).obj A ⟶ N.obj =>
        exteriorArrow hp ht w A ≫ (colourPullback ζ).map φ)
    {ε : ((ActedSheaf.ofBase hvp y).tensor (M.pullback hv t hvt)).obj ⟶ N.obj}
    (hε : ∀ A : sheafColours T, Function.Bijective fun φ : A ⟶ M.obj =>
      (colourPullback p).obj y ◁ (colourPullback t).map φ ≫ ε)
    (hε' : ∀ σ, (((ActedSheaf.ofBase hvp y).tensor (M.pullback hv t hvt)).move σ).hom ≫
      (colourPullback (v σ)).map ε = ε ≫ (N.move σ).hom) :
    ∃ β : ((M.pullback hs₁ g hg).pullback hr e hre).obj ⟶ ((ActedSheaf.ofBase hρ
        ((colourPullback p₂).obj E')).tensor ((N.pullback hv₁ G hvG).pullback hr x hrx)).obj,
      IsDirectImage e β ∧ ∀ σ, (((M.pullback hs₁ g hg).pullback hr e hre).move σ).hom ≫
        (colourPullback (r σ)).map β = β ≫ (((ActedSheaf.ofBase hρ
          ((colourPullback p₂).obj E')).tensor ((N.pullback hv₁ G hvG).pullback hr x hrx)).move
            σ).hom := by
  have extZ {A : Prestack k} {a b : A ⟶ Z} (h : a ≫ p = b ≫ p) (h' : a ≫ t = b ≫ t) : a = b :=
    (existsUnique_hom_of_isPullback hZ _ _).unique ⟨h, h'⟩ ⟨rfl, rfl⟩
  have extC {A : Prestack k} {a b : A ⟶ C} (h : a ≫ p' = b ≫ p') (h' : a ≫ t' = b ≫ t') : a = b :=
    (existsUnique_hom_of_isPullback hC _ _).unique ⟨h, h'⟩ ⟨rfl, rfl⟩
  choose c hcp hct using fun σ => (existsUnique_hom_of_isPullback hC p' (t' ≫ s σ)).exists
  obtain ⟨κ, hκp, hκt⟩ := (existsUnique_hom_of_isPullback hC p₁ (e ≫ g)).exists
  have hc σ τ : c σ ≫ c τ = c (σ * τ) := extC (by simp [hcp]) (by simp [hct, reassoc_of% hct, hs])
  have hcζ σ : c σ ≫ ζ = ζ ≫ v σ := extZ (by simp [hvp, ← hp, reassoc_of% hcp])
    (by simp [hvt, ht, hct, reassoc_of% ht])
  have hκζ : κ ≫ ζ = x ≫ G := extZ (by simp [← hp, reassoc_of% hκp, hp₁])
    (by simp [ht, hκt, hG, reassoc_of% hx])
  have hκc σ : r σ ≫ κ = κ ≫ c σ := extC (by simp [hκp, hcp, ← hρ₂, reassoc_of% hρ])
    (by simp [hκt, hct, reassoc_of% hκt, reassoc_of% hre, hg])
  obtain ⟨θ, hθ, hθ'⟩ := exists_isDirectImage_dual hp ht hvp hvt hc hcp hct hcζ (E' := E') w M N hw
    hε hε'
  have sq : IsPullback (Hom.points κ) (Hom.points e) (Hom.points t') (Hom.points g) := by
    refine IsPullback.of_right (h₁₂ := Hom.points p') (v₁₃ := U.proj) (h₂₂ := T.proj) ?_
      (congrArg Hom.points hκt) hC
    have h : Hom.points κ ≫ Hom.points p' = Hom.points p₁ := congrArg Hom.points hκp
    rwa [Hom.points_proj, h]
  have hβ := hθ.pullImage_of_leftFibration
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) hC U.property)
      (exists_rightAdjoint_of_isPullback hU hC).1 (isPullback_dgPointsMap_of_points sq hκt) hκt
  have h₁ := Functor.congr_obj ((colourPullback_of_comp (hκp.trans hρ₂.symm)).trans
    (colourPullback_comp (rfl : ρ ≫ p₂ = _))) E'
  have h₂ := (colourPullback_of_comp hκζ).trans (colourPullback_comp rfl)
  have h₃ := (colourPullback_of_comp hκt.symm).trans (colourPullback_comp rfl)
  have e₁ : ((M.pullback hs₁ g hg).pullback hr e hre).IsEquivariant
      ((M.pullback hc t' hct).pullback hr κ hκc) (eqToHom (Functor.congr_obj h₃ M.obj)) :=
    M.isEquivariant_eqToHom_square _ _ _ _ h₃
  obtain ⟨β, hβ, hβ'⟩ : ∃ β : ((M.pullback hs₁ g hg).pullback hr e hre).obj ⟶
      (((ActedSheaf.ofBase hcp E').tensor (N.pullback hc ζ hcζ)).pullback hr κ hκc).obj,
      IsDirectImage e β ∧ ((M.pullback hs₁ g hg).pullback hr e hre).IsEquivariant _ β :=
    ⟨pullImage hκt θ, hβ, e₁.comp (hθ'.map (colourPullback κ) _)⟩
  obtain ⟨i, hi⟩ : ∃ i : ((ActedSheaf.ofBase (ht := hc) hcp E').pullback hr κ hκc).obj ≅
      (ActedSheaf.ofBase (ht := hr) hρ ((colourPullback p₂).obj E')).obj,
        ActedObject.IsEquivariant _ _ i.hom := ActedObject.exists_iso_ofFixed _ _ _ h₁
  obtain ⟨i', hi'⟩ : ∃ i' : ((N.pullback hc ζ hcζ).pullback hr κ hκc).obj ≅
      ((N.pullback hv₁ G hvG).pullback hr x hrx).obj, ActedObject.IsEquivariant _ _ i'.hom :=
    N.exists_iso_square _ _ _ _ h₂
  obtain ⟨j, hj⟩ := ActedSheaf.exists_iso_tensor_pullback hr κ hκc (ActedSheaf.ofBase hcp E')
    (N.pullback hc ζ hcζ)
  exact ⟨β ≫ (j ≪≫ (i ⊗ᵢ i')).hom, hβ.comp_iso _,
    hβ'.comp (hj.comp (ActedSheaf.isEquivariant_tensorHom hi hi'))⟩

end SatakeTheory.MainEquivalence

end
