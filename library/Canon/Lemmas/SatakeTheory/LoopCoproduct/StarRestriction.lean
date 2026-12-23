/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ProjectiveLineSections
import Canon.Lemmas.LanglandsSatake.Fibre.PushCover
import Canon.Lemmas.SatakeTheory.PinningPart2.IntegrateSupport
import Mathlib.CategoryTheory.Triangulated.Orthogonal

/-!
# Restriction of classes to a fibre

For the formal operations on holonomic complexes let `i : F ⟶ T` be a closed immersion, as that of a
fibre of a family over the line. Suppose that over the opens of a cover, closed under intersections,
a complex `K` is the direct image of one pulled back from the fibre of a product. Then inverse image
along `i` is bijective on the maps to `K` from the complexes pulled back from the point: the classes
of `K` are those of its fibre.

## Main results

* `SatakeTheory.LoopCoproduct.eq_zero_of_chart`: one member of the cover.
* `SatakeTheory.LoopCoproduct.bijective_star_map_of_cover`: restriction to the fibre.
-/

universe u v w

open CategoryTheory Limits Pretriangulated AlgebraicGeometry TopologicalSpace
  ClassicalLanglands.ProperComparison LanglandsSatake

noncomputable section

namespace SatakeTheory.LoopCoproduct

variable {k : Type u} [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)]
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)]
  (O : Operations H) {F T : SmoothVariety k}

/-- Inverse image along a closed immersion is bijective on the maps to a direct image from it. -/
theorem bijective_star_map_push (i : F ⟶ T) [IsClosedImmersion (toSchemeHom i)] (D : H T)
    {N : H F} {E : H T} (e : E ≅ (O.push i).obj N) :
    Function.Bijective fun f : D ⟶ E => (O.star i).map f := by
  have := (O.pushFullyFaithful_of_isClosedImmersion i).full
  have := (O.pushFullyFaithful_of_isClosedImmersion i).faithful
  let c : (O.star i).obj E ≅ N := (O.star i).mapIso e ≪≫ asIso ((O.starAdj i).counit.app N)
  have h : (fun f : D ⟶ E => (O.star i).map f) = ((Iso.refl _).homCongr c.symm) ∘
      ((O.starAdj i).homEquiv D N).symm ∘ ((Iso.refl _).homCongr e) := by
    funext f
    simp [c, Iso.homCongr, Adjunction.homEquiv_counit]
  rw [h]
  exact (Equiv.bijective _).comp ((Equiv.bijective _).comp (Equiv.bijective _))

/-- An object with zero fibres at the points of an open vanishes on it. -/
theorem vanishesOn_of_points {U : T.obj.left.Opens} {M : H T}
    (h : ∀ x : point ⟶ T, pointImage x ∈ U → IsZero ((O.star x).obj M)) : O.vanishesOn T U M := by
  refine O.isZero_of_point _ fun x => ?_
  refine (h (x ≫ openInclusion T U) ?_).of_iso (((O.star x).mapIso
    ((O.nonempty_star_iso_pull (openInclusion T U)).some.symm.app M)) ≪≫
      (O.starComp x (openInclusion T U)).some.app M)
  exact (toSchemeHom x default).2

/-- Inverse images vanish on the preimage of an open on which the object does. -/
theorem vanishesOn_star (i : F ⟶ T) {U : T.obj.left.Opens} {M : H T} (hM : O.vanishesOn T U M) :
    O.vanishesOn F (toSchemeHom i ⁻¹ᵁ U) ((O.star i).obj M) := vanishesOn_of_points O fun x hx =>
  (O.isZero_star_of_vanishesOn hM (x ≫ i) fun p => Subsingleton.elim default p ▸ hx).of_iso
    ((O.starComp x i).some.app M)

/-- At a point off a closed immersion the direct images from it have zero fibre. -/
theorem isZero_star_push (i : F ⟶ T) [IsClosedImmersion (toSchemeHom i)] (N : H F) (x : point ⟶ T)
    (hx : pointImage x ∉ Set.range (toSchemeHom i)) :
    IsZero ((O.star x).obj ((O.push i).obj N)) := by
  let U : T.obj.left.Opens := ⟨_, (toSchemeHom i).isClosedEmbedding.isClosed_range.isOpen_compl⟩
  refine O.isZero_star_of_vanishesOn (U := U) (O.vanishesOn_push i (O.vanishesOn_mono
    (U := ⊥) (fun p hp => (hp ⟨p, rfl⟩).elim) (O.vanishesOn_bot N))) x fun p => ?_
  exact Subsingleton.elim default p ▸ hx

section Triangle

variable (i : F ⟶ T) [IsClosedImmersion (toSchemeHom i)] {D : H T} {R : Triangle (H T)}
  (hR : R ∈ distTriang _) (h₁ : IsZero ((O.star i).obj R.obj₁)) {N : H F}
  (e : R.obj₃ ≅ (O.push i).obj N)

include hR h₁ e

/-- In a triangle `C ⟶ K ⟶ E ⟶` with `i^* C = 0` and `E` a direct image from `F`, an object on whose
maps to `K` the restriction `i^*` is bijective has no maps to `C`. -/
theorem eq_zero_of_bijective_star (hinj : Function.Injective fun f : D ⟶ R.obj₂ => (O.star i).map f)
    (hsurj : Function.Surjective fun f : D⟦(1 : ℤ)⟧ ⟶ R.obj₂ => (O.star i).map f)
    (g : D ⟶ R.obj₁) : g = 0 := by
  have hg : g ≫ R.mor₁ = 0 := hinj (by
    dsimp only
    rw [Functor.map_comp, h₁.eq_of_tgt ((O.star i).map g) 0, zero_comp, Functor.map_zero])
  obtain ⟨h, hh⟩ := Triangle.coyoneda_exact₁ R hR (g⟦(1 : ℤ)⟧' ) (by
    rw [← Functor.map_comp, hg, Functor.map_zero])
  have : IsIso ((O.star i).map R.mor₂) :=
    (Triangle.isZero₁_iff_isIso₂ _ ((O.star i).map_distinguished _ hR)).1 h₁
  obtain ⟨f, hf⟩ := hsurj ((O.star i).map h ≫ inv ((O.star i).map R.mor₂))
  have hf' : f ≫ R.mor₂ = h := (bijective_star_map_push O i _ e).1 (by
    dsimp only at hf ⊢
    rw [Functor.map_comp, hf, Category.assoc, IsIso.inv_hom_id, Category.comp_id])
  refine (shiftFunctor (H T) (1 : ℤ)).map_injective ?_
  rw [Functor.map_zero, hh, ← hf', Category.assoc, comp_distTriang_mor_zero₂₃ R hR, comp_zero]

/-- In such a triangle `i^*` is bijective on the maps to `K` from an object without maps to `C`. -/
theorem bijective_star_of_eq_zero (h : ∀ g : D ⟶ R.obj₁, g = 0)
    (h' : ∀ g : D ⟶ R.obj₁⟦(1 : ℤ)⟧, g = 0) :
    Function.Bijective fun f : D ⟶ R.obj₂ => (O.star i).map f := by
  have : IsIso ((O.star i).map R.mor₂) :=
    (Triangle.isZero₁_iff_isIso₂ _ ((O.star i).map_distinguished _ hR)).1 h₁
  have hb := bijective_star_map_push O i D e
  refine ⟨fun f f' w => ?_, fun s => ?_⟩
  · refine sub_eq_zero.1 ?_
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ R hR (f - f') (by
      refine (Preadditive.sub_comp _ _ _).trans (sub_eq_zero.2 (hb.1 ?_))
      dsimp only at w ⊢
      rw [Functor.map_comp, w, Functor.map_comp])
    rw [hg, h g, zero_comp]
  · obtain ⟨t, ht⟩ := hb.2 (s ≫ (O.star i).map R.mor₂)
    obtain ⟨f, rfl⟩ := Triangle.coyoneda_exact₃ R hR t (h' _)
    refine ⟨f, (cancel_mono ((O.star i).map R.mor₂)).1 ?_⟩
    rw [← Functor.map_comp]
    exact ht

end Triangle

/-- **One member of the cover.** In a triangle `C ⟶ K ⟶ E ⟶` with `i^* C = 0` and `E` a direct image
from `F`, let `K` be over an open `U` the direct image of `q^* Z` along a closed immersion `γ`, for
a projection `q` with a section `σ` onto what lies in `F`. Then over `U` the objects pulled back
from the point have no maps to `C`. -/
theorem eq_zero_of_chart [IsAlgClosed k] (i : F ⟶ T) [IsClosedImmersion (toSchemeHom i)]
    {R : Triangle (H T)} (hR : R ∈ distTriang _) (h₁ : IsZero ((O.star i).obj R.obj₁)) {N : H F}
    (e : R.obj₃ ≅ (O.push i).obj N) {U : T.obj.left.Opens} {T₂ V₂ : SmoothVariety k}
    (γ : T₂ ⟶ restrictOpen T U) [IsClosedImmersion (toSchemeHom γ)] (q : T₂ ⟶ V₂) (σ : V₂ ⟶ T₂)
    (hσ : σ ≫ q = 𝟙 V₂) (φ : V₂ ⟶ F) (hφ : σ ≫ γ ≫ openInclusion T U = φ ≫ i)
    (hfib : ∀ (y : point ⟶ T₂) (x : point ⟶ F), x ≫ i = y ≫ γ ≫ openInclusion T U →
      ∃ v, v ≫ σ = y)
    (hq : (O.star q).FullyFaithful) {Z : H V₂}
    (eK : (O.pull (openInclusion T U)).obj R.obj₂ ≅ (O.push γ).obj ((O.star q).obj Z)) (B : H point)
    (g : (O.star (toPoint (restrictOpen T U))).obj B ⟶ (O.pull (openInclusion T U)).obj R.obj₁) :
    g = 0 := by
  have : IsClosedImmersion (toSchemeHom σ) := isClosedImmersion_of_comp_eq_id hσ
  have := (O.pushFullyFaithful_of_isClosedImmersion γ).full
  have := (O.pushFullyFaithful_of_isClosedImmersion γ).faithful
  let j := openInclusion T U
  obtain ⟨ej⟩ := O.nonempty_star_iso_pull j
  -- fibres over the open
  have fib : ∀ {X : SmoothVariety k} (x : X ⟶ restrictOpen T U) (M : H T),
      Nonempty ((O.star x).obj ((O.pull j).obj M) ≅ (O.star (x ≫ j)).obj M) := fun x M =>
    ⟨(O.star x).mapIso (ej.symm.app M) ≪≫ (O.starComp x j).some.app M⟩
  have hzero : ∀ x : point ⟶ T, pointImage x ∈ Set.range (toSchemeHom i) →
      IsZero ((O.star x).obj R.obj₁) := fun x hx => by
    obtain ⟨x', rfl⟩ := exists_point_lift i x hx
    exact ((O.star x').map_isZero h₁).of_iso ((O.starComp x' i).some.app _).symm
  have hzero₃ : ∀ x : point ⟶ T, pointImage x ∉ Set.range (toSchemeHom i) →
      IsZero ((O.star x).obj R.obj₃) := fun x hx =>
    (isZero_star_push O i N x hx).of_iso ((O.star x).mapIso e)
  -- `C` is supported on the chart
  let W : (restrictOpen T U).obj.left.Opens :=
    ⟨_, (toSchemeHom γ).isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hC : O.vanishesOn _ W ((O.pull j).obj R.obj₁) := vanishesOn_of_points O fun x hx => by
    refine IsZero.of_iso ?_ (fib x _).some
    by_cases hxi : pointImage (x ≫ j) ∈ Set.range (toSchemeHom i)
    · exact hzero _ hxi
    refine Triangle.isZero₁_of_isZero₂₃ _ ((O.star (x ≫ j)).map_distinguished _ hR) ?_
      (hzero₃ _ hxi)
    exact (isZero_star_push O γ _ x hx).of_iso ((fib x _).some.symm ≪≫ (O.star x).mapIso eK)
  obtain ⟨C', ⟨eC⟩⟩ := exists_iso_push_of_vanishesOn O γ (U := W) (fun _ => Iff.rfl) hC
  refine (bijective_star_map_push O γ _ eC).1 ?_
  -- the triangle on the chart
  let R' := (O.star γ).mapTriangle.obj ((O.pull j).mapTriangle.obj R)
  have hR' : R' ∈ distTriang _ := (O.star γ).map_distinguished _ ((O.pull j).map_distinguished _ hR)
  have h₁' : IsZero ((O.star σ).obj R'.obj₁) := by
    refine ((O.star φ).map_isZero h₁).of_iso ((O.star σ).mapIso (fib γ _).some ≪≫
      (O.starComp σ (γ ≫ j)).some.app _ ≪≫ (eqToIso (congrArg O.star hφ)).app _ ≪≫
        (O.starComp φ i).some.symm.app _)
  let W' : T₂.obj.left.Opens :=
    ⟨_, (toSchemeHom σ).isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hE : O.vanishesOn _ W' R'.obj₃ := vanishesOn_of_points O fun y hy => by
    refine (hzero₃ (y ≫ γ ≫ j) fun hyi => ?_).of_iso ((O.star y).mapIso (fib γ _).some ≪≫
      (O.starComp y (γ ≫ j)).some.app _)
    obtain ⟨x, hx⟩ := exists_point_lift i _ hyi
    obtain ⟨v, rfl⟩ := hfib y x hx
    exact hy ⟨_, rfl⟩
  obtain ⟨E', ⟨eE⟩⟩ := exists_iso_push_of_vanishesOn O σ (U := W') (fun _ => Iff.rfl) hE
  let eD : (O.star γ).obj ((O.star (toPoint (restrictOpen T U))).obj B) ≅
      (O.star q).obj ((O.star (toPoint V₂)).obj B) :=
    (O.starComp γ (toPoint _)).some.app B ≪≫
      (eqToIso (congrArg O.star (hom_ext_point _ (q ≫ toPoint V₂)))).app B ≪≫
        (O.starComp q (toPoint V₂)).some.symm.app B
  let eL : R'.obj₂ ≅ (O.star q).obj Z :=
    (O.star γ).mapIso eK ≪≫ asIso ((O.starAdj γ).counit.app _)
  have c : O.star q ⋙ O.star σ ≅ 𝟭 _ := (O.starComp σ q).some ≪≫ eqToIso (congrArg O.star hσ) ≪≫
    (O.star_id V₂).some
  refine (eq_zero_of_bijective_star O σ hR' h₁' eE
    (bijective_map_of_comp_iso c (Functor.FullyFaithful.id _) hq eD eL).1
    (bijective_map_of_comp_iso c (Functor.FullyFaithful.id _) hq
      ((shiftFunctor _ (1 : ℤ)).mapIso eD ≪≫ ((O.star q).commShiftIso (1 : ℤ)).symm.app _)
        eL).2 _).trans ?_
  exact ((O.star γ).map_zero _ _).symm

/-- The shifts of an inverse image are inverse images. -/
theorem isStableUnderShift_essImage_star (f : F ⟶ T) :
    (O.star f).essImage.IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨by
    rintro D ⟨B, ⟨e⟩⟩
    exact ⟨B⟦n⟧, ⟨((O.star f).commShiftIso n).app B ≪≫ (shiftFunctor _ n).mapIso e⟩⟩⟩

/-- **Restriction to the fibre.** If the opens of a family closed under intersections cover `T` by
finitely many of them and over each `K` is zero or has a chart as in `eq_zero_of_chart`, then `i^*`
is bijective on the maps to `K` from the objects pulled back from the point. -/
theorem bijective_star_map_of_cover [IsAlgClosed k] (i : F ⟶ T) [IsClosedImmersion (toSchemeHom i)]
    (K : H T) {ι : Type*} [Finite ι] (U : ι → T.obj.left.Opens) (hU : ∀ p, ∃ i, p ∈ U i)
    (G : Set T.obj.left.Opens) (hG : ∀ U ∈ G, ∀ V ∈ G, U ⊓ V ∈ G) (hUG : ∀ i, U i ∈ G)
    (hK : ∀ U ∈ G, O.vanishesOn T U K ∨ ∃ (T₂ V₂ : SmoothVariety k) (γ : T₂ ⟶ restrictOpen T U)
      (q : T₂ ⟶ V₂) (σ : V₂ ⟶ T₂) (φ : V₂ ⟶ F) (Z : H V₂), IsClosedImmersion (toSchemeHom γ) ∧
        σ ≫ q = 𝟙 V₂ ∧ σ ≫ γ ≫ openInclusion T U = φ ≫ i ∧
        (∀ (y : point ⟶ T₂) (x : point ⟶ F), x ≫ i = y ≫ γ ≫ openInclusion T U →
          ∃ v, v ≫ σ = y) ∧ Nonempty (O.star q).FullyFaithful ∧
        Nonempty ((O.pull (openInclusion T U)).obj K ≅ (O.push γ).obj ((O.star q).obj Z)))
    {D : H T} (hD : (O.star (toPoint T)).essImage D) :
    Function.Bijective fun f : D ⟶ K => (O.star i).map f := by
  have := (O.pushFullyFaithful_of_isClosedImmersion i).full
  have := (O.pushFullyFaithful_of_isClosedImmersion i).faithful
  obtain ⟨C, a, b, hT⟩ := distinguished_cocone_triangle₁ ((O.starAdj i).unit.app K)
  have hC : IsZero ((O.star i).obj C) :=
    Triangle.isZero₁_of_isIso₂ _ ((O.star i).map_distinguished _ hT)
      (inferInstanceAs (IsIso ((O.star i).map ((O.starAdj i).unit.app K))))
  have := isStableUnderShift_essImage_star O (toPoint T)
  suffices h : (O.star (toPoint T)).essImage.rightOrthogonal C from
    bijective_star_of_eq_zero O i hT hC (Iso.refl _) (fun g => h g hD) fun g =>
      (O.star (toPoint T)).essImage.rightOrthogonal.le_shift (1 : ℤ) _ h g hD
  refine (O.star (toPoint T)).essImage.rightOrthogonal.prop_of_iso ((O.push_id T).some.app C)
    (push_of_cover O (𝟙 T) _ U hU G hG hUG C fun U hUG => ?_)
  refine (O.star (toPoint T)).essImage.rightOrthogonal.prop_of_iso ((O.push_id T).some.symm.app _)
    fun D' f hD' => ?_
  obtain ⟨B, ⟨eB⟩⟩ := hD'
  let j := openInclusion T U
  obtain ⟨ej⟩ := O.nonempty_star_iso_pull j
  let eD : (O.star (toPoint (restrictOpen T U))).obj B ≅ (O.pull j).obj D' :=
    (eqToIso (congrArg O.star (hom_ext_point _ (j ≫ toPoint T)))).app B ≪≫
      (O.starComp j (toPoint T)).some.symm.app B ≪≫ (O.star j).mapIso eB ≪≫ ej.app D'
  refine ((O.openAdj j).homEquiv D' _).symm.injective ((cancel_epi eD.hom).1 ?_)
  have hg : ∀ g : (O.star (toPoint (restrictOpen T U))).obj B ⟶ (O.pull j).obj C, g = 0 := by
    intro g
    rcases hK U hUG with h0 | ⟨T₂, V₂, γ, q, σ, φ, Z, hγ, hσ, hφ, hfib, ⟨hq⟩, ⟨eK⟩⟩
    · refine IsZero.eq_of_tgt (Triangle.isZero₁_of_isZero₂₃ _
        ((O.pull j).map_distinguished _ hT) h0 (O.vanishesOn_push i (vanishesOn_star O i h0))) _ _
    · exact eq_zero_of_chart O i hT hC (Iso.refl _) γ q σ hσ φ hφ hfib hq eK B g
  exact (hg _).trans (hg _).symm

end SatakeTheory.LoopCoproduct

end
