/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.SupportFunctor
import Canon.Lemmas.SatakeTheory.LoopCoproduct.StarRestriction

/-!
# The part of a complex on a closed subset

For the formal operations on holonomic complexes the part of `M` off an open `U` is a map `M ⟶ K` to
an object that vanishes on `U`, universal among these: the restriction to the closed complement.
The fibres at points decide whether a map is of this kind, so inverse images respect it. On a
closed subvariety that holds the complement it is the direct image of the restriction of `M`.

## Main definitions

* `SatakeTheory.LoopCoproduct.IsClosedPart`: a map is the part of its source off an open.

## Main results

* `SatakeTheory.LoopCoproduct.isClosedPart_iff_points`: the fibres decide.
* `SatakeTheory.LoopCoproduct.IsClosedPart.star`: inverse images.
* `SatakeTheory.LoopCoproduct.IsClosedPart.nonempty_pull_iso_push`: the form on a chart.
-/

universe u v w

open CategoryTheory Limits Pretriangulated AlgebraicGeometry TopologicalSpace
  ClassicalLanglands.ProperComparison LanglandsSatake

noncomputable section

namespace SatakeTheory.LoopCoproduct

variable {k : Type u} [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)]
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)]
  (O : Operations H) {X Y : SmoothVariety k} {U : X.obj.left.Opens}

variable (U) in
/-- A map `t : M ⟶ K` is the part of `M` off `U`: `K` vanishes on `U` and every map from `M` to an
object vanishing on `U` factors uniquely through `t`. -/
structure IsClosedPart {M K : H X} (t : M ⟶ K) : Prop where
  /-- The target vanishes on the open. -/
  vanishesOn : O.vanishesOn X U K
  /-- The factorisation exists and is unique. -/
  bijective (N : H X) (hN : O.vanishesOn X U N) : Function.Bijective fun g : K ⟶ N => t ≫ g

variable (U) in
/-- Every object has a part off an open. -/
theorem exists_isClosedPart (M : H X) : ∃ (K : H X) (t : M ⟶ K), IsClosedPart O U t := by
  obtain ⟨L, ⟨adj⟩⟩ := O.exists_support_leftAdjoint U
  refine ⟨(L.obj M).obj, adj.unit.app M, (L.obj M).property, fun N hN => ?_⟩
  have h : (fun g : (L.obj M).obj ⟶ N => adj.unit.app M ≫ g) = adj.homEquiv M ⟨N, hN⟩ ∘
      (O.vanishesOn X U).fullyFaithfulι.homEquiv.symm := by
    funext g
    rw [Function.comp_apply, adj.homEquiv_unit]
    rfl
  rw [h]
  exact (Equiv.bijective _).comp (Equiv.bijective _)

variable {O}

/-- The cone of the part off `U` has no maps to the objects vanishing on `U`. -/
theorem IsClosedPart.eq_zero {M K C : H X} {t : M ⟶ K} {a : K ⟶ C} {b : C ⟶ M⟦(1 : ℤ)⟧}
    (ht : IsClosedPart O U t) (hT : Triangle.mk t a b ∈ distTriang _) {N : H X}
    (hN : O.vanishesOn X U N) (f : C ⟶ N) : f = 0 := by
  let e : (N⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧ ≅ N := (shiftFunctorCompIsoId (H X) (-1 : ℤ) 1 (by simp)).app N
  have h0 : t ≫ a = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have h1 : b ≫ t⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
  have haf : a ≫ f = 0 := (ht.bijective N hN).1 (show t ≫ a ≫ f = t ≫ 0 by
    rw [← Category.assoc, h0, zero_comp, comp_zero])
  obtain ⟨g, hg⟩ : ∃ g : M⟦(1 : ℤ)⟧ ⟶ N, f = b ≫ g := Triangle.yoneda_exact₃ _ hT f haf
  obtain ⟨g', hg'⟩ := (shiftFunctor (H X) (1 : ℤ)).map_surjective (g ≫ e.inv)
  obtain ⟨h, hh⟩ : ∃ h, t ≫ h = g' := (ht.bijective _ (vanishesOn_shift O hN (-1))).2 g'
  refine (cancel_mono e.inv).1 ?_
  rw [hg, Category.assoc, ← hg', ← hh, Functor.map_comp, ← Category.assoc, h1, zero_comp, zero_comp]

/-- The fibres of the part off `U` at the points off `U` are those of the object. -/
theorem IsClosedPart.isIso_star_map {M K : H X} {t : M ⟶ K} (ht : IsClosedPart O U t)
    (x : point ⟶ X) (hx : pointImage x ∉ U) : IsIso ((O.star x).map t) := by
  obtain ⟨C, a, b, hT⟩ := distinguished_cocone_triangle t
  refine (Triangle.isZero₃_iff_isIso₁ _ ((O.star x).map_distinguished _ hT)).1 ?_
  have hx' : O.vanishesOn X U ((O.push x).obj ((O.star x).obj C)) :=
    O.vanishesOn_push x (O.vanishesOn_mono (U := ⊥) (fun p hp => (hx (by
      rw [pointImage, Subsingleton.elim default p]; exact hp)).elim) (O.vanishesOn_bot _))
  refine (IsZero.iff_id_eq_zero _).2 (((O.starAdj x).homEquiv C _).injective ?_)
  exact (ht.eq_zero hT hx' _).trans (ht.eq_zero hT hx' _).symm

variable (O) in
/-- **The fibres at points decide** whether a map is the part off an open. -/
theorem isClosedPart_iff_points {M K : H X} (t : M ⟶ K) : IsClosedPart O U t ↔
    (∀ x : point ⟶ X, pointImage x ∈ U → IsZero ((O.star x).obj K)) ∧
      ∀ x : point ⟶ X, pointImage x ∉ U → IsIso ((O.star x).map t) := by
  refine ⟨fun h => ⟨fun x hx => O.isZero_star_of_vanishesOn h.vanishesOn x fun p =>
    Subsingleton.elim default p ▸ hx, h.isIso_star_map⟩, fun ⟨h0, h1⟩ => ?_⟩
  have hK := vanishesOn_of_points O h0
  obtain ⟨K', t', ht'⟩ := exists_isClosedPart O U M
  obtain ⟨g, rfl⟩ := (ht'.bijective K hK).2 t
  have hg : IsIso g := by
    obtain ⟨C, a, b, hT⟩ := distinguished_cocone_triangle g
    refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 (O.isZero_of_point C fun x => ?_)
    refine Triangle.isZero₃_of_isIso₁ _ ((O.star x).map_distinguished _ hT) ?_
    by_cases hx : pointImage x ∈ U
    · exact ⟨0, (O.isZero_star_of_vanishesOn ht'.vanishesOn x fun p =>
        Subsingleton.elim default p ▸ hx).eq_of_src _ _, (h0 x hx).eq_of_src _ _⟩
    · have := h1 x hx
      have := ht'.isIso_star_map x hx
      have : IsIso ((O.star x).map t' ≫ (O.star x).map g) := by
        rw [← Functor.map_comp]; exact h1 x hx
      exact IsIso.of_isIso_comp_left ((O.star x).map t') ((O.star x).map g)
  refine ⟨hK, fun N hN => ?_⟩
  have h := (ht'.bijective N hN).comp (asIso g).symm.homFromEquiv.bijective
  convert h using 2 with f
  simp [Iso.homFromEquiv]

/-- **Inverse images** of the part off an open are such parts. -/
theorem IsClosedPart.star (f : Y ⟶ X) {M K : H X} {t : M ⟶ K} (ht : IsClosedPart O U t)
    {V : Y.obj.left.Opens} (hV : ∀ y : point ⟶ Y, pointImage y ∈ V ↔ pointImage (y ≫ f) ∈ U) :
    IsClosedPart O V ((O.star f).map t) := by
  obtain ⟨h0, h1⟩ := (isClosedPart_iff_points O t).1 ht
  refine (isClosedPart_iff_points O _).2 ⟨fun y hy => ?_, fun y hy => ?_⟩
  · exact (h0 (y ≫ f) ((hV y).1 hy)).of_iso ((O.starComp y f).some.app K)
  · have := h1 (y ≫ f) fun h => hy ((hV y).2 h)
    exact (NatIso.isIso_map_iff (O.starComp y f).some t).2 this

/-- The parts of isomorphic objects are isomorphic. -/
theorem IsClosedPart.exists_iso {M M' K K' : H X} (e : M ≅ M') {t : M ⟶ K} {t' : M' ⟶ K'}
    (ht : IsClosedPart O U t) (ht' : IsClosedPart O U t') :
    ∃ e' : K ≅ K', t ≫ e'.hom = e.hom ≫ t' := by
  obtain ⟨f, hf⟩ := (ht.bijective K' ht'.vanishesOn).2 (e.hom ≫ t')
  obtain ⟨g, hg⟩ := (ht'.bijective K ht.vanishesOn).2 (e.inv ≫ t)
  dsimp only at hf hg
  refine ⟨⟨f, g, (ht.bijective K ht.vanishesOn).1 ?_, (ht'.bijective K' ht'.vanishesOn).1 ?_⟩, hf⟩
  · dsimp only
    rw [← Category.assoc, hf, Category.assoc, hg, e.hom_inv_id_assoc, Category.comp_id]
  · dsimp only
    rw [← Category.assoc, hg, Category.assoc, hf, e.inv_hom_id_assoc, Category.comp_id]

/-- **The form on a chart.** Let `γ` be a closed immersion in an open `W` whose image holds what of
`W` is off `U`, and `q` a map under which the points off `U` are those off `V₀`. The part off `U` of
a complex pulled back from the point is over `W` the direct image of that off `V₀`. -/
theorem IsClosedPart.nonempty_pull_iso_push [IsAlgClosed k] {V : SmoothVariety k}
    {W : X.obj.left.Opens} (γ : Y ⟶ restrictOpen X W) [IsClosedImmersion (toSchemeHom γ)]
    (hγ : ∀ x : point ⟶ restrictOpen X W, pointImage (x ≫ openInclusion X W) ∈ U ∨
      pointImage x ∈ Set.range (toSchemeHom γ)) (q : Y ⟶ V) {V₀ : V.obj.left.Opens}
    (hV₀ : ∀ y : point ⟶ Y, pointImage (y ≫ γ ≫ openInclusion X W) ∈ U ↔
      pointImage (y ≫ q) ∈ V₀) {B : H point} {K : H X} {t : (O.star (toPoint X)).obj B ⟶ K}
    (ht : IsClosedPart O U t) {Z : H V} {s : (O.star (toPoint V)).obj B ⟶ Z}
    (hs : IsClosedPart O V₀ s) :
    Nonempty ((O.pull (openInclusion X W)).obj K ≅ (O.push γ).obj ((O.star q).obj Z)) := by
  have := (O.pushFullyFaithful_of_isClosedImmersion γ).full
  have := (O.pushFullyFaithful_of_isClosedImmersion γ).faithful
  let j := openInclusion X W
  obtain ⟨ej⟩ := O.nonempty_star_iso_pull j
  let U' : Y.obj.left.Opens := toSchemeHom q ⁻¹ᵁ V₀
  have hU' : ∀ y : point ⟶ Y, pointImage y ∈ U' ↔ pointImage (y ≫ q) ∈ V₀ := fun y => Iff.rfl
  obtain ⟨e, -⟩ := (ht.star (γ ≫ j) (V := U') fun y => (hU' y).trans (hV₀ y).symm).exists_iso
    ((O.starComp (γ ≫ j) (toPoint X)).some.app B ≪≫
      (eqToIso (congrArg O.star (hom_ext_point _ (q ≫ toPoint V)))).app B ≪≫
        (O.starComp q (toPoint V)).some.symm.app B) (hs.star q hU')
  let R : (restrictOpen X W).obj.left.Opens :=
    ⟨_, (toSchemeHom γ).isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hK : O.vanishesOn _ R ((O.pull j).obj K) := vanishesOn_of_points O fun x hx =>
    (((isClosedPart_iff_points O t).1 ht).1 (x ≫ j) ((hγ x).resolve_right hx)).of_iso
      ((O.star x).mapIso (ej.symm.app K) ≪≫ (O.starComp x j).some.app K)
  obtain ⟨N, ⟨eN⟩⟩ := exists_iso_push_of_vanishesOn O γ (U := R) (fun _ => Iff.rfl) hK
  exact ⟨eN ≪≫ (O.push γ).mapIso ((asIso ((O.starAdj γ).counit.app N)).symm ≪≫
    (O.star γ).mapIso (eN.symm ≪≫ ej.symm.app K) ≪≫ (O.starComp γ j).some.app K ≪≫ e)⟩

end SatakeTheory.LoopCoproduct

end
