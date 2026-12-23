import Canon.Lemmas.SatakeTheory.Existence.Strata.DiagonalSupport

/-!
# Classes of objects determined by their strata

Let triangulated categories over the tuples of colours have strata, and take a class of objects over
single colours that behaves as the one of objects with cohomology in degrees at least zero.  Then
an object belongs to it as soon as all its strata do.  Maps from `J` to such an object are those
over the locus where all labels are disjoint, when `J` has no maps to the objects of the class that
are supported on a diagonal.

## Main definitions and results

* `SatakeTheory.IsCoaisle`: the classes.
* `SatakeTheory.IsCoaisle.of_strata`: they are determined by the strata.
* `SatakeTheory.IsCoaisle.bijective_map`: maps over labels apart.
-/

universe v' u' w

open CategoryTheory Limits Pretriangulated InfinityCat LanglandsStatement

namespace SatakeTheory

variable {𝒯 : FactorisationOperad.{w} → Type u'} [∀ X, Category.{v'} (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]
  {T : ∀ {X Y : FactorisationOperad.{w}}, (X ⟶ Y) → 𝒯 X ⥤ 𝒯 Y} {X Y U : FactorisationOperad.{w}}

variable (T) in
/-- A class of objects over single colours that is determined by the strata as the class of objects
with cohomology in degrees at least zero is.  It contains the first shift of an object supported on
a diagonal when it contains the restriction, and an object that comes from the locus of disjoint
labels when it contains the restriction to that locus. -/
structure IsCoaisle (𝒞 : ∀ X, ObjectProperty (𝒯 X)) : Prop where
  of_isZero {X : FactorisationOperad.{w}} {A : 𝒯 X} : IsZero A → 𝒞 X A
  of_triangle {X : FactorisationOperad.{w}} {A B D : 𝒯 X} {f : A ⟶ B} {g : B ⟶ D}
    {δ : D ⟶ A⟦(1 : ℤ)⟧} : Triangle.mk f g δ ∈ distTriang (𝒯 X) → 𝒞 X A → 𝒞 X D → 𝒞 X B
  shift {X : FactorisationOperad.{w}} {A : 𝒯 X} : 𝒞 X A → 𝒞 X (A⟦(-1 : ℤ)⟧)
  of_diagonal {X Y : FactorisationOperad.{w}} {a : Fin X.index.card} (ha : ∀ a', a' = a)
    {i j : (X.colour a).Label} (hij : (X.colour a).cluster i j) (hne : i ≠ j) {e : X ⟶ Y}
    (he : RestrictsTo e a (pairSetoid i j) (X.colour a).cluster) {G : 𝒯 X}
    (hG : IsSupportedOnDiagonal T i j G) : 𝒞 Y ((T e).obj G) → 𝒞 X (G⟦(1 : ℤ)⟧)
  of_open {X U : FactorisationOperad.{w}} {a : Fin X.index.card} (ha : ∀ a', a' = a) {o : X ⟶ U}
    (ho : RestrictsTo o a ⊥ ⊥) {G : 𝒯 X} (hG : ∀ {Y : FactorisationOperad.{w}} {f : X ⟶ Y}
      {i j : (X.colour a).Label}, (X.colour a).cluster i j → i ≠ j →
        RestrictsTo f a (pairSetoid i j) (X.colour a).cluster → IsZero ((T f).obj G)) :
    𝒞 U ((T o).obj G) → 𝒞 X G

/-- Shifts of objects supported on a diagonal. -/
theorem IsSupportedOnDiagonal.shift (h : HasColourStrata T) {a : Fin X.index.card}
    {i j : (X.colour a).Label} {G : 𝒯 X} (hG : IsSupportedOnDiagonal T i j G) :
    IsSupportedOnDiagonal T i j (G⟦(1 : ℤ)⟧) := fun hr hC => by
  obtain ⟨i⟩ := (h.isExact hr.toIsUnaryMap).nonempty_shiftIso G
  exact ((shiftFunctor _ (1 : ℤ)).map_isZero (hG hr hC)).of_iso i

namespace IsCoaisle

variable {𝒞 : ∀ X, ObjectProperty (𝒯 X)} (h𝒞 : IsCoaisle T 𝒞)

include h𝒞

theorem of_iso {A B : 𝒯 X} (i : A ≅ B) (hA : 𝒞 X A) : 𝒞 X B := by
  obtain ⟨D, g, δ, h⟩ := distinguished_cocone_triangle i.hom
  exact h𝒞.of_triangle h hA (h𝒞.of_isZero (Triangle.isZero₃_of_isIso₁ _ h i.isIso_hom))

theorem of_shift {A : 𝒯 X} (hA : 𝒞 X (A⟦(1 : ℤ)⟧)) : 𝒞 X A :=
  h𝒞.of_iso ((shiftFunctorCompIsoId (𝒯 X) (1 : ℤ) (-1) (add_neg_cancel 1)).app A) (h𝒞.shift hA)

/-- The strata of parts. -/
theorem of_isPartOf {h : HasColourStrata T} {G N : 𝒯 X} (hG : h.stratification.IsPartOf G N)
    {r : X ⟶ U} (hr : IsUnaryMap r) (hU : ∃ c, IsSeparateAt U c) (hN : 𝒞 U ((T r).obj N)) :
    𝒞 U ((T r).obj G) := by
  rcases hG r hr hU with ⟨⟨i⟩⟩ | hz
  exacts [h𝒞.of_iso i.symm hN, h𝒞.of_isZero hz]

/-- **The class is determined by the strata.** -/
theorem of_strata (h : HasColourStrata T) {a : Fin X.index.card} (ha : ∀ a', a' = a) {N : 𝒯 X}
    (hN : ∀ {U : FactorisationOperad.{w}} {r : X ⟶ U}, IsUnaryMap r → (∃ c, IsSeparateAt U c) →
      𝒞 U ((T r).obj N)) : 𝒞 X N := by
  induction hn : numLabels X using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    subst hn
    have hpart {G : 𝒯 X} (hG : h.stratification.IsPartOf G N) {U : FactorisationOperad.{w}}
        {r : X ⟶ U} (hr : IsUnaryMap r) (hU : ∃ c, IsSeparateAt U c) : 𝒞 U ((T r).obj G) :=
      h𝒞.of_isPartOf hG hr hU (hN hr hU)
    refine h.induction ha (N := N) (P := 𝒞 X) (fun {G} hG hG' => ?_)
      fun {i j} hij hne {G A A' g n δ} hT hG hG' _ hA' => ?_
    · obtain ⟨U, o, ho⟩ := exists_restrictsTo X a le_rfl bot_le
      exact h𝒞.of_open ha ho hG' (hpart hG ho.toIsUnaryMap ho.exists_isSeparateAt)
    · obtain ⟨Y, e, he⟩ := exists_restrictsTo X a (pairSetoid_le.2 hij) le_rfl
      obtain ⟨s, hs, hsu, -, -⟩ := he.exists_label
      refine h𝒞.of_triangle hT (h𝒞.of_shift (h𝒞.of_diagonal ha hij hne he hG' ?_)) hA'
      refine ih _ (he.numLabels_lt hne) hsu (fun {U r} hr hU => ?_) rfl
      obtain ⟨ι⟩ := h.nonempty_comp e r
      exact h𝒞.of_iso (ι.app G).symm (hpart hG (he.toIsUnaryMap.comp hr) hU)

/-- **Maps are those over labels apart** when there are no maps to the objects of the class that are
supported on a diagonal. -/
theorem bijective_map (h : HasColourStrata T) {a : Fin X.index.card} (ha : ∀ a', a' = a) {o : X ⟶ U}
    (ho : RestrictsTo o a ⊥ ⊥) {J N : 𝒯 X} (hJ : ∀ {i j : (X.colour a).Label},
      (X.colour a).cluster i j → i ≠ j → ∀ {G : 𝒯 X}, 𝒞 X G → IsSupportedOnDiagonal T i j G →
        ∀ φ : J ⟶ G, φ = 0)
    (hN : ∀ {U : FactorisationOperad.{w}} {r : X ⟶ U}, IsUnaryMap r → (∃ c, IsSeparateAt U c) →
      𝒞 U ((T r).obj N)) :
    Function.Bijective ((T o).map : (J ⟶ N) → ((T o).obj J ⟶ (T o).obj N)) := by
  refine h.bijective_map_of_supported ha ho fun {i j} hij hne {G} hG hG' => ?_
  obtain ⟨Y, e, he⟩ := exists_restrictsTo X a (pairSetoid_le.2 hij) le_rfl
  obtain ⟨s, hs, hsu, -, -⟩ := he.exists_label
  have h₁ : 𝒞 X (G⟦(1 : ℤ)⟧) := h𝒞.of_diagonal ha hij hne he hG' <|
    h𝒞.of_strata h hsu fun {U r} hr hU => by
      obtain ⟨ι⟩ := h.nonempty_comp e r
      have her := he.toIsUnaryMap.comp hr
      exact h𝒞.of_iso (ι.app G).symm (h𝒞.of_isPartOf hG her hU (hN her hU))
  exact ⟨hJ hij hne (h𝒞.of_shift h₁) hG', hJ hij hne h₁ (hG'.shift h)⟩

end IsCoaisle

end SatakeTheory
