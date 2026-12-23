import Canon.Lemmas.MainEquivalence.Deformations.Proofs.PointClassMaps

/-!
# Pairs with a given second point

Let `Y` be the square of a prestack `A`, and `s` the map from `A` to the pairs with a given second
point.  It meets the diagonal in this point.  So if the maps from a sheaf on `Y` are seen on the
diagonal, then those from its inverse image along `s` are seen at the point.  An integral over the
first point that has a section is not zero at the given second point.

## Main results

* `SatakeTheory.MainEquivalence.isPullback_section_diagonal`: the intersection.
* `SatakeTheory.MainEquivalence.isUniversalArrowTo_section`: sheaves seen on the diagonal.
* `SatakeTheory.MainEquivalence.map_integral_ne_zero`: integrals.
-/

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  SatakeTheory.Tori Functor.LaxMonoidal

noncomputable section

namespace SatakeTheory.MainEquivalence

section

variable {k : Type u} [Field k] {A Y B : Prestack k} {p q : Y ⟶ A} {Δ : A ⟶ Y} {r : B ⟶ A}
  {z : point k ⟶ B} {s : B ⟶ Y}
  (sq : IsPullback (Hom.points p) (Hom.points q) A.proj A.proj) (hp : Δ ≫ p = 𝟙 A)
  (hq : Δ ≫ q = 𝟙 A) (h₀ : s ≫ p = r) (h₁ : s ≫ q = toPoint B ≫ z ≫ r)

include sq hp hq h₀ h₁

/-- At the given second point, the pair is on the diagonal. -/
theorem comp_diagonal_eq_comp_section : (z ≫ r) ≫ Δ = z ≫ s := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext (sq.hom_ext
    (congrArg Hom.points (show ((z ≫ r) ≫ Δ) ≫ p = (z ≫ s) ≫ p from ?_))
    (congrArg Hom.points (show ((z ≫ r) ≫ Δ) ≫ q = (z ≫ s) ≫ q from ?_))))
  · rw [Category.assoc, hp, Category.comp_id, Category.assoc, h₀]
  · rw [Category.assoc, hq, Category.comp_id, Category.assoc, h₁, ← Category.assoc,
      toPoint_ext (z ≫ toPoint B) (𝟙 _), Category.id_comp]

/-- **Pairs with a given second point** meet the diagonal in this point. -/
theorem isPullback_section_diagonal [IsIso r] :
    IsPullback (Hom.points (z ≫ r)) (Hom.points z) (Hom.points Δ) (Hom.points s) := by
  have hc : IsIso (point k).proj := inferInstanceAs (IsIso (𝟙 _))
  have hc' : IsIso (Hom.points (z ≫ r) ≫ A.proj) := by
    rwa [Hom.points_proj]
  have h₂ : IsPullback (Hom.points s) (Hom.points (toPoint B)) (Hom.points q)
      (Hom.points (z ≫ r)) := by
    refine IsPullback.of_right (h₁₂ := Hom.points p) (v₁₃ := A.proj) (h₂₂ := A.proj) ?_
      (congrArg Hom.points h₁) sq
    have : IsIso (Hom.points s ≫ Hom.points p) := by
      rw [show Hom.points s ≫ Hom.points p = Hom.points r from congrArg Hom.points h₀]
      exact inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map r))
    exact IsPullback.of_horiz_isIso ⟨by
      rw [Category.assoc, Hom.points_proj, Hom.points_proj, Hom.points_proj]
      exact (Hom.points_proj (toPoint B)).symm⟩
  refine IsPullback.of_bot (v₂₁ := Hom.points (toPoint B)) (v₂₂ := Hom.points q) ?_
    (congrArg Hom.points (comp_diagonal_eq_comp_section sq hp hq h₀ h₁)) h₂
  rw [show Hom.points Δ ≫ Hom.points q = 𝟙 _ from congrArg (fun f : A ⟶ A => Hom.points f) hq,
    show Hom.points z ≫ Hom.points (toPoint B) = 𝟙 _ from
      congrArg (fun f : point k ⟶ point k => Hom.points f) (toPoint_ext (z ≫ toPoint B) (𝟙 _))]
  exact IsPullback.of_vert_isIso ⟨(Category.comp_id _).trans (Category.id_comp _).symm⟩

end

variable {k : Type u} [Field k] [CharZero k] {A Y B : Prestack k} {p q : Y ⟶ A} {Δ : A ⟶ Y}
  {r : B ⟶ A} {z : point k ⟶ B} {s : B ⟶ Y}

/-- **Sheaves whose maps are seen on the diagonal** restrict to sheaves whose maps are seen at the
given point. -/
theorem isUniversalArrowTo_section (hΔ : IsUniversallyLeftAdjointable Δ)
    (hΔ' : SSet.leftFibrations Δ.hom.left)
    (sq : IsPullback (Hom.points (z ≫ r)) (Hom.points z) (Hom.points Δ) (Hom.points s))
    {T : sheafColours Y}
    (hT : (colourPullback Δ).IsUniversalArrowTo (𝟙 ((colourPullback Δ).obj T))) :
    (colourPullback z).IsUniversalArrowTo
      (𝟙 ((colourPullback z).obj ((colourPullback s).obj T))) := by
  obtain ⟨e, -, he⟩ := exists_colourPullback_square
    (show (z ≫ r) ≫ Δ = z ≫ s from ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w))
  have hu := isUniversalArrowTo_pullback_tensor hΔ hΔ' sq (fun A => ⟨_, he A⟩) hT (𝟙_ _)
  intro W
  simpa only [Category.id_comp] using bijective_map_of_isUniversalArrowTo hu (ρ_ _).symm W

attribute [local instance] additiveColours

/-- **An integral over the first point** that has a section is not zero at a given second point. -/
theorem map_integral_ne_zero {s : A ⟶ Y} (h₀ : s ≫ p = 𝟙 A) {ζ : point k ⟶ A}
    (h₁ : s ≫ q = toPoint A ≫ ζ) {H ℓ : sheafColours (point k)}
    {h : 𝟙_ _ ⟶ (constantColour A).obj H} (hh : (constantColour A).IsUniversalArrowTo h)
    {x : (constantColour A).obj H ⟶ (constantColour A).obj ℓ} {c : ℓ ⟶ H}
    (hc : (constantColour A).map c ≫ x = 𝟙 _) (hℓ : ¬ Limits.IsZero ℓ)
    {e : (colourPullback p).obj ((constantColour A).obj H) =
      (colourPullback q).obj ((constantColour A).obj H)}
    {e' : (colourPullback q).obj ((constantColour A).obj ℓ) = (constantColour Y).obj ℓ} :
    (colourPullback s).map (ε (colourPullback p) ≫ (colourPullback p).map h ≫ eqToHom e ≫
      (colourPullback q).map x ≫ eqToHom e') ≠ 0 := by
  intro h₂
  obtain ⟨e₀, -, he₀⟩ := exists_colourPullback_id h₀
  obtain ⟨e₁, -, he₁⟩ := exists_colourPullback_square h₁
  have hH : H = (colourPullback ζ).obj ((constantColour A).obj H) :=
    (colourPullback_obj_eq_self (toPoint_ext (ζ ≫ toPoint A) (𝟙 _)) H).symm
  have n₀ : (colourPullback s).map ((colourPullback p).map h) ≫ e₀.hom.app _ = e₀.hom.app _ ≫ h :=
    e₀.hom.naturality h
  have n₁ : (colourPullback s).map ((colourPullback q).map x) ≫ e₁.hom.app _ =
      e₁.hom.app _ ≫ (constantColour A).map ((colourPullback ζ).map x) := e₁.hom.naturality x
  have h₃ : h ≫ (constantColour A).map (eqToHom hH ≫ (colourPullback ζ).map x) = 0 := by
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp] at h₂
    have h₄ := (cancel_epi _).1 (h₂.trans Limits.comp_zero.symm)
    rw [← Category.assoc, ← Category.assoc] at h₄
    have h₅ := congrArg (· ≫ e₁.hom.app _) ((cancel_mono _).1 (h₄.trans Limits.zero_comp.symm))
    rw [Category.assoc, Category.assoc, n₁, he₁, eqToHom_map, eqToHom_trans_assoc] at h₅
    rw [← cancel_epi (e₀.hom.app _), ← reassoc_of% n₀, he₀, Functor.map_comp, eqToHom_map,
      eqToHom_trans_assoc]
    exact h₅.trans (Limits.zero_comp.trans Limits.comp_zero.symm)
  have hx : (colourPullback ζ).map x = 0 := by
    have := additive_colourPullback (toPoint A)
    have h₄ := (hh _).1 (h₃.trans (by simp) :
      h ≫ (constantColour A).map _ = h ≫ (constantColour A).map 0)
    exact (cancel_epi (eqToHom hH)).1 (h₄.trans Limits.comp_zero.symm)
  have := additive_colourPullback ζ
  have h₅ := congrArg (colourPullback ζ).map hc
  rw [Functor.map_comp, hx, Limits.comp_zero, CategoryTheory.Functor.map_id] at h₅
  exact hℓ (colourPullback_obj_eq_self (toPoint_ext (ζ ≫ toPoint A) (𝟙 _)) ℓ ▸
    (Limits.IsZero.iff_id_eq_zero _).2 h₅.symm)

end SatakeTheory.MainEquivalence
