import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.OpenRestriction
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.SchemeImages

/-!
# Isolated covectors are seen locally on the target

Direct images of crystals along a map of smooth separated schemes commute with restriction to open
parts of the target. So the map sees isolated covectors if its restrictions to the members of an
open cover do.

## Main result

* `SatakeTheory.CoarseFunctor.Joint.SeesIsolatedCovectors.of_isOpenImmersion`
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable schemeDeRham)

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]

section Square

variable {F F' V V' : CommAlgCat.{u} k ⥤ Type u} {f : F ⟶ F'} {b : V ⟶ V'} {a : V ⟶ F}
  {v : V' ⟶ F'} (w : a ≫ f = b ≫ v)

include w in
/-- Inverse images around a square. -/
theorem inverse_square : inverse f ⋙ inverse a = inverse v ⋙ inverse b := by
  rw [← inverse_comp, ← inverse_comp, w]

variable {G : Crystals F} {N : Crystals F'} (η : G ⟶ (inverse f).obj N)

/-- The restriction of a map from a crystal to an inverse image, around a square. -/
def restrictArrow : (inverse a).obj G ⟶ (inverse b).obj ((inverse v).obj N) :=
  (inverse a).map η ≫ eqToHom (Functor.congr_obj (inverse_square w) N)

/-- The restriction is compatible with the endomorphisms that the map is compatible with. -/
theorem map_restrictArrow {α : G ⟶ G} {β : N ⟶ N} (h : α ≫ η = η ≫ (inverse f).map β) :
    (inverse a).map α ≫ restrictArrow w η =
      restrictArrow w η ≫ (inverse b).map ((inverse v).map β) := by
  have h₁ := (eqToHom (inverse_square w)).naturality β
  simp only [eqToHom_app, Functor.comp_map] at h₁
  rw [restrictArrow, Category.assoc, ← h₁, ← Functor.map_comp_assoc, h, Functor.map_comp_assoc]

end Square

variable {X Y : Over (Spec (CommRingCat.of k))}

/-- The map of functors of points of a map of schemes. -/
abbrev pointsMap (f : X ⟶ Y) : (Scheme.schemePoints (CommRingCat.of k)).obj X ⟶
    (Scheme.schemePoints (CommRingCat.of k)).obj Y :=
  (Scheme.schemePoints (CommRingCat.of k)).map f

/-- Universal arrows to equal functors, around equal squares. -/
theorem isUniversalArrowTo_of_square_eq {C D C' D' : Type*} [Category* C] [Category* D]
    [Category* C'] [Category* D'] {P P' : D ⥤ C} {A A' : C ⥤ C'} {B B' : D' ⥤ C'} {V V' : D ⥤ D'}
    (hP : P = P') (hA : A = A') (hB : B = B') (hV : V = V') {M : C} {N : D}
    (H : ∀ (h : P' ⋙ A' = V' ⋙ B') (η : M ⟶ P'.obj N), P'.IsUniversalArrowTo η →
      B'.IsUniversalArrowTo (A'.map η ≫ eqToHom (Functor.congr_obj h N)))
    (h : P ⋙ A = V ⋙ B) {η : M ⟶ P.obj N} (hη : P.IsUniversalArrowTo η) :
    B.IsUniversalArrowTo (A.map η ≫ eqToHom (Functor.congr_obj h N)) := by
  subst hP hA hB hV
  exact H h η hη

/-- Direct images are kept by base change. -/
theorem isUniversalArrowTo_pointsMap {U V : Over (Spec (CommRingCat.of k))} {p : X ⟶ Y} {a : U ⟶ X}
    {b : U ⟶ V} {v : V ⟶ Y} (sq : IsPullback a b p v)
    (hp : IsUniversallyLeftAdjointable ((schemeDeRham k).map p))
    (w : pointsMap a ≫ pointsMap p = pointsMap b ≫ pointsMap v)
    {G : Crystals ((Scheme.schemePoints (CommRingCat.of k)).obj X)}
    {N : Crystals ((Scheme.schemePoints (CommRingCat.of k)).obj Y)}
    {η : G ⟶ (inverse (pointsMap p)).obj N}
    (hη : (inverse (pointsMap p)).IsUniversalArrowTo η) :
    (inverse (pointsMap b)).IsUniversalArrowTo (restrictArrow w η) :=
  isUniversalArrowTo_of_square_eq (MainEquivalence.schemeInverse_eq p)
    (MainEquivalence.schemeInverse_eq a) (MainEquivalence.schemeInverse_eq b)
    (MainEquivalence.schemeInverse_eq v)
    (fun _ _ h => LanglandsTheory.isKeptUniversal_schemeDeRham sq hp h) (inverse_square w) hη

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Isolated covectors are seen locally on the target.** -/
theorem SeesIsolatedCovectors.of_isOpenImmersion {p : X ⟶ Y} [Smooth X.hom] [IsSeparated X.hom]
    [Smooth Y.hom] [IsSeparated Y.hom]
    (hp : IsUniversallyLeftAdjointable ((schemeDeRham k).map p))
    (h : ∀ ⦃K : CommAlgCat.{u} k⦄, IsField K → ∀ y : (algSpec (CommRingCat.of k)).obj (op K) ⟶ Y,
      ∃ (U V : Over (Spec (CommRingCat.of k))) (a : U ⟶ X) (b : U ⟶ V) (v : V ⟶ Y),
        IsOpenImmersion v.left ∧ IsPullback a b p v ∧ (∃ z, z ≫ v = y) ∧
          SeesIsolatedCovectors (pointsMap b)) : SeesIsolatedCovectors (pointsMap p) := by
  intro A _ _ _ G N η α β hη hαβ K _ _ _ χ y ξ hξ
  have hK : IsField (CommAlgCat.of k K) := Field.toIsField K
  obtain ⟨U, V, a, b, v, hv, sq, ⟨z, hz⟩, hb⟩ := h hK y
  have ha : IsOpenImmersion a.left :=
    MorphismProperty.of_isPullback (sq.map (Over.forget _)).flip hv
  have : IsSeparated U.hom := by
    rw [← Over.w a]
    infer_instance
  have : IsSeparated V.hom := by
    rw [← Over.w v]
    infer_instance
  have : Mono v := Over.mono_of_mono_left v
  have : Mono a := Over.mono_of_mono_left a
  have w : pointsMap a ≫ pointsMap p = pointsMap b ≫ pointsMap v := by
    rw [← Functor.map_comp, sq.w, Functor.map_comp]
  have h₁ (x : ((Scheme.schemePoints (CommRingCat.of k)).obj U).obj (CommAlgCat.of k K)) :
      x ∈ characteristicPoints (pointsMap b) (((inverse (pointsMap a)).mapEndAlgHom G).comp α) χ
        (ξ.comap (pointsMap v) hz) ↔
          (pointsMap a).app _ x ∈ characteristicPoints (pointsMap p) α χ ξ := by
    have h₂ : (pointsMap b).app _ x = z ↔ (pointsMap p).app _ ((pointsMap a).app _ x) = y := by
      have h₃ : (pointsMap p).app _ ((pointsMap a).app _ x) =
          (pointsMap v).app _ ((pointsMap b).app _ x) :=
        congrArg (fun t => t.app (CommAlgCat.of k K) x) w
      rw [h₃]
      exact ⟨fun h => (congrArg ((pointsMap v).app _) h).trans hz,
        fun h => (cancel_mono v).1 (h.trans hz.symm)⟩
    refine ⟨fun ⟨h₃, h₄⟩ => ⟨h₂.1 h₃, ?_⟩, fun ⟨h₃, h₄⟩ => ⟨h₂.2 h₃, ?_⟩⟩
    · rw [← Covector.comap_square w rfl (h₂.1 h₃) h₃ hz ξ] at h₄
      exact (isCharacteristic_comap_iff_of_smooth hK χ a α rfl _).1 h₄
    · rw [← Covector.comap_square w rfl h₃ (h₂.2 h₃) hz ξ]
      exact (isCharacteristic_comap_iff_of_smooth hK χ a α rfl _).2 h₄
  rw [← isCharacteristic_comap_iff_of_smooth hK χ v β hz ξ,
    hb (restrictArrow w η) (((inverse (pointsMap a)).mapEndAlgHom G).comp α)
      (((inverse (pointsMap v)).mapEndAlgHom N).comp β)
      (isUniversalArrowTo_pointsMap sq hp w hη)
      (fun r => map_restrictArrow w η (hαβ r)) χ (ξ.comap (pointsMap v) hz)
      ((hξ.preimage fun x _ x' _ h => (cancel_mono a).1 h).subset fun x hx => (h₁ x).1 hx)]
  refine ⟨fun ⟨x, hx⟩ => ⟨_, (h₁ x).1 hx⟩, fun ⟨x, hx⟩ => ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x', (pointsMap a).app _ x' = x :=
    ⟨sq.lift x z (hx.1.trans hz.symm), sq.lift_fst _ _ _⟩
  exact ⟨x, (h₁ x).2 hx⟩

end SatakeTheory.CoarseFunctor.Joint

end
