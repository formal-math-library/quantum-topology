import Mathlib.CategoryTheory.Triangulated.Adjunction
import Mathlib.CategoryTheory.Triangulated.Orthogonal

/-!
# Objects with a common reflection

Let two triangulated functors `P` and `Q` have values in one category, `Q` fully faithful with right
adjoint `R`.  If maps from `F` and from `Y` to the images of a class of objects agree, and `F`
differs from its reflection to this class by an object that `R` kills, then `R P F` is `Y`.

## Main results

* `CategoryTheory.ObjectProperty.leftOrthogonal_iff_bijective`: the third term of a distinguished
  triangle has no maps to a class of objects exactly when the first two have the same maps to it.
* `CategoryTheory.exists_couniversal_of_reflection`
-/

open CategoryTheory Limits Pretriangulated

/-- The third term of a distinguished triangle has no maps to a class of objects exactly when the
first two have the same maps to it. -/
theorem CategoryTheory.ObjectProperty.leftOrthogonal_iff_bijective {𝒞 : Type*} [Category* 𝒞]
    [Preadditive 𝒞] [HasZeroObject 𝒞] [HasShift 𝒞 ℤ] [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive]
    [Pretriangulated 𝒞] {𝒯 : ObjectProperty 𝒞} [𝒯.IsStableUnderShift ℤ] {A B C : 𝒞} {f : A ⟶ B}
    {g : B ⟶ C} {h : C ⟶ A⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang 𝒞) :
    𝒯.leftOrthogonal C ↔ ∀ S, 𝒯 S → Function.Bijective fun m : B ⟶ S => f ≫ m := by
  refine ⟨fun hC S hS => ⟨fun m m' hm => ?_, fun n => ?_⟩, fun hf S m hS => ?_⟩
  · obtain ⟨x, hx : m - m' = g ≫ x⟩ := Triangle.yoneda_exact₂ _ hT (m - m')
      ((Preadditive.comp_sub _ _ _).trans (sub_eq_zero.2 hm))
    rwa [hC x hS, comp_zero, sub_eq_zero] at hx
  · obtain ⟨m, rfl⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hT) n
      (𝒯.leftOrthogonal.le_shift (-1 : ℤ) _ hC _ hS)
    exact ⟨m, rfl⟩
  · have hgm : g ≫ m = 0 := (hf S hS).1 (show f ≫ g ≫ m = f ≫ 0 by
      rw [comp_zero, ← Category.assoc, show f ≫ g = 0 from comp_distTriang_mor_zero₁₂ _ hT,
        zero_comp])
    obtain ⟨x, hx⟩ : ∃ x : A⟦(1 : ℤ)⟧ ⟶ S, m = h ≫ x := Triangle.yoneda_exact₃ _ hT m hgm
    obtain ⟨y, hy⟩ : ∃ y : B⟦(1 : ℤ)⟧ ⟶ S, x = f⟦(1 : ℤ)⟧' ≫ y := by
      let a := (shiftEquiv 𝒞 (1 : ℤ)).toAdjunction
      obtain ⟨y, hy⟩ := (hf _ (𝒯.le_shift (-1 : ℤ) _ hS)).2 (a.homEquiv A S x)
      exact ⟨(a.homEquiv B S).symm y,
        ((Equiv.eq_symm_apply _).2 hy.symm).trans (a.homEquiv_naturality_left_symm f y)⟩
    rw [hx, hy, ← Category.assoc, show h ≫ f⟦(1 : ℤ)⟧' = 0 from comp_distTriang_mor_zero₃₁ _ hT,
      zero_comp]

/-- **Couniversal maps** from objects with the same maps to a class of objects. -/
theorem CategoryTheory.exists_couniversal_of_reflection {𝒞 𝒟 ℰ : Type*} [Category* 𝒞]
    [Category* 𝒟] [Category* ℰ] [Preadditive 𝒞] [Preadditive 𝒟] [Preadditive ℰ] [HasZeroObject 𝒞]
    [HasZeroObject 𝒟] [HasZeroObject ℰ] [HasShift 𝒞 ℤ] [HasShift 𝒟 ℤ] [HasShift ℰ ℤ]
    [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive]
    [∀ n : ℤ, (shiftFunctor ℰ n).Additive] [Pretriangulated 𝒞] [Pretriangulated 𝒟]
    [Pretriangulated ℰ] (P : 𝒞 ⥤ ℰ) [P.CommShift ℤ] [P.IsTriangulated] {Q : 𝒟 ⥤ ℰ} {R : ℰ ⥤ 𝒟}
    [R.CommShift ℤ] [R.IsTriangulated] (adj : Q ⊣ R) [Q.Full] [Q.Faithful]
    {𝒯 : ObjectProperty 𝒞} [𝒯.IsStableUnderShift ℤ] {𝒬 𝒵 : ObjectProperty ℰ}
    [𝒬.IsTriangulatedClosed₃] [𝒵.IsStableUnderShift ℤ]
    (hP : ∀ {S T : 𝒞}, 𝒯 S → 𝒯 T → Function.Bijective (P.map : (S ⟶ T) → _))
    (h𝒵 : ∀ Z, 𝒵 Z → ∃ T, 𝒯 T ∧ Nonempty (P.obj T ≅ Z))
    (hR : ∀ C, 𝒬 C → 𝒵.leftOrthogonal C → IsZero (R.obj C)) {A F T : 𝒞} {i : A ⟶ F} {r : F ⟶ T}
    {δ : T ⟶ A⟦(1 : ℤ)⟧} (h : Triangle.mk i r δ ∈ distTriang 𝒞) (hT : 𝒯 T)
    (hA : 𝒯.leftOrthogonal A) (hA' : IsZero (R.obj (P.obj A))) {Y : 𝒟} (hY : 𝒬 (Q.obj Y))
    (hT' : 𝒬 (P.obj T)) (e : ∀ S, 𝒯 S → ((F ⟶ S) ≃ (Q.obj Y ⟶ P.obj S)))
    (he : ∀ {S S' : 𝒞} (hS : 𝒯 S) (hS' : 𝒯 S') (g : F ⟶ S) (m : S ⟶ S'),
      e S' hS' (g ≫ m) = e S hS g ≫ P.map m) :
    ∃ ε : Q.obj Y ⟶ P.obj F, (∀ N, Function.Bijective fun φ : N ⟶ Y => Q.map φ ≫ ε) ∧
      ∀ S hS (g : F ⟶ S), ε ≫ P.map g = e S hS g := by
  have hr := (ObjectProperty.leftOrthogonal_iff_bijective (𝒯 := 𝒯) (rot_of_distTriang _ h)).1
    (𝒯.leftOrthogonal.le_shift (1 : ℤ) _ hA)
  obtain ⟨C, hC, c, d, hb⟩ := 𝒬.distinguished_cocone_triangle (e T hT r) hY hT'
  have hC' : 𝒵.leftOrthogonal C := by
    refine (ObjectProperty.leftOrthogonal_iff_bijective hb).2 fun Z hZ => ?_
    obtain ⟨S, hS, ⟨z⟩⟩ := h𝒵 Z hZ
    have key (m : T ⟶ S) : e T hT r ≫ P.map m ≫ z.hom = e S hS (r ≫ m) ≫ z.hom := by
      rw [he hT hS, Category.assoc]
    have h₁ : Function.Bijective fun m : T ⟶ S => e T hT r ≫ P.map m ≫ z.hom := by
      simp_rw [key]
      exact (z.homToEquiv.bijective.comp (e S hS).bijective).comp (hr S hS)
    have h₂ : Function.Bijective fun m : T ⟶ S => P.map m ≫ z.hom :=
      z.homToEquiv.bijective.comp (hP hT hS)
    exact (Function.Bijective.of_comp_iff _ h₂).1 h₁
  have h₁ : IsIso (R.map (e T hT r)) :=
    (Triangle.isZero₃_iff_isIso₁ _ (R.map_distinguished _ hb)).1 (hR C hC hC')
  have h₂ : IsIso (R.map (P.map r)) :=
    (Triangle.isZero₁_iff_isIso₂ _ (R.map_distinguished _ (P.map_distinguished _ h))).1 hA'
  let j : Y ≅ R.obj (P.obj F) :=
    asIso (adj.unit.app Y) ≪≫ asIso (R.map (e T hT r)) ≪≫ (asIso (R.map (P.map r))).symm
  have hj : (adj.homEquiv Y (P.obj F)).symm j.hom ≫ P.map r = e T hT r := by
    rw [← adj.homEquiv_naturality_right_symm, Equiv.symm_apply_eq, adj.homEquiv_unit]
    simp [j]
  refine ⟨(adj.homEquiv Y _).symm j.hom, fun N => ?_, fun S hS g => ?_⟩
  · simp_rw [← adj.homEquiv_naturality_left_symm]
    exact (adj.homEquiv N _).symm.bijective.comp j.homToEquiv.bijective
  · obtain ⟨m, rfl⟩ : ∃ m : T ⟶ S, r ≫ m = g := (hr S hS).2 g
    rw [P.map_comp, reassoc_of% hj, he hT hS]
