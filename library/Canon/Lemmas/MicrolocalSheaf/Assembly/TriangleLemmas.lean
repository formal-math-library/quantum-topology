import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.Yoneda

/-!
# Bijectivity of a triangulated functor on morphisms

For a triangulated functor, the objects on which it is bijective on morphisms in all degrees into
a fixed object are closed under isomorphisms, shifts and cones. We also show that in a triangle
out of a direct sum one summand maps isomorphically to the third object when the first object maps
isomorphically to the other summand.
-/

open CategoryTheory Limits Pretriangulated Category

namespace CategoryTheory

variable {C D C' D' : Type*} [Category C] [Category D] [Category C'] [Category D']

section Square

variable {F : C ⥤ D} {H : D ⥤ D'} {F' : C ⥤ C'} {H' : C' ⥤ D'} (α : F ⋙ H ≅ F' ⋙ H')

include α in
/-- Bijectivity on morphisms along one side of a commutative square follows from bijectivity
along the other three sides. -/
theorem map_bijective_of_square {X Y : C}
    (hF' : Function.Bijective (F'.map : (X ⟶ Y) → _))
    (hH' : Function.Bijective (H'.map : (F'.obj X ⟶ F'.obj Y) → _))
    (hH : Function.Bijective (H.map : (F.obj X ⟶ F.obj Y) → _)) :
    Function.Bijective (F.map : (X ⟶ Y) → _) := by
  refine (Function.Bijective.of_comp_iff' hH _).1 ?_
  have e : H.map ∘ F.map = (fun ψ ↦ α.hom.app X ≫ ψ ≫ α.inv.app Y) ∘
      H'.map ∘ (F'.map : (X ⟶ Y) → _) := by
    funext f
    exact (NatIso.naturality_2 α f).symm
  rw [e]
  have e' : (fun ψ ↦ α.hom.app X ≫ ψ ≫ α.inv.app Y) =
      ((α.app X).symm.homFromEquiv.trans (α.app Y).symm.homToEquiv) := by
    funext ψ
    simp
  rw [e']
  exact (Equiv.bijective _).comp (hH'.comp hF')

/-- A functor that is bijective on morphisms between two objects reflects isomorphisms between
them. -/
theorem isIso_of_map_bijective (F : C ⥤ D) {X Y : C} (f : X ⟶ Y) [IsIso (F.map f)]
    (hYX : Function.Surjective (F.map : (Y ⟶ X) → _))
    (hX : Function.Injective (F.map : (X ⟶ X) → _))
    (hY : Function.Injective (F.map : (Y ⟶ Y) → _)) : IsIso f := by
  obtain ⟨g, hg⟩ := hYX (inv (F.map f))
  exact ⟨g, hX (by simp [hg]), hY (by simp [hg])⟩

end Square

namespace Pretriangulated

variable [HasShift C ℤ] [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- A morphism out of the shift of the first object of a triangle that kills the last map factors
through the shift of the first map. -/
theorem yoneda_exact_shift (T : Triangle C) (hT : T ∈ distTriang C) {X : C}
    (f : T.obj₁⟦(1 : ℤ)⟧ ⟶ X) (hf : T.mor₃ ≫ f = 0) :
    ∃ g : T.obj₂⟦(1 : ℤ)⟧ ⟶ X, f = (shiftFunctor C (1 : ℤ)).map T.mor₁ ≫ g := by
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _ (rot_of_distTriang _ hT) f hf
  refine ⟨-g, hg.trans ?_⟩
  exact (Preadditive.neg_comp _ _).trans (Preadditive.comp_neg _ _).symm

end Pretriangulated

namespace Functor

variable [HasShift C ℤ]

/-- `F` is bijective on morphisms from all shifts of `X` to `Y`. -/
def IsHomBijective (F : C ⥤ D) (X Y : C) : Prop :=
  ∀ m : ℤ, Function.Bijective (F.map : (X⟦m⟧ ⟶ Y) → _)

omit [HasShift C ℤ] in
/-- Bijectivity on morphisms only depends on the isomorphism classes. -/
theorem map_bijective_iff_of_iso (F : C ⥤ D) {X X' Y Y' : C} (e : X ≅ X') (e' : Y ≅ Y') :
    Function.Bijective (F.map : (X ⟶ Y) → _) ↔ Function.Bijective (F.map : (X' ⟶ Y') → _) := by
  let q := e.homCongr e'
  let q' := (F.mapIso e).homCongr (F.mapIso e')
  have h : (F.map : (X' ⟶ Y') → _) ∘ q = q' ∘ F.map := by
    funext f
    simp [q, q', Iso.homCongr]
  rw [← Function.Bijective.of_comp_iff' q'.bijective, ← h,
    Function.Bijective.of_comp_iff _ q.bijective]

variable {F : C ⥤ D} {X X' Y Y' : C}

/-- Bijectivity in all degrees only depends on the isomorphism classes. -/
theorem IsHomBijective.of_iso (h : F.IsHomBijective X Y) (e : X ≅ X') (e' : Y ≅ Y') :
    F.IsHomBijective X' Y' :=
  fun m ↦ (F.map_bijective_iff_of_iso ((shiftFunctor C m).mapIso e) e').1 (h m)

/-- Bijectivity in degree zero. -/
theorem IsHomBijective.map_bijective (h : F.IsHomBijective X Y) :
    Function.Bijective (F.map : (X ⟶ Y) → _) :=
  (F.map_bijective_iff_of_iso ((shiftFunctorZero C ℤ).app X) (Iso.refl Y)).1 (h 0)

/-- Bijectivity in all degrees for a shift of the source. -/
theorem IsHomBijective.shift (h : F.IsHomBijective X Y) (a : ℤ) : F.IsHomBijective (X⟦a⟧) Y :=
  fun m ↦ (F.map_bijective_iff_of_iso ((shiftFunctorAdd C a m).app X) (Iso.refl Y)).1 (h (a + m))

/-- Bijectivity in all degrees for a composite. -/
theorem IsHomBijective.comp [HasShift D ℤ] [F.CommShift ℤ] {H : D ⥤ D'}
    (h : F.IsHomBijective X Y) (h' : H.IsHomBijective (F.obj X) (F.obj Y)) :
    (F ⋙ H).IsHomBijective X Y :=
  fun m ↦ ((H.map_bijective_iff_of_iso ((F.commShiftIso m).app X).symm (Iso.refl _)).1 (h' m)).comp
    (h m)

/-- Bijectivity in all degrees of the first factor of a composite. -/
theorem IsHomBijective.of_comp [HasShift D ℤ] [F.CommShift ℤ] {H : D ⥤ D'}
    (h : (F ⋙ H).IsHomBijective X Y) (h' : H.IsHomBijective (F.obj X) (F.obj Y)) :
    F.IsHomBijective X Y :=
  fun m ↦ (Function.Bijective.of_comp_iff'
    ((H.map_bijective_iff_of_iso ((F.commShiftIso m).app X).symm (Iso.refl _)).1 (h' m)) _).1 (h m)

/-- Bijectivity in all degrees only depends on the functor up to isomorphism. -/
theorem IsHomBijective.congr {F' : C ⥤ D} (h : F.IsHomBijective X Y) (α : F ≅ F') :
    F'.IsHomBijective X Y := fun m ↦ by
  have e : (F'.map : (X⟦m⟧ ⟶ Y) → _) = ((α.app _).homCongr (α.app Y)) ∘ F.map := by
    funext f
    simp [Iso.homCongr]
  rw [e]
  exact (Equiv.bijective _).comp (h m)

section Triangle

variable [HasShift D ℤ] [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] [F.CommShift ℤ] [F.IsTriangulated]

/-- The five lemma: bijectivity on morphisms out of the third object of a triangle. -/
theorem map_bijective_obj₃ (T : Triangle C) (hT : T ∈ distTriang C) {G : C}
    (h₁ : Function.Injective (F.map : (T.obj₁ ⟶ G) → _))
    (h₂ : Function.Bijective (F.map : (T.obj₂ ⟶ G) → _))
    (h₁' : Function.Bijective (F.map : (T.obj₁⟦(1 : ℤ)⟧ ⟶ G) → _))
    (h₂' : Function.Surjective (F.map : (T.obj₂⟦(1 : ℤ)⟧ ⟶ G) → _)) :
    Function.Bijective (F.map : (T.obj₃ ⟶ G) → _) := by
  have hFT := F.map_distinguished _ hT
  let c := (F.commShiftIso (1 : ℤ)).hom.app T.obj₁
  refine ⟨(injective_iff_map_eq_zero (F.mapAddHom (X := T.obj₃) (Y := G))).2 fun f hf ↦ ?_,
    fun g ↦ ?_⟩
  · change F.map f = 0 at hf
    have : T.mor₂ ≫ f = 0 := h₂.1 (by simp [hf])
    obtain ⟨h, rfl⟩ := Triangle.yoneda_exact₃ T hT f this
    obtain ⟨k, hk⟩ := Pretriangulated.yoneda_exact_shift (F.mapTriangle.obj T) hFT
      ((F.commShiftIso (1 : ℤ)).inv.app T.obj₁ ≫ F.map h) (by
        change (F.map T.mor₃ ≫ c) ≫ _ ≫ F.map h = 0
        erw [assoc, Iso.hom_inv_id_app_assoc, ← F.map_comp]
        exact hf)
    obtain ⟨k', hk'⟩ := h₂' ((F.commShiftIso (1 : ℤ)).hom.app T.obj₂ ≫ k)
    have : h = (shiftFunctor C (1 : ℤ)).map T.mor₁ ≫ k' := h₁'.1 (by
      rw [F.map_comp, hk', ← cancel_epi ((F.commShiftIso (1 : ℤ)).inv.app T.obj₁)]
      refine hk.trans ?_
      change (shiftFunctor D (1 : ℤ)).map (F.map T.mor₁) ≫ k = _
      rw [← F.commShiftIso_inv_naturality_assoc]
      erw [Iso.inv_hom_id_app_assoc])
    rw [this, ← assoc, comp_distTriang_mor_zero₃₁ _ hT, zero_comp]
  · obtain ⟨f₂, hf₂⟩ := h₂.2 (F.map T.mor₂ ≫ g)
    have : T.mor₁ ≫ f₂ = 0 := h₁ (by
      rw [F.map_comp, hf₂, ← assoc, ← F.map_comp, comp_distTriang_mor_zero₁₂ _ hT]
      simp)
    obtain ⟨f₃, rfl⟩ := Triangle.yoneda_exact₂ _ hT f₂ this
    obtain ⟨h, hh⟩ := Triangle.yoneda_exact₃ (F.mapTriangle.obj T) hFT (g - F.map f₃) (by
      change F.map T.mor₂ ≫ (g - F.map f₃) = 0
      rw [Preadditive.comp_sub, ← hf₂, F.map_comp, sub_self])
    obtain ⟨h', hh'⟩ := h₁'.2 (c ≫ h)
    refine ⟨f₃ + T.mor₃ ≫ h', ?_⟩
    have e : g - F.map f₃ = F.map T.mor₃ ≫ (c ≫ h) := hh.trans (assoc _ _ _)
    rw [F.map_add, F.map_comp, hh']
    exact (congrArg (F.map f₃ + ·) e.symm).trans (by abel)

/-- Bijectivity in all degrees passes to the third object of a triangle. -/
theorem IsHomBijective.obj₃ (T : Triangle C) (hT : T ∈ distTriang C) {G : C}
    (h₁ : F.IsHomBijective T.obj₁ G) (h₂ : F.IsHomBijective T.obj₂ G) :
    F.IsHomBijective T.obj₃ G := fun m ↦
  map_bijective_obj₃ _ (Triangle.shift_distinguished T hT m) (h₁ m).1 (h₂ m)
    ((h₁.shift m) 1) ((h₂.shift m) 1).2

/-- Bijectivity in all degrees passes to direct sums. -/
theorem IsHomBijective.biprod [HasBinaryBiproducts C] {A B G : C} (hA : F.IsHomBijective A G)
    (hB : F.IsHomBijective B G) : F.IsHomBijective (A ⊞ B) G :=
  IsHomBijective.obj₃ _ (inv_rot_of_distTriang _ (binaryBiproductTriangle_distinguished A B))
    (hB.shift (-1)) hA

end Triangle

end Functor

namespace Pretriangulated

variable [HasShift C ℤ] [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- In a triangle `A ⟶ B ⟶ G` with `B` a direct sum, if `A` maps isomorphically to one summand
then the other summand maps isomorphically to `G`. -/
theorem isIso_summand_comp_mor₂ (T : Triangle C) (hT : T ∈ distTriang C) {P Q : C}
    (l : P ⟶ T.obj₂) (r : Q ⟶ T.obj₂) (p : T.obj₂ ⟶ P) (q : T.obj₂ ⟶ Q)
    (hlp : l ≫ p = 𝟙 P) (hlq : l ≫ q = 0) (htot : p ≫ l + q ≫ r = 𝟙 T.obj₂)
    [IsIso (T.mor₁ ≫ q)] : IsIso (l ≫ T.mor₂) := by
  let s := q ≫ inv (T.mor₁ ≫ q)
  have hs : T.mor₁ ≫ s = 𝟙 _ := by simp [s, ← assoc]
  obtain ⟨h, hh⟩ := Triangle.yoneda_exact₂ T hT (p - s ≫ T.mor₁ ≫ p) (by
    rw [Preadditive.comp_sub, ← assoc T.mor₁ s, hs, id_comp, sub_self])
  have h3 : T.mor₃ = 0 := by
    have : Mono T.mor₁ := ⟨fun a b e ↦ by simpa [hs] using congrArg (· ≫ s) e⟩
    have h0 := comp_distTriang_mor_zero₃₁ _ hT
    exact zero_of_comp_mono ((shiftFunctor C (1 : ℤ)).map T.mor₁) h0
  have : Epi T.mor₂ := Preadditive.epi_of_cancel_zero _ fun f hf ↦ by
    obtain ⟨k, rfl⟩ := Triangle.yoneda_exact₃ T hT f hf
    rw [h3, zero_comp]
  refine ⟨h, ?_, ?_⟩
  · rw [assoc, ← hh, Preadditive.comp_sub, hlp]
    simp [s, reassoc_of% hlq]
  · rw [← cancel_epi T.mor₂, ← assoc, ← hh, comp_id]
    have hpl : p ≫ l = 𝟙 _ - q ≫ r := eq_sub_of_add_eq htot
    have e : T.mor₁ ≫ p ≫ l ≫ T.mor₂ = -((T.mor₁ ≫ q) ≫ r ≫ T.mor₂) := by
      rw [reassoc_of% hpl, Preadditive.sub_comp, Preadditive.comp_sub, id_comp,
        comp_distTriang_mor_zero₁₂ _ hT, zero_sub, assoc, assoc]
    simp only [Preadditive.sub_comp, assoc, s, e, Preadditive.comp_neg]
    rw [reassoc_of% hpl]
    simp only [Preadditive.sub_comp, id_comp, assoc, sub_neg_eq_add]
    rw [← assoc T.mor₁ q, IsIso.inv_hom_id_assoc, sub_add_cancel]

end Pretriangulated

end CategoryTheory
