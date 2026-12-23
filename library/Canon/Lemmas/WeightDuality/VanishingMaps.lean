import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.CategoryTheory.Triangulated.Yoneda

/-!
# Maps that vanish locally

Let `T Q` be triangulated functors that depend on an object `Q` of a category of neighbourhoods. The
maps from `T Q N` to an object `M` vanish locally, if every such map becomes zero on a smaller
neighbourhood.

## Main definitions

* `WeightDuality.VanishLocally T N M`: the maps from the objects `T Q N` to `M` vanish locally.
* `WeightDuality.locallyOrthogonal T M`: the objects `N`, such that this is true for all shifts of
  `M`. They form a triangulated subcategory.
-/

open CategoryTheory Limits Pretriangulated ZeroObject

namespace WeightDuality

variable {𝒬 D : Type*} [Category* 𝒬] [Category* D] [Preadditive D]

section

variable (T : 𝒬 ⥤ D ⥤ D) (N M : D)

/-- The maps from the objects `T Q N` to `M` vanish locally: for every such map there is a map
`b : Q' ⟶ Q`, such that the composite with the map from `T Q' N` to `T Q N` is zero. -/
def VanishLocally : Prop :=
  ∀ ⦃Q : 𝒬⦄ (f : (T.obj Q).obj N ⟶ M), ∃ (Q' : 𝒬) (b : Q' ⟶ Q), (T.map b).app N ≫ f = 0

end

variable {T T' : 𝒬 ⥤ D ⥤ D} {N N' M M' : D}

theorem VanishLocally.of_iso_left (e : N ≅ N') (h : VanishLocally T N M) : VanishLocally T N' M :=
  fun Q f ↦ by
    obtain ⟨Q', b, h⟩ := h ((T.obj Q).map e.hom ≫ f)
    refine ⟨Q', b, ?_⟩
    rw [← reassoc_of% (T.map b).naturality e.hom] at h
    exact zero_of_epi_comp _ h

theorem VanishLocally.of_iso_right (e : M ≅ M') (h : VanishLocally T N M) : VanishLocally T N M' :=
  fun _ f ↦ by
    obtain ⟨Q', b, h⟩ := h (f ≫ e.inv)
    rw [← Category.assoc] at h
    exact ⟨Q', b, zero_of_comp_mono _ h⟩

/-- Local vanishing for isomorphic functors. -/
theorem VanishLocally.of_isIso (τ : T ⟶ T') (hτ : ∀ Q, IsIso ((τ.app Q).app N))
    (h : VanishLocally T N M) : VanishLocally T' N M := fun Q f ↦ by
  obtain ⟨Q', b, h⟩ := h ((τ.app Q).app N ≫ f)
  refine ⟨Q', b, zero_of_epi_comp ((τ.app Q').app N) ?_⟩
  rw [← h, ← Category.assoc, ← Category.assoc, ← NatTrans.comp_app, ← NatTrans.comp_app,
    τ.naturality]

variable [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [∀ Q, (T.obj Q).CommShift ℤ] [∀ Q, (T.obj Q).IsTriangulated]

theorem VanishLocally.of_triangle {Δ : Triangle D} (hΔ : Δ ∈ distTriang D)
    (h₁ : VanishLocally T Δ.obj₁ M) (h₃ : VanishLocally T Δ.obj₃ M) : VanishLocally T Δ.obj₂ M :=
  fun Q f ↦ by
    obtain ⟨Q', b, h⟩ := h₁ ((T.obj Q).map Δ.mor₁ ≫ f)
    rw [← reassoc_of% (T.map b).naturality Δ.mor₁] at h
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ ((T.obj Q').map_distinguished _ hΔ) _ h
    obtain ⟨Q'', c, h⟩ := h₃ g
    refine ⟨Q'', c ≫ b, ?_⟩
    rw [T.map_comp, NatTrans.comp_app, Category.assoc, hg]
    exact (((T.map c).naturality_assoc Δ.mor₂ g).symm.trans (congrArg _ h)).trans comp_zero

omit [HasZeroObject D] [Pretriangulated D] [∀ Q, (T.obj Q).IsTriangulated] in
theorem VanishLocally.shift [∀ {Q Q' : 𝒬} (b : Q' ⟶ Q), NatTrans.CommShift (T.map b) ℤ]
    (h : VanishLocally T N M) (a : ℤ) : VanishLocally T (N⟦a⟧) (M⟦a⟧) := fun Q f ↦ by
  obtain ⟨g, hg⟩ := (shiftFunctor D a).map_surjective (((T.obj Q).commShiftIso a).inv.app N ≫ f)
  obtain ⟨Q', b, h⟩ := h g
  refine ⟨Q', b, ?_⟩
  rw [NatTrans.app_shift, Category.assoc, Category.assoc, ← hg, ← Functor.map_comp, h,
    Functor.map_zero, comp_zero]

variable (T M) in
/-- The objects `N`, such that the maps from the objects `T Q N` to all shifts of `M` vanish
locally. -/
def locallyOrthogonal : ObjectProperty D := fun N ↦ ∀ n : ℤ, VanishLocally T N (M⟦n⟧)

instance : (locallyOrthogonal T M).IsClosedUnderIsomorphisms where
  of_iso e h n := (h n).of_iso_left e

instance [∀ {Q Q' : 𝒬} (b : Q' ⟶ Q), NatTrans.CommShift (T.map b) ℤ] :
    (locallyOrthogonal T M).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, fun _ Q _ ↦
    ⟨Q, 𝟙 Q, ((T.obj Q).map_isZero (isZero_zero _)).eq_of_src _ _⟩⟩
  isStableUnderShiftBy a := ⟨fun N h n ↦
    ((h (n - a)).shift a).of_iso_right ((shiftFunctorAdd' _ (n - a) a n (by lia)).symm.app M)⟩
  ext₂' Δ hΔ h₁ h₃ := ⟨_, fun n ↦ .of_triangle hΔ (h₁ n) (h₃ n), ⟨.refl _⟩⟩

end WeightDuality
