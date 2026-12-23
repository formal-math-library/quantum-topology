import Canon.Lemmas.ClassicalLanglands.DModule.SupportedHom
import Canon.Lemmas.ClassicalLanglands.SixOperations.SupportDualitySheaf
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus
import Mathlib.CategoryTheory.Triangulated.Orthogonal

/-!
# Maps out of an extension by zero

Let `M_Z` be the extension by zero of a sheaf of modules `M` from a locally closed subset `Z`. If
`Q` is the part of a complex `B` supported in `Z`, the maps `M_Z ⟶ B` of the derived category are
the maps `M ⟶ Q`, naturally in both. This is the adjunction `i_! ⊣ i^!` followed by `i^* ⊣ i_*`, for
the inclusion `i` of `Z`, without a sheaf of rings on `Z`.

## Main definitions

* `SatakeTheory.IsSupportedPart`: maps `B ⟶ J ⟵ Q` presenting the part of `B` supported in `Z`.
* `SatakeTheory.IsSupportedPart.homEquiv`: the bijection.
-/

universe w w' u v t

open CategoryTheory Limits Pretriangulated TopologicalSpace DerivedCategory SheafOfModules
  ClassicalLanglands LanglandsStatement

noncomputable section

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- Maps `Z ⟶ B` compared with maps `A ⟶ Q` through `A ⟵ W ⟶ Z` and `B ⟶ J ⟵ Q`. -/
def roofEquiv {A W Z B J Q : C} {i : W ⟶ A} {p : W ⟶ Z} {u : B ⟶ J} {a : Q ⟶ J}
    (hu : Function.Bijective fun f : Z ⟶ B => f ≫ u)
    (ha : Function.Bijective fun f : Z ⟶ Q => f ≫ a)
    (hp : Function.Bijective fun f : Z ⟶ Q => p ≫ f)
    (hi : Function.Bijective fun f : A ⟶ Q => i ≫ f) : (Z ⟶ B) ≃ (A ⟶ Q) :=
  (Equiv.ofBijective _ hu).trans ((Equiv.ofBijective _ ha).symm.trans
    ((Equiv.ofBijective _ hp).trans (Equiv.ofBijective _ hi).symm))

theorem roofEquiv_eq_iff {A W Z B J Q : C} {i : W ⟶ A} {p : W ⟶ Z} {u : B ⟶ J} {a : Q ⟶ J}
    (hu : Function.Bijective fun f : Z ⟶ B => f ≫ u)
    (ha : Function.Bijective fun f : Z ⟶ Q => f ≫ a)
    (hp : Function.Bijective fun f : Z ⟶ Q => p ≫ f)
    (hi : Function.Bijective fun f : A ⟶ Q => i ≫ f) (f : Z ⟶ B) (g : A ⟶ Q) :
    roofEquiv hu ha hp hi f = g ↔ ∃ c : Z ⟶ Q, c ≫ a = f ≫ u ∧ p ≫ c = i ≫ g := by
  let c := (Equiv.ofBijective _ ha).symm (f ≫ u)
  have hc : c ≫ a = f ≫ u := (Equiv.ofBijective _ ha).apply_symm_apply _
  refine ((Equiv.ofBijective _ hi).symm_apply_eq (x := p ≫ c) (y := g)).trans
    ⟨fun h => ⟨c, hc, h⟩, fun ⟨c', h, h'⟩ => ?_⟩
  obtain rfl : c' = c := ha.1 (h.trans hc.symm)
  exact h'

end CategoryTheory

namespace SatakeTheory

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  [HasDerivedCategory.{w} (SheafOfModules.{u} R)]

section

variable (U : Opens X) [HasDerivedCategory.{w'} (SheafOfModules.{u} (restrictSheafRing U R))]

/-- The sections supported in an open of a complex vanishing on it are zero. -/
theorem isZero_derivedSupported {A : DerivedCategory (SheafOfModules.{u} R)}
    (hA : supportOutside U R A) :
    IsZero ((sectionsSupportedInFunctor U).mapDerivedCategory.obj A) := by
  let B := (sectionsSupportedInFunctor U).mapDerivedCategory.obj A
  suffices IsIso (0 : B ⟶ B) from
    (IsZero.iff_id_eq_zero B).2 ((cancel_epi (0 : B ⟶ B)).1 (by simp))
  rw [DerivedCategory.isIso_iff]
  intro n
  have hn : IsZero ((homologyFunctor _ n).obj
      ((sectionsSupportedInFunctor U).mapDerivedCategory.obj A)) :=
    (isZero_sectionsSupportedIn_of_isZero_restrictModules le_rfl
      (((homologyFunctor _ n).map_isZero hA).of_iso
        (((restrictModules U R).mapDerivedHomologyIso n).app A).symm)).of_iso
      (((sectionsSupportedInFunctor U).mapDerivedHomologyIso n).app A)
  exact ⟨0, hn.eq_of_src _ _, hn.eq_of_src _ _⟩

/-- A module supported in an open has no maps to the complexes vanishing on it. -/
theorem leftOrthogonal_supportOutside {N : SheafOfModules.{u} R}
    [IsIso (sectionsSupportedInι N U)] (n : ℤ) :
    (supportOutside U R).leftOrthogonal ((singleFunctor _ n).obj N) := by
  intro C f hC
  have := isIso_derivedSupportedι_single U N n
  obtain ⟨g, rfl⟩ := (bijective_comp_derivedSupportedι U C).2 f
  rw [(isZero_derivedSupported U hC).eq_of_tgt g 0]
  exact zero_comp

/-- A module with zero stalks at the points of an open is a complex vanishing on it. -/
theorem supportOutside_single {N : SheafOfModules.{u} R}
    (hN : ∀ x ∈ U, IsZero ((stalkAb R x).obj N)) (n : ℤ) :
    supportOutside U R ((singleFunctor _ n).obj N) := by
  have hs (V : Opens X) (hV : V ≤ U) (s : N.val.obj (.op V)) : s = 0 :=
    TopCat.Presheaf.section_ext ⟨N.val.presheaf, N.isSheaf⟩ V s 0 fun x hx =>
      @Subsingleton.elim _ (AddCommGrpCat.subsingleton_of_isZero (hN x (hV hx))) _ _
  have hz : IsZero ((restrictModules U R).obj N) :=
    (IsZero.iff_id_eq_zero _).2 (SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun W =>
      ModuleCat.hom_ext <| LinearMap.ext fun s => hs _ (by rintro _ ⟨y, -, rfl⟩; exact y.2) s)
  exact ((singleFunctor _ n).map_isZero hz).of_iso
    (((restrictModules U R).mapDerivedCategorySingleFunctor n).app N)

/-- Maps to a complex without maps from those vanishing on an open only see the sections supported
in it. -/
theorem bijective_comp_sectionsSupportedInι (M : SheafOfModules.{u} R)
    {Q : DerivedCategory (SheafOfModules.{u} R)} (hQ : (supportOutside U R).rightOrthogonal Q) :
    Function.Bijective fun f : (singleFunctor _ 0).obj M ⟶ Q =>
      (singleFunctor _ 0).map (sectionsSupportedInι M U) ≫ f := by
  have := isTriangulated_supportOutside U R
  rw [← ObjectProperty.isLocal_trW] at hQ
  have hS : (ShortComplex.mk (sectionsSupportedInι M U) (cokernel.π _)
      (cokernel.condition _)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance
  refine hQ _ (ObjectProperty.trW.mk _ hS.singleTriangle_distinguished
    (supportOutside_single U (fun x hx => ?_) 0))
  exact (hS.map_of_exact (stalkAb R x)).isIso_f_iff.1 (isIso_stalkAb_sectionsSupportedInι M hx)

end

variable {Z : Set X} (hZ : IsLocallyClosed Z)

omit [HasDerivedCategory.{w} (SheafOfModules.{u} R)] in
/-- The extension by zero from a locally closed subset is supported in its coborder. -/
instance isIso_sectionsSupportedInι_extendByZero (M : SheafOfModules.{u} R) :
    IsIso (sectionsSupportedInι ((extendByZero hZ).obj M) (coborderOpens hZ)) := by
  refine isIso_of_stalkAb _ fun x => ?_
  by_cases hx : x ∈ coborderOpens hZ
  · exact isIso_stalkAb_sectionsSupportedInι _ hx
  · exact (isZero_stalkAb_sectionsSupportedIn _ hx).isIso
      (isZero_stalkAb_extendByZero hZ M fun h => hx (subset_coborder h)) _

/-- Maps out of an extension by zero to a complex vanishing off the closure are maps out of the
sections supported in the coborder. -/
theorem bijective_comp_extendByZeroπ
    [HasDerivedCategory.{w'} (SheafOfModules.{u} (restrictSheafRing (exteriorOpens Z) R))]
    (M : SheafOfModules.{u} R)
    {Q : DerivedCategory (SheafOfModules.{u} R)} (hQ : supportOutside (exteriorOpens Z) R Q) :
    Function.Bijective fun f : (singleFunctor _ 0).obj ((extendByZero hZ).obj M) ⟶ Q =>
      (singleFunctor _ 0).map (extendByZeroπ hZ M) ≫ f := by
  have := isTriangulated_supportOutside (exteriorOpens Z) R
  have hQ' : (supportOutside (exteriorOpens Z) R).leftOrthogonal.rightOrthogonal Q :=
    fun A f hA => hA f hQ
  rw [← ObjectProperty.isLocal_trW] at hQ'
  have : IsIso (sectionsSupportedInι (sectionsSupportedIn M (exteriorOpens Z)) (exteriorOpens Z)) :=
    isIso_sectionsSupportedInι_self _ M le_rfl
  exact hQ' _ (ObjectProperty.trW.mk' _
    (shortExact_supportedQuotient M (exteriorOpens_le hZ)).singleTriangle_distinguished
    (leftOrthogonal_supportOutside _ 0))

variable
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (restrictSheafRing (coborderOpens hZ) R))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (restrictSheafRing (exteriorOpens Z) R))]

/-- Maps `B ⟶ J ⟵ Q` present `Q` as the part of `B` supported in `Z`: the first is invertible on the
coborder of `Z`, the second off the exterior. -/
structure IsSupportedPart {B J Q : DerivedCategory (SheafOfModules.{u} R)} (u : B ⟶ J)
    (a : Q ⟶ J) : Prop where
  trW_left : (supportOutside (coborderOpens hZ) R).trW u
  trW_right : (supportOutside (exteriorOpens Z) R).rightOrthogonal.trW a
  supportOutside : supportOutside (exteriorOpens Z) R Q
  rightOrthogonal : (ClassicalLanglands.supportOutside (coborderOpens hZ) R).rightOrthogonal Q

namespace IsSupportedPart

variable {hZ} {B J Q : DerivedCategory (SheafOfModules.{u} R)} {u : B ⟶ J} {a : Q ⟶ J}
  (h : IsSupportedPart hZ u a) (M : SheafOfModules.{u} R)

include h in
theorem bijective_comp_left : Function.Bijective fun f :
    (singleFunctor _ 0).obj ((extendByZero hZ).obj M) ⟶ B => f ≫ u := by
  have := isTriangulated_supportOutside (coborderOpens hZ) R
  have h' := leftOrthogonal_supportOutside (coborderOpens hZ) (N := (extendByZero hZ).obj M) 0
  rw [← ObjectProperty.isColocal_trW] at h'
  exact h' _ h.trW_left

include h in
theorem bijective_comp_right : Function.Bijective fun f :
    (singleFunctor _ 0).obj ((extendByZero hZ).obj M) ⟶ Q => f ≫ a := by
  have := isTriangulated_supportOutside (exteriorOpens Z) R
  have h' : (ClassicalLanglands.supportOutside (exteriorOpens Z) R).rightOrthogonal.leftOrthogonal
      ((singleFunctor _ 0).obj ((extendByZero hZ).obj M)) := fun A f hA =>
    hA f (supportOutside_single _ (fun x (hx : x ∈ exteriorOpens Z) =>
      isZero_stalkAb_extendByZero hZ M fun hx' => hx (subset_closure hx')) 0)
  rw [← ObjectProperty.isColocal_trW] at h'
  exact h' _ h.trW_right

/-- **Maps out of an extension by zero** are maps to the supported part of the target. -/
def homEquiv : ((singleFunctor _ 0).obj ((extendByZero hZ).obj M) ⟶ B) ≃
    ((singleFunctor _ 0).obj M ⟶ Q) :=
  roofEquiv (h.bijective_comp_left M) (h.bijective_comp_right M)
    (bijective_comp_extendByZeroπ hZ M h.supportOutside)
    (bijective_comp_sectionsSupportedInι (coborderOpens hZ) M h.rightOrthogonal)

variable {M}

theorem homEquiv_eq_iff {f : (singleFunctor _ 0).obj ((extendByZero hZ).obj M) ⟶ B}
    {g : (singleFunctor _ 0).obj M ⟶ Q} :
    h.homEquiv M f = g ↔ ∃ c : (singleFunctor _ 0).obj ((extendByZero hZ).obj M) ⟶ Q,
      c ≫ a = f ≫ u ∧ (singleFunctor _ 0).map (extendByZeroπ hZ M) ≫ c =
        (singleFunctor _ 0).map (sectionsSupportedInι M (coborderOpens hZ)) ≫ g :=
  roofEquiv_eq_iff _ _ _ _ f g

theorem homEquiv_naturality_left {M' : SheafOfModules.{u} R} (φ : M' ⟶ M)
    (f : (singleFunctor _ 0).obj ((extendByZero hZ).obj M) ⟶ B) :
    h.homEquiv M' ((singleFunctor _ 0).map ((extendByZero hZ).map φ) ≫ f) =
      (singleFunctor _ 0).map φ ≫ h.homEquiv M f := by
  obtain ⟨c, hc, hc'⟩ := h.homEquiv_eq_iff.1 (rfl : h.homEquiv M f = _)
  refine h.homEquiv_eq_iff.2 ⟨(singleFunctor _ 0).map ((extendByZero hZ).map φ) ≫ c, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, hc]
  · rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, extendByZeroπ_map,
      ← sectionsSupportedInMap_ι, Functor.map_comp_assoc, Functor.map_comp_assoc, hc']

theorem homEquiv_naturality_right {B' J' Q' : DerivedCategory (SheafOfModules.{u} R)}
    {u' : B' ⟶ J'} {a' : Q' ⟶ J'} (h' : IsSupportedPart hZ u' a') {b : B ⟶ B'} {j : J ⟶ J'}
    {q : Q ⟶ Q'} (hb : u ≫ j = b ≫ u') (hq : a ≫ j = q ≫ a')
    (f : (singleFunctor _ 0).obj ((extendByZero hZ).obj M) ⟶ B) :
    h'.homEquiv M (f ≫ b) = h.homEquiv M f ≫ q := by
  obtain ⟨c, hc, hc'⟩ := h.homEquiv_eq_iff.1 (rfl : h.homEquiv M f = _)
  refine h'.homEquiv_eq_iff.2 ⟨c ≫ q, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, ← hb, ← hq, reassoc_of% hc]
  · rw [reassoc_of% hc']

end IsSupportedPart

variable {hZ}

/-- Maps out of extensions by zero to a functor whose supported parts are a functor, naturally. -/
theorem IsSupportedPart.exists_natural_homEquiv {H : Type t} [Category.{v} H]
    {B J Q Q' : H ⥤ DerivedCategory (SheafOfModules.{u} R)} {u : B ⟶ J} {a : Q ⟶ J}
    (h : ∀ T, IsSupportedPart hZ (u.app T) (a.app T)) (τ : Q ≅ Q') :
    ∃ Λ : ∀ (M : SheafOfModules.{u} R) (T : H),
        ((singleFunctor _ 0).obj ((extendByZero hZ).obj M) ⟶ B.obj T) ≃
          ((singleFunctor _ 0).obj M ⟶ Q'.obj T),
      (∀ ⦃M M' : SheafOfModules.{u} R⦄ (φ : M ⟶ M') (T : H)
        (f : (singleFunctor _ 0).obj ((extendByZero hZ).obj M') ⟶ B.obj T),
        Λ M T ((singleFunctor _ 0).map ((extendByZero hZ).map φ) ≫ f) =
          (singleFunctor _ 0).map φ ≫ Λ M' T f) ∧
      ∀ (M : SheafOfModules.{u} R) ⦃T T' : H⦄ (g : T ⟶ T')
        (f : (singleFunctor _ 0).obj ((extendByZero hZ).obj M) ⟶ B.obj T),
        Λ M T' (f ≫ B.map g) = Λ M T f ≫ Q'.map g := by
  refine ⟨fun M T => ((h T).homEquiv M).trans (τ.app T).homToEquiv, fun M M' φ T f => ?_,
    fun M T T' g f => ?_⟩
  · change (h T).homEquiv M _ ≫ τ.hom.app T = _ ≫ (h T).homEquiv M' f ≫ τ.hom.app T
    rw [(h T).homEquiv_naturality_left φ f, Category.assoc]
  · change (h T').homEquiv M _ ≫ τ.hom.app T' = ((h T).homEquiv M f ≫ τ.hom.app T) ≫ Q'.map g
    rw [(h T).homEquiv_naturality_right (h T') (u.naturality g).symm (a.naturality g).symm f,
      Category.assoc, Category.assoc, τ.hom.naturality]

end SatakeTheory
