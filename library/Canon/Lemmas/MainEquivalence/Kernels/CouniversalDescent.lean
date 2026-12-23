import Canon.Lemmas.CategoryTheory.Monoidal.LeftProjectionFormula
import Canon.Lemmas.CategoryTheory.Triangulated.UniversalArrowDescent
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.CouniversalMates
import Canon.Lemmas.SatakeTheory.Tori.Localisation.CouniversalTensor

/-!
# Universal arrows under right adjoints

In a square of left adjoints that keeps couniversal arrows, an arrow `u` to a value of one functor
has direct images: arrows `u₀` between the sources of couniversal arrows.  For exact functors that
preserve coproducts, the direct images of universal arrows are universal as soon as this holds for
one arrow out of every value of left adjoints whose right adjoints detect zero.

## Main definition

* `SatakeTheory.MainEquivalence.IsImageArrow`: direct images of arrows.

## Main result

* `SatakeTheory.MainEquivalence.IsImageArrow.isUniversalArrowTo`: the criterion.
-/

universe w

namespace SatakeTheory.MainEquivalence

open CategoryTheory Limits Triangulated LanglandsSpectral SatakeTheory.CoarseFunctor

variable {A B A₀ B₀ : Type*} [Category* A] [Category* B] [Category* A₀] [Category* B₀]
  {G : B ⥤ A} {G₀ : B₀ ⥤ A₀} {P : A₀ ⥤ A} {Q : B₀ ⥤ B} (θ : Q ⋙ G ≅ G₀ ⋙ P) {R : A} {N : B}
  {R₀ : A₀} {N₀ : B₀}

/-- The arrow `u₀` is a **direct image** of the arrow `u`: couniversal arrows to the source and to
the target of `u` carry one to the other. -/
def IsImageArrow (u : R ⟶ G.obj N) (u₀ : R₀ ⟶ G₀.obj N₀) : Prop :=
  ∃ (a : P.obj R₀ ⟶ R) (b : Q.obj N₀ ⟶ N), (∀ X, Function.Bijective fun f : X ⟶ R₀ => P.map f ≫ a) ∧
    (∀ X, Function.Bijective fun f : X ⟶ N₀ => Q.map f ≫ b) ∧
      P.map u₀ ≫ θ.inv.app N₀ ≫ G.map b = a ≫ u

namespace IsImageArrow

variable {S : A ⥤ A₀} (adj : P ⊣ S) {T : B ⥤ B₀} (adj' : Q ⊣ T)

/-- Direct images, read with the right adjoints. -/
theorem isUniversalArrowTo_iff {u : R ⟶ G.obj N} {u₀ : R₀ ⟶ G₀.obj N₀} (h : IsImageArrow θ u u₀)
    (e : G ⋙ S ≅ T ⋙ G₀)
    (he : ∀ V, P.map (e.inv.app V) ≫ adj.counit.app (G.obj V) =
      θ.inv.app (T.obj V) ≫ G.map (adj'.counit.app V)) :
    G₀.IsUniversalArrowTo (S.map u ≫ e.hom.app N) ↔ G₀.IsUniversalArrowTo u₀ := by
  obtain ⟨a, b, ha, hb, h⟩ := h
  have := (isUniversalArrowTo_op_iff adj a).1 ((isUniversalArrowTo_op_iff_bijective a).2 ha)
  have := (isUniversalArrowTo_op_iff adj' b).1 ((isUniversalArrowTo_op_iff_bijective b).2 hb)
  have hb' : Q.map (adj'.homEquiv _ _ b) ≫ adj'.counit.app N = b :=
    (adj'.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
  have hn := θ.inv.naturality (adj'.homEquiv _ _ b)
  have key : adj.homEquiv _ _ a ≫ S.map u = u₀ ≫ G₀.map (adj'.homEquiv _ _ b) ≫ e.inv.app N := by
    refine (adj.homEquiv _ _).symm.injective ?_
    rw [← adj.homEquiv_naturality_right, Equiv.symm_apply_apply, ← h, adj.homEquiv_counit,
      P.map_comp, P.map_comp, Category.assoc, Category.assoc, he]
    simp only [Functor.comp_map, Functor.comp_obj] at hn
    rw [reassoc_of% hn, ← G.map_comp, hb']
  have key' : adj.homEquiv _ _ a ≫ S.map u ≫ e.hom.app N =
      u₀ ≫ G₀.map (adj'.homEquiv _ _ b) := by
    simp [reassoc_of% key]
  rw [← Functor.IsUniversalArrowTo.precomp_iff (adj.homEquiv _ _ a), key',
    Functor.IsUniversalArrowTo.postcomp_iff]

/-- Direct images do not depend on an isomorphism of the source. -/
theorem precomp {θ : Q ⋙ G ≅ G₀ ⋙ P} {u : R ⟶ G.obj N} {u₀ : R₀ ⟶ G₀.obj N₀}
    (h : IsImageArrow θ u u₀) {R' : A} (i : R' ≅ R) : IsImageArrow θ (i.hom ≫ u) u₀ := by
  obtain ⟨a, b, ha, hb, h⟩ := h
  exact ⟨a ≫ i.inv, b, bijective_map_comp_iso ha i.inv, hb, by simpa using h⟩

section Monoidal

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory A₀] [MonoidalCategory B₀]
  [G.Monoidal] [G₀.Monoidal] [P.Monoidal] [Q.Monoidal] {θ} [NatTrans.IsMonoidal θ.inv]

include adj adj' in
/-- **Direct images of tensor products**, by the projection formula. -/
theorem tensor (hθ : ∀ V, KeepsCounits θ V) {M : A₀} {L K : B₀} (κ : M ⟶ G₀.obj L) {V : B}
    {b : Q.obj K ⟶ V} (hb : ∀ X, Function.Bijective fun f : X ⟶ K => Q.map f ≫ b)
    [IsIso (adj.projectionMapRight (G.obj V) M)] [IsIso (adj'.projectionMapRight V L)] :
    IsImageArrow θ (G.obj V ◁ (P.map κ ≫ θ.inv.app L) ≫ μ G V (Q.obj L))
      (G₀.obj K ◁ κ ≫ μ G₀ K L) := by
  refine ⟨_, _, bijective_whiskerRight_of_couniversal adj (hθ V b hb) M,
    bijective_whiskerRight_of_couniversal adj' hb L, ?_⟩
  have hμ := NatTrans.IsMonoidal.tensor (τ := θ.inv) K L
  simp only [Functor.LaxMonoidal.comp_μ, tensorHom_def', Category.assoc, Functor.comp_obj] at hμ
  rw [P.map_comp, Functor.Monoidal.map_whiskerLeft, Category.assoc, Category.assoc, Category.assoc,
    Category.assoc, reassoc_of% hμ]
  simp [← whisker_exchange_assoc]

end Monoidal

section Triangulated

variable [HasShift A ℤ] [HasZeroObject A] [Preadditive A] [∀ n : ℤ, (shiftFunctor A n).Additive]
  [Pretriangulated A] [CategoryTheory.IsTriangulated A] [HasCoproducts.{w} A]
  [HasShift B ℤ] [HasZeroObject B] [Preadditive B] [∀ n : ℤ, (shiftFunctor B n).Additive]
  [Pretriangulated B]
  [HasShift A₀ ℤ] [HasZeroObject A₀] [Preadditive A₀] [∀ n : ℤ, (shiftFunctor A₀ n).Additive]
  [Pretriangulated A₀]
  [HasShift B₀ ℤ] [HasZeroObject B₀] [Preadditive B₀] [∀ n : ℤ, (shiftFunctor B₀ n).Additive]
  [Pretriangulated B₀]
  [G.IsRightAdjoint] [G.CommShift ℤ] [G.IsTriangulated] [G₀.IsRightAdjoint] [G₀.CommShift ℤ]
  [G₀.IsTriangulated] [S.CommShift ℤ] [S.IsTriangulated] [T.CommShift ℤ] [T.IsTriangulated]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) S]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) T]
  {I : Type w} {E : I → Type*} [∀ i, Category (E i)] [∀ i, HasShift (E i) ℤ]
  [∀ i, HasZeroObject (E i)] [∀ i, Preadditive (E i)] [∀ i (n : ℤ), (shiftFunctor (E i) n).Additive]
  [∀ i, Pretriangulated (E i)] {F : ∀ i, E i ⥤ A} {F' : ∀ i, A ⥤ E i} [∀ i, (F' i).CommShift ℤ]
  [∀ i, (F' i).IsTriangulated] [∀ i, PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) (F' i)]

include adj adj' in
/-- **Direct images of universal arrows are universal** if this holds for one universal arrow out of
every value of left adjoints whose right adjoints detect zero. -/
theorem isUniversalArrowTo (hθ : ∀ V, KeepsCounits θ V) (adjF : ∀ i, F i ⊣ F' i)
    (hF' : ∀ X, (∀ i, IsZero ((F' i).obj X)) → IsZero X)
    (hF : ∀ i X, ∃ (N : B) (u : (F i).obj X ⟶ G.obj N) (R₀ : A₀) (N₀ : B₀) (u₀ : R₀ ⟶ G₀.obj N₀),
      G.IsUniversalArrowTo u ∧ IsImageArrow θ u u₀ ∧ G₀.IsUniversalArrowTo u₀)
    {u : R ⟶ G.obj N} {u₀ : R₀ ⟶ G₀.obj N₀} (h : IsImageArrow θ u u₀)
    (hu : G.IsUniversalArrowTo u) : G₀.IsUniversalArrowTo u₀ := by
  let β := (mateEquiv adj' adj (.mk _ _ _ _ θ.inv)).natTrans
  have := fun V => (keepsCouniversal_iff_isIso_mate adj' adj θ V).1 (hθ V)
  have : IsIso β := NatIso.isIso_of_isIso_app β
  let e : G ⋙ S ≅ T ⋙ G₀ := (asIso β).symm
  have he (V : B) : P.map (e.inv.app V) ≫ adj.counit.app (G.obj V) =
      θ.inv.app (T.obj V) ≫ G.map (adj'.counit.app V) := by
    simp [e, β]
  let adjG := Adjunction.ofIsRightAdjoint G
  let adjG₀ := Adjunction.ofIsRightAdjoint G₀
  let := adjG.leftAdjointCommShift ℤ
  let := adjG₀.leftAdjointCommShift ℤ
  have := adjG.commShift_of_rightAdjoint ℤ
  have := adjG₀.commShift_of_rightAdjoint ℤ
  have := adjG.isTriangulated_leftAdjoint
  have := adjG₀.isTriangulated_leftAdjoint
  let τ : S ⋙ G₀.leftAdjoint ⟶ G.leftAdjoint ⋙ T :=
    ((mateEquiv adjG adjG₀).symm (TwoSquare.mk _ _ _ _ e.hom)).natTrans
  have := fun J : Type w => τ.isClosedUnderColimitsOfShape_shiftInvertible (Discrete J)
  have hτ (i : I) (X : E i) : IsIso (τ.app ((F i).obj X)) := by
    obtain ⟨N, u, R₀, N₀, u₀, hu, h, hu₀⟩ := hF i X
    refine (adjG.isIso_mate_app_iff adjG₀ e _).2 fun N' u' hu' => ?_
    obtain ⟨φ, rfl⟩ := (hu N').2 u'
    have := hu.isIso_of_comp hu'
    have hn := e.hom.naturality φ
    dsimp only [Functor.comp_map, Functor.comp_obj] at hn
    rw [S.map_comp, Category.assoc, hn, ← Category.assoc, Functor.IsUniversalArrowTo.postcomp_iff]
    exact (isUniversalArrowTo_iff θ adj adj' h e he).2 hu₀
  let := fun i => (adjF i).leftAdjointCommShift ℤ
  have key := CompactLocalizing.prop_of_conservative F' τ.shiftInvertible adjF hF'
    (fun i X n => (NatTrans.isIso_app_iff_of_iso τ (((F i).commShiftIso n).app _)).1 (hτ i _)) R 0
  exact (isUniversalArrowTo_iff θ adj adj' h e he).1 ((adjG.isIso_mate_app_iff adjG₀ e R).1
    ((NatTrans.isIso_app_iff_of_iso τ ((shiftFunctorZero A ℤ).app R)).1 key) N u hu)

end Triangulated

end IsImageArrow

end SatakeTheory.MainEquivalence
