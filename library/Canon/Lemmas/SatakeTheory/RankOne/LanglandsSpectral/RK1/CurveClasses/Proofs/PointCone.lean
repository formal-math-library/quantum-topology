import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.AtlasClasses

/-!
# Cones of units along a point

Let `G` be a point of `X` reaching it smooth locally whose automorphisms have the de Rham
cohomology of a circle.  The counit of pullback along `G` and its right adjoint is split with
kernel desuspension, so the cone of the unit at an object lying over `x⟦1⟧` lies over `x`, and
pullback along `G` is injective on the maps to it of an object over `x`.

See more: Lurie, *Higher algebra*, Section 4.7.3.

## Main results

* `LanglandsSpectral.RK1.eq_zero_of_map_eq_zero_to_cone_unit`.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial Opposite
open MonoidalCategory InfinityCat InfinityCat.Operators InfinityFoundations
open InfinityCat.SymmetricMonoidalInfinityCategory
open DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.ClassicalPrestack
  SatakeTheory.RankOne.DerivedGeometry.ClassicalPrestack DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack
open SSet.Truncated.HomotopyCategory (mk)
open SatakeTheory.RankOne.LanglandsSpectral.RankOne (suspensionHoQCoh
  isStableCategory_underlyingSSet_qcohMonoidal)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

open _root_.LanglandsSpectral.RK1

attribute [local instance] InfinityCat.TwoCells.homCategoryQCat DivisionRing.toRatAlgebra
  RankOne.quasicategory_underlyingSSet_qcohMonoidal RankOne.preadditive_hoQCoh
  RankOne.hasShift_hoQCoh RankOne.hasZeroObject_hoQCoh RankOne.additive_shift_hoQCoh
  RankOne.pretriangulated_hoQCoh

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) {X : ClassicalPrestack k}
  (G : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ X.toBasedCategory)
  {A : CommAlgCat.{u} k ⥤ Type u}
  (e : ∀ R : (ClassicalPrestack.base k).obj, {g : G.obj R ⟶ G.obj R // X.p.map g = 𝟙 _} ≃
    A.obj ((ClassicalPrestack.base k).p.obj R))
  (he : ∀ {R R' : (ClassicalPrestack.base k).obj} (m : R ⟶ R') (g : G.obj R ⟶ G.obj R)
    (hg : X.p.map g = 𝟙 _) (g' : G.obj R' ⟶ G.obj R') (hg' : X.p.map g' = 𝟙 _),
    G.map m ≫ g' = g ≫ G.map m →
      e R' ⟨g', hg'⟩ = A.map ((ClassicalPrestack.base k).p.map m) (e R ⟨g, hg⟩))
  (hG : ∀ (x : X.obj) (p : PrimeSpectrum (X.p.obj x)),
    ∃ (z : (ClassicalPrestack.base k).obj) (b : X.obj) (m : x ⟶ b), Nonempty (G.obj z ⟶ b) ∧
      (X.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))
  {Gq : underlyingQCat (qcohMonoidal hq (ofFunctor A).deRham) ⟶
    underlyingQCat (qcohMonoidal hq (Prestack.point k))}
  (adjq : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq (Prestack.point k))
    (D := qcohMonoidal hq (ofFunctor A).deRham)
    (isSymMonFunctor_pullback hq (toPoint (ofFunctor A).deRham))) Gq)
  (hGq : SSet.PreservesSmallColimits.{u} Gq.hom)
  (h : ∀ {F₀ : hoFunctor.obj (underlyingSSet (qcohMonoidal hq (Prestack.point k))) ⥤
      hoFunctor.obj (underlyingSSet (qcohMonoidal hq (ofFunctor A).deRham))}
    (_ : F₀ = HoCat.functor (underlyingFunctor (C := qcohMonoidal hq (Prestack.point k))
      (D := qcohMonoidal hq (ofFunctor A).deRham)
      (isSymMonFunctor_pullback hq (toPoint (ofFunctor A).deRham))))
    {R₀ : hoFunctor.obj (underlyingSSet (qcohMonoidal hq (ofFunctor A).deRham)) ⥤
      hoFunctor.obj (underlyingSSet (qcohMonoidal hq (Prestack.point k)))}
    (adj₀ : F₀ ⊣ R₀),
    letI e₀ : hoFunctor.obj (underlyingSSet (qcohMonoidal hq (Prestack.point k))) :=
      SSet.hoObj (structureSheaf (Prestack.point k))
    ∃ (p : R₀.obj (F₀.obj e₀) ⟶ e₀) (s : R₀.obj (F₀.obj e₀) ⟶ e₀⟦(-1 : ℤ)⟧)
      (j : e₀⟦(-1 : ℤ)⟧ ⟶ R₀.obj (F₀.obj e₀)),
      adj₀.unit.app e₀ ≫ p = 𝟙 e₀ ∧ j ≫ s = 𝟙 _ ∧
        (p ≫ adj₀.unit.app e₀ : _ ⟶ R₀.obj (F₀.obj e₀)) + s ≫ j = 𝟙 _)

include e he hG adjq hGq h in
/-- **Pullback along the point is injective on the maps to the cone of a unit.** -/
theorem eq_zero_of_map_eq_zero_to_cone_unit
    {F : hoFunctor.obj (underlyingSSet (qcohMonoidal hq X.deRham)) ⥤
      hoFunctor.obj (underlyingSSet (qcohMonoidal hq (ClassicalPrestack.base k).deRham))}
    (hF : F = (hoFunctor.map (underlyingPullback (ClassicalPrestack.deRhamMap G))).toFunctor)
    {R : hoFunctor.obj (underlyingSSet (qcohMonoidal hq (ClassicalPrestack.base k).deRham)) ⥤
      hoFunctor.obj (underlyingSSet (qcohMonoidal hq X.deRham))}
    (adjF : F ⊣ R)
    {x : hoFunctor.obj (underlyingSSet (qcohMonoidal hq (ClassicalPrestack.base k).deRham))}
    (hx : ∀ j : ℤ, j < 0 → ∀ θ : x ⟶ x⟦j⟧, θ = 0)
    {a b K : hoFunctor.obj (underlyingSSet (qcohMonoidal hq X.deRham))}
    (ha : Nonempty (F.obj a ≅ x)) (hb : Nonempty (F.obj b ≅ x⟦(1 : ℤ)⟧))
    {v : R.obj (F.obj b) ⟶ K} {δ : K ⟶ b⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (adjF.unit.app b) v δ ∈ distTriang _) (ψ : a ⟶ K) (hψ : F.map ψ = 0) :
    ψ = 0 := by
  let Z := X.deRham
  let S := ClassicalPrestack.base k
  have hd := ClassicalPrestack.descends_reachedPoints (k := k) X (fun z : S.obj => G.obj z)
    fun y _ => hG y
  have : S.p.Faithful := inferInstanceAs (𝟭 (CommAlgCat.{u} k)).Faithful
  obtain ⟨B, P, W, π, hπ, pr, i, vB, r, a', c, hpr, hu, hvB, hsq, hA, hC, hloc, hi, hr⟩ :=
    exists_frameData G X.toFinal e he hd G.w
  obtain ⟨⟨g', ⟨adj⟩⟩, hsplit⟩ := exists_adjunction_splitting_of_bundle hq hπ hpr hu hvB hsq hA hC
    hloc hi hr adjq hGq h
  subst hF
  let F' : hoFunctor.obj (underlyingSSet (qcohMonoidal hq Z)) ⥤
      hoFunctor.obj (underlyingSSet (qcohMonoidal hq S.deRham)) :=
    (hoFunctor.map (underlyingPullback (ClassicalPrestack.deRhamMap G))).toFunctor
  obtain ⟨hc, ht⟩ := exists_isTriangulated_of_preservesSmallColimits.{u}
    (C := underlyingSSet (qcohMonoidal hq Z)) (D := underlyingSSet (qcohMonoidal hq S.deRham))
    (F := underlyingPullback (ClassicalPrestack.deRhamMap G))
    (preservesSmallColimits_underlyingPullback_field _)
    (isStableCategory_underlyingSSet_qcohMonoidal hq S.deRham).exists_zero
    (suspensionHoQCoh hq Z) (suspensionHoQCoh hq S.deRham)
    (isStableCategory_underlyingSSet_qcohMonoidal hq Z).exists_zero
    (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh Z) fun _ => inferInstance)
    (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  let : F'.CommShift ℤ := hc
  have : F'.IsTriangulated := ht
  obtain ⟨ι, w, hs⟩ := hsplit rfl adjF
  have hM : ∀ y : hoFunctor.obj (underlyingSSet (qcohMonoidal hq S.deRham)),
      Nonempty ((shiftFunctor _ (-1 : ℤ)).obj y ≅ y⟦(-1 : ℤ)⟧) := fun y => ⟨Iso.refl _⟩
  obtain ⟨eK⟩ := nonempty_iso_cone_unit (F := F') adjF hM hs hT
  obtain ⟨eb⟩ := hb
  refine (bijective_map_of_splitting_counit (F := F') adjF hM hs
    (fun a₁ b₁ i₁ i₂ hlt ha₁ hb₁ =>
      eq_zero_of_shift_lt_of_reached hq G hG adj rfl hsplit x hx hlt ha₁ hb₁)
    ha ⟨eK ≪≫ (shiftFunctor _ (-1 : ℤ)).mapIso eb ≪≫
      (shiftShiftNeg x (1 : ℤ))⟩).1 (hψ.trans (F'.map_zero _ _).symm)

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
