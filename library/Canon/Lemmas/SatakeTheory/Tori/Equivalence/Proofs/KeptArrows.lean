import Canon.InfinityFoundations.AdjointFunctor.Proofs.Adjoints
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.ExteriorDetection

/-!
# Functors that commute with exterior products keep universal arrows

Let `W` be a perfect Artin stack and `T` the de Rham prestack of a power of a proper curve.  Let two
functors of the sheaves on `W` and on `W × T` preserve colimits and commute with exterior products
with sheaves on `T`.  They carry universal arrows for pullback along `W × T ⟶ W` to universal arrows
if the first one fixes generators whose pullbacks have no new endomorphisms.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4 and 1.5.4.

## Main results

* `SatakeTheory.isUniversalArrowTo_map_prodFst`: universal arrows over a perfect Artin stack.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat InfinityCat.Operators
  InfinityCat.SymmetricMonoidalInfinityCategory InfinityFoundations LanglandsStatement
  LanglandsSpectral LanglandsSpectral.RankOne LanglandsTheory

namespace SatakeTheory

/-- Functors that preserve small colimits are left adjoints on homotopy categories. -/
theorem isLeftAdjoint_hoFunctor_map {C D : SSet.{u + 1}} [Quasicategory C] [Quasicategory D]
    (hC : InfinityCat.IsPresentable.{u} C) (hD : InfinityCat.IsPresentable.{u} D) {F : C ⟶ D}
    (hF : SSet.PreservesSmallColimits.{u} F) : (hoFunctor.map F).toFunctor.IsLeftAdjoint := by
  obtain ⟨G, hG⟩ := (exists_rightAdjoint_iff hC hD F).2 hF
  obtain ⟨adj⟩ := IsLeftAdjoint.nonempty_adjunction
    (C := (⟨C, inferInstance⟩ : SSet.QCat.{u + 1})) (D := (⟨D, inferInstance⟩ : SSet.QCat.{u + 1}))
    (F := ObjectProperty.homMk F) (G := ObjectProperty.homMk G) hG
  exact adj.homotopyCategoryAdjunction.isLeftAdjoint

variable {k : Type u} [Field k] [CharZero k] {W T : Prestack k} [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

attribute [local instance] DivisionRing.toRatAlgebra hasShiftColours

omit [Quasicategory (DGAlgebra k)] in
variable (W) in
/-- Pullback to the product with a prestack that has a point is faithful. -/
theorem faithful_hoPullback_prodFst (t₀ : point k ⟶ T) :
    (hoPullback (prod.fst W T)).Faithful :=
  have : (sheafPullback (prod.fst W T)).Faithful := Functor.Faithful.of_comp_eq
    (sheafPullback_comp_eq_id (Prestack.prod.lift_fst (𝟙 W) (toPoint W ≫ t₀)))
  this

section Products

variable {D} (hD : (qcohMonoidal hm (prod W T)).IsTensorProduct D)

include hD

/-- Exterior products with a sheaf. -/
theorem nonempty_exterior_iso (y : (QCoh W : SSet.{u + 1}) _⦋0⦌) :
    Nonempty ((hoFunctor.map (lift (underlyingPullback (prod.snd W T))
      (SSet.const ((underlyingPullback (prod.fst W T)).app _ y)) ≫ D)).toFunctor ≅
        exteriorWith W T (sheafClass y)) := by
  let K := (underlyingPullback (prod.fst W T)).app _ y
  obtain ⟨i⟩ := Tori.nonempty_twist_iso_tensorClass hm hD K
  have h : lift (underlyingPullback (prod.snd W T)) (SSet.const K) ≫ D =
      underlyingPullback (prod.snd W T) ≫ lift (𝟙 _) (SSet.const K) ≫ D := by
    rw [comp_lift_assoc, Category.comp_id, SSet.comp_const]
  exact ⟨eqToIso (congrArg Cat.Hom.toFunctor ((congrArg hoFunctor.map h).trans
    (hoFunctor.map_comp _ _))) ≪≫ Functor.isoWhiskerLeft _ (i ≪≫
      eqToIso (congrArg Tori.tensorClass (pullbackClass_sheafClass (prod.fst W T) y).symm))⟩

variable (hW : IsPerfectArtinStack W) (hT : IsUniversallyLeftAdjointable (toPoint T))
  {hT₀ : Quasicategory (QCoh T : SSet.{u + 1})}
  (hT' : InfinityCat.IsPresentable.{u} (QCoh T : SSet.{u + 1})) (t₀ : point k ⟶ T)
  {G : Set ((QCoh W : SSet.{u + 1}) _⦋0⦌)}
  (hG : ∀ y ∈ G, ∀ n : ℤ, ∃ y' ∈ G,
    Nonempty (((hoToColours hm W).obj (hoObj y))⟦n⟧ ≅ (hoToColours hm W).obj (hoObj y')))
  (hgen : ∀ P : Set ((QCoh W : SSet.{u + 1}) _⦋0⦌),
    IsClosedUnderSmallColimits.{u} (QCoh W : SSet.{u + 1}) P → G ⊆ P → ∀ y, y ∈ P)
  (hr : ∀ y ∈ G, ∀ g : (hoPullback (prod.fst W T)).obj (hoObj y) ⟶
    (hoPullback (prod.fst W T)).obj (hoObj y), ∃ h, (hoPullback (prod.fst W T)).map h = g)
  {Φ₀ : (QCoh W : SSet.{u + 1}) ⟶ QCoh W} (h₀ : SSet.PreservesSmallColimits.{u} Φ₀)
  (hK : ∀ y ∈ G, Nonempty (hoObj (Φ₀.app _ y) ≅ hoObj y))
  {Φ₁ : (QCoh (prod W T) : SSet.{u + 1}) ⟶ QCoh (prod W T)}
  (h₁ : SSet.PreservesSmallColimits.{u} Φ₁)
  (hθ : ∀ {K : SSet.{u + 1}} (V : K ⟶ (QCoh T : SSet.{u + 1})) (M : K ⟶ (QCoh W : SSet.{u + 1})),
    AreNaturallyEquivalent ((lift (V ≫ underlyingPullback (prod.snd W T))
        (M ≫ underlyingPullback (prod.fst W T)) ≫ D) ≫ Φ₁)
      (lift (V ≫ underlyingPullback (prod.snd W T))
        ((M ≫ Φ₀) ≫ underlyingPullback (prod.fst W T)) ≫ D))

include hW hT hT' t₀ hG hgen hr h₀ hK h₁ hθ

/-- **Functors that commute with exterior products keep universal arrows.** -/
theorem isUniversalArrowTo_map_prodFst
    (α : hoPullback (prod.fst W T) ⋙ (hoFunctor.map Φ₁).toFunctor ≅
      (hoFunctor.map Φ₀).toFunctor ⋙ hoPullback (prod.fst W T))
    {M N} {u : M ⟶ (hoPullback (prod.fst W T)).obj N}
    (hu : (hoPullback (prod.fst W T)).IsUniversalArrowTo u) :
    (hoPullback (prod.fst W T)).IsUniversalArrowTo
      ((hoFunctor.map Φ₁).toFunctor.map u ≫ α.hom.app N) := by
  obtain ⟨hP₀, hP⟩ := exists_isPresentable_qcoh_prod hW hT'
  have := hW.2.1.1
  have := isLeftAdjoint_hoFunctor_map hW.2.1.isPresentable hW.2.1.isPresentable h₀
  have := isLeftAdjoint_hoFunctor_map hP hP h₁
  have := faithful_hoPullback_prodFst W t₀
  refine isUniversalArrowTo_map_of_exterior hT hG (isIso_of_bijective_exteriorWith hW hT' hgen) hr α
    hK (fun y hy => ?_) hu
  obtain ⟨i⟩ := nonempty_exterior_iso hD y
  obtain ⟨j⟩ := nonempty_exterior_iso hD (Φ₀.app _ y)
  have h := hθ (𝟙 _) (SSet.const y)
  rw [Category.id_comp, SSet.const_comp, SSet.const_comp, SSet.const_comp] at h
  obtain ⟨l⟩ := h.nonempty_iso_hoFunctor
  exact ⟨Functor.isoWhiskerRight i.symm _ ≪≫ eqToIso (congrArg Cat.Hom.toFunctor
    (hoFunctor.map_comp _ _)).symm ≪≫ l ≪≫ j ≪≫
      eqToIso (congrArg (exteriorWith W T) (sheafClass_eq_iff.2 (hK y hy)))⟩

end Products

end SatakeTheory
