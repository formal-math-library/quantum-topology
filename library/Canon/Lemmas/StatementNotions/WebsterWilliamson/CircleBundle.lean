import Canon.Lemmas.StatementNotions.WebsterWilliamson.Descent
import Canon.Lemmas.StatementNotions.WebsterWilliamson.SphereCohomology
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Circle bundles

Let a compact group `G` act freely on a Hausdorff space `P`, with closed quotient map `p : P ⟶ X`.
Pulled back along itself, `p` is the projection `G × P ⟶ P`. For the circle this shows that the
cone of the unit `F ⟶ Rp_* p^* F` at a constant object `F` in degree `0` is `F⟦-1⟧`; the boundary
map of the triangle is the Euler class of the circle bundle.

## Main definitions

* `IsFreeQuotient G p`.

## Main results

* `IsUnitCone.action`: the quotient map, pulled back along itself.
* `isUnitCone_circleBundle`: the triangle of a circle bundle.
-/

universe w u

open CategoryTheory Limits TopologicalSpace Topology Pretriangulated TopCat.Sheaf.Microlocal

noncomputable section

namespace StatementNotions.WebsterWilliamson

section Quotient

variable {R : Type u} [Ring R] {P X : TopCat.{u}}

/-- A closed quotient map by a free action of a group. -/
structure IsFreeQuotient (G : Type*) [Group G] [MulAction G P] (p : P ⟶ X) : Prop where
  surjective : Function.Surjective p
  isClosedMap : IsClosedMap p
  free : ∀ (g : G) (e : P), g • e = e → g = 1
  apply_eq_iff : ∀ e e' : P, p e = p e' ↔ ∃ g : G, e' = g • e

/-- The fibres of a free quotient by a compact group are compact. -/
theorem IsFreeQuotient.isCompact_fibre {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [MulAction G P] [ContinuousSMul G P] {p : P ⟶ X} (hp : IsFreeQuotient G p) (x : X) :
    IsCompact (p ⁻¹' {x}) := by
  obtain ⟨e, rfl⟩ := hp.surjective x
  have h : p ⁻¹' {p e} = Set.range fun g : G ↦ g • e := by
    ext e'
    exact eq_comm.trans ((hp.apply_eq_iff e e').trans (exists_congr fun g ↦ eq_comm))
  rw [h]
  exact isCompact_range (by fun_prop)

/-- The quotient maps of free actions are open. -/
theorem IsFreeQuotient.isOpenQuotientMap {G : Type*} [Group G] [TopologicalSpace G]
    [MulAction G P] [ContinuousSMul G P] {p : P ⟶ X} (hp : IsFreeQuotient G p) :
    IsOpenQuotientMap p := by
  have h := hp.isClosedMap.isQuotientMap p.hom.continuous hp.surjective
  refine ⟨hp.surjective, p.hom.continuous, fun U hU ↦ h.isOpen_preimage.1 ?_⟩
  have h' : p ⁻¹' (p '' U) = ⋃ g : G, (fun e : P ↦ g • e) ⁻¹' U := by
    ext e
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨e', he', h⟩
      obtain ⟨g, rfl⟩ := (hp.apply_eq_iff e e').1 h.symm
      exact ⟨g, he'⟩
    · rintro ⟨g, hg⟩
      exact ⟨_, hg, ((hp.apply_eq_iff e _).2 ⟨g, rfl⟩).symm⟩
  rw [h']
  exact isOpen_iUnion fun g ↦ hU.preimage (continuous_const_smul g)

section Action

variable [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
  {G : Type u} [TopologicalSpace G] [CompactSpace G] [T2Space G]

/-- For a compact space `G`, cones of units at the point pull back to the projection from a
product with `G`. -/
theorem IsUnitCone.prod [T2Space X] {E C : DPlus R (TopCat.of PUnit.{u + 1})}
    (h : IsUnitCone (toPoint (TopCat.of G)) E C) :
    IsUnitCone (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩ : TopCat.of (G × X) ⟶ X)
      ((inverseImagePlus R (toPoint X)).obj E) ((inverseImagePlus R (toPoint X)).obj C) := by
  let g' : TopCat.of (G × X) ⟶ TopCat.of G := TopCat.ofHom ⟨Prod.fst, continuous_fst⟩
  have w : TopCat.ofHom ⟨Prod.snd, continuous_snd⟩ ≫ toPoint X = g' ≫ toPoint (TopCat.of G) := rfl
  refine h.baseChange w (isIso_baseChange_app_of_isClosedMap w ?_ ?_ ?_ ?_ ?_ _)
  · exact fun s _ ↦ isClosed_discrete _
  · exact isClosedMap_snd_of_compactSpace
  · intro x
    have : (Prod.snd ⁻¹' {x} : Set (G × X)) = Set.univ ×ˢ {x} := by ext; simp
    exact this ▸ isCompact_univ.prod isCompact_singleton
  · exact fun x a ha b hb h ↦ Prod.ext h (ha.trans hb.symm)
  · exact fun x z _ ↦ ⟨(z, x), rfl, rfl⟩

variable [Group G] [MulAction G P] [ContinuousSMul G P]

/-- The cone of the unit of a free quotient by a compact group, pulled back to the total space, is
a cone of the unit of the projection from the product with the group. -/
theorem IsUnitCone.action [T2Space P] {p : P ⟶ X} (hp : IsFreeQuotient G p) {F C : DPlus R X}
    (h : IsUnitCone p F C) :
    IsUnitCone (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩ : TopCat.of (G × P) ⟶ P)
      ((inverseImagePlus R p).obj F) ((inverseImagePlus R p).obj C) := by
  let g' : TopCat.of (G × P) ⟶ P := TopCat.ofHom ⟨fun z ↦ z.1 • z.2, continuous_smul⟩
  have w : TopCat.ofHom ⟨Prod.snd, continuous_snd⟩ ≫ p = g' ≫ p := by
    ext z
    exact (hp.apply_eq_iff _ _).2 ⟨z.1, rfl⟩
  refine h.baseChange w (isIso_baseChange_app_of_isClosedMap w hp.isClosedMap ?_ ?_ ?_ ?_ _)
  · exact isClosedMap_snd_of_compactSpace
  · intro x
    have : (Prod.snd ⁻¹' {x} : Set (G × P)) = Set.univ ×ˢ {x} := by ext; simp
    exact this ▸ isCompact_univ.prod isCompact_singleton
  · rintro x ⟨a, _⟩ rfl ⟨b, x⟩ hb h
    obtain rfl : x = _ := hb
    have h' : (b⁻¹ * a) • x = x := by
      rw [mul_smul]
      exact inv_smul_eq_iff.2 h
    exact Prod.ext (inv_mul_eq_one.1 (hp.free _ _ h')).symm rfl
  · intro x z hz
    obtain ⟨g, hg⟩ := (hp.apply_eq_iff x z).1 hz.symm
    exact ⟨(g, x), rfl, hg.symm⟩

end Action

end Quotient

variable {R : Type} [Ring R] {P X : TopCat.{0}}
  [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} R) X)]

/-- The reduced cohomology of the circle. -/
theorem isUnitCone_circle (E : DPlus R (TopCat.of PUnit.{1})) :
    IsUnitCone (toPoint (TopCat.of Circle)) E (E⟦(-1 : ℤ)⟧) := by
  have h := isUnitCone_sphere 2 ℂ Complex.finrank_real_complex E
  exact IsUnitCone.of_homeomorph (X := Circle) (X' := Metric.sphere (0 : ℂ) 1)
    (Homeomorph.refl _) h

/-- **The triangle of a circle bundle.** -/
theorem isUnitCone_circleBundle [T2Space P] [MulAction Circle P] [ContinuousSMul Circle P]
    {p : P ⟶ X} (hp : IsFreeQuotient Circle p) (E : DPlus R (TopCat.of PUnit.{1})) [E.IsGE 0]
    [E.IsLE 0] :
    IsUnitCone p ((inverseImagePlus R (toPoint X)).obj E)
      (((inverseImagePlus R (toPoint X)).obj E)⟦(-1 : ℤ)⟧) := by
  let F := (inverseImagePlus R (toPoint X)).obj E
  obtain ⟨C, hC⟩ := exists_isConeOf ((directImageAdjunction R p).unit.app F)
  let eF : (inverseImagePlus R p).obj F ≅ (inverseImagePlus R (toPoint P)).obj E :=
    (inverseImagePlusCompIso p (toPoint X)).app E
  obtain ⟨eC⟩ := (IsUnitCone.action hp hC).nonempty_iso ((isUnitCone_circle E).prod (X := P)) eF
    ((inverseImagePlus R _ ⋙ directImagePlus R _).mapIso eF)
    ((directImageAdjunction R _).unit.naturality eF.hom).symm
  let eN : (inverseImagePlus R p).obj (C⟦(1 : ℤ)⟧) ≅ (inverseImagePlus R p).obj F :=
    ((inverseImagePlus R p).commShiftIso (1 : ℤ)).app C ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso
      (eC ≪≫ ((inverseImagePlus R (toPoint P)).commShiftIso (-1 : ℤ)).app E) ≪≫
        (shiftFunctorCompIsoId _ (-1 : ℤ) 1 (by simp)).app _ ≪≫ eF.symm
  let t := DerivedCategory.Plus.TStructure.t (C := TopCat.Sheaf (ModuleCat.{0} R) X)
  let t' := DerivedCategory.Plus.TStructure.t (C := TopCat.Sheaf (ModuleCat.{0} R) P)
  have h₀ : F.IsLE 0 := isLE_inverseImagePlus _ E 0
  have h₁ : F.IsGE 0 := isGE_inverseImagePlus _ E 0
  have h₂ : (C⟦(1 : ℤ)⟧).IsLE 0 := isLE_of_inverseImagePlus hp.surjective
    (have := isLE_inverseImagePlus p F 0; t'.isLE_of_iso eN.symm 0)
  have h₃ : (C⟦(1 : ℤ)⟧).IsGE 0 := isGE_of_inverseImagePlus hp.surjective
    (have := isGE_inverseImagePlus p F 0; t'.isGE_of_iso eN.symm 0)
  have h₄ : C.IsGE 1 := t.isGE_of_shift C 1 1 0
  obtain ⟨e⟩ := nonempty_iso_of_inverseImagePlus hp.surjective hC
    (fun φ ↦ t.zero_of_isLE_of_isGE φ 0 1 zero_lt_one h₂ h₄) eN
  exact IsUnitCone.of_iso hC (Iso.refl _)
    ((shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by simp)).symm.app C ≪≫
      (shiftFunctor _ (-1 : ℤ)).mapIso e)

end StatementNotions.WebsterWilliamson
