import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.CurveClasses.ValueTransformation
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.TensorMap.Proofs.EvaluationValues

/-!
# Classes see maps to the classifying stack of `𝔾ₘ` through their values

A natural transformation on the points reached from a family that reaches the reduced points
smooth locally makes two maps pull classes back alike.  So do maps from the points of a curve to
`pt/𝔾ₘ` with isomorphic values that are trivial on two charts glued along a rational function.

See more: Jouanolou, *Une suite exacte de Mayer-Vietoris en K-théorie algébrique*, Lemme 1.5.

## Main results

* `LanglandsSpectral.RK1.pointClassPullback_eq_of_two_reached`;
* `LanglandsSpectral.RK1.pointClassPullback_eq_of_values`.
-/

universe u

open CategoryTheory CategoryTheory.Limits SSet Simplicial Opposite InfinityCat InfinityFoundations
open MonoidalCategory DerivedGeometry DerivedGeometry.Prestack AlgebraicGeometry
open ClassicalLanglands (germAlgHom schemePrestack)
open AlgebraicSet (functionFieldAlgebra)
open SatakeTheory.RankOne.LanglandsSpectral.CurveClasses (IsTrivialisation)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_hoSheaves preadditive_hoSheaves
  DerivedGeometry.sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k]
  {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})}

/-- A transformation natural on the points reached from two points makes classes pull back alike. -/
theorem pointClassPullback_eq_of_two_reached
    {X Y : @ClassicalPrestack (CommRingCat.of k)
      (@CommRingCat.instCommRingObjForgetRingHomCarrier (CommRingCat.of k))}
    (c₁ c₂ : X.obj)
    (hc : ∀ x : X.obj, _root_.IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x),
      ∃ (b : X.obj) (m : x ⟶ b), (Nonempty (c₁ ⟶ b) ∨ Nonempty (c₂ ⟶ b)) ∧
        (X.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))
    {F G : X.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    (η : ∀ q, Nonempty (c₁ ⟶ q) ∨ Nonempty (c₂ ⟶ q) → (F.obj q ⟶ G.obj q))
    (hη : ∀ q hq, Y.p.map (η q hq) = eqToHom ((F.w_obj q).trans (G.w_obj q).symm))
    (hnat : ∀ {p q : X.obj} (hp : Nonempty (c₁ ⟶ p) ∨ Nonempty (c₂ ⟶ p))
      (hq : Nonempty (c₁ ⟶ q) ∨ Nonempty (c₂ ⟶ q)) (f : p ⟶ q),
      F.map f ≫ η q hq = η p hp ≫ G.map f)
    (e : unitSheaf (ClassicalPrestack.deRham (k := k) Y) ⟶
      (hoPullback (toPoint (ClassicalPrestack.deRham (k := k) Y))).obj L) :
    pointClassPullback (ClassicalPrestack.deRhamMap (k := k) F) e =
      pointClassPullback (ClassicalPrestack.deRhamMap (k := k) G) e := by
  let a : ULift.{u + 1} Bool → X.obj := fun i => bif i.down then c₁ else c₂
  have hr : ∀ q, reachedObjects a q → Nonempty (c₁ ⟶ q) ∨ Nonempty (c₂ ⟶ q) := by
    rintro q ⟨⟨_ | _⟩, h⟩
    · exact Or.inr h
    · exact Or.inl h
  refine pointClassPullback_eq_of_reached a (fun x hx p => ?_) (fun q _ hq => η q (hr q hq))
    (fun q _ hq => hη q (hr q hq)) (fun {p q} _ _ hp hq f => hnat (hr p hp) (hr q hq) f) e
  obtain ⟨b, m, hb, hm⟩ := hc x hx p
  exact hb.elim (fun h => ⟨⟨true⟩, b, m, h, hm⟩) fun h => ⟨⟨false⟩, b, m, h, hm⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
omit [CharZero k] in
/-- Every point of a scheme factors, Zariski locally, through one of two covering affine opens. -/
theorem exists_smooth_reach_charts {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    {U₁ U₂ : X.left.Opens}
    (hU₁ : IsAffineOpen U₁) (hU₂ : IsAffineOpen U₂) (hcov : U₁ ⊔ U₂ = ⊤)
    (q : (schemePrestack X).obj) (p : PrimeSpectrum q.1) :
    ∃ (b : (schemePrestack X).obj) (m : q ⟶ b),
      (Nonempty (CurveClasses.chartPoint hU₁ ⟶ b) ∨ Nonempty (CurveClasses.chartPoint hU₂ ⟶ b)) ∧
        m.1.hom.toRingHom.Smooth ∧ p ∈ Set.range (PrimeSpectrum.comap m.1.hom.toRingHom) := by
  have key : ∀ {U : X.left.Opens} (hU : IsAffineOpen U), q.2.left p ∈ U →
      ∃ (b : (schemePrestack X).obj) (m : q ⟶ b), Nonempty (CurveClasses.chartPoint hU ⟶ b) ∧
        m.1.hom.toRingHom.Smooth ∧ p ∈ Set.range (PrimeSpectrum.comap m.1.hom.toRingHom) := by
    intro U hU hp
    have hV : IsOpen (q.2.left ⁻¹' (U : Set X.left)) := (q.2.left ⁻¹ᵁ U).isOpen
    obtain ⟨_, ⟨t, rfl⟩, hpt, htU⟩ :=
      (PrimeSpectrum.isTopologicalBasis_basic_opens (R := q.1)).exists_subset_of_mem_open
        (show p ∈ q.2.left ⁻¹' (U : Set X.left) from hp) hV
    let S : CommAlgCat.{u} k := CommAlgCat.of k (Localization.Away t)
    let f : q.1 ⟶ S := CommAlgCat.ofHom (IsScalarTower.toAlgHom k q.1 (Localization.Away t))
    let b : (schemePrestack X).obj := ⟨S, (algSpec (CommRingCat.of k)).map f.op ≫ q.2⟩
    have hr : Set.range b.2.left ⊆ Set.range hU.fromSpec := by
      rw [hU.range_fromSpec]
      rintro _ ⟨y, rfl⟩
      exact htU ((PrimeSpectrum.localization_away_comap_range (Localization.Away t) t).le
        ⟨y, rfl⟩)
    let l : (algSpec (CommRingCat.of k)).obj (op b.1) ⟶
        (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k Γ(X.left, U))) :=
      Over.homMk (IsOpenImmersion.lift hU.fromSpec b.2.left hr) (by
        rw [← Over.w (SmoothCrystalsLight.openPoint hU), ← Category.assoc]
        exact (congrArg (· ≫ X.hom) (IsOpenImmersion.lift_fac _ _ hr)).trans (Over.w b.2))
    obtain ⟨φ, hφ⟩ := (algSpec.fullyFaithful.map_bijective _ _).2 l
    refine ⟨b, ⟨f, rfl⟩, ⟨⟨φ.unop, (congrArg (· ≫ SmoothCrystalsLight.openPoint hU) hφ).trans
      (Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ hr))⟩⟩,
      RingHom.Smooth.holdsForLocalizationAway (Localization.Away t) t, ?_⟩
    exact (PrimeSpectrum.localization_away_comap_range (Localization.Away t) t).ge hpt
  rcases (show q.2.left p ∈ U₁ ⊔ U₂ from hcov ▸ trivial) with h | h
  · obtain ⟨b, m, hb, hm⟩ := key hU₁ h
    exact ⟨b, m, Or.inl hb, hm⟩
  · obtain ⟨b, m, hb, hm⟩ := key hU₂ h
    exact ⟨b, m, Or.inr hb, hm⟩

variable {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    [AlgebraicGeometry.IsIntegral X.left]

/-- **Maps from the curve to `pt/𝔾ₘ` with the same values pull classes back alike.** -/
theorem pointClassPullback_eq_of_values
    {F F₀ : (schemePrestack X).toBasedCategory ⥤ᵇ
      (classifyingGm (CommRingCat.of k)).toBasedCategory}
    (hiso : ∀ z, ∃ θ : F.obj z ⟶ F₀.obj z, (classifyingGm (CommRingCat.of k)).p.map θ =
      eqToHom ((F.w_obj z).trans (F₀.w_obj z).symm))
    {U₁ U₂ : X.left.Opens} [Nonempty U₁] [Nonempty U₂] [Nonempty ↑(U₁ ⊓ U₂)]
    (hU₁ : IsAffineOpen U₁) (hU₂ : IsAffineOpen U₂) (hW : IsAffineOpen (U₁ ⊓ U₂))
    (hcov : U₁ ⊔ U₂ = ⊤)
    {α₁ : (trivialPointGm _).obj (CurveClasses.chartPoint hU₁).1 ⟶
       F.obj (CurveClasses.chartPoint hU₁)}
    {α₂ : (trivialPointGm _).obj (CurveClasses.chartPoint hU₂).1 ⟶
       F.obj (CurveClasses.chartPoint hU₂)}
    (hα₁ : IsTrivialisation α₁) (hα₂ : IsTrivialisation α₂)
    (hτ : letI := functionFieldAlgebra X.hom
      ∃ τ : X.left.functionField, τ ≠ 0 ∧ τ ∈ (germAlgHom U₁).range ∧
        τ⁻¹ ∈ (germAlgHom U₂).range ∧
        (∀ x ∈ (germAlgHom U₁).range, ∃ n : ℕ, x * τ⁻¹ ^ n ∈ (germAlgHom U₂).range) ∧
        (∀ x ∈ (germAlgHom U₂).range, ∃ n : ℕ, x * τ ^ n ∈ (germAlgHom U₁).range) ∧
        ∀ x ∈ (germAlgHom (U₁ ⊓ U₂)).range, ∃ n : ℕ, x * τ ^ n ∈ (germAlgHom U₁).range)
    (e : unitSheaf (ClassicalPrestack.deRham (k := k) (classifyingGm (CommRingCat.of k))) ⟶
      (hoPullback (toPoint (ClassicalPrestack.deRham (k := k)
        (classifyingGm (CommRingCat.of k))))).obj
        L) :
    pointClassPullback (ClassicalPrestack.deRhamMap (k := k) F) e =
      pointClassPullback (ClassicalPrestack.deRhamMap (k := k) F₀) e := by
  let _ := functionFieldAlgebra X.hom
  obtain ⟨τ, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hτ
  obtain ⟨η, hη, hnat⟩ := CurveClasses.exists_natural_of_values (F := F) (F₀ := F₀) hiso hU₁ hU₂ hW
    hα₁ hα₂ h₁ h₂ h₃ h₄ h₅ h₆
  exact pointClassPullback_eq_of_two_reached (X := schemePrestack X)
    (Y := classifyingGm (CommRingCat.of k)) (CurveClasses.chartPoint hU₁)
    (CurveClasses.chartPoint hU₂)
    (fun q _ p => exists_smooth_reach_charts hU₁ hU₂ hcov q p) (F := F) (G := F₀)
    η hη hnat e

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
