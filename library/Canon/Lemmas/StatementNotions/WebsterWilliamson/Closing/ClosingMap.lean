import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.Classes
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.LineSumMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.UnitsPart
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.Closing
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenInclusion

/-!
# The part where characters agree

Let a quotient stack have two families of characters. Their quotients are the characters of a sum of
line bundles. The subgroup where the characters agree acts on the part of the sum where all
coordinates are one. This part is the same quotient stack as the part where all coordinates are
invertible. So the classes on it are the classes of the sections that vanish where one coordinate
vanishes.

## Main definitions

* `WebsterWilliamson.QuotientStack.lineSum.unitsPart`: the part where all coordinates are
  invertible.
* `WebsterWilliamson.QuotientStack.Map.IsClosing.toLineSum`: the part where all coordinates are one.

## Main results

* `WebsterWilliamson.QuotientStack.Map.IsClosing.isAffineBundle_toUnitsPart`: the two parts are the
  same quotient stack.
* `WebsterWilliamson.QuotientStack.Map.IsClosing.bijective_mapExtAddHom`: the classes.
* `WebsterWilliamson.QuotientStack.Map.IsClosing.map_comp_toLineSum`: maps respect the parts.
-/

universe w

open CategoryTheory Abelian Limits StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.QuotientStack

section Map

variable {k : Type} [CommRing k] {S U S' U' : QuotientStack k} {N : ℕ}

/-- The part of a sum of line bundles where all coordinates are invertible. -/
def lineSum.unitsPart (θ : Fin N → Character S) : OpenPart (lineSum θ) := by
  refine ⟨fun A _ _ ↦ ⟨{x | ∀ i, IsUnit ((x.2 : Fin N → A) i)}, fun g x hx i ↦ ?_⟩,
    fun A _ _ x ↦ ⟨.span {∏ i, (x.2 : Fin N → A) i}, fun B _ _ f ↦ ?_⟩⟩
  · exact ((θ i).value A g).isUnit.mul (hx i)
  · rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top, map_prod,
      IsUnit.prod_univ_iff]
    exact Iff.rfl

variable {φ : Map U S} {χ χ' : Fin N → Character S} (h : φ.IsClosing χ χ')

include h in
theorem Map.IsClosing.value_onGroup (s : Fin N) {A : Type} [CommRing A] [Algebra k A]
    (g : U.Group A) : (χ s / χ' s).value A (φ.onGroup A g) = 1 :=
  div_eq_one.2 ((h.mem_range_iff A _).1 ⟨g, rfl⟩ s)

/-- The part of a sum of line bundles where all coordinates are one, in the part where they are
invertible. -/
def Map.IsClosing.toUnitsPart :
    Map U (Weil.openSubstack (lineSum.unitsPart fun s ↦ χ s / χ' s)) where
  onGroup := φ.onGroup
  onPoints x := ⟨lineSum.point (fun s ↦ χ s / χ' s) (φ.onPoints x) 1, fun _ ↦ isUnit_one⟩
  onGroup_mapGroup := φ.onGroup_mapGroup
  onPoints_mapPoint f x := Subtype.ext
    (Prod.ext (φ.onPoints_mapPoint f x) (funext fun _ ↦ (map_one f).symm))
  onPoints_smul {A} _ _ g x := Subtype.ext (Prod.ext (φ.onPoints_smul g x) (funext fun s ↦
    ((congrArg (fun u : Aˣ ↦ (u : A) * 1) (h.value_onGroup s g)).trans (mul_one 1)).symm))

/-- The part where all coordinates are one is the part where they are invertible. -/
theorem Map.IsClosing.isAffineBundle_toUnitsPart : h.toUnitsPart.IsAffineBundle Empty := by
  intro A _ _ y
  let y₁ : S.Points A := y.1.1
  let y₂ : Fin N → A := y.1.2
  have hy₂ : ∀ s, IsUnit (y₂ s) := y.2
  obtain ⟨g, hg⟩ := h.exists_value_eq A fun s ↦ (hy₂ s).unit
  have hg' {C : Type} [CommRing C] [Algebra k C] (f : A →ₐ[k] C) (s : Fin N) :
      (((χ s / χ' s).value C (mapGroup f g) : Cˣ) : C) = f (y₂ s) :=
    (congrArg Units.val ((χ s / χ' s).map_value f g)).symm.trans
      (congrArg f (congrArg Units.val (div_eq_of_eq_mul'' (hg s))))
  choose x hx using fun (C : Type) [CommRing C] [Algebra k C] ↦ (h.bijective_onPoints C).2
  have hx' {C : Type} [CommRing C] [Algebra k C] (f : A →ₐ[k] C) :
      mapGroup f g • φ.onPoints (x C ((mapGroup f g)⁻¹ • mapPoint f y₁)) = mapPoint f y₁ := by
    rw [hx, smul_inv_smul]
  refine ⟨_, _, Map.IsUniversal.of_family (φ := h.toUnitsPart) (y := y)
    (x := fun {C} _ _ f _ ↦ x C ((mapGroup f g)⁻¹ • mapPoint f y₁)) (h := fun f _ ↦ mapGroup f g)
    (fun f' f _ ↦ (h.bijective_onPoints _).1 ?_) (fun f' f _ ↦ (mapGroup_comp f' f g).symm)
    (fun f _ ↦ Subtype.ext (Prod.ext (hx' f) (funext fun s ↦ (mul_one _).trans (hg' f s)))) ?_⟩
  · rw [φ.onPoints_mapPoint, hx, hx, mapPoint_smul, map_inv, mapGroup_comp, mapPoint_comp]
  · intro C _ _ f x' (h' : S.Group C) hx''
    have h₁ : h' • φ.onPoints x' = mapPoint f y₁ := congrArg (·.1.1) hx''
    have h₂ (s : Fin N) : (χ s / χ' s).value C h' = (χ s / χ' s).value C (mapGroup f g) :=
      Units.ext (((mul_one _).symm.trans (congrFun (congrArg (·.1.2) hx'') s)).trans (hg' f s).symm)
    obtain ⟨u, hu⟩ := (h.mem_range_iff C ((mapGroup f g)⁻¹ * h')).2 fun s ↦
      div_eq_one.1 ((map_mul ((χ s / χ' s).value C) _ _).trans
        (by rw [map_inv, h₂, inv_mul_cancel]))
    refine ⟨(Empty.elim, u), ⟨(h.bijective_onPoints C).1 ?_, ?_⟩, fun τ hτ ↦ Prod.ext
      (funext fun i ↦ i.elim) (h.injective_onGroup C ?_)⟩
    · rw [φ.onPoints_smul, hx, hu, mul_smul, h₁]
    · exact mul_eq_of_eq_inv_mul hu
    · exact (eq_inv_mul_of_mul_eq hτ.2).trans hu.symm

/-- The part of a sum of line bundles where all coordinates are one. -/
def Map.IsClosing.toLineSum : Map U (lineSum fun s ↦ χ s / χ' s) :=
  (lineSum.unitsPart fun s ↦ χ s / χ' s).inclusion.comp h.toUnitsPart

theorem Map.IsClosing.projection_comp_toLineSum :
    (lineSum.projection fun s ↦ χ s / χ' s).comp h.toLineSum = φ :=
  rfl

theorem Map.IsClosing.pullback_div {ξ ξ' : Fin N → Character S'} {ψ : Map S S'}
    (hχ : ∀ s (A : Type) [CommRing A] [Algebra k A] (g : S.Group A),
      (ξ s).value A (ψ.onGroup A g) = (χ s).value A g)
    (hχ' : ∀ s (A : Type) [CommRing A] [Algebra k A] (g : S.Group A),
      (ξ' s).value A (ψ.onGroup A g) = (χ' s).value A g) (s : Fin N) :
    (ξ s / ξ' s).pullback ψ = χ s / χ' s :=
  Character.ext fun A _ _ g ↦ congrArg₂ (· / ·) (hχ s A g) (hχ' s A g)

/-- Maps respect the parts where characters agree. -/
theorem Map.IsClosing.map_comp_toLineSum {ξ ξ' : Fin N → Character S'} {φ' : Map U' S'}
    (h' : φ'.IsClosing ξ ξ') {ψ : Map S S'} {ω : Map U U'} (hc : φ'.comp ω = ψ.comp φ)
    (hψ : ∀ s, (ξ s / ξ' s).pullback ψ = χ s / χ' s) :
    (lineSum.map ψ hψ).comp h.toLineSum = h'.toLineSum.comp ω := by
  have h₁ : @(φ'.comp ω).onGroup = @(ψ.comp φ).onGroup := by rw [hc]
  have h₂ : @(φ'.comp ω).onPoints = @(ψ.comp φ).onPoints := by rw [hc]
  refine (Map.mk.injEq ..).mpr ⟨h₁.symm, ?_⟩
  funext A _ _ x
  exact Prod.ext congr($(h₂.symm) x) rfl

end Map

section Classes

open Charts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {S T U : QuotientStack k} {b : ℤ} {n : ℕ}

/-- The composite of two maps with bijective inverse images of classes. -/
theorem bijective_mapExtAddHom_comp {φ : Map S T} (hφ : φ.IsSmooth) {θ : Map T U}
    (hθ : θ.IsSmooth) {ψ : Map S U} (hψ : ψ.IsSmooth) (h : θ.comp φ = ψ)
    {X : Sheaf (etaleTopology U F) (ModuleCat.{0} ℤ_[ℓ])}
    (h₁ : Function.Bijective
      ((inverseImage hθ ℤ_[ℓ]).mapExtAddHom X (constantSheaf F ℓ ∅ b) n))
    (h₂ : Function.Bijective ((inverseImage hφ ℤ_[ℓ]).mapExtAddHom
      ((inverseImage hθ ℤ_[ℓ]).obj X) (constantSheaf F ℓ ∅ b) n)) :
    Function.Bijective ((inverseImage hψ ℤ_[ℓ]).mapExtAddHom X (constantSheaf F ℓ ∅ b) n) := by
  let α := Classes.compIso F ℓ @hφ @hθ @hψ h
  have key := funext fun x : Ext X (constantSheaf F ℓ ∅ b) n ↦
    extMap_extMap ℤ_[ℓ] _ α.hom (e := .refl _) (e' := .refl _) (e'' := (α.app X).symm)
      (by simp) (Classes.map_constantIso_compIso @hφ @hθ @hψ h b) x
  have h₃ {S T : QuotientStack k} {φ : Map S T} (hφ : φ.IsSmooth)
      {X : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])} {X'}
      (e : (inverseImage hφ ℤ_[ℓ]).obj X ≅ X') :
      Function.Bijective (extMap ℤ_[ℓ] _ e (constantIso F hφ ℓ b) n) ↔ Function.Bijective
        ((inverseImage hφ ℤ_[ℓ]).mapExtAddHom X (constantSheaf F ℓ ∅ b) n) :=
    and_congr (injective_extMap_iff _ _) (surjective_extMap_iff _ _)
  refine (h₃ hψ (α.app X).symm).1 ?_
  rw [← key]
  exact ((h₃ hφ (.refl _)).2 h₂).comp ((h₃ hθ (.refl _)).2 h₁)

attribute [local instance] Abelian.hasFiniteBiproducts

variable {N : ℕ} {φ : Map U S} {χ χ' : Fin N → Character S} (h : φ.IsClosing χ χ')
  (hj : h.toLineSum.IsSmooth) (X : Sheaf (etaleTopology (lineSum fun s ↦ χ s / χ' s) F)
    (ModuleCat.{0} ℤ_[ℓ]))

omit [Fintype k] in
theorem lineSum.mem_range_inclusion_iff (θ : Fin N → Character S) (A : Type) [CommRing A]
    [Algebra k A] (x : (lineSum θ).Points A) :
    x ∈ Set.range (unitsPart θ).inclusion.onPoints ↔ ∀ i, IsUnit ((coordinate θ i).value x) :=
  ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun h ↦ ⟨⟨x, h⟩, rfl⟩⟩

omit [Fintype k] in
include h in
theorem Map.IsClosing.isSmooth_toLineSum : h.toLineSum.IsSmooth :=
  Map.IsSmooth.comp (OpenPart.isSmooth_inclusion _) h.isAffineBundle_toUnitsPart.isSmooth

omit [Fintype k] in
include h in
theorem Map.IsClosing.isSmooth : φ.IsSmooth :=
  Map.IsSmooth.comp (lineSum.isAffineBundle_projection fun s ↦ χ s / χ' s).isSmooth
    h.isSmooth_toLineSum

omit [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))] in
/-- The sections that vanish where one coordinate vanishes are all sections where all coordinates
are one. -/
theorem Map.IsClosing.isIso_inverseImage_cyclesVertex : IsIso ((inverseImage hj ℤ_[ℓ]).map
    (cyclesVertex ((zeroParts F ℤ_[ℓ] (lineSum.coordinate fun s ↦ χ s / χ' s)).flip.obj X))) := by
  have hO : (lineSum.unitsPart fun s ↦ χ s / χ' s).inclusion.IsSmooth :=
    OpenPart.isSmooth_inclusion _
  have hu : h.toUnitsPart.IsSmooth := h.isAffineBundle_toUnitsPart.isSmooth
  refine (NatIso.isIso_map_iff (Classes.compIso F ℓ @hu @hO @hj rfl) _).1 ?_
  have := QuotientStack.isIso_inverseImage_cyclesVertex (X := X) hO
    (lineSum.mem_range_inclusion_iff fun s ↦ χ s / χ' s)
  exact (inverseImage (F := F) hu ℤ_[ℓ]).map_isIso _

variable [IsAlgClosed F]

/-- The classes on the part where all coordinates are one are the classes of the sections that
vanish where one coordinate vanishes. -/
theorem Map.IsClosing.bijective_mapExtAddHom : Function.Bijective
    ((inverseImage hj ℤ_[ℓ]).mapExtAddHom (cubeCycles
      ((zeroParts F ℤ_[ℓ] (lineSum.coordinate fun s ↦ χ s / χ' s)).flip.obj X))
        (constantSheaf F ℓ ∅ b) n) := by
  have hO : (lineSum.unitsPart fun s ↦ χ s / χ' s).inclusion.IsSmooth :=
    OpenPart.isSmooth_inclusion _
  have hu : h.toUnitsPart.IsSmooth := h.isAffineBundle_toUnitsPart.isSmooth
  refine bijective_mapExtAddHom_comp @hu @hO @hj rfl ?_
    (bijective_mapExtAddHom_constantSheaf h.isAffineBundle_toUnitsPart _ ∅ b n)
  exact bijective_mapExtAddHom_of_isSupportedOn hO (fun _ _ _ ↦ Function.bijective_id)
    (fun _ _ _ ↦ Subtype.val_injective)
      (isSupportedOn_cubeCycles (lineSum.mem_range_inclusion_iff fun s ↦ χ s / χ' s)) _ n

end Classes

end WebsterWilliamson.QuotientStack
