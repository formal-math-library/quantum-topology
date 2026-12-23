/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.ChernCentral
import Canon.Lemmas.LanglandsSatake.Fibre.FundamentalFamily
import Canon.Lemmas.LanglandsSatake.Fibre.GenericGysin

/-!
# Families with the degrees of a fibre

A closed immersion `g : Y ⟶ X` may have different codimensions on different parts. A family `Γ` of
classes from `O_X` to `g_* O_Y` has the degrees of a fibre when its component at the part of `Y` of
dimension `m` has degree `-m`, as fundamental families have. Two such families, the second one onto,
differ by an endomorphism of `O_Y`; so every such family that is onto is fundamental.

## Main definitions

* `SatakeTheory.HasFibreDegrees`

## Main results

* `SatakeTheory.exists_eq_gradedPost`
* `SatakeTheory.bijective_gradedComp_of_hasFibreDegrees`
* `SatakeTheory.exists_eq_zero_of_hasFibreDegrees`
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace DerivedGeometry
  ClassicalLanglands LanglandsSatake

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {Y X : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] [QuasiCompact Y.hom] [Smooth X.hom]
  [QuasiCompact X.hom] (g : Y ⟶ X) [PreservesFiniteLimits (pushforwardDModule g)]
  [PreservesFiniteColimits (pushforwardDModule g)]

/-- The component of `Γ` at the part of dimension `m` has degree `-m`. -/
def HasFibreDegrees (Γ : ∀ c, Ext (structureModule X)
    ((pushforwardDModule g).obj (structureModule Y)) c) : Prop :=
  ∀ m : ℕ, gradedPost Γ ((pushforwardDModule g).map (dimensionProjection Y m)) ∈
    degreeClasses (-(m : ℤ)) (structureModule X) ((pushforwardDModule g).obj (structureModule Y))

variable {g} {Γ Γ' : ∀ c, Ext (structureModule X)
  ((pushforwardDModule g).obj (structureModule Y)) c}

omit [IsAlgClosed k] [QuasiCompact X.hom] in
/-- A family with the degrees of a fibre is any such family that is onto, followed by a map. -/
theorem exists_eq_gradedPost (hΓ : HasFibreDegrees g Γ) (hΓ' : HasFibreDegrees g Γ')
    (h : ∀ x : ∀ c, Ext (structureModule X) ((pushforwardDModule g).obj (structureModule Y)) c,
      ∃ w, gradedComp Γ (gradedMap (pushforwardDModule g) w) = x) :
    ∃ a : structureModule Y ⟶ structureModule Y,
      Γ' = gradedPost Γ ((pushforwardDModule g).map a) := by
  have : CompactSpace Y.left := (quasiCompact_iff_compactSpace Y.hom).1 inferInstance
  obtain ⟨s, hs⟩ := exists_sum_clopenProjection_dimensionLocus (structureModule Y)
  have key : ∀ m : ℕ, ∃ a : structureModule Y ⟶ structureModule Y,
      gradedPost Γ' ((pushforwardDModule g).map (dimensionProjection Y m)) =
        gradedPost Γ ((pushforwardDModule g).map a) := fun m => by
    obtain ⟨w, hw⟩ := h (gradedPost Γ' ((pushforwardDModule g).map (dimensionProjection Y m)))
    obtain ⟨a, -, ha⟩ := exists_eq_gradedPost_map_of_mem_degreeClasses (pushforwardDModule g)
      (isClosed_dimensionLocus' Y m) (by rw [clopenProjection_app_structureModule]; exact hΓ m)
      (hΓ' m) (by
        rw [clopenProjection_app_structureModule, gradedPost_gradedPost, ← Functor.map_comp,
          dimensionProjection_comp, if_pos rfl]) hw
    exact ⟨a, ha⟩
  choose a ha using key
  have hsum : ∀ (Γ : ∀ c, Ext (structureModule X)
      ((pushforwardDModule g).obj (structureModule Y)) c) (f : ℕ → (structureModule Y ⟶ _)),
      gradedPost Γ ((pushforwardDModule g).map (∑ m ∈ s, f m)) =
        ∑ m ∈ s, gradedPost Γ ((pushforwardDModule g).map (f m)) := fun Γ f =>
    map_sum (AddMonoidHom.mk' (fun b : structureModule Y ⟶ structureModule Y =>
      gradedPost Γ ((pushforwardDModule g).map b)) fun b b' => funext fun n => by
        simp [gradedPost, Functor.map_add, Ext.mk₀_add, Ext.comp_add]) _ _
  refine ⟨∑ m ∈ s, a m, ?_⟩
  rw [hsum]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun m _ => ha m)
  rw [← hsum]
  refine (gradedPost_id Γ').symm.trans (congrArg (gradedPost Γ') ?_)
  rw [← CategoryTheory.Functor.map_id, ← hs]
  exact congrArg _ (Finset.sum_congr rfl fun m _ => clopenProjection_app_structureModule m)

/-- **A family with the degrees of a fibre that is onto is fundamental.** -/
theorem bijective_gradedComp_of_hasFibreDegrees [IsClosedImmersion g.left]
    (hΓ : HasFibreDegrees g Γ)
    (h : ∀ x : ∀ c, Ext (structureModule X) ((pushforwardDModule g).obj (structureModule Y)) c,
      ∃ w, gradedComp Γ (gradedMap (pushforwardDModule g) w) = x)
    (M : SheafOfModules.{u} (differentialOperatorSheaf Y)) : Function.Bijective
      fun x : ∀ l, Ext (structureModule Y) M l =>
        gradedComp Γ (gradedMap (pushforwardDModule g) x) := by
  obtain ⟨Γ₀, hb, hd⟩ := exists_fundamentalFamily g
  obtain ⟨φ, hφ⟩ := exists_eq_gradedPost hd hΓ (hb _).2
  obtain ⟨ψ, hψ⟩ := exists_eq_gradedPost hΓ hd h
  have h1 : φ ≫ ψ = 𝟙 _ := by
    have h3 : gradedComp Γ₀ (gradedMap (pushforwardDModule g) (gradedOf (φ ≫ ψ))) =
        gradedComp Γ₀ (gradedMap (pushforwardDModule g) (gradedOf (𝟙 _))) := by
      rw [gradedMap_gradedOf, gradedMap_gradedOf, gradedComp_gradedOf, gradedComp_gradedOf,
        Functor.map_comp, ← gradedPost_gradedPost, ← hφ, ← hψ, CategoryTheory.Functor.map_id,
        gradedPost_id]
    exact (Ext.mk₀_bijective _ _).1 (congrFun ((hb _).1 h3) 0)
  have h2 : ψ ≫ φ = 𝟙 _ := by
    obtain ⟨θ, rfl⟩ := exists_natTrans_app_structureModule φ
    exact (θ.naturality ψ).trans h1
  have hpre : Function.Bijective fun x : ∀ l, Ext (structureModule Y) M l => gradedPre φ x :=
    ⟨fun x y h => by
      have h3 := congrArg (gradedPre ψ) h
      simpa only [gradedPre_gradedPre, h2, gradedPre_id] using h3, fun y => ⟨gradedPre ψ y, by
        simp only [gradedPre_gradedPre, h1, gradedPre_id]⟩⟩
  convert (hb M).comp hpre using 2 with x
  rw [hφ, gradedPost_gradedComp, Function.comp_apply, gradedMap_gradedPre]

omit [IsAlgClosed k] [PreservesFiniteLimits (pushforwardDModule g)]
  [PreservesFiniteColimits (pushforwardDModule g)] in
/-- A family with the degrees of a fibre lives in finitely many degrees. -/
theorem exists_eq_zero_of_hasFibreDegrees (hΓ : HasFibreDegrees g Γ) :
    ∃ s : Finset ℕ, ∀ c ∉ s, Γ c = 0 := by
  obtain ⟨s, hs⟩ := exists_dimensionLocus_le X
  obtain ⟨t, ht⟩ := exists_dimensionLocus_le Y
  refine ⟨Finset.range (s.sup id + 1), fun c hc => ?_⟩
  have h0 : ∀ m : ℕ, (gradedPost Γ ((pushforwardDModule g).map (dimensionProjection Y m))) c = 0 :=
    fun m => by
    rw [← mem_degreeClasses_iff.1 (hΓ m), degreeProjection_apply, clopenProjection_congr
      (W' := ⊥) (eq_bot_iff.2 fun x hx => ?_) _ (by rw [Opens.coe_bot]; exact isClosed_empty),
      clopenProjection_bot]
    · exact (congrArg (fun z => Ext.comp _ z (add_zero c)) (Ext.mk₀_zero _ _)).trans
        (Ext.comp_zero _ _ _ _ _)
    · obtain ⟨n, hn⟩ := exists_mem_dimensionLocus (X := X) x
      have h1 := (mem_degreeLocus_iff hn).1 hx
      have h2 : n ∈ s := by
        by_contra h
        rw [hs n h] at hn
        exact hn
      have h3 := Finset.le_sup (f := id) h2
      simp only [Finset.mem_range, id] at hc h3
      omega
  rw [← sum_comp_mk₀_eq t (fun m => (pushforwardDModule g).map (dimensionProjection Y m))
    (by rw [← Functor.map_sum, sum_dimensionProjection Y ht, CategoryTheory.Functor.map_id]) (Γ c)]
  exact Finset.sum_eq_zero fun m _ => h0 m

end SatakeTheory

end
