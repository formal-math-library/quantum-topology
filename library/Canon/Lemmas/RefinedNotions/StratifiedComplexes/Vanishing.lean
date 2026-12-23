import Canon.Lemmas.RefinedNotions.StratifiedComplexes.Complexes
import Canon.Lemmas.RefinedNotions.StratifiedComplexes.InverseImage
import Mathlib.CategoryTheory.Triangulated.TStructure.Induced

/-!
# Complexes without constituents

A sheaf whose inverse images on all strata vanish is zero, because the geometric points of the
strata are enough points. So `D_{T,L}` has only the zero complexes if `L` is empty.

## Main results

* `RefinedNotions.StratifiedComplexes.isZero_of_isZero_pull`
* `RefinedNotions.StratifiedComplexes.stratifiedConstructibleComplexes_iff_isZero`
* `RefinedNotions.StratifiedComplexes.isEtaleConstructible_of_isConstructible`: every
  `(T, L)`-constructible sheaf is constructible.
-/

universe w u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme ComplementaryLemmas

set_option backward.isDefEq.respectTransparency.types false

namespace RefinedNotions.StratifiedComplexes

/-- The stalks at isomorphic points of a site vanish together. -/
theorem isZero_sheafFiber_of_iso {C : Type*} [Category C] {J : GrothendieckTopology C}
    {A : Type*} [Category A] [HasColimitsOfSize.{u, u} A] [HasZeroMorphisms A]
    {Φ Φ' : GrothendieckTopology.Point.{u} J} (e : Φ.fiber ≅ Φ'.fiber) {F : Sheaf J A}
    (h : IsZero (Φ'.sheafFiber.obj F)) : IsZero (Φ.sheafFiber.obj F) := by
  let f : Φ ⟶ Φ' := ⟨e.inv⟩
  let g : Φ' ⟶ Φ := ⟨e.hom⟩
  have hfg : f ≫ g = 𝟙 Φ := GrothendieckTopology.Point.hom_ext e.hom_inv_id
  have h₁ := GrothendieckTopology.Point.Hom.sheafFiber_comp (A := A) f g
  rw [hfg, GrothendieckTopology.Point.Hom.sheafFiber_id] at h₁
  refine (IsZero.iff_id_eq_zero _).2 ((congrArg (fun η => η.app F) h₁).trans ?_)
  exact (h.eq_of_tgt (g.sheafFiber.app F) 0 =≫ f.sheafFiber.app F).trans zero_comp

variable {R : Type u} [CommRing R] {X : Scheme.{u}}

/-- A sheaf whose inverse images on all strata vanish is zero. -/
theorem isZero_of_isZero_pull (S : EtaleStratification X)
    {F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)}
    (h : ∀ t, IsZero ((pull R (S.incl t)).obj F)) : IsZero F := by
  let p (i : Σ t, S.stratum t) : Spec (.of (SeparableClosure ((S.stratum i.1).residueField i.2))) ⟶
      S.stratum i.1 :=
    (SpecToEquivOfField _ _).2
      ⟨i.2, CommRingCat.ofHom (algebraMap ((S.stratum i.1).residueField i.2) _)⟩
  have hp (i) : p i default = i.2 := by simp [p, SpecToEquivOfField]
  have hP := isConservative_pointSmallEtale (fun i => p i ≫ S.incl i.1) (by
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨t, z, rfl⟩ := Set.mem_iUnion.1 (S.iUnion_eq.ge (Set.mem_univ x))
    exact Set.mem_iUnion.2 ⟨⟨t, z⟩, default, congrArg (S.incl t) (hp ⟨t, z⟩)⟩)
  refine (IsZero.iff_id_eq_zero F).2 ((hP.jointlyFaithful (ModuleCat.{u} R)).map_injective ?_)
  rintro ⟨_, ⟨i⟩⟩
  have := initiallySmall_elements_fiber (S.incl i.1) (p i)
  refine IsZero.eq_of_src (isZero_sheafFiber_of_iso (fiberPointSmallEtaleIso (S.incl i.1) (p i))
    (Φ' := (pointSmallEtale (p i)).comap (S.incl i.1).etaleBaseChange
      (coverPreserving_etaleBaseChange _)) (IsZero.of_iso ?_
      (((pointSmallEtale (p i)).sheafFiberComapIso _ (coverPreserving_etaleBaseChange (S.incl i.1))
        (ModuleCat.{u} R)).app F))) _ _
  exact (pointSmallEtale (p i)).sheafFiber.map_isZero (h i.1)

variable {S : Scheme.{u}} {s : X ⟶ S} {T : EtaleConstructibilityPair R s}

/-- Every `(T, L)`-constructible sheaf is constructible. -/
theorem isEtaleConstructible_of_isConstructible
    {F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)} (h : T.IsConstructible F) :
    IsEtaleConstructible F :=
  ⟨T.toEtaleStratification, fun t => let ⟨G, η, hη, hG, _⟩ := h t; ⟨G, η, hη, hG⟩⟩

variable [∀ t, IsEmpty (T.L t)]

/-- If `L` is empty, only the zero sheaf is `(T, L)`-constructible. -/
theorem isConstructible_iff_isZero {F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)} :
    T.IsConstructible F ↔ IsZero F := by
  refine ⟨fun h => isZero_of_isZero_pull T.toEtaleStratification fun t => ?_,
    isConstructible_of_isZero T⟩
  have h' := ((isConstructible_iff R).1 h t).2
  generalize (pull R (T.incl t)).obj F = G at h'
  cases h' with
  | zero h => exact h
  | extension _ _ _ h => exact isEmptyElim h.choose

/-- If `L` is empty, `D_{T,L}` has only the zero complexes. -/
theorem stratifiedConstructibleComplexes_iff_isZero
    [HasDerivedCategory.{w} (Sheaf X.smallEtaleTopology (ModuleCat.{u} R))]
    {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} R))} :
    stratifiedConstructibleComplexes T K ↔ IsZero K := by
  refine ⟨fun h => ?_, fun h => ⟨ObjectProperty.prop_of_isZero _ h, fun i =>
    isConstructible_of_isZero T ((DerivedCategory.homologyFunctor _ i).map_isZero h)⟩⟩
  have : IsIso (0 : K ⟶ K) := (DerivedCategory.isIso_iff _ _).2 fun i =>
    (isConstructible_iff_isZero.1 (h.2 i)).isIso (isConstructible_iff_isZero.1 (h.2 i)) _
  exact (IsZero.iff_id_eq_zero K).2 (by rw [← IsIso.hom_inv_id (0 : K ⟶ K), zero_comp])

end RefinedNotions.StratifiedComplexes
