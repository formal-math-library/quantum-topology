import Canon.Lemmas.LanglandsSatake.DerivedCategory.ExactBifunctor
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.Derived
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.Plus

/-!
# Transformations of exact functors between local complexes

Let `L` be an exact functor with a derived right adjoint, for example the restriction to an open
subspace. A complex is called local here, if the unit of the derived adjunction is an isomorphism on
it. A map between local complexes is an isomorphism, if `L` takes it to an isomorphism. This shows
that a transformation of exact functors is an isomorphism on the derived direct image of an object,
if it is one on the object.

## Main results

* `WeightDuality.isIso_app_homology_of_isIso_unit`: the comparison.
* `WeightDuality.exists_isIso_map_localisation`: a complex has a map to its localisation.
-/

open CategoryTheory Limits DerivedCategory StatementNotions.WebsterWilliamson

noncomputable section

namespace WeightDuality

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] {F G : A ⥤ B} [F.Additive] [G.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- An exact functor takes a map of complexes to an isomorphism if and only if it does so with the
maps of its cohomology. -/
theorem isIso_mapDerivedPlus_map_iff {M N : Plus A} {f : M ⟶ N} : IsIso (F.mapDerivedPlus.map f) ↔
    ∀ n, IsIso (F.map ((Plus.homologyFunctor A n).map f)) :=
  (Plus.isIso_iff _).trans (forall_congr' fun n ↦
    NatIso.isIso_map_iff (F.mapDerivedPlusHomologyIso n) f)

/-- A transformation of exact functors is an isomorphism on a complex if and only if it is one on
its cohomology objects. -/
theorem isIso_mapDerivedPlus_app_iff (α : F ⟶ G) {N : Plus A} :
    IsIso ((NatTrans.mapDerivedPlus α).app N) ↔
      ∀ n, IsIso (α.app ((Plus.homologyFunctor A n).obj N)) := by
  let E : ComposableArrows (A ⥤ B) 1 := ComposableArrows.mk₁ α
  have : ∀ c, (E.obj c).Additive := fun c ↦ by
    fin_cases c
    · exact inferInstanceAs F.Additive
    · exact inferInstanceAs G.Additive
  have : ∀ c, PreservesFiniteLimits (E.obj c) := fun c ↦ by
    fin_cases c
    · exact inferInstanceAs (PreservesFiniteLimits F)
    · exact inferInstanceAs (PreservesFiniteLimits G)
  have : ∀ c, PreservesFiniteColimits (E.obj c) := fun c ↦ by
    fin_cases c
    · exact inferInstanceAs (PreservesFiniteColimits F)
    · exact inferInstanceAs (PreservesFiniteColimits G)
  refine (Plus.isIso_iff _).trans (forall_congr' fun n ↦ ?_)
  let a := (homologyFunctor B n).map ((NatTrans.mapDerived α).app N.obj)
  let u := (G.mapDerivedHomologyIso n).app N.obj
  let v := (F.mapDerivedHomologyIso n).app N.obj
  have h : a ≫ u.hom = v.hom ≫ α.app ((homologyFunctor A n).obj N.obj) :=
    LanglandsSatake.mapDerivedHomologyIso_hom_naturality E
      (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) n N.obj
  have e : (Plus.homologyFunctor B n).map ((NatTrans.mapDerivedPlus α).app N) = a :=
    congrArg (homologyFunctor B n).map (NatTrans.ι_map_mapDerivedPlus_app α N)
  rw [e]
  exact (isIso_comp_right_iff a u.hom).symm.trans (h ▸ isIso_comp_left_iff v.hom _)

omit [F.Additive] [G.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G] [HasDerivedCategory B] in
/-- A transformation that is an isomorphism on an object is one on the cohomology of the complex in
degree zero that belongs to it. -/
theorem isIso_app_homology_single [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (α : F ⟶ G)
    {X : A} (h : IsIso (α.app X)) (n : ℤ) :
    IsIso (α.app ((Plus.homologyFunctor A n).obj ((Plus.singleFunctor A 0).obj X))) := by
  have key {Z : A} (hZ : IsZero Z) : IsIso (α.app Z) :=
    ⟨0, (F.map_isZero hZ).eq_of_src _ _, (G.map_isZero hZ).eq_of_src _ _⟩
  obtain hn | rfl | hn := lt_trichotomy n 0
  · exact key (Plus.isZero_homology_of_isGE _ 0 n hn)
  · exact (NatTrans.isIso_app_iff_of_iso α ((singleFunctorCompHomologyFunctorIso A 0).app X)).2 h
  · exact key (Plus.isZero_homology_of_isLE _ 0 n hn)

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C] {L : B ⥤ C} [L.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L] {T : Plus C ⥤ Plus B}

/-- The composite of two exact functors takes a map of complexes to an isomorphism, if it does so
with the maps of its cohomology. -/
theorem isIso_map_mapDerivedPlus_map {M N : Plus A} {f : M ⟶ N}
    (h : ∀ n, IsIso (L.map (F.map ((Plus.homologyFunctor A n).map f)))) :
    IsIso (L.mapDerivedPlus.map (F.mapDerivedPlus.map f)) :=
  isIso_mapDerivedPlus_map_iff.2 fun n ↦ (NatIso.isIso_map_iff
    (Functor.isoWhiskerRight (F.mapDerivedPlusHomologyIso n) L) f).2 (h n)

/-- **Comparison of local complexes.** Let `M ⟶ N` be a map of complexes that becomes an isomorphism
after localisation, and `α` a transformation of exact functors `F` and `G`. If `α` is an isomorphism
on the cohomology of `M`, and if `F` and `G` take `N` to local complexes, then `α` is an isomorphism
on the cohomology of `N`. -/
theorem isIso_app_homology_of_isIso_unit (adj : L.mapDerivedPlus ⊣ T) (α : F ⟶ G) {M N : Plus A}
    (f : M ⟶ N) (hM : ∀ n, IsIso (α.app ((Plus.homologyFunctor A n).obj M)))
    (hF : ∀ n, IsIso (L.map (F.map ((Plus.homologyFunctor A n).map f))))
    (hG : ∀ n, IsIso (L.map (G.map ((Plus.homologyFunctor A n).map f))))
    (hF' : IsIso (adj.unit.app (F.mapDerivedPlus.obj N)))
    (hG' : IsIso (adj.unit.app (G.mapDerivedPlus.obj N))) (n : ℤ) :
    IsIso (α.app ((Plus.homologyFunctor A n).obj N)) := by
  let β := NatTrans.mapDerivedPlus α
  have h₁ : IsIso (β.app M) := (isIso_mapDerivedPlus_app_iff α).2 hM
  have h₂ := isIso_map_mapDerivedPlus_map hF
  have h₃ := isIso_map_mapDerivedPlus_map hG
  have h₄ : IsIso (L.mapDerivedPlus.map (F.mapDerivedPlus.map f) ≫
      L.mapDerivedPlus.map (β.app N)) := by
    rw [← Functor.map_comp, β.naturality, Functor.map_comp]
    infer_instance
  have h₅ := IsIso.of_isIso_comp_left (L.mapDerivedPlus.map (F.mapDerivedPlus.map f))
    (L.mapDerivedPlus.map (β.app N))
  have h₆ : IsIso (β.app N ≫ adj.unit.app (G.mapDerivedPlus.obj N)) := by
    rw [← adj.unit_naturality]
    infer_instance
  exact (isIso_mapDerivedPlus_app_iff α).1 (IsIso.of_isIso_comp_right _
    (adj.unit.app (G.mapDerivedPlus.obj N))) n

/-- A complex has a map to its localisation that becomes an isomorphism after localisation. -/
theorem exists_isIso_map_localisation {A B : Type*} [Category* A] [Category* B] [Abelian A]
    [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
    [EnoughInjectives B] {L : A ⥤ B} {R : B ⥤ A} [L.Additive] [R.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L] [R.Full] [R.Faithful]
    [L.PreservesInjectiveObjects] (adj : L ⊣ R) (M : Plus A) :
    ∃ f : M ⟶ (L ⋙ R).rightDerivedFunctorPlus.obj M, IsIso (L.mapDerivedPlus.map f) := by
  have : PreservesFiniteLimits R :=
    have := adj.rightAdjoint_preservesLimits
    inferInstance
  have := comp_preservesFiniteLimits L R
  obtain ⟨e⟩ := nonempty_rightDerived_mapDerivedPlus_iso (T := L) (T' := 𝟭 A) (G := L ⋙ R)
    (G' := R) (Functor.rightUnitor _) fun X _ ↦ L.injective_obj X
  obtain ⟨e'⟩ := nonempty_rightDerived_mapDerivedPlus_iso (T := 𝟭 B) (T' := L) (G := R) (G' := 𝟭 B)
    (asIso adj.counit) fun _ _ ↦ ‹_›
  have : IsIso adj.derivedPlus.counit := adj.derivedPlus.isIso_counit_of_iso (e' ≪≫
    Functor.isoWhiskerRight (Functor.mapDerivedPlusId _) _ ≪≫ Functor.leftUnitor _ ≪≫
      WebsterWilliamson.rightDerivedIdIso B)
  have h := adj.derivedPlus.fullyFaithfulROfIsIsoCounit
  have := h.full
  have := h.faithful
  let i := (Functor.isoWhiskerLeft (L ⋙ R).rightDerivedFunctorPlus
    (Functor.mapDerivedPlusId A) ≪≫ Functor.rightUnitor _).symm ≪≫ e
  exact ⟨adj.derivedPlus.unit.app M ≫ i.inv.app M, by rw [Functor.map_comp]; infer_instance⟩

end WeightDuality
