import Canon.Lemmas.Supplements.WebsterWilliamson.FlatComplexes
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactAdjunction

/-!
# Left adjoints of exact functors on flat complexes

Let `G` be an exact functor with a left adjoint `L`, such as the restriction of scalars to a ring
from its quotient. Let `Φ` be a class of objects, such as the flat modules, such that every object
is a quotient of one in `Φ` and the images of injective objects under `G` have no higher extensions
of the objects in `Φ`. Then the map from a bounded complex `P` of objects in `Φ` to `G (L P)` is
universal among the maps from `P` to values of `G` on the derived category, so that `L P` is the
value of the derived functor of `L`.

## Main definition

* `Supplements.derivedUnit adj P`: the map from `P` to `G (L P)` in the derived category.

## Main results

* `Supplements.exists_Q_map_eq_of_extAcyclic`: maps in the derived category.
* `Supplements.bijective_derivedUnit_comp_map`: the universal property.
-/

open CategoryTheory Limits Abelian DerivedCategory FurtherNotions.WebsterWilliamson
open CochainComplex (isKInjective_of_injective isStrictlyGE_mappingCone mappingCone)

universe w

noncomputable section

namespace Supplements

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B]

section Unit

variable {L : A ⥤ B} {G : B ⥤ A} [L.Additive] [G.Additive] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G] (adj : L ⊣ G) {P : CochainComplex A ℤ}

variable (P) in
/-- The map from a complex `P` to `G (L P)` in the derived category. -/
def derivedUnit :
    Q.obj P ⟶ G.mapDerivedCategory.obj (Q.obj ((L.mapHomologicalComplex (.up ℤ)).obj P)) :=
  Q.map (adj.mapComplexes.unit.app P) ≫ G.mapDerivedCategoryFactors.inv.app _

theorem derivedUnit_comp_map {I : CochainComplex B ℤ}
    (f : (L.mapHomologicalComplex _).obj P ⟶ I) :
    derivedUnit adj P ≫ G.mapDerivedCategory.map (Q.map f) =
      Q.map (adj.mapComplexes.homEquiv _ _ f) ≫ G.mapDerivedCategoryFactors.inv.app I := by
  have := G.mapDerivedCategoryFactors.inv.naturality f
  dsimp at this
  rw [derivedUnit, Category.assoc, ← this, Adjunction.homEquiv_unit, Functor.map_comp,
    Category.assoc]

end Unit

variable [HasExt.{w} A] [EnoughInjectives A] {Φ : ObjectProperty A}
  (hΦ : ∀ X, ∃ (V : A) (p : V ⟶ X), Epi p ∧ Φ V)

include hΦ

omit [HasDerivedCategory B] [Abelian B] in
/-- Let `P` be a bounded complex of objects in `Φ`, and let `Y` be a bounded below complex of
objects without higher extensions of the objects in `Φ`. Every map from `P` to `Y` in the derived
category is given by a map of complexes. -/
theorem exists_Q_map_eq_of_extAcyclic {P Y : CochainComplex A ℤ} (a b c : ℤ) [P.IsStrictlyGE a]
    [P.IsStrictlyLE b] [Y.IsStrictlyGE c] (hP : ∀ i, Φ (P.X i)) (hY : ∀ i, extAcyclic Φ (Y.X i))
    (f : Q.obj P ⟶ Q.obj Y) : ∃ g : P ⟶ Y, Q.map g = f := by
  obtain ⟨J, j, hj, hJ, hJc⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective (K := Y) c
  have := isKInjective_of_injective J c
  obtain ⟨φ, hφ⟩ := Q_map_surjective_of_isKInjective P J (f ≫ Q.map j)
  dsimp only at hφ
  have h : (𝟭 A).IsAcyclicClass (extAcyclic Φ) := isAcyclicClass_extAcyclic fun X Y f hf ↦ by
    obtain ⟨V, p, hp, hV⟩ := hΦ Y
    obtain ⟨b, hb⟩ := hf V hV p
    exact epi_of_epi_fac hb
  have := isStrictlyGE_mappingCone j c c (c - 1)
  obtain ⟨s⟩ := nonempty_homotopy_of_Q_map_eq_zero hΦ a b (c - 1) (f := φ ≫ mappingCone.inr j) hP
    (fun i ↦ h.of_iso (HomologicalComplex.homotopyCofiber.XIsoBiprod j i (i + 1) rfl).symm
      (h.biprod (hY _) (h.of_injective _))) (by
        rw [Functor.map_comp, hφ, Category.assoc]
        exact (congrArg (f ≫ ·) (Pretriangulated.comp_distTriang_mor_zero₁₂ _
          (mappingCone_triangle_distinguished j))).trans comp_zero)
  let q := HomotopyCategory.quotient A (.up ℤ)
  obtain ⟨g, hg⟩ := Pretriangulated.Triangle.coyoneda_exact₂ _
    (HomotopyCategory.mappingCone_triangleh_distinguished j) (q.map φ)
      ((q.map_comp _ _).symm.trans ((HomotopyCategory.quotient_map_eq_zero_iff _).2 ⟨s⟩))
  obtain ⟨g, rfl⟩ := q.map_surjective (Y := Y) g
  refine ⟨g, (cancel_mono (Q.map j)).1 ?_⟩
  rw [← hφ, ← Functor.map_comp]
  exact (Q_map_eq_of_homotopy _
    (HomotopyCategory.homotopyOfEq _ _ (hg.trans (q.map_comp g j).symm))).symm

variable {L : A ⥤ B} {G : B ⥤ A} [L.Additive] [G.Additive] (adj : L ⊣ G)
  (hG : ∀ (J : B) [Injective J], extAcyclic Φ (G.obj J)) {P : CochainComplex A ℤ} {a b : ℤ}
  (ha : P.IsStrictlyGE a) (hb : P.IsStrictlyLE b) (hP : ∀ i, Φ (P.X i))

include hG ha hb hP

/-- A map from `L P` to a complex of injective objects is zero in the derived category, if the
corresponding map from `P` is. -/
theorem Q_map_eq_zero_of_homEquiv {I : CochainComplex B ℤ} (c : ℤ) [I.IsStrictlyGE c]
    [∀ i, Injective (I.X i)] {f : (L.mapHomologicalComplex _).obj P ⟶ I}
    (hf : Q.map (adj.mapComplexes.homEquiv _ _ f) = 0) : Q.map f = 0 := by
  obtain ⟨h⟩ := nonempty_homotopy_of_Q_map_eq_zero hΦ a b c
    (Y := (G.mapHomologicalComplex _).obj I) hP (fun j ↦ hG (I.X j)) hf
  rw [← (adj.mapComplexes.homEquiv _ _).symm_apply_apply f, Adjunction.homEquiv_counit,
    Functor.map_comp, Q_map_eq_of_homotopy _ (L.mapHomotopy h), Functor.map_zero,
    Functor.map_zero, zero_comp]

/-- The map from a bounded complex `P` of objects in `Φ` to `G (L P)` is universal. -/
theorem bijective_derivedUnit_comp_map [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [EnoughInjectives B] {K : DerivedCategory B} (hK : TStructure.t.plus K) : Function.Bijective
      fun f : Q.obj ((L.mapHomologicalComplex _).obj P) ⟶ K ↦
        derivedUnit adj P ≫ G.mapDerivedCategory.map f := by
  obtain ⟨c, hc⟩ := hK
  obtain ⟨K, _, ⟨e⟩⟩ := K.exists_iso_Q_obj_of_isGE c
  obtain ⟨I, i, hi, hI, hIc⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective (K := K) c
  have := isKInjective_of_injective I c
  let e' := e ≪≫ asIso (Q.map i)
  suffices h : Function.Bijective fun f : Q.obj ((L.mapHomologicalComplex _).obj P) ⟶ Q.obj I ↦
      derivedUnit adj P ≫ G.mapDerivedCategory.map f by
    rw [← Function.Bijective.of_comp_iff' (G.mapDerivedCategory.mapIso e').homToEquiv.bijective]
    convert h.comp e'.homToEquiv.bijective using 1
    ext f
    simp
  refine ⟨fun f g hfg ↦ ?_, fun g ↦ ?_⟩
  · obtain ⟨f, rfl⟩ := Q_map_surjective_of_isKInjective _ _ f
    obtain ⟨g, rfl⟩ := Q_map_surjective_of_isKInjective _ _ g
    refine sub_eq_zero.1 ((Functor.map_sub _).symm.trans
      (Q_map_eq_zero_of_homEquiv hΦ adj hG ha hb hP c ?_))
    rw [← cancel_mono (G.mapDerivedCategoryFactors.inv.app I), ← derivedUnit_comp_map]
    simpa [sub_eq_zero] using hfg
  · obtain ⟨f, hf⟩ := exists_Q_map_eq_of_extAcyclic hΦ a b c
      (Y := (G.mapHomologicalComplex _).obj I) hP (fun i ↦ hG (I.X i))
        (g ≫ G.mapDerivedCategoryFactors.hom.app I)
    refine ⟨Q.map ((adj.mapComplexes.homEquiv _ _).symm f), ?_⟩
    dsimp only
    rw [derivedUnit_comp_map, Equiv.apply_symm_apply, hf]
    simp

end Supplements
