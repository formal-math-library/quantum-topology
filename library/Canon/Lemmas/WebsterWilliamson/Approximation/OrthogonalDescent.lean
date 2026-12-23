import Canon.Lemmas.Algebra.Homology.DerivedCategory.Effaceable
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedSingle
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedVanishing
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Truncation
import Canon.Lemmas.WebsterWilliamson.Approximation.AcyclicObjects

/-!
# Orthogonal complexes under faithful exact functors

Let `G` be a faithful exact functor with a right adjoint `F`, and let two classes of objects
correspond to each other under `G` and the derived functor of `F`. If the image of a complex under
`G` has no maps to the complexes with cohomology in the one class, then the complex has none to
those with cohomology in the other one.

## Main results

* `WebsterWilliamson.exists_epi_homology_rightDerivedFunctorPlus`: generators of the cohomology of
  derived direct images.
* `WebsterWilliamson.leftOrthogonal_of_mapDerivedPlus`: the descent of orthogonality.
-/

open CategoryTheory DerivedCategory Limits Pretriangulated StatementNotions.WebsterWilliamson

namespace WebsterWilliamson

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] [EnoughInjectives B]

section

variable {P : ObjectProperty A} [P.IsClosedUnderIsomorphisms] {Q : ObjectProperty B}
  [IsClosedUnderExact Q] [Q.ContainsZero]

/-- A derived functor maps the complexes with cohomology in one class to those with cohomology in
another one, if this holds in degree zero. -/
theorem cohomologyProperty_rightDerivedFunctorPlus (F : B ⥤ A) [F.Additive]
    (h : ∀ N, cohomologyProperty Q N →
      P ((Plus.homologyFunctor A 0).obj (F.rightDerivedFunctorPlus.obj N))) ⦃N : Plus B⦄
    (hN : cohomologyProperty Q N) : cohomologyProperty P (F.rightDerivedFunctorPlus.obj N) := by
  intro j
  let _ := F.rightDerivedPlusCommShift
  exact P.prop_of_iso ((Plus.homologyFunctor A 0).mapIso
    ((F.rightDerivedFunctorPlus.commShiftIso j).app N) ≪≫
      ((Plus.homologyFunctor A 0).shiftIso j 0 j (add_zero j)).app _)
        (h _ ((cohomologyProperty Q).le_shift j _ hN))

end

variable {G : A ⥤ B} [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] {F : B ⥤ A}
  [F.Additive] (adj : G ⊣ F)

include adj in
/-- The cohomology of a derived direct image is a quotient of an object `X` with a map from its
inverse image to the complex. A map to `X` vanishes in the cohomology, if the composition with the
latter map is zero. -/
theorem exists_epi_homology_rightDerivedFunctorPlus (N : Plus B) :
    ∃ (X : A) (x : X ⟶ (Plus.homologyFunctor A 0).obj (F.rightDerivedFunctorPlus.obj N))
      (f : (Plus.singleFunctor B 0).obj (G.obj X) ⟶ N), Epi x ∧ ∀ ⦃Y : A⦄ (t : Y ⟶ X),
        (Plus.singleFunctor B 0).map (G.map t) ≫ f = 0 → t ≫ x = 0 := by
  obtain ⟨X, i, hi⟩ := exists_epi_homology_map 0 (F.rightDerivedFunctorPlus.obj N).obj
  let i : (Plus.singleFunctor A 0).obj X ⟶ F.rightDerivedFunctorPlus.obj N := ObjectProperty.homMk i
  let e := (singleFunctorCompHomologyFunctorIso A 0).inv
  let s := (singlePlusIso G).inv
  refine ⟨X, e.app X ≫ (Plus.homologyFunctor A 0).map i, s.app X ≫
    (adj.derivedPlus.homEquiv _ _).symm i, epi_comp' inferInstance hi, fun Y t ht ↦ ?_⟩
  have h : (Plus.singleFunctor A 0).map t ≫ i = 0 := by
    refine (adj.derivedPlus.homEquiv _ _).symm.injective ((cancel_epi (s.app Y)).1 ?_)
    rw [adj.derivedPlus.homEquiv_naturality_left_symm]
    refine (s.naturality_assoc t _).symm.trans (ht.trans ?_)
    rw [adj.derivedPlus.homEquiv_counit, Functor.map_zero, zero_comp, comp_zero]
  have h' := congrArg (Plus.homologyFunctor A 0).map h
  rw [Functor.map_comp, Functor.map_zero] at h'
  exact (e.naturality_assoc t _).trans ((congrArg (_ ≫ ·) h').trans comp_zero)

variable [G.Faithful]

include adj in
/-- If an exact functor with a right adjoint is faithful, then the unit of the derived adjunction is
injective on the cohomology. -/
theorem mono_homology_derivedPlus_unit (N : Plus A) (j : ℤ) :
    Mono ((Plus.homologyFunctor A j).map (adj.derivedPlus.unit.app N)) := by
  refine G.mono_of_mono_map ?_
  let u := G.mapDerivedPlus.map (adj.derivedPlus.unit.app N)
  have : IsSplitMono u := ⟨⟨_, adj.derivedPlus.left_triangle_components N⟩⟩
  have : Mono ((G.mapDerivedPlus ⋙ Plus.homologyFunctor B j).map (adj.derivedPlus.unit.app N)) :=
    inferInstanceAs (Mono ((Plus.homologyFunctor B j).map u))
  exact NatIso.naturality_1 (G.mapDerivedPlusHomologyIso j) (adj.derivedPlus.unit.app N) ▸
    inferInstance

variable {P : ObjectProperty A} [IsClosedUnderExact P] [P.ContainsZero] {Q : ObjectProperty B}
  [Q.IsClosedUnderIsomorphisms]

include adj in
/-- Let a faithful exact functor with a right adjoint map the objects in `P` to objects in `Q`, and
the derived functor of the right adjoint the complexes with cohomology in `Q` to those with
cohomology in `P`. Then a complex that is bounded above has no maps to the complexes with cohomology
in `P`, if its image has none to those with cohomology in `Q`. -/
theorem leftOrthogonal_of_mapDerivedPlus (hG : ∀ V, P V → Q (G.obj V))
    (hF : ∀ N, cohomologyProperty Q N → cohomologyProperty P (F.rightDerivedFunctorPlus.obj N))
    {K : Plus A} {b : ℤ} (hb : K.IsLE b)
    (hK : (cohomologyProperty Q).leftOrthogonal (G.mapDerivedPlus.obj K)) :
    (cohomologyProperty P).leftOrthogonal K := by
  intro N f hN
  let t : Triangulated.TStructure (Plus A) := Plus.TStructure.t
  obtain ⟨c, hc⟩ := N.property
  replace hc : t.IsGE N c := (N.isGE_ι_obj_iff c).1 hc
  obtain ⟨n, hn⟩ : ∃ n : ℕ, b < c + n := ⟨(b + 1 - c).toNat, by lia⟩
  induction n generalizing N c with
  | zero => exact t.zero f b c (by lia)
  | succ n ih =>
    obtain ⟨Z, p, δ, hT⟩ := distinguished_cocone_triangle (adj.derivedPlus.unit.app N)
    have hN' : cohomologyProperty Q (G.mapDerivedPlus.obj N) := fun j ↦
      Q.prop_of_iso ((G.mapDerivedPlusHomologyIso j).symm.app N) (hG _ (hN j))
    have h₁ : f ≫ adj.derivedPlus.unit.app N = 0 :=
      (adj.derivedPlus.unit.naturality f).trans (by simp [hK (G.mapDerivedPlus.map f) hN'])
    obtain ⟨g, rfl⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT) f h₁
    have hR : (F.rightDerivedFunctorPlus.obj (G.mapDerivedPlus.obj N)).IsGE c :=
      isGE_rightDerivedFunctorPlus F ((isGE_mapDerivedPlus_iff G).2 hc)
    have hR' (j : ℤ) (hj : j ≤ c - 1) := Plus.isZero_homology_of_isGE
      (F.rightDerivedFunctorPlus.obj (G.mapDerivedPlus.obj N)) c j (by lia)
    have hZ : t.IsGE Z c := sub_add_cancel c 1 ▸ isGE_of_distTriang hT
      (fun j hj ↦ ⟨fun _ _ _ ↦ (hR' j hj).eq_of_src _ _⟩)
        fun j _ ↦ mono_homology_derivedPlus_unit adj N j
    have hZ' : cohomologyProperty P Z :=
      (cohomologyProperty P).ext_of_isTriangulatedClosed₃ _ hT hN (hF _ hN')
    have h₂ : g = 0 := ih (N := Z⟦(-1 : ℤ)⟧) g ((cohomologyProperty P).le_shift (-1) _ hZ') (c + 1)
      (t.isGE_shift Z c (-1) (c + 1)) (by lia)
    exact (congrArg (· ≫ _) h₂).trans zero_comp

end WebsterWilliamson
