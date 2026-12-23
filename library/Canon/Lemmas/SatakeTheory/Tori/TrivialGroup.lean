import Canon.ClassicalLanglands.BunStack
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Equivariant
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.FibreEquivalence
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Bundles for the trivial group

A torsor of a group isomorphic to the base is its base, so the stack of bundles of such a group is
the point: the morphism to the final prestack is fully faithful and reaches every point.

## Main results

* `SatakeTheory.Tori.isIso_proj_of_isIso_toUnit`: the projection of a torsor is an isomorphism.
* `SatakeTheory.Tori.bunToFinal_full`, `SatakeTheory.Tori.bunToFinal_faithful` and
  `SatakeTheory.Tori.reachesPoints_bunToFinal`: the stack of bundles.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor ClassicalLanglands DerivedGeometry LanglandsTheory.BunPicard

namespace SatakeTheory.Tori

section Torsor

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Y' : Over B}

/-- **The projection of a torsor of a trivial group is an isomorphism.** -/
theorem isIso_proj_of_isIso_toUnit (hG : IsIso (toUnit G)) (P : SchemeTorsor G Y) :
    IsIso P.proj := by
  have : IsIso (fst P.tot G) :=
    ⟨lift (𝟙 P.tot) (toUnit P.tot ≫ inv (toUnit G)), CartesianMonoidalCategory.hom_ext _ _
      (by simp) ((cancel_mono (toUnit G)).1 (toUnit_unique _ _)), lift_fst _ _⟩
  have hcover : (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation :
      MorphismProperty Scheme) P.proj.left :=
    ⟨⟨P.surjective, P.flat⟩, P.locallyOfFinitePresentation⟩
  have : IsIso ((Over.forget B).map P.proj) :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := MorphismProperty.isomorphisms Scheme)
      (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)
      (P.isPullback.map (Over.forget B)).flip hcover
      (inferInstanceAs (IsIso ((Over.forget B).map (fst P.tot G))))
  exact isIso_of_reflects_iso P.proj (Over.forget B)

/-- Over every map of bases there is a map of torsors of a trivial group. -/
theorem nonempty_mapOver_of_isIso_toUnit (hG : IsIso (toUnit G)) (P : SchemeTorsor G Y)
    (Q : SchemeTorsor G Y') (f : Y' ⟶ Y) : Nonempty (MapOver f Q P) := by
  have := isIso_proj_of_isIso_toUnit hG P
  have h : (Q.proj ≫ f ≫ inv P.proj) ≫ P.proj = Q.proj ≫ f := by simp
  have ha : Q.act ≫ Q.proj ≫ f ≫ inv P.proj =
      lift (fst Q.tot G ≫ Q.proj ≫ f ≫ inv P.proj) (snd Q.tot G) ≫ P.act := by
    rw [← cancel_mono P.proj]
    simp [P.act_proj, reassoc_of% Q.act_proj]
  exact ⟨⟨_, isPullback_of_equivariant _ h ha, ha⟩⟩

/-- Over every map of bases there is at most one map of torsors of a trivial group. -/
theorem subsingleton_mapOver_of_isIso_toUnit (hG : IsIso (toUnit G)) (P : SchemeTorsor G Y)
    (Q : SchemeTorsor G Y') (f : Y' ⟶ Y) : Subsingleton (MapOver f Q P) :=
  have := isIso_proj_of_isIso_toUnit hG P
  ⟨fun m m' => MapOver.ext ((cancel_mono P.proj).1 (m.isPullback.w.trans m'.isPullback.w.symm))⟩

end Torsor

section Stack

variable {k : CommRingCat.{u}} (X : Over (Spec k)) {G : Over (Spec k)} [GrpObj G]
  (hG : IsIso (toUnit G))

include hG

/-- Maps of bundles of a trivial group are determined by the maps of algebras. -/
theorem eq_of_map_eq {A C : BunPoint X G} {m n : A ⟶ C} (h : m.map = n.map) : m = n := by
  obtain ⟨f, t⟩ := m
  obtain ⟨f', t'⟩ := n
  obtain rfl : f = f' := h
  exact congrArg (BunPoint.Hom.mk f)
    ((subsingleton_mapOver_of_isIso_toUnit hG A.torsor C.torsor _).elim t t')

/-- Maps of bundles of a trivial group are determined by the maps of algebras. -/
theorem bunToFinal_faithful : (bunStack X G).toFinal.toFunctor.Faithful :=
  ⟨fun h => eq_of_map_eq X hG h⟩

/-- Every map of algebras underlies a map of bundles of a trivial group. -/
theorem bunToFinal_full : (bunStack X G).toFinal.toFunctor.Full where
  map_surjective {A C} f :=
    let ⟨t⟩ := nonempty_mapOver_of_isIso_toUnit hG (BunPoint.torsor A) (BunPoint.torsor C)
      (X ◁ (algSpec k).map f.op)
    ⟨(⟨f, t⟩ : BunPoint.Hom A C), rfl⟩

omit hG in
/-- Every algebra carries a bundle. -/
theorem reachesPoints_bunToFinal [Flat G.hom] [LocallyOfFinitePresentation G.hom] :
    ReachesPoints (bunStack X G).toFinal := fun R =>
  ⟨(⟨R, SchemeTorsor.trivial G _⟩ : BunPoint X G), 𝟙 R,
    IsHomLift.map (𝟭 (CommAlgCat.{u} k)) (𝟙 R)⟩

end Stack

section Torus

/-- The functions on a torus of rank zero are scalars. -/
theorem bijective_algebraMap_of_rank_zero {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin 0 → ℤ)) : Function.Bijective (algebraMap k H) := by
  have hs : ∀ a : AddMonoidAlgebra k (Fin 0 → ℤ), ∃ c : k, algebraMap k _ c = a := by
    intro a
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add x y hx hy =>
      obtain ⟨c, rfl⟩ := hx
      obtain ⟨d, rfl⟩ := hy
      exact ⟨c + d, map_add _ _ _⟩
    | single n c =>
      refine ⟨c, ?_⟩
      rw [Subsingleton.elim n 0, Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def,
        AddMonoidAlgebra.smul_single', mul_one]
  refine ⟨?_, fun h => ?_⟩
  · have : Nontrivial H := e.toEquiv.nontrivial
    exact (algebraMap k H).injective
  · obtain ⟨c, hc⟩ := hs (e h)
    exact ⟨c, e.injective ((AlgHomClass.commutes e c).trans hc)⟩

/-- The torus of rank zero is trivial. -/
theorem isIso_toUnit_of_rank_zero {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin 0 → ℤ)) :
    IsIso (toUnit ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) := by
  have : IsIso (CommRingCat.ofHom (algebraMap k H)) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_algebraMap_of_rank_zero e)
  have h : (toUnit ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))).left =
      Spec.map (CommRingCat.ofHom (algebraMap k H)) :=
    (Category.comp_id _).symm.trans (Over.w (toUnit
      ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))))
  have : IsIso ((Over.forget _).map (toUnit
      ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))) :=
    (congrArg IsIso h).mpr (inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom (algebraMap k H)))))
  exact isIso_of_reflects_iso _ (Over.forget _)

end Torus

end SatakeTheory.Tori

end
