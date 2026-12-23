import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.FourTube

/-!
# A torus among the components

In `Cob³/l` a cobordism with a torus among its components is twice the cobordism without it.
-/

namespace Canon.BarNatan

open ComponentData Sum CategoryTheory Cobordism

variable {n : ℕ} {S T : Smoothing n} {k : Type*} [CommRing k]

/-- A cobordism with a torus among its components is twice what is left without it. -/
theorem localClass_eq_two_smul_of_torus (f g : Cobordism S T)
    (h : g.components = ⟨∅, 0, 0⟩ ::ₘ f.components) :
    localClass (localRelations k) g = (2 : k) • localClass (localRelations k) f := by
  have hfill : ∀ P : Cobordism Smoothing.empty Smoothing.empty,
      ((withDiscs f (Fin 0)).comp (sideBySide (Cobordism.id T) P)).components =
        (amalgamate (f.components.map (ComponentData.map keepIncl) +
          P.components.map (ComponentData.map pictureIncl))).map
            (ComponentData.comap keepIncl) := by
    intro P
    rw [fill_components, withDiscs_components,
      show (Finset.univ : Finset (Fin 0)).val = 0 from rfl, Multiset.map_zero, add_zero]
  have hone : (withDiscs f (Fin 0)).comp (sideBySide (Cobordism.id T)
      (Cobordism.id Smoothing.empty)) = f := by
    refine Cobordism.ext ?_
    rw [hfill, show (Cobordism.id Smoothing.empty).components = 0 from rfl, Multiset.map_zero,
      add_zero, amalgamate_map keepIncl_injective, f.isSeparated.amalgamate_eq, map_comap_keepIncl]
  have htorus : (withDiscs f (Fin 0)).comp
      (sideBySide (Cobordism.id T) (closedSurface 1 0)) = g := by
    refine Cobordism.ext ?_
    rw [hfill, h]
    simp only [closedSurface, Multiset.map_singleton]
    rw [add_comm, Multiset.singleton_add, amalgamate, Multiset.foldr_cons, ← amalgamate,
      amalgamate_map keepIncl_injective, f.isSeparated.amalgamate_eq,
      map_comap_insertComponent_of_fresh, map_comap_keepIncl, insertComponent,
      Multiset.filter_eq_nil.2, Multiset.filter_eq_self.2]
    · refine congrArg (· ::ₘ f.components) (ComponentData.ext ?_ ?_ ?_)
      · ext x; simp
      all_goals simp
    · intro q _; simp [meets_iff]
    · intro q _; simp [meets_iff]
    · simp
  rw [localClass, localClass, ← Submodule.Quotient.mk_smul, Finsupp.smul_single_one,
    Submodule.Quotient.eq]
  have hm := glueLocal_mem (R := localRelations k)
    (r := ⟨0, Finsupp.single (closedSurface 1 0) (1 : k) -
      Finsupp.single (Cobordism.id Smoothing.empty) 2⟩)
          (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    (withDiscs f (Fin 0))
  rwa [glueLocal, Finsupp.mapDomain_sub, Finsupp.mapDomain_single, Finsupp.mapDomain_single, htorus,
    hone] at hm

end Canon.BarNatan
