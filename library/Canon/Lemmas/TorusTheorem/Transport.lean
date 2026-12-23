/-
Plane systems carried along an equivariant bijection.
-/
import Canon.Lemmas.TorusTheorem.Cut

/-!
# Transport of plane systems

An isomorphism of groups with an equivariant bijection of the sets carries cuts to cuts, and so
plane systems to plane systems.

## Main results

* `TorusTheorem.IsPlaneSystem.of_equiv`
-/

open Set

namespace TorusTheorem

variable {G W G' W' : Type*} [Group G] [MulAction G W] [Group G'] [MulAction G' W']

/-- The preimage of a cut under an equivariant bijection is a cut for the preimage group. -/
theorem IsCut.preimage {φ : G ≃* G'} {f : W ≃ W'} (hf : ∀ g w, f (g • w) = φ g • f w)
    {H : Subgroup G'} {Z : Set W'} (hZ : IsCut H Z) :
    IsCut (H.map φ.symm.toMonoidHom) (f ⁻¹' Z) := by
  classical
  refine ⟨fun h hh w => ?_, fun w w' => ?_⟩
  · simp only [mem_preimage, hf]
    exact hZ.smul_mem (Subgroup.mem_map_equiv.1 hh) _
  · obtain ⟨F, hF⟩ := hZ.2 (f w) (f w')
    refine ⟨F.image φ.symm, fun g hg => ?_⟩
    simp only [mem_preimage, hf] at hg
    obtain ⟨a, ha, hga⟩ := hF (φ g) hg
    exact ⟨φ.symm a, Finset.mem_image_of_mem _ ha, Subgroup.mem_map_equiv.2 (by simpa using hga)⟩

/-- A plane system is carried along an isomorphism with an equivariant bijection. -/
theorem IsPlaneSystem.of_equiv (h : IsPlaneSystem G W) (φ : G ≃* G') (f : W ≃ W')
    (hf : ∀ g w, f (g • w) = φ g • f w) : IsPlaneSystem G' W' := by
  have hf' : ∀ g' w', f.symm (g' • w') = φ.symm g' • f.symm w' := fun g' w' =>
    f.injective (by rw [hf]; simp)
  have hinj : Function.Injective (f ⁻¹' · : Set W' → Set W) :=
    preimage_injective.2 f.surjective
  have hne : ∀ {Z : Set W'}, Z.Nonempty → (f ⁻¹' Z).Nonempty := fun h => h.preimage f.surjective
  have hun : ∀ {Z : Set W'}, Z ≠ univ → f ⁻¹' Z ≠ univ := fun hZ e => hZ (hinj e)
  refine ⟨fun g hg hfin => ?_, fun w' => ?_, fun H _ Z hZ => ?_,
    fun A eA Z Z' hZ hZ' h1 h2 h3 h4 => ?_,
    fun A eA Z hZ c hc w' => ?_, fun A eA => ?_⟩
  · exact h.torsion_free (φ.symm g) (fun e => hg (by simpa using congrArg φ e))
      (φ.symm.toMonoidHom.isOfFinOrder hfin)
  · obtain ⟨e⟩ := h.stabilizer_equiv (f.symm w')
    have heq : MulAction.stabilizer G' w' =
        (MulAction.stabilizer G (f.symm w')).map φ.toMonoidHom := by
      ext g'
      rw [Subgroup.mem_map_equiv, MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff,
        ← hf']
      exact f.symm.injective.eq_iff.symm
    exact ⟨((MulEquiv.subgroupCongr heq).trans (φ.subgroupMap _).symm).trans e⟩
  · have : IsCyclic (H.map φ.symm.toMonoidHom) :=
      isCyclic_of_surjective (φ.symm.subgroupMap H) (φ.symm.subgroupMap H).surjective
    rcases h.eq_empty_or_univ _ _ (hZ.preimage hf) with e | e
    · exact .inl (hinj e)
    · exact .inr (hinj e)
  · rcases h.eq_or_eq_compl _ ((φ.symm.subgroupMap A).symm.trans eA) _ _ (hZ.preimage hf)
      (hZ'.preimage hf) (hne h1) (hun h2) (hne h3) (hun h4) with e | e
    · exact .inl (hinj e)
    · exact .inr (hinj e)
  · have := h.smul_mem_iff _ ((φ.symm.subgroupMap A).symm.trans eA) _ (hZ.preimage hf) (φ.symm c) (fun k hk => φ.injective (by
      simpa using hc _ (Subgroup.mem_map_equiv.1 hk))) (f.symm w')
    simpa [hf] using this
  · obtain ⟨Z, hZ, hZne, hZu⟩ :=
      h.exists_isCut (A.map φ.symm.toMonoidHom) ((φ.symm.subgroupMap A).symm.trans eA)
    have hcut := hZ.preimage (φ := φ.symm) (f := f.symm) hf'
    rw [Subgroup.map_map, show φ.symm.symm.toMonoidHom.comp φ.symm.toMonoidHom = MonoidHom.id G' by
      ext; simp, Subgroup.map_id] at hcut
    exact ⟨_, hcut, hZne.preimage f.symm.surjective,
      fun e => hZu (preimage_injective.2 f.symm.surjective e)⟩

end TorusTheorem
