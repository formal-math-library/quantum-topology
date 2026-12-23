import Canon.Lemmas.Port.Notions.Manifold.SingularHomology

/-!
# Homeomorphisms and free generators in singular homology

A homeomorphism induces a bijection on homology, so carries free generators to free generators.
-/

noncomputable section

namespace Port

variable {n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homeomorphism induces a bijection on homology. -/
theorem bijective_singularHomologyMap_homeomorph (n : ℕ) (φ : X ≃ₜ Y) :
    Function.Bijective (singularHomologyMap n (⟨φ, φ.continuous⟩ : C(X, Y))) := by
  let f : C(X, Y) := ⟨φ, φ.continuous⟩
  let f' : C(Y, X) := ⟨φ.symm, φ.symm.continuous⟩
  exact Function.bijective_iff_has_inverse.2 ⟨singularHomologyMap n f',
    fun a => by
      rw [← singularHomologyMap_comp, show f'.comp f = ContinuousMap.id X from
        ContinuousMap.ext φ.symm_apply_apply, singularHomologyMap_id],
    fun a => by
      rw [← singularHomologyMap_comp, show f.comp f' = ContinuousMap.id Y from
        ContinuousMap.ext φ.apply_symm_apply, singularHomologyMap_id]⟩

/-- An additive bijection carries a free generator to a free generator. -/
theorem bijective_zsmul_map {A B : Type*} [AddCommGroup A] [AddCommGroup B] {f : A →+ B}
    (hf : Function.Bijective f) {a : A} :
    (Function.Bijective fun k : ℤ => k • f a) ↔ Function.Bijective fun k : ℤ => k • a := by
  have e : (fun k : ℤ => k • f a) = f ∘ fun k : ℤ => k • a := funext fun k => (map_zsmul f k a).symm
  rw [e]
  exact hf.of_comp_iff' _

/-- A subspace that is everything has the homology of the space. -/
theorem bijective_singularHomologyMap_subtype {C : Set X} (hC : C = Set.univ) :
    Function.Bijective
      (singularHomologyMap n (⟨Subtype.val, continuous_subtype_val⟩ : C(C, X))) := by
  subst hC
  exact bijective_singularHomologyMap_homeomorph n (Homeomorph.Set.univ X)

end Port

end
