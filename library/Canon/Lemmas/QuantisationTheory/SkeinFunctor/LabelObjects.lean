/-
The labels of level K are the simple objects of Blanchet's category of SU(N) at level K.
-/
import Canon.Lemmas.QuantisationTheory.SkeinFunctor.LevelColours

/-!
# The simple objects of the category of the skein modular functor

The objects of the Young diagrams of the labels of level `K` are scalar-simple and dominate
`H^{N,K}`.  So a scalar-simple object of `H^{N,K}` is isomorphic to the object of exactly one
label: the labels are the colours of the category, with none missing and none repeated.

## Main results

* `QuantisationTheory.SkeinFunctor.exists_iso_of_dominates`: a scalar-simple object is isomorphic
  to a member of each dominating family of scalar-simple objects.
* `QuantisationTheory.SkeinFunctor.existsUnique_label_young`: the labels list the scalar-simple
  objects once each.
-/

open CategoryTheory FarTopology.ConformalBlocks Homfly

noncomputable section

namespace QuantisationTheory.SkeinFunctor

/-- A scalar-simple object is isomorphic to a member of every dominating family all of whose
endomorphisms are scalars. -/
theorem exists_iso_of_dominates {k : Type*} [Field k] {C : Type*} [Category C] [Preadditive C]
    [Linear k C] {J : Type*} {S : J → C} (hS : TensorCat.Dominates k S)
    (hend : ∀ j (f : S j ⟶ S j), ∃ c : k, f = c • 𝟙 (S j)) {X : C} (hX : IsSimpleObject k X) :
    ∃ j, Nonempty (X ≅ S j) := by
  have hscal : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X := fun f => by
    obtain ⟨c, hc⟩ := hX.2 f
    exact ⟨c, hc.symm.trans (Algebra.algebraMap_eq_smul_one (A := End X) c)⟩
  have h1 : (𝟙 X : X ⟶ X) ≠ 0 := fun h => zero_ne_one (α := k) (hX.1 <| by
    rw [map_zero, map_one]
    exact h.symm)
  obtain ⟨j, a, b, hab⟩ : ∃ (j : J) (a : X ⟶ S j) (b : S j ⟶ X), a ≫ b ≠ 0 := by
    by_contra! h0
    have hle : Submodule.span k
        {g : X ⟶ X | ∃ (j : J) (a : X ⟶ S j) (b : S j ⟶ X), g = a ≫ b} ≤ ⊥ :=
      Submodule.span_le.2 fun g ⟨j, a, b, hg⟩ => by simp [hg, h0 j a b]
    exact h1 ((Submodule.mem_bot k).1 (hle (hS X X (𝟙 X))))
  obtain ⟨c, hc⟩ := hscal (a ≫ b)
  obtain ⟨d, hd⟩ := hend j (b ≫ a)
  have hc0 : c ≠ 0 := fun h => hab (by rw [hc, h, zero_smul])
  have hdc : d = c := by
    have h2 : (c * d) • (𝟙 X : X ⟶ X) = (c * c) • 𝟙 X :=
      calc (c * d) • (𝟙 X : X ⟶ X) = d • (a ≫ b) := by rw [hc, smul_smul, mul_comm]
        _ = a ≫ (b ≫ a) ≫ b := by simp [hd]
        _ = (a ≫ b) ≫ (a ≫ b) := by simp only [Category.assoc]
        _ = (c * c) • 𝟙 X := by simp [hc, smul_smul]
    rw [← sub_eq_zero, ← sub_smul] at h2
    exact mul_left_cancel₀ hc0 (sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right h1))
  exact ⟨j,
    ⟨{ hom := a
       inv := c⁻¹ • b
       hom_inv_id := by rw [Linear.comp_smul, hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
       inv_hom_id := by
         rw [Linear.smul_comp, hd, hdc, smul_smul, inv_mul_cancel₀ hc0, one_smul] }⟩⟩

variable {N K : ℕ}

/-- **The labels of level `K` are the simple objects of `H^{N,K}`**: a scalar-simple object is
isomorphic to the object of the diagram of exactly one label. -/
theorem existsUnique_label_young {hN : 2 ≤ N} (hK : 1 ≤ K)
    {X : SUNSkeinCategory ℂ N (levelFraming N K) (levelParameter N K)}
    (hX : IsSimpleObject ℂ X) :
    ∃! a : LevelLabel hN K,
      Nonempty (X ≅ SUNSkeinCategory.young (levelFraming N K) (levelParameter N K) a.diagram) := by
  obtain ⟨hx, hxs⟩ := isPrimitiveRoot_levelFraming hN K
  obtain ⟨⟨μ, hμ⟩, ⟨i⟩⟩ := exists_iso_of_dominates
    (SUNSkeinCategory.dominates_young hN hK hxs hx)
    (fun j f => (SUNSkeinCategory.exists_smul_id_young hN hK hxs hx j.2).2 f) hX
  obtain ⟨a, ha⟩ := (LevelLabel.bijective_toAdmissible (hN := hN) (K := K)).2 ⟨μ, hμ⟩
  obtain rfl : a.diagram = μ := congrArg Subtype.val ha
  refine ⟨a, ⟨i⟩, fun b ⟨j⟩ => LevelLabel.diagram_injective (by_contra fun hne => ?_)⟩
  have hz := SUNSkeinCategory.young_hom_eq_zero hN hK hxs hx b.diagram_admissible
    a.diagram_admissible hne (j.symm ≪≫ i).hom
  exact (SUNSkeinCategory.exists_smul_id_young hN hK hxs hx b.diagram_admissible).1
    (by rw [← (j.symm ≪≫ i).hom_inv_id, hz, Limits.zero_comp])

end QuantisationTheory.SkeinFunctor

end
