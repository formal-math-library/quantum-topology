import Canon.Algebra.QuadraticForm.MetricGroup

/-!
# The anisotropic subquotient does not depend on the maximal isotropic subgroup

Let `A` and `B` be maximal isotropic subgroups of a metric group.  The elements orthogonal to both
map onto `A^⊥ / A` and onto `B^⊥ / B`, and both maps have the kernel `A ∩ B`.  So the two
subquotients are isometric, for forms with values in any commutative group.

## Main results

* `MetricGroup.nonempty_isometryEquiv_subquotient`: any two maximal isotropic subgroups have
  isometric subquotients.
* `MetricGroup.nonempty_isometryEquiv_anisotropicSubquotient`: so every maximal isotropic subgroup
  gives the anisotropic metric group up to isometry.
-/

universe u v

open QuadraticMap

namespace MetricGroup

variable {M : Type v} [CommGroup M] {G : MetricGroup.{u} M} {A B : Submodule ℤ G.carrier}

/-- An isotropic subgroup meets the complement of a maximal one in a part of the maximal one. -/
theorem inf_orthogonal_le (hA : Maximal G.form.IsIsotropicSubgroup A)
    (hB : G.form.IsIsotropicSubgroup B) : B ⊓ G.form.orthogonal A ≤ A := by
  refine le_sup_right.trans (hA.2 (fun x hx => ?_) le_sup_left)
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
  rw [QuadraticMap.map_add G.form, hA.1 a ha, hB b hb.1, zero_add, zero_add]
  exact hb.2 a ha

/-- Every element orthogonal to a maximal isotropic subgroup `A` is congruent modulo `A` to one
that is orthogonal to a second isotropic subgroup as well. -/
theorem orthogonal_le_sup (hA : Maximal G.form.IsIsotropicSubgroup A)
    (hB : G.form.IsIsotropicSubgroup B) :
    G.form.orthogonal A ≤ A ⊔ (G.form.orthogonal A ⊓ G.form.orthogonal B) := by
  have hsup (K L : Submodule ℤ G.carrier) :
      G.form.orthogonal (K ⊔ L) = G.form.orthogonal K ⊓ G.form.orthogonal L :=
    le_antisymm (le_inf (Submodule.orthogonalBilin_le le_sup_left)
      (Submodule.orthogonalBilin_le le_sup_right)) fun x hx y hy => by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
        rw [map_add, LinearMap.add_apply, hx.1 a ha, hx.2 b hb, add_zero]
  have hoo (K : Submodule ℤ G.carrier) : G.form.orthogonal (G.form.orthogonal K) = K :=
    MetricGroupLemmas.orthogonalBilin_orthogonalBilin G.form G.polarNondegenerate K
  have hle : A ≤ G.form.orthogonal A := fun x hx y hy => by
    rw [polarBilin_apply_apply, polar, hA.1 _ (A.add_mem hy hx), hA.1 y hy, hA.1 x hx, sub_zero,
      sub_zero]
  rw [← hoo (A ⊔ _), hsup, ← hsup A B, hoo, inf_comm, sup_inf_assoc_of_le B hle]
  exact Submodule.orthogonalBilin_le (sup_le le_rfl (inf_orthogonal_le hA hB))

/-- The subquotients of two maximal isotropic subgroups are isometric. -/
theorem nonempty_isometryEquiv_subquotient (hA : Maximal G.form.IsIsotropicSubgroup A)
    (hB : Maximal G.form.IsIsotropicSubgroup B) :
    Nonempty ((G.subquotient A hA.prop).form.IsometryEquiv (G.subquotient B hB.prop).form) := by
  let X := G.form.orthogonal A ⊓ G.form.orthogonal B
  let f (K : Submodule ℤ G.carrier) (hK : X ≤ G.form.orthogonal K) :
      X →ₗ[ℤ] G.form.orthogonal K ⧸ K.comap (G.form.orthogonal K).subtype :=
    Submodule.mkQ _ ∘ₗ Submodule.inclusion hK
  have hf (K) (hK) (x : X) : f K hK x = 0 ↔ (x : G.carrier) ∈ K :=
    Submodule.Quotient.mk_eq_zero _
  have hs (K) (hK) (h : G.form.orthogonal K ≤ K ⊔ X) : Function.Surjective (f K hK) := by
    intro p
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ p
    obtain ⟨a, ha, x, hx, hy⟩ := Submodule.mem_sup.1 (h y.2)
    refine ⟨⟨x, hx⟩, ((Submodule.Quotient.eq _).2 ?_).symm⟩
    show (y : G.carrier) - x ∈ K
    rwa [← hy, add_sub_cancel_right]
  have sA := hs A inf_le_left (orthogonal_le_sup hA hB.1)
  have sB := hs B inf_le_right ((orthogonal_le_sup hB hA.1).trans_eq (congrArg _ (inf_comm _ _)))
  have hker : LinearMap.ker (f A inf_le_left) = LinearMap.ker (f B inf_le_right) := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hf, hf]
    exact ⟨fun hx => inf_orthogonal_le hB hA.1 ⟨hx, x.2.2⟩,
      fun hx => inf_orthogonal_le hA hB.1 ⟨hx, x.2.1⟩⟩
  let e := ((f A inf_le_left).quotKerEquivOfSurjective sA).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ hker ≪≫ₗ (f B inf_le_right).quotKerEquivOfSurjective sB
  have he (x : X) : e (f A inf_le_left x) = f B inf_le_right x := by
    simp only [e, LinearEquiv.trans_apply]
    rw [(LinearEquiv.symm_apply_eq _).2 (LinearMap.quotKerEquivOfSurjective_apply_mk _ sA x).symm]
    rfl
  exact ⟨{ e with
    map_app' := fun p => by
      obtain ⟨x, rfl⟩ := sA p
      exact congrArg (G.subquotient B hB.prop).form (he x) }⟩

/-- **Every maximal isotropic subgroup gives the anisotropic metric group**, up to isometry. -/
theorem nonempty_isometryEquiv_anisotropicSubquotient
    (hA : Maximal G.form.IsIsotropicSubgroup A) :
    Nonempty ((G.subquotient A hA.prop).form.IsometryEquiv G.anisotropicSubquotient.form) :=
  nonempty_isometryEquiv_subquotient hA (Classical.choice G.form.nonempty_maximal_isotropic).2

end MetricGroup
