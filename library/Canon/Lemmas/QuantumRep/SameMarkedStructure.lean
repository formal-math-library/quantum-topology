/-
Equivalent marked surfaces and conformal isomorphisms of the upper half-plane.
-/
import Canon.Lemmas.Kleinian.Uniformisation.HalfPlaneAutomorphism
import Canon.Lemmas.Teichmuller.Moebius
import Canon.QuantumRep.SUn.Teichmuller

/-!
# Equivalent marked surfaces

Two marked Riemann surfaces are one point of Teichmüller space when a conformal isomorphism commutes
with their markings up to homotopy.  On the universal coverings this is a conformal isomorphism of
the upper half-plane that carries one action of the surface group to the other.

## Main results

* `QuantumRep.SUn.mem_center_iff_forall_smul_eq`: the central matrices act trivially.
* `QuantumRep.SUn.sameMarkedStructure_iff`: the agreement with the conjugation of representations.
-/

open FlatConnection UpperHalfPlane
open scoped Manifold MatrixGroups

namespace QuantumRep.SUn

variable {g : ℕ} {h h' : SurfaceGroupExtension g →* SL(2, ℝ)}

/-- The central matrices of `SL(2, ℝ)` are those that fix every point of the upper half-plane. -/
theorem mem_center_iff_forall_smul_eq {c : SL(2, ℝ)} :
    c ∈ Subgroup.center SL(2, ℝ) ↔ ∀ z : ℍ, c • z = z := by
  refine ⟨fun hc z => ?_, fun hc => ?_⟩
  · obtain ⟨r, hr, hrc⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hc
    rw [Fintype.card_fin, sq, mul_self_eq_one_iff] at hr
    rcases hr with rfl | rfl
    · rw [show c = 1 from Subtype.ext (hrc.symm.trans (map_one _)), one_smul]
    · rw [show c = -1 from Subtype.ext (hrc.symm.trans (by simp [map_neg])),
        Teichmuller.neg_one_smul_eq]
  · rcases Teichmuller.sl2_eq_one_or_neg_one_of_eventually_fix c UpperHalfPlane.I
      (.of_forall hc) with rfl | rfl
    · exact one_mem _
    · exact Subgroup.mem_center_iff.2 fun a => by rw [mul_neg, neg_mul, mul_one, one_mul]

/-- **Equivalent marked surfaces.**  Two points `h` and `h'` of Teichmüller space are equivalent
exactly when a conformal isomorphism of the upper half-plane carries the action of the surface group
under `h` to that under `h'`: the isomorphism that it induces between the quotient surfaces commutes
with their markings up to homotopy. -/
theorem sameMarkedStructure_iff (hh : IsTeichmullerPoint h) (hh' : IsTeichmullerPoint h') :
    SameMarkedStructure h h' ↔ ∃ F : ℍ ≃ ℍ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F.symm ∧ ∀ x z, F (h x • z) = h' x • F z := by
  have key : ∀ (a : SL(2, ℝ)) (x : SurfaceGroupExtension g),
      projectiveHom h' x = QuotientGroup.mk' (Subgroup.center SL(2, ℝ)) a * projectiveHom h x *
        (QuotientGroup.mk' (Subgroup.center SL(2, ℝ)) a)⁻¹ ↔
        ∀ z : ℍ, a • h x • z = h' x • a • z := fun a x => by
    rw [eq_mul_inv_iff_mul_eq, projectiveHom, projectiveHom, MonoidHom.comp_apply,
      MonoidHom.comp_apply, ← map_mul, ← map_mul, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq, mem_center_iff_forall_smul_eq]
    refine forall_congr' fun z => ?_
    rw [mul_smul, inv_smul_eq_iff, mul_smul, mul_smul]
  have hd (a : SL(2, ℝ)) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun z : ℍ => a • z :=
    mdifferentiable_smul (g := (a : GL (Fin 2) ℝ)) (by simp)
  constructor
  · rintro ⟨-, -, b, hb⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective _ b
    exact ⟨MulAction.toPerm a, hd a, hd a⁻¹, fun x z => (key a x).1 (hb x) z⟩
  · rintro ⟨F, hF, hF', hc⟩
    obtain ⟨a, ha⟩ := Kleinian.Uniformisation.exists_smul_eq_of_differentiableOn F
      (mdifferentiable_iff.1 (mdifferentiable_coe.comp hF))
      (mdifferentiable_iff.1 (mdifferentiable_coe.comp hF'))
    exact ⟨hh, hh', _, fun x => (key a x).2 fun z => by rw [← ha, hc, ha]⟩

end QuantumRep.SUn
