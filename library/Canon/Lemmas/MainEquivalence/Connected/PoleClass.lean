/-
Classes in the first cohomology of a bundle that live at the poles of a function.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Euler.ChartModule

/-!
# Classes at the poles of a function

A vector `v` of the generic fibre of a bundle on a curve and a function `t` give the adele with value
`v` at the poles of `t` and zero elsewhere.  If `t` is not constant, every class of the first
cohomology is that of a vector which is regular away from the zeros and the poles of `t`.

## Main definitions and results

* `CurveField.poleAdele`, `CurveField.poleClass`: the adele and its class.
* `CurveField.exists_poleClass_eq`: every class is one of these.
-/

noncomputable section

open AlgebraicSet

namespace CurveField

variable {k K V : Type*} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [IsCurveField k K]
  [AddCommGroup V] [Module k V] (L : Place k K → Submodule k V) (t : K)

open Classical in
/-- The adele with a given value at the poles of `t` and zero elsewhere. -/
def poleAdele : V →ₗ[k] adeles L :=
  (LinearMap.pi fun x ↦ if t ∈ x.ring then 0 else LinearMap.id).codRestrict _ fun v ↦
    mem_adeles.2 ((finite_setOf_notMem (k := k) t).subset fun x hx ht ↦ hx (by
      rw [LinearMap.pi_apply, if_pos ht]
      exact zero_mem _))

/-- The value at a pole. -/
theorem poleAdele_of_notMem (v : V) {x : Place k K} (hx : t ∉ x.ring) :
    (poleAdele L t v : Place k K → V) x = v := by
  rw [poleAdele, LinearMap.codRestrict_apply, LinearMap.pi_apply, if_neg hx, LinearMap.id_apply]

/-- The value elsewhere. -/
theorem poleAdele_of_mem (v : V) {x : Place k K} (hx : t ∈ x.ring) :
    (poleAdele L t v : Place k K → V) x = 0 := by
  rw [poleAdele, LinearMap.codRestrict_apply, LinearMap.pi_apply, if_pos hx, LinearMap.zero_apply]

/-- The class of this adele. -/
def poleClass : V →ₗ[k] H1 L :=
  Submodule.mkQ _ ∘ₗ poleAdele L t

variable {L t} [Module K V] [IsScalarTower k K V]

/-- **Every class lives at the poles of `t`.** -/
theorem exists_poleClass_eq (hL : IsLatticeFamily L) (ht : Transcendental k t) (z : H1 L) :
    ∃ v : V, (∀ x : Place k K, t ∈ x.ring → t⁻¹ ∈ x.ring → v ∈ L x) ∧ poleClass L t v = z := by
  classical
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ z
  obtain ⟨u, hu⟩ := exists_forall_sub_mem_lattice hL ht a.2
  let b : Place k K → V := fun x ↦ if t ∈ x.ring then 0 else a.1 x - u
  have hb : b ∈ adeles L := (finite_setOf_notMem (k := k) t).subset fun x hx h ↦ hx (by
    simp only [b, if_pos h, zero_mem])
  obtain ⟨v, hv⟩ := exists_forall_sub_mem_lattice hL (fun h ↦ ht (inv_inv t ▸ h.inv)) hb
  refine ⟨v, fun x hx hx' ↦ by simpa only [b, if_pos hx, sub_zero] using hv x hx',
    (Submodule.Quotient.eq _).2 (Submodule.mem_comap.2 (Submodule.mem_sup.2
      ⟨poleAdele L t v - a + diag k K V u, mem_boundedAdeles.2 fun x ↦ ?_, -diag k K V u,
        neg_mem ⟨u, rfl⟩, add_neg_cancel_right _ _⟩))⟩
  rw [Pi.add_apply, Pi.sub_apply, diag_apply]
  by_cases hx : t ∈ x.ring
  · rw [poleAdele_of_mem L t v hx, zero_sub, neg_add_eq_sub]
    exact hu x hx
  · have h := hv x ((x.ring.mem_or_inv_mem t).resolve_left hx)
    simp only [b, if_neg hx] at h
    rw [poleAdele_of_notMem L t v hx, sub_add]
    exact h

end CurveField
