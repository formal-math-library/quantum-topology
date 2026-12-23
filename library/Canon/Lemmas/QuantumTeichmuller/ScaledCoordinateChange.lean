import Canon.Lemmas.QuantumTeichmuller.CoordinateChangeFamily
import Canon.Lemmas.QuantumTeichmuller.InnerGenerators

/-!
# Rescaling the generators of a family of coordinate changes

The composition law and the rule on re-indexings do not determine the Chekhov–Fock coordinate
changes: the automorphisms that multiply every generator of the fraction algebra of a
triangulation by a fixed unit `c` of the ground ring commute with the re-indexings, so that a
family conjugated by them still obeys the two laws, while on a diagonal exchange it sends the
generator of the new diagonal to `c⁻² • (Y i)⁻¹`.

## Main results

* `Skein.QuantumTorus.scaleEquiv`: the automorphism `e a ↦ χ a • e a` of a quantum torus, for a
  character `χ` of the lattice.
* `FareySet.IdealTriangulation.IsCoordinateChange.exists_scaled`: the conjugated family.
-/

namespace Skein

namespace QuantumTorus

variable {R : Type*} [CommRing R] {q : Rˣ} {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}

/-- The endomorphism of the quantum torus that multiplies the generator `e a` by the value
`χ a` of a character `χ` of the lattice. -/
noncomputable def scaleHom (χ : Λ → Rˣ) (hχ : ∀ a b, χ (a + b) = χ a * χ b) :
    QuantumTorus R q ω →ₐ[R] QuantumTorus R q ω :=
  lift (fun a => (χ a : R) • e q ω a)
    (fun a b => by
      rw [smul_mul_smul_comm, e_mul_e, hχ, Units.val_mul, smul_smul, smul_smul, mul_comm])
    (by
      have h1 : χ 0 = 1 := by
        have h := hχ 0 0
        rw [add_zero] at h
        exact (mul_eq_left (a := χ 0)).1 h.symm
      rw [h1, Units.val_one, one_smul, e_zero])

/-- The rescaling endomorphism on a generator. -/
theorem scaleHom_e (χ : Λ → Rˣ) (hχ : ∀ a b, χ (a + b) = χ a * χ b) (a : Λ) :
    scaleHom (q := q) (ω := ω) χ hχ (e q ω a) = (χ a : R) • e q ω a :=
  lift_e _ _ _ a

/-- The automorphism of the quantum torus that multiplies the generator `e a` by the value
`χ a` of a character `χ` of the lattice. -/
noncomputable def scaleEquiv (χ : Λ → Rˣ) (hχ : ∀ a b, χ (a + b) = χ a * χ b) :
    QuantumTorus R q ω ≃ₐ[R] QuantumTorus R q ω :=
  AlgEquiv.ofAlgHom (scaleHom χ hχ)
    (scaleHom (fun a => (χ a)⁻¹) fun a b => by rw [hχ, mul_inv])
    (algHom_ext fun a => by
      rw [AlgHom.comp_apply, scaleHom_e, map_smul, scaleHom_e, smul_smul, AlgHom.id_apply,
        Units.inv_mul, one_smul])
    (algHom_ext fun a => by
      rw [AlgHom.comp_apply, scaleHom_e, map_smul, scaleHom_e, smul_smul, AlgHom.id_apply,
        Units.mul_inv, one_smul])

/-- The rescaling automorphism on a generator. -/
theorem scaleEquiv_e (χ : Λ → Rˣ) (hχ : ∀ a b, χ (a + b) = χ a * χ b) (a : Λ) :
    scaleEquiv (q := q) (ω := ω) χ hχ (e q ω a) = (χ a : R) • e q ω a :=
  scaleHom_e χ hχ a

end QuantumTorus

end Skein

namespace FareySet

namespace IdealTriangulation

open Skein.QuantumTorus

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*}
  [CommRing R] [IsDomain R] {κ : Rˣ}
  {Θ : ∀ T T' : IdealTriangulation G p cusp ι,
    T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ}

/-- The fraction algebra on the inner edges of a triangulation has an automorphism that
multiplies every generator by a given unit `c` of the ground ring. -/
theorem exists_algEquiv_apply_innerFractionGen_eq_smul (T : IdealTriangulation G p cusp ι)
    (κ c : Rˣ) :
    ∃ A : T.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ,
      ∀ (i : ι) (hi : T.IsInnerEdge i),
        A (T.innerFractionGen κ i hi) = (c : R) • T.innerFractionGen κ i hi := by
  have hχ : ∀ a b : {i : ι // T.IsInnerEdge i} → ℤ,
      c ^ (∑ i, T.innerExtend (a + b) i) =
        c ^ (∑ i, T.innerExtend a i) * c ^ (∑ i, T.innerExtend b i) := by
    intro a b
    rw [map_add, ← zpow_add, ← Finset.sum_add_distrib]
    rfl
  refine ⟨FractionField.congr (scaleEquiv (q := κ) (ω := T.edgeFormInner)
    (fun a => c ^ (∑ i, T.innerExtend a i)) hχ), fun i hi => ?_⟩
  change FractionField.congr _ (toFractionField κ T.edgeFormInner
    (e κ T.edgeFormInner (Pi.single ⟨i, hi⟩ 1))) = (c : R) • toFractionField κ T.edgeFormInner
    (e κ T.edgeFormInner (Pi.single ⟨i, hi⟩ 1))
  rw [FractionField.congr_toFractionField, scaleEquiv_e, map_smul, innerExtend_single,
    Finset.sum_pi_single', if_pos (Finset.mem_univ i), zpow_one]

/-- In the fraction algebra of a triangulation with an inner edge, a multiple of a nonzero
element by a scalar other than `1` is not that element: the ground ring embeds. -/
theorem smul_ne_self (κ : Rˣ) (T : IdealTriangulation G p cusp ι) (i : ι)
    (hi : T.IsInnerEdge i) {r : R} (hr : r ≠ 1) {w : T.InnerFractionAlgebra R κ} (hw : w ≠ 0) :
    r • w ≠ w := by
  intro h
  have h1 : r • (1 : T.InnerFractionAlgebra R κ) = 1 := by
    have h2 := congrArg (fun x => x * w⁻¹) h
    simpa only [smul_mul_assoc, mul_inv_cancel₀ hw] using h2
  have h3 : (r - 1) • (1 : T.InnerFractionAlgebra R κ) + (0 : R) • T.innerFractionGen κ i hi +
      (0 : R) • T.innerFractionGen κ i hi ^ 2 = 0 := by
    rw [sub_smul, h1, one_smul, sub_self, zero_smul, zero_smul, add_zero, add_zero]
  exact hr (sub_eq_zero.1 (innerFractionGen_quadratic κ T i hi _ _ _ h3).1)

/-- A multiple of the inverse of the generator of an inner edge by a scalar other than `1` is
not that inverse. -/
theorem smul_inv_innerFractionGen_ne (κ : Rˣ) (T : IdealTriangulation G p cusp ι) (i : ι)
    (hi : T.IsInnerEdge i) {r : R} (hr : r ≠ 1) :
    r • (T.innerFractionGen κ i hi)⁻¹ ≠ (T.innerFractionGen κ i hi)⁻¹ :=
  smul_ne_self κ T i hi hr (inv_ne_zero (innerFractionGen_ne_zero κ T i hi))

/-- **The composition law and the rule on re-indexings do not determine the coordinate
changes.** A family of Chekhov–Fock coordinate changes, conjugated by the automorphisms that
multiply every generator by a unit `c`, is still the identity on each triangulation, compatible
with composition and equal to the matching of the generators on every re-indexing; on a diagonal
exchange in the edge `i` it sends the generator of `i` to `c⁻¹ * c⁻¹` times the inverse of the
generator of `i`. -/
theorem IsCoordinateChange.exists_scaled (hΘ : IsCoordinateChange κ Θ) (c : Rˣ) :
    ∃ Θ' : ∀ T T' : IdealTriangulation G p cusp ι,
      T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ,
      (∀ (T : IdealTriangulation G p cusp ι) (x : T.InnerFractionAlgebra R κ), Θ' T T x = x) ∧
      (∀ (T T' T'' : IdealTriangulation G p cusp ι) (x : T''.InnerFractionAlgebra R κ),
        Θ' T T'' x = Θ' T T' (Θ' T' T'' x)) ∧
      (∀ (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) (i : ι)
        (hi : T.IsInnerEdge (α i)) (hi' : (T.reindex α).IsInnerEdge i),
        Θ' T (T.reindex α) ((T.reindex α).innerFractionGen κ i hi') =
          T.innerFractionGen κ (α i) hi) ∧
      ∀ (T T' : IdealTriangulation G p cusp ι) (i : ι) (hi : T.IsInnerEdge i)
        (hi' : T'.IsInnerEdge i), T.IsFlip T' i →
        Θ' T T' (T'.innerFractionGen κ i hi') =
          ((c⁻¹ * c⁻¹ : Rˣ) : R) • (T.innerFractionGen κ i hi)⁻¹ := by
  choose A hA using fun T : IdealTriangulation G p cusp ι =>
    exists_algEquiv_apply_innerFractionGen_eq_smul (R := R) T κ c
  have hA' : ∀ (T : IdealTriangulation G p cusp ι) (i : ι) (hi : T.IsInnerEdge i),
      (A T).symm (T.innerFractionGen κ i hi) = ((c⁻¹ : Rˣ) : R) • T.innerFractionGen κ i hi := by
    intro T i hi
    apply (A T).injective
    rw [AlgEquiv.apply_symm_apply, map_smul, hA, smul_smul, Units.inv_mul, one_smul]
  refine ⟨fun T T' => (A T').symm.trans ((Θ T T').trans (A T)), fun T x => ?_,
    fun T T' T'' x => ?_, fun T α i hi hi' => ?_, fun T T' i hi hi' hf => ?_⟩
  · change A T (Θ T T ((A T).symm x)) = x
    rw [hΘ.1, AlgEquiv.apply_symm_apply]
  · change A T (Θ T T'' ((A T'').symm x)) =
      A T (Θ T T' ((A T').symm (A T' (Θ T' T'' ((A T'').symm x)))))
    rw [AlgEquiv.symm_apply_apply, ← hΘ.2.1]
  · change A T (Θ T (T.reindex α) ((A (T.reindex α)).symm
      ((T.reindex α).innerFractionGen κ i hi'))) = _
    rw [hA', map_smul, hΘ.2.2.1 T α i hi hi', map_smul, hA, smul_smul, Units.inv_mul, one_smul]
  · change A T (Θ T T' ((A T').symm (T'.innerFractionGen κ i hi'))) = _
    have h : ((c : R) • T.innerFractionGen κ i hi)⁻¹ =
        ((c⁻¹ : Rˣ) : R) • (T.innerFractionGen κ i hi)⁻¹ := by
      refine inv_eq_of_mul_eq_one_right ?_
      rw [smul_mul_smul_comm, Units.mul_inv, one_smul,
        mul_inv_cancel₀ (innerFractionGen_ne_zero κ T i hi)]
    rw [hA', map_smul, (hΘ.2.2.2 T T' i hi hi' hf).1, map_smul, map_inv₀, hA, h, smul_smul,
      Units.val_mul]

end IdealTriangulation

end FareySet
