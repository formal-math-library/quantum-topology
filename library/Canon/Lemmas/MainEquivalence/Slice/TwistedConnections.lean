import Canon.Lemmas.MainEquivalence.Connected.FlatForms

/-!
# Twists of a connection and stable subspaces

Let a connection on a vector space over the function field of a smooth projective curve keep a
subspace. Add constant multiples of a regular form to the connection. All but finitely many of these
sums take no vector outside the subspace into it.

## Main results

* `CurveField.finite_setOf_exists_twist_mem`
-/

open Module
open KaehlerDifferential (D)
open scoped KaehlerDifferential

namespace CurveField

/-- **Few twists of a connection take a vector outside a stable subspace into it.** -/
theorem finite_setOf_exists_twist_mem {k F V : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    [Field F] [Algebra k F] [IsCurveField k F] [AddCommGroup V] [Module k V] [Module F V]
    [IsScalarTower k F V] [FiniteDimensional F V] {d : Derivation k F F} {y : F} (hy : d y = 1)
    {N : V →ₗ[k] V} (hN : ∀ (f : F) v, N (f • v) = d f • v + f • N v) {S : Submodule F V}
    (hS : ∀ v ∈ S, N v ∈ S) {f : F} (hf : f ≠ 0) (hf' : ∀ x, f • D k F y ∈ regularForms x) :
    {c : k | ∃ v ∉ S, N v + c • f • v ∈ S}.Finite := by
  have hd (g : F) : d.liftKaehlerDifferential (D k F g) = d g := d.liftKaehlerDifferential_comp_D g
  have hy0 : D k F y ≠ 0 := fun h ↦ by simpa [h, hy] using hd y
  have hD (g : F) : D k F g = d g • D k F y := by
    obtain ⟨a, ha⟩ := exists_smul_eq_of_ne_zero hy0 (D k F g)
    rw [← ha, ← hd g, ← ha, _root_.map_smul, hd, hy, smul_eq_mul, mul_one]
  let e := Submodule.Quotient.restrictScalarsEquiv k S
  let Q : (V ⧸ S) →ₗ[k] V ⧸ S :=
    e.toLinearMap ∘ₗ (S.restrictScalars k).mapQ (S.restrictScalars k) N hS ∘ₗ e.symm.toLinearMap
  let M : (V ⧸ S) →ₗ[k] Dual F (V ⧸ S) →ₗ[F] Ω[F⁄k] :=
    { toFun v := (Dual.eval F _ (Q v)).smulRight (D k F y)
      map_add' v w := LinearMap.ext fun φ ↦ by simp [add_smul]
      map_smul' c v := LinearMap.ext fun φ ↦ by simp }
  have hQ (v : V) : Q (S.mkQ v) = S.mkQ (N v) := rfl
  have hM (v φ) : M v φ = φ (Q v) • D k F y := rfl
  have h := finite_setOf_exists_horizontal (N := M) (fun g v φ ↦ ?_) (smul_ne_zero hf hy0) hf'
  · refine (h.preimage neg_injective.injOn).subset fun c ⟨v, hv, hc⟩ ↦
      ⟨S.mkQ v, fun h0 ↦ hv ((Submodule.Quotient.mk_eq_zero S).1 h0), fun φ ↦ ?_⟩
    have h0 : S.mkQ (N v) = -(c • f • S.mkQ v) :=
      eq_neg_of_add_eq_zero_left ((Submodule.Quotient.mk_eq_zero S).2 hc)
    rw [hM, hQ, h0, ← neg_smul, LinearMap.map_smul_of_tower, _root_.map_smul, smul_eq_mul,
      smul_assoc, mul_smul, smul_comm f]
  · obtain ⟨v, rfl⟩ := S.mkQ_surjective v
    rw [← _root_.map_smul, hM, hM, hQ, hQ, hN, hD g, map_add, _root_.map_smul, _root_.map_smul,
      map_add, _root_.map_smul, _root_.map_smul, add_smul, smul_assoc, smul_assoc, smul_comm (d g)]

end CurveField
