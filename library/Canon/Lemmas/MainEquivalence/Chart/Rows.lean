import Canon.Lemmas.ClassicalLanglands.BunG.Deformation.Unobstructed
import Canon.Lemmas.ClassicalLanglands.BunG.Frames.RowsBaseChange
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.AdjointRows

/-!
# The difference of two maps into a torsor over a thickening

Two maps from a torsor on a chart into a torsor over a square-zero thickening that agree modulo the
thickening differ by an adjoint row of the target. This row is a sum of multiples of rows of the
source, with coefficients in the ideal of the thickening.

## Main results

* `SatakeTheory.CoarseFunctor.exists_adjointDerivation_eq_sub`: the difference is an adjoint row.
* `SatakeTheory.CoarseFunctor.mem_closure_of_mapRows_eq_zero`: rows that vanish modulo an ideal.
-/

noncomputable section

open TensorProduct RightComodule RightComodule.IsAlgebraCoaction
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact adjointComodule antipode)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

variable (k H) in
/-- A matrix of the adjoint representation. -/
theorem exists_adjointMatrix [Algebra.FiniteType k H] :
    ∃ (r : ℕ) (b : Module.Basis (Fin r) k (PointDerivation k H)) (d : Fin r → Fin r → H),
      (∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j) ∧
        FDComod.IsComatrix (k := k) fun i j ↦ antipode k (d j i) :=
  let e := Module.finBasis k (adjointComodule k H)
  ⟨_, e, _, FDComod.coact_basis (adjointComodule k H) e,
    (FDComod.isComatrix_coeff (adjointComodule k H) e).transpose_antipode⟩

section Difference

variable {B B' B₀ : Type u} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] [CommRing B₀]
  [Algebra k B₀] {ψ : B →ₐ[k] B'} {π : B' →ₐ[k] B₀} {P : AffineTorsor k H B}
  {Q : AffineTorsor k H B'} {Q₀ : AffineTorsor k H B₀} [Algebra.FiniteType k H] {r : ℕ}
  {b : Module.Basis (Fin r) k (PointDerivation k H)} {d : Fin r → Fin r → H}
  (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

/-- The derivations of adjoint rows are linear over the base. -/
theorem adjointDerivation_smul_apply (x : B) (v : P.rows fun i j ↦ antipode k (d j i)) (a : P) :
    (adjointDerivation P hd (x • v)).1 a =
      algebraMap B P x * (adjointDerivation P hd v).1 a := by
  rw [adjointDerivation_apply, adjointDerivation_apply]
  induction P.coaction.coact a with
  | zero => simp
  | add y z hy hz => simp only [map_add, mul_add, hy, hz]
  | tmul y f =>
    have h : formOfRow b ((x • v : P.rows _) : Fin r → P) f =
        algebraMap B P x * formOfRow b (v : Fin r → P) f := by
      simp [formOfRow_apply, Finset.mul_sum, Algebra.smul_def, mul_left_comm]
    rw [formPairing_tmul, formPairing_tmul, h, mul_left_comm]

/-- Two maps into a torsor over a square-zero thickening that agree modulo the thickening differ by
an adjoint row that vanishes there. -/
theorem exists_adjointDerivation_eq_sub (q : AffineTorsor.Hom π Q Q₀) (hπ : Function.Surjective π)
    (hsq : RingHom.ker π.toRingHom ^ 2 = ⊥) {g₀ g₁ : AffineTorsor.Hom ψ P Q}
    (h : ∀ a, q.toAlgHom (g₀.toAlgHom a) = q.toAlgHom (g₁.toAlgHom a)) :
    ∃ w : Q.rows fun i j ↦ antipode k (d j i), q.mapRows w = 0 ∧
      ∀ a, g₁.toAlgHom a - g₀.toAlgHom a = (adjointDerivation Q hd w).1 (g₀.toAlgHom a) := by
  have hI := q.ker_sq_eq_bot hπ hsq
  obtain ⟨δ, hδ, -⟩ := g₀.existsUnique_twist hI g₁ fun a ↦
    (RingHom.sub_mem_ker_iff _).2 (h a).symm
  let η : adjointForms Q.coaction ⊤ := ⟨δ.1, δ.2.1, fun _ ↦ trivial, δ.2.2.2⟩
  obtain ⟨w, hw⟩ := (adjointDerivation Q hd).surjective
    ⟨_, formDerivation_mem_verticalDerivations η⟩
  have hw (a : Q) : (adjointDerivation Q hd w).1 a = AffineTorsor.formDerivation δ a := by
    rw [hw]
    rfl
  refine ⟨w, (adjointDerivation Q₀ hd).injective (Subtype.ext (LinearMap.ext fun x ↦ ?_)),
    fun a ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := q.surjective hπ x
    rw [← apply_adjointDerivation, hw, map_zero]
    exact AffineTorsor.formDerivation_apply_mem δ a
  · rw [hw, ← hδ, ← AffineTorsor.Hom.id_twist_apply, AffineTorsor.id_twist_apply_eq,
      add_sub_cancel_left]

end Difference

section Rows

attribute [local instance] AffineTorsor.rowsModule

variable {R B B₀ A : Type u} [CommRing R] [Algebra k R] [CommRing B] [Algebra k B] [CommRing B₀]
  [Algebra k B₀] [CommRing A] [Algebra k A] {φ : R →ₐ[k] B} {π : B →ₐ[k] B₀}
  {P : AffineTorsor k H (R ⊗[k] A)} {Q : AffineTorsor k H (B ⊗[k] A)}
  {Q₀ : AffineTorsor k H (B₀ ⊗[k] A)} {n : ℕ} {c : Fin n → Fin n → H}

/-- Rows over a chart that vanish modulo an ideal of the parameters are sums of multiples of rows
of a torsor that maps to the torsor. -/
theorem mem_closure_of_mapRows_eq_zero (hc : FDComod.IsComatrix (k := k) c)
    (q : AffineTorsor.Hom (Algebra.TensorProduct.map π (AlgHom.id k A)) Q Q₀)
    (hπ : Function.Surjective π)
    (g : AffineTorsor.Hom (Algebra.TensorProduct.map φ (AlgHom.id k A)) P Q) {w : Q.rows c}
    (hw : q.mapRows w = 0) :
    w ∈ AddSubmonoid.closure
      {x | ∃ (i : B) (v : P.rows c), π i = 0 ∧ (i ⊗ₜ[k] (1 : A)) • g.mapRows v = x} := by
  let : Algebra B B₀ := π.toRingHom.toAlgebra
  let : Algebra R B := φ.toRingHom.toAlgebra
  have : IsScalarTower k B B₀ := .of_algebraMap_eq fun c ↦ (π.commutes c).symm
  have : IsScalarTower k R B := .of_algebraMap_eq fun c ↦ (φ.commutes c).symm
  obtain ⟨e, he⟩ : ∃ e : B₀ ⊗[B] Q.rows c ≃ₗ[B₀] Q₀.rows c,
      ∀ s v, e (s ⊗ₜ v) = (s ⊗ₜ[k] (1 : A)) • q.mapRows v :=
    AffineTorsor.Hom.exists_rowsEquiv (f := q) hc
  obtain ⟨e', he'⟩ : ∃ e : B ⊗[R] P.rows c ≃ₗ[B] Q.rows c,
      ∀ s v, e (s ⊗ₜ v) = (s ⊗ₜ[k] (1 : A)) • g.mapRows v :=
    AffineTorsor.Hom.exists_rowsEquiv (f := g) hc
  have h₁ : (1 : B₀) ⊗ₜ[B] w = 0 := e.injective <| by
    rw [he, map_zero, hw, smul_zero]
  have h₂ : w ∈ RingHom.ker (algebraMap B B₀) • (⊤ : Submodule B (Q.rows c)) := by
    let a : B₀ →ₐ[B] B ⧸ RingHom.ker (Algebra.ofId B B₀) :=
      (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId B B₀) hπ).symm
    have h₃ := congrArg (a.toLinearMap.rTensor (Q.rows c)) h₁
    rw [LinearMap.rTensor_tmul, map_zero, AlgHom.toLinearMap_apply, map_one] at h₃
    exact (LinearMap.ker_tensorProductMk (Q := Q.rows c)
      (I := RingHom.ker (Algebra.ofId B B₀))).le h₃
  have := Q.isScalarTower_rows (c := c)
  refine Submodule.smul_induction_on h₂ (fun i hi x hx ↦ ?_) fun x y ↦ add_mem
  clear hx
  obtain ⟨t, rfl⟩ := e'.surjective x
  induction t with
  | zero => simp
  | add x y hx hy => rw [map_add, smul_add]; exact add_mem hx hy
  | tmul s v =>
    refine AddSubmonoid.subset_closure ⟨i * s, v, ?_, ?_⟩
    · rw [map_mul, show π i = 0 from hi, zero_mul]
    · rw [he', ← algebraMap_smul (B ⊗[k] A) i, smul_smul]
      simp only [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one]

end Rows

end SatakeTheory.CoarseFunctor
