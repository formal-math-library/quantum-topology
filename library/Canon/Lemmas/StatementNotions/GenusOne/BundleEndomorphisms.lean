/-
Endomorphisms of a bundle on the charts of a projective scheme come from a symmetric order.
-/
import Canon.Lemmas.StatementNotions.GenusOne.GlobalTraces
import Canon.Lemmas.StatementNotions.GenusOne.SymmetricOrder
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Endomorphisms of a bundle and symmetric orders

Lemmas only: let `F` be a symmetric algebra over a factorial ring `R` whose centre contains the
invariants `A` of a reflection group on `K`. Then `F ⊗[A] K` is a symmetric algebra over `R`, too.
If it acts on a bundle over a projective scheme over `R`, gives all endomorphisms at the generic
point, and if the integral functions come from `R` and `K`, then it gives all endomorphisms of the
bundle.

## Main results

* `StatementNotions.GenusOne.exists_symmetricForm_tensor`: the form on `F ⊗[A] K`.
* `StatementNotions.GenusOne.existsUnique_eq_sum_smul`: the endomorphisms of the bundle.
-/

open Module
open scoped TensorProduct

namespace StatementNotions.GenusOne

/-- **Symmetric forms and extensions of the centre**: if `F` has a symmetric perfect form over `R`
and `K` has dual families for a form with values in `A`, then `F ⊗[A] K` has a symmetric perfect
form over `R`. -/
theorem exists_symmetricForm_tensor {A K R F : Type*} [CommRing A] [CommRing K] [Algebra A K]
    [CommRing R] [Ring F] [Algebra A F] [Algebra R F] [SMulCommClass A R F] {τ : F →ₗ[R] R}
    (hsymm : ∀ a b, τ (a * b) = τ (b * a))
    (hτ : ∀ f : F →ₗ[R] R, ∃! c : F, ∀ b, f b = τ (b * c)) {φ : K →ₗ[A] A} {n : ℕ}
    {e e' : Fin n → K} (he : ∀ x, x = ∑ i, φ (x * e' i) • e i) :
    ∃ σ : F ⊗[A] K →ₗ[R] R, (∀ a b : F ⊗[A] K, σ (a * b) = σ (b * a)) ∧
      ∀ f : F ⊗[A] K →ₗ[R] R, ∃! c, ∀ b, f b = σ (b * c) := by
  let Ψ : F ⊗[A] K →ₗ[F] F := TensorProduct.AlgebraTensorModule.lift
    (LinearMap.toSpanSingleton F (K →ₗ[A] F) (Algebra.linearMap A F ∘ₗ φ))
  have hΨ (x : F) (k : K) : Ψ (x ⊗ₜ k) = x * algebraMap A F (φ k) := rfl
  have hy (y : F ⊗[A] K) : ∑ i, Ψ (y * 1 ⊗ₜ e' i) ⊗ₜ e i = y := by
    induction y with
    | zero => simp
    | add y y' h h' =>
      nth_rw 2 [← h]
      nth_rw 2 [← h']
      simp only [add_mul, map_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
    | tmul x k =>
      nth_rw 2 [he k]
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Algebra.TensorProduct.tmul_mul_tmul, hΨ, mul_one, ← Algebra.commutes, ← Algebra.smul_def,
        TensorProduct.smul_tmul]
  have hc (y : F ⊗[A] K) (c : F) : Ψ (y * c ⊗ₜ 1) = Ψ y * c := by
    induction y with
    | zero => simp
    | add y y' h h' => rw [add_mul, map_add, map_add, add_mul, h, h']
    | tmul x k =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, hΨ, hΨ, mul_one, mul_assoc, mul_assoc,
        Algebra.commutes]
  have hs (a b : F ⊗[A] K) : τ (Ψ (a * b)) = τ (Ψ (b * a)) := by
    induction a with
    | zero => simp
    | add a a' h h' => rw [add_mul, mul_add, map_add, map_add, map_add, map_add, h, h']
    | tmul x k =>
      induction b with
      | zero => simp
      | add b b' h h' => rw [add_mul, mul_add, map_add, map_add, map_add, map_add, h, h']
      | tmul x' k' =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, hΨ, hΨ,
          mul_assoc, hsymm, mul_assoc, mul_assoc, ← Algebra.commutes, mul_comm k]
  refine ⟨τ ∘ₗ Ψ.restrictScalars R, hs, fun f ↦ ?_⟩
  let m (k : K) : F →ₗ[R] F ⊗[A] K :=
    { toFun := fun x ↦ x ⊗ₜ k
      map_add' := fun x y ↦ TensorProduct.add_tmul x y _
      map_smul' := fun r x ↦ rfl }
  choose c hc' using fun i ↦ (hτ (f ∘ₗ m (e i))).exists
  have hf (b : F ⊗[A] K) : f b = τ (Ψ (b * ∑ i, c i ⊗ₜ e' i)) := by
    nth_rw 1 [← hy b]
    rw [map_sum, Finset.mul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ (hc' i _).trans ?_
    rw [← hc, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  refine ⟨_, hf, fun c' h ↦ ?_⟩
  rw [← hy c', ← hy (∑ i, c i ⊗ₜ e' i)]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (· ⊗ₜ e i) ?_
  have key (y : F ⊗[A] K) (x : F) : τ (x * Ψ (y * 1 ⊗ₜ e' i)) = τ (Ψ (x ⊗ₜ e' i * y)) := by
    rw [hsymm, ← hc, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, hs]
  refine (hτ (f ∘ₗ m (e' i))).unique (fun x ↦ ?_) fun x ↦ ?_
  · rw [key]
    exact h _
  · rw [key]
    exact hf _

/-- **The endomorphisms of a bundle come from a symmetric order.** The algebra `F` has a symmetric
perfect form `τ` over `R` and acts on the generic fibre `V` of a bundle with the lattices `C i` on
the charts `x i ≠ 0` of a projective scheme over `R`. If `F` and `K` give all endomorphisms of `V`,
up to elements of `R`, and if the functions that are integral over `R` are sums of products of
elements of `R` and `K`, then each endomorphism of `V` that keeps all lattices is a combination of
the basis `e` of `K` with unique coefficients in `F`. -/
theorem existsUnique_eq_sum_smul {A K R L F V ι : Type*} [CommRing A] [CommRing K] [Algebra A K]
    [CommRing R] [IsDomain R] [Field L] [Algebra R L] [FaithfulSMul R L] [Algebra K L] [Ring F]
    [Algebra A F] [Algebra R F] [AddCommGroup V] [Module L V] [FiniteDimensional L V] [Finite ι]
    (hn : IsUnit (finrank L V : R)) {τ : F →ₗ[R] R} (hsymm : ∀ a b, τ (a * b) = τ (b * a))
    (hτ : ∀ f : F →ₗ[R] R, ∃! c : F, ∀ b, f b = τ (b * c)) {φ : K →ₗ[A] A} {n : ℕ}
    (e : Basis (Fin n) A K) {e' : Fin n → K} (he : ∀ x, x = ∑ i, φ (x * e' i) • e i)
    (ρ : F →+* Module.End L V) (hR : ∀ r, ρ (algebraMap R F r) = algebraMap R L r • 1)
    (hA : ∀ a, ρ (algebraMap A F a) = algebraMap K L (algebraMap A K a) • 1)
    (hinj : ∀ a : Fin n → F, ∑ j, algebraMap K L (e j) • ρ (a j) = 0 → a = 0)
    (hspan : ∀ g : Module.End L V, ∃ r : R, r ≠ 0 ∧ ∃ a : Fin n → F,
      ∑ j, algebraMap K L (e j) • ρ (a j) = algebraMap R L r • g)
    (hint : ∀ u : L, IsIntegral R u → ∃ (m : ℕ) (c : Fin m → R) (k : Fin m → K),
      u = ∑ i, algebraMap R L (c i) * algebraMap K L (k i))
    {x : ι → L} (hx : x ≠ 0) (C : ∀ i, Submodule (chartRing R x i) V)
    (hC : ∀ i, x i ≠ 0 → (C i).FG) (hCV : ∀ i, x i ≠ 0 → Submodule.span L (C i : Set V) = ⊤)
    (hF : ∀ i, x i ≠ 0 → ∀ f, ∀ v ∈ C i, ρ f v ∈ C i)
    (hK : ∀ i, x i ≠ 0 → ∀ k, ∀ v ∈ C i, algebraMap K L k • v ∈ C i)
    {g : Module.End L V} (hg : ∀ i, x i ≠ 0 → ∀ v ∈ C i, g v ∈ C i) :
    ∃! a : Fin n → F, g = ∑ j, algebraMap K L (e j) • ρ (a j) := by
  have : SMulCommClass A R F := ⟨fun a r f ↦ by
    simp only [Algebra.smul_def, ← mul_assoc, Algebra.commutes a (algebraMap R F r)]⟩
  obtain ⟨σ, hσ, hσ'⟩ := exists_symmetricForm_tensor hsymm hτ he
  -- the action of `F ⊗[A] K`
  let _ : Algebra A (Module.End L V) := ((algebraMap L (Module.End L V)).comp
    ((algebraMap K L).comp (algebraMap A K))).toAlgebra' fun a g ↦
      Algebra.commutes (algebraMap K L (algebraMap A K a)) g
  let α : F →ₐ[A] Module.End L V := { ρ with commutes' := fun a ↦ hA a }
  let β : K →ₐ[A] Module.End L V :=
    { (algebraMap L (Module.End L V)).comp (algebraMap K L) with commutes' := fun a ↦ rfl }
  let ρ' : F ⊗[A] K →ₐ[A] Module.End L V := Algebra.TensorProduct.lift α β fun f k ↦
    (Algebra.commutes (algebraMap K L k) (ρ f)).symm
  have hρ' (f : F) (k : K) : ρ' (f ⊗ₜ k) = algebraMap K L k • ρ f :=
    (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans
      ((Algebra.commutes (algebraMap K L k) (ρ f)).symm.trans (Algebra.smul_def _ _).symm)
  have hρ (a : Fin n → F) : ρ' (∑ j, a j ⊗ₜ e j) = ∑ j, algebraMap K L (e j) • ρ (a j) := by
    simp only [map_sum, hρ']
  have hy (y : F ⊗[A] K) : ∃ a : Fin n → F, ∑ j, a j ⊗ₜ e j = y := by
    refine ⟨(Algebra.TensorProduct.basis F e).repr y, ?_⟩
    nth_rw 2 [← (Algebra.TensorProduct.basis F e).sum_repr y]
    simp only [Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  obtain ⟨y, hy'⟩ := mem_range_of_isIntegral_trace hn σ hσ hσ' (ρ' : F ⊗[A] K →+* Module.End L V)
    ((injective_iff_map_eq_zero _).2 fun y h ↦ by
      obtain ⟨a, rfl⟩ := hy y
      rw [hinj a ((hρ a).symm.trans h)]
      simp)
    (fun r y ↦ by
      obtain ⟨a, rfl⟩ := hy y
      have h (f : F) : ρ (r • f) = algebraMap R L r • ρ f := by
        rw [Algebra.smul_def, map_mul, hR, smul_one_mul]
      simp only [Finset.smul_sum, TensorProduct.smul_tmul', RingHom.coe_coe, map_sum, hρ', h,
        smul_comm (algebraMap R L r)])
    (fun g ↦ by
      obtain ⟨r, hr, a, ha⟩ := hspan g
      exact ⟨r, hr, _, (hρ a).trans ha⟩)
    (fun u hu ↦ by
      obtain ⟨m, c, k, rfl⟩ := hint u hu
      refine ⟨∑ i, algebraMap R F (c i) ⊗ₜ k i, ?_⟩
      simp only [RingHom.coe_coe, map_sum, hρ', hR, smul_smul, Finset.sum_smul, mul_comm])
    fun y ↦ isIntegral_trace_of_forall_chart hx C hC hCV fun i hi v hv ↦ hg i hi _ <| by
      obtain ⟨a, rfl⟩ := hy y
      rw [RingHom.coe_coe, hρ, LinearMap.sum_apply]
      exact (C i).sum_mem fun j _ ↦ hK i hi _ _ (hF i hi _ v hv)
  obtain ⟨a, rfl⟩ := hy y
  refine ⟨a, hy'.symm.trans (hρ a), fun a' h ↦ sub_eq_zero.1 (hinj _ ?_)⟩
  simp only [Pi.sub_apply, map_sub, smul_sub, Finset.sum_sub_distrib]
  rw [← h, ← hρ, sub_eq_zero]
  exact hy'.symm

end StatementNotions.GenusOne
