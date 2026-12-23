import Mathlib.Algebra.Exact.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Trace

/-!
# Traces along chains of invariant subspaces

The trace is additive on short exact sequences, so along a finite chain of submodules of a module
over an algebra the trace of an element of the algebra is the sum of its traces on the successive
quotients.
-/

noncomputable section

namespace LinearMap

/-- The trace is additive on short exact sequences. -/
theorem trace_eq_add_of_exact_o {k : Type*} [Field k] {U V W : Type*} [AddCommGroup U]
    [AddCommGroup V] [AddCommGroup W] [Module k U] [Module k V] [Module k W]
    [FiniteDimensional k U] [FiniteDimensional k V] [FiniteDimensional k W] {a : U →ₗ[k] V}
    {b : V →ₗ[k] W} (ha : Function.Injective a) (hb : Function.Surjective b)
    (hab : Function.Exact a b) (u : U →ₗ[k] U) (v : V →ₗ[k] V) (w : W →ₗ[k] W)
    (hu : v ∘ₗ a = a ∘ₗ u) (hw : b ∘ₗ v = w ∘ₗ b) :
    LinearMap.trace k V v = LinearMap.trace k U u + LinearMap.trace k W w := by
  obtain ⟨r, hr⟩ := a.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 ha)
  obtain ⟨s, hs⟩ := b.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hb)
  let s' : W →ₗ[k] V := s - a ∘ₗ r ∘ₗ s
  have hr' : ∀ x, r (a x) = x := LinearMap.congr_fun hr
  have hba : ∀ x, b (a x) = 0 := hab.apply_apply_eq_zero
  have hbs : b ∘ₗ s' = LinearMap.id := LinearMap.ext fun x => by
    simp [s', hba, show b (s x) = x from LinearMap.congr_fun hs x]
  have hid : a ∘ₗ r + s' ∘ₗ b = LinearMap.id := LinearMap.ext fun x => by
    obtain ⟨y, hy⟩ := (hab (x - s' (b x))).1 (by
      rw [map_sub, show b (s' (b x)) = b x from LinearMap.congr_fun hbs _, sub_self])
    have h0 : r (s' (b x)) = 0 := by simp [s', hr']
    have h1 : r x = y := by
      have := congrArg r hy
      rwa [map_sub, h0, sub_zero, hr', eq_comm] at this
    simp [h1, hy]
  calc LinearMap.trace k V v
      = LinearMap.trace k V ((v ∘ₗ a) ∘ₗ r) + LinearMap.trace k V ((v ∘ₗ s') ∘ₗ b) := by
        rw [← map_add, LinearMap.comp_assoc, LinearMap.comp_assoc, ← LinearMap.comp_add, hid,
          LinearMap.comp_id]
    _ = LinearMap.trace k U u + LinearMap.trace k W w := by
        rw [← LinearMap.trace_comp_comm' (f := v ∘ₗ a) (g := r),
          ← LinearMap.trace_comp_comm' (f := v ∘ₗ s') (g := b), hu, ← LinearMap.comp_assoc, hr,
          ← LinearMap.comp_assoc, hw, LinearMap.comp_assoc, hbs, LinearMap.id_comp,
          LinearMap.comp_id]

end LinearMap

namespace Submodule

/-- The trace of an algebra element is additive on short exact sequences of modules. -/
theorem trace_lsmul_eq_add_of_exact {k R U V W : Type*} [Field k] [Ring R] [Algebra k R]
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [Module k U] [Module k V] [Module k W]
    [Module R U] [Module R V] [Module R W] [IsScalarTower k R U] [IsScalarTower k R V]
    [IsScalarTower k R W] [FiniteDimensional k U] [FiniteDimensional k V] [FiniteDimensional k W]
    (g : R) (a : U →ₗ[R] V) (b : V →ₗ[R] W) (ha : Function.Injective a)
    (hb : Function.Surjective b) (hab : Function.Exact a b) :
    LinearMap.trace k V (Algebra.lsmul k k V g) =
      LinearMap.trace k U (Algebra.lsmul k k U g) + LinearMap.trace k W (Algebra.lsmul k k W g) :=
  LinearMap.trace_eq_add_of_exact_o (a := a.restrictScalars k) (b := b.restrictScalars k) ha hb hab
    _ _ _ (LinearMap.ext fun x => (a.map_smul g x).symm) (LinearMap.ext fun x => b.map_smul g x)

variable {k R V : Type*} [Field k] [Ring R] [Algebra k R] [AddCommGroup V] [Module k V]
  [Module R V] [IsScalarTower k R V] [FiniteDimensional k V]

/-- The trace of an algebra element on a submodule is the sum of its traces on a smaller one and on
the quotient. -/
theorem trace_lsmul_eq_add_quotient (g : R) {p q : Submodule R V} (h : p ≤ q) :
    LinearMap.trace k q (Algebra.lsmul k k q g) =
      LinearMap.trace k p (Algebra.lsmul k k p g) +
        LinearMap.trace k (↥q ⧸ p.submoduleOf q) (Algebra.lsmul k k (↥q ⧸ p.submoduleOf q) g) := by
  have : ∀ r : Submodule R V, FiniteDimensional k r := fun r =>
    Module.Finite.of_injective (r.subtype.restrictScalars k) r.injective_subtype
  refine trace_lsmul_eq_add_of_exact g (inclusion h) (p.submoduleOf q).mkQ (inclusion_injective h)
    (mkQ_surjective _) (LinearMap.exact_iff.2 ?_)
  rw [ker_mkQ, range_inclusion, submoduleOf]

/-- The trace of an algebra element on the top of a chain of submodules is the sum of its traces
on the successive quotients. -/
theorem trace_lsmul_eq_sum_of_chain (g : R) {m : ℕ} (S : Fin (m + 1) → Submodule R V)
    (h0 : S 0 = ⊥) (htop : S (Fin.last m) = ⊤) (hle : ∀ j : Fin m, S j.castSucc ≤ S j.succ) :
    LinearMap.trace k V (Algebra.lsmul k k V g) =
      ∑ j : Fin m, LinearMap.trace k (↥(S j.succ) ⧸ (S j.castSucc).submoduleOf (S j.succ))
        (Algebra.lsmul k k (↥(S j.succ) ⧸ (S j.castSucc).submoduleOf (S j.succ)) g) := by
  have : ∀ p : Submodule R V, FiniteDimensional k p := fun p =>
    Module.Finite.of_injective (p.subtype.restrictScalars k) p.injective_subtype
  let t : Fin (m + 1) → k := fun i => LinearMap.trace k (S i) (Algebra.lsmul k k (S i) g)
  have ht0 : t 0 = 0 := by
    have : Subsingleton (S 0) := by rw [h0]; infer_instance
    simp [t, Subsingleton.elim (Algebra.lsmul k k (S 0) g) 0]
  have ht : t (Fin.last m) = LinearMap.trace k V (Algebra.lsmul k k V g) := by
    let e : S (Fin.last m) ≃ₗ[k] V :=
      ((LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv).restrictScalars k
    show LinearMap.trace k (S (Fin.last m)) (Algebra.lsmul k k (S (Fin.last m)) g) = _
    rw [← LinearMap.trace_conj' (Algebra.lsmul k k (S (Fin.last m)) g) e]
    congr 1
  have hstep : ∀ j : Fin m, LinearMap.trace k (↥(S j.succ) ⧸ (S j.castSucc).submoduleOf (S j.succ))
      (Algebra.lsmul k k (↥(S j.succ) ⧸ (S j.castSucc).submoduleOf (S j.succ)) g) =
      t j.succ - t j.castSucc := fun j =>
    eq_sub_of_add_eq' (trace_lsmul_eq_add_quotient g (hle j)).symm
  simp only [hstep, Finset.sum_sub_distrib, ← ht]
  rw [eq_sub_iff_add_eq, add_comm, ← Fin.sum_univ_castSucc, Fin.sum_univ_succ, ht0, zero_add]

end Submodule

end
