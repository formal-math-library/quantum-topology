import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Smooth functions on topological groups

The smooth functions on a topological group with values in a topological vector space, in a form
that covers real Lie groups (`C^∞` functions) and totally disconnected groups (functions invariant
under an open subgroup) alike, and the projective tensor product of topological vector spaces.
-/

noncomputable section

open scoped Topology ContDiff

namespace ComplementaryLemmas

section SmoothFunction

variable {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]
  [TopologicalSpace V]

/-- Smooth functions `f` on a topological group `G` with values in a topological vector space `V`:
`l(f(g X₁(t₁) ⋯ Xₙ(tₙ)))` is `C^∞` in `(t₁, …, tₙ)` for all continuous one-parameter subgroups `Xᵢ`
of `G` and all continuous linear forms `l` on `V`, and `f(g k) = f(g)` for all `k` in sufficiently
small subgroups of `G`. On `GL(n, ℝ)` these are the `C^∞` functions, and on `GL(n)` over a
non-archimedean local field the functions that are invariant under an open subgroup. -/
def IsSmoothFunction (f : G → V) : Prop :=
  (∀ (n : ℕ) (X : Fin n → Multiplicative ℝ →ₜ* G) (g : G) (l : V →L[ℂ] ℂ),
    ContDiff ℝ ∞ fun t : Fin n → ℝ =>
      l (f (g * (List.ofFn fun i => X i (Multiplicative.ofAdd (t i))).prod))) ∧
  ∃ U ∈ 𝓝 (1 : G), ∀ K : Subgroup G, (K : Set G) ⊆ U → ∀ g, ∀ k ∈ K, f (g * k) = f g

/-- The zero function is smooth. -/
theorem IsSmoothFunction.zero : IsSmoothFunction (0 : G → V) :=
  ⟨fun _ _ _ l => by simpa only [Pi.zero_apply, map_zero] using contDiff_const,
    Set.univ, Filter.univ_mem, fun _ _ _ _ _ => rfl⟩

/-- The sum of two smooth functions is smooth. -/
theorem IsSmoothFunction.add {f h : G → V} (hf : IsSmoothFunction f) (hh : IsSmoothFunction h) :
    IsSmoothFunction (f + h) := by
  obtain ⟨hf, U, hU, hfU⟩ := hf
  obtain ⟨hh, W, hW, hhW⟩ := hh
  refine ⟨fun n X g l => ?_, U ∩ W, Filter.inter_mem hU hW, fun K hK g k hk => ?_⟩
  · simpa only [Pi.add_apply, map_add] using (hf n X g l).add (hh n X g l)
  · rw [Pi.add_apply, Pi.add_apply, hfU K (hK.trans Set.inter_subset_left) g k hk,
      hhW K (hK.trans Set.inter_subset_right) g k hk]

/-- A multiple of a smooth function is smooth. -/
theorem IsSmoothFunction.smul {f : G → V} (hf : IsSmoothFunction f) (c : ℂ) :
    IsSmoothFunction (c • f) := by
  obtain ⟨hf, U, hU, hfU⟩ := hf
  refine ⟨fun n X g l => ?_, U, hU, fun K hK g k hk => ?_⟩
  · simpa only [Pi.smul_apply, map_smul, smul_eq_mul] using contDiff_const.mul (hf n X g l)
  · rw [Pi.smul_apply, Pi.smul_apply, hfU K hK g k hk]

/-- A right translate of a smooth function is smooth. -/
theorem IsSmoothFunction.comp_mul_right [IsTopologicalGroup G] {f : G → V}
    (hf : IsSmoothFunction f) (h : G) : IsSmoothFunction fun g => f (g * h) := by
  obtain ⟨hf, U, hU, hfU⟩ := hf
  let c : G →ₜ* G := ⟨(MulAut.conj h⁻¹).toMonoidHom, show Continuous fun x => h⁻¹ * x * h⁻¹⁻¹ from
    (continuous_const_mul h⁻¹).mul continuous_const⟩
  have hc : ∀ x, x * h = h * c x := fun x => by
    change x * h = h * (h⁻¹ * x * h⁻¹⁻¹)
    group
  refine ⟨fun n X g l => ?_, c ⁻¹' U, c.continuous_toFun.continuousAt.preimage_mem_nhds
    (by rwa [show c.toFun 1 = 1 from map_one c]), fun K hK g k hk => ?_⟩
  · have e : ∀ t : Fin n → ℝ,
        g * (List.ofFn fun i => X i (Multiplicative.ofAdd (t i))).prod * h =
          g * h * (List.ofFn fun i => c.comp (X i) (Multiplicative.ofAdd (t i))).prod := fun t => by
      rw [mul_assoc, mul_assoc, hc, map_list_prod, List.map_ofFn]
      rfl
    simpa only [e] using hf n (fun i => c.comp (X i)) (g * h) l
  · beta_reduce
    rw [mul_assoc, hc, ← mul_assoc]
    exact hfU (K.map c.toMonoidHom) (by rintro _ ⟨x, hx, rfl⟩; exact hK hx) _ _ ⟨k, hk, rfl⟩

end SmoothFunction

section TensorSpace

variable {ι : Type*} (W : ι → Type*) [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]

/-- The tensor product `⨂ᵢ Wᵢ` of topological vector spaces, with its projective topology. It is not
completed. -/
def TensorSpace : Type _ := PiTensorProduct ℂ W

instance : AddCommGroup (TensorSpace W) := inferInstanceAs (AddCommGroup (PiTensorProduct ℂ W))

instance : Module ℂ (TensorSpace W) := inferInstanceAs (Module ℂ (PiTensorProduct ℂ W))

variable [∀ i, TopologicalSpace (W i)]

/-- The projective topology: the finest locally convex topology for which `(wᵢ) ↦ ⊗ wᵢ` is
continuous. -/
instance : TopologicalSpace (TensorSpace W) :=
  sInf {t | @IsTopologicalAddGroup (TensorSpace W) t _ ∧
    @ContinuousConstSMul ℂ (TensorSpace W) t _ ∧ @LocallyConvexSpace ℝ (TensorSpace W) _ _ _ _ t ∧
      @Continuous _ (TensorSpace W) _ t (PiTensorProduct.tprod ℂ (s := W))}

instance : IsTopologicalAddGroup (TensorSpace W) := topologicalAddGroup_sInf fun _ ht => ht.1

instance : ContinuousConstSMul ℂ (TensorSpace W) :=
  ⟨fun c => continuous_sInf_rng.2 fun t ht =>
    continuous_sInf_dom ht (@ContinuousConstSMul.continuous_const_smul _ _ t _ ht.2.1 c)⟩

instance : LocallyConvexSpace ℝ (TensorSpace W) := .sInf fun _ ht => ht.2.2.1

end TensorSpace

end ComplementaryLemmas
