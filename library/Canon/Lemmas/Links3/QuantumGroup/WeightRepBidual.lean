/-
The action of a quantum group on the double dual of a weight representation.
-/
import Canon.Published3.QuantumGroup.WeightRepDual

/-!
# The double dual of a weight representation

The square of the antipode multiplies the generator `E_i` by `q_i ^ 2` and `F_i` by `q_i ^ (-2)`.

* `Published3.QuantumGroup.symm_mem_of_forall_mem`: the inverse of a linear equivalence that maps
  the members of one grading into those of another does the same.
* `WeightRep.dual_dualE_eval`, `WeightRep.dual_dualF_eval`: the operators of `E_i` and `F_i` on the
  double dual, at the evaluation of functionals at a vector.
-/

universe u

noncomputable section

namespace Published3.QuantumGroup

open _root_.QuantumGroup

/-- Let `V` be the sum of submodules `W x` and let the submodules `W' x` of `V'` be independent.
The inverse of a linear equivalence from `V` to `V'` that maps each `W x` into `W' x` maps each
`W' x` into `W x`. -/
theorem symm_mem_of_forall_mem {k V V' X : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    [AddCommGroup V'] [Module k V'] (e : V ≃ₗ[k] V') {W : X → Submodule k V}
    {W' : X → Submodule k V'} (hs : ⨆ x, W x = ⊤) (hi : iSupIndep W')
    (he : ∀ x, ∀ v ∈ W x, e v ∈ W' x) {x : X} {w : V'} (hw : w ∈ W' x) : e.symm w ∈ W x := by
  have h1 : e.symm w ∈ W x ⊔ ⨆ y ≠ x, W y := by
    rw [← iSup_split_single, hs]
    exact Submodule.mem_top
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
  have hle : ⨆ y ≠ x, W y ≤ (⨆ y ≠ x, W' y).comap e.toLinearMap :=
    iSup₂_le fun y hy v hv => Submodule.mem_iSup_of_mem y (Submodule.mem_iSup_of_mem hy (he y v hv))
  have hb' : e b ∈ W' x := by
    have h2 : e b = w - e a := by rw [eq_sub_iff_add_eq', ← map_add, hab, e.apply_symm_apply]
    rw [h2]
    exact sub_mem hw (he x a ha)
  have hb0 : b = 0 := e.map_eq_zero_iff.mp (Submodule.disjoint_def.mp (hi x) _ hb' (hle hb))
  rwa [← hab, hb0, add_zero]

namespace WeightRep

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}

/-- The pairing of the coweight `d_i h_i` of `K_i` with the simple root `α i` is `2 d_i`. -/
theorem zpow_coweight_root {k : Type*} [CommRing k] (D : ∀ i j, h i (α j) = C.cartan i j) (q : kˣ)
    (i : I) : q ^ (C.d i • h i) (α i) = q ^ (2 * C.d i) := by
  rw [AddMonoidHom.nsmul_apply, D, C.cartan_diag, nsmul_eq_mul, ← zpow_natCast]
  push_cast
  rw [mul_comm]

variable {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {q : kˣ}
  (M : WeightRep D k q) [Module.Finite k M.V]

/-- The group-like element `K_μ` acts on functionals as the transpose of `K_(-μ)`. -/
theorem dual_K_apply (μ : X →+ ℤ) (f : Module.Dual k M.V) :
    M.dual.K μ f = (f ∘ₗ M.K (-μ) : Module.Dual k M.V) :=
  LinearMap.congr_fun (M.dual_K μ) f

/-- The operator of `E_i` on the double dual sends the evaluation at `v` to the evaluation at
`q_i ^ 2 E_i v`. -/
theorem dual_dualE_eval (i : I) (v : M.V) :
    M.dual.dualE i (Module.Dual.eval k M.V v) =
      (Module.Dual.eval k M.V (((q ^ (2 * C.d i) : kˣ) : k) • M.E i v) :
        Module.Dual k (Module.Dual k M.V)) := by
  refine LinearMap.ext fun f : Module.Dual k M.V => ?_
  change -(M.dualE i (M.dual.K (-(C.d i • h i)) f) v) = f _
  rw [dual_K_apply, neg_neg]
  change -(f (M.K (C.d i • h i) (-(M.E i (M.K (-(C.d i • h i)) v))))) = f _
  have h2 := LinearMap.congr_fun (M.K_mul_E (C.d i • h i) i) (M.K (-(C.d i • h i)) v)
  rw [zpow_coweight_root D q i, Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply,
    K_K_neg_apply] at h2
  rw [map_neg, h2, map_neg, neg_neg]

/-- The operator of `F_i` on the double dual sends the evaluation at `q_i ^ 2 v` to the evaluation
at `F_i v`. -/
theorem dual_dualF_eval (i : I) (v : M.V) :
    M.dual.dualF i (Module.Dual.eval k M.V (((q ^ (2 * C.d i) : kˣ) : k) • v)) =
      (Module.Dual.eval k M.V (M.F i v) : Module.Dual k (Module.Dual k M.V)) := by
  refine LinearMap.ext fun f : Module.Dual k M.V => ?_
  refine (congrArg (fun g : Module.Dual k M.V => -(g (((q ^ (2 * C.d i) : kˣ) : k) • v)))
    (M.dual_K_apply (C.d i • h i) (M.dualF i f))).trans ?_
  change -(f (-(M.K (C.d i • h i) (M.F i (M.K (-(C.d i • h i)) _))))) = f _
  have h2 := LinearMap.congr_fun (M.K_mul_F (C.d i • h i) i) (M.K (-(C.d i • h i)) v)
  rw [zpow_neg, zpow_coweight_root D q i, Module.End.mul_apply, LinearMap.smul_apply,
    Module.End.mul_apply, K_K_neg_apply] at h2
  rw [map_smul, map_smul, map_smul, h2, smul_smul, Units.mul_inv, one_smul, map_neg, neg_neg]

end WeightRep

end Published3.QuantumGroup

end
