/-
The braiding of the finitely generated projective objects of `Rep_q(G)`.
-/
import Canon.Lemmas.QuantumGroup.LusztigRep.Fraction
import Canon.Lemmas.QuantumGroup.RepFd.Hexagon
import Canon.Lemmas.QuantumGroup.RepFd.Integrality
import Canon.Lemmas.QuantumGroup.RepFd.Lattice
import Canon.Lemmas.QuantumGroup.RestrictedCharacter
import Canon.Lemmas.QuantumGroup.WeylModule
import Canon.QuantumGroup.LusztigRepTensor

/-!
# The braiding of `Rep_q^fd(G)`

Let `k` be a commutative ring with a unit `q`, contained in a field `L` in which `q` is not a
root of unity, and let `V`, `W` be finitely generated projective objects of `Rep_q(G)` over `k`.
The generic fibres `L ⊗ V` and `L ⊗ W` are weight modules of finite dimension of the quantum
group over `L`, which are braided by `flip ∘ Π Θ⁻¹`, where `Θ` is the quasi-R-matrix and `Π`
multiplies the tensors of vectors of degrees `x`, `y` by `χ (x, y)`, for a braiding form `χ`
(`Uq.braidOp`).  The quasi-R-matrix is integral: it preserves the image of `V ⊗ W`
(`Uq.legQuasi_apply_mem_span`).  So the braiding of the generic fibres restricts to a
`k`-linear map `V ⊗ W → W ⊗ V`, which this file shows to be an isomorphism of `Rep_q(G)`,
natural in `V` and `W`.

## Main definitions

* `LusztigRep.braidMap`, `LusztigRep.braidMapInv`: the braiding `V ⊗ W → W ⊗ V` and its
  inverse, as linear maps.
* `LusztigRep.braidIso`: the braiding as an isomorphism `V ⊗ W ≅ W ⊗ V` of `Rep_q(G)`.

## Main results

* `LusztigRep.latticeTensor_braidMap`: the braiding extends to the braiding of the generic
  fibres.
* `LusztigRep.braidMap_comp_tensorRep`, `LusztigRep.braidMap_mem_weight`: it commutes with the
  integral form of the quantum group and preserves the degree.
* `LusztigRep.map_comp_braidMap`: it is natural.
-/

universe u

open scoped TensorProduct

namespace QuantumGroup

namespace RestrictedUq

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
  {R : LatticeDatum C Λ} {k : Type*} [CommRing k] {q : kˣ} {V W : Type*} [AddCommGroup V]
  [Module k V] [AddCommGroup W] [Module k W] (hC : C.IsFiniteType)
  (ρ : RestrictedUq R k q →ₐ[k] Module.End k V) (σ : RestrictedUq R k q →ₐ[k] Module.End k W)

/-- On a tensor product `E_i` acts as `E_i ⊗ K_i + 1 ⊗ E_i`. -/
theorem tensorRep_E_one (i : I) :
    tensorRep hC ρ σ (E R k q i 1) =
      TensorProduct.map (ρ (E R k q i 1)) (σ (K R k q (R.root i))) +
        TensorProduct.map LinearMap.id (σ (E R k q i 1)) := by
  rw [tensorRep_E, Finset.sum_range_succ, Finset.sum_range_one, add_comm]
  simp [E_zero, Module.End.one_eq_id]

/-- On a tensor product `F_i` acts as `F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`. -/
theorem tensorRep_F_one (i : I) :
    tensorRep hC ρ σ (F R k q i 1) =
      TensorProduct.map (ρ (F R k q i 1)) LinearMap.id +
        TensorProduct.map (ρ (K R k q (-R.root i))) (σ (F R k q i 1)) := by
  rw [tensorRep_F, Finset.sum_range_succ, Finset.sum_range_one, add_comm]
  simp [F_zero, Module.End.one_eq_id]

variable {L : Type*} [Field L] [Algebra k L] {qL : Lˣ} (hqL : (qL : L) = algebraMap k L q)
  (hq : ∀ i, ((qL ^ C.d i : Lˣ) : L) - (((qL ^ C.d i)⁻¹ : Lˣ) : L) ≠ 0)

/-- **The generic fibre of a tensor product** of two modules of the integral form is the tensor
product of their generic fibres: the map `L ⊗ (V ⊗ W) → (L ⊗ V) ⊗ (L ⊗ W)` commutes with the
quantum group over `L`. -/
theorem latticeLift_comp_fractionRep (u : Uq L qL R) :
    latticeLift L (TensorProduct.mk k L V 1) (TensorProduct.mk k L W 1) ∘ₗ
        fractionRep R q hqL hq (tensorRep hC ρ σ) u =
      Uq.tensorRep (fractionRep R q hqL hq ρ) (fractionRep R q hqL hq σ) u ∘ₗ
        latticeLift L (TensorProduct.mk k L V 1) (TensorProduct.mk k L W 1) := by
  refine LinearMap.ext fun s => ?_
  have h := LinearMap.congr_fun (distribBaseChange_comp_fractionRep R q hqL hq ρ σ
    (tensorRep hC ρ σ) (tensorRep_E_one hC ρ σ) (tensorRep_F_one hC ρ σ) (tensorRep_K hC ρ σ) u) s
  exact (latticeLift_mk L _).trans (h.trans (congrArg _ (latticeLift_mk L s).symm))

end RestrictedUq

namespace Uq

variable {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [DecidableEq Λ] {G : ReductiveDatum I Λ} {k : Type*} [CommRing k]
  {L : Type*} [Field L] [Algebra k L] {qL : Lˣ} {V W VL WL : Type*}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup VL] [Module k VL]
  [Module L VL] [IsScalarTower k L VL] [AddCommGroup WL] [Module k WL] [Module L WL]
  [IsScalarTower k L WL] [FiniteDimensional L VL] [FiniteDimensional L WL]
  {wVL : Λ → Submodule L VL} {wWL : Λ → Submodule L WL}
  {ρ : Uq L qL G.latticeDatum →ₐ[L] Module.End L VL}
  {σ : Uq L qL G.latticeDatum →ₐ[L] Module.End L WL}

/-- **The quasi-R-matrix preserves the image of a tensor product of lattices.**  Let `V_L`,
`W_L` be weight modules of finite dimension of the quantum group over a field `L`, at a
parameter which is not a root of unity and which, with its inverse, comes from a subring `k`.
Let `j : V → V_L` and `j' : W → W_L` be `k`-linear maps whose images are spanned by weight
vectors and stable under the divided powers `E_i^(n)`, `F_i^(n)`.  Then every part of the
quasi-R-matrix of `V_L ⊗ W_L` maps the image of `V ⊗ W` into itself. -/
theorem legQuasi_mem_stableSubalgebra_range (hq : ∀ n : ℕ, n ≠ 0 → qL ^ n ≠ 1)
    (hVL : IsWeightRep ρ wVL) (hWL : IsWeightRep σ wWL)
    (hqA : (qL : L) ∈ (algebraMap k L).range)
    (hqA' : ((qL⁻¹ : Lˣ) : L) ∈ (algebraMap k L).range) (jV : V →ₗ[k] VL) (jW : W →ₗ[k] WL)
    (hVw : ∀ v ∈ LinearMap.range jV,
      v ∈ Submodule.span k {u | u ∈ LinearMap.range jV ∧ ∃ x, u ∈ wVL x})
    (hVE : ∀ i n, ∀ v ∈ LinearMap.range jV,
      dividedPowerB (qL ^ G.cartan.d i) (ρ (E L qL G.latticeDatum i)) n v ∈ LinearMap.range jV)
    (hVF : ∀ i n, ∀ v ∈ LinearMap.range jV,
      dividedPowerB (qL ^ G.cartan.d i) (ρ (F L qL G.latticeDatum i)) n v ∈ LinearMap.range jV)
    (hWw : ∀ v ∈ LinearMap.range jW,
      v ∈ Submodule.span k {u | u ∈ LinearMap.range jW ∧ ∃ x, u ∈ wWL x})
    (hWE : ∀ i n, ∀ v ∈ LinearMap.range jW,
      dividedPowerB (qL ^ G.cartan.d i) (σ (E L qL G.latticeDatum i)) n v ∈ LinearMap.range jW)
    (hWF : ∀ i n, ∀ v ∈ LinearMap.range jW,
      dividedPowerB (qL ^ G.cartan.d i) (σ (F L qL G.latticeDatum i)) n v ∈ LinearMap.range jW)
    (m : ℕ) :
    legQuasi (legL ρ WL) (legR VL σ) m ∈
      stableSubalgebra L (LinearMap.range (latticeTensor L jV jW)) := by
  rw [mem_stableSubalgebra]
  rintro _ ⟨t, rfl⟩
  refine (Submodule.span_le.2 ?_) (legQuasi_apply_mem_span (A := k) hq hVL hWL hqA hqA'
    (LinearMap.range jV) hVw hVE hVF (LinearMap.range jW) hWw hWE hWF m ?_)
  · rintro _ ⟨_, ⟨v, rfl⟩, _, ⟨w, rfl⟩, rfl⟩
    exact ⟨v ⊗ₜ[k] w, rfl⟩
  · induction t using TensorProduct.induction_on with
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | tmul v w => exact Submodule.subset_span ⟨_, ⟨v, rfl⟩, _, ⟨w, rfl⟩, rfl⟩
    | add s t hs ht =>
      rw [map_add]
      exact Submodule.add_mem _ hs ht

end Uq

namespace LusztigRep

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}
  {L : Type*} [Field L] [Algebra k L] {qL : Lˣ} (hqL : (qL : L) = algebraMap k L q)
  (hq : ∀ n : ℕ, n ≠ 0 → qL ^ n ≠ 1)

/-! ### The generic fibre -/

/-- The action of the quantum group over a field `L` on the generic fibre `L ⊗ V` of an object
`V` of `Rep_q(G)`, when the image of `q` in `L` is not a root of unity. -/
noncomputable abbrev fractionRep (V : LusztigRep G k q) :
    Uq L qL G.latticeDatum →ₐ[L] Module.End L (L ⊗[k] V.V) :=
  RestrictedUq.fractionRep G.latticeDatum q hqL
    (fun i => val_pow_sub_inv_ne_zero hq (G.cartan.d_pos i)) V.ρ

include hq in
/-- The quantum factorials at `q_L ^ d_i` do not vanish when `q_L` is not a root of unity. -/
theorem qFactorial_pow_d_ne_zero (i : I) (n : ℕ) : qFactorial (qL ^ G.cartan.d i) n ≠ 0 :=
  KBinomial.qFactorial_ne_zero (fun m hm h =>
    hq (G.cartan.d i * m) (mul_ne_zero (G.cartan.d_pos i).ne' hm) (by rw [pow_mul]; exact h)) n

/-- The divided powers of `E_i` act on the generic fibre by the extensions of scalars of the
divided powers `E_i^(n)`. -/
theorem dividedPower_fractionRep_E (V : LusztigRep G k q) (i : I) (n : ℕ) :
    dividedPowerB (qL ^ G.cartan.d i) (V.fractionRep hqL hq (Uq.E L qL G.latticeDatum i)) n =
      (V.ρ (RestrictedUq.E G.latticeDatum k q i n)).baseChange L := by
  have h0 := qFactorial_pow_d_ne_zero (G := G) hq i n
  rw [dividedPower_eq_inv_smul, RestrictedUq.fractionRep_E_pow, smul_smul, inv_mul_cancel₀ h0,
    one_smul]

/-- The divided powers of `F_i` act on the generic fibre by the extensions of scalars of the
divided powers `F_i^(n)`. -/
theorem dividedPower_fractionRep_F (V : LusztigRep G k q) (i : I) (n : ℕ) :
    dividedPowerB (qL ^ G.cartan.d i) (V.fractionRep hqL hq (Uq.F L qL G.latticeDatum i)) n =
      (V.ρ (RestrictedUq.F G.latticeDatum k q i n)).baseChange L := by
  have h0 := qFactorial_pow_d_ne_zero (G := G) hq i n
  rw [dividedPower_eq_inv_smul, RestrictedUq.fractionRep_F_pow, smul_smul, inv_mul_cancel₀ h0,
    one_smul]

/-- The image of an object `V` in its generic fibre `L ⊗ V` is spanned by vectors that are
homogeneous for the grading of the generic fibre. -/
theorem mem_span_range_mk_fractionWeight (V : LusztigRep G k q) (L : Type*) [Field L]
    [Algebra k L] {t : L ⊗[k] V.V} (ht : t ∈ LinearMap.range (TensorProduct.mk k L V.V 1)) :
    t ∈ Submodule.span k {u | u ∈ LinearMap.range (TensorProduct.mk k L V.V 1) ∧
      ∃ x, u ∈ V.fractionWeight L x} := by
  obtain ⟨v, rfl⟩ := ht
  have hv : v ∈ ⨆ x, V.weight x := by
    rw [V.iSup_weight]
    exact Submodule.mem_top
  refine Submodule.iSup_induction (motive := fun v => TensorProduct.mk k L V.V 1 v ∈
    Submodule.span k {u | u ∈ LinearMap.range (TensorProduct.mk k L V.V 1) ∧
      ∃ x, u ∈ V.fractionWeight L x}) V.weight hv (fun x w hw => ?_) ?_ (fun w w' hw hw' => ?_)
  · exact Submodule.subset_span ⟨⟨w, rfl⟩, x, Submodule.tmul_mem_baseChange_of_mem 1 hw⟩
  · rw [map_zero]
    exact Submodule.zero_mem _
  · rw [map_add]
    exact Submodule.add_mem _ hw hw'

/-- The grading of an object of `Rep_q(G)` makes it the direct sum of its graded pieces. -/
theorem isInternal_weight [DecidableEq Λ] (V : LusztigRep G k q) :
    DirectSum.IsInternal V.weight :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top V.iSupIndep_weight V.iSup_weight

/-- The extension of scalars of a morphism of `Rep_q(G)` preserves the grading of the generic
fibres. -/
theorem baseChange_mem_fractionWeight {V V' : LusztigRep G k q} (f : V ⟶ V') (L : Type*)
    [Field L] [Algebra k L] {x : Λ} {t : L ⊗[k] V.V} (ht : t ∈ V.fractionWeight L x) :
    f.1.baseChange L t ∈ V'.fractionWeight L x :=
  V.fractionWeight_le_comap (f.1.baseChange L) (V'.fractionWeight L x)
    (fun v hv => Submodule.tmul_mem_baseChange_of_mem 1 (f.2.2 x v hv)) ht

instance finite_tensorObj (V W : LusztigRep G k q) [Module.Finite k V.V] [Module.Finite k W.V] :
    Module.Finite k (tensorObj V W).V :=
  inferInstanceAs (Module.Finite k (V.V ⊗[k] W.V))

instance projective_tensorObj (V W : LusztigRep G k q) [Module.Projective k V.V]
    [Module.Projective k W.V] : Module.Projective k (tensorObj V W).V :=
  inferInstanceAs (Module.Projective k (V.V ⊗[k] W.V))

/-- The tensor product of the generic fibres of two objects is the direct sum of the pieces
spanned by the tensors of homogeneous vectors of given total degree. -/
theorem isInternal_tensorGrading_fractionWeight [DecidableEq Λ] (V W : LusztigRep G k q)
    (L : Type*) [Field L] [Algebra k L] :
    DirectSum.IsInternal
      (Submodule.tensorGrading (V.fractionWeight L) (W.fractionWeight L)) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (Submodule.iSupIndep_tensorGrading (V.isInternal_fractionWeight L)
      (W.isInternal_fractionWeight L))
    (Submodule.iSup_tensorGrading (V.iSup_fractionWeight L) (W.iSup_fractionWeight L))

/-- The map `L ⊗ (V ⊗ W) → (L ⊗ V) ⊗ (L ⊗ W)` sends the piece of degree `x` of the generic
fibre of `V ⊗ W` into the piece of degree `x` of the tensor product of the generic fibres. -/
theorem latticeLift_mem_tensorGrading (V W : LusztigRep G k q) (L : Type*) [Field L]
    [Algebra k L] {x : Λ} {t : L ⊗[k] (V.V ⊗[k] W.V)}
    (ht : t ∈ (tensorObj V W).fractionWeight L x) :
    latticeLift L (TensorProduct.mk k L V.V 1) (TensorProduct.mk k L W.V 1) t ∈
      Submodule.tensorGrading (V.fractionWeight L) (W.fractionWeight L) x := by
  refine (tensorObj V W).fractionWeight_le_comap
    (latticeLift L (TensorProduct.mk k L V.V 1) (TensorProduct.mk k L W.V 1))
    (Submodule.tensorGrading (V.fractionWeight L) (W.fractionWeight L) x) (fun s hs => ?_) ht
  refine Submodule.tensorGrading_induction (P := V.weight) (Q := W.weight) (x := x)
    (p := fun s => latticeLift L (TensorProduct.mk k L V.V 1) (TensorProduct.mk k L W.V 1)
      ((1 : L) ⊗ₜ[k] s) ∈ Submodule.tensorGrading (V.fractionWeight L) (W.fractionWeight L) x)
    ?_ ?_ ?_ ?_ hs
  · rw [TensorProduct.tmul_zero, map_zero]
    exact Submodule.zero_mem _
  · rintro a b rfl v hv w hw
    rw [latticeLift_one_tmul]
    exact Submodule.tmul_mem_tensorGrading (Submodule.tmul_mem_baseChange_of_mem 1 hv)
      (Submodule.tmul_mem_baseChange_of_mem 1 hw)
  · intro s s' hs hs'
    rw [TensorProduct.tmul_add, map_add]
    exact Submodule.add_mem _ hs hs'
  · intro c s hs
    have h : (1 : L) ⊗ₜ[k] (c • s) = algebraMap k L c • ((1 : L) ⊗ₜ[k] s) := by
      rw [algebraMap_smul, TensorProduct.tmul_smul]
    rw [h, map_smul]
    exact Submodule.smul_mem _ _ hs

omit [Fintype I] [Module.Finite ℤ Λ] in
/-- Two different weights are separated by a coweight. -/
theorem exists_coweight_ne {x y : Λ} (h : x ≠ y) : ∃ μ : Λ →+ ℤ, μ x ≠ μ y := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℤ (sub_ne_zero.2 h)
  refine ⟨f.toAddMonoidHom, fun h' => hf ?_⟩
  rw [map_sub, sub_eq_zero]
  exact h'

include hqL hq in
/-- **The graded pieces are the joint eigenspaces of the `K_μ`.**  Let `N` be a finitely
generated flat object of `Rep_q(G)` over a ring `k` contained in a field in which `q` is not a
root of unity.  A vector on which every `K_μ` acts by `q ^ ⟨x, μ⟩` has degree `x`. -/
theorem mem_weight_of_forall_K_apply [FaithfulSMul k L] (N : LusztigRep G k q)
    [Module.Finite k N.V] [Module.Flat k N.V] {x : Λ} {w : N.V}
    (h : ∀ μ : Λ →+ ℤ, N.ρ (RestrictedUq.K G.latticeDatum k q μ) w = ((q ^ μ x : kˣ) : k) • w) :
    w ∈ N.weight x := by
  classical
  obtain ⟨S, hS⟩ := N.exists_finset_weight
  have hsum : ∑ y ∈ S, N.proj y w = w := by
    have h1 := LinearMap.congr_fun (N.sum_proj hS) w
    rwa [LinearMap.sum_apply, LinearMap.id_apply] at h1
  have hproj : ∀ y, y ≠ x → N.proj y w = 0 := by
    intro y hy
    obtain ⟨μ, hμ⟩ := exists_coweight_ne hy
    have hc : N.proj y ∘ₗ N.ρ (RestrictedUq.K G.latticeDatum k q μ) =
        ((q ^ μ y : kˣ) : k) • N.proj y :=
      N.linearMap_ext fun z v hv => by
        rw [LinearMap.comp_apply, N.K_apply μ z v hv, map_smul, LinearMap.smul_apply]
        by_cases hzy : z = y
        · rw [hzy]
        · rw [N.proj_of_mem_of_ne hv hzy, smul_zero, smul_zero]
    have hc' := LinearMap.congr_fun hc w
    rw [LinearMap.comp_apply, h μ, map_smul, LinearMap.smul_apply] at hc'
    have h0 : (((q ^ μ x : kˣ) : k) - ((q ^ μ y : kˣ) : k)) • N.proj y w = 0 := by
      rw [sub_smul, hc', sub_self]
    have h1 : algebraMap k L (((q ^ μ x : kˣ) : k) - ((q ^ μ y : kˣ) : k)) •
        ((1 : L) ⊗ₜ[k] N.proj y w) = 0 := by
      rw [algebraMap_smul, ← TensorProduct.tmul_smul, h0, TensorProduct.tmul_zero]
    have h2 : algebraMap k L (((q ^ μ x : kˣ) : k) - ((q ^ μ y : kˣ) : k)) ≠ 0 := by
      rw [map_sub, RestrictedUq.algebraMap_val_zpow q hqL, RestrictedUq.algebraMap_val_zpow q hqL,
        sub_ne_zero]
      exact fun h' => hμ (val_zpow_injective hq h').symm
    refine Module.Flat.tensorProduct_mk_injective k N.V L ?_
    rw [map_zero]
    exact (smul_eq_zero.1 h1).resolve_left h2
  rw [← hsum]
  refine Submodule.sum_mem _ fun y _ => ?_
  by_cases hy : y = x
  · rw [hy]
    exact N.proj_mem x w
  · rw [hproj y hy]
    exact Submodule.zero_mem _

/-! ### The braiding -/

variable {χ : Λ → Λ → kˣ} {χL : Λ → Λ → Lˣ}
  (hχ : ∀ x y, ((χL x y : Lˣ) : L) = algebraMap k L (χ x y))
  [FaithfulSMul k L] (V W : LusztigRep G k q)
  [Module.Finite k V.V] [Module.Projective k V.V] [Module.Finite k W.V] [Module.Projective k W.V]

include hχ in
/-- **The braiding of the generic fibres restricts to the lattices.**  Let `V`, `W` be finitely
generated projective objects of `Rep_q(G)` over `k`, and `L` a field containing `k` in which
`q` is not a root of unity.  The braiding of the generic fibres `L ⊗ V` and `L ⊗ W` and its
inverse are the extensions of `k`-linear maps `V ⊗ W → W ⊗ V` and `W ⊗ V → V ⊗ W`. -/
theorem exists_braidMap [DecidableEq I] [DecidableEq Λ] :
    ∃ (c : V.V ⊗[k] W.V →ₗ[k] W.V ⊗[k] V.V) (c' : W.V ⊗[k] V.V →ₗ[k] V.V ⊗[k] W.V),
      (∀ t, latticeTensor L (TensorProduct.mk k L W.V 1) (TensorProduct.mk k L V.V 1) (c t) =
        Uq.braidOp χL (V.fractionRep hqL hq) (W.fractionRep hqL hq)
          (V.isInternal_fractionWeight L) (W.isInternal_fractionWeight L)
          (latticeTensor L (TensorProduct.mk k L V.V 1) (TensorProduct.mk k L W.V 1) t)) ∧
      ∀ t, latticeTensor L (TensorProduct.mk k L V.V 1) (TensorProduct.mk k L W.V 1) (c' t) =
        Uq.braidOpInv χL (V.fractionRep hqL hq) (W.fractionRep hqL hq)
          (V.isInternal_fractionWeight L) (W.isInternal_fractionWeight L)
          (latticeTensor L (TensorProduct.mk k L W.V 1) (TensorProduct.mk k L V.V 1) t) := by
  have hqA' : ((qL⁻¹ : Lˣ) : L) ∈ (algebraMap k L).range := by
    refine ⟨((q⁻¹ : kˣ) : k), ?_⟩
    have h := RestrictedUq.algebraMap_val_zpow q hqL (-1)
    rwa [zpow_neg_one, zpow_neg_one] at h
  have hΘ := Uq.legQuasi_mem_stableSubalgebra_range (k := k) hq
    (V.isWeightRep_fractionRep hqL _) (W.isWeightRep_fractionRep hqL _) ⟨q, hqL.symm⟩ hqA'
    (TensorProduct.mk k L V.V 1) (TensorProduct.mk k L W.V 1)
    (fun v hv => V.mem_span_range_mk_fractionWeight L hv)
    (fun i n v hv => by
      obtain ⟨v, rfl⟩ := hv
      rw [dividedPower_fractionRep_E hqL hq]
      exact ⟨V.ρ (RestrictedUq.E G.latticeDatum k q i n) v, rfl⟩)
    (fun i n v hv => by
      obtain ⟨v, rfl⟩ := hv
      rw [dividedPower_fractionRep_F hqL hq]
      exact ⟨V.ρ (RestrictedUq.F G.latticeDatum k q i n) v, rfl⟩)
    (fun v hv => W.mem_span_range_mk_fractionWeight L hv)
    (fun i n v hv => by
      obtain ⟨v, rfl⟩ := hv
      rw [dividedPower_fractionRep_E hqL hq]
      exact ⟨W.ρ (RestrictedUq.E G.latticeDatum k q i n) v, rfl⟩)
    (fun i n v hv => by
      obtain ⟨v, rfl⟩ := hv
      rw [dividedPower_fractionRep_F hqL hq]
      exact ⟨W.ρ (RestrictedUq.F G.latticeDatum k q i n) v, rfl⟩)
  obtain ⟨c, hc⟩ := Uq.exists_braidOp_latticeTensor hq V.isInternal_weight W.isInternal_weight
    (V.isInternal_fractionWeight L) (W.isInternal_fractionWeight L)
    (fun x v hv => Submodule.tmul_mem_baseChange_of_mem 1 hv)
    (fun x v hv => Submodule.tmul_mem_baseChange_of_mem 1 hv) hχ
    (latticeTensor_mk_injective k L W.V V.V) hΘ
  obtain ⟨c', hc'⟩ := Uq.exists_braidOpInv_latticeTensor V.isInternal_weight W.isInternal_weight
    (V.isInternal_fractionWeight L) (W.isInternal_fractionWeight L)
    (fun x v hv => Submodule.tmul_mem_baseChange_of_mem 1 hv)
    (fun x v hv => Submodule.tmul_mem_baseChange_of_mem 1 hv) hχ
    (latticeTensor_mk_injective k L V.V W.V) hΘ
  exact ⟨c, c', hc, hc'⟩

open Classical in
/-- **The braiding of two finitely generated projective objects of `Rep_q(G)`**, as a linear
map `V ⊗ W → W ⊗ V`: the restriction to `V ⊗ W` of the braiding `flip ∘ Π Θ⁻¹` of the generic
fibres `L ⊗ V` and `L ⊗ W`, for a field `L` containing `k` in which `q` is not a root of unity
and a function `χ` on pairs of weights, which gives the diagonal factor `Π`. -/
noncomputable def braidMap : V.V ⊗[k] W.V →ₗ[k] W.V ⊗[k] V.V :=
  Classical.choose (exists_braidMap hqL hq hχ V W)

open Classical in
/-- The inverse `W ⊗ V → V ⊗ W` of the braiding of two finitely generated projective objects of
`Rep_q(G)`: the restriction of the inverse of the braiding of the generic fibres. -/
noncomputable def braidMapInv : W.V ⊗[k] V.V →ₗ[k] V.V ⊗[k] W.V :=
  Classical.choose (Classical.choose_spec (exists_braidMap hqL hq hχ V W))

/-- The braiding of two objects extends to the braiding of their generic fibres. -/
theorem latticeTensor_braidMap [DecidableEq I] [DecidableEq Λ] (t : V.V ⊗[k] W.V) :
    latticeTensor L (TensorProduct.mk k L W.V 1) (TensorProduct.mk k L V.V 1)
        (braidMap hqL hq hχ V W t) =
      Uq.braidOp χL (V.fractionRep hqL hq) (W.fractionRep hqL hq)
        (V.isInternal_fractionWeight L) (W.isInternal_fractionWeight L)
        (latticeTensor L (TensorProduct.mk k L V.V 1) (TensorProduct.mk k L W.V 1) t) := by
  obtain rfl : ‹DecidableEq I› = fun a b => Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  obtain rfl : ‹DecidableEq Λ› = fun a b => Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  classical
  exact (Classical.choose_spec (Classical.choose_spec (exists_braidMap hqL hq hχ V W))).1 t

/-- The inverse of the braiding of two objects extends to the inverse of the braiding of their
generic fibres. -/
theorem latticeTensor_braidMapInv [DecidableEq I] [DecidableEq Λ] (t : W.V ⊗[k] V.V) :
    latticeTensor L (TensorProduct.mk k L V.V 1) (TensorProduct.mk k L W.V 1)
        (braidMapInv hqL hq hχ V W t) =
      Uq.braidOpInv χL (V.fractionRep hqL hq) (W.fractionRep hqL hq)
        (V.isInternal_fractionWeight L) (W.isInternal_fractionWeight L)
        (latticeTensor L (TensorProduct.mk k L W.V 1) (TensorProduct.mk k L V.V 1) t) := by
  obtain rfl : ‹DecidableEq I› = fun a b => Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  obtain rfl : ‹DecidableEq Λ› = fun a b => Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  classical
  exact (Classical.choose_spec (Classical.choose_spec (exists_braidMap hqL hq hχ V W))).2 t

/-- The inverse of the braiding, on the left. -/
theorem braidMapInv_comp_braidMap :
    braidMapInv hqL hq hχ V W ∘ₗ braidMap hqL hq hχ V W = LinearMap.id := by
  classical
  refine LinearMap.ext fun t => latticeTensor_mk_injective k L V.V W.V ?_
  rw [LinearMap.comp_apply, latticeTensor_braidMapInv, latticeTensor_braidMap,
    ← LinearMap.comp_apply, Uq.braidOpInv_comp_braidOp (V.fractionRep hqL hq)
      (W.fractionRep hqL hq) χL hq (V.isInternal_fractionWeight L)
      (W.isInternal_fractionWeight L)]
  rfl

/-- The inverse of the braiding, on the right. -/
theorem braidMap_comp_braidMapInv :
    braidMap hqL hq hχ V W ∘ₗ braidMapInv hqL hq hχ V W = LinearMap.id := by
  classical
  refine LinearMap.ext fun t => latticeTensor_mk_injective k L W.V V.V ?_
  rw [LinearMap.comp_apply, latticeTensor_braidMap, latticeTensor_braidMapInv,
    ← LinearMap.comp_apply, Uq.braidOp_comp_braidOpInv (V.fractionRep hqL hq)
      (W.fractionRep hqL hq) χL hq (V.isInternal_fractionWeight L)
      (W.isInternal_fractionWeight L)]
  rfl

/-- The extension of scalars of the braiding of two objects is the braiding of their generic
fibres, through the maps `L ⊗ (V ⊗ W) → (L ⊗ V) ⊗ (L ⊗ W)`. -/
theorem latticeLift_baseChange_braidMap [DecidableEq I] [DecidableEq Λ]
    (s : L ⊗[k] (V.V ⊗[k] W.V)) :
    latticeLift L (TensorProduct.mk k L W.V 1) (TensorProduct.mk k L V.V 1)
        ((braidMap hqL hq hχ V W).baseChange L s) =
      Uq.braidOp χL (V.fractionRep hqL hq) (W.fractionRep hqL hq)
        (V.isInternal_fractionWeight L) (W.isInternal_fractionWeight L)
        (latticeLift L (TensorProduct.mk k L V.V 1) (TensorProduct.mk k L W.V 1) s) := by
  induction s using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | tmul a t =>
    rw [LinearMap.baseChange_tmul, latticeLift_tmul, latticeLift_tmul, map_smul,
      latticeTensor_braidMap]
  | add s s' hs hs' => rw [map_add, map_add, hs, hs', map_add, map_add]

variable (hχL : Uq.IsBraidingForm G qL χL)

include hχL in
/-- **The extension of scalars of the braiding commutes with the quantum group** over `L`,
acting on the generic fibres of `V ⊗ W` and `W ⊗ V`. -/
theorem baseChange_braidMap_comp_fractionRep (u : Uq L qL G.latticeDatum) :
    (braidMap hqL hq hχ V W).baseChange L ∘ₗ
        RestrictedUq.fractionRep G.latticeDatum q hqL
          (fun i => val_pow_sub_inv_ne_zero hq (G.cartan.d_pos i))
          (RestrictedUq.tensorRep G.isFiniteType V.ρ W.ρ) u =
      RestrictedUq.fractionRep G.latticeDatum q hqL
          (fun i => val_pow_sub_inv_ne_zero hq (G.cartan.d_pos i))
          (RestrictedUq.tensorRep G.isFiniteType W.ρ V.ρ) u ∘ₗ
        (braidMap hqL hq hχ V W).baseChange L := by
  classical
  refine LinearMap.ext fun s => latticeLift_mk_injective k L W.V V.V ?_
  have h1 := LinearMap.congr_fun (RestrictedUq.latticeLift_comp_fractionRep G.isFiniteType
    V.ρ W.ρ hqL (fun i => val_pow_sub_inv_ne_zero hq (G.cartan.d_pos i)) u) s
  have h2 := LinearMap.congr_fun (RestrictedUq.latticeLift_comp_fractionRep G.isFiniteType
    W.ρ V.ρ hqL (fun i => val_pow_sub_inv_ne_zero hq (G.cartan.d_pos i)) u)
    ((braidMap hqL hq hχ V W).baseChange L s)
  have h3 := LinearMap.congr_fun (Uq.braidOp_comp_tensorRep hq hχL
    (V.isWeightRep_fractionRep hqL fun i => val_pow_sub_inv_ne_zero hq (G.cartan.d_pos i))
    (W.isWeightRep_fractionRep hqL fun i => val_pow_sub_inv_ne_zero hq (G.cartan.d_pos i)) u)
    (latticeLift L (TensorProduct.mk k L V.V 1) (TensorProduct.mk k L W.V 1) s)
  exact ((latticeLift_baseChange_braidMap hqL hq hχ V W _).trans
    ((congrArg _ h1).trans (h3.trans ((congrArg _
      (latticeLift_baseChange_braidMap hqL hq hχ V W s).symm).trans h2.symm))))

include hχL in
/-- **The braiding commutes with the action of the quantum group**: the braiding of two
finitely generated projective objects of `Rep_q(G)` intertwines the actions of the integral form
on `V ⊗ W` and on `W ⊗ V`. -/
theorem braidMap_comp_tensorRep (a : RestrictedUq G.latticeDatum k q) :
    braidMap hqL hq hχ V W ∘ₗ RestrictedUq.tensorRep G.isFiniteType V.ρ W.ρ a =
      RestrictedUq.tensorRep G.isFiniteType W.ρ V.ρ a ∘ₗ braidMap hqL hq hχ V W := by
  refine Hopf.isRepHom_of_adjoin_eq_top (RestrictedUq.adjoin_generators G.latticeDatum k q) ?_ a
  rintro _ ((⟨⟨i, n⟩, rfl⟩ | ⟨⟨i, n⟩, rfl⟩) | ⟨μ, rfl⟩)
  · have h0 := qFactorial_pow_d_ne_zero (G := G) hq i n
    have h := baseChange_braidMap_comp_fractionRep hqL hq hχ V W hχL
      (Uq.E L qL G.latticeDatum i ^ n)
    rw [map_pow, map_pow, RestrictedUq.fractionRep_E_pow, RestrictedUq.fractionRep_E_pow,
      LinearMap.comp_smul, LinearMap.smul_comp, ← LinearMap.baseChange_comp,
      ← LinearMap.baseChange_comp] at h
    exact LinearMap.baseChangeHom_injective k _ L (smul_right_injective _ h0 h)
  · have h0 := qFactorial_pow_d_ne_zero (G := G) hq i n
    have h := baseChange_braidMap_comp_fractionRep hqL hq hχ V W hχL
      (Uq.F L qL G.latticeDatum i ^ n)
    rw [map_pow, map_pow, RestrictedUq.fractionRep_F_pow, RestrictedUq.fractionRep_F_pow,
      LinearMap.comp_smul, LinearMap.smul_comp, ← LinearMap.baseChange_comp,
      ← LinearMap.baseChange_comp] at h
    exact LinearMap.baseChangeHom_injective k _ L (smul_right_injective _ h0 h)
  · have h := baseChange_braidMap_comp_fractionRep hqL hq hχ V W hχL
      (Uq.K L qL G.latticeDatum μ)
    rw [RestrictedUq.fractionRep_K, RestrictedUq.fractionRep_K, ← LinearMap.baseChange_comp,
      ← LinearMap.baseChange_comp] at h
    exact LinearMap.baseChangeHom_injective k _ L h

include hχL in
/-- The inverse of the braiding commutes with the action of the quantum group. -/
theorem braidMapInv_comp_tensorRep (a : RestrictedUq G.latticeDatum k q) :
    braidMapInv hqL hq hχ V W ∘ₗ RestrictedUq.tensorRep G.isFiniteType W.ρ V.ρ a =
      RestrictedUq.tensorRep G.isFiniteType V.ρ W.ρ a ∘ₗ braidMapInv hqL hq hχ V W := by
  have h := braidMap_comp_tensorRep hqL hq hχ V W hχL a
  have h1 := braidMap_comp_braidMapInv hqL hq hχ V W
  have h2 := braidMapInv_comp_braidMap hqL hq hχ V W
  calc braidMapInv hqL hq hχ V W ∘ₗ RestrictedUq.tensorRep G.isFiniteType W.ρ V.ρ a
      = braidMapInv hqL hq hχ V W ∘ₗ (RestrictedUq.tensorRep G.isFiniteType W.ρ V.ρ a ∘ₗ
          braidMap hqL hq hχ V W) ∘ₗ braidMapInv hqL hq hχ V W := by
        rw [LinearMap.comp_assoc, h1, LinearMap.comp_id]
    _ = (braidMapInv hqL hq hχ V W ∘ₗ braidMap hqL hq hχ V W) ∘ₗ
          RestrictedUq.tensorRep G.isFiniteType V.ρ W.ρ a ∘ₗ braidMapInv hqL hq hχ V W := by
        rw [← h, LinearMap.comp_assoc, LinearMap.comp_assoc]
    _ = RestrictedUq.tensorRep G.isFiniteType V.ρ W.ρ a ∘ₗ braidMapInv hqL hq hχ V W := by
        rw [h2, LinearMap.id_comp]

include hχL in
/-- **The braiding preserves the degree**: it maps the piece of degree `x` of `V ⊗ W` into the
piece of degree `x` of `W ⊗ V`. -/
theorem braidMap_mem_weight {x : Λ} {t : V.V ⊗[k] W.V} (ht : t ∈ (tensorObj V W).weight x) :
    braidMap hqL hq hχ V W t ∈ (tensorObj W V).weight x := by
  refine mem_weight_of_forall_K_apply hqL hq (tensorObj W V) fun μ => ?_
  have h := LinearMap.congr_fun (braidMap_comp_tensorRep hqL hq hχ V W hχL
    (RestrictedUq.K G.latticeDatum k q μ)) t
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
  exact h.symm.trans ((congrArg (braidMap hqL hq hχ V W)
    ((tensorObj V W).K_apply μ x t ht)).trans (map_smul _ _ _))

include hχL in
/-- The inverse of the braiding preserves the degree. -/
theorem braidMapInv_mem_weight {x : Λ} {t : W.V ⊗[k] V.V} (ht : t ∈ (tensorObj W V).weight x) :
    braidMapInv hqL hq hχ V W t ∈ (tensorObj V W).weight x := by
  refine mem_weight_of_forall_K_apply hqL hq (tensorObj V W) fun μ => ?_
  have h := LinearMap.congr_fun (braidMapInv_comp_tensorRep hqL hq hχ V W hχL
    (RestrictedUq.K G.latticeDatum k q μ)) t
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
  exact h.symm.trans ((congrArg (braidMapInv hqL hq hχ V W)
    ((tensorObj W V).K_apply μ x t ht)).trans (map_smul _ _ _))

/-- **The braiding isomorphism** `V ⊗ W ≅ W ⊗ V` of two finitely generated projective objects
of `Rep_q(G)`, for a braiding form `χ`. -/
noncomputable def braidIso : tensorObj V W ≅ tensorObj W V :=
  isoOfLinearEquiv (LinearEquiv.ofLinearMap (braidMap hqL hq hχ V W)
      (braidMapInv hqL hq hχ V W) (braidMap_comp_braidMapInv hqL hq hχ V W)
      (braidMapInv_comp_braidMap hqL hq hχ V W))
    (braidMap_comp_tensorRep hqL hq hχ V W hχL)
    (fun _ _ ht => braidMap_mem_weight hqL hq hχ V W hχL ht)
    (fun _ _ ht => braidMapInv_mem_weight hqL hq hχ V W hχL ht)

/-- The linear map of the braiding isomorphism is the braiding. -/
theorem braidIso_hom_val : (braidIso hqL hq hχ V W hχL).hom.1 = braidMap hqL hq hχ V W :=
  rfl

/-- The linear map of the inverse of the braiding isomorphism is the inverse of the braiding. -/
theorem braidIso_inv_val : (braidIso hqL hq hχ V W hχL).inv.1 = braidMapInv hqL hq hχ V W :=
  rfl

/-- **The braiding is natural**: for morphisms `f : V ⟶ V'` and `g : W ⟶ W'` of finitely
generated projective objects of `Rep_q(G)`, the braidings of `(V, W)` and of `(V', W')` are
intertwined by `f ⊗ g` and `g ⊗ f`. -/
theorem map_comp_braidMap {V' W' : LusztigRep G k q} [Module.Finite k V'.V]
    [Module.Projective k V'.V] [Module.Finite k W'.V] [Module.Projective k W'.V] (f : V ⟶ V')
    (g : W ⟶ W') :
    TensorProduct.map g.1 f.1 ∘ₗ braidMap hqL hq hχ V W =
      braidMap hqL hq hχ V' W' ∘ₗ TensorProduct.map f.1 g.1 := by
  classical
  refine LinearMap.ext fun t => latticeTensor_mk_injective k L W'.V V'.V ?_
  have h1 := map_latticeTensor (L := L) (TensorProduct.mk k L W.V 1) (TensorProduct.mk k L V.V 1)
    (jV' := TensorProduct.mk k L W'.V 1) (jW' := TensorProduct.mk k L V'.V 1) (f := g.1)
    (g := f.1) (fL := g.1.baseChange L) (gL := f.1.baseChange L) (fun _ => rfl) (fun _ => rfl)
    (braidMap hqL hq hχ V W t)
  have h2 := map_latticeTensor (L := L) (TensorProduct.mk k L V.V 1) (TensorProduct.mk k L W.V 1)
    (jV' := TensorProduct.mk k L V'.V 1) (jW' := TensorProduct.mk k L W'.V 1) (f := f.1)
    (g := g.1) (fL := f.1.baseChange L) (gL := g.1.baseChange L) (fun _ => rfl) (fun _ => rfl) t
  have h3 := LinearMap.congr_fun (Uq.map_comp_braidOp (χ := χL) hq
    (V.isInternal_fractionWeight L) (W.isInternal_fractionWeight L)
    (V'.isInternal_fractionWeight L) (W'.isInternal_fractionWeight L)
    (f.1.baseChange L) (g.1.baseChange L)
    (fun i => RestrictedUq.baseChange_comp_fractionRep G.latticeDatum q hqL
      (fun i => val_pow_sub_inv_ne_zero hq (G.cartan.d_pos i)) V.ρ V'.ρ f.1
      (fun i => f.2.1 _) (fun i => f.2.1 _) (fun μ => f.2.1 _) (Uq.E L qL G.latticeDatum i))
    (fun i => RestrictedUq.baseChange_comp_fractionRep G.latticeDatum q hqL
      (fun i => val_pow_sub_inv_ne_zero hq (G.cartan.d_pos i)) W.ρ W'.ρ g.1
      (fun i => g.2.1 _) (fun i => g.2.1 _) (fun μ => g.2.1 _) (Uq.F L qL G.latticeDatum i))
    (fun x v hv => baseChange_mem_fractionWeight f L hv)
    (fun x v hv => baseChange_mem_fractionWeight g L hv))
    (latticeTensor L (TensorProduct.mk k L V.V 1) (TensorProduct.mk k L W.V 1) t)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← h1, latticeTensor_braidMap,
    latticeTensor_braidMap, ← h2]
  exact h3

end LusztigRep

end QuantumGroup
