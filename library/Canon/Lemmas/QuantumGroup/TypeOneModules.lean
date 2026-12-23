/-
Modules of type one of a quantum group: weight spaces for a torus form and closure properties.
-/
import Canon.Lemmas.QuantumGroup.HopfAlgebra
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.Hopf.Representation
import Canon.Lemmas.QuantumGroup.RepFd.InternalSum
import Mathlib.LinearAlgebra.Eigenspace.Pi

/-!
# Modules of type one

Let `U = Uq k q R` be the quantum group of lattice data on a group `Λ`. A torus form is a
symmetric bimultiplicative `χ : Λ → Λ → kˣ` with `χ (α_i) x = q ^ ⟨α_i, x⟩` that separates the
elements of `Λ`; for `U_t(sl_N)` with `t = q ^ N` it is `χ μ x = q ^ (N (μ, x))`. A module is of
type one for `χ` if it is spanned by vectors on which every `K_μ` is `χ μ x` for some weight `x`.

## Main definitions

* `Uq.IsTorusForm`, `Uq.torusWeightSpace`, `Uq.IsTypeOne`, `Uq.torusProj`.

## Main results

* `Uq.IsTypeOne.isInternal`: the weight spaces form a direct sum decomposition.
* `Uq.isTypeOne_trivialRep`, `Uq.IsTypeOne.tensor`, `Uq.IsTypeOne.dual`, `Uq.IsTypeOne.prod`,
  `Uq.IsTypeOne.of_injective`: the class contains the trivial module and is closed under tensor
  products, duals, direct sums and submodules.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] {C : CartanDatum I}

/-- A torus form for lattice data `R` at `q`: a symmetric function on `Λ × Λ` with values in the
units of `k`, multiplicative in each variable, with `χ (root i) x = q ^ pairing i x`, such that
two elements with the same values of all `χ μ` are equal. -/
structure IsTorusForm (q : kˣ) (R : LatticeDatum C Λ) (χ : Λ → Λ → kˣ) : Prop where
  /-- Multiplicativity. -/
  add_left : ∀ μ ν x, χ (μ + ν) x = χ μ x * χ ν x
  /-- Symmetry. -/
  symm : ∀ x y, χ x y = χ y x
  /-- The values at the simple roots. -/
  root_left : ∀ i x, χ (R.root i) x = q ^ R.pairing i x
  /-- The form separates points. -/
  separating : ∀ x y, (∀ μ, χ μ x = χ μ y) → x = y

namespace IsTorusForm

variable {q : kˣ} {R : LatticeDatum C Λ} {χ : Λ → Λ → kˣ} (hχ : IsTorusForm q R χ)
include hχ

/-- Multiplicativity in the second variable. -/
theorem add_right (μ x y : Λ) : χ μ (x + y) = χ μ x * χ μ y := by
  rw [hχ.symm μ (x + y), hχ.add_left, hχ.symm x μ, hχ.symm y μ]

/-- The form is `1` at zero in the second variable. -/
theorem zero_right (μ : Λ) : χ μ 0 = 1 := by
  have h := hχ.add_right μ 0 0
  rw [add_zero] at h
  exact left_eq_mul.mp h

/-- The form at a negative in the second variable. -/
theorem neg_right (μ x : Λ) : χ μ (-x) = (χ μ x)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← hχ.add_right, neg_add_cancel, hχ.zero_right]

/-- The form at a negative in the first variable. -/
theorem neg_left (μ x : Λ) : χ (-μ) x = (χ μ x)⁻¹ := by
  rw [hχ.symm, hχ.neg_right, hχ.symm x μ]

/-- The values at the simple roots in the second variable. -/
theorem root_right (i : I) (x : Λ) : χ x (R.root i) = q ^ R.pairing i x := by
  rw [hχ.symm, hχ.root_left]

end IsTorusForm

variable {q : kˣ} {R : LatticeDatum C Λ} {V W : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] (χ : Λ → Λ → kˣ)

/-- The weight space of weight `x`: the vectors on which every `K_μ` is the scalar `χ μ x`. -/
noncomputable def torusWeightSpace (π : Uq k q R →ₐ[k] Module.End k V) (x : Λ) : Submodule k V :=
  ⨅ μ, Module.End.eigenspace (π (K k q R μ)) (χ μ x : k)

/-- A module is of type one for `χ` if its weight spaces span it. -/
def IsTypeOne (π : Uq k q R →ₐ[k] Module.End k V) : Prop :=
  ⨆ x, torusWeightSpace χ π x = ⊤

variable {χ} {π : Uq k q R →ₐ[k] Module.End k V} {σ : Uq k q R →ₐ[k] Module.End k W}

/-- A vector has weight `x` if and only if every `K_μ` multiplies it by `χ μ x`. -/
theorem mem_torusWeightSpace {x : Λ} {v : V} :
    v ∈ torusWeightSpace χ π x ↔ ∀ μ, π (K k q R μ) v = (χ μ x : k) • v := by
  simp [torusWeightSpace, Submodule.mem_iInf]

/-- `K_μ` is the scalar `χ μ x` on the weight space of `x`. -/
theorem K_apply_of_mem {x : Λ} {v : V} (hv : v ∈ torusWeightSpace χ π x) (μ : Λ) :
    π (K k q R μ) v = (χ μ x : k) • v :=
  mem_torusWeightSpace.mp hv μ

/-- An intertwiner preserves the weights. -/
theorem map_mem_torusWeightSpace {f : V →ₗ[k] W} (hf : ∀ a, f ∘ₗ π a = σ a ∘ₗ f) {x : Λ} {v : V}
    (hv : v ∈ torusWeightSpace χ π x) : f v ∈ torusWeightSpace χ σ x :=
  mem_torusWeightSpace.mpr fun μ => by
    have h := LinearMap.congr_fun (hf (K k q R μ)) v
    simp only [LinearMap.comp_apply] at h
    rw [← h, K_apply_of_mem hv, map_smul]

section form

variable (hχ : IsTorusForm q R χ)
include hχ

/-- `E_i` raises the weight by the simple root. -/
theorem E_mem_torusWeightSpace (i : I) {x : Λ} {v : V} (hv : v ∈ torusWeightSpace χ π x) :
    π (E k q R i) v ∈ torusWeightSpace χ π (x + R.root i) :=
  mem_torusWeightSpace.mpr fun μ => by
    rw [← Module.End.mul_apply, ← map_mul, K_mul_E, map_smul, map_mul, LinearMap.smul_apply,
      Module.End.mul_apply, K_apply_of_mem hv, map_smul, smul_smul, ← Units.val_mul,
      hχ.add_right, hχ.root_right, mul_comm (χ μ x)]

/-- `F_i` lowers the weight by the simple root. -/
theorem F_mem_torusWeightSpace (i : I) {x : Λ} {v : V} (hv : v ∈ torusWeightSpace χ π x) :
    π (F k q R i) v ∈ torusWeightSpace χ π (x - R.root i) :=
  mem_torusWeightSpace.mpr fun μ => by
    rw [← Module.End.mul_apply, ← map_mul, K_mul_F, map_smul, map_mul, LinearMap.smul_apply,
      Module.End.mul_apply, K_apply_of_mem hv, map_smul, smul_smul, ← Units.val_mul,
      sub_eq_add_neg, hχ.add_right, hχ.neg_right, hχ.root_right, zpow_neg, mul_comm (χ μ x)]

/-- The weight spaces are independent. -/
theorem iSupIndep_torusWeightSpace : iSupIndep (torusWeightSpace χ π) := by
  have hinj : Function.Injective fun x : Λ => fun μ => (χ μ x : k) := fun x y h =>
    hχ.separating x y fun μ => Units.ext (congrFun h μ)
  have h := (Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo
    (fun μ => π (K k q R μ)) fun i j φ =>
      Module.End.mapsTo_maxGenEigenspace_of_comm (by
        rw [commute_iff_eq, ← map_mul, ← map_mul, K_mul_K, K_mul_K, add_comm]) φ).comp hinj
  exact h.mono fun x => iInf_mono fun μ => Module.End.eigenspace_le_maxGenEigenspace

/-- The weight spaces of a module of type one form a direct sum decomposition. -/
theorem IsTypeOne.isInternal [DecidableEq Λ] (hπ : IsTypeOne χ π) :
    DirectSum.IsInternal (torusWeightSpace χ π) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_torusWeightSpace hχ) hπ

omit hχ in
/-- An element of a finite-dimensional module has only finitely many weights: outside a finite
set the weight spaces are zero. -/
theorem exists_finset_torusWeightSpace [FiniteDimensional k V] (hχ : IsTorusForm q R χ) :
    ∃ s : Finset Λ, ∀ x ∉ s, torusWeightSpace χ π x = ⊥ := by
  have hfin : {x | torusWeightSpace χ π x ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep (iSupIndep_torusWeightSpace hχ)
  exact ⟨hfin.toFinset, fun x hx => by simpa using hx⟩

/-- If a finite sum of weight vectors of distinct weights lies in a subspace stable under the
torus, then so does each of them. -/
theorem mem_of_sum_mem {p : Submodule k V} (hp : ∀ μ, ∀ v ∈ p, π (K k q R μ) v ∈ p)
    (s : Finset Λ) (v : Λ → V) (hv : ∀ x ∈ s, v x ∈ torusWeightSpace χ π x)
    (h : ∑ x ∈ s, v x ∈ p) : ∀ x ∈ s, v x ∈ p := by
  classical
  induction s using Finset.induction_on generalizing v with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at h
    have hs : ∀ x ∈ s, v x ∈ p := by
      intro b hb
      have hab : b ≠ a := fun e => ha (e ▸ hb)
      obtain ⟨μ, hμ⟩ := not_forall.mp (mt (hχ.separating b a) hab)
      let c : Λ → k := fun x => (χ μ x : k) - (χ μ a : k)
      have h2 : π (K k q R μ) (v a + ∑ x ∈ s, v x) - (χ μ a : k) • (v a + ∑ x ∈ s, v x) =
          ∑ x ∈ s, c x • v x := by
        rw [map_add, map_sum, smul_add, Finset.smul_sum,
          K_apply_of_mem (hv a (Finset.mem_insert_self a s)),
          Finset.sum_congr rfl fun x hx => K_apply_of_mem (hv x (Finset.mem_insert_of_mem hx)) μ,
          add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        simp [c, sub_smul]
      have h3 := ih (fun x => c x • v x)
        (fun x hx => Submodule.smul_mem _ _ (hv x (Finset.mem_insert_of_mem hx)))
        (h2 ▸ p.sub_mem (hp μ _ h) (p.smul_mem _ h)) b hb
      exact (p.smul_mem_iff (sub_ne_zero.mpr fun e => hμ (Units.ext e))).mp h3
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact (Submodule.add_mem_iff_left p (Submodule.sum_mem _ hs)).mp h
    · exact hs x hx

end form

/-- The weight projections of a module of type one. -/
noncomputable def torusProj [DecidableEq Λ] (hχ : IsTorusForm q R χ) (hπ : IsTypeOne χ π)
    (x : Λ) : Module.End k V :=
  (hπ.isInternal hχ).lsum fun y => if y = x then (torusWeightSpace χ π y).subtype else 0

/-- The projection to weight `x` is the identity on that weight and zero on the others. -/
theorem torusProj_apply_of_mem [DecidableEq Λ] (hχ : IsTorusForm q R χ) (hπ : IsTypeOne χ π)
    (x : Λ) {y : Λ} {v : V} (hv : v ∈ torusWeightSpace χ π y) :
    torusProj hχ hπ x v = if y = x then v else 0 := by
  rw [torusProj, DirectSum.IsInternal.lsum_apply_of_mem _ _ hv]
  split_ifs <;> rfl

section closure

/-- The trivial module is of type one. -/
theorem isTypeOne_trivialRep (hχ : IsTorusForm q R χ) :
    IsTypeOne χ (Hopf.trivialRep k (Uq k q R)) := by
  refine eq_top_iff.mpr (le_iSup_of_le 0 fun v _ => mem_torusWeightSpace.mpr fun μ => ?_)
  simp [hχ.zero_right, counit_apply]

/-- Tensor products of weight vectors are weight vectors of the sum of the weights. -/
theorem tmul_mem_torusWeightSpace (hχ : IsTorusForm q R χ) {x y : Λ} {v : V} {w : W}
    (hv : v ∈ torusWeightSpace χ π x) (hw : w ∈ torusWeightSpace χ σ y) :
    v ⊗ₜ[k] w ∈ torusWeightSpace χ (Hopf.tensorRep π σ) (x + y) :=
  mem_torusWeightSpace.mpr fun μ => by
    rw [Hopf.tensorRep_apply, comul_apply, comul_K, Algebra.TensorProduct.map_tmul,
      Module.endTensorEndAlgHom_apply]
    simp only [TensorProduct.AlgebraTensorModule.map_eq,
      TensorProduct.map_tmul, K_apply_of_mem hv, K_apply_of_mem hw]
    rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, hχ.add_right,
      Units.val_mul]

/-- Modules of type one are closed under tensor products. -/
theorem IsTypeOne.tensor (hχ : IsTorusForm q R χ) (hπ : IsTypeOne χ π) (hσ : IsTypeOne χ σ) :
    IsTypeOne χ (Hopf.tensorRep π σ) := by
  refine eq_top_iff.mpr fun z hz => ?_
  clear hz
  induction z using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | add a b ha hb => exact Submodule.add_mem _ ha hb
  | tmul v w =>
    have hv : v ∈ ⨆ x, torusWeightSpace χ π x := hπ ▸ trivial
    have hw : w ∈ ⨆ x, torusWeightSpace χ σ x := hσ ▸ trivial
    induction hv using Submodule.iSup_induction' with
    | mem x v hv =>
      induction hw using Submodule.iSup_induction' with
      | mem y w hw =>
        exact Submodule.mem_iSup_of_mem (x + y) (tmul_mem_torusWeightSpace hχ hv hw)
      | zero => simp
      | add a b _ _ ha hb =>
        rw [TensorProduct.tmul_add]
        exact Submodule.add_mem _ ha hb
    | zero => simp
    | add a b _ _ ha hb =>
      rw [TensorProduct.add_tmul]
      exact Submodule.add_mem _ ha hb

/-- The forms that live on one weight space have the opposite weight. -/
theorem comp_torusProj_mem [DecidableEq Λ] (hχ : IsTorusForm q R χ) (hπ : IsTypeOne χ π)
    (φ : Module.Dual k V) (x : Λ) :
    φ ∘ₗ torusProj hχ hπ x ∈ torusWeightSpace χ (Hopf.dualRep π) (-x) :=
  mem_torusWeightSpace.mpr fun μ => by
    refine (hπ.isInternal hχ).linearMap_ext fun y v hv => ?_
    rw [Hopf.dualRep_apply_apply, antipode_apply, antipode_K, MulOpposite.unop_op,
      K_apply_of_mem hv, map_smul, LinearMap.smul_apply, hχ.neg_right]
    by_cases hxy : y = x
    · subst hxy
      rw [hχ.neg_left]
    · rw [LinearMap.comp_apply, torusProj_apply_of_mem hχ hπ x hv, if_neg hxy, map_zero,
        smul_zero, smul_zero]

/-- Modules of type one are closed under duals. -/
theorem IsTypeOne.dual [FiniteDimensional k V] (hχ : IsTorusForm q R χ) (hπ : IsTypeOne χ π) :
    IsTypeOne χ (Hopf.dualRep π) := by
  classical
  refine eq_top_iff.mpr fun φ _ => ?_
  obtain ⟨s, hs⟩ := exists_finset_torusWeightSpace (π := π) hχ
  have h : φ = ∑ x ∈ s, φ ∘ₗ torusProj hχ hπ x := by
    refine (hπ.isInternal hχ).linearMap_ext fun y v hv => ?_
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, torusProj_apply_of_mem hχ hπ _ hv,
      apply_ite φ, map_zero, Finset.sum_ite_eq]
    split_ifs with hy
    · rfl
    · have hv0 : v = 0 := (Submodule.mem_bot k).mp (hs y hy ▸ hv)
      rw [hv0, map_zero]
  rw [h]
  exact Submodule.sum_mem _ fun x _ =>
    Submodule.mem_iSup_of_mem (-x) (comp_torusProj_mem hχ hπ φ x)

/-- Modules of type one are closed under direct sums. -/
theorem IsTypeOne.prod (hπ : IsTypeOne χ π) (hσ : IsTypeOne χ σ) :
    IsTypeOne χ (Hopf.prodRep π σ) := by
  refine eq_top_iff.mpr fun z _ => ?_
  have h₁ : (⨆ x, torusWeightSpace χ π x).map (LinearMap.inl k V W) ≤
      ⨆ x, torusWeightSpace χ (Hopf.prodRep π σ) x := by
    rw [Submodule.map_iSup]
    refine iSup_mono fun x => Submodule.map_le_iff_le_comap.mpr fun v hv => ?_
    exact map_mem_torusWeightSpace (fun a => by ext u <;> simp) hv
  have h₂ : (⨆ x, torusWeightSpace χ σ x).map (LinearMap.inr k V W) ≤
      ⨆ x, torusWeightSpace χ (Hopf.prodRep π σ) x := by
    rw [Submodule.map_iSup]
    refine iSup_mono fun x => Submodule.map_le_iff_le_comap.mpr fun v hv => ?_
    exact map_mem_torusWeightSpace (fun a => by ext u <;> simp) hv
  rw [show ⨆ x, torusWeightSpace χ π x = ⊤ from hπ] at h₁
  rw [show ⨆ x, torusWeightSpace χ σ x = ⊤ from hσ] at h₂
  have hz : z = LinearMap.inl k V W z.1 + LinearMap.inr k V W z.2 := by simp
  rw [hz]
  exact Submodule.add_mem _ (h₁ ⟨z.1, trivial, rfl⟩) (h₂ ⟨z.2, trivial, rfl⟩)

/-- A module with an injective homomorphism into a module of type one is of type one. -/
theorem IsTypeOne.of_injective [FiniteDimensional k W] (hχ : IsTorusForm q R χ) {f : V →ₗ[k] W}
    (hf : ∀ a, f ∘ₗ π a = σ a ∘ₗ f) (hinj : Function.Injective f) (hσ : IsTypeOne χ σ) :
    IsTypeOne χ π := by
  classical
  refine eq_top_iff.mpr fun v _ => ?_
  obtain ⟨s, hs⟩ := exists_finset_torusWeightSpace (π := σ) hχ
  have hsum : ∀ w, ∑ x ∈ s, torusProj hχ hσ x w = w := by
    intro w
    have h : (∑ x ∈ s, torusProj hχ hσ x) = LinearMap.id := by
      refine (hσ.isInternal hχ).linearMap_ext fun y u hu => ?_
      simp only [LinearMap.sum_apply, torusProj_apply_of_mem hχ hσ _ hu, Finset.sum_ite_eq,
        LinearMap.id_apply]
      split_ifs with hy
      · rfl
      · exact ((Submodule.mem_bot k).mp (hs y hy ▸ hu)).symm
    simpa using LinearMap.congr_fun h w
  have hmem : ∀ x w, torusProj hχ hσ x w ∈ torusWeightSpace χ σ x := by
    intro x w
    have h : w ∈ ⨆ y, torusWeightSpace χ σ y := hσ ▸ trivial
    induction h using Submodule.iSup_induction' with
    | mem y u hu =>
      rw [torusProj_apply_of_mem hχ hσ x hu]
      split_ifs with hy
      · exact hy ▸ hu
      · exact Submodule.zero_mem _
    | zero => simp
    | add a b _ _ ha hb =>
      rw [map_add]
      exact Submodule.add_mem _ ha hb
  have hrange := mem_of_sum_mem hχ (p := LinearMap.range f)
    (fun μ w ⟨u, hu⟩ => ⟨π (K k q R μ) u, by
      rw [← LinearMap.comp_apply, hf, LinearMap.comp_apply, hu]⟩) s
    (fun x => torusProj hχ hσ x (f v)) (fun x _ => hmem x _)
    (by rw [hsum]; exact ⟨v, rfl⟩)
  choose u hu using hrange
  have hv : v = ∑ x ∈ s.attach, u x.1 x.2 := hinj (by
    rw [map_sum, Finset.sum_congr rfl fun x _ => hu x.1 x.2,
      Finset.sum_attach s fun x => torusProj hχ hσ x (f v), hsum])
  rw [hv]
  refine Submodule.sum_mem _ fun x _ => Submodule.mem_iSup_of_mem x.1
    (mem_torusWeightSpace.mpr fun μ => hinj ?_)
  rw [← LinearMap.comp_apply, hf, LinearMap.comp_apply, map_smul, hu]
  exact K_apply_of_mem (hmem x.1 _) μ

end closure

end Uq

end QuantumGroup
