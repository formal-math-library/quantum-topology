/-
Representations of the Lie algebra of a root datum as weight representations.
-/
import Canon.Lemmas.QuantumGroup.Classical.Braid
import Canon.Lemmas.QuantumGroup.ReductiveLieAlgebraExamples
import Canon.Published3.QuantumGroup.WeightRep
import Mathlib.Algebra.Lie.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Pi

/-!
# The weight representation of a representation of a Lie algebra

A representation of the Lie algebra of a root datum that is spanned by weight vectors is a weight
representation of the quantum group at the parameter `1`.

* `Published3.QuantumGroup.WeightRep.ofLieHom`: this weight representation.
* `Published3.QuantumGroup.WeightRep.iSup_lieWeightSpace_ad`: the adjoint representation is spanned
  by weight vectors.
* `Published3.QuantumGroup.WeightRep.glTwoVector`: the vector representation of `GL₂`.
-/

universe u

noncomputable section

namespace Published3.QuantumGroup.WeightRep

open _root_.QuantumGroup _root_.QuantumGroup.ReductiveDatum
open _root_.QuantumGroup.ReductiveDatum.lieAlgebra (e f h lie_h_e lie_h_f lie_h_h lie_e_f
  lie_e_f_of_ne serre_e serre_f mem_of_generators gl2Rep gl2Rep_e gl2Rep_f gl2Rep_h)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ}

section OfLieHom

variable {k : Type u} [Field k] [CharZero k] {V : Type u} [AddCommGroup V] [Module k V]
  (ρ : G.lieAlgebra k →ₗ⁅k⁆ Module.End k V)

/-- The vectors of weight `x` of a representation of the Lie algebra: each `h_μ` multiplies them by
`⟨μ, x⟩`. -/
def lieWeightSpace (x : Λ) : Submodule k V :=
  ⨅ μ : Λ →+ ℤ, Module.End.eigenspace (ρ (h G k μ)) (μ x : k)

variable {ρ} in
/-- The members of a weight space. -/
theorem mem_lieWeightSpace {x : Λ} {v : V} :
    v ∈ lieWeightSpace ρ x ↔ ∀ μ : Λ →+ ℤ, ρ (h G k μ) v = (μ x : k) • v := by
  simp [lieWeightSpace]

omit [CharZero k] in
/-- The operators of the Lie algebra satisfy the relations for the commutator. -/
theorem apply_lie {L : Type*} [LieRing L] [LieAlgebra k L] (ρ : L →ₗ⁅k⁆ Module.End k V) (x y : L)
    (v : V) : ρ ⁅x, y⁆ v = ρ x (ρ y v) - ρ y (ρ x v) := by
  rw [LieHom.map_lie, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]

/-- The weight spaces are independent. -/
theorem iSupIndep_lieWeightSpace : iSupIndep (lieWeightSpace ρ) := by
  have hinj : Function.Injective fun (x : Λ) (μ : Λ →+ ℤ) => ((μ x : ℤ) : k) := fun x y hxy => by
    refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℤ (x - y)).1 fun φ => ?_)
    have h1 := Int.cast_injective (α := k) (congrFun hxy φ.toAddMonoidHom)
    exact (map_sub φ x y).trans (sub_eq_zero.2 h1)
  refine iSupIndep.mono ((Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo
    (fun μ : Λ →+ ℤ => ρ (h G k μ)) fun μ ν c =>
      Module.End.mapsTo_maxGenEigenspace_of_comm ?_ c).comp hinj)
    fun x => iInf_mono fun μ => Module.End.eigenspace_le_maxGenEigenspace
  refine LinearMap.ext fun v => ?_
  have h1 := apply_lie ρ (h G k ν) (h G k μ) v
  rw [lie_h_h, map_zero, LinearMap.zero_apply, eq_comm, sub_eq_zero] at h1
  exact h1

/-- The **weight representation of a representation** of the Lie algebra that is spanned by its
weight vectors. -/
def ofLieHom (hρ : ⨆ x, lieWeightSpace ρ x = ⊤) : WeightRep G.coroot_root k 1 where
  V := V
  weight := lieWeightSpace ρ
  iSupIndep_weight := iSupIndep_lieWeightSpace ρ
  iSup_weight := hρ
  E i := ρ (e G k i)
  F i := ρ (f G k i)
  E_mem i x v hv := mem_lieWeightSpace.2 fun μ => by
    have h1 := apply_lie ρ (h G k μ) (e G k i) v
    rw [lie_h_e, map_smul, LinearMap.smul_apply, mem_lieWeightSpace.1 hv, map_smul] at h1
    rw [map_add, Int.cast_add, add_smul, add_comm, h1, sub_add_cancel]
  F_mem i x v hv := mem_lieWeightSpace.2 fun μ => by
    have h1 := apply_lie ρ (h G k μ) (f G k i) v
    rw [lie_h_f, map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply,
      mem_lieWeightSpace.1 hv, map_smul] at h1
    rw [map_sub, Int.cast_sub, sub_smul, sub_eq_add_neg, h1, add_sub_cancel]
  lie_self i x v hv := by
    rw [← apply_lie, lie_e_f, mem_lieWeightSpace.1 hv, one_pow, qInt_one_unit]
  lie_of_ne i j hij := LinearMap.ext fun v => by
    have h1 := apply_lie ρ (e G k i) (f G k j) v
    rw [lie_e_f_of_ne G k hij, map_zero, LinearMap.zero_apply, eq_comm, sub_eq_zero] at h1
    exact h1
  serre_E i j hij := by
    have h1 := congrArg ρ (serre_e G k hij)
    rw [map_ad_pow, map_zero, LieAlgebra.ad_eq_lmul_left_sub_lmul_right] at h1
    rw [one_pow, Classical.qSerre_one_eq_ad_pow]
    exact h1
  serre_F i j hij := by
    have h1 := congrArg ρ (serre_f G k hij)
    rw [map_ad_pow, map_zero, LieAlgebra.ad_eq_lmul_left_sub_lmul_right] at h1
    rw [one_pow, Classical.qSerre_one_eq_ad_pow]
    exact h1

end OfLieHom

/-- The Lie algebra is spanned by the vectors that are weight vectors for its adjoint action. -/
theorem iSup_lieWeightSpace_ad {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) (k : Type u) [Field k] [CharZero k] :
    ⨆ x, lieWeightSpace (LieAlgebra.ad k (G.lieAlgebra k)) x = ⊤ := by
  set W := ⨆ x, lieWeightSpace (LieAlgebra.ad k (G.lieAlgebra k)) x
  have hmem {x : Λ} {a : G.lieAlgebra k} (ha : ∀ μ, ⁅h G k μ, a⁆ = ((μ x : ℤ) : k) • a) : a ∈ W :=
    Submodule.mem_iSup_of_mem x (mem_lieWeightSpace.2 ha)
  refine eq_top_iff.2 fun a _ => ?_
  refine mem_of_generators G k
    { W with
      lie_mem' := fun {a b} ha hb => ?_ } (fun ν => ?_) (fun i => ?_) (fun i => ?_) a
  · induction ha using Submodule.iSup_induction' with
    | mem x a ha =>
      induction hb using Submodule.iSup_induction' with
      | mem y b hb =>
        refine hmem (x := x + y) fun μ => ?_
        have h1 : ⁅h G k μ, a⁆ = ((μ x : ℤ) : k) • a := mem_lieWeightSpace.1 ha μ
        have h2 : ⁅h G k μ, b⁆ = ((μ y : ℤ) : k) • b := mem_lieWeightSpace.1 hb μ
        rw [leibniz_lie, h1, h2, smul_lie, lie_smul, ← add_smul, map_add, Int.cast_add]
      | zero => rw [lie_zero]; exact zero_mem W
      | add b c _ _ hb hc => rw [lie_add]; exact W.add_mem hb hc
    | zero => rw [zero_lie]; exact zero_mem W
    | add a c _ _ ha hc => rw [add_lie]; exact W.add_mem ha hc
  · exact hmem (x := 0) fun μ => by rw [lie_h_h, map_zero, Int.cast_zero, zero_smul]
  · exact hmem fun μ => lie_h_e G k μ i
  · refine hmem (x := -G.root i) fun μ => ?_
    rw [lie_h_f, map_neg, Int.cast_neg, neg_smul]

section GlTwo

variable (k : Type u) [Field k] [CharZero k]

/-- The action of the Lie algebra of `GL₂` on the column vectors. -/
def glTwoHom : gl2.lieAlgebra k →ₗ⁅k⁆ Module.End k (Fin 2 → k) :=
  (lieEquivMatrix' (R := k) (n := Fin 2)).symm.toLieHom.comp (gl2Rep k)

theorem glTwoHom_apply (x : gl2.lieAlgebra k) (v : Fin 2 → k) :
    glTwoHom k x v = (gl2Rep k x).mulVec v := rfl

/-- The column vectors are spanned by weight vectors. -/
theorem iSup_glTwoHom : ⨆ x, lieWeightSpace (glTwoHom k) x = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  have h0 : ![v 0, 0] ∈ lieWeightSpace (glTwoHom k) ((1 : ℤ), (0 : ℤ)) := by
    refine mem_lieWeightSpace.2 fun μ => ?_
    rw [glTwoHom_apply, gl2Rep_h]
    ext i
    fin_cases i <;> simp [mul_comm]
  have h1 : ![0, v 1] ∈ lieWeightSpace (glTwoHom k) ((0 : ℤ), (1 : ℤ)) := by
    refine mem_lieWeightSpace.2 fun μ => ?_
    rw [glTwoHom_apply, gl2Rep_h]
    ext i
    fin_cases i <;> simp [mul_comm]
  have hv : v = ![v 0, 0] + ![0, v 1] := by
    ext i
    fin_cases i <;> simp
  rw [hv]
  exact add_mem (Submodule.mem_iSup_of_mem _ h0) (Submodule.mem_iSup_of_mem _ h1)

/-- The **vector representation** of `GL₂`. -/
def glTwoVector : WeightRep gl2.coroot_root k 1 :=
  ofLieHom (glTwoHom k) (iSup_glTwoHom k)

/-- The operator `E` of the vector representation. -/
theorem glTwoVector_E (i : Fin 1) (v : Fin 2 → k) :
    (glTwoVector k).E i v = (![v 1, 0] : Fin 2 → k) := by
  refine (glTwoHom_apply k (e gl2 k i) v).trans ?_
  rw [gl2Rep_e]
  ext j
  fin_cases j <;> simp [Matrix.vecHead, Matrix.vecTail]

/-- The operator `F` of the vector representation. -/
theorem glTwoVector_F (i : Fin 1) (v : Fin 2 → k) :
    (glTwoVector k).F i v = (![0, v 0] : Fin 2 → k) := by
  refine (glTwoHom_apply k (f gl2 k i) v).trans ?_
  rw [gl2Rep_f]
  ext j
  fin_cases j <;> simp [Matrix.vecHead]

end GlTwo

end Published3.QuantumGroup.WeightRep

end
