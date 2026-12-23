/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.PointSplitting
import Canon.Lemmas.KTheory.Spinors.Lift
import Mathlib.Topology.Homotopy.Product

/-!
# Spinors of representations of a power of a matrix group

A power `G^ι` of a group of unitary matrices is the group of block diagonal matrices with blocks
in `G`, simply connected with `G`.  So an orthogonal representation of even dimension of a power
of a simply connected compact group of matrices has a module of spinors.

## Main results

* `QuantisationTheory.SurfaceCorrespondence.simplyConnectedSpace_pi`: products keep simple
  connectivity.
* `QuantisationTheory.SurfaceCorrespondence.nonempty_spinorModule_pi`: the spinors.
-/

noncomputable section

open Matrix NormedSpace Filter Topology KTheory KTheory.ConjugationTwisting
open scoped Matrix.Norms.L2Operator

namespace QuantisationTheory.SurfaceCorrespondence

/-- A product of simply connected spaces is simply connected. -/
theorem simplyConnectedSpace_pi {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, SimplyConnectedSpace (X i)] : SimplyConnectedSpace (∀ i, X i) := by
  rw [simply_connected_iff_paths_homotopic]
  refine ⟨⟨⟨fun i => (inferInstance : PathConnectedSpace (X i)).nonempty.some⟩, fun x y =>
    ⟨Path.pi fun i => PathConnectedSpace.somePath (x i) (y i)⟩⟩, fun x y => ⟨fun p q => ?_⟩⟩
  rw [← Path.Homotopic.pi_proj p, ← Path.Homotopic.pi_proj q]
  exact congrArg _ (funext fun i => Subsingleton.elim _ _)

variable {n : Type*} [Fintype n] [DecidableEq n] (G : Subgroup (Matrix.unitaryGroup n ℂ))
  (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- A tuple of group elements as the block diagonal unitary matrix. -/
def blockHom : (ι → G) →* Matrix.unitaryGroup (n × ι) ℂ where
  toFun u := ⟨blockDiagonal fun k => toMatrix G (u k), by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, blockDiagonal_conjTranspose,
      ← blockDiagonal_mul, ← blockDiagonal_one]
    exact congrArg blockDiagonal (funext fun k =>
      Matrix.mem_unitaryGroup_iff.1 (u k : Matrix.unitaryGroup n ℂ).2)⟩
  map_one' := Subtype.ext blockDiagonal_one
  map_mul' u v := Subtype.ext (blockDiagonal_mul (fun k => toMatrix G (u k)) fun k =>
    toMatrix G (v k))

/-- The group of these matrices. -/
def blockGroup : Subgroup (Matrix.unitaryGroup (n × ι) ℂ) :=
  (blockHom G ι).range

variable {G ι}

/-- The block diagonal matrix determines the tuple. -/
theorem blockHom_injective : Function.Injective (blockHom G ι) := fun u v h => funext fun k =>
  have h' : blockDiagonal (fun k => toMatrix G (u k)) = blockDiagonal fun k => toMatrix G (v k) :=
    congrArg Subtype.val h
  injective_toMatrix (congrFun (blockDiagonal_injective h') k)

variable (G ι) in
/-- The power of the group is the group of block diagonal matrices. -/
def blockEquiv : (ι → G) ≃* blockGroup G ι :=
  MonoidHom.ofInjective blockHom_injective

/-- The matrix of a tuple. -/
theorem toMatrix_blockEquiv (u : ι → G) :
    toMatrix (blockGroup G ι) (blockEquiv G ι u) = blockDiagonal fun k => toMatrix G (u k) :=
  rfl

/-- The equivalence is continuous. -/
theorem continuous_blockEquiv : Continuous (blockEquiv G ι) := by
  refine Topology.IsInducing.subtypeVal.continuous_iff.2
    (Topology.IsInducing.subtypeVal.continuous_iff.2 ?_)
  exact (continuous_pi fun k => (continuous_subtype_val.comp continuous_subtype_val).comp
    (continuous_apply k)).matrix_blockDiagonal

variable [CompactSpace G]

/-- The power of the group and the group of block diagonal matrices are homeomorphic. -/
def blockHomeomorph : (ι → G) ≃ₜ blockGroup G ι :=
  continuous_blockEquiv.homeoOfEquivCompactToT2 (f := (blockEquiv G ι).toEquiv)

/-- The group of block diagonal matrices is compact. -/
theorem compactSpace_blockGroup : CompactSpace (blockGroup G ι) :=
  blockHomeomorph.compactSpace

/-- The inverse equivalence is continuous. -/
theorem continuous_blockEquiv_symm : Continuous (blockEquiv G ι).symm :=
  blockHomeomorph.symm.continuous

variable [SimplyConnectedSpace (matrixSubmonoid G)]

/-- The block diagonal matrices with blocks in a simply connected group are simply connected. -/
theorem simplyConnectedSpace_blockGroup :
    SimplyConnectedSpace (matrixSubmonoid (blockGroup G ι)) := by
  have := simplyConnectedSpace_group (G := G) ‹_›
  have := simplyConnectedSpace_pi (X := fun _ : ι => G)
  have := compactSpace_blockGroup (G := G) (ι := ι)
  let ε : blockGroup G ι ≃* matrixSubmonoid (blockGroup G ι) :=
    (blockGroup G ι).toSubmonoid.equivMapOfInjective _ Subtype.val_injective
  have hc : Continuous ε.toEquiv := Topology.IsInducing.subtypeVal.continuous_iff.2
    (continuous_subtype_val.comp continuous_subtype_val :
      Continuous fun g : blockGroup G ι => toMatrix (blockGroup G ι) g)
  exact (blockHomeomorph.trans hc.homeoOfEquivCompactToT2).symm.toHomotopyEquiv.simplyConnectedSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [T2Space V] [MulAction (ι → G) V] {q : V → ℝ}

/-- **Spinors of an orthogonal representation of a power.**  Let a power of a simply connected
compact group of unitary matrices act on `V`, in which `q` is the squared length for the
coordinates `e` and is invariant, let `D X` be the derivative of the action at the tuple `X` of
the Lie algebra, and let `D` respect brackets there.  If the dimension is even there is a module
of spinors. -/
theorem nonempty_spinorModule_pi {m : ℕ} (e : V ≃ₗ[ℝ] (Fin (2 * m) → ℝ))
    (hq : ∀ v, q v = e v ⬝ᵥ e v) (hinv : ∀ (u : ι → G) v, q (u • v) = q v)
    (D : (ι → Matrix n n ℂ) →ₗ[ℝ] V →ₗ[ℝ] V)
    (hder : ∀ X, (∀ k, X k ∈ Gauge.lieAlgebra (matrixSubmonoid G)) → ∀ γ : ℝ → ι → G,
      (∀ t k, toMatrix G (γ t k) = exp (t • X k)) →
        ∀ v, HasDerivAt (fun t => e (γ t • v)) (e (D X v)) 0)
    (hbr : ∀ X Y, (∀ k, X k ∈ Gauge.lieAlgebra (matrixSubmonoid G)) →
      (∀ k, Y k ∈ Gauge.lieAlgebra (matrixSubmonoid G)) → ∀ v,
        D (fun k => X k * Y k - Y k * X k) v = D X (D Y v) - D Y (D X v)) :
    Nonempty (SpinorModule (ι → G) V q) := by
  let +nondep : NormedAlgebra ℚ (Matrix (n × ι) (n × ι) ℂ) := .restrictScalars ℚ ℝ _
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  have := compactSpace_blockGroup (G := G) (ι := ι)
  have := simplyConnectedSpace_blockGroup (G := G) (ι := ι)
  let _ : MulAction (blockGroup G ι) V := MulAction.compHom V (blockEquiv G ι).symm.toMonoidHom
  -- the Lie algebra of the block diagonal group
  have hlie : ∀ X, ∀ γ : ℝ → blockGroup G ι,
      (∀ t : ℝ, toMatrix (blockGroup G ι) (γ t) = exp (t • X)) →
      X = blockDiagonal (blockDiag X) ∧
        (∀ k, blockDiag X k ∈ Gauge.lieAlgebra (matrixSubmonoid G)) ∧
        ∀ t k, toMatrix G ((blockEquiv G ι).symm (γ t) k) = exp (t • blockDiag X k) := by
    intro X γ hγ
    have hsym : ∀ t, exp (t • X) = blockDiagonal fun k =>
        toMatrix G ((blockEquiv G ι).symm (γ t) k) := fun t => by
      rw [← hγ, ← toMatrix_blockEquiv, MulEquiv.apply_symm_apply]
    have hX : X = blockDiagonal (blockDiag X) := by
      ext ⟨i, k⟩ ⟨j, l⟩
      rcases eq_or_ne k l with rfl | hkl
      · rw [blockDiagonal_apply_eq]
        rfl
      · rw [blockDiagonal_apply_ne _ _ _ hkl]
        have h1 := ((LinearMap.toContinuousLinearMap
          (entryLinearMap ℝ ℂ (i, k) (j, l))).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
            (hasDerivAt_exp_smul_const X (0 : ℝ)))
        have h2 : HasDerivAt (fun _ : ℝ => (0 : ℂ)) (X (i, k) (j, l)) 0 := by
          refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
          · show (0 : ℂ) = exp (t • X) (i, k) (j, l)
            rw [hsym, blockDiagonal_apply_ne _ _ _ hkl]
          · simp
        exact h2.unique (hasDerivAt_const _ _)
    have hexp : ∀ t k, toMatrix G ((blockEquiv G ι).symm (γ t) k) = exp (t • blockDiag X k) := by
      intro t k
      have h := hsym t
      rw [hX, ← blockDiagonal_smul, Matrix.exp_blockDiagonal] at h
      rw [← congrFun (blockDiagonal_injective h) k, Pi.coe_exp, Pi.smul_apply]
    exact ⟨hX, fun k t => Submonoid.mem_map.2
      ⟨_, ((blockEquiv G ι).symm (γ t) k).2, hexp t k⟩, hexp⟩
  have hmem : ∀ X ∈ Gauge.lieAlgebra (matrixSubmonoid (blockGroup G ι)),
      X = blockDiagonal (blockDiag X) ∧
        ∀ k, blockDiag X k ∈ Gauge.lieAlgebra (matrixSubmonoid G) := fun X hX => by
    choose a ha hat using fun t => Submonoid.mem_map.1 (hX t)
    exact (hlie X (fun t => ⟨a t, ha t⟩) hat).imp id And.left
  let bd : Matrix (n × ι) (n × ι) ℂ →ₗ[ℝ] ι → Matrix n n ℂ :=
    { toFun := blockDiag
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨S⟩ := KTheory.Spinors.nonempty_spinorModule (G := blockGroup G ι) e hq
    (fun g v => hinv _ v) (D ∘ₗ bd)
    (fun X γ hγ v => hder _ (hlie X γ hγ).2.1 (fun t => (blockEquiv G ι).symm (γ t))
      (hlie X γ hγ).2.2 v)
    fun X hX Y hY v => by
      obtain ⟨eX, hX'⟩ := hmem X hX
      obtain ⟨eY, hY'⟩ := hmem Y hY
      show D (blockDiag (X * Y - Y * X)) v = _
      rw [show blockDiag (X * Y - Y * X) =
        fun k => blockDiag X k * blockDiag Y k - blockDiag Y k * blockDiag X k by
          conv_lhs => rw [eX, eY, ← blockDiagonal_mul, ← blockDiagonal_mul,
            ← blockDiagonal_sub, blockDiag_blockDiagonal]
          rfl]
      exact hbr _ _ hX' hY' v
  exact ⟨{
    S with
    rep := S.rep.comp (blockEquiv G ι).toMonoidHom
    continuous_rep := S.continuous_rep.comp continuous_blockEquiv
    rep_mem_unitary := fun u => S.rep_mem_unitary _
    rep_even := fun u => S.rep_even _
    rep_clifford := fun u v => by
      have h := S.rep_clifford (blockEquiv G ι u) v
      rwa [show blockEquiv G ι u • v = u • v from
        congrArg (· • v) ((blockEquiv G ι).symm_apply_apply u)] at h }⟩

end QuantisationTheory.SurfaceCorrespondence

end
