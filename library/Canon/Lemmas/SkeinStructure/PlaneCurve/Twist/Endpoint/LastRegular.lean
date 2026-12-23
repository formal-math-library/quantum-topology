/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.ChiProduct
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.PiecewiseRational
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Weighted
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Endpoint.LastChains
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Sweep.LevelFlags
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.TupleSubspace
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# The chains over a family of ideals

The projector of a chain over an ideal is piecewise rational in those of the ideal and of the flag,
and those are piecewise rational in the projector of the chain, being projectors on preimages.  So
over a constructible family of ideals with a rational frame the chains of the level flags of one
pair form a constructible set whose Euler characteristic is the product.

## Main definitions

* `SkeinStructure.PlaneCurve.lastChainMatrix`: the projector of a chain over an ideal.

## Main results

* `SkeinStructure.PlaneCurve.subspaceCoord_lastChain`.
* `SkeinStructure.PlaneCurve.isConstructible_and_chi_lastChain`: the product.
-/

open Set Module Matrix
open SkeinStructure.Constructible

noncomputable section

namespace SkeinStructure.PlaneCurve

section

variable {σ ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
/-- The range projector of a piecewise rational matrix is piecewise rational. -/
theorem isPiecewiseRationalOn_rangeProjector {X : Set (σ → ℝ)} (hX : IsConstructible X)
    {M : (σ → ℝ) → Matrix ι κ ℂ} (hM : ∀ i k, IsPiecewiseRationalOn (fun x => M x i k) X)
    (a b : ι) : IsPiecewiseRationalOn (fun x => rangeProjector (M x) a b) X := by
  obtain ⟨N, S, hS, hc, hr⟩ := IsPiecewiseRationalOn.exists_common
    (φ := fun (p : ι × κ) x => M x p.1 p.2) fun p => hM p.1 p.2
  refine IsPiecewiseRationalOn.of_cover S hS hc fun k => ?_
  have hk : ∀ i j, IsPiecewiseRationalOn (fun x => ((M x)ᴴ) i j) (X ∩ S k) := fun i j =>
    (hr k (j, i)).conj.isPiecewiseRationalOn
  have h1 : IsPiecewiseRationalOn (fun _ : σ → ℝ => (1 : Matrix ι ι ℂ) a b) (X ∩ S k) :=
    IsPiecewiseRationalOn.const _ _
  have h2 : IsPiecewiseRationalOn (fun x => kernelProjector (M x)ᴴ a b) (X ∩ S k) :=
    isPiecewiseRationalOn_kernelProjector (hX.inter (hS k)) (M := fun x => (M x)ᴴ) hk a b
  refine (h1.sub h2).congr fun x _ => ?_
  rw [rangeProjector, Matrix.sub_apply]

/-- The projector of a preimage under a matrix. -/
theorem subspaceCoord_comap_toLin' (U : Submodule ℂ (ι → ℂ)) (N : Matrix ι κ ℂ) :
    subspaceCoord (U.comap N.toLin') =
      matrixCoord (kernelProjector ((1 - toMatrix (subspaceCoord U)) * N)) := by
  rw [← subspaceCoord_ker]
  congr 1
  ext v
  rw [Submodule.mem_comap, ← toMatrix_subspaceCoord_mulVec_eq_self_iff, LinearMap.mem_ker,
    Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec,
    Matrix.one_mulVec, sub_eq_zero]
  exact eq_comm

end

variable {n L L' D : ℕ} {μ : YoungDiagram} {σ : Type}

/-- The matrix of `x ^ e` on the vectors of the short window. -/
def extendShiftMatrix (n L L' e : ℕ) : Matrix (Fin L × Fin n) (Fin L' × Fin n) ℂ :=
  LinearMap.toMatrix' ((mulX L n ^ e) ∘ₗ extendLevel n L L')

/-- The projector on the lift of a subspace, from those of the ideal and of the subspace. -/
def lastLiftProjector (h : L' ≤ L) (p : Matrix (Fin L' × Fin n) (Fin L' × Fin n) ℂ)
    (φ : Matrix (Fin n) (Fin L' × Fin n) ℂ) (π : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin L × Fin n) (Fin L × Fin n) ℂ :=
  kernelProjector (fromRows ((1 - p) * LinearMap.toMatrix' (restrictLevel n h))
    ((1 - π) * (φ * LinearMap.toMatrix' (restrictLevel n h))))

/-- The projector on the level `c` of a flag, from those of its members. -/
def flagLevelProjector (c : ℤ) (P : μ.cells → Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  rangeProjector (Matrix.of fun i (z : μ.cells × Fin n) =>
    if c ≤ content z.1.1 then P z.1 i z.2 else 0)

/-- The projector of the chain of a flag over an ideal, from those of the ideal and of the members
of the flag. -/
def lastChainMatrix (h : L' ≤ L) (D : ℕ) (p : Matrix (Fin L' × Fin n) (Fin L' × Fin n) ℂ)
    (φ : Matrix (Fin n) (Fin L' × Fin n) ℂ) (P : μ.cells → Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin D × (Fin L × Fin n)) (Fin D × (Fin L × Fin n)) ℂ :=
  tupleProjector fun u : Fin D => rangeProjector (LinearMap.toMatrix' (mulX L n ^ lastShift n u) *
    lastLiftProjector h p φ (flagLevelProjector (lastLevel n D u) P))

/-- The projector of a level of a flag. -/
theorem subspaceCoord_flagLevel (F : μ.cells → Submodule ℂ (Fin n → ℂ)) (c : ℤ) :
    subspaceCoord (flagLevel μ (tupleSubspace F) c) =
      matrixCoord (flagLevelProjector c fun q => toMatrix (subspaceCoord (F q))) := by
  rw [flagLevelProjector, ← subspaceCoord_range]
  congr 1
  simp only [flagLevel, map_funLeft_tupleSubspace]
  refine le_antisymm (iSup₂_le fun q hq v hv => ?_) ?_
  · refine ⟨fun z => if z.1 = q then v z.2 else 0, funext fun i => ?_⟩
    rw [Matrix.toLin'_apply]
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hq] using
      congrFun ((toMatrix_subspaceCoord_mulVec_eq_self_iff (F q) v).2 hv) i
  · rintro _ ⟨w, rfl⟩
    rw [show (Matrix.of fun i (z : μ.cells × Fin n) => if c ≤ content z.1.1 then
        toMatrix (subspaceCoord (F z.1)) i z.2 else 0).toLin' w = ∑ q : μ.cells,
        if c ≤ content q.1 then toMatrix (subspaceCoord (F q)) *ᵥ (fun k => w (q, k)) else 0 from
      funext fun i => by
        simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply, ite_apply]]
    refine Submodule.sum_mem _ fun q _ => ?_
    split_ifs with hq
    · exact Submodule.mem_iSup_of_mem q
        (Submodule.mem_iSup_of_mem hq (toMatrix_subspaceCoord_mulVec_mem _ _))
    · exact zero_mem _

/-- The projector of a chain over an ideal. -/
theorem subspaceCoord_lastChain (h : L' ≤ L) (W : Submodule ℂ (Fin L' × Fin n → ℂ))
    (φ : Matrix (Fin n) (Fin L' × Fin n) ℂ) (F : μ.cells → Submodule ℂ (Fin n → ℂ)) :
    subspaceCoord (lastChain h D W φ (tupleSubspace F)) = matrixCoord
      (lastChainMatrix h D (toMatrix (subspaceCoord W)) φ
        fun q => toMatrix (subspaceCoord (F q))) := by
  have hlift : ∀ U, subspaceCoord (lastLift h W φ U) = matrixCoord
      (lastLiftProjector h (toMatrix (subspaceCoord W)) φ (toMatrix (subspaceCoord U))) :=
      fun U => by
    rw [lastLiftProjector, ← subspaceCoord_ker]
    congr 1
    ext v
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, fromRows_mulVec, ← Sum.elim_zero_zero,
      Sum.elim_eq_iff]
    simp only [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, Matrix.sub_mulVec,
      Matrix.one_mulVec, sub_eq_zero]
    exact and_congr ((toMatrix_subspaceCoord_mulVec_eq_self_iff W _).symm.trans eq_comm)
      ((toMatrix_subspaceCoord_mulVec_eq_self_iff U _).symm.trans eq_comm)
  rw [lastChain, subspaceCoord_tupleSubspace]
  refine congrArg (fun A => matrixCoord (tupleProjector A)) (funext fun u => ?_)
  rw [← Matrix.toLin'_toMatrix' (mulX L n ^ lastShift n (u : ℕ)),
    subspaceCoord_map_eq_rangeProjector, toMatrix_matrixCoord, hlift, toMatrix_matrixCoord, subspaceCoord_flagLevel,
    toMatrix_matrixCoord, LinearMap.toMatrix'_toLin']

/-- The projector of a chain is piecewise rational in piecewise rational data. -/
theorem isPiecewiseRationalOn_lastChainMatrix (h : L' ≤ L) {X : Set (σ → ℝ)}
    (hX : IsConstructible X)
    {p : (σ → ℝ) → Matrix (Fin L' × Fin n) (Fin L' × Fin n) ℂ}
    {φ : (σ → ℝ) → Matrix (Fin n) (Fin L' × Fin n) ℂ}
    {P : (σ → ℝ) → μ.cells → Matrix (Fin n) (Fin n) ℂ}
    (hp : ∀ i k, IsPiecewiseRationalOn (fun x => p x i k) X)
    (hφ : ∀ i k, IsPiecewiseRationalOn (fun x => φ x i k) X)
    (hP : ∀ q i k, IsPiecewiseRationalOn (fun x => P x q i k) X)
    (a b : Fin D × (Fin L × Fin n)) :
    IsPiecewiseRationalOn (fun x => lastChainMatrix h D (p x) (φ x) (P x) a b) X := by
  by_cases hab : a.1 = b.1
  swap
  · simpa [lastChainMatrix, tupleProjector, hab] using IsPiecewiseRationalOn.const 0 X
  set R := LinearMap.toMatrix' (restrictLevel n h)
  have hR : ∀ i k, IsPiecewiseRationalOn (fun _ => R i k) X := fun i k =>
    IsPiecewiseRationalOn.const _ _
  let c := lastLevel n D a.1
  let M : (σ → ℝ) → Matrix (Fin n) (μ.cells × Fin n) ℂ := fun x =>
    Matrix.of fun i z => if c ≤ content z.1.1 then P x z.1 i z.2 else 0
  have hM : ∀ i z, IsPiecewiseRationalOn (fun x => M x i z) X := fun i z => by
    simp only [M, Matrix.of_apply]
    by_cases hz : c ≤ content z.1.1
    · simpa [hz] using hP z.1 i z.2
    · simpa [hz] using IsPiecewiseRationalOn.const 0 X
  let π : (σ → ℝ) → Matrix (Fin n) (Fin n) ℂ := fun x => rangeProjector (M x)
  have hπ : ∀ i k, IsPiecewiseRationalOn (fun x => π x i k) X :=
    isPiecewiseRationalOn_rangeProjector (M := M) hX hM
  let N : (σ → ℝ) → Matrix ((Fin L' × Fin n) ⊕ Fin n) (Fin L × Fin n) ℂ := fun x =>
    fromRows ((1 - p x) * R) ((1 - π x) * (φ x * R))
  have hN : ∀ i k, IsPiecewiseRationalOn (fun x => N x i k) X := by
    rintro (i | i) k
    · refine (isPiecewiseRationalOn_mul_apply (A := fun x => 1 - p x) (B := fun _ => R)
        (fun i j => ?_) hR i k).congr fun x _ => ?_
      · exact ((IsPiecewiseRationalOn.const _ X).sub (hp i j)).congr fun x _ => by
          rw [Matrix.sub_apply]
      · simp only [N, fromRows_apply_inl]
    · refine (isPiecewiseRationalOn_mul_apply (A := fun x => 1 - π x) (B := fun x => φ x * R)
        (fun i j => ?_) (isPiecewiseRationalOn_mul_apply (B := fun _ => R) hφ hR) i k).congr
        fun x _ => ?_
      · exact ((IsPiecewiseRationalOn.const _ X).sub (hπ i j)).congr fun x _ => by
          rw [Matrix.sub_apply]
      · simp only [N, fromRows_apply_inr]
  let A := LinearMap.toMatrix' (mulX L n ^ lastShift n a.1)
  have hA : ∀ i k, IsPiecewiseRationalOn (fun x => (A * kernelProjector (N x)) i k) X :=
    isPiecewiseRationalOn_mul_apply (A := fun _ => A) (B := fun x => kernelProjector (N x))
      (fun i k => IsPiecewiseRationalOn.const _ _)
      (isPiecewiseRationalOn_kernelProjector (M := N) hX hN)
  refine (isPiecewiseRationalOn_rangeProjector (M := fun x => A * kernelProjector (N x)) hX hA
    a.2 b.2).congr fun x _ => ?_
  simp only [A, N, π, M, c, R, lastChainMatrix, tupleProjector, if_pos hab, lastLiftProjector,
    flagLevelProjector]

/-- **Chains over a family of ideals.** Over a constructible family of ideals with a rational
frame the chains of the level flags of a pair form a constructible set, with the Euler
characteristic of the product. -/
theorem isConstructible_and_chi_lastChain (h : L' ≤ L) (hL : L' + n ≤ L)
    (hμ : μ.cells.card = n) (hD : 2 * n + 2 ≤ D)
    {X : Set (Submodule ℂ (Fin L' × Fin n → ℂ))} (hX : IsConstructible (subspaceCoord '' X))
    (g : ((Fin L' × Fin n) × (Fin L' × Fin n) × Bool → ℝ) → Matrix (Fin L' × Fin n) (Fin n) ℂ)
    (φ : ((Fin L' × Fin n) × (Fin L' × Fin n) × Bool → ℝ) → Matrix (Fin n) (Fin L' × Fin n) ℂ)
    (hg : ∀ i j, IsRationalOn (fun x => g x i j) (subspaceCoord '' X))
    (hφ : ∀ i j, IsRationalOn (fun x => φ x i j) (subspaceCoord '' X))
    (hgW : ∀ W ∈ X, ∀ z, g (subspaceCoord W) *ᵥ z ∈ W)
    (hφg : ∀ W ∈ X, φ (subspaceCoord W) * g (subspaceCoord W) = 1)
    (a : End ℂ (Fin n → ℂ)) (η : Dual ℂ (Fin n → ℂ)) :
    IsConstructible (subspaceCoord ''
        {C | ∃ W ∈ X, ∃ P ∈ levelFlags μ 1 (fun _ => ⊤) a η,
          C = lastChain h D W (φ (subspaceCoord W)) P}) ∧
      subspaceChi {C | ∃ W ∈ X, ∃ P ∈ levelFlags μ 1 (fun _ => ⊤) a η,
          C = lastChain h D W (φ (subspaceCoord W)) P} =
        subspaceChi X * subspaceChi (levelFlags μ 1 (fun _ => ⊤) a η) := by
  set S := levelFlags μ 1 (fun _ => (⊤ : Submodule ℂ (Fin n → ℂ))) a η
  set A := subspaceCoord '' X
  set B := subspaceCoord '' S
  set T := {C | ∃ W ∈ X, ∃ P ∈ S, C = lastChain h D W (φ (subspaceCoord W)) P}
  have hB : IsConstructible B := by
    convert isConstructible_levelFlags (μ := μ) (σ := 1) (D := 1) (fun _ : Fin n => 0)
      (fun _ => 0) a η using 3
    funext c
    exact (eq_top_iff.2 fun v _ => mem_gradePiece_iff.2 fun i hi => absurd rfl hi).symm
  have hn1 : n + 1 < D := by omega
  -- the data read off from a chain
  let x : ((Fin D × (Fin L × Fin n)) × (Fin D × (Fin L × Fin n)) × Bool → ℝ) →
      Matrix (Fin L' × Fin n) (Fin L' × Fin n) ℂ := fun y =>
    kernelProjector ((1 - componentMatrix (⟨n + 1, hn1⟩ : Fin D) y) * extendShiftMatrix n L L' n)
  let u : μ.cells → Fin D := fun q =>
    ⟨cellResidue D (D - 1) q.1, cellResidue_lt (by omega) q.1⟩
  let s : ((Fin D × (Fin L × Fin n)) × (Fin D × (Fin L × Fin n)) × Bool → ℝ) →
      μ.cells → Matrix (Fin n) (Fin n) ℂ := fun y q =>
    kernelProjector ((1 - componentMatrix (u q) y) *
      (extendShiftMatrix n L L' (lastShift n (u q)) * g (matrixCoord (x y))))
  let F : (((Fin L' × Fin n) × (Fin L' × Fin n) × Bool) ⊕
        ((μ.cells × Fin n) × (μ.cells × Fin n) × Bool) → ℝ) → _ → ℝ := fun z =>
    matrixCoord (lastChainMatrix (μ := μ) h D (toMatrix (z ∘ Sum.inl)) (φ (z ∘ Sum.inl))
      fun q => componentMatrix q (z ∘ Sum.inr))
  let G : ((Fin D × (Fin L × Fin n)) × (Fin D × (Fin L × Fin n)) × Bool → ℝ) → _ → ℝ := fun y =>
    Sum.elim (matrixCoord (x y)) (matrixCoord (tupleProjector (s y)))
  have hF : ∀ W, ∀ P ∈ S, F (Sum.elim (subspaceCoord W) (subspaceCoord P)) =
      subspaceCoord (lastChain h D W (φ (subspaceCoord W)) P) := by
    rintro W _ ⟨b, -, -, -, rfl⟩
    rw [subspaceCoord_lastChain]
    simp only [F, Sum.elim_comp_inl, Sum.elim_comp_inr, componentMatrix_subspaceCoord]
  have hG : ∀ W ∈ X, ∀ P ∈ S, G (subspaceCoord (lastChain h D W (φ (subspaceCoord W)) P)) =
      Sum.elim (subspaceCoord W) (subspaceCoord P) := by
    rintro W hW _ ⟨b, -, -, -, rfl⟩
    set P := tupleSubspace fun q : μ.cells => levelSpan μ 1 b (1 * content q.1)
    have hmem : ∀ (v : Fin D), componentMatrix v
        (subspaceCoord (lastChain h D W (φ (subspaceCoord W)) P)) =
        toMatrix (subspaceCoord (chainMember D (lastChain h D W (φ (subspaceCoord W)) P) v)) :=
      fun v => by rw [lastChain, componentMatrix_subspaceCoord, chainMember_tupleSubspace _ v.2]
    have hx : matrixCoord (x (subspaceCoord (lastChain h D W (φ (subspaceCoord W)) P))) =
        subspaceCoord W := by
      simp only [x, hmem, extendShiftMatrix]
      rw [← subspaceCoord_comap_toLin', Matrix.toLin'_toMatrix']
      exact congrArg subspaceCoord (lastIdeal_lastChain h hL hn1 hμ.le hD W _ b)
    refine congrArg₂ Sum.elim hx ?_
    conv_rhs => rw [show P = lastFlag μ D (g (subspaceCoord W))
      (lastChain h D W (φ (subspaceCoord W)) P) from (lastFlag_lastChain h hL hμ.le hD W
        (hgW W hW) (hφg W hW) b).symm]
    rw [lastFlag, subspaceCoord_tupleSubspace]
    refine congrArg (fun M => matrixCoord (tupleProjector M)) (funext fun q => ?_)
    simp only [s, hx, hmem, u]
    rw [show (mulX L n ^ lastShift n (cellResidue D (D - 1) q.1)) ∘ₗ extendLevel n L L' ∘ₗ
        (g (subspaceCoord W)).toLin' = (extendShiftMatrix n L L'
          (lastShift n (cellResidue D (D - 1) q.1)) * g (subspaceCoord W)).toLin' by
      rw [Matrix.toLin'_mul, extendShiftMatrix, Matrix.toLin'_toMatrix', LinearMap.comp_assoc],
      subspaceCoord_comap_toLin', toMatrix_matrixCoord]
  -- the domain of the inverse
  set R := range (subspaceCoord : Submodule ℂ (Fin D × (Fin L × Fin n) → ℂ) → _)
  have hR : IsConstructible R := isAlgebraic_range_subspaceCoord.isConstructible
  have hcomp : ∀ (v : Fin D) i k, IsPiecewiseRationalOn
      (fun y => (1 - componentMatrix v y : Matrix (Fin L × Fin n) (Fin L × Fin n) ℂ) i k) R :=
    fun v i k => (IsPiecewiseRationalOn.const _ R).sub
      ((isRationalOn_componentMatrix v i k).isPiecewiseRationalOn)
  have hx : ∀ i k, IsPiecewiseRationalOn (fun y => x y i k) R :=
    isPiecewiseRationalOn_kernelProjector hR
      (isPiecewiseRationalOn_mul_apply (hcomp _) fun i k => .const _ _)
  set Y₁ := R ∩ (fun y => matrixCoord (x y)) ⁻¹' A
  have hY₁ : IsConstructible Y₁ := isConstructible_preimage_of_piecewiseRational hR
    (IsPiecewiseRationalOn.matrixCoord_apply hx) hX
  have hx₁ : ∀ i k, IsPiecewiseRationalOn (fun y => x y i k) Y₁ := fun i k =>
    (hx i k).mono inter_subset_left
  have hs : ∀ q i k, IsPiecewiseRationalOn (fun y => s y q i k) Y₁ := fun q =>
    isPiecewiseRationalOn_kernelProjector hY₁ (isPiecewiseRationalOn_mul_apply
      (fun i k => (hcomp _ i k).mono inter_subset_left)
      (isPiecewiseRationalOn_mul_apply (fun i k => .const _ _) fun i k =>
        (hg i k).isPiecewiseRationalOn.comp_matrixCoord hY₁ hx₁ fun y hy => hy.2))
  have hs' : ∀ a b, IsPiecewiseRationalOn (fun y => tupleProjector (s y) a b) Y₁ := fun a b => by
    by_cases hab : a.1 = b.1
    · simpa [tupleProjector, hab] using hs b.1 a.2 b.2
    · simpa [tupleProjector, hab] using IsPiecewiseRationalOn.const 0 Y₁
  set Y₂ := Y₁ ∩ (fun y => matrixCoord (tupleProjector (s y))) ⁻¹' B
  have hY₂ : IsConstructible Y₂ := isConstructible_preimage_of_piecewiseRational hY₁
    (IsPiecewiseRationalOn.matrixCoord_apply hs') hB
  have hfix : ∀ i k, IsPiecewiseRationalOn (fun y => (toMatrix (F (G y)) - toMatrix y) i k) Y₂ := by
    intro i k
    simp only [F, G, Sum.elim_comp_inl, Sum.elim_comp_inr, toMatrix_matrixCoord, Matrix.sub_apply]
    refine .sub (isPiecewiseRationalOn_lastChainMatrix h hY₂
      (fun i k => (hx₁ i k).mono inter_subset_left)
      (fun i k => (hφ i k).isPiecewiseRationalOn.comp_matrixCoord hY₂
        (fun i k => (hx₁ i k).mono inter_subset_left) fun y hy => hy.1.2)
      (fun q i k => ((hs' (q, i) (q, k)).mono inter_subset_left).congr fun y _ => ?_) i k)
      (isRationalOn_toMatrix id Y₂ i k).isPiecewiseRationalOn
    rw [componentMatrix, toMatrix_matrixCoord]
    rfl
  set Y := Y₂ ∩ (fun y => matrixCoord (toMatrix (F (G y)) - toMatrix y)) ⁻¹' {matrixCoord 0}
  have hY : IsConstructible Y := isConstructible_preimage_of_piecewiseRational hY₂
    (IsPiecewiseRationalOn.matrixCoord_apply hfix) (isAlgebraic_singleton _).isConstructible
  have hYT : subspaceCoord '' T = Y := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨W, hW, P, hP, rfl⟩, rfl⟩
      have e := hG W hW P hP
      refine ⟨⟨⟨⟨_, rfl⟩, ⟨W, hW, (congrArg (fun z => z ∘ Sum.inl) e).symm⟩⟩,
        ⟨P, hP, (congrArg (fun z => z ∘ Sum.inr) e).symm⟩⟩, ?_⟩
      rw [mem_preimage, mem_singleton_iff, e, hF W P hP, sub_self]
    · rintro y ⟨⟨⟨-, W, hW, hxW⟩, P, hP, hsP⟩, hy⟩
      refine ⟨_, ⟨W, hW, P, hP, rfl⟩, ?_⟩
      rw [← hF W P hP, hxW, hsP]
      have e := congrArg toMatrix (mem_singleton_iff.1 hy)
      simp only [F, toMatrix_matrixCoord, sub_eq_zero] at e
      exact (congrArg matrixCoord e).trans (matrixCoord_toMatrix y)
  refine ⟨hYT ▸ hY, ?_⟩
  rw [subspaceChi, subspaceChi, subspaceChi, hYT, ← chi_coordProd hX hB]
  refine (chi_eq_of_piecewiseRational_invOn (hX.coordProd hB) hY (f := F) (g := G)
    (IsPiecewiseRationalOn.matrixCoord_apply (isPiecewiseRationalOn_lastChainMatrix h
      (hX.coordProd hB)
      (fun i k => (isRationalOn_toMatrix Sum.inl _ i k).isPiecewiseRationalOn)
      (fun i k => ((hφ i k).comp_coordMap Sum.inl fun z hz => hz.1).isPiecewiseRationalOn)
      fun q i k => ?_)) ?_ ?_ ?_ ?_).symm
  · exact ((isRationalOn_componentMatrix (X := B) q i k).comp_coordMap Sum.inr
      fun z hz => hz.2).isPiecewiseRationalOn
  · intro t
    rcases t with t | t
    · exact (IsPiecewiseRationalOn.matrixCoord_apply hx t).mono fun y hy => hy.1.1.1
    · exact (IsPiecewiseRationalOn.matrixCoord_apply hs' t).mono fun y hy => hy.1.1
  · rintro z ⟨⟨W, hW, hzW⟩, P, hP, hzP⟩
    rw [← hYT, ← Sum.elim_comp_inl_inr z, ← hzW, ← hzP, hF W P hP]
    exact ⟨_, ⟨W, hW, P, hP, rfl⟩, rfl⟩
  · exact fun y hy => ⟨hy.1.1.2, hy.1.2⟩
  · refine ⟨?_, ?_⟩
    · rintro z ⟨⟨W, hW, hzW⟩, P, hP, hzP⟩
      rw [← Sum.elim_comp_inl_inr z, ← hzW, ← hzP, hF W P hP, hG W hW P hP]
    · rw [← hYT]
      rintro _ ⟨_, ⟨W, hW, P, hP, rfl⟩, rfl⟩
      rw [hG W hW P hP, hF W P hP]

end SkeinStructure.PlaneCurve

end
