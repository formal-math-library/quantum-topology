/-
The spinor bundle of a spin-c structure with a connection, as a Dirac bundle.
-/
import Canon.Lemmas.Manifold.DiracBundle.Dirac
import Canon.Lemmas.Manifold.SpincFour.SmoothConnection
import Canon.Lemmas.Manifold.SpincFour.Weitzenbock.FrameAlgebra

/-!
# The spinor bundle `S⁺ ⊕ S⁻`

A spin-c structure and a unitary connection on its determinant line make `S⁺ ⊕ S⁻` a Dirac
bundle: the transition matrices are block diagonal, Clifford multiplication is
`(0, -γᴴ; γ, 0)` and the connection is the spin connection.

## Main definitions and results

* `Manifold.SpincStructureFour.frameCover`, `DeterminantConnection.spinorBundle`.
* `DeterminantConnection.spinConnection_coordChange`: the change of frame of the spin connection.
-/

open Bundle Matrix Module Set Filter
open scoped Manifold ContDiff Matrix Topology

noncomputable section

namespace Manifold.SpincStructureFour

/-- The model space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)
/-- The two by two complex matrices. -/
private abbrev Mat2 : Type := Matrix (Fin 2) (Fin 2) ℂ

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ E4 (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} (S : SpincStructureFour g o)

/-- The cover of the spin-c structure. -/
abbrev frameCover : FrameCover M where
  Index := S.Index
  baseSet := S.baseSet
  isOpen_baseSet := S.isOpen_baseSet
  indexAt := S.indexAt
  mem_baseSet_at := S.mem_baseSet_at

/-- The transition matrices of `S⁺ ⊕ S⁻`. -/
def spinorCoord (i j : S.Index) (x : M) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  fromBlocks (S.coordPlus i j x) 0 0 (S.coordMinus i j x)

namespace DeterminantConnection

variable {S} (A : DeterminantConnection S)

/-- The spin connection in the frame `j` from that in the frame `i`. -/
theorem isSpinConnectionAt_coordChange {i j : S.Index} {x : M} (hi : x ∈ S.baseSet i)
    (hj : x ∈ S.baseSet j) {ωp ωm ωp' ωm' : TangentSpace (𝓡 4) x →ₗ[ℝ] Mat2}
    (h : A.IsSpinConnectionAt i x ωp ωm)
    (hp : ∀ v, S.coordPlus i j x * ωp' v =
      ωp v * S.coordPlus i j x + matrixDeriv (𝓡 4) (S.coordPlus i j) x v)
    (hm : ∀ v, S.coordMinus i j x * ωm' v =
      ωm v * S.coordMinus i j x + matrixDeriv (𝓡 4) (S.coordMinus i j) x v) :
    A.IsSpinConnectionAt j x ωp' ωm' := by
  have hW : S.baseSet i ∩ S.baseSet j ∈ 𝓝 x :=
    ((S.isOpen_baseSet i).inter (S.isOpen_baseSet j)).mem_nhds ⟨hi, hj⟩
  set P := S.coordPlus i j with hPdef
  set Q := S.coordMinus i j with hQdef
  have hPd : ∀ a b, MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) (fun y => P y a b) x := fun a b =>
    ((S.contMDiffOn_coordPlus i j a b).contMDiffAt hW).mdifferentiableAt (by simp)
  have hQd : ∀ a b, MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) (fun y => Q y a b) x := fun a b =>
    ((S.contMDiffOn_coordMinus i j a b).contMDiffAt hW).mdifferentiableAt (by simp)
  have hPu : (P x)ᴴ * P x = 1 :=
    Unitary.star_mul_self_of_mem (S.coordPlus_mem_unitaryGroup i j x ⟨hi, hj⟩)
  have hQu : (Q x)ᴴ * Q x = 1 :=
    Unitary.star_mul_self_of_mem (S.coordMinus_mem_unitaryGroup i j x ⟨hi, hj⟩)
  -- a skew candidate
  have skew : ∀ (R : M → Mat2) (α α' : Mat2) (v : TangentSpace (𝓡 4) x),
      (∀ a b, MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) (fun y => R y a b) x) →
        (fun y => (R y)ᴴ * R y) =ᶠ[𝓝 x] (fun _ => 1) → (R x)ᴴ * R x = 1 → αᴴ = -α →
          R x * α' = α * R x + matrixDeriv (𝓡 4) R x v → α'ᴴ = -α' := by
    intro R α α' v hR hev hu hα he
    have hd := matrixDeriv_mul (P := fun y => (R y)ᴴ) (Q := R)
      (fun a b => ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.hasMFDerivAt.comp x
        (hR b a).hasMFDerivAt).mdifferentiableAt) hR v
    rw [matrixDeriv_congr hev, matrixDeriv_const, matrixDeriv_conjTranspose hR] at hd
    set dR := matrixDeriv (𝓡 4) R x v
    have e : α' = (R x)ᴴ * (α * R x + dR) := by
      rw [← he, ← Matrix.mul_assoc, hu, Matrix.one_mul]
    rw [e, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_add, conjTranspose_mul,
      hα, Matrix.add_mul, Matrix.mul_add]
    rw [eq_comm, add_eq_zero_iff_eq_neg] at hd
    rw [hd]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    abel
  have unitEv : ∀ (R : M → Mat2), (∀ y ∈ S.baseSet i ∩ S.baseSet j,
      R y ∈ unitaryGroup (Fin 2) ℂ) → (fun y => (R y)ᴴ * R y) =ᶠ[𝓝 x] fun _ => 1 := fun R hR =>
    eventually_of_mem hW fun y hy => Unitary.star_mul_self_of_mem (hR y hy)
  refine ⟨fun v => ⟨skew P _ _ v hPd (unitEv P (S.coordPlus_mem_unitaryGroup i j)) hPu (h.1 v).1
      (hp v), skew Q _ _ v hQd (unitEv Q (S.coordMinus_mem_unitaryGroup i j)) hQu (h.1 v).2.1
      (hm v), ?_⟩, fun Y hY v a b => ?_⟩
  · have e : ωp' v = (P x)ᴴ * (ωp v * P x + matrixDeriv (𝓡 4) P x v) := by
      rw [← hp, ← Matrix.mul_assoc, hPu, Matrix.one_mul]
    have hdet := A.mfderiv_det_coordPlus i j x ⟨hi, hj⟩ v
    have hd : (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (fun y => (P y).det) x v) =
        (P x).det * ((P x)ᴴ * matrixDeriv (𝓡 4) P x v).trace := by
      rw [mfderiv_det_fin_two hPd v]
      have hadj : (P x).adjugate = (P x).det • (P x)ᴴ := by
        rw [← Matrix.one_mul ((P x)ᴴ), ← Matrix.smul_mul, ← adjugate_mul, Matrix.mul_assoc,
          mul_eq_one_comm.1 hPu, Matrix.mul_one]
      rw [hadj, Matrix.smul_mul, trace_smul, smul_eq_mul]
    have hne : (P x).det ≠ 0 := fun h0 => by
      have h1 := congrArg Matrix.det hPu
      rw [det_mul, h0, mul_zero, det_one] at h1
      exact zero_ne_one h1
    have ht : ((P x)ᴴ * matrixDeriv (𝓡 4) P x v).trace =
        Complex.I * ((A.form j x ![v] - A.form i x ![v] : ℝ) : ℂ) := by
      refine mul_left_cancel₀ hne ?_
      rw [← hd]
      exact hdet.trans (Eq.trans (by rfl) (mul_comm (Complex.I * _ : ℂ) (P x).det))
    rw [e, Matrix.mul_add, trace_add, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc, mul_eq_one_comm.1 hPu, Matrix.one_mul, (h.1 v).2.2, ht]
    push_cast
    ring
  · -- differentiate `γ_i (Y) P = Q γ_j (Y)`
    have hγ : ∀ k, x ∈ S.baseSet k → ∀ a b, MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ)
        (fun y => S.clifford k y (Y y) a b) x := fun k hk a b =>
      (S.contMDiffAt_clifford_apply hk hY a b).mdifferentiableAt (by simp)
    have hev : (fun y => S.clifford i y (Y y) * P y) =ᶠ[𝓝 x]
        fun y => Q y * S.clifford j y (Y y) :=
      eventually_of_mem hW fun y hy => S.clifford_coordChange i j y hy (Y y)
    have hd := matrixDeriv_congr (I := 𝓡 4) hev v
    rw [matrixDeriv_mul (hγ i hi) hPd v, matrixDeriv_mul hQd (hγ j hj) v] at hd
    have hi2 : matrixDeriv (𝓡 4) (fun y => S.clifford i y (Y y)) x v =
        S.clifford i x (leviCivita g Y x v) -
          (ωm v * S.clifford i x (Y x) - S.clifford i x (Y x) * ωp v) := by
      ext r s
      rw [matrixDeriv_apply, Matrix.sub_apply, eq_sub_iff_add_eq]
      exact h.2 Y hY v r s
    have hc := S.clifford_coordChange i j x ⟨hi, hj⟩
    have key : matrixDeriv (𝓡 4) (fun y => S.clifford j y (Y y)) x v +
        (ωm' v * S.clifford j x (Y x) - S.clifford j x (Y x) * ωp' v) =
        S.clifford j x (leviCivita g Y x v) := by
      have e : ∀ X : Mat2, (Q x)ᴴ * (Q x * X) = X := fun X => by
        rw [← Matrix.mul_assoc, hQu, Matrix.one_mul]
      rw [← e (matrixDeriv (𝓡 4) _ x v + _), ← e (S.clifford j x (leviCivita g Y x v)), ← hc]
      congr 1
      rw [Matrix.mul_add, Matrix.mul_sub, ← Matrix.mul_assoc, hm, ← Matrix.mul_assoc (Q x),
        ← hc, Matrix.mul_assoc _ (P x), hp]
      rw [hi2] at hd
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_assoc] at hd ⊢
      rw [← hc, ← sub_eq_zero]
      rw [← sub_eq_zero] at hd
      rw [← neg_eq_zero, ← hd]
      abel
    have k2 := congrFun (congrFun key a) b
    simpa only [Matrix.add_apply, matrixDeriv_apply] using k2

/-- **The change of frame of the spin connection on `S⁺` and on `S⁻`.** -/
theorem spinConnection_coordChange {i j : S.Index} {x : M} (hi : x ∈ S.baseSet i)
    (hj : x ∈ S.baseSet j) (v : TangentSpace (𝓡 4) x) :
    matrixDeriv (𝓡 4) (S.coordPlus i j) x v + A.spinPlus i x v * S.coordPlus i j x =
        S.coordPlus i j x * A.spinPlus j x v ∧
      matrixDeriv (𝓡 4) (S.coordMinus i j) x v + A.spinMinus i x v * S.coordMinus i j x =
        S.coordMinus i j x * A.spinMinus j x v := by
  have hlin : ∀ (R : M → Mat2) (α : TangentSpace (𝓡 4) x →ₗ[ℝ] Mat2),
      ∃ α' : TangentSpace (𝓡 4) x →ₗ[ℝ] Mat2, ∀ w, α' w =
        (R x)ᴴ * (α w * R x + matrixDeriv (𝓡 4) R x w) := fun R α =>
    ⟨{ toFun := fun w => (R x)ᴴ * (α w * R x + matrixDeriv (𝓡 4) R x w)
       map_add' := fun w w' => by
         have : matrixDeriv (𝓡 4) R x (w + w') =
             matrixDeriv (𝓡 4) R x w + matrixDeriv (𝓡 4) R x w' := by
           ext a b; exact map_add (mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (fun y => R y a b) x) w w'
         rw [this, map_add, Matrix.add_mul, ← Matrix.mul_add]
         abel_nf
       map_smul' := fun c w => by
         have : matrixDeriv (𝓡 4) R x (c • w) = c • matrixDeriv (𝓡 4) R x w := by
           ext a b; exact map_smul (mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (fun y => R y a b) x) c w
         rw [this, map_smul, RingHom.id_apply, Matrix.smul_mul, ← smul_add, Matrix.mul_smul] },
      fun _ => rfl⟩
  obtain ⟨ωp', hp'⟩ := hlin (S.coordPlus i j) (A.spinPlus i x)
  obtain ⟨ωm', hm'⟩ := hlin (S.coordMinus i j) (A.spinMinus i x)
  have hp : ∀ w, S.coordPlus i j x * ωp' w =
      A.spinPlus i x w * S.coordPlus i j x + matrixDeriv (𝓡 4) (S.coordPlus i j) x w := fun w => by
    rw [hp', ← Matrix.mul_assoc, mul_eq_one_comm.1 (show (S.coordPlus i j x)ᴴ * _ = 1 from
      Unitary.star_mul_self_of_mem (S.coordPlus_mem_unitaryGroup i j x ⟨hi, hj⟩)), Matrix.one_mul]
  have hm : ∀ w, S.coordMinus i j x * ωm' w =
      A.spinMinus i x w * S.coordMinus i j x + matrixDeriv (𝓡 4) (S.coordMinus i j) x w :=
    fun w => by
    rw [hm', ← Matrix.mul_assoc, mul_eq_one_comm.1 (show (S.coordMinus i j x)ᴴ * _ = 1 from
      Unitary.star_mul_self_of_mem (S.coordMinus_mem_unitaryGroup i j x ⟨hi, hj⟩)), Matrix.one_mul]
  obtain ⟨rfl, rfl⟩ :=
    (A.isSpinConnectionAt_coordChange hi hj (A.isSpinConnectionAt_spin hi) hp hm).eq_spin hj
  exact ⟨by rw [hp, add_comm], by rw [hm, add_comm]⟩

/-- Clifford multiplication on `S⁺ ⊕ S⁻`. -/
def spinorClifford (i : S.Index) (x : M) :
    TangentSpace (𝓡 4) x →ₗ[ℝ] Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ where
  toFun v := cliffordBlock (S.clifford i x v)
  map_add' v w := by simp [cliffordBlock, fromBlocks_add, add_comm]
  map_smul' c v := by simp [cliffordBlock, fromBlocks_smul, conjTranspose_smul]

/-- The spin connection on `S⁺ ⊕ S⁻`. -/
def spinorForm (i : S.Index) (x : M) :
    TangentSpace (𝓡 4) x →ₗ[ℝ] Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ where
  toFun v := fromBlocks (A.spinPlus i x v) 0 0 (A.spinMinus i x v)
  map_add' v w := by simp [fromBlocks_add]
  map_smul' c v := by simp [fromBlocks_smul]

omit [IsManifold (𝓡 4) ∞ M] in
/-- The derivative of a block matrix is the block matrix of the derivatives. -/
theorem matrixDeriv_fromBlocks (P Q R T : M → Mat2) (x : M) (v : TangentSpace (𝓡 4) x) :
    matrixDeriv (𝓡 4) (fun y => fromBlocks (P y) (Q y) (R y) (T y)) x v =
      fromBlocks (matrixDeriv (𝓡 4) P x v) (matrixDeriv (𝓡 4) Q x v) (matrixDeriv (𝓡 4) R x v)
        (matrixDeriv (𝓡 4) T x v) := by
  ext (a | a) (b | b) <;> rfl

omit [IsManifold (𝓡 4) ∞ M] in
/-- A block matrix with smooth blocks has smooth entries. -/
theorem contMDiffAt_fromBlocks {P Q R T : M → Mat2} {x : M}
    (hP : ∀ a b, ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun y => P y a b) x)
    (hQ : ∀ a b, ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun y => Q y a b) x)
    (hR : ∀ a b, ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun y => R y a b) x)
    (hT : ∀ a b, ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun y => T y a b) x) (a b : Fin 2 ⊕ Fin 2) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun y => fromBlocks (P y) (Q y) (R y) (T y) a b) x := by
  rcases a with a | a <;> rcases b with b | b
  exacts [hP a b, hQ a b, hR a b, hT a b]

/-- **The spinor bundle of `A` as a Dirac bundle.** -/
def spinorBundle : DiracBundle g S.frameCover (Fin 2 ⊕ Fin 2) where
  coord := S.spinorCoord
  coord_mem_unitaryGroup i j x hx := by
    rw [mem_unitaryGroup_iff', spinorCoord, star_eq_conjTranspose, fromBlocks_conjTranspose,
      fromBlocks_multiply]
    simp [show (S.coordPlus i j x)ᴴ * S.coordPlus i j x = 1 from
        Unitary.star_mul_self_of_mem (S.coordPlus_mem_unitaryGroup i j x hx),
      show (S.coordMinus i j x)ᴴ * S.coordMinus i j x = 1 from
        Unitary.star_mul_self_of_mem (S.coordMinus_mem_unitaryGroup i j x hx), fromBlocks_one]
  coord_mul i j k x hx := by
    simp [spinorCoord, fromBlocks_multiply, S.coordPlus_mul i j k x hx, S.coordMinus_mul i j k x hx]
  contMDiffOn_coord i j a b x hx :=
    (contMDiffAt_fromBlocks
      (fun r s => (S.contMDiffOn_coordPlus i j r s).contMDiffAt
        (((S.isOpen_baseSet i).inter (S.isOpen_baseSet j)).mem_nhds hx))
      (fun _ _ => contMDiffAt_const) (fun _ _ => contMDiffAt_const)
      (fun r s => (S.contMDiffOn_coordMinus i j r s).contMDiffAt
        (((S.isOpen_baseSet i).inter (S.isOpen_baseSet j)).mem_nhds hx)) a b).contMDiffWithinAt
  form := A.spinorForm
  conjTranspose_form i x hx v := by
    obtain ⟨h1, h2, -⟩ := (A.isSpinConnectionAt_spin hx).1 v
    simp [spinorForm, fromBlocks_conjTranspose, fromBlocks_neg, h1, h2]
  contMDiffAt_form i x hx V hV a b :=
    contMDiffAt_fromBlocks (A.contMDiffAt_spinPlus hx hV) (fun _ _ => contMDiffAt_const)
      (fun _ _ => contMDiffAt_const) (A.contMDiffAt_spinMinus hx hV) a b
  form_coordChange i j x hx v a b := by
    have key : matrixDeriv (𝓡 4) (S.spinorCoord i j) x v +
        A.spinorForm i x v * S.spinorCoord i j x = S.spinorCoord i j x * A.spinorForm j x v := by
      obtain ⟨h1, h2⟩ := A.spinConnection_coordChange hx.1 hx.2 v
      have h0 := matrixDeriv_fromBlocks (S.coordPlus i j) (fun _ => 0) (fun _ => 0)
        (S.coordMinus i j) x v
      rw [matrixDeriv_const] at h0
      simp only [spinorForm, spinorCoord, LinearMap.coe_mk, AddHom.coe_mk] at h0 ⊢
      rw [show matrixDeriv (𝓡 4) (S.spinorCoord i j) x v = _ from h0]
      simp [fromBlocks_multiply, fromBlocks_add, h1, h2]
    exact congrFun (congrFun key a) b
  clifford := spinorClifford
  clifford_coordChange i j x hx v := by
    have h1 := S.clifford_coordChange i j x hx v
    have h2 : (S.clifford i x v)ᴴ * S.coordMinus i j x =
        S.coordPlus i j x * (S.clifford j x v)ᴴ := by
      have hP : (S.coordPlus i j x) * (S.coordPlus i j x)ᴴ = 1 := mul_eq_one_comm.1
        (Unitary.star_mul_self_of_mem (S.coordPlus_mem_unitaryGroup i j x hx))
      have hQ : (S.coordMinus i j x)ᴴ * S.coordMinus i j x = 1 :=
        Unitary.star_mul_self_of_mem (S.coordMinus_mem_unitaryGroup i j x hx)
      have h1' := congrArg conjTranspose h1
      simp only [conjTranspose_mul] at h1'
      calc (S.clifford i x v)ᴴ * S.coordMinus i j x
          = S.coordPlus i j x * ((S.coordPlus i j x)ᴴ * (S.clifford i x v)ᴴ) *
              S.coordMinus i j x := by rw [← Matrix.mul_assoc, hP, Matrix.one_mul]
        _ = _ := by rw [h1', Matrix.mul_assoc, Matrix.mul_assoc, hQ, Matrix.mul_one]
    simp [spinorClifford, spinorCoord, cliffordBlock, fromBlocks_multiply, h1, h2]
  conjTranspose_clifford i x hx v := by
    simp [spinorClifford, cliffordBlock, fromBlocks_conjTranspose, fromBlocks_neg]
  clifford_mul_self i x hx v := by
    have h := S.conjTranspose_clifford_mul i x hx v
    have h' : S.clifford i x v * (S.clifford i x v)ᴴ = (g.inner x v v : ℂ) • 1 := by
      rcases eq_or_ne v 0 with rfl | hv
      · simp
      · have h0 : g.inner x v v ≠ 0 := (g.pos x v hv).ne'
        have hc : ((g.inner x v v : ℂ)⁻¹ • (S.clifford i x v)ᴴ) * S.clifford i x v = 1 := by
          rw [Matrix.smul_mul, h, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 h0),
            one_smul]
        have h2 := congrArg ((g.inner x v v : ℂ) • ·) (mul_eq_one_comm.1 hc)
        simp only [Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 h0),
          one_smul] at h2
        exact h2
    simp [spinorClifford, cliffordBlock, fromBlocks_multiply, h, h', ← fromBlocks_one,
      fromBlocks_neg, fromBlocks_smul]
  contMDiffAt_clifford i x hx Y hY a b :=
    contMDiffAt_fromBlocks (fun _ _ => contMDiffAt_const)
      (fun r s => (contMDiffAt_matrix_conjTranspose (S.contMDiffAt_clifford_apply hx hY) r s).neg)
      (S.contMDiffAt_clifford_apply hx hY) (fun _ _ => contMDiffAt_const) a b
  parallel i x hx Y hY v a b := by
    obtain ⟨hs, h2⟩ := A.isSpinConnectionAt_spin hx
    obtain ⟨hp, hm, -⟩ := hs v
    have e1 : matrixDeriv (𝓡 4) (fun y => S.clifford i y (Y y)) x v +
        (A.spinMinus i x v * S.clifford i x (Y x) - S.clifford i x (Y x) * A.spinPlus i x v) =
        S.clifford i x (leviCivita g Y x v) := Matrix.ext fun r s => h2 Y hY v r s
    have hd : ∀ r s, MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) (fun y => S.clifford i y (Y y) r s) x :=
      fun r s => (S.contMDiffAt_clifford_apply hx hY r s).mdifferentiableAt (by simp)
    have key : matrixDeriv (𝓡 4) (fun y => spinorClifford i y (Y y)) x v +
        (A.spinorForm i x v * spinorClifford i x (Y x) -
          spinorClifford i x (Y x) * A.spinorForm i x v) =
        spinorClifford i x (leviCivita g Y x v) := by
      have hneg : matrixDeriv (𝓡 4) (fun y => -(S.clifford i y (Y y))ᴴ) x v =
          -(matrixDeriv (𝓡 4) (fun y => S.clifford i y (Y y)) x v)ᴴ := by
        rw [← matrixDeriv_conjTranspose hd]
        ext r s
        exact congrArg (fun L : TangentSpace (𝓡 4) x →L[ℝ] ℂ => L v)
          ((((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.hasMFDerivAt.comp x
            (hd s r).hasMFDerivAt).neg).mfderiv.trans (congrArg Neg.neg ((Complex.conjCLE :
              ℂ →L[ℝ] ℂ).hasFDerivAt.hasMFDerivAt.comp x (hd s r).hasMFDerivAt).mfderiv.symm))
      simp only [spinorClifford, spinorForm, cliffordBlock, LinearMap.coe_mk, AddHom.coe_mk,
        matrixDeriv_fromBlocks, matrixDeriv_const, hneg, fromBlocks_multiply, fromBlocks_add,
        sub_eq_add_neg, fromBlocks_neg, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        neg_zero, ← e1, conjTranspose_add, conjTranspose_mul, conjTranspose_neg, hp, hm,
        Matrix.mul_neg, Matrix.neg_mul, neg_add, neg_neg]
      congr 1
      abel
    exact congrFun (congrFun key a) b

end DeterminantConnection

end Manifold.SpincStructureFour
