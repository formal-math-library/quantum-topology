/-
Orthonormal charts of a spin-c structure with constant Clifford multiplication.
-/
import Canon.Lemmas.Manifold.SpincFour.Weitzenbock.CliffordGauge
import Canon.Lemmas.Manifold.SpincFour.Weitzenbock.ChartFrame
import Canon.Lemmas.Manifold.SpincFour.Existence.PositiveFrame
import Canon.Lemmas.Riemannian.Weitzenbock.Transform

/-!
# Constant Clifford multiplication in orthonormal charts

Every point lies in an orthonormal chart with a positive frame, and near it smooth unitary
changes of the two spinor frames turn the Clifford multiplication by the frame into that of one
fixed Clifford frame.  As a change of the spinor frame this is a rotation of the Dirac data; it
commutes with the complex scalars on either half.
-/

open Bundle Matrix Module Set Filter Riemannian.Weitzenbock
open scoped Manifold ContDiff Matrix Topology

noncomputable section

set_option synthInstance.maxHeartbeats 80000
set_option maxSynthPendingDepth 3

namespace Manifold.SpincStructureFour

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o}

namespace OrthonormalChart

/-- An orthonormal frame or the one with the first vector reversed has volume element `-1`. -/
theorem volume_or (C : OrthonormalChart S) {z : EuclideanSpace ℝ (Fin 4)} (hz : z ∈ C.domain) :
    (C.cliffMatrix 0 z)ᴴ * C.cliffMatrix 1 z * (C.cliffMatrix 2 z)ᴴ * C.cliffMatrix 3 z = -1 ∨
      (C.cliffMatrix 0 z)ᴴ * C.cliffMatrix 1 z * (C.cliffMatrix 2 z)ᴴ * C.cliffMatrix 3 z = 1 := by
  set e : Fin 4 → TangentSpace (𝓡 4) (C.point z) := fun a => C.tangent a z
  set e' := Function.update e 0 (-e 0)
  have he : ∀ k l, g.inner (C.point z) (e k) (e l) = if k = l then 1 else 0 := inner_tangent hz
  have he' : ∀ k l, g.inner (C.point z) (e' k) (e' l) = if k = l then 1 else 0 := fun k l => by
    by_cases hk : k = 0 <;> by_cases hl : l = 0 <;>
      simp [e', hk, hl, he, map_neg, Ne.symm]
  have hor := Existence.isPositiveBasis_or (o := o) (Existence.orthoBasis he)
    (Existence.orthoBasis he') (by simp [Existence.orthoBasis_apply, e'])
    fun k hk => by simp [Existence.orthoBasis_apply, e', hk]
  rcases hor with hp | hp
  · left
    simpa [Existence.orthoBasis_apply, cliffMatrix, e] using
      S.clifford_orientation C.index (C.point z) (point_mem_baseSet hz) (Existence.orthoBasis he)
        (by simpa [Existence.orthoBasis_apply] using he) hp
  · right
    have h := S.clifford_orientation C.index (C.point z) (point_mem_baseSet hz)
      (Existence.orthoBasis he') (by simpa [Existence.orthoBasis_apply] using he') hp
    simpa [Existence.orthoBasis_apply, cliffMatrix, e, e', map_neg, Matrix.neg_mul] using h

/-- Near every point of its domain a chart, with the first vector reversed if need be, has a
positive frame. -/
theorem exists_positive (C : OrthonormalChart S) {z₀ : EuclideanSpace ℝ (Fin 4)}
    (hz₀ : z₀ ∈ C.domain) :
    ∃ C' : OrthonormalChart S, C'.index = C.index ∧ C'.center = C.center ∧ z₀ ∈ C'.domain ∧
      C'.domain ⊆ C.domain ∧
      ∀ z ∈ C'.domain, IsCliffordFrameFour fun a => C'.cliffMatrix a z := by
  set v : EuclideanSpace ℝ (Fin 4) → ℝ := fun z =>
    (((C.cliffMatrix 0 z)ᴴ * C.cliffMatrix 1 z * (C.cliffMatrix 2 z)ᴴ * C.cliffMatrix 3 z) 0 0).re
  obtain ⟨σ, hσ, hσ0⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ v z₀ * σ < 0 := by
    rcases C.volume_or hz₀ with h | h
    · exact ⟨1, Or.inl rfl, by simp [v, h]⟩
    · exact ⟨-1, Or.inr rfl, by simp [v, h]⟩
  have hv : ContinuousOn v C.domain := by
    have h := SpincFour.contDiffOn_mul_entries (SpincFour.contDiffOn_mul_entries
      (SpincFour.contDiffOn_mul_entries
        (SpincFour.contDiffOn_conjTranspose_entries (contDiffOn_cliffMatrix (C := C) 0))
        (contDiffOn_cliffMatrix (C := C) 1))
      (SpincFour.contDiffOn_conjTranspose_entries (contDiffOn_cliffMatrix (C := C) 2)))
      (contDiffOn_cliffMatrix (C := C) 3)
    exact Complex.continuous_re.comp_continuousOn
      (contDiffOn_pi.1 (contDiffOn_pi.1 h 0) 0).continuousOn
  have hopen := (hv.mul continuousOn_const).isOpen_inter_preimage C.isOpen
    (isOpen_Iio (a := (0 : ℝ))) (f := fun z => v z * σ)
  set C' : OrthonormalChart S :=
    { index := C.index
      center := C.center
      domain := C.domain ∩ (fun z => v z * σ) ⁻¹' Iio 0
      isOpen := hopen
      subset := inter_subset_left.trans C.subset
      frame := fun a z => (if a = 0 then σ else 1) • C.frame a z
      contDiffOn_frame := fun a => ((C.contDiffOn_frame a).mono inter_subset_left).const_smul _
      orthonormal := fun z hz a b => by
        rcases hσ with rfl | rfl <;> by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
          simp [ha, hb, C.orthonormal z hz.1, Ne.symm] }
  refine ⟨C', rfl, rfl, ⟨hz₀, hσ0⟩, inter_subset_left, fun z hz => ?_⟩
  have hcm : ∀ a, C'.cliffMatrix a z = (if a = 0 then σ else 1) • C.cliffMatrix a z := fun a => by
    show S.clifford C.index (C.point z) _ = _ • S.clifford C.index (C.point z) _
    rw [← LinearMap.map_smul]
    refine congrArg _ ?_
    show (tangentCoordChange (𝓡 4) C.center (C.point z) (C.point z) _ :
      EuclideanSpace ℝ (Fin 4)) = _
    rw [map_smul]
    rfl
  refine ⟨isUnitaryClifford hz, ?_⟩
  have hneg : v z * σ < 0 := hz.2
  simp only [hcm, if_pos, show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
    show (3 : Fin 4) ≠ 0 by decide, if_false, one_smul, conjTranspose_smul, star_trivial,
    Matrix.smul_mul]
  rcases C.volume_or hz.1 with h | h <;> rcases hσ with rfl | rfl <;>
    simp [v, h] at hneg ⊢ <;> linarith

/-- Every point of a spinor frame lies in an orthonormal chart in whose coordinates smooth unitary
changes of the spinor frames make the Clifford multiplication equal to a given frame. -/
theorem exists_constantGauge (S : SpincStructureFour g o) {i : S.Index} {x p : M}
    (hx : x ∈ S.baseSet i) (hp : x ∈ (chartAt (EuclideanSpace ℝ (Fin 4)) p).source)
    {c : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ} (hc : IsCliffordFrameFour c) :
    ∃ (C : OrthonormalChart S) (U V : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 2) (Fin 2) ℂ),
      C.index = i ∧ C.center = p ∧ chartAt (EuclideanSpace ℝ (Fin 4)) p x ∈ C.domain ∧
      ContDiffOn ℝ ∞ (fun z r q => U z r q) C.domain ∧
      ContDiffOn ℝ ∞ (fun z r q => V z r q) C.domain ∧
      ∀ z ∈ C.domain, (U z)ᴴ * U z = 1 ∧ (V z)ᴴ * V z = 1 ∧
        ∀ a, (V z)ᴴ * C.cliffMatrix a z * U z = c a := by
  obtain ⟨C₀, hi, hc₀, hz₀⟩ := exists_mem S hx hp
  obtain ⟨C₁, hi₁, hc₁, hz₁, -, hpos⟩ := C₀.exists_positive hz₀
  obtain ⟨t, U, V, ht, hzt, htsub, hU, hV, hUV⟩ := SpincFour.exists_gauge C₁.isOpen
    (P := fun z a => C₁.cliffMatrix a z) (fun a => contDiffOn_cliffMatrix a) hpos hz₁ hc
  exact ⟨{ C₁ with
      domain := t
      isOpen := ht
      subset := htsub.trans C₁.subset
      contDiffOn_frame := fun a => (C₁.contDiffOn_frame a).mono htsub
      orthonormal := fun z hz => C₁.orthonormal z (htsub hz) }, U, V, hi₁.trans hi,
    hc₁.trans hc₀, hzt, hU, hV, hUV⟩

/-- The change of spinor frame with the matrix `U` on positive and `V` on negative spinors. -/
def gaugeOp (U V : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 2) (Fin 2) ℂ)
    (z : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℂ (Fin 2 ⊕ Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2 ⊕ Fin 2) :=
  SpincFour.matrixOp (fromBlocks (U z) 0 0 (V z))

variable {U V : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 2) (Fin 2) ℂ}
  {s : Set (EuclideanSpace ℝ (Fin 4))}

/-- A change of spinor frame with smooth entries is smooth. -/
theorem contDiffOn_gaugeOp (hU : ContDiffOn ℝ ∞ (fun z r q => U z r q) s)
    (hV : ContDiffOn ℝ ∞ (fun z r q => V z r q) s) : ContDiffOn ℝ ∞ (gaugeOp U V) s := by
  have h : ContDiffOn ℝ ∞ (fun z r q => fromBlocks (U z) 0 0 (V z) r q) s := by
    refine contDiffOn_pi.2 fun r => contDiffOn_pi.2 fun q => ?_
    rcases r with r | r <;> rcases q with q | q <;>
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.zero_apply]
    · exact contDiffOn_pi.1 (contDiffOn_pi.1 hU r) q
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_pi.1 (contDiffOn_pi.1 hV r) q
  exact (SpincFour.entriesOp.contDiff.comp_contDiffOn h).congr fun z _ => rfl

/-- The change of spinor frame commutes with the complex scalars on either half. -/
theorem commute_gaugeOp (U V : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 2) (Fin 2) ℂ)
    (z : EuclideanSpace ℝ (Fin 4)) (a b : ℂ) :
    Commute (gaugeOp U V z) (SpincFour.matrixOp (fromBlocks (a • 1) 0 0 (b • 1))) := by
  rw [gaugeOp, commute_iff_eq, ← map_mul, ← map_mul, fromBlocks_multiply, fromBlocks_multiply]
  simp

/-- A change of spinor frame conjugates Clifford multiplication. -/
theorem gaugeOp_conj_cliffordBlock (P : Matrix (Fin 2) (Fin 2) ℂ) (z : EuclideanSpace ℝ (Fin 4)) :
    gaugeOp (fun y => (U y)ᴴ) (fun y => (V y)ᴴ) z * SpincFour.matrixOp (cliffordBlock P) *
        gaugeOp U V z =
      SpincFour.matrixOp (cliffordBlock ((V z)ᴴ * P * U z)) := by
  rw [gaugeOp, gaugeOp, ← map_mul, ← map_mul]
  refine congrArg _ ?_
  simp [cliffordBlock, fromBlocks_multiply, Matrix.mul_assoc]

variable (C : OrthonormalChart S) (A : DeterminantConnection S)
  (hU : ContDiffOn ℝ ∞ (fun z r q => U z r q) C.domain)
  (hV : ContDiffOn ℝ ∞ (fun z r q => V z r q) C.domain)

/-- The data of the chart have a smooth connection on spinors. -/
theorem contDiffOn_diracFrame_conn (a : Fin 4) :
    ContDiffOn ℝ ∞ ((C.diracFrame A).conn a) C.domain :=
  contDiffOn_gaugeOp (U := fun z => (C.spinPair A a z).1) (V := fun z => (C.spinPair A a z).2)
    (contDiffOn_spinPair A a).fst (contDiffOn_spinPair A a).snd

include hU hV

/-- A unitary change of spinor frame is a rotation of the data of the chart. -/
theorem isRotation_gauge (hunit : ∀ z ∈ C.domain, (U z)ᴴ * U z = 1 ∧ (V z)ᴴ * V z = 1) :
    IsRotation (C.diracFrame A) (fun a b _ => if a = b then 1 else 0) (gaugeOp U V)
      (gaugeOp (fun y => (U y)ᴴ) fun y => (V y)ᴴ) where
  contDiffOn_rot _ _ := contDiffOn_const
  orth y _ a b := by simp
  contDiffOn_frame := (contDiffOn_gaugeOp hU hV).of_le (WithTop.coe_le_coe.2 le_top)
  contDiffOn_inv := (contDiffOn_gaugeOp (SpincFour.contDiffOn_conjTranspose_entries hU)
    (SpincFour.contDiffOn_conjTranspose_entries hV)).of_le (WithTop.coe_le_coe.2 le_top)
  inv_mul y hy := by
    rw [gaugeOp, gaugeOp, ← map_mul, fromBlocks_multiply]
    simp [(hunit y hy).1, (hunit y hy).2, fromBlocks_one]
  mul_inv y hy := by
    rw [gaugeOp, gaugeOp, ← map_mul, fromBlocks_multiply]
    simp [mul_eq_one_comm.1 (hunit y hy).1, mul_eq_one_comm.1 (hunit y hy).2, fromBlocks_one]
  inner_map y hy u v := by
    have h : (fromBlocks (U y) 0 0 (V y))ᴴ * fromBlocks (U y) 0 0 (V y) = 1 := by
      rw [fromBlocks_conjTranspose, fromBlocks_multiply]
      simp [(hunit y hy).1, (hunit y hy).2, fromBlocks_one]
    have hc : inner ℂ (gaugeOp U V y u) (gaugeOp U V y v) = inner ℂ u v := by
      simp only [gaugeOp, EuclideanSpace.inner_eq_star_dotProduct, SpincFour.ofLp_matrixOp_apply]
      rw [dotProduct_comm, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h, one_mulVec,
        dotProduct_comm]
    have hre : ∀ x w : EuclideanSpace ℂ (Fin 2 ⊕ Fin 2), inner ℝ x w = (inner ℂ x w).re :=
      fun x w => by simp [PiLp.inner_apply, RCLike.inner_apply, Complex.inner]
    rw [hre, hre, hc]

omit hU hV in
/-- After the change of spinor frame the Clifford multiplication is the given frame. -/
theorem cliff_rotate_gauge {c : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ}
    {z : EuclideanSpace ℝ (Fin 4)} (h : ∀ a, (V z)ᴴ * C.cliffMatrix a z * U z = c a) (a : Fin 4) :
    ((C.diracFrame A).rotate (fun a b _ => if a = b then 1 else 0) (gaugeOp U V)
        (gaugeOp (fun y => (U y)ᴴ) fun y => (V y)ᴴ)).cliff a z =
      SpincFour.matrixOp (CliffordFour.spinGamma c a) := by
  simp only [DiracFrame.rotate, diracFrame, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  rw [gaugeOp_conj_cliffordBlock, h a]
  rfl

omit hU hV in
/-- The change of spinor frame keeps the fields and the coefficients. -/
theorem rotate_gauge_vec_coeff (a b d : Fin 4) (z : EuclideanSpace ℝ (Fin 4)) :
    ((C.diracFrame A).rotate (fun a b _ => if a = b then 1 else 0) (gaugeOp U V)
        (gaugeOp (fun y => (U y)ᴴ) fun y => (V y)ᴴ)).vec a z = C.frame a z ∧
      ((C.diracFrame A).rotate (fun a b _ => if a = b then 1 else 0) (gaugeOp U V)
        (gaugeOp (fun y => (U y)ᴴ) fun y => (V y)ᴴ)).coeff a b d z = C.coeff a b d z := by
  constructor
  · simp [DiracFrame.rotate, diracFrame, ite_smul]
  · simp [DiracFrame.rotate, DiracFrame.dv, diracFrame]

/-- After the change of spinor frame the connection on spinors is still smooth. -/
theorem contDiffOn_rotate_gauge_conn (a : Fin 4) :
    ContDiffOn ℝ ∞ (((C.diracFrame A).rotate (fun a b _ => if a = b then 1 else 0) (gaugeOp U V)
        (gaugeOp (fun y => (U y)ᴴ) fun y => (V y)ᴴ)).conn a) C.domain := by
  have hG := contDiffOn_gaugeOp hU hV
  refine ((contDiffOn_gaugeOp (SpincFour.contDiffOn_conjTranspose_entries hU)
    (SpincFour.contDiffOn_conjTranspose_entries hV)).mul
    (((C.contDiffOn_diracFrame_conn A a).mul hG).add
      ((hG.fderiv_of_isOpen C.isOpen (by simp)).clm_apply (C.contDiffOn_frame a)))).congr
    fun z _ => ?_
  simp [DiracFrame.rotate, DiracFrame.dv, diracFrame, ite_smul, Finset.sum_add_distrib]

end OrthonormalChart

end Manifold.SpincStructureFour
