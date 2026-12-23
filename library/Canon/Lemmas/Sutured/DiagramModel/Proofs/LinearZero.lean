/-
The zeros of the vertical field.
-/
import Canon.Lemmas.Sutured.DiagramModel.Field
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Basic

/-!
# The zeros of the vertical field

The zeros of the vertical field are the middles of the handles, where it is linear with one negative
rate in the lower handles and two in the upper ones.

## Main results

* `Sutured.DiagramModel.IsVertical.eq_zero_iff`
* `Sutured.DiagramModel.IsVertical.isLinearZero_of_neg`, `IsVertical.isLinearZero_of_pos`
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.DiagramModel

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {a : ι → Circle × ℝ → S} {ε : ι → ℝ} {j : S × ℝ → N}
  {k : ι → ℂ × ℝ → N} {s : N → ℝ} {V : N → EuclideanSpace ℝ (Fin 3)}

/-- The zeros of the vertical field are the middles of the handles. -/
theorem IsVertical.eq_zero_iff (hV : IsVertical a ε j k s V) (m : N) :
    V m = 0 ↔ ∃ i, k i 0 = m := by
  refine ⟨fun h0 => ?_, ?_⟩
  · by_contra! hm
    have h1 := hV.increases m hm
    rw [h0] at h1
    exact h1.ne' (map_zero (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) s m))
  · rintro ⟨i, rfl⟩
    rw [hV.linear i 0 (Metric.mem_closedBall_self zero_le_one)]
    have h0 : saddleField (ε i) 0 = 0 := by simp [saddleField]
    rw [h0]
    exact map_zero (mfderiv lineModel (𝓡 3) (k i) 0)

/-- In linear coordinates in which the field of a handle has the standard form the vertical field
has a linear zero. -/
private theorem isLinearZero_of_coordinates (hV : IsVertical a ε j k s V) (P : IsModelSpace a ε j k)
    (i : ι) {l : ℕ} (hl : l ≤ 3) (L : (ℂ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hL : ∀ p n, L (saddleField (ε i) p) n = Canon.morseSign l n * L p n) :
    Canon.IsLinearZero V (k i 0) l := by
  obtain ⟨Φ, h0, hΦ⟩ := P.isLocalDiffeomorph i 0
  let e : OpenPartialHomeomorph (ℂ × ℝ) N :=
    Φ.toOpenPartialHomeomorph.restr (Metric.ball (0 : ℂ × ℝ) 1)
  have hes : e.source = Φ.source ∩ Metric.ball 0 1 :=
    Φ.toOpenPartialHomeomorph.restr_source' _ Metric.isOpen_ball
  have hke : EqOn (k i) e e.source := fun q hq => hΦ (hes.subset hq).1
  let φ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3)) :=
    e.symm.trans L.toHomeomorph.toOpenPartialHomeomorph
  have hφs : φ.source = e.target := by simp [φ]
  have hLd : ∀ q, HasMFDerivAt lineModel (𝓡 3) L q (L : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    fun q => by
      have h1 : HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) L q _ := L.hasMFDerivAt
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h1
      exact h1
  have hL1 : ContMDiff lineModel (𝓡 3) ∞ L :=
    L.contDiff.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)
  have hL2 : ContMDiff (𝓡 3) lineModel ∞ L.symm :=
    (contDiff_fst.comp L.symm.contDiff).contMDiff.prodMk
      (contDiff_snd.comp L.symm.contDiff).contMDiff
  have hφ1 : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ φ.source :=
    hL1.comp_contMDiffOn (Φ.contMDiffOn_invFun.mono fun x hx => (hφs.subset hx).1)
  have h0e : (0 : ℂ × ℝ) ∈ e.source :=
    hes.superset ⟨h0, Metric.mem_ball_self one_pos⟩
  have hφk : ∀ q ∈ e.source, φ (k i q) = L q := fun q hq => by
    rw [hke hq]
    exact congrArg L (e.left_inv hq)
  refine ⟨hl, φ, φ.mem_maximalAtlas_of_contMDiffOn hφ1 ?_, hφs.superset ?_, ?_, fun x hx n => ?_⟩
  · refine Φ.contMDiffOn_toFun.comp hL2.contMDiffOn fun x hx => ?_
    have hx' : L.symm x ∈ e.source := by simpa [φ] using hx
    exact (hes.subset hx').1
  · rw [hke h0e]
    exact e.map_source h0e
  · rw [hφk 0 h0e, map_zero]
  · have hq := e.map_target (hφs.subset hx)
    obtain ⟨q, hqe⟩ : ∃ q, q = e.symm x := ⟨_, rfl⟩
    rw [← hqe] at hq
    obtain rfl : k i q = x := by
      rw [hke hq, hqe]
      exact e.right_inv (hφs.subset hx)
    rw [hφk q hq, ← hL, hV.linear i q (Metric.ball_subset_closedBall (hes.subset hq).2)]
    have h1 : φ ∘ k i =ᶠ[𝓝 q] L := eventually_of_mem (e.open_source.mem_nhds hq) hφk
    have h2 := mfderiv_comp_apply q ((hφ1.contMDiffAt (φ.open_source.mem_nhds hx)).mdifferentiableAt
      (by simp)) ((P.isLocalDiffeomorph i q).contMDiffAt.mdifferentiableAt (by simp))
      (saddleField (ε i) q)
    rw [h1.mfderiv_eq, (hLd q).mfderiv] at h2
    exact congrFun (congrArg _ h2.symm) n

/-- The middle of a lower handle is a zero with one negative rate. -/
theorem IsVertical.isLinearZero_of_neg (hV : IsVertical a ε j k s V) (P : IsModelSpace a ε j k)
    {i : ι} (hi : ε i = -1) : Canon.IsLinearZero V (k i 0) 1 := by
  let L : (ℂ × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun p => !₂[p.2, p.1.re, p.1.im]
      invFun := fun v => (⟨v 1, v 2⟩, v 0)
      map_add' := fun p q => by ext n; fin_cases n <;> simp
      map_smul' := fun c p => by ext n; fin_cases n <;> simp
      left_inv := fun p => by simp
      right_inv := fun v => by ext n; fin_cases n <;> simp }
  refine isLinearZero_of_coordinates hV P i (by norm_num) L.toContinuousLinearEquiv fun p n => ?_
  change L (saddleField (ε i) p) n = Canon.morseSign 1 n * L p n
  rw [hi]
  fin_cases n <;> simp [L, saddleField, Canon.morseSign]

/-- The middle of an upper handle is a zero with two negative rates. -/
theorem IsVertical.isLinearZero_of_pos (hV : IsVertical a ε j k s V) (P : IsModelSpace a ε j k)
    {i : ι} (hi : ε i = 1) : Canon.IsLinearZero V (k i 0) 2 := by
  let L : (ℂ × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun p => !₂[p.1.re, p.1.im, p.2]
      invFun := fun v => (⟨v 0, v 1⟩, v 2)
      map_add' := fun p q => by ext n; fin_cases n <;> simp
      map_smul' := fun c p => by ext n; fin_cases n <;> simp
      left_inv := fun p => by simp
      right_inv := fun v => by ext n; fin_cases n <;> simp }
  refine isLinearZero_of_coordinates hV P i (by norm_num) L.toContinuousLinearEquiv fun p n => ?_
  change L (saddleField (ε i) p) n = Canon.morseSign 2 n * L p n
  rw [hi]
  fin_cases n <;> simp [L, saddleField, Canon.morseSign]

end Sutured.DiagramModel

end
