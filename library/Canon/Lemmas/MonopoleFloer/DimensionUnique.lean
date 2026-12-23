/-
Uniqueness of the dimension of the decaying solutions of the linearised flow.
-/
import Canon.MonopoleFloer.Trajectory
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The dimension of a moduli space is unique
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y)

/-- Two dimensions of the decaying solutions within a set of paths are equal. -/
theorem HasDimensionWithin.eq_of_hasDimensionWithin {T : Set (ℝ → Tangent Y)} {γ : ℝ → BlownUp Y} {n m : ℕ}
    (hn : HasDimensionWithin he u q T γ n) (hm : HasDimensionWithin he u q T γ m) : n = m := by
  classical
  suffices key : ∀ {n m : ℕ}, HasDimensionWithin he u q T γ n →
      HasDimensionWithin he u q T γ m → n ≤ m from le_antisymm (key hn hm) (key hm hn)
  intro n m hn hm
  obtain ⟨v, hv, hvu⟩ := hn
  obtain ⟨w, hw, hwu⟩ := hm
  have hA : ∀ i, ∃ x : Fin m → ℝ, ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
      ∀ t, v i t = ∑ j, x j • w j t + gaugeDirection he u (γ t) f := fun i =>
    (hwu (v i) (hv i).1 (hv i).2.1 (hv i).2.2).exists
  have hB : ∀ j, ∃ x : Fin n → ℝ, ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
      ∀ t, w j t = ∑ i, x i • v i t + gaugeDirection he u (γ t) f := fun j =>
    (hvu (w j) (hw j).1 (hw j).2.1 (hw j).2.2).exists
  choose A f hf hA using hA
  choose B g hg hB using hB
  have hgauge : ∀ (i : Fin n) t, gaugeDirection he u (γ t) (fun y => f i y + ∑ j, A i j * g j y) =
      gaugeDirection he u (γ t) (f i) + ∑ j, A i j • gaugeDirection he u (γ t) (g j) := by
    intro i t
    refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_))
    · have hd : ∀ j, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (g j) y := fun j =>
        (hg j).mdifferentiableAt (by simp)
      have hsum : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun z => ∑ j, A i j * g j z) y :=
        ((contMDiff_finsum_mul A i hg).mdifferentiableAt (by simp))
      have e2 : frameDeriv e k (fun z => ∑ j, A i j * g j z) y =
          ∑ j, A i j * frameDeriv e k (g j) y := by
        have key : ∀ s : Finset (Fin m), frameDeriv e k (fun z => ∑ j ∈ s, A i j * g j z) y =
            ∑ j ∈ s, A i j * frameDeriv e k (g j) y := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp [frameDeriv_fun_const]
          | insert j s hj ih =>
            simp only [Finset.sum_insert hj]
            rw [frameDeriv_fun_add (e := e) (i := k) (f := fun z => A i j * g j z)
              (g := fun z => ∑ j ∈ s, A i j * g j z)
              (mdifferentiableAt_const.mul (hd j))
              ((contMDiff_finset_sum_mul A i hg s).mdifferentiableAt (by simp)), ih,
              frameDeriv_fun_mul e k mdifferentiableAt_const (hd j), frameDeriv_fun_const,
              zero_mul, add_zero]
        exact key Finset.univ
      simp only [gaugeDirection, Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Pi.add_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [frameDeriv_fun_add (e := e) (i := k) (f := f i) (g := fun z => ∑ j, A i j * g j z)
        ((hf i).mdifferentiableAt (by simp)) hsum, e2, mul_add, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun j _ => by ring)
    · simp [gaugeDirection, Prod.fst_sum, Prod.snd_sum]
    · simp only [gaugeDirection, Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Pi.add_apply,
        Finset.sum_apply, Pi.smul_apply, add_smul, Finset.sum_smul, smul_smul]
  have hmul : ∀ i i', ∑ j, A i j * B j i' = if i = i' then 1 else 0 := by
    intro i
    have huniq := (hvu (v i) (hv i).1 (hv i).2.1 (hv i).2.2).unique
      (y₁ := fun i' => ∑ j, A i j * B j i') (y₂ := fun i' => if i = i' then 1 else 0)
      ⟨fun y => f i y + ∑ j, A i j * g j y, (hf i).add (contMDiff_finsum_mul A i hg),
        fun t => ?_⟩ ⟨fun _ => 0, contMDiff_const, fun t => ?_⟩
    · exact congrFun huniq
    · rw [hgauge, hA i t]
      simp only [hB, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul,
        Finset.sum_smul]
      rw [Finset.sum_comm]
      abel
    · have h0 : gaugeDirection he u (γ t) (fun _ => (0 : ℝ)) = 0 := by
        refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext rfl (funext fun y => ?_))
        · simp [gaugeDirection, frameDeriv_fun_const]
        · simp [gaugeDirection]
      rw [h0, add_zero]
      simp [ite_smul]
  have hAB : (Matrix.of A) * (Matrix.of B) = 1 := by
    ext i i'
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hmul i i'
  by_contra hlt
  have hle := (Matrix.of A).rank_mul_le_left (Matrix.of B)
  rw [hAB, Matrix.rank_one, Fintype.card_fin] at hle
  exact hlt (hle.trans ((Matrix.of A).rank_le_card_width.trans (Fintype.card_fin m).le))
where
  contMDiff_finset_sum_mul {n m : ℕ} (A : Fin n → Fin m → ℝ) (i : Fin n) {g : Fin m → Y → ℝ}
      (hg : ∀ j, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (g j)) (s : Finset (Fin m)) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun z => ∑ j ∈ s, A i j * g j z :=
    contMDiff_finsetSum fun j _ => contMDiff_const.mul (hg j)
  contMDiff_finsum_mul {n m : ℕ} (A : Fin n → Fin m → ℝ) (i : Fin n) {g : Fin m → Y → ℝ}
      (hg : ∀ j, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (g j)) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun z => ∑ j, A i j * g j z :=
    contMDiff_finset_sum_mul A i hg Finset.univ

end MonopoleFloer
