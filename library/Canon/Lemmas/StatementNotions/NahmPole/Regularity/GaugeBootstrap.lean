/-
All derivatives from covariant ones in the algebraic gauge.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.HeightBound
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.SliceMap

/-!
# The bootstrap in the algebraic gauge

Where a connection is an algebraic function of a family `q` times a first covariant derivative of
`q`, the bounds `D_l q = O(y^(-|l|))` give `∂^l q = O(y^(-|l|))` and `∂^l A = O(y^(-|l|-1))`, by
induction on the order.

## Main results

* `KapustinWitten.StatementNotions.isHeightBounded_of_covIter`: the bootstrap.
-/

open Set Filter Topology
open scoped ContDiff Matrix

noncomputable section

namespace KapustinWitten.StatementNotions

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- A partial derivative in a coframe with inverse frame. -/
theorem fderiv_eq_sum_frameDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e : Coord → Matrix (Fin 4) (Fin 4) ℝ} {z : Coord} (hdet : (e z).det ≠ 0) (f : Coord → E)
    (μ : Fin 4) :
    fderiv ℝ f z (Pi.single μ 1) =
      ∑ a, e z a μ • frameDeriv (fun w => (e w)⁻¹) a f z := by
  have h : (Pi.single μ 1 : Coord) = ∑ a, e z a μ • frameVec (fun w => (e w)⁻¹) a z := by
    funext ν
    have h1 := congrFun₂ (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet)) ν μ
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    simp only [Pi.single_apply, Finset.sum_apply, Pi.smul_apply, frameVec, smul_eq_mul,
      mul_comm (e z _ μ), h1]
  simp only [frameDeriv, h, map_sum, map_smul]

/-- A partial derivative from covariant ones. -/
theorem fderiv_eq_sum_covDeriv {e : Coord → Matrix (Fin 4) (Fin 4) ℝ} {z : Coord}
    (hdet : (e z).det ≠ 0) (A : Coord → Fin 4 → 𝔸) (f : Coord → 𝔸) (μ : Fin 4) :
    fderiv ℝ f z (Pi.single μ 1) =
      ∑ a, e z a μ • (covDeriv (fun w => (e w)⁻¹) A a f z - bracketCLM (A z a) (f z)) := by
  rw [fderiv_eq_sum_frameDeriv hdet f μ]
  exact Finset.sum_congr rfl fun a _ => by simp [covDeriv]

/-- **The bootstrap.** -/
theorem isHeightBounded_of_covIter {O : Set Coord} (hO : IsSlab O)
    {e : Coord → Matrix (Fin 4) (Fin 4) ℝ}
    (he : ∀ m a μ, IsHeightBounded m 0 O fun z => e z a μ) (hdet : ∀ z ∈ O, (e z).det ≠ 0)
    (hE : ∀ μ a, ContDiffOn ℝ ∞ (fun z => (e z)⁻¹ μ a) O) {A : Coord → Fin 4 → 𝔸}
    (hA : ∀ a, ContDiffOn ℝ ∞ (fun z => A z a) O) {q : Fin 4 → Coord → 𝔸}
    (hq : ∀ b, ContDiffOn ℝ ∞ (q b) O)
    (hb : ∀ l b, ∃ C, ∀ z ∈ O,
      ‖covIter (fun w => (e w)⁻¹) A l (q b) z‖ ≤ C * z 3 ^ (-(l.length : ℝ)))
    {t : Fin 3 → 𝔸} {U K : Set (Fin 3 → 𝔸)} {R : (Fin 3 → 𝔸) → 𝔸 →L[ℝ] 𝔸} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hR : ContDiffOn ℝ ∞ R U)
    (hqK : ∀ z ∈ O, (fun b : Fin 3 => q b.castSucc z) ∈ K)
    (hAeq : ∀ z ∈ O, ∀ a, A z a = R (fun b : Fin 3 => q b.castSucc z)
      (∑ b : Fin 3, bracketCLM (t b) (covDeriv (fun w => (e w)⁻¹) A a (q b.castSucc) z))) :
    ∀ m, (∀ a, IsHeightBounded m (-1) O fun z => A z a) ∧
      ∀ l b, IsHeightBounded m (-(l.length : ℝ)) O (covIter (fun w => (e w)⁻¹) A l (q b)) := by
  set D := covIter (fun w : Coord => (e w)⁻¹) A with hD
  have hQ : ∀ l b, ContDiffOn ℝ ∞ (D l (q b)) O := fun l b =>
    contDiffOn_covIter hO.isOpen hE hA (hq b) l
  have conn : ∀ m, (∀ l b, IsHeightBounded m (-(l.length : ℝ)) O (D l (q b))) →
      ∀ a, IsHeightBounded m (-1) O fun z => A z a := fun m ih a => by
    have hvec : IsHeightBounded m 0 O fun z => fun b : Fin 3 => q b.castSucc z :=
      (IsHeightBounded.sum hO Finset.univ fun b _ => ((ih [] b.castSucc).clm hO
        (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => 𝔸) b)).mono hO (s' := 0) (by simp)).congr
        fun z _ => funext fun c => by simp [hD, covIter, Finset.sum_pi_single]
    have hsum : IsHeightBounded m (-1) O fun z => ∑ b : Fin 3,
        bracketCLM (t b) (D [a] (q b.castSucc) z) :=
      IsHeightBounded.sum hO _ fun b _ => ((ih [a] b.castSucc).mono hO (by simp)).clm hO _
    have h := (hvec.comp_smooth hO hU hK hKU hR hqK).bilinear hO
      (ContinuousLinearMap.id ℝ (𝔸 →L[ℝ] 𝔸)) hsum
    rw [zero_add] at h
    exact h.congr fun z hz => (hAeq z hz a).symm
  suffices ∀ m, ∀ l b, IsHeightBounded m (-(l.length : ℝ)) O (D l (q b)) from
    fun m => ⟨conn m (this m), this m⟩
  intro m
  induction m with
  | zero => exact fun l b => (hb l b).elim fun C hC => .of_norm_le (hQ l b) hC
  | succ m ih =>
    intro l b
    refine ((hb l b).elim fun C hC => IsHeightBounded.of_norm_le (hQ l b) hC).succ hO
      (f' := fun μ z => ∑ a, e z a μ • (D (a :: l) (q b) z - bracketCLM (A z a) (D l (q b) z)))
      (fun μ z hz => fderiv_eq_sum_covDeriv (hdet z hz) A _ μ)
      fun μ => .sum hO _ fun a _ => ?_
    have h1 : IsHeightBounded m (-(l.length : ℝ) - 1) O (D (a :: l) (q b)) :=
      (ih (a :: l) b).mono hO (by simp; linarith)
    have h2 := (conn m ih a).bilinear hO (-bracketCLM) (ih l b)
    rw [show (-1 : ℝ) + -(l.length : ℝ) = -(l.length : ℝ) - 1 by ring] at h2
    have h3 := (he m a μ).bilinear hO (ContinuousLinearMap.lsmul ℝ ℝ) (h1.add hO h2)
    rw [zero_add] at h3
    exact h3.congr fun z _ => by
      simp only [ContinuousLinearMap.lsmul_apply, neg_apply, bracketCLM_apply]
      abel_nf

end KapustinWitten.StatementNotions

end
