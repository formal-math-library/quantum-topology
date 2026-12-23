import Canon.Other.Proofs.Lemmas.FiniteType.KZ.Rectangle
import Canon.Other.Proofs.Lemmas.FiniteType.KZ.NilpotentODE
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.Flat
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Transport across a slab of moving points

For points `w a (u, t)` that stay distinct on a rectangle, the pull-back of the KZ form is flat.
Hence the transport from the level `p` to the level `q` changes with `u` only through the values of
the form on the two boundary levels.
-/

noncomputable section

open Set Filter Topology

namespace Canon.Kontsevich

open NilpotentODE

variable {N : ℕ} {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
  {T : Fin N → Fin N → 𝔸} {S : Finset (Fin N)}

/-- The pull-back of the KZ form along `w`, on the tangent vector `v` at `x`. -/
def pullForm (T : Fin N → Fin N → 𝔸) (S : Finset (Fin N)) (w : Fin N → ℝ × ℝ → ℂ) (v : ℝ × ℝ)
    (x : ℝ × ℝ) : 𝔸 :=
  kzForm T S (fun a => w a x) fun a => fderiv ℝ (w a) x v

omit [CompleteSpace 𝔸] in
/-- The KZ form as half the sum over ordered pairs. -/
theorem kzForm_eq_half (hT : IsInfinitesimalBraidFamily T) (z x : Fin N → ℂ) :
    kzForm T S z x = (1 / 2 : ℂ) • ∑ a ∈ S, ∑ b ∈ S, ((x a - x b) / (z a - z b)) • T a b := by
  have h : ∑ a ∈ S, ∑ b ∈ S, (x b / (z a - z b)) • T a b = -kzForm T S z x := by
    rw [Finset.sum_comm, kzForm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [gaudin, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hT.symm b a, smul_smul, ← neg_sub (z a) (z b), div_neg, neg_smul, div_eq_mul_inv]
  simp only [sub_div, sub_smul, Finset.sum_sub_distrib, h, sub_neg_eq_add]
  rw [show ∑ a ∈ S, ∑ b ∈ S, (x a / (z a - z b)) • T a b = kzForm T S z x by
    simp [kzForm, gaudin, Finset.smul_sum, smul_smul, div_eq_mul_inv], ← two_smul ℂ, smul_smul]
  norm_num

omit [CompleteSpace 𝔸] in
/-- The KZ form takes its values where the family does. -/
theorem kzForm_mem {I : Submodule ℂ 𝔸} (hI : ∀ a b, T a b ∈ I) (z x : Fin N → ℂ) :
    kzForm T S z x ∈ I :=
  I.sum_mem fun _ _ => I.smul_mem _ (I.sum_mem fun _ _ => I.smul_mem _ (hI _ _))

variable {w : Fin N → ℝ × ℝ → ℂ} {U : Set (ℝ × ℝ)}

omit [CompleteSpace 𝔸] in
/-- The derivative of the pull-back of the KZ form on a constant vector, in a direction. -/
theorem hasFDerivAt_pullForm (hT : IsInfinitesimalBraidFamily T) {x : ℝ × ℝ}
    (hw : ∀ a ∈ S, ContDiffAt ℝ 2 (w a) x) (hinj : InjOn (fun a => w a x) S) (v : ℝ × ℝ) :
    ∃ D : ℝ × ℝ →L[ℝ] 𝔸, HasFDerivAt (pullForm T S w v) D x ∧ ∀ v', D v' =
      (1 / 2 : ℂ) • ∑ a ∈ S, ∑ b ∈ S,
        ((fderiv ℝ (fderiv ℝ (w a)) x v' v - fderiv ℝ (fderiv ℝ (w b)) x v' v) / (w a x - w b x) -
          (fderiv ℝ (w a) x v - fderiv ℝ (w b) x v) * (fderiv ℝ (w a) x v' - fderiv ℝ (w b) x v')
            / (w a x - w b x) ^ 2) • T a b := by
  have hterm : ∀ a ∈ S, ∀ b ∈ S, ∃ D : ℝ × ℝ →L[ℝ] 𝔸,
      HasFDerivAt (fun y => ((fderiv ℝ (w a) y v - fderiv ℝ (w b) y v) / (w a y - w b y)) • T a b)
        D x ∧ ∀ v', D v' =
        ((fderiv ℝ (fderiv ℝ (w a)) x v' v - fderiv ℝ (fderiv ℝ (w b)) x v' v) / (w a x - w b x) -
          (fderiv ℝ (w a) x v - fderiv ℝ (w b) x v) * (fderiv ℝ (w a) x v' - fderiv ℝ (w b) x v')
            / (w a x - w b x) ^ 2) • T a b := by
    intro a ha b hb
    rcases eq_or_ne a b with rfl | hab
    · refine ⟨0, ?_, fun v' => by simp [hT.diag]⟩
      simp only [hT.diag, smul_zero]
      exact hasFDerivAt_const _ _
    have hne : w a x - w b x ≠ 0 := sub_ne_zero.2 fun h => hab (hinj ha hb h)
    have hd : ∀ c ∈ S, HasFDerivAt (fun y => fderiv ℝ (w c) y v)
        ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ (w c)) x)) x := fun c hc =>
      (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp x
        (((hw c hc).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
    have hf : ∀ c ∈ S, HasFDerivAt (w c) (fderiv ℝ (w c) x) x := fun c hc =>
      ((hw c hc).differentiableAt (by simp)).hasFDerivAt
    refine ⟨_, ((((hd a ha).sub (hd b hb)).mul
      ((hasFDerivAt_inv' (𝕜 := ℝ) hne).comp x ((hf a ha).sub (hf b hb)))).smul_const
        (T a b)).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_), fun v' => ?_⟩
    · simp [div_eq_mul_inv]
    · simp only [ContinuousLinearMap.smulRight_apply]
      congr 1
      simp
      field_simp
      ring
  choose! D hD hDeq using hterm
  refine ⟨(1 / 2 : ℂ) • ∑ a ∈ S, ∑ b ∈ S, D a b, ?_, fun v' => ?_⟩
  · refine ((HasFDerivAt.fun_sum fun a ha => HasFDerivAt.fun_sum fun b hb =>
      hD a ha b hb).const_smul (1 / 2 : ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    exact kzForm_eq_half hT _ _
  · simp only [smul_apply, sum_apply]
    congr 1
    exact Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hDeq a ha b hb v'

variable {I : Submodule ℂ 𝔸} {n : ℕ}

/-- The transport of the moving points from the level `p` to the level `q`: it carries the value of
every solution at `p` to its value at `q`, and its derivative in `u` is given by the values of the
form at the two levels. -/
theorem exists_slab_transport (hI : I ^ n = ⊥) (hT : IsInfinitesimalBraidFamily T)
    (hmem : ∀ a b, T a b ∈ I) {a b c d p q : ℝ} (hp : p ∈ Ioo c d) (hq : q ∈ Ioo c d)
    (hw : ∀ i ∈ S, ContDiffOn ℝ 2 (w i) (Ioo a b ×ˢ Ioo c d))
    (hinj : ∀ x ∈ Ioo a b ×ˢ Ioo c d, InjOn (fun i => w i x) S) :
    ∃ W : ℝ → 𝔸, ∀ u ∈ Ioo a b,
      HasDerivAt W (pullForm T S w (1, 0) (u, q) * W u - W u * pullForm T S w (1, 0) (u, p)) u ∧
      ∀ Y, IsSolutionOn (fun t => pullForm T S w (0, 1) (u, t)) Y (Ioo c d) → Y q = W u * Y p := by
  rcases (Ioo a b).eq_empty_or_nonempty with h | ⟨u₀, hu₀⟩
  · exact ⟨0, by simp [h]⟩
  set R := Ioo a b ×ˢ Ioo c d
  have hR : IsOpen R := isOpen_Ioo.prod isOpen_Ioo
  have hat : ∀ x ∈ R, ∀ i ∈ S, ContDiffAt ℝ 2 (w i) x := fun x hx i hi =>
    (hw i hi).contDiffAt (hR.mem_nhds hx)
  have hd : ∀ x ∈ R, ∀ v, DifferentiableAt ℝ (pullForm T S w v) x := fun x hx v =>
    (hasFDerivAt_pullForm hT (hat x hx) (hinj x hx) v).choose_spec.1.differentiableAt
  have hclosed : ∀ x ∈ R, fderiv ℝ (pullForm T S w (1, 0)) x (0, 1) =
      fderiv ℝ (pullForm T S w (0, 1)) x (1, 0) := by
    intro x hx
    obtain ⟨D₁, h₁, e₁⟩ := hasFDerivAt_pullForm hT (hat x hx) (hinj x hx) ((1, 0) : ℝ × ℝ)
    obtain ⟨D₂, h₂, e₂⟩ := hasFDerivAt_pullForm hT (hat x hx) (hinj x hx) ((0, 1) : ℝ × ℝ)
    rw [h₁.fderiv, h₂.fderiv, e₁, e₂]
    congr 1
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    rw [((hat x hx i hi).isSymmSndFDerivAt (by simp)).eq ((0, 1) : ℝ × ℝ) (1, 0),
      ((hat x hx j hj).isSymmSndFDerivAt (by simp)).eq ((0, 1) : ℝ × ℝ) (1, 0)]
    congr 1
    ring
  obtain ⟨G, hG₀, hG⟩ := exists_rectangle_solution hI
    (Ωu := pullForm T S w (1, 0)) (Ωv := pullForm T S w (0, 1))
    (fun x hx => (hd x hx _).differentiableWithinAt)
    (fun x hx => (hd x hx _).differentiableWithinAt) hclosed
    (fun x hx => kzForm_commute hT (hinj x hx) _ _)
    (fun x _ => ⟨kzForm_mem hmem _ _, kzForm_mem hmem _ _⟩)
    (show (u₀, p) ∈ R from ⟨hu₀, hp⟩) 1
  have hsolu : IsSolutionOn (fun u => pullForm T S w (1, 0) (u, p)) (fun u => G (u, p))
      (Ioo a b) := fun u hu => (hG u hu p hp).1
  have hcont : ContinuousOn (fun u => pullForm T S w (1, 0) (u, p)) (Ioo a b) := fun u hu =>
    ((hd (u, p) ⟨hu, hp⟩ _).continuousAt.comp (f := fun u : ℝ => (u, p))
      (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  have hunit : ∀ u ∈ Ioo a b, IsUnit (G (u, p)) := fun u hu =>
    hsolu.isUnit hI hcont (fun t _ => kzForm_mem hmem _ _) hu₀
      (by rw [show G (u₀, p) = 1 from hG₀]; exact isUnit_one) hu
  refine ⟨fun u => G (u, q) * Ring.inverse (G (u, p)), fun u hu => ⟨?_, fun Y hY => ?_⟩⟩
  · obtain ⟨g, hg⟩ := hunit u hu
    have hinv := (hasFDerivAt_ringInverse (𝕜 := ℝ) g).comp_hasDerivAt_of_eq u (hG u hu p hp).1 hg
    refine ((hG u hu q hq).1.mul hinv).congr_deriv ?_
    rw [Function.comp_apply, ← hg, Ring.inverse_unit]
    simp [mul_assoc, sub_eq_add_neg, ← hg]
  · have hsol : IsSolutionOn (fun t => pullForm T S w (0, 1) (u, t))
        (fun t => G (u, t) * (Ring.inverse (G (u, p)) * Y p)) (Ioo c d) := fun t ht => by
      simpa [mul_assoc] using (hG u hu t ht).2.mul_const (Ring.inverse (G (u, p)) * Y p)
    have := hY.eqOn hI hsol (fun t _ => kzForm_mem hmem _ _) isOpen_Ioo isPreconnected_Ioo
      (l := pure p) (mem_pure.2 hp) (tendsto_pure_nhds Y p)
      (by
        convert tendsto_pure_nhds (fun t => G (u, t) * (Ring.inverse (G (u, p)) * Y p)) p using 2
        rw [← mul_assoc, Ring.mul_inverse_cancel _ (hunit u hu), one_mul]) hq
    rw [this, mul_assoc]

end Canon.Kontsevich
