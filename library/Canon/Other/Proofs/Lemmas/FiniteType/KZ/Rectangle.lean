import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Algebra.Algebra.Operations

/-!
# Commuting flows with nilpotent coefficients

On a convex open set a closed one-form `Ω` with values in a submodule `I`, `I ^ n = ⊥`, of a
complete normed `ℂ`-algebra, whose values at each point commute, is integrable: there is a joint
solution of `dG = Ω G` with any prescribed value at a point. For two real variables these are two
commuting flows on a rectangle.
-/

noncomputable section

namespace Canon.NilpotentODE

variable {𝔸 E : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `dG = Ω G` at every point of `s`. -/
def IsJointSolutionOn (Ω : E → E →L[ℝ] 𝔸) (G : E → 𝔸) (s : Set E) : Prop :=
  ∀ x ∈ s, HasFDerivAt G (((ContinuousLinearMap.mul ℝ 𝔸).flip (G x)).comp (Ω x)) x

variable {I : Submodule ℂ 𝔸} {n : ℕ} (hI : I ^ n = ⊥) {Ω : E → E →L[ℝ] 𝔸} {s : Set E}

include hI in
/-- A closed form on a convex open set whose values commute pointwise has a joint solution with any
value at a given point. -/
theorem exists_isJointSolutionOn (hs : Convex ℝ s) (hso : IsOpen s)
    (hΩ : DifferentiableOn ℝ Ω s) (hclosed : ∀ x ∈ s, ∀ v w, fderiv ℝ Ω x v w = fderiv ℝ Ω x w v)
    (hcomm : ∀ x ∈ s, ∀ v w, Commute (Ω x v) (Ω x w)) (hmem : ∀ x ∈ s, ∀ v, Ω x v ∈ I)
    {x₀ : E} (hx₀ : x₀ ∈ s) (c : 𝔸) :
    ∃ G, IsJointSolutionOn Ω G s ∧ G x₀ = c := by
  set L := (ContinuousLinearMap.mul ℝ 𝔸).flip
  suffices key : ∀ k, ∃ G T U : E → 𝔸, G x₀ = c ∧
      (∀ x ∈ s, HasFDerivAt G ((L (G x - T x)).comp (Ω x)) x) ∧
      (∀ x ∈ s, HasFDerivAt T ((L (U x)).comp (Ω x)) x ∧
        ∀ v w, fderiv ℝ Ω x v w * T x + Ω x w * (Ω x v * U x) =
          fderiv ℝ Ω x w v * T x + Ω x v * (Ω x w * U x)) ∧
      ∀ j, n ≤ j + k → ∀ a ∈ I ^ j, ∀ x ∈ s, a * T x = 0 by
    obtain ⟨G, T, U, hG₀, hG, -, hvan⟩ := key n
    refine ⟨G, fun x hx => ?_, hG₀⟩
    have hT : T x = 0 := by
      simpa using hvan 0 (by omega) 1
        (by rw [Submodule.pow_zero]; exact Submodule.one_le.1 le_rfl) x hx
    simpa [hT] using hG x hx
  intro k
  induction k with
  | zero =>
    refine ⟨fun _ => c, fun _ => c, 0, rfl, fun x _ => ?_, fun x hx => ⟨?_, fun v w => ?_⟩, ?_⟩
    · simpa using hasFDerivAt_const c x
    · simpa using hasFDerivAt_const c x
    · simp [hclosed x hx v w]
    · intro j hj a ha x _
      have : I ^ j = ⊥ := by
        rw [show j = n + (j - n) by omega, pow_add, hI, Submodule.bot_mul]
      simp [(Submodule.mem_bot ℂ).1 (this ▸ ha)]
  | succ k ih =>
    obtain ⟨G, T, U, hG₀, hG, hT, hvan⟩ := ih
    have hd : ∀ x ∈ s, HasFDerivAt (fun y => (L (T y)).comp (Ω y)) _ x := fun x hx =>
      (L.hasFDerivAt.comp x (hT x hx).1).clm_comp
        (hΩ.differentiableAt (hso.mem_nhds hx)).hasFDerivAt
    obtain ⟨F, hF⟩ := hs.exists_forall_hasFDerivAt_of_fderiv_symmetric hso
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      fun x hx v w => by
        rw [(hd x hx).fderiv]
        simpa [L] using (hT x hx).2 v w
    refine ⟨fun x => G x + (F x - F x₀), fun x => F x - F x₀, T, by simp [hG₀],
      fun x hx => ?_, fun x hx => ⟨(hF x hx).sub_const _, fun v w => ?_⟩, ?_⟩
    · refine ((hG x hx).add ((hF x hx).sub_const (F x₀))).congr_fderiv ?_
      ext v
      simp [L]
    · rw [hclosed x hx v w, ← mul_assoc, ← mul_assoc, (hcomm x hx w v).eq]
    · intro j hj a ha x hx
      have hda : ∀ y ∈ s, HasFDerivAt (fun y => a * (F y - F x₀)) (0 : E →L[ℝ] 𝔸) y := by
        intro y hy
        refine (((hF y hy).sub_const (F x₀)).const_mul a).congr_fderiv ?_
        ext v
        simp [L, ← mul_assoc, hvan (j + 1) (by omega) (a * Ω y v)
          (by rw [pow_succ]; exact Submodule.mul_mem_mul ha (hmem y hy v)) y hy]
      have h := hs.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
        (fun y hy => (hda y hy).differentiableAt.differentiableWithinAt)
        (fun y hy => (hda y hy).hasFDerivWithinAt.fderivWithin (hso.uniqueDiffOn y hy)) hx hx₀
      simpa using h

/-- The one-form `Ωu du + Ωv dv` of the plane. -/
def planeForm (Ωu Ωv : ℝ × ℝ → 𝔸) (x : ℝ × ℝ) : ℝ × ℝ →L[ℝ] 𝔸 :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Ωu x) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Ωv x)

omit [CompleteSpace 𝔸] in
theorem planeForm_apply (Ωu Ωv : ℝ × ℝ → 𝔸) (x v : ℝ × ℝ) :
    planeForm Ωu Ωv x v = v.1 • Ωu x + v.2 • Ωv x := by
  simp [planeForm]

variable {Ωu Ωv : ℝ × ℝ → 𝔸} {Z : ℝ × ℝ → 𝔸} {U : Set (ℝ × ℝ)} {u v : ℝ}

omit [CompleteSpace 𝔸] in
theorem IsJointSolutionOn.hasDerivAt_fst (hZ : IsJointSolutionOn (planeForm Ωu Ωv) Z U)
    (h : (u, v) ∈ U) : HasDerivAt (fun r => Z (r, v)) (Ωu (u, v) * Z (u, v)) u := by
  simpa [planeForm_apply, Function.comp_def] using
    (hZ (u, v) h).comp_hasDerivAt u ((hasDerivAt_id u).prodMk (hasDerivAt_const u v))

omit [CompleteSpace 𝔸] in
theorem IsJointSolutionOn.hasDerivAt_snd (hZ : IsJointSolutionOn (planeForm Ωu Ωv) Z U)
    (h : (u, v) ∈ U) : HasDerivAt (fun r => Z (u, r)) (Ωv (u, v) * Z (u, v)) v := by
  simpa [planeForm_apply, Function.comp_def] using
    (hZ (u, v) h).comp_hasDerivAt v ((hasDerivAt_const v u).prodMk (hasDerivAt_id v))

include hI in
/-- Two commuting flows on an open rectangle, closed as a one-form, have a joint solution with any
value at a given point. -/
theorem exists_rectangle_jointSolution {a b c d : ℝ}
    (hu : DifferentiableOn ℝ Ωu (Set.Ioo a b ×ˢ Set.Ioo c d))
    (hv : DifferentiableOn ℝ Ωv (Set.Ioo a b ×ˢ Set.Ioo c d))
    (hclosed : ∀ x ∈ Set.Ioo a b ×ˢ Set.Ioo c d, fderiv ℝ Ωu x (0, 1) = fderiv ℝ Ωv x (1, 0))
    (hcomm : ∀ x ∈ Set.Ioo a b ×ˢ Set.Ioo c d, Commute (Ωu x) (Ωv x))
    (hmem : ∀ x ∈ Set.Ioo a b ×ˢ Set.Ioo c d, Ωu x ∈ I ∧ Ωv x ∈ I)
    {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ Set.Ioo a b ×ˢ Set.Ioo c d) (z : 𝔸) :
    ∃ Z, IsJointSolutionOn (planeForm Ωu Ωv) Z (Set.Ioo a b ×ˢ Set.Ioo c d) ∧ Z x₀ = z := by
  set s := Set.Ioo a b ×ˢ Set.Ioo c d
  set P := ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) 𝔸 (ContinuousLinearMap.fst ℝ ℝ ℝ)
  set Q := ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) 𝔸 (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hs : IsOpen s := isOpen_Ioo.prod isOpen_Ioo
  have hd : ∀ x ∈ s, HasFDerivAt (fun y => P (Ωu y) + Q (Ωv y))
      (P.comp (fderiv ℝ Ωu x) + Q.comp (fderiv ℝ Ωv x)) x := fun x hx =>
    (P.hasFDerivAt.comp x (hu.differentiableAt (hs.mem_nhds hx)).hasFDerivAt).add
      (Q.hasFDerivAt.comp x (hv.differentiableAt (hs.mem_nhds hx)).hasFDerivAt)
  suffices ∃ Z, IsJointSolutionOn (fun y => P (Ωu y) + Q (Ωv y)) Z s ∧ Z x₀ = z by
    exact this
  refine exists_isJointSolutionOn hI ((convex_Ioo a b).prod (convex_Ioo c d)) hs
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx v w => ?_) (fun x hx v w => ?_) (fun x hx v => ?_) hx₀ z
  · rw [(hd x hx).fderiv]
    have hsplit : ∀ w : ℝ × ℝ, w = w.1 • ((1, 0) : ℝ × ℝ) + w.2 • ((0, 1) : ℝ × ℝ) := fun w => by
      simp
    conv_lhs => rw [hsplit v, hsplit w]
    conv_rhs => rw [hsplit v, hsplit w]
    simp only [map_add, map_smul, add_apply,
      smul_apply, ContinuousLinearMap.comp_apply]
    simp [P, Q, hclosed x hx, smul_smul, smul_add, mul_comm]
    abel
  · have happ : ∀ v : ℝ × ℝ, (P (Ωu x) + Q (Ωv x)) v = v.1 • Ωu x + v.2 • Ωv x := fun v => by
      simp [P, Q]
    rw [happ, happ]
    have h := hcomm x hx
    exact ((((Commute.refl _).smul_left v.1).smul_right w.1).add_right
      ((h.smul_left v.1).smul_right w.2)).add_left
        (((h.symm.smul_left v.2).smul_right w.1).add_right
          (((Commute.refl _).smul_left v.2).smul_right w.2))
  · simpa [P, Q] using I.add_mem (I.smul_mem (v.1 : ℂ) (hmem x hx).1)
      (I.smul_mem (v.2 : ℂ) (hmem x hx).2)

include hI in
/-- The joint solution of two commuting flows on an open rectangle, by partial derivatives. -/
theorem exists_rectangle_solution {a b c d : ℝ}
    (hu : DifferentiableOn ℝ Ωu (Set.Ioo a b ×ˢ Set.Ioo c d))
    (hv : DifferentiableOn ℝ Ωv (Set.Ioo a b ×ˢ Set.Ioo c d))
    (hclosed : ∀ x ∈ Set.Ioo a b ×ˢ Set.Ioo c d, fderiv ℝ Ωu x (0, 1) = fderiv ℝ Ωv x (1, 0))
    (hcomm : ∀ x ∈ Set.Ioo a b ×ˢ Set.Ioo c d, Commute (Ωu x) (Ωv x))
    (hmem : ∀ x ∈ Set.Ioo a b ×ˢ Set.Ioo c d, Ωu x ∈ I ∧ Ωv x ∈ I)
    {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ Set.Ioo a b ×ˢ Set.Ioo c d) (z : 𝔸) :
    ∃ Z : ℝ × ℝ → 𝔸, Z x₀ = z ∧ ∀ u ∈ Set.Ioo a b, ∀ v ∈ Set.Ioo c d,
      HasDerivAt (fun r => Z (r, v)) (Ωu (u, v) * Z (u, v)) u ∧
        HasDerivAt (fun r => Z (u, r)) (Ωv (u, v) * Z (u, v)) v := by
  obtain ⟨Z, hZ, hZ₀⟩ := exists_rectangle_jointSolution hI hu hv hclosed hcomm hmem hx₀ z
  exact ⟨Z, hZ₀, fun u hu v hv => ⟨hZ.hasDerivAt_fst ⟨hu, hv⟩, hZ.hasDerivAt_snd ⟨hu, hv⟩⟩⟩

end Canon.NilpotentODE
