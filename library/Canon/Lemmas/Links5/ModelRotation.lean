/-
Rotations of all coordinates of Cauchy-Riemann operators on the strip.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.SignSystem

/-!
# Rotations of normal forms

Multiplying the coordinate `k` of a section by `exp (-i φ k s)` carries the Cauchy-Riemann operator
`ξ ↦ ∂ξ/∂s + i ∂ξ/∂t + S ξ` to another one, whose ends are shifted by `φ`.  When every `φ k` is a
multiple of `π`, sections that are real on the edges stay so, and orientations are pulled back.

## Main definitions

* `Links5.rotateSection φ`: the rotation of sections.
* `Links5.rotatePotential φ S`: the rotated potential.

## Main results

* `Links5.isPotential_rotate`: the ends of a rotated potential.
* `Links5.isModelSign_pullback_rotate`: half-turns pull orientations back.
-/

open scoped ContDiff
open Set HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation

noncomputable section

namespace Links5

variable {d : ℕ} {a b : Fin d → ℝ} {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- Multiplication of a section by `exp (-i φ k s)` in the coordinate `k`. -/
def rotateSection (φ : Fin d → ℝ) : (ℝ × ℝ → Fin d → ℂ) →ₗ[ℝ] (ℝ × ℝ → Fin d → ℂ) :=
  fieldMul fun q => TR.endRotation (-φ) q.1

/-- The potential of the operator rotated by `rotateSection φ`. -/
def rotatePotential (φ : Fin d → ℝ) (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (q : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (TR.endRotation (-φ) q.1).comp ((S q).comp (TR.endRotation φ q.1)) + diagI φ

/-- The rotations by `φ` and `-φ` are inverse to each other. -/
theorem endRotation_neg_comp (φ : Fin d → ℝ) (s : ℝ) (v : Fin d → ℂ) :
    TR.endRotation (-φ) s (TR.endRotation φ s v) = v := by
  rw [endRotation_comp, neg_add_cancel, endRotation_zero_speed]

/-- The rotations by `φ` and `-φ` are inverse to each other, in the other order. -/
theorem endRotation_comp_neg (φ : Fin d → ℝ) (s : ℝ) (v : Fin d → ℂ) :
    TR.endRotation φ s (TR.endRotation (-φ) s v) = v := by
  rw [endRotation_comp, add_neg_cancel, endRotation_zero_speed]

/-- Rotations of sections add. -/
theorem rotateSection_add (φ ψ : Fin d → ℝ) (u : ℝ × ℝ → Fin d → ℂ) :
    rotateSection φ (rotateSection ψ u) = rotateSection (φ + ψ) u :=
  funext fun q => by
    simp only [rotateSection, fieldMul_apply, endRotation_comp, neg_add]

/-- The rotation of speed zero changes no section. -/
theorem rotateSection_zero (u : ℝ × ℝ → Fin d → ℂ) : rotateSection (0 : Fin d → ℝ) u = u :=
  funext fun q => by
    simp only [rotateSection, fieldMul_apply, neg_zero, endRotation_zero_speed]

/-- A diagonal endomorphism commutes with rotations. -/
theorem endRotation_diagI (φ a : Fin d → ℝ) (s : ℝ) (v : Fin d → ℂ) :
    TR.endRotation φ s (diagI a v) = diagI a (TR.endRotation φ s v) := by
  funext i
  simp only [diagI, CR.diagTerm_apply, TR.endRotation_apply]
  ring

/-- Diagonal endomorphisms add. -/
theorem diagI_add (φ ψ : Fin d → ℝ) : diagI (φ + ψ) = diagI φ + diagI ψ := by
  refine ContinuousLinearMap.ext fun v => funext fun i => ?_
  simp only [diagI, CR.diagTerm_apply, add_apply, Pi.add_apply]
  push_cast
  ring

/-- The negative of a diagonal endomorphism. -/
theorem diagI_neg (φ : Fin d → ℝ) : diagI (-φ) = -diagI φ := by
  refine ContinuousLinearMap.ext fun v => funext fun i => ?_
  simp [diagI]

/-- Rotations of potentials add. -/
theorem rotatePotential_add (φ ψ : Fin d → ℝ) (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    rotatePotential φ (rotatePotential ψ S) = rotatePotential (φ + ψ) S := by
  refine funext fun q => ContinuousLinearMap.ext fun v => ?_
  simp only [rotatePotential, add_apply, ContinuousLinearMap.comp_apply, map_add, endRotation_comp,
    ← neg_add, add_comm ψ φ, diagI_add]
  rw [endRotation_diagI, endRotation_neg_comp, add_assoc, add_comm (diagI ψ v)]

/-- The constant potential `i diag a` is rotated to `i diag (a + φ)`. -/
theorem rotate_diagI (φ a : Fin d → ℝ) (s : ℝ) :
    (TR.endRotation (-φ) s).comp ((diagI a).comp (TR.endRotation φ s)) + diagI φ =
      diagI (a + φ) := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [diagI_add, add_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ← endRotation_diagI, endRotation_neg_comp]

/-- A rotated potential has the shifted ends. -/
theorem isPotential_rotate (hS : IsPotential a b S) (φ : Fin d → ℝ) :
    IsPotential (a + φ) (b + φ) (rotatePotential φ S) := by
  have hG : ∀ ψ : Fin d → ℝ, ContDiff ℝ ∞ fun q : ℝ × ℝ => TR.endRotation ψ q.1 := fun ψ =>
    (TR.contDiff_endRotation _).comp contDiff_fst
  have key : ∀ {c : Fin d → ℝ} {σ : ℤˣ}, ConvergesAtEnd S (fun _ => diagI c) σ →
      ConvergesAtEnd (rotatePotential φ S) (fun _ => diagI (c + φ)) σ := by
    intro c σ h
    have h1 := endLimit_of_convergesAtEnd (R := 0) (hS.contDiffOn.mono inter_subset_left)
      contDiffOn_const h
    have h2 := (((EndLimit.of_fst (TR.contDiff_endRotation (-φ)).contDiffOn σ).mul
      (h1.mul (EndLimit.of_fst (TR.contDiff_endRotation φ).contDiffOn σ)))).add
      (EndLimit.const (diagI φ) σ)
    exact (h2.congr_limit (m := fun _ => diagI (c + φ))
      fun s _ => (rotate_diagI φ c s).symm).convergesAtEnd
  exact ⟨((hG (-φ)).contDiffOn.clm_comp (hS.contDiffOn.clm_comp (hG φ).contDiffOn)).add
    contDiffOn_const, key hS.left, key hS.right⟩

/-- A rotated static potential is static. -/
theorem isStatic_rotate {R : ℝ} (hR : IsStatic a b R S) (φ : Fin d → ℝ) :
    IsStatic (a + φ) (b + φ) R (rotatePotential φ S) := fun s t =>
  ⟨fun ht => by rw [rotatePotential, (hR s t).1 ht]; exact rotate_diagI φ a s,
    fun ht => by rw [rotatePotential, (hR s t).2 ht]; exact rotate_diagI φ b s⟩

/-- Rotated paths of potentials stay continuous. -/
theorem isSupContinuous_rotate {P : Type*} [TopologicalSpace P]
    {S : P → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {K : Set P} (h : IsSupContinuous S K)
    (φ : Fin d → ℝ) : IsSupContinuous (fun τ => rotatePotential φ (S τ)) K := by
  obtain ⟨C, hC⟩ := (hasBoundedDeriv_endRotation (-φ)).2 0
  obtain ⟨C', hC'⟩ := (hasBoundedDeriv_endRotation φ).2 0
  intro τ₀ hτ₀ ε hε
  filter_upwards [h τ₀ hτ₀ (ε / ((|C| + 1) * (|C'| + 1))) (by positivity)] with τ hτ p hp
  have a₁ := hC p hp
  have a₂ := hC' p hp
  rw [norm_iteratedFDerivWithin_zero] at a₁ a₂
  set G := TR.endRotation (-φ) p.1
  set G' := TR.endRotation φ p.1
  calc ‖rotatePotential φ (S τ) p - rotatePotential φ (S τ₀) p‖
      = ‖G.comp ((S τ p - S τ₀ p).comp G')‖ := by
        simp only [rotatePotential, add_sub_add_right_eq_sub, ContinuousLinearMap.comp_sub,
          ContinuousLinearMap.sub_comp, G, G']
    _ ≤ ‖G‖ * (‖S τ p - S τ₀ p‖ * ‖G'‖) := (G.opNorm_comp_le _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ (|C| + 1) * (ε / ((|C| + 1) * (|C'| + 1)) * (|C'| + 1)) := by
        gcongr
        · linarith [le_abs_self C]
        · exact hτ p hp
        · linarith [le_abs_self C']
    _ = ε := by field_simp

/-- The derivatives of a field of rotations. -/
theorem fderivWithin_endRotation (φ : Fin d → ℝ) {p : ℝ × ℝ} (hp : p ∈ strip) :
    fderivWithin ℝ (fun q : ℝ × ℝ => TR.endRotation φ q.1) strip p (1, 0) =
      (TR.endRotation φ p.1).comp (diagI φ) ∧
    fderivWithin ℝ (fun q : ℝ × ℝ => TR.endRotation φ q.1) strip p (0, 1) = 0 := by
  have h := ((TR.hasDerivAt_endRotation φ p.1).hasFDerivAt.comp p
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).hasFDerivWithinAt (s := strip)
  have := h.fderivWithin (((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) p hp)
  rw [show fderivWithin ℝ (fun q : ℝ × ℝ => TR.endRotation φ q.1) strip p = _ from this]
  exact ⟨by simp [diagI], by simp⟩

/-- The rotated operator is conjugate to the operator. -/
theorem modelOperator_rotate (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (φ : Fin d → ℝ)
    {u : ℝ × ℝ → Fin d → ℂ} (hu : u ∈ stripSections d) :
    modelOperator (rotatePotential φ S) u =
      rotateSection φ (modelOperator S (rotateSection (-φ) u)) := by
  show _ = fieldMul _ (fieldOperator (fun _ => Gauge.mulI d) S
    (fieldMul (fun q => TR.endRotation (- -φ) q.1) u))
  rw [neg_neg, fieldOperator_fieldMul (G := fun q => TR.endRotation φ q.1)
      ((TR.contDiff_endRotation _).comp contDiff_fst).contDiffOn hu.1.2.1
      (A' := fun _ => Gauge.mulI d) (B' := rotatePotential φ S)
      (fun p _ v => by simp only [Gauge.mulI_apply, TR.endRotation_smul_I])
      fun p hp v => ?_]
  · exact funext fun p => (endRotation_neg_comp φ p.1 _).symm
  · rw [(fderivWithin_endRotation φ hp).1, (fderivWithin_endRotation φ hp).2]
    simp only [zero_apply, map_zero, add_zero, rotatePotential, add_apply, map_add,
      ContinuousLinearMap.comp_apply, endRotation_comp_neg]
    rw [add_comm]

/-- A half-turn keeps real vectors on the edges. -/
theorem endRotation_mem_realVectors {φ : Fin d → ℝ} (hφ : ∀ k, ∃ n : ℤ, φ k = n * Real.pi) {s : ℝ}
    (hs : s = 0 ∨ s = 1) {v : Fin d → ℂ} (hv : v ∈ realVectors d) :
    TR.endRotation φ s v ∈ realVectors d := by
  intro k
  have hv := hv k
  obtain ⟨n, hn⟩ := hφ k
  rcases hs with rfl | rfl
  · simpa [TR.endRotation_apply] using hv
  · rw [TR.endRotation_apply, Complex.mul_im, hv, Complex.ofReal_one, mul_one,
      Complex.exp_ofReal_mul_I_im, hn, Real.sin_int_mul_pi]
    simp

/-- The negative of a half-turn is a half-turn. -/
theorem exists_neg_half {φ : Fin d → ℝ} (hφ : ∀ k, ∃ n : ℤ, φ k = n * Real.pi) (k : Fin d) :
    ∃ n : ℤ, (-φ) k = n * Real.pi := by
  obtain ⟨n, hn⟩ := hφ k
  exact ⟨-n, by rw [Pi.neg_apply, hn]; push_cast; ring⟩

/-- The change of sections by a half-turn. -/
def rotateChange (φ : Fin d → ℝ) (hφ : ∀ k, ∃ n : ℤ, φ k = n * Real.pi) :
    SectionChange (sectionSubmodule d) (targetSubmodule d) (stripForms d) (sectionSubmodule d)
      (targetSubmodule d) (stripForms d) :=
  fieldChange (G := fun q => TR.endRotation φ q.1) (H := fun q => TR.endRotation (-φ) q.1)
    (hasBoundedDeriv_endRotation _) (hasBoundedDeriv_endRotation _)
    (fun q _ v => ⟨endRotation_neg_comp φ q.1 v, endRotation_comp_neg φ q.1 v⟩)
    fun _ _ he _ hv => ⟨endRotation_mem_realVectors hφ he hv,
      endRotation_mem_realVectors (exists_neg_half hφ) he hv⟩

/-- The maps of the change of sections by a half-turn. -/
theorem rotateChange_maps (φ : Fin d → ℝ) (hφ : ∀ k, ∃ n : ℤ, φ k = n * Real.pi) :
    (rotateChange φ hφ).out = rotateSection φ ∧ (rotateChange φ hφ).back = rotateSection (-φ) :=
  ⟨rfl, by rw [rotateSection, neg_neg]; rfl⟩

/-- Half-turns keep the decaying sections that are real on the edges. -/
theorem rotateSection_mem {φ : Fin d → ℝ} (hφ : ∀ k, ∃ n : ℤ, φ k = n * Real.pi)
    {u : ℝ × ℝ → Fin d → ℂ} (hu : u ∈ stripSections d) : rotateSection φ u ∈ stripSections d := by
  have := (rotateChange (-φ) (exists_neg_half hφ)).bijOn_back.mapsTo hu
  rwa [(rotateChange_maps _ _).2, neg_neg] at this

/-- A vector shifted by a half-turn stays generic. -/
theorem isGeneric_add (ha : IsGeneric a) {φ : Fin d → ℝ} (hφ : ∀ k, ∃ n : ℤ, φ k = n * Real.pi) :
    IsGeneric (a + φ) := fun k n h => by
  obtain ⟨m, hm⟩ := hφ k
  exact ha k (n - m) (by rw [Pi.add_apply, hm] at h; push_cast; linarith)

/-- The operator and the rotated one correspond under the change of sections. -/
theorem rotateChange_intertwines (ha : IsGeneric a) (hb : IsGeneric b) (hS : IsPotential a b S)
    (φ : Fin d → ℝ) (hφ : ∀ k, ∃ n : ℤ, φ k = n * Real.pi) :
    (rotateChange φ hφ).Intertwines (modelOperator S) (modelOperator (rotatePotential φ S)) :=
  ⟨((stripModel d).realises a b S ha hb hS).isLinearMap,
    fun u hu => ((stripModel d).realises a b S ha hb hS).mapsTo ⟨u, hu⟩, fun u hu => by
      rw [(rotateChange_maps φ hφ).1, (rotateChange_maps φ hφ).2]
      exact modelOperator_rotate S φ hu⟩

/-- A half-turn carries framings to framings. -/
theorem isModelFraming_rotate (ha : IsGeneric a) (hb : IsGeneric b) (hS : IsPotential a b S)
    {f : StripBorder d} (hf : IsModelFraming f S) {φ : Fin d → ℝ}
    (hφ : ∀ k, ∃ n : ℤ, φ k = n * Real.pi) :
    IsModelFraming (f.transport (rotateSection φ) (rotateSection (-φ))) (rotatePotential φ S) := by
  rw [← (rotateChange_maps φ hφ).1, ← (rotateChange_maps φ hφ).2]
  exact (rotateChange φ hφ).isFraming (rotateChange_intertwines ha hb hS φ hφ) hf

/-- **Half-turns pull orientations back.** -/
theorem isModelSign_pullback_rotate (ha : IsGeneric a) (hb : IsGeneric b) {φ : Fin d → ℝ}
    (hφ : ∀ k, ∃ n : ℤ, φ k = n * Real.pi)
    {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
    (h : IsModelSign (a + φ) (b + φ) sgn) :
    IsModelSign a b fun S f =>
      sgn (rotatePotential φ S) (f.transport (rotateSection φ) (rotateSection (-φ))) := by
  have := h.pullback (stripModel d) ha hb (rotateChange φ hφ) (rotatePotential φ)
    (fun S hS => isPotential_rotate hS φ) (fun S hS => isSupContinuous_rotate hS φ)
    fun S hS u hu => (rotateChange_intertwines ha hb hS φ hφ).eq u hu
  simpa only [(rotateChange_maps φ hφ).1, (rotateChange_maps φ hφ).2] using this

/-- Rotations of borders add. -/
theorem transport_rotate (φ ψ : Fin d → ℝ) (f : StripBorder d) :
    (f.transport (rotateSection φ) (rotateSection (-φ))).transport (rotateSection ψ)
        (rotateSection (-ψ)) =
      f.transport (rotateSection (φ + ψ)) (rotateSection (-(φ + ψ))) := by
  rw [transport_transport, neg_add]
  exact congrArg₂ f.transport (funext fun u => by rw [Function.comp_apply, rotateSection_add,
    add_comm]) (funext fun u => by rw [Function.comp_apply, rotateSection_add])

/-- Rotation and gluing of potentials commute. -/
theorem rotatePotential_glueField (φ : Fin d → ℝ)
    (S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (T : ℝ) :
    rotatePotential φ (glueField S S' T) =
      glueField (rotatePotential φ S) (rotatePotential φ S') T := by
  funext q
  simp only [rotatePotential, glueField]
  split_ifs <;> rfl

/-- Rotation and gluing of borders commute. -/
theorem gluedBorder_rotate (φ ψ : Fin d → ℝ) (f g : StripBorder d) (T : ℝ) :
    (gluedBorder f g T).transport (rotateSection φ) (rotateSection ψ) =
      gluedBorder (f.transport (rotateSection φ) (rotateSection ψ))
        (g.transport (rotateSection φ) (rotateSection ψ)) T := by
  rw [transport_gluedBorder, gluedBorder, transport_transport, transport_transport]
  rfl

end Links5
