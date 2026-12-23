/-
Solutions of the linearised equations in a window with expansions.
-/
import Canon.Lemmas.StatementNotions.NahmPole.KernelRegularity.Pole
import Canon.Lemmas.StatementNotions.NahmPole.KernelRegularity.Polyhomogeneity
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.WindowExpansion

/-!
# Solutions of the linearised equations in a window

In a window whose fields have expansions to every order the linearised equations read on blocks
are `∂_y U + ∑ a_j ∂_j U + b U = 0`, where `y b` is the pole plus a term with expansions that is
conormal of positive order.  So a solution of finite weighted norm is conormal and has expansions
to every order.

## Main definitions

* `KapustinWitten.StatementNotions.windowZero`: the zero order term.

## Main results

* `KapustinWitten.StatementNotions.IsPoleWindow.hasFullExpansion_kernel`: the expansions.
-/

open Set MeasureTheory Filter Topology NahmPole Polynomial
open scoped ContDiff Matrix RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace KapustinWitten.StatementNotions

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {G : Submonoid 𝔸} {t : Fin 3 → 𝔸} {inc : V →ₗ[ℝ] 𝔸} {proj : 𝔸 →ₗ[ℝ] V}
  {cl : Fin 3 → V →ₗ[ℝ] V} {ε : ℝ} {Ω : Set Coord} {e : Coord → Matrix (Fin 4) (Fin 4) ℝ}
  {A Φ : Coord → Fin 4 → 𝔸}

/-- The term of the linearised equations linear in the blocks of the fields less the pole. -/
def remainderBlock (inc : V →ₗ[ℝ] 𝔸) (proj : 𝔸 →ₗ[ℝ] V) :
    Blocks V →L[ℝ] Blocks V →L[ℝ] Blocks V :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (Blocks V →ₗ[ℝ] Blocks V) ≃ₗ[ℝ] _).toLinearMap ∘ₗ
      (remainderMap inc proj ∘ₗ LinearMap.inr ℝ (Fin 4 → ℝ) _ ∘ₗ unblock inc))

/-- The zero order term of the linearised equations in a window, on blocks. -/
def windowZero (Ω : Set Coord) (e : Coord → Matrix (Fin 4) (Fin 4) ℝ) (inc : V →ₗ[ℝ] 𝔸)
    (proj : 𝔸 →ₗ[ℝ] V) (t : Fin 3 → 𝔸) (cl : Fin 3 → V →ₗ[ℝ] V)
    (A Φ : Coord → Fin 4 → 𝔸) (z : Coord) : Blocks V →L[ℝ] Blocks V :=
  (z 3)⁻¹ • poleMap cl + windowLinear Ω e inc proj z +
    remainderBlock inc proj (windowBlocks t e proj A Φ z)

omit [FiniteDimensional ℝ 𝔸] in
/-- The forms of moving blocks in the coframe as jets. -/
theorem IsPoleWindow.jet_fieldMap (h : IsPoleWindow G t ε Ω e A Φ) {z : Coord} (hz : z ∈ Ω)
    {W : Coord → Blocks V} (hW : DifferentiableAt ℝ W z)
    {η ζ : Coord → Fin 4 → 𝔸}
    (hev : ∀ᶠ w in 𝓝 z, fieldMap (e w)ᵀ LinearMap.id inc (W w) = (η w, ζ w)) :
    (jet η z, jet ζ z) = valueJet (fieldMap (e z)ᵀ LinearMap.id inc (W z)) +
      derivJet fun μ => fieldMap (e z)ᵀ LinearMap.id inc (fderiv ℝ W z (Pi.single μ 1)) +
        fieldMap (coframeRate e μ z) LinearMap.id inc (W z) := by
  have hP : ∀ π : ((Fin 4 → 𝔸) × (Fin 4 → 𝔸)) →L[ℝ] Fin 4 → 𝔸, ∀ a,
      HasFDerivAt (fun w => π (unblock inc (W w)) a)
        (((ContinuousLinearMap.proj a).comp
          (π.comp (LinearMap.toContinuousLinearMap (unblock inc)))).comp (fderiv ℝ W z)) z :=
    fun π a => ((ContinuousLinearMap.proj a).comp
      (π.comp (LinearMap.toContinuousLinearMap (unblock inc)))).hasFDerivAt.comp z hW.hasFDerivAt
  have hev' : ∀ ν, ((fun w => η w ν) =ᶠ[𝓝 z] fun w => pullOne (e w)ᵀ (unblock inc (W w)).1 ν) ∧
      ((fun w => ζ w ν) =ᶠ[𝓝 z] fun w => pullOne (e w)ᵀ (unblock inc (W w)).2 ν) := fun ν => by
    constructor <;> filter_upwards [hev] with w hw
    · exact (congrFun (congrArg Prod.fst hw) ν).symm
    · exact (congrFun (congrArg Prod.snd hw) ν).symm
  have hval := hev.self_of_nhds
  refine Prod.ext (Prod.ext ?_ (funext₂ fun μ ν => ?_)) (Prod.ext ?_ (funext₂ fun μ ν => ?_))
  · simp [valueJet, derivJet, hval, jet]
  · simp only [jet, (hev' ν).1.fderiv_eq,
      h.fderiv_pullOne hz (f := fun w => (unblock inc (W w)).1)
        (fun a => (hP (ContinuousLinearMap.fst ℝ _ _) a).differentiableAt) μ ν]
    have hf : ∀ a, fderiv ℝ (fun w => (unblock inc (W w)).1 a) z (Pi.single μ 1) =
        (unblock inc (fderiv ℝ W z (Pi.single μ 1))).1 a := fun a =>
      congrArg (fun L : Coord →L[ℝ] 𝔸 => L (Pi.single μ 1))
        (hP (ContinuousLinearMap.fst ℝ _ _) a).fderiv
    simp only [hf]
    simp [valueJet, derivJet, fieldMap, formChange_id]
  · simp [valueJet, derivJet, hval, jet]
  · simp only [jet, (hev' ν).2.fderiv_eq,
      h.fderiv_pullOne hz (f := fun w => (unblock inc (W w)).2)
        (fun a => (hP (ContinuousLinearMap.snd ℝ _ _) a).differentiableAt) μ ν]
    have hf : ∀ a, fderiv ℝ (fun w => (unblock inc (W w)).2 a) z (Pi.single μ 1) =
        (unblock inc (fderiv ℝ W z (Pi.single μ 1))).2 a := fun a =>
      congrArg (fun L : Coord →L[ℝ] 𝔸 => L (Pi.single μ 1))
        (hP (ContinuousLinearMap.snd ℝ _ _) a).fderiv
    simp only [hf]
    simp [valueJet, derivJet, fieldMap, formChange_id]

omit [FiniteDimensional ℝ 𝔸] in
/-- **The linearised equations on blocks.**  Blocks whose pair of one-forms solves the linearised
equations solve the system. -/
theorem IsPoleWindow.systemOp_windowZero (h : IsPoleWindow G t ε Ω e A Φ)
    (hm : IsPoleModel G t inc proj cl) {z : Coord} (hz : z ∈ Ω ∩ upperPart)
    {W : Coord → Blocks V} (hW : DifferentiableAt ℝ W z) {η ζ : Coord → Fin 4 → 𝔸}
    (hev : ∀ᶠ w in 𝓝 z, fieldMap (e w)ᵀ LinearMap.id inc (W w) = (η w, ζ w))
    (hlin : jetLinearization ((e z)ᵀ * e z) (divCoeff (fun w => (e w)ᵀ * e w) Ω z) (A z) (Φ z)
      (jet η z, jet ζ z) = 0) :
    systemOp (frameSymbol e) (windowZero Ω e inc proj t cl A Φ) W z = 0 := by
  set r := (z 3)⁻¹ with hr
  set g := (e z)ᵀ * e z
  set c := divCoeff (fun w => (e w)ᵀ * e w) Ω z
  set dM : Fin 4 → (Blocks V →ₗ[ℝ] (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) :=
    fun μ => fieldMap (coframeRate e μ z) LinearMap.id inc with hdMdef
  have hu : IsUnit (e z).det := isUnit_iff_ne_zero.2 (h.det_pos z hz.1).ne'
  have hJK : (e z)ᵀ * ((e z)⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hu, Matrix.transpose_one]
  have hJ : 0 < ((e z)ᵀ).det := by rw [Matrix.det_transpose]; exact h.det_pos z hz.1
  have hg : g = (e z)ᵀ * (e z)ᵀᵀ := by rw [Matrix.transpose_transpose]
  have hσ : (LinearMap.id : 𝔸 →ₗ[ℝ] 𝔸) ∘ₗ LinearMap.id = LinearMap.id := LinearMap.comp_id _
  have hmem := h.sub_poleForm_mem hm hz
  have key := linearization_fieldMap (σ := LinearMap.id) (σ' := LinearMap.id) hJ hg hJK
    (fun _ _ => rfl) hσ hm.proj_inc (fun _ hX => hX) (fun _ hX => hX) hm.commutator c
    (A := A z) (φ := Φ z) (fun μ => (hmem μ).1) (fun μ => (hmem μ).2.1)
    (dM := dM) (fun μ x ν => fieldMap_mem (fun _ hX => hX) x ν) (W z)
    (fun μ => fderiv ℝ W z (Pi.single μ 1))
  rw [← h.jet_fieldMap hz.1 hW hev, hlin] at key
  have hzero := congrArg (valueInv ((e z)⁻¹)ᵀ LinearMap.id proj) key.symm
  rw [valueInv_valueMap (mul_eq_one_comm.1 hJK) hσ hm.proj_inc, map_zero,
    zeroOrder_eq hJ hg hJK (fun _ _ => rfl) hσ hσ hm.proj_inc hm.inc_cl r] at hzero
  have hpole : pullOne ((e z)⁻¹)ᵀ (poleForm t e z) = r • ![t 0, t 1, t 2, 0] := by
    have e1 : poleForm t e z = r • pullOne (e z)ᵀ ![t 0, t 1, t 2, 0] := by
      funext μ
      simp [poleForm, pullOne, hr, Fin.sum_univ_four, Fin.sum_univ_three]
    rw [e1, ← formChange_id, map_smul, formChange_id, pullOne_pullOne, mul_eq_one_comm.1 hJK,
      pullOne_one]
  have hcoef : ((fun l => ∑ ν, c ν * (e z)ᵀ ν l,
      formChange ((e z)⁻¹)ᵀ LinearMap.id (A z),
      formChange ((e z)⁻¹)ᵀ LinearMap.id (Φ z) - r • ![t 0, t 1, t 2, 0]) :
        (Fin 4 → ℝ) × (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) =
      (windowCoeff Ω e z, 0, 0) + (0, unblock inc (windowBlocks t e proj A Φ z)) := by
    rw [h.unblock_windowBlocks hm hz,
      show (fun μ => Φ z μ - poleForm t e z μ) = Φ z - poleForm t e z from rfl, ← formChange_id,
      ← formChange_id, map_sub, formChange_id ((e z)⁻¹)ᵀ (poleForm t e z), hpole]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext l
      simp [windowCoeff, c]
    · simp
    · simp
  rw [hcoef, map_add, LinearMap.add_apply] at hzero
  simp only [systemOp, frameSymbol, windowZero]
  simp only [Matrix.transpose_transpose] at hzero
  rw [← hzero]
  refine congrArg _ ?_
  show r • poleMap cl (W z) + (remainderMap inc proj (windowCoeff Ω e z, 0, 0) (W z) +
      valueInv ((e z)⁻¹)ᵀ LinearMap.id proj
        (jetLinearization g 0 0 0 (derivJet fun μ => dM μ (W z)))) +
      remainderMap inc proj (0, unblock inc (windowBlocks t e proj A Φ z)) (W z) = _
  abel

/-- The zero order term is smooth where `y > 0`. -/
theorem IsPoleWindow.contDiffOn_windowZero (h : IsPoleWindow G t ε Ω e A Φ) :
    ContDiffOn ℝ ∞ (windowZero Ω e inc proj t cl A Φ) (Ω ∩ upperPart) := by
  have h1 : ContDiffOn ℝ ∞ (fun z : Coord => (z 3)⁻¹) (Ω ∩ upperPart) :=
    (contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn.inv fun z hz => (show 0 < z 3 from hz.2).ne'
  exact ((h1.smul (contDiffOn_const (c := poleMap cl))).add
    ((h.contDiffOn_windowLinear (inc := inc) (proj := proj)).mono inter_subset_left)).add
    ((remainderBlock inc proj).contDiff.comp_contDiffOn
      (h.contDiffOn_windowBlocks (proj := proj)))

/-- On compact parts the zero order term is `y⁻¹` times the pole up to `O(1 + y^{ε-1})`. -/
theorem IsPoleWindow.exists_windowZero_bound (h : IsPoleWindow G t ε Ω e A Φ) {K : Set Coord}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ, ∀ z ∈ K ∩ upperPart,
      ‖windowZero Ω e inc proj t cl A Φ z - (z 3)⁻¹ • poleMap cl‖ ≤
        C * (1 + z 3 ^ (ε - 1)) := by
  obtain ⟨C₀, hC₀⟩ := h.bound K hK hKΩ
  obtain ⟨C₁, hC₁⟩ :=
    hK.exists_bound_of_continuousOn
      ((h.contDiffOn_windowLinear (inc := inc) (proj := proj)).continuousOn.mono hKΩ)
  have hN : ContDiffOn ℝ ∞ (fun z => LinearMap.toContinuousLinearMap
      (fieldInv ((e z)⁻¹)ᵀ LinearMap.id proj)) Ω :=
    contDiffOn_clm_apply.2 fun p =>
      (LinearMap.toContinuousLinearMap (reblock proj)).contDiff.comp_contDiffOn
        (contDiffOn_pairChange
          (fun a b => contDiffOn_inv_apply h.coframe (fun z hz => (h.det_pos z hz).ne') b a) p)
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn (hN.continuousOn.mono hKΩ)
  refine ⟨|C₁| + ‖remainderBlock inc proj‖ * (|C₂| * |C₀|), fun z hz => ?_⟩
  set y := z 3 ^ (ε - 1)
  have hy : 0 ≤ y := Real.rpow_nonneg (le_of_lt hz.2) _
  have hp : ‖((A z, fun μ => Φ z μ - poleForm t e z μ) : (Fin 4 → 𝔸) × (Fin 4 → 𝔸))‖ ≤
      |C₀| * y := by
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩ <;>
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ => ?_
    · exact ((hC₀ z hz μ).1).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hy)
    · exact ((hC₀ z hz μ).2).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hy)
  have hU : ‖windowBlocks t e proj A Φ z‖ ≤ |C₂| * (|C₀| * y) :=
    ((LinearMap.toContinuousLinearMap
      (fieldInv ((e z)⁻¹)ᵀ LinearMap.id proj)).le_opNorm _).trans
      (mul_le_mul ((hC₂ z hz.1).trans (le_abs_self _)) hp (norm_nonneg _) (abs_nonneg _))
  have h2 : ‖remainderBlock inc proj (windowBlocks t e proj A Φ z)‖ ≤
      ‖remainderBlock inc proj‖ * (|C₂| * (|C₀| * y)) :=
    ((remainderBlock inc proj).le_opNorm _).trans (mul_le_mul_of_nonneg_left hU (norm_nonneg _))
  rw [windowZero, add_assoc, add_sub_cancel_left]
  refine (norm_add_le _ _).trans ((add_le_add ((hC₁ z hz.1).trans (le_abs_self _)) h2).trans ?_)
  nlinarith [abs_nonneg C₁, mul_nonneg (abs_nonneg C₁) hy,
    mul_nonneg (norm_nonneg (remainderBlock (V := V) inc proj))
      (mul_nonneg (abs_nonneg C₂) (abs_nonneg C₀))]

omit [FiniteDimensional ℝ 𝔸] in
/-- **Solutions of finite weighted norm of the system of a window are conormal.** -/
theorem IsPoleWindow.isConormal_of_systemOp_windowZero (h : IsPoleWindow G t ε Ω e A Φ)
    (hm : IsPoleModel G t inc proj cl) {lam η : ℝ} (hlam : lam ∈ Ioo (-(1 / 2) : ℝ) (3 / 2))
    (hη : η ∈ Ioc (0 : ℝ) 1)
    (hK : IsConormal η Ω fun z => z 3 • windowZero Ω e inc proj t cl A Φ z - poleMap cl)
    {U : Coord → Blocks V} (hU : ∀ z ∈ Ω ∩ upperPart, ContDiffAt ℝ ∞ U z)
    (hsol : ∀ z ∈ Ω ∩ upperPart,
      systemOp (frameSymbol e) (windowZero Ω e inc proj t cl A Φ) U z = 0)
    (hint : ∀ K, IsCompact K → K ⊆ Ω →
      IntegrableOn (fun z => z 3 ^ (-(2 * lam)) * ‖U z‖ ^ 2) (K ∩ upperPart)) :
    IsConormal (lam - 3 / 2) Ω U := IsConormal.of_forall_exists fun z₀ hz₀ => by
  obtain ⟨B, hB, hzB, hBΩ⟩ :=
    exists_compact_between isCompact_singleton h.isOpen (singleton_subset_iff.2 hz₀)
  have hinv : ∀ a b, ContDiffOn ℝ ∞ (fun z => (e z)⁻¹ a b) Ω := fun a b =>
    contDiffOn_inv_apply h.coframe (fun z hz => (h.det_pos z hz).ne') a b
  obtain ⟨θ, hθ, -, hθΩ, -, N, -, hBN, hθ1⟩ := DiracSystem.exists_cutoff hB h.isOpen hBΩ
  have hθB : ∀ z ∈ B, θ z = 1 := fun z hz => hθ1 z (hBN hz)
  set Fm : Coord → Matrix (Fin 4) (Fin 4) ℝ := fun z => θ z • (e z)⁻¹ with hFm
  have hFs : ∀ a b, ContDiff ℝ ∞ fun z => Fm z a b := fun a b => by
    simpa [hFm] using DiracSystem.contDiff_smul_of_contDiffOn h.isOpen hθ hθΩ (hinv a b)
  have hF3 : ∀ z (j : Fin 3), Fm z j.castSucc 3 = 0 := fun z j => by
    by_cases hz : z ∈ Ω
    · simp [hFm, (h.inverse_coframe hz).2 j]
    · simp [hFm, image_eq_zero_of_notMem_tsupport fun hs => hz (hθΩ hs)]
  obtain ⟨c₀, hc₀, hpos⟩ := exists_form_bound (V := Blocks V) hB
    (F := fun z => ((e z)⁻¹).submatrix Fin.castSucc Fin.castSucc)
    (continuousOn_pi.2 fun a => continuousOn_pi.2 fun b =>
      (hinv a.castSucc b.castSucc).continuousOn.mono hBΩ)
    fun z hz => by
      refine (Matrix.isUnit_det_of_right_inverse
        (B := (e z).submatrix Fin.castSucc Fin.castSucc) ?_).ne_zero
      ext a b
      have := congrFun (congrFun (Matrix.nonsing_inv_mul (e z)
        (isUnit_iff_ne_zero.2 (h.det_pos z (hBΩ hz)).ne')) a.castSucc) b.castSucc
      simpa [Matrix.mul_apply, Fin.sum_univ_castSucc (n := 3),
        show (Fin.last 3 : Fin 4) = 3 from rfl, (h.inverse_coframe (hBΩ hz)).2 a,
        Matrix.one_apply] using this
  refine ⟨interior B, isOpen_interior, hzB rfl, isConormal_of_systemOp_eq_zero isOpen_interior
    (poleData_blocks (by simp) (fun j => by
      have hj : (3 : Fin 4) ≠ j.castSucc := (Fin.castSucc_lt_last j).ne'
      simp [Pi.single_eq_of_ne hj])
      hm.skew hm.isTriple hm.casimir_le (fun j a => (hFs _ a).of_le (by simp)) hF3)
    (fun j => contDiffOn_univ.1 (contDiffOn_symbolMap (contDiff_pi.2 (hFs _)).contDiffOn))
    hc₀ (fun z hz p => ?_) hlam hη (a' := frameSymbol e) (fun z hz => ⟨?_, fun j => ?_⟩)
    (hK.mono_set (interior_subset.trans hBΩ))
    (fun z hz => hU z ⟨hBΩ (interior_subset hz.1), hz.2⟩)
    (fun z hz => hsol z ⟨hBΩ (interior_subset hz.1), hz.2⟩)
    fun K hK' hKB => hint K hK' (hKB.trans (interior_subset.trans hBΩ))⟩
  · refine (hpos z (interior_subset hz) p).trans_eq
      (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_)
    congr 1
    simp [hFm, hθB z (interior_subset hz), dotProduct, Fin.sum_univ_castSucc (n := 3),
      show (Fin.last 3 : Fin 4) = 3 from rfl,
      (h.inverse_coframe (hBΩ (interior_subset hz))).2]
  · rw [frameSymbol, (h.inverse_coframe (hBΩ (interior_subset hz.1))).1]
    exact symbolMap_normal
  · simp [frameSymbol, hFm, hθB z (interior_subset hz.1)]

/-- **Solutions of the linearised equations in a window with expansions.**  If the fields of a
window have expansions to every order, blocks in `y^λ L²` on compact sets, `-1/2 < λ < 3/2`, that
solve the linearised equations have expansions to every order. -/
theorem IsPoleWindow.hasFullExpansion_kernel (h : IsPoleWindow G t ε Ω e A Φ)
    (hm : IsPoleModel G t inc proj cl) (hA : HasFullExpansion Ω A) (hΦ : HasFullExpansion Ω Φ)
    {lam : ℝ} (hlam : lam ∈ Ioo (-(1 / 2) : ℝ) (3 / 2)) {U : Coord → Blocks V}
    (hU : ContDiffOn ℝ ∞ U (Ω ∩ upperPart))
    (hsol : ∀ z ∈ Ω ∩ upperPart,
      systemOp (frameSymbol e) (windowZero Ω e inc proj t cl A Φ) U z = 0)
    (hint : ∀ K, IsCompact K → K ⊆ Ω →
      IntegrableOn (fun z => z 3 ^ (-(2 * lam)) * ‖U z‖ ^ 2) (K ∩ upperPart)) :
    HasFullExpansion Ω U := by
  have hΩ := h.isOpen
  have hO := hΩ.inter isOpen_upperPart
  have hUat : ∀ z ∈ Ω ∩ upperPart, ContDiffAt ℝ ∞ U z := fun z hz => hU.contDiffAt (hO.mem_nhds hz)
  have hN : ContDiffOn ℝ ∞ (fun z => LinearMap.toContinuousLinearMap
      (fieldInv ((e z)⁻¹)ᵀ LinearMap.id proj)) Ω :=
    contDiffOn_clm_apply.2 fun q =>
      (LinearMap.toContinuousLinearMap (reblock proj)).contDiff.comp_contDiffOn
        (contDiffOn_pairChange
          (fun a b => contDiffOn_inv_apply h.coframe (fun z hz => (h.det_pos z hz).ne') b a) q)
  -- the error of the pole
  set b := windowZero Ω e inc proj t cl A Φ
  have hpole : HasFullExpansion Ω fun z => poleForm t e z :=
    (HasFullExpansion.bilinear hΩ (ContinuousLinearMap.lsmul ℝ ℝ)
      (hasFullExpansion_inv_height Ω) (hasFullExpansion_of_contDiffOn hΩ
        (f := fun z μ => ∑ a : Fin 3, e z a.castSucc μ • t a)
        ((contDiffOn_pi.2 fun μ => ContDiffOn.sum fun a _ =>
          (h.coframe _ μ).smul contDiffOn_const).mono inter_subset_left))).congr
      fun z _ => rfl
  have hpair : HasFullExpansion Ω fun z => (A z, fun μ => Φ z μ - poleForm t e z μ) :=
    ((hA.clm (ContinuousLinearMap.inl ℝ (Fin 4 → 𝔸) (Fin 4 → 𝔸))).add
      ((hΦ.add (hpole.clm (-ContinuousLinearMap.id ℝ _))).clm
        (ContinuousLinearMap.inr ℝ (Fin 4 → 𝔸) (Fin 4 → 𝔸)))).congr fun z _ => by
      simp [sub_eq_add_neg]
      rfl
  have hblocks : HasFullExpansion Ω (windowBlocks t e proj A Φ) :=
    ((hasFullExpansion_of_contDiffOn hΩ (hN.mono inter_subset_left)).bilinear hΩ
      (ContinuousLinearMap.id ℝ _) hpair).congr fun z _ => rfl
  have hy : HasFullExpansion Ω fun z : Coord => z 3 :=
    hasFullExpansion_of_contDiffOn hΩ (contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn
  set E : Coord → Blocks V →L[ℝ] Blocks V := fun z => z 3 • b z - poleMap cl with hEdef
  have hEeq : ∀ z ∈ Ω ∩ upperPart, E z = z 3 • (windowLinear Ω e inc proj z +
      remainderBlock inc proj (windowBlocks t e proj A Φ z)) := fun z hz => by
    simp only [hEdef, b, windowZero, smul_add, smul_smul,
      mul_inv_cancel₀ (show 0 < z 3 from hz.2).ne', one_smul]
    abel
  have hE : HasFullExpansion Ω E :=
    (HasFullExpansion.bilinear hΩ (ContinuousLinearMap.lsmul ℝ ℝ) hy
      ((hasFullExpansion_of_contDiffOn hΩ
        ((h.contDiffOn_windowLinear (inc := inc) (proj := proj)).mono inter_subset_left)).add
        (hblocks.clm (remainderBlock inc proj)))).congr fun z hz =>
          ((hEeq z ⟨hz.1.1, hz.2⟩).trans rfl).symm
  have hbs : ∀ z ∈ Ω ∩ upperPart, ContDiffAt ℝ ∞ b z := fun z hz =>
    (h.contDiffOn_windowZero (inc := inc) (proj := proj) (cl := cl)).contDiffAt (hO.mem_nhds hz)
  have hyb : ∀ z ∈ Ω ∩ upperPart, ContDiffAt ℝ ∞ (fun w => w 3 • b w) z := fun z hz =>
    (contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffAt.smul (hbs z hz)
  obtain ⟨τ, hτ⟩ := (hE.add (hasFullExpansion_of_contDiffOn hΩ
    (contDiffOn_const (c := poleMap cl)))).exists_isConormalNear hΩ
  have hτ' : IsConormal τ Ω fun z => z 3 • b z :=
    (hτ.congr fun z _ => sub_add_cancel _ _).isConormal hΩ hyb
  have hδ : IsConormal (min ε 1 / 2) Ω E := IsConormal.of_forall_exists fun z₀ hz₀ => by
    obtain ⟨K, hK, hzK, hKΩ⟩ :=
      exists_compact_between isCompact_singleton hΩ (singleton_subset_iff.2 hz₀)
    obtain ⟨C, hC⟩ := h.exists_windowZero_bound (inc := inc) (proj := proj) (cl := cl) hK hKΩ
    exact ⟨interior K, isOpen_interior, hzK rfl,
      isConormal_height_smul_sub isOpen_interior h.exponent
        (hτ'.mono_set (interior_subset.trans hKΩ))
        fun z hz => hC z ⟨interior_subset hz.1, hz.2⟩⟩
  have hη : min ε 1 / 2 ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos (lt_min h.exponent one_pos) two_pos, by linarith [min_le_right ε 1]⟩
  have hUc := h.isConormal_of_systemOp_windowZero hm hlam hη hδ hUat hsol hint
  -- the expansions
  obtain ⟨S, hS, hSA⟩ := exists_nodal_eq_zero (poleMap_symm hm.skew)
  set Pμ : Fin 4 → Coord → Blocks V →L[ℝ] Blocks V := fun μ z =>
    if μ = 3 then 0 else -z 3 • frameSymbol e μ z
  have hPs : ∀ μ, ContDiffOn ℝ ∞ (Pμ μ) (Ω ∩ closedUpperPart) := fun μ => by
    by_cases hμ : μ = 3
    · simp only [Pμ, if_pos hμ]
      exact contDiffOn_const
    · simp only [Pμ, if_neg hμ]
      exact (contDiff_apply ℝ ℝ (3 : Fin 4)).neg.contDiffOn.smul
        ((h.contDiffOn_frameSymbol μ).mono inter_subset_left)
  have hP0 : ∀ μ, ∀ z ∈ Ω, z 3 = 0 → Pμ μ z = 0 := fun μ z _ h0 => by simp [Pμ, h0]
  refine hasFullExpansion_of_residue hΩ hη.1 hS (N := fun _ => poleMap cl) contDiffOn_const
    (fun _ _ => hSA) (IsConormalNear.of_isConormal hUc) hUat (E := fun z => -E z)
    (P := Pμ) ((hE.clm (-ContinuousLinearMap.id ℝ _)).congr fun z _ => rfl)
    ((hδ.clm hΩ (-ContinuousLinearMap.id ℝ _)).congr hΩ (fun z _ => rfl) |>
      IsConormalNear.of_isConormal)
    (fun μ => hasFullExpansion_of_contDiffOn hΩ (hPs μ))
    (fun μ => (IsConormalNear.of_isConormal
      (isConormal_one_of_contDiffOn hΩ (hPs μ) (hP0 μ))).mono hη.2) fun z hz => ?_
  have hzΩ : z ∈ Ω ∩ upperPart := ⟨hz.1.1, hz.2⟩
  have he : z 3 • systemOp (frameSymbol e) b U z = 0 := by rw [hsol z hzΩ, smul_zero]
  have hnormal : frameSymbol e 3 z = ContinuousLinearMap.id ℝ (Blocks V) := by
    rw [frameSymbol, (h.inverse_coframe hzΩ.1).1]
    exact symbolMap_normal
  simp only [systemOp, Fin.sum_univ_castSucc (n := 3), show (Fin.last 3 : Fin 4) = 3 from rfl,
    hnormal, ContinuousLinearMap.id_apply, smul_add, Finset.smul_sum] at he
  simp only [Fin.sum_univ_castSucc (n := 3), show (Fin.last 3 : Fin 4) = 3 from rfl, Pμ, if_pos,
    show ∀ j : Fin 3, (j.castSucc : Fin 4) ≠ 3 from fun j => (Fin.castSucc_lt_last j).ne,
    if_false, conormalDeriv, one_smul, zero_apply, add_zero, neg_smul, neg_apply, smul_apply,
    Finset.sum_neg_distrib, hEdef, sub_apply, neg_sub]
  linear_combination (norm := module) he

end KapustinWitten.StatementNotions

end
