/-
Tori with nearly equal moduli are nearly conformally equivalent.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Boundary.Deformation
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Boundary.Torus
import Canon.Lemmas.StableMappingClass.Moduli.Compact.PointMove

/-!
# The moduli of one-pointed tori

The real linear map of the plane fixing `1` and carrying `τ` to `τ'` descends to the tori and is
almost conformal for `τ'` near `τ`.  So the smooth one-pointed curves of genus one, each of which
is a torus with modulus in the upper half plane, form a path connected set.

## Main results

* `exists_homeomorph_of_isTorusMap`.
* `isPathConnected_smooth_one_one`.
-/

open Function Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]

/-- The real linear map of the plane fixing `1` and carrying `τ` to `τ'`. -/
def shearMap (τ τ' z : ℂ) : ℂ :=
  z + z.im • ((τ' - τ) / (τ.im : ℂ))

/-- The shear carries periods to periods. -/
theorem shearMap_sub {τ : ℂ} (hτ : τ.im ≠ 0) (τ' : ℂ) {z z' : ℂ} {m n : ℤ}
    (h : z' - z = m + n * τ) : shearMap τ τ' z' - shearMap τ τ' z = m + n * τ' := by
  have him : z'.im - z.im = n * τ.im := by simpa using congrArg Complex.im h
  have hτ' : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ
  simp only [shearMap, Complex.real_smul]
  have him' : (z'.im : ℂ) - z.im = n * τ.im := by exact_mod_cast him
  have hc : (τ' - τ) / (τ.im : ℂ) * τ.im = τ' - τ := div_mul_cancel₀ _ hτ'
  linear_combination h + ((τ' - τ) / (τ.im : ℂ)) * him' + (n : ℂ) * hc

omit [RiemannSurface X] [RiemannSurface Y] in
/-- The shear respects the identifications of two tori. -/
theorem apply_shearMap {τ τ' : ℂ} (hτ : τ.im ≠ 0) {p : ℂ → X} {p' : ℂ → Y} (hp : IsTorusMap τ p)
    (hp' : IsTorusMap τ' p') {z z' : ℂ} (h : p z = p z') :
    p' (shearMap τ τ' z) = p' (shearMap τ τ' z') := by
  obtain ⟨m, n, hmn⟩ := (hp.eq_iff z z').1 h
  exact (hp'.eq_iff _ _).2 ⟨m, n, shearMap_sub hτ τ' hmn⟩

/-- The inverse of the shear is the shear back. -/
theorem shearMap_shearMap {τ τ' : ℂ} (hτ : τ.im ≠ 0) (hτ' : τ'.im ≠ 0) (z : ℂ) :
    shearMap τ' τ (shearMap τ τ' z) = z := by
  have him : (shearMap τ τ' z).im = z.im * τ'.im / τ.im := by
    simp [shearMap, Complex.div_im, Complex.normSq_ofReal]
    field_simp
    ring
  have h1 : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ
  have h2 : (τ'.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ'
  rw [shearMap, him, shearMap, Complex.real_smul, Complex.real_smul]
  push_cast
  field_simp
  ring

/-- The shear is smooth and almost conformal. -/
theorem contDiff_shearMap {τ τ' : ℂ} {κ : ℝ} (hκ : ‖(τ' - τ) / (τ.im : ℂ)‖ ≤ κ) (h1 : κ < 1) :
    ContDiff ℝ 1 (shearMap τ τ') ∧ HasDilatationLE (shearMap τ τ') univ (κ / (1 - κ)) := by
  set L : ℂ →L[ℝ] ℂ := Complex.imCLM.smulRight ((τ' - τ) / (τ.im : ℂ))
  have hs : shearMap τ τ' = fun z => z + L z := rfl
  refine ⟨hs ▸ contDiff_id.add L.contDiff,
    hs ▸ hasDilatationLE_add L.differentiable (fun w => ?_) h1⟩
  rw [L.fderiv, ContinuousLinearMap.norm_smulRight_apply, Complex.imCLM_norm, one_mul]
  exact hκ

/-- A homeomorphism read near a point through local inverses of torus maps is smooth and almost
conformal there. -/
theorem contMDiffAt_of_eventuallyEq_torus {τ τ' : ℂ} {p : ℂ → X} {p' : ℂ → Y}
    (hp : IsTorusMap τ p) (hp' : IsTorusMap τ' p') {H : X → Y} {A : ℂ → ℂ} {ε : ℝ}
    (hA : ContDiff ℝ 1 A) (hAd : HasDilatationLE A univ ε) (hH : ∀ z, H (p z) = p' (A z)) (x : X) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 H x ∧ HasDilatationLE H {x} ε := by
  obtain ⟨z, rfl⟩ := hp.surjective x
  obtain ⟨P, hz, hP, hPd⟩ := hp.exists_localInverse z
  obtain ⟨P', hz', hP', hPd'⟩ := hp'.exists_localInverse (A z)
  have hmem : p z ∈ P.target := hP ▸ P.map_source hz
  have hsymm : P.symm (p z) = z := by rw [← hP, P.left_inv hz]
  have hev : H =ᶠ[𝓝 (p z)] p' ∘ A ∘ P.symm := by
    filter_upwards [P.open_target.mem_nhds hmem] with y hy
    conv_lhs => rw [← P.right_inv hy, hP, hH]
    rfl
  have hσ : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 P.symm (p z) :=
    (((contMDiffOn_real_of_mdifferentiableOn P.open_target hPd).of_le
      (by exact_mod_cast le_top)).contMDiffAt (P.open_target.mem_nhds hmem))
  have hp'r : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 p' :=
    contMDiff_real_of_mdifferentiable hp'.mdifferentiable
  have hAr : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 A := contMDiff_iff_contDiff.2 hA
  refine ⟨((hp'r _).comp _ ((hAr _).comp _ hσ)).congr_of_eventuallyEq hev, ?_⟩
  have dσ : ∀ y ∈ ({p z} : Set X), MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P.symm y := fun y hy =>
    (mem_singleton_iff.1 hy) ▸ hσ.mdifferentiableAt one_ne_zero
  have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) P.symm (p z) :=
    (hPd _ hmem).mdifferentiableAt (P.open_target.mem_nhds hmem)
  have d1 : HasDilatationLE P.symm {p z} 0 :=
    hasDilatationLE_of_leftInverse le_rfl (g := p) (fun y hy => mem_singleton_iff.1 hy ▸ hmd)
      (fun y _ => hp.mdifferentiable _) fun y hy => by
        rw [mem_singleton_iff.1 hy]
        filter_upwards [P.open_target.mem_nhds hmem] with w hw
        show p (P.symm w) = w
        rw [← hP, P.right_inv hw]
  have hmem' : p' (A z) ∈ P'.target := hP' ▸ P'.map_source hz'
  have d3 : HasDilatationLE p' {A z} 0 :=
    hasDilatationLE_of_leftInverse le_rfl (g := P'.symm) (fun y _ => hp'.mdifferentiable y)
      (fun y hy => mem_singleton_iff.1 hy ▸
        (hPd' _ hmem').mdifferentiableAt (P'.open_target.mem_nhds hmem')) fun y hy => by
        rw [mem_singleton_iff.1 hy]
        filter_upwards [P'.open_source.mem_nhds hz'] with w hw
        show P'.symm (p' w) = w
        rw [← hP', P'.left_inv hw]
  have d12 : HasDilatationLE (A ∘ P.symm) {p z} ε := by
    simpa using HasDilatationLE.comp (hAd.mono (subset_univ _) le_rfl) d1 dσ
      (fun y _ => (hAr _).mdifferentiableAt one_ne_zero) (by simp)
  have d123 : HasDilatationLE (p' ∘ A ∘ P.symm) {p z} ε := by
    have himg : (A ∘ P.symm) '' {p z} = {A z} := by simp [hsymm]
    simpa using HasDilatationLE.comp (δ := 0) (himg ▸ d3) d12
      (fun y hy => ((hAr _).mdifferentiableAt one_ne_zero).comp y (dσ y hy))
      (fun y _ => (hp'r _).mdifferentiableAt one_ne_zero) (by simp)
  intro y hy L hL
  obtain rfl := mem_singleton_iff.1 hy
  exact d123 _ rfl L (hL.trans hev.mfderiv_eq)

/-- **Tori with nearly equal moduli**: a homeomorphism induced by the shear. -/
theorem exists_homeomorph_of_isTorusMap {τ τ' : ℂ} (hτ : τ.im ≠ 0) (hτ' : τ'.im ≠ 0) {p : ℂ → X}
    {p' : ℂ → Y} (hp : IsTorusMap τ p) (hp' : IsTorusMap τ' p') {κ : ℝ}
    (hκ : ‖(τ' - τ) / (τ.im : ℂ)‖ ≤ κ) (h1 : κ < 1) :
    ∃ H : X ≃ₜ Y, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 H ∧ HasDilatationLE H univ (κ / (1 - κ)) ∧
      H (p 0) = p' 0 := by
  let F : X → Y := fun x => p' (shearMap τ τ' (surjInv hp.surjective x))
  let G : Y → X := fun y => p (shearMap τ' τ (surjInv hp'.surjective y))
  have hF : ∀ z, F (p z) = p' (shearMap τ τ' z) := fun z =>
    apply_shearMap hτ hp hp' (surjInv_eq hp.surjective _)
  have hG : ∀ z, G (p' z) = p (shearMap τ' τ z) := fun z =>
    apply_shearMap hτ' hp' hp (surjInv_eq hp'.surjective _)
  obtain ⟨hA, hAd⟩ := contDiff_shearMap hκ h1
  have hcG : Continuous (shearMap τ' τ) := by unfold shearMap; fun_prop
  let H : X ≃ₜ Y :=
    { toFun := F
      invFun := G
      left_inv := fun x => by
        obtain ⟨z, rfl⟩ := hp.surjective x
        rw [hF, hG, shearMap_shearMap hτ hτ']
      right_inv := fun y => by
        obtain ⟨z, rfl⟩ := hp'.surjective y
        rw [hG, hF, shearMap_shearMap hτ' hτ]
      continuous_toFun :=
        (hp.isLocalHomeomorph.isOpenMap.isQuotientMap hp.isLocalHomeomorph.continuous
          hp.surjective).continuous_iff.2 (by
            rw [show F ∘ p = p' ∘ shearMap τ τ' from funext hF]
            exact hp'.isLocalHomeomorph.continuous.comp hA.continuous)
      continuous_invFun :=
        (hp'.isLocalHomeomorph.isOpenMap.isQuotientMap hp'.isLocalHomeomorph.continuous
          hp'.surjective).continuous_iff.2 (by
            rw [show G ∘ p' = p ∘ shearMap τ' τ from funext hG]
            exact hp.isLocalHomeomorph.continuous.comp hcG) }
  have hloc := fun x => contMDiffAt_of_eventuallyEq_torus hp hp' hA hAd (H := H) hF x
  refine ⟨H, fun x => (hloc x).1, fun x _ => (hloc x).2 x rfl, ?_⟩
  show F (p 0) = p' 0
  rw [hF]
  simp [shearMap]

/-- A one-pointed curve of genus one is a torus with modulus `τ` and the mark at the origin. -/
def IsTorusCurve (C : StableNodalCurve 1 1) (τ : ℂ) : Prop :=
  C.nodes = 0 ∧ ∃ p : ℂ → C.carrier, p 0 = C.mark 0 ∧ IsTorusMap τ p

/-- **The smooth one-pointed curves of genus one form a path connected set.** -/
theorem isPathConnected_smooth_one_one :
    IsPathConnected {x : StableNodalCurve.Moduli 1 1 |
      ∃ C : StableNodalCurve 1 1, C.nodes = 0 ∧ StableNodalCurve.Moduli.mk C = x} := by
  refine isPathConnected_smooth_of_parameter (S := {z : ℂ | 0 < z.im}) (R := IsTorusCurve)
    ((convex_halfSpace_im_gt 0).isPathConnected ⟨Complex.I, by simp⟩) (fun _ _ h => h.1)
    (fun C hC => ?_) (fun τ hτ => ?_) fun C τ hτ hC ε hε => ?_
  · have := C.compactSpace
    have := connectedSpace_carrier_of_nodes_eq_zero C hC
    obtain ⟨τ, hτ, p, hp0, hp⟩ :=
      exists_isTorusMap_of_genus_eq_one (genus_carrier_of_nodes_eq_zero hC) (C.mark 0)
    exact ⟨τ, hτ, hC, p, hp0, hp⟩
  · obtain ⟨X, i₁, i₂, i₃, i₄, p, hp⟩ := exists_isTorusMap_torus (ne_of_gt hτ)
    have : ConnectedSpace X := hp.surjective.connectedSpace hp.mdifferentiable.continuous
    obtain ⟨C, e, hC, hm⟩ := exists_smooth_of_connected (n := 1) hp.genus_eq_one (by norm_num)
      (fun _ => p 0) (injective_of_subsingleton _)
    refine ⟨C, hC, e.toEquiv ∘ p, (hm 0).symm, ⟨e.mdifferentiable_toFun.comp hp.mdifferentiable,
      (biholHomeomorph e).isLocalHomeomorph.comp hp.isLocalHomeomorph,
      e.toEquiv.surjective.comp hp.surjective,
      fun z z' => e.toEquiv.injective.eq_iff.trans (hp.eq_iff z z')⟩⟩
  · obtain ⟨hC, p, hp0, hp⟩ := hC
    have hκ : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hε) one_half_pos
    have hlim : Tendsto (fun τ' : ℂ => ‖(τ' - τ) / (τ.im : ℂ)‖) (𝓝[{z | 0 < z.im}] τ) (𝓝 0) := by
      have : Continuous fun τ' : ℂ => ‖(τ' - τ) / (τ.im : ℂ)‖ := by fun_prop
      exact (this.tendsto' τ 0 (by simp)).mono_left nhdsWithin_le_nhds
    filter_upwards [hlim.eventually_le_const hκ, self_mem_nhdsWithin]
      with τ' hτ'κ hτ' D ⟨hD, p', hp'0, hp'⟩
    obtain ⟨H, hH, hHd, hH0⟩ := exists_homeomorph_of_isTorusMap (ne_of_gt hτ) (ne_of_gt hτ') hp hp'
      hτ'κ (lt_of_le_of_lt (min_le_right _ _) one_half_lt_one)
    refine isDeformationWithin_of_homeomorph hC hD H hH (hHd.mono subset_rfl ?_) (fun i => ?_) _
    · rw [div_le_iff₀ (by linarith [min_le_right (ε / 2) (1 / 2 : ℝ)])]
      nlinarith [min_le_left (ε / 2) (1 / 2 : ℝ), min_le_right (ε / 2) (1 / 2 : ℝ)]
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      rw [← hp0, ← hp'0, hH0]

end StableMappingClass.Moduli
