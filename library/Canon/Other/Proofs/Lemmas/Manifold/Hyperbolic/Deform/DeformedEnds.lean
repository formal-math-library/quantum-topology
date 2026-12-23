import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CoreCoverExists
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.EndTube

/-!
# Cusps and surgery ends of deformed structures

A structure developed by the model high in a cusp has a cusp there when it is not bent, and
otherwise the end of a generalised surgery whose complex lengths are the parameters of the model,
about the line that the model spirals around.

## Main results

* `Canon.DeformedEnd.IsDeformationFamily.hasCuspEnd`
* `Canon.DeformedEnd.IsDeformationFamily.hasSurgeryEnd`
* `Canon.DeformedEnd.IsDeformationFamily.hasSurgeryCoefficient`
-/

noncomputable section

open Set Topology
open scoped MatrixGroups

namespace Canon.DeformedEnd

open UpperHalfSpace3 LatticeCusp

/-- The inverse developing map of the bent cusp turns lengths into translations. -/
theorem endLift_add {c : ℂ} (hc : c ≠ 0) (r : ℝ) (w n : ℂ) :
    endLift c (r, w + c * n) = translationMatrix n • endLift c (r, w) := by
  ext1
  · rw [translationMatrix_smul_base]
    simp only [endLift]
    field_simp
    ring
  · rw [translationMatrix_smul_height]
    rfl

/-- Off the line the inverse developing map of the bent cusp is injective. -/
theorem endLift_injOn {c : ℂ} (hc : c ≠ 0) : InjOn (endLift c) (Ioi 0 ×ˢ univ) := by
  rintro ⟨r, w⟩ ⟨hr, -⟩ ⟨r', w'⟩ ⟨hr', -⟩ he
  have hh := congrArg (·.height) he
  have hb := congrArg (·.base) he
  simp only [endLift, Real.exp_eq_exp, neg_inj, add_right_inj] at hh
  obtain rfl : r = r' := Real.sinh_injective (Real.log_injOn_pos
    (Real.sinh_pos_iff.2 hr) (Real.sinh_pos_iff.2 hr') hh)
  simp only [endLift, div_left_inj' hc, add_left_inj] at hb
  rw [hb]

/-- The inverse developing map reaches every point above the height that its radius allows. -/
theorem exists_endLift_eq {c : ℂ} (hc : c ≠ 0) {R : ℝ} (hR : 0 < R) {p : UpperHalfSpace3}
    (hp : 1 / (‖c‖ * Real.sinh R) < p.height) :
    ∃ x ∈ Ioo 0 R ×ˢ (univ : Set ℂ), endLift c x = p := by
  have hn : 0 < ‖c‖ := norm_pos_iff.2 hc
  have hp0 := p.height_pos
  have hsR : 0 < Real.sinh R := Real.sinh_pos_iff.2 hR
  set r := Real.arsinh (1 / (‖c‖ * p.height))
  have hs : Real.sinh r = 1 / (‖c‖ * p.height) := Real.sinh_arsinh _
  refine ⟨(r, c * p.base - Complex.log c - Real.log (Real.tanh r)),
    ⟨⟨Real.arsinh_pos_iff.2 (by positivity), ?_⟩, mem_univ _⟩, ?_⟩
  · rw [← Real.sinh_lt_sinh, hs, div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hp
    linarith [mul_comm (Real.sinh R) (‖c‖ * p.height), mul_comm p.height (‖c‖ * Real.sinh R),
      mul_assoc ‖c‖ (Real.sinh R) p.height, mul_assoc ‖c‖ p.height (Real.sinh R)]
  · ext1
    · simp only [endLift]
      field_simp
      ring
    · simp only [endLift, hs, Real.exp_neg, Real.exp_add, Real.exp_log hn,
        Real.exp_log (show 0 < 1 / (‖c‖ * p.height) by positivity)]
      field_simp

/-- Near the line the inverse developing map stays above the height that its radius allows. -/
theorem lt_height_endLift {c : ℂ} (hc : c ≠ 0) {r R : ℝ} (hr : r ∈ Ioo 0 R) (w : ℂ) :
    1 / (‖c‖ * Real.sinh R) < (endLift c (r, w)).height := by
  have hn : 0 < ‖c‖ := norm_pos_iff.2 hc
  have hs : 0 < Real.sinh r := Real.sinh_pos_iff.2 hr.1
  simp only [endLift, Real.exp_neg, Real.exp_add, Real.exp_log hn, Real.exp_log hs]
  rw [one_div]
  gcongr
  exact Real.sinh_lt_sinh.2 hr.2

variable {ι : Type*} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {g : ι → SL(2, ℂ)} {h : ι → ℝ} {m l : ι → Γ} {τ : ι → ℂ} {H : ι → ℝ} {U : Set (ι → ℂ)}
  {F : (ι → ℂ) → HyperbolicDevelopingPair Γ} {k : (ι → ℂ) → ι → SL(2, ℂ)}
  {T : (ι → ℂ) → ι → ℂ} {u : ι → ℂ} {i : ι}

/-- The lift of the inverse of the shear of the lattice `1, T` to the lattice `1, τ i`. -/
def frameLift (g : ι → SL(2, ℂ)) (τ : ι → ℂ) (i : ι) (T : ℂ) (p : UpperHalfSpace3) :
    UpperHalfSpace3 :=
  g i • shearPoint T (τ i) p

section Frame

variable (hD : IsCuspData Γ g h m l τ) {S : ℂ} (hS : S.im ≠ 0)

include hD hS

/-- Translations of the sheared lattice become elements of the lattice of the cusp. -/
theorem frameLift_translation (a b : ℤ) (p : UpperHalfSpace3) :
    frameLift g τ i S (translationMatrix (a + b * S) • p) =
      (m i ^ a * l i ^ b) • frameLift g τ i S p := by
  rw [inv_smul_eq_iff.1 (hD.lattice_smul i a b (frameLift g τ i S p)), frameLift, frameLift,
    inv_smul_smul]
  refine congrArg (g i • ·) (UpperHalfSpace3.ext ?_ ?_)
  · rw [translationMatrix_smul_base]
    simp only [shearPoint, translationMatrix_smul_base]
    rw [shearBase_add hS]
    ring
  · rw [translationMatrix_smul_height]
    exact translationMatrix_smul_height p _

/-- Two lifts above the horosphere in one orbit differ by the sheared lattice. -/
theorem exists_of_frameLift_mem_orbit {p q : UpperHalfSpace3} (hp : h i < p.height)
    (hq : h i < q.height)
    (hpq : frameLift g τ i S p ∈ MulAction.orbit Γ (frameLift g τ i S q)) :
    ∃ a b : ℤ, p = translationMatrix (a + b * S) • q := by
  obtain ⟨γ, hγ⟩ := hpq
  obtain ⟨-, a, b, rfl⟩ := hD.eq_of_height_le i i γ (frameLift g τ i S q)
    (by rw [frameLift, inv_smul_smul]; exact hq.le) (by
      rw [show γ • frameLift g τ i S q = frameLift g τ i S p from hγ, frameLift, inv_smul_smul]
      exact hp.le)
  refine ⟨a, b, ?_⟩
  have h1 : frameLift g τ i S p = frameLift g τ i S (translationMatrix (a + b * S) • q) := by
    rw [frameLift_translation hD hS]
    exact hγ.symm
  exact (shearHomeomorph hS (hD.tau_im_ne_zero i)).injective
    (smul_left_cancel (g i) h1)

/-- The lifts of a horoball about `∞` fill that horoball of the cusp. -/
theorem image_frameLift (t : ℝ) :
    frameLift g τ i S '' {p | t < p.height} = (fun p => g i • p) '' {p | t < p.height} := by
  refine Subset.antisymm (image_subset_iff.2 fun p hp => ⟨shearPoint S (τ i) p, hp, rfl⟩) ?_
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨q, rfl⟩ := (shearHomeomorph hS (hD.tau_im_ne_zero i)).surjective p
  exact ⟨q, hp, rfl⟩

omit hD hS in
/-- The lift is continuous. -/
theorem continuous_frameLift (hD : IsCuspData Γ g h m l τ) (hS : S.im ≠ 0) :
    Continuous (frameLift g τ i S) :=
  (continuous_const_smul _).comp (shearHomeomorph hS (hD.tau_im_ne_zero i)).continuous

end Frame

/-- High in the cusp the lift develops by the model without shear. -/
theorem IsDeformationFamily.developingMap_frameLift (hF : IsDeformationFamily g τ H U F k T)
    (hu : u ∈ U) (hτ : (τ i).im ≠ 0) {p : UpperHalfSpace3} (hp : H i < p.height) :
    (F u).developingMap (frameLift g τ i (T u i) p) = k u i • bend (u i) p := by
  have hT := hF.modulus_im_ne_zero u hu i
  rw [frameLift, hF.developingMap_eq u hu i (shearPoint (T u i) (τ i) p) hp, endModel]
  exact congrArg (k u i • bend (u i) ·) ((shearHomeomorph hT hτ).symm_apply_apply p)

variable {M : Type*} [TopologicalSpace M] {W : Set M} {e : ι → Torus → M}
  {φ : W ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3}

/-- An unbent end is a cusp. -/
theorem IsDeformationFamily.hasCuspEnd (hF : IsDeformationFamily g τ H U F k T)
    (hD : IsCuspData Γ g h m l τ) (hu : u ∈ U) (hui : u i = 0)
    (hnhds : ∀ t : ℝ, cuspRegion e φ (fun j => (fun p => g j • p) '' {p | t < p.height}) i ∈
      𝓝ˢ (range (e i))) :
    HasCuspEnd e φ (F u) i (m i) (l i) := by
  have hT := hF.modulus_im_ne_zero u hu i
  set t := max (H i) (h i)
  refine ⟨k u i, t, 1, T u i, frameLift g τ i (T u i), lt_max_of_lt_right (hD.height_pos i), ?_,
    (continuous_frameLift hD hT).continuousOn, fun p hp => ⟨?_, ?_, ?_⟩, fun p q hp hq hpq => ?_,
    fun t' ht' => ?_⟩
  · refine LinearIndependent.pair_iff.2 fun s r hsr => ?_
    have him := congrArg Complex.im hsr
    simp [hT] at him
    subst him
    simpa using hsr
  · rw [hF.developingMap_frameLift hu (hD.tau_im_ne_zero i) ((le_max_left _ _).trans_lt hp), hui]
    exact congrArg (k u i • ·) (UpperHalfSpace3.ext (bendBase_zero _) (by simp [bend]))
  · simpa using frameLift_translation (i := i) hD hT 1 0 p
  · simpa using frameLift_translation (i := i) hD hT 0 1 p
  · obtain ⟨a, b, hab⟩ := exists_of_frameLift_mem_orbit hD hT ((le_max_right _ _).trans_lt hp)
      ((le_max_right _ _).trans_lt hq) hpq
    exact ⟨a, b, by rw [mul_one]; exact hab⟩
  · refine Filter.mem_of_superset (hnhds t') ?_
    unfold cuspRegion
    rw [image_frameLift hD hT]

/-- A bent end is a surgery end with lengths the parameters of its model. -/
theorem IsDeformationFamily.hasSurgeryEnd (hF : IsDeformationFamily g τ H U F k T)
    (hD : IsCuspData Γ g h m l τ) (hu : u ∈ U) (hui : u i ≠ 0)
    (hnhds : ∀ t : ℝ, cuspRegion e φ (fun j => (fun p => g j • p) '' {p | t < p.height}) i ∈
      𝓝ˢ (range (e i))) :
    HasSurgeryEnd e φ (F u) i (m i) (l i) (u i) (u i * T u i) := by
  have hT := hF.modulus_im_ne_zero u hu i
  have hn : 0 < ‖u i‖ := norm_pos_iff.2 hui
  set t := max (max (H i) (h i)) (1 / (‖u i‖ * Real.sinh 1))
  have ht : 0 < t := lt_max_of_lt_left (lt_max_of_lt_right (hD.height_pos i))
  set R := Real.arsinh (1 / (‖u i‖ * t)) with hR
  have hR0 : 0 < R := Real.arsinh_pos_iff.2 (by positivity)
  have hRt : 1 / (‖u i‖ * Real.sinh R) = t := by
    rw [hR, Real.sinh_arsinh]
    field_simp
  have hR1 : R ≤ 1 := by
    have hs1 := Real.sinh_pos_iff.2 one_pos
    rw [← Real.sinh_le_sinh, hR, Real.sinh_arsinh, div_le_iff₀ (by positivity)]
    have h1 : 1 / (‖u i‖ * Real.sinh 1) ≤ t := le_max_right _ _
    rw [div_le_iff₀ (by positivity)] at h1
    linarith [mul_comm (Real.sinh 1) (‖u i‖ * t), mul_comm t (‖u i‖ * Real.sinh 1),
      mul_assoc ‖u i‖ (Real.sinh 1) t, mul_assoc ‖u i‖ t (Real.sinh 1)]
  have hhigh : ∀ {r : ℝ}, r ∈ Ioo 0 R → ∀ w, H i < (endLift (u i) (r, w)).height ∧
      h i < (endLift (u i) (r, w)).height := fun {r} hr w => by
    have h1 := lt_height_endLift hui hr w
    rw [hRt] at h1
    exact ⟨(le_max_of_le_left (le_max_left _ _)).trans_lt h1,
      (le_max_of_le_left (le_max_right _ _)).trans_lt h1⟩
  refine ⟨k u i * translationMatrix (-(u i)⁻¹), R,
    fun x => frameLift g τ i (T u i) (endLift (u i) x), hR0, ?_, ?_,
    fun r hr w => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · refine LinearIndependent.pair_iff.2 fun s r hsr => ?_
    have h0 : u i * ((s : ℂ) + r * T u i) = 0 := by
      rw [← hsr]
      simp [Complex.real_smul]
      ring
    have h1 := (mul_eq_zero.1 h0).resolve_left hui
    have him := congrArg Complex.im h1
    simp [hT] at him
    subst him
    simpa using h1
  · exact (continuous_frameLift hD hT).comp_continuousOn
      ((continuousOn_endLift hui).mono (prod_mono (Ioo_subset_Ioo_right hR1) le_rfl))
  · rw [hF.developingMap_frameLift hu (hD.tau_im_ne_zero i) (hhigh hr w).1,
      bend_endLift hui hr.1, mul_smul]
  · have h1 := frameLift_translation (i := i) hD hT 1 0 (endLift (u i) (r, w))
    rw [← endLift_add hui] at h1
    simpa using h1
  · have h1 := frameLift_translation (i := i) hD hT 0 1 (endLift (u i) (r, w))
    rw [← endLift_add hui] at h1
    simpa using h1
  · rintro ⟨r, w⟩ ⟨hr, -⟩ ⟨r', w'⟩ ⟨hr', -⟩ hxy
    obtain ⟨a, b, hab⟩ := exists_of_frameLift_mem_orbit hD hT (hhigh hr w).2 (hhigh hr' w').2 hxy
    rw [← endLift_add hui] at hab
    refine ⟨a, b, (endLift_injOn hui (x₁ := (r, w)) (x₂ := (r', w' + u i * (a + b * T u i)))
      ⟨hr.1, trivial⟩ ⟨hr'.1, trivial⟩ hab).trans ?_⟩
    refine Prod.ext rfl ?_
    show w' + u i * (a + b * T u i) = w' + a * u i + b * (u i * T u i)
    ring
  · intro r hr
    have heq : (fun x => frameLift g τ i (T u i) (endLift (u i) x)) '' (Ioo 0 r ×ˢ univ) =
        frameLift g τ i (T u i) '' {p | 1 / (‖u i‖ * Real.sinh r) < p.height} := by
      rw [← image_image]
      congr 1
      refine Subset.antisymm (image_subset_iff.2 fun x hx => lt_height_endLift hui hx.1 x.2)
        fun p hp => ?_
      exact exists_endLift_eq hui hr.1 hp
    refine Filter.mem_of_superset (hnhds (1 / (‖u i‖ * Real.sinh r))) ?_
    unfold cuspRegion
    rw [heq, image_frameLift hD hT]

/-- The end has the coefficient that its lengths satisfy. -/
theorem IsDeformationFamily.hasSurgeryCoefficient (hF : IsDeformationFamily g τ H U F k T)
    (hD : IsCuspData Γ g h m l τ) (hu : u ∈ U)
    (hnhds : ∀ t : ℝ, cuspRegion e φ (fun j => (fun p => g j • p) '' {p | t < p.height}) i ∈
      𝓝ˢ (range (e i))) {d : OnePoint (ℝ × ℝ)}
    (hd : (u i = 0 ∧ d = OnePoint.infty) ∨ ∃ x : ℝ × ℝ, d = (x : OnePoint (ℝ × ℝ)) ∧
      (x.1 : ℂ) * u i + (x.2 : ℂ) * (u i * T u i) = 2 * Real.pi * Complex.I) :
    HasSurgeryCoefficient e φ (F u) i (m i) (l i) (u i) (u i * T u i) d := by
  rcases hd with ⟨hui, rfl⟩ | ⟨x, rfl, hx⟩
  · exact ⟨hui, by rw [hui, zero_mul], hF.hasCuspEnd hD hu hui hnhds⟩
  · refine ⟨hF.hasSurgeryEnd hD hu (fun h0 => ?_) hnhds, hx⟩
    simp [h0, Real.pi_ne_zero] at hx

end Canon.DeformedEnd

end
