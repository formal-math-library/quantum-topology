/-
Maps of the three-sphere that turn its two complex coordinates.
-/
import Canon.Lemmas.Lasagna.SphereSquare.Cut.SphereMap
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Models.FloerAnalysis.CliffordGradientCurves

/-!
# Maps that turn the complex coordinates of the three-sphere

A map of pairs of complex numbers that keeps both absolute values and commutes with positive factors
gives a map of the three-sphere.  Where it is smooth and has local sections the map of the sphere is
a local diffeomorphism, and in the band where the Clifford field is radial it carries this field to
itself.

## Main definitions

* `FurtherNotions.LensField.IsTurn D T`: such a map `T` of pairs, on the open set `D`.
* `FurtherNotions.LensField.turnMap T`: the map of the sphere.

## Main results

* `FurtherNotions.LensField.IsTurn.isLocalDiffeomorphAt`: it is a local diffeomorphism.
* `FurtherNotions.LensField.IsTurn.mfderiv_field`: it carries the radial field to itself.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Manifold FloerAnalysis FloerAnalysis.CliffordGradient
open FloerAnalysis.SphereVectorField (field)
open Lasagna.SphereSquare (complexCoords unitPoint)

noncomputable section

namespace FurtherNotions.LensField

/-- Euclidean four-space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of `ℝ⁴`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

private theorem contDiff_swap : ContDiff ℝ ∞ (Prod.swap : ℂ × ℂ → ℂ × ℂ) :=
  contDiff_snd.prodMk contDiff_fst

/-- The map `T` of pairs of complex numbers is a turn on the open set `D`: it is smooth, keeps both
absolute values, commutes with positive factors and has smooth local sections. -/
structure IsTurn (D : Set (ℂ × ℂ)) (T : ℂ × ℂ → ℂ × ℂ) : Prop where
  /-- The set is open. -/
  isOpen : IsOpen D
  /-- The map is smooth. -/
  contDiffAt : ∀ w ∈ D, ContDiffAt ℝ ∞ T w
  /-- The first absolute value is kept. -/
  norm_fst : ∀ w ∈ D, ‖(T w).1‖ = ‖w.1‖
  /-- The second absolute value is kept. -/
  norm_snd : ∀ w ∈ D, ‖(T w).2‖ = ‖w.2‖
  /-- The map commutes with positive factors. -/
  apply_smul : ∀ w ∈ D, ∀ a b : ℝ, 0 < a → 0 < b →
    T (a • w.1, b • w.2) = (a • (T w).1, b • (T w).2)
  /-- The map has smooth local sections. -/
  exists_section : ∀ w ∈ D, ∃ L : ℂ × ℂ → ℂ × ℂ, ContDiffAt ℝ ∞ L (T w) ∧ L (T w) = w ∧
    ∀ᶠ z in 𝓝 (T w), L z ∈ D ∧ T (L z) = z

/-- The two coordinates may be exchanged. -/
theorem IsTurn.swap {D : Set (ℂ × ℂ)} {T : ℂ × ℂ → ℂ × ℂ} (h : IsTurn D T) :
    IsTurn (Prod.swap ⁻¹' D) (Prod.swap ∘ T ∘ Prod.swap) where
  isOpen := h.isOpen.preimage continuous_swap
  contDiffAt w hw := contDiff_swap.contDiffAt.comp w
    ((h.contDiffAt _ hw).comp w contDiff_swap.contDiffAt)
  norm_fst w hw := h.norm_snd _ hw
  norm_snd w hw := h.norm_fst _ hw
  apply_smul w hw a b ha hb := congrArg Prod.swap (h.apply_smul _ hw b a hb ha)
  exists_section w hw := by
    obtain ⟨L, hL, hL0, hLT⟩ := h.exists_section _ hw
    refine ⟨Prod.swap ∘ L ∘ Prod.swap, contDiff_swap.contDiffAt.comp _
      (ContDiffAt.comp _ hL contDiff_swap.contDiffAt), congrArg Prod.swap hL0, ?_⟩
    filter_upwards [continuous_swap.continuousAt.eventually hLT] with z hz
    exact ⟨hz.1, congrArg Prod.swap hz.2⟩

/-- The map of the sphere. -/
def turnMap (T : ℂ × ℂ → ℂ × ℂ) (y : S3) : S3 := unitPoint (T (complexCoords y))

/-- The squares of the absolute values of the complex coordinates. -/
theorem normFst_eq_norm_sq (x : E4) : normFst x = ‖(complexCoords x).1‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, normFst, sq, sq]
  rfl

/-- The squares of the absolute values of the complex coordinates. -/
theorem normSnd_eq_norm_sq (x : E4) : normSnd x = ‖(complexCoords x).2‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, normSnd, sq, sq]
  rfl

/-- The point of the sphere with given complex coordinates. -/
theorem coe_unitPoint {w : ℂ × ℂ} (hw : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = 1) :
    (unitPoint w : E4) = complexCoords.symm w := by
  have h0 : w ≠ 0 := by
    rintro rfl
    simp at hw
  have h1 : ‖complexCoords.symm w‖ = 1 := by
    have h2 := normFst_eq_norm_sq (complexCoords.symm w)
    have h3 := normSnd_eq_norm_sq (complexCoords.symm w)
    rw [complexCoords.apply_symm_apply] at h2 h3
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [normFst] at h2
    rw [normSnd] at h3
    linarith
  rw [Lasagna.SphereSquare.coe_unitPoint_eq h0, h1, inv_one, one_smul]

/-- The absolute values of the complex coordinates of a point of the sphere. -/
theorem norm_sq_add_norm_sq (y : S3) :
    ‖(complexCoords y).1‖ ^ 2 + ‖(complexCoords y).2‖ ^ 2 = 1 := by
  rw [← normFst_eq_norm_sq, ← normSnd_eq_norm_sq, normFst_add_normSnd]

/-- The field of `ℝ⁴` in complex coordinates where it is radial. -/
theorem complexCoords_V {x : E4} (h₁ : normFst x ≤ 11 / 20) (h₂ : normSnd x ≤ 11 / 20) :
    complexCoords (V x) = (normSnd x • (complexCoords x).1, -normFst x • (complexCoords x).2) := by
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)
  · rw [Complex.smul_re]
    show V x 0 = normSnd x * x 0
    rw [V_apply_zero, speed_eq_zero h₁]
    ring
  · rw [Complex.smul_im]
    show V x 1 = normSnd x * x 1
    rw [V_apply_one, speed_eq_zero h₁]
    ring
  · rw [Complex.smul_re]
    show V x 2 = -normFst x * x 2
    rw [V_apply_two, speed_eq_zero h₂]
    ring
  · rw [Complex.smul_im]
    show V x 3 = -normFst x * x 3
    rw [V_apply_three, speed_eq_zero h₂]
    ring

/-- The line along the field of `ℝ⁴` in complex coordinates where it is radial. -/
theorem complexCoords_add_smul_V {x : E4} (h₁ : normFst x ≤ 11 / 20) (h₂ : normSnd x ≤ 11 / 20)
    (t : ℝ) : complexCoords (x + t • V x) = ((1 + t * normSnd x) • (complexCoords x).1,
      (1 + t * -normFst x) • (complexCoords x).2) := by
  simp only [map_add, map_smul, complexCoords_V h₁ h₂, add_smul, one_smul, mul_smul]
  rfl

/-- The point of the sphere with the coordinates of a point is this point. -/
theorem unitPoint_complexCoords (y : S3) : unitPoint (complexCoords (y : E4)) = y :=
  Subtype.ext (by rw [coe_unitPoint (norm_sq_add_norm_sq y), complexCoords.symm_apply_apply])

namespace IsTurn

variable {D : Set (ℂ × ℂ)} {T : ℂ × ℂ → ℂ × ℂ} (h : IsTurn D T)

include h

/-- The map of the sphere in complex coordinates. -/
theorem coe_turnMap {y : S3} (hy : complexCoords (y : E4) ∈ D) :
    (turnMap T y : E4) = complexCoords.symm (T (complexCoords y)) :=
  coe_unitPoint (by rw [h.norm_fst _ hy, h.norm_snd _ hy, norm_sq_add_norm_sq])

/-- The complex coordinates of the image. -/
theorem complexCoords_turnMap {y : S3} (hy : complexCoords (y : E4) ∈ D) :
    complexCoords (turnMap T y : E4) = T (complexCoords y) := by
  rw [h.coe_turnMap hy, complexCoords.apply_symm_apply]

/-- The map of the sphere keeps the two parts of the length. -/
theorem normFst_turnMap {y : S3} (hy : complexCoords (y : E4) ∈ D) :
    normFst (turnMap T y : E4) = normFst (y : E4) := by
  rw [normFst_eq_norm_sq, h.complexCoords_turnMap hy, h.norm_fst _ hy, normFst_eq_norm_sq]

private theorem normFst_eq_normSnd {y : S3} (hy : complexCoords (y : E4) ∈ D)
    (hn : normFst (y : E4) = 1 / 2) : normFst (turnMap T y : E4) = normSnd (turnMap T y : E4) := by
  linarith [h.normFst_turnMap hy, normFst_add_normSnd (turnMap T y)]

/-- The points of the torus that go to the lower circle. -/
theorem mem_lowerPoints_iff {y : S3} (hy : complexCoords (y : E4) ∈ D)
    (hn : normFst (y : E4) = 1 / 2) : turnMap T y ∈ lowerPoints ↔
      (T (complexCoords y)).2.im = 0 ∧ (T (complexCoords y)).2.re < 0 := by
  rw [← h.complexCoords_turnMap hy]
  exact and_iff_right (h.normFst_eq_normSnd hy hn)

/-- The points of the torus that go to the upper circle. -/
theorem mem_upperPoints_iff {y : S3} (hy : complexCoords (y : E4) ∈ D)
    (hn : normFst (y : E4) = 1 / 2) : turnMap T y ∈ upperPoints ↔
      (T (complexCoords y)).1.im = 0 ∧ (T (complexCoords y)).1.re < 0 := by
  rw [← h.complexCoords_turnMap hy]
  exact and_iff_right (h.normFst_eq_normSnd hy hn)

/-- The map of the sphere is smooth. -/
theorem contMDiffAt {y : S3} (hy : complexCoords (y : E4) ∈ D) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (turnMap T) y := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have h0 : T (complexCoords y) ≠ 0 := fun h0 => by
    have := norm_sq_add_norm_sq y
    rw [← h.norm_fst _ hy, ← h.norm_snd _ hy, h0] at this
    simp at this
  have h1 := Lasagna.SphereSquare.contMDiffOn_unitPoint.contMDiffAt (isOpen_ne.mem_nhds h0)
  exact h1.comp y ((h.contDiffAt _ hy).comp _
    complexCoords.contDiff.contDiffAt |>.contMDiffAt.comp y (contMDiff_coe_sphere y))

/-- **The map of the sphere is a local diffeomorphism.** -/
theorem isLocalDiffeomorphAt {y : S3} (hy : complexCoords (y : E4) ∈ D) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (turnMap T) y := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  obtain ⟨L, hL, hL0, hLT⟩ := h.exists_section _ hy
  have hc := h.complexCoords_turnMap hy
  have hcc : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ∞ fun x : S3 => complexCoords (x : E4) :=
    complexCoords.contDiff.contMDiff.comp contMDiff_coe_sphere
  let σ : S3 → S3 := fun z => unitPoint (L (complexCoords z))
  have hσ0 : σ (turnMap T y) = y := by
    rw [show σ (turnMap T y) = unitPoint (L (complexCoords (turnMap T y : E4))) from rfl, hc, hL0,
      unitPoint_complexCoords]
  have hσ : ContMDiffAt (𝓡 3) (𝓡 3) ∞ σ (turnMap T y) := by
    have h1 : L (complexCoords (turnMap T y : E4)) ≠ 0 := by
      rw [hc, hL0]
      exact complexCoords.map_eq_zero_iff.not.2 (ne_zero_of_mem_unit_sphere y)
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ L (complexCoords (turnMap T y : E4)) :=
      (hc ▸ hL).contMDiffAt
    exact ContMDiffAt.comp (turnMap T y)
      (Lasagna.SphereSquare.contMDiffOn_unitPoint.contMDiffAt (isOpen_ne.mem_nhds h1))
      (ContMDiffAt.comp (turnMap T y) h2 (hcc _))
  have hid : turnMap T ∘ σ =ᶠ[𝓝 (turnMap T y)] id := by
    filter_upwards [(hcc (turnMap T y)).continuousAt.eventually (hc ▸ hLT)] with z ⟨hz, hTz⟩
    have h1 : ‖(L (complexCoords z)).1‖ ^ 2 + ‖(L (complexCoords z)).2‖ ^ 2 = 1 := by
      rw [← h.norm_fst _ hz, ← h.norm_snd _ hz, hTz, norm_sq_add_norm_sq]
    rw [Function.comp_apply, turnMap, coe_unitPoint h1, complexCoords.apply_symm_apply, hTz,
      unitPoint_complexCoords, id]
  have hd := mfderiv_comp_of_eq ((h.contMDiffAt hy).mdifferentiableAt (by simp))
    (hσ.mdifferentiableAt (by simp)) hσ0
  rw [hid.mfderiv_eq, mfderiv_id] at hd
  let A : S3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 3) (𝓡 3) (turnMap T)
  have hs : Function.Surjective (A (σ (turnMap T y))) := fun v =>
    ⟨_, (DFunLike.congr_fun hd v).symm⟩
  rw [hσ0] at hs
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_
    ⟨(LinearMap.injective_iff_surjective (f := (A y).toLinearMap)).2 hs, hs⟩
  filter_upwards [(hcc y).continuousAt.eventually (h.isOpen.mem_nhds hy)] with x hx
  exact h.contMDiffAt hx

/-- **The map of the sphere carries the field to itself** where the field is radial. -/
theorem mfderiv_field {y : S3} (hy : complexCoords (y : E4) ∈ D) (h₁ : normFst (y : E4) ≤ 11 / 20)
    (h₂ : normSnd (y : E4) ≤ 11 / 20) :
    mfderiv (𝓡 3) (𝓡 3) (turnMap T) y (field V y) = field V (turnMap T y) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  let G : E4 → E4 := fun x => complexCoords.symm (T (complexCoords x))
  have hG : DifferentiableAt ℝ G y := complexCoords.symm.differentiableAt.comp _
    (((h.contDiffAt _ hy).differentiableAt (by simp)).comp _ complexCoords.differentiableAt)
  have hc := h.complexCoords_turnMap hy
  have hf := h.normFst_turnMap hy
  have hs : normSnd (turnMap T y : E4) = normSnd (y : E4) := by
    linarith [normFst_add_normSnd y, normFst_add_normSnd (turnMap T y)]
  have hev : (fun t : ℝ => G ((y : E4) + t • V y)) =ᶠ[𝓝 0]
      fun t => (turnMap T y : E4) + t • V (turnMap T y) := by
    have h3 : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1 + t * normSnd (y : E4) :=
      Tendsto.eventually_const_lt (v := 1) one_pos (Continuous.tendsto' (by fun_prop) _ _ (by simp))
    have h4 : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1 + t * -normFst (y : E4) :=
      Tendsto.eventually_const_lt (v := 1) one_pos (Continuous.tendsto' (by fun_prop) _ _ (by simp))
    filter_upwards [h3, h4] with t h3 h4
    refine complexCoords.symm_apply_eq.2 ?_
    rw [complexCoords_add_smul_V h₁ h₂, complexCoords_add_smul_V (hf ▸ h₁) (hs ▸ h₂),
      h.apply_smul _ hy _ _ h3 h4, hc, hf, hs]
  have hd : fderiv ℝ G y (V y) = V (turnMap T y) :=
    (hG.hasFDerivAt.hasLineDerivAt (V y)).unique ((((hasDerivAt_id (0 : ℝ)).smul_const
      (V (turnMap T y))).const_add _ |>.congr_deriv (one_smul _ _)).congr_of_eventuallyEq hev)
  have he : G ∘ Subtype.val =ᶠ[𝓝 y] Subtype.val ∘ turnMap T := by
    filter_upwards [(complexCoords.continuous.comp continuous_subtype_val).continuousAt.eventually
      (h.isOpen.mem_nhds hy)] with x hx
    exact (h.coe_turnMap hx).symm
  refine injective_mvfderiv_coe_sphere_three (turnMap T y) ?_
  refine Eq.trans ?_ (hd.trans (SphereVectorField.mvfderiv_coe_field inner_V _).symm)
  rw [← SphereVectorField.mfderiv_comp_field inner_V y hG, he.mfderiv_eq,
    mfderiv_comp y ((contMDiff_coe_sphere (m := ∞) _).mdifferentiableAt (by simp))
      ((h.contMDiffAt hy).mdifferentiableAt (by simp))]
  rfl

end IsTurn

end FurtherNotions.LensField

end
