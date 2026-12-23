import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumSurface.CappedExterior
import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumSurface.Splitting
import Canon.Other.Proofs.Lemmas.Knot.Isotopies
import Canon.Other.Proofs.Lemmas.Knot.Tie.ConnectedSum

/-!
# The exterior of a connected sum

The exterior of a connected sum of two knots splits along an annulus into the exteriors of the
two: for capped knots by squeezing each of these to its side of the plane `x = 0`, and for other
knots by carrying this along isotopies.

## Main results

* `Canon.Knot.IsConnectedSum.exists_exteriorSplitting`
-/

noncomputable section

open Set Topology Real
open scoped ComplexConjugate

namespace Canon

open CapSqueeze

private abbrev E := EuclideanSpace ℝ (Fin 3)

section Glued

variable {η c δ : ℝ} {fA fB fC f : Circle × ℂ → SphereThree}

/-- `f` is `fA` over `Re z ≤ 0` and the half turn `fB` of `fC` over `Re z ≥ 0`. -/
structure IsGluedTubeMap (fA fB fC f : Circle × ℂ → SphereThree) : Prop where
  turn : ∀ z w, fB (z, w) = sphereHalfTurn (fC (Circle.exp π * z, w))
  eq_left : ∀ (z : Circle) w, (z : ℂ).re ≤ 0 → f (z, w) = fA (z, w)
  eq_right : ∀ (z : Circle) w, 0 ≤ (z : ℂ).re → f (z, w) = fB (z, w)

lemma exp_pi_mul_exp_pi_mul (z : Circle) : Circle.exp π * (Circle.exp π * z) = z :=
  Subtype.ext (by rw [exp_pi_mul_coe, exp_pi_mul_coe, neg_neg])

namespace IsGluedTubeMap

variable (g : IsGluedTubeMap fA fB fC f)
include g

lemma exists_turn_iff (w : ℂ) (p : SphereThree) :
    (∃ z, fB (z, w) = p) ↔ ∃ z, fC (z, w) = sphereHalfTurn p := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨Circle.exp π * z, by rw [g.turn, sphereHalfTurn_sphereHalfTurn]⟩
  · rintro ⟨z, e⟩
    exact ⟨Circle.exp π * z,
      by rw [g.turn, exp_pi_mul_exp_pi_mul, e, sphereHalfTurn_sphereHalfTurn]⟩

variable (hA : IsCappedTubeMap η c fA) (hC : IsCappedTubeMap η c fC) (hc : 0 < c)
include hA hC hc

/-- The sign of `x₀` on the glued map is that of `Re z`. -/
lemma sign (z : Circle) (w : ℂ) :
    ((z : ℂ).re < 0 → (f (z, w)).1 0 < 0) ∧ (0 < (z : ℂ).re → 0 < (f (z, w)).1 0) := by
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · rw [g.eq_left z w hz.le]
    exact (hA.sign hc z w).1 hz
  · rw [g.eq_right z w hz.le, g.turn, sphereHalfTurn_val]
    simpa using (hC.sign hc (Circle.exp π * z) w).1 (by simpa [exp_pi_mul_coe] using hz)

lemma exists_iff_left {w : ℂ} {p : SphereThree} (hp : p.1 0 ≤ 0) :
    (∃ z, f (z, w) = p) ↔ ∃ z, fA (z, w) = p := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, (g.eq_left z w (not_lt.1 fun hz => hp.not_gt ((g.sign hA hC hc z w).2 hz))).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, g.eq_left z w (not_lt.1 fun hz => hp.not_gt ((hA.sign hc z w).2.1 hz))⟩

lemma exists_iff_right {w : ℂ} {p : SphereThree} (hp : 0 ≤ p.1 0) :
    (∃ z, f (z, w) = p) ↔ ∃ z, fC (z, w) = sphereHalfTurn p := by
  rw [← g.exists_turn_iff]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, (g.eq_right z w (not_lt.1 fun hz => hp.not_gt ((g.sign hA hC hc z w).1 hz))).symm⟩
  · rintro ⟨z, rfl⟩
    refine ⟨z, g.eq_right z w (not_lt.1 fun hz => hp.not_gt ?_)⟩
    rw [g.turn, sphereHalfTurn_val]
    simpa using (hC.sign hc (Circle.exp π * z) w).2.1 (by simpa [exp_pi_mul_coe] using hz)

end IsGluedTubeMap

lemma mem_knotExterior_iff_exists (f : Circle × ℂ → SphereThree) {q : SphereThree} :
    q ∈ knotExterior (fun p : SolidTorus => f (p.1, p.2)) ↔
      ∀ w : ℂ, ‖w‖ < 1 → ¬ ∃ z, f (z, w) = q := by
  simp only [mem_knotExterior_iff, not_exists]
  exact ⟨fun h w hw z => h z w hw, fun h z w hw => h w hw z⟩

lemma mem_tubeCore_iff (f : Circle × ℂ → SphereThree) {q : SphereThree} :
    q ∈ tubeCore (fun p : SolidTorus => f (p.1, p.2)) ↔ ∃ z, f (z, 0) = q :=
  Iff.rfl

/-- The exterior of a glued tube is split into those of the two it is glued from. -/
theorem IsGluedTubeMap.exists_isExteriorSplitting (g : IsGluedTubeMap fA fB fC f)
    (hA : IsCappedTubeMap η c fA) (hC : IsCappedTubeMap η c fC) (hs : IsSqueezeSize η c δ)
    (h₁ : IsTube fun p : SolidTorus => fA (p.1, p.2))
    (h₂ : IsTube fun p : SolidTorus => fB (p.1, p.2))
    (h₃ : IsTube fun p : SolidTorus => fC (p.1, p.2))
    (h : IsTube fun p : SolidTorus => f (p.1, p.2)) :
    ∃ i₁ i₂, IsExteriorSplitting h₁ h₂ h i₁ i₂ := by
  have hc : 0 < c := hs.delta_pos.trans hs.delta_lt
  set X := knotExterior fun p : SolidTorus => f (p.1, p.2)
  set X₁ := knotExterior fun p : SolidTorus => fA (p.1, p.2)
  set X₂ := knotExterior fun p : SolidTorus => fB (p.1, p.2)
  set X₃ := knotExterior fun p : SolidTorus => fC (p.1, p.2)
  set sq := squeeze δ (cylinderRadius η)
  have hX₁ : ∀ p : SphereThree, p.1 0 ≤ 0 → (p ∈ X ↔ p ∈ X₁) := fun p hp => by
    simp only [X, X₁, mem_knotExterior_iff_exists, g.exists_iff_left hA hC hc hp]
  have hX₃ : ∀ p : SphereThree, 0 ≤ p.1 0 → (p ∈ X ↔ sphereHalfTurn p ∈ X₃) := fun p hp => by
    simp only [X, X₃, mem_knotExterior_iff_exists, g.exists_iff_right hA hC hc hp]
  have hX₂ : ∀ p, p ∈ X₂ ↔ sphereHalfTurn p ∈ X₃ := fun p => by
    simp only [X₂, X₃, mem_knotExterior_iff_exists, g.exists_turn_iff]
  let e : X₂ ≃ₜ X₃ := sphereHalfTurn.subtype hX₂
  have hl : ∀ q : X₁, sq q.1 ∈ X₁ ∧ (sq q.1).1 0 ≤ 0 := fun q =>
    (hA.image_squeeze hs).subset ⟨q.1, q.2, rfl⟩
  have hr : ∀ q : X₂, sq (e q).1 ∈ X₃ ∧ (sq (e q).1).1 0 ≤ 0 := fun q =>
    (hC.image_squeeze hs).subset ⟨(e q).1, (e q).2, rfl⟩
  have hturn : ∀ p : SphereThree, (sphereHalfTurn p).1 0 = -p.1 0 := fun p => by
    simp [sphereHalfTurn_val]
  let i₁ : X₁ → X := fun q => ⟨sq q.1, (hX₁ _ (hl q).2).2 (hl q).1⟩
  let i₂ : X₂ → X := fun q => ⟨sphereHalfTurn (sq (e q).1), (hX₃ _ (by
    rw [hturn]; linarith [(hr q).2])).2 (by rw [sphereHalfTurn_sphereHalfTurn]; exact (hr q).1)⟩
  have he₁ := hA.isClosedEmbedding_squeeze hs h₁
  have he₂ := sphereHalfTurn.isClosedEmbedding.comp
    ((hC.isClosedEmbedding_squeeze hs h₃).comp e.isClosedEmbedding)
  have hclosed : IsClosedEmbedding (Subtype.val : X → SphereThree) :=
    h.isClosed_knotExterior.isClosedEmbedding_subtypeVal
  refine ⟨i₁, i₂, hclosed.of_comp_iff.1 he₁, hclosed.of_comp_iff.1 he₂, ?_,
    fun x y => ⟨fun hxy => ?_, ?_⟩, fun z w hz => ?_, fun z w hz => ?_⟩
  · refine eq_univ_of_forall fun p => ?_
    rcases le_total (p.1.1 0) 0 with hp | hp
    · obtain ⟨q, hq, e'⟩ := (hA.image_squeeze hs).symm.subset ⟨(hX₁ _ hp).1 p.2, hp⟩
      exact .inl ⟨⟨q, hq⟩, Subtype.ext e'⟩
    · obtain ⟨q, hq, e'⟩ := (hC.image_squeeze hs).symm.subset
        ⟨(hX₃ _ hp).1 p.2, show _ ≤ (0 : ℝ) by rw [hturn]; linarith⟩
      refine .inr ⟨e.symm ⟨q, hq⟩, Subtype.ext ?_⟩
      show sphereHalfTurn (sq (e (e.symm ⟨q, hq⟩)).1) = p.1
      rw [e.apply_symm_apply, show sq q = _ from e', sphereHalfTurn_sphereHalfTurn]
  · have hxy' : sq x.1 = sphereHalfTurn (sq (e y).1) := congrArg Subtype.val hxy
    have h0 : (sq x.1).1 0 = 0 := by
      have h' : (sq x.1).1 0 = -(sq (e y).1).1 0 := by rw [hxy', hturn]
      linarith [(hl x).2, (hr y).2]
    have h0' : (sq (e y).1).1 0 = 0 := by
      have h' : (sq x.1).1 0 = -(sq (e y).1).1 0 := by rw [hxy', hturn]
      linarith
    obtain ⟨z, w, hz, hx⟩ := hA.exists_of_squeeze_zero hs x.2 h0
    obtain ⟨z', w', hz', hy⟩ := hC.exists_of_squeeze_zero hs (e y).2 h0'
    have hv : wallPoint η (z : ℂ).im w = wallPoint η (-(z' : ℂ).im) w' := by
      rw [← hA.squeeze_eq_wallPoint hs hz w, hx,
        show squeeze δ (cylinderRadius η) x.1 = sphereHalfTurn (sq (e y).1) from hxy',
        sphereHalfTurn_val, ← hy, hC.squeeze_eq_wallPoint hs hz' w']
      ext i
      fin_cases i <;> simp [wallPoint]
    obtain ⟨him, rfl⟩ := wallPoint_injective hs.eta_pos
      (by nlinarith [sq_re_add_sq_im z, sq_nonneg (z : ℂ).re]) hv
    refine ⟨z, Circle.exp π * z', w, hz, ?_, Subtype.ext hx.symm, Subtype.ext ?_⟩
    · have hre : (z' : ℂ).re = (z : ℂ).re := by
        have := sq_re_add_sq_im z
        have := sq_re_add_sq_im z'
        exact (sq_eq_sq₀ hz' hz).1 (by rw [him] at *; linarith)
      rw [exp_pi_mul_coe]
      exact Complex.ext (by simp [hre]) (by simp [him])
    · show y.1 = fB (Circle.exp π * z', (w : ℂ))
      rw [g.turn, exp_pi_mul_exp_pi_mul, hy]
      exact (sphereHalfTurn_sphereHalfTurn y.1).symm
  · rintro ⟨z, z', w, hz, hzz, rfl, rfl⟩
    refine Subtype.ext ?_
    show sq (fA (z, (w : ℂ))) = sphereHalfTurn (sq (sphereHalfTurn (fB (z', (w : ℂ)))))
    rw [g.turn, sphereHalfTurn_sphereHalfTurn]
    refine Subtype.ext ?_
    rw [sphereHalfTurn_val, hA.squeeze_eq_wallPoint hs hz,
      hC.squeeze_eq_wallPoint hs (by simpa [exp_pi_mul_coe, hzz] using hz), exp_pi_mul_coe, hzz]
    ext i
    fin_cases i <;> simp [wallPoint]
  · refine Subtype.ext ?_
    show squeeze δ (cylinderRadius η) (fA (z, (w : ℂ))) = f (z, (w : ℂ))
    rw [hA.squeeze_eq_self_of_nonpos hs hz, g.eq_left _ _ hz]
  · refine Subtype.ext ?_
    show sphereHalfTurn (squeeze δ (cylinderRadius η) (sphereHalfTurn (fB (z, (w : ℂ))))) =
      f (z, (w : ℂ))
    rw [g.eq_right _ _ hz, g.turn, sphereHalfTurn_sphereHalfTurn,
      hC.squeeze_eq_self_of_nonpos hs (by simpa [exp_pi_mul_coe] using hz)]

end Glued

/-- The image of a lift by the end of an isotopy is a lift. -/
theorem IsTubeLift.comp_isotopy {ψ : E → E} (h : IsTubeLift ψ) (φ : AmbientIsotopy) :
    IsTubeLift (φ.toFun 1 ∘ ψ) := by
  have hφ := φ.smooth_at 1
  refine ⟨hφ.comp h.contDiff, fun u u' => (φ.injective_at 1).eq_iff.trans (h.eq_iff u u'),
    fun u => ?_⟩
  rw [fderiv_comp u (hφ.differentiable (by simp) _) (h.contDiff.differentiable (by simp) u)]
  show 0 < LinearMap.det
    ((fderiv ℝ (φ.toFun 1) (ψ u) : E →ₗ[ℝ] E) ∘ₗ (fderiv ℝ ψ u : E →ₗ[ℝ] E))
  rw [LinearMap.det_comp]
  exact mul_pos (φ.det_fderiv_pos 1 _) (h.det_pos u)

lemma tubeMap_comp_isotopy (φ : AmbientIsotopy) (ψ : E → E) :
    (fun p : SolidTorus => tubeMap (φ.toFun 1 ∘ ψ) (p.1, p.2)) =
      φ.sphereHomeomorph ∘ fun p : SolidTorus => tubeMap ψ (p.1, p.2) :=
  funext fun _ => (φ.sphereHomeomorph_toSphereThree _).symm

/-- Isotopic links are carried onto one another by the homeomorphism of an isotopy. -/
lemma Link.IsIsotopic.exists_image_sphereImage {L L' : Link} (h : L.IsIsotopic L') :
    ∃ φ : AmbientIsotopy, φ.sphereHomeomorph '' L.sphereImage = L'.sphereImage := by
  obtain ⟨e, φ, g, H⟩ := h
  refine ⟨φ, ?_⟩
  rw [Link.sphereImage, Link.sphereImage, ← Link.image_eq_of_isotopy e φ g H, image_image,
    image_image]
  simp [AmbientIsotopy.sphereHomeomorph_toSphereThree]

namespace Knot

lemma toSphereThree_apply_zero_sign (x : E) :
    ((toSphereThree x).1 0 ≤ 0 ↔ x 0 ≤ 0) ∧ (0 ≤ (toSphereThree x).1 0 ↔ 0 ≤ x 0) := by
  have h := sqLength_add_one_pos x
  simp only [toSphereThree, SphereThree.mk', PiLp.toLp_apply, Matrix.cons_val_zero]
  exact ⟨by rw [div_le_iff₀ h, zero_mul]; constructor <;> intro h <;> linarith,
    by rw [le_div_iff₀ h, zero_mul]; constructor <;> intro h <;> linarith⟩

lemma mem_sphereImage_iff (K : Knot) {p : SphereThree} :
    p ∈ K.1.sphereImage ↔ ∃ t, toSphereThree (K.curve t) = p := by
  rw [Link.sphereImage, K.image_eq_range, ← range_comp]
  rfl

lemma IsCapped.sign {A : Knot} (hA : A.IsCapped) (t : ℝ) :
    (‖(t : UnitAddCircle)‖ < 1 / 4 → 0 < A.curve t 0) ∧
      (1 / 4 < ‖(t : UnitAddCircle)‖ → A.curve t 0 < 0) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [(hA.apply t).1 (by linarith)]
    exact (circle_curve_zero_sign t).1 h
  · rcases le_or_gt ‖(t : UnitAddCircle)‖ (1 / 3) with h' | h'
    · rw [(hA.apply t).1 h']
      exact (circle_curve_zero_sign t).2 h
    · linarith [(hA.apply t).2 h']

/-- The sum of two capped knots is the first in `x₀ ≤ 0` and the half turn of the second in
`x₀ ≥ 0`. -/
lemma mem_sphereImage_sum_iff {A C L : Knot} (hA : A.IsCapped) (hC : C.IsCapped)
    (hL : ∀ t : ℝ, L.curve t = if 1 / 4 ≤ ‖(t : UnitAddCircle)‖ then A.curve t
      else !₂[-C.curve (t + 1 / 2) 0, -C.curve (t + 1 / 2) 1, C.curve (t + 1 / 2) 2])
    (p : SphereThree) :
    (p.1 0 ≤ 0 → (p ∈ L.1.sphereImage ↔ p ∈ A.1.sphereImage)) ∧
      (0 ≤ p.1 0 → (p ∈ L.1.sphereImage ↔ sphereHalfTurn p ∈ C.1.sphereImage)) := by
  have hH : ∀ x : E, sphereHalfTurn (toSphereThree x) = toSphereThree !₂[-x 0, -x 1, x 2] :=
    fun x => (toSphereThree_spaceHalfTurn x).symm
  have hquarter : ∀ t : ℝ, ‖(t : UnitAddCircle)‖ = 1 / 4 → A.curve t =
      !₂[-C.curve (t + 1 / 2) 0, -C.curve (t + 1 / 2) 1, C.curve (t + 1 / 2) 2] := fun t ht => by
    rw [(hA.apply t).1 (by linarith), (hC.apply _).1 (by rw [norm_coe_add_half]; linarith),
      unknot_curve, unknot_curve, show 2 * π * (t + 1 / 2) = 2 * π * t + π by ring]
    ext j; fin_cases j <;> simp
  have hle : ∀ t : ℝ, ‖(t : UnitAddCircle)‖ ≤ 1 / 4 → L.curve t =
      !₂[-C.curve (t + 1 / 2) 0, -C.curve (t + 1 / 2) 1, C.curve (t + 1 / 2) 2] := fun t ht => by
    rcases ht.eq_or_lt with e | h'
    · rw [hL, if_pos e.ge, hquarter t e]
    · rw [hL, if_neg h'.not_ge]
  refine ⟨fun hp => ?_, fun hp => ?_⟩ <;> simp only [mem_sphereImage_iff] <;>
    refine ⟨?_, ?_⟩ <;> rintro ⟨t, ht⟩
  · refine ⟨t, ?_⟩
    rw [← ht, hL] at hp ⊢
    split_ifs at hp ⊢ with h
    · rfl
    · have := (toSphereThree_apply_zero_sign _).1.1 hp
      have := (hC.sign (t + 1 / 2)).2 (by rw [norm_coe_add_half]; linarith [not_le.1 h])
      simp at *
      linarith
  · refine ⟨t, ?_⟩
    rw [← ht] at hp
    rw [hL, if_pos (not_lt.1 fun h =>
      ((toSphereThree_apply_zero_sign _).1.1 hp).not_gt ((hA.sign t).1 h)), ht]
  · have hx : 0 ≤ L.curve t 0 := (toSphereThree_apply_zero_sign _).2.1 (ht ▸ hp)
    have h : ‖(t : UnitAddCircle)‖ ≤ 1 / 4 := not_lt.1 fun h => by
      rw [hL, if_pos h.le] at hx
      exact hx.not_gt ((hA.sign t).2 h)
    refine ⟨t + 1 / 2, ?_⟩
    rw [← ht, hle t h, ← hH, sphereHalfTurn_sphereHalfTurn]
  · have hx : C.curve t 0 ≤ 0 := (toSphereThree_apply_zero_sign _).1.1 (by
      rw [ht, sphereHalfTurn_val]; simpa using hp)
    refine ⟨t - 1 / 2, ?_⟩
    rw [hle, sub_add_cancel, ← hH, ht, sphereHalfTurn_sphereHalfTurn]
    have h := norm_coe_add_half (t - 1 / 2)
    rw [sub_add_cancel] at h
    linarith [not_lt.1 fun h' : ‖(t : UnitAddCircle)‖ < 1 / 4 => hx.not_gt ((hC.sign t).1 h')]

/-- The exterior of a connected sum splits into the exteriors of the two knots, for smooth
Seifert-framed tubes about the three knots. -/
theorem IsConnectedSum.exists_exteriorSplitting {K₁ K₂ K : Knot} (h : IsConnectedSum K₁ K₂ K) :
    ∃ (τ₁ τ₂ τ : SolidTorus → SphereThree) (h₁ : IsTube τ₁) (h₂ : IsTube τ₂) (h₃ : IsTube τ),
      (IsOrientationPreservingTube τ₁ ∧ IsSeifertFramed τ₁ ∧ Canon.IsSmoothTube τ₁ ∧
        tubeCore τ₁ = K₁.1.sphereImage) ∧
      (IsOrientationPreservingTube τ₂ ∧ IsSeifertFramed τ₂ ∧ Canon.IsSmoothTube τ₂ ∧
        tubeCore τ₂ = K₂.1.sphereImage) ∧
      (IsOrientationPreservingTube τ ∧ IsSeifertFramed τ ∧ Canon.IsSmoothTube τ ∧
        tubeCore τ = K.1.sphereImage) ∧
      ∃ i₁ i₂, IsExteriorSplitting h₁ h₂ h₃ i₁ i₂ := by
  obtain ⟨A, hA₁, hA⟩ := K₁.exists_isCapped
  obtain ⟨C, hC₁, hC⟩ := K₂.exists_isCapped
  obtain ⟨L, hL, hLc⟩ := exists_isConnectedSum_of_isCapped hA hC
  obtain ⟨ηA, hηA, cA, hcA, hTA⟩ := exists_cappedTube (A := A) (fun t ht => (hA.apply t).1 ht)
    fun t ht => by linarith [(hA.apply t).2 ht]
  obtain ⟨ηC, hηC, cC, hcC, hTC⟩ := exists_cappedTube (A := C) (fun t ht => (hC.apply t).1 ht)
    fun t ht => by linarith [(hC.apply t).2 ht]
  set η := min 1 (min ηA ηC)
  set c := min cA cC
  set δ := min (c / 2) (1 / 8)
  have hη : 0 < η := lt_min one_pos (lt_min hηA hηC)
  have hc : 0 < c := lt_min hcA hcC
  obtain ⟨ψA, hψA, hSA, hcoreA, hsA, hnA⟩ :=
    hTA η hη ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨ψC, hψC, hSC, hcoreC, hsC, hnC⟩ :=
    hTC η hη ((min_le_right _ _).trans (min_le_right _ _))
  have hfA : IsCappedTubeMap η c (tubeMap ψA) :=
    ⟨hsA, fun z w hz => (hnA z w hz).trans (neg_le_neg (min_le_left _ _))⟩
  have hfC : IsCappedTubeMap η c (tubeMap ψC) :=
    ⟨hsC, fun z w hz => (hnC z w hz).trans (neg_le_neg (min_le_right _ _))⟩
  have hsize : IsSqueezeSize η c δ := ⟨hη, min_le_left _ _, lt_min (half_pos hc) (by norm_num),
    (min_le_left _ _).trans_lt (half_lt_self hc), min_le_right _ _⟩
  obtain ⟨ψ, hψ, hleft, hright⟩ :=
    exists_gluedLift hψA hψC hc hsA hsC hfA.le_neg hfC.le_neg
  have g : IsGluedTubeMap (tubeMap ψA) (tubeMap (turnLift ψC)) (tubeMap ψC) (tubeMap ψ) :=
    ⟨hψC.tubeMap_turn, fun z w hz => (hleft z w hz).1, fun z w hz => (hright z w hz).1⟩
  obtain ⟨i₁, i₂, hsplit⟩ := g.exists_isExteriorSplitting hfA hfC hsize hψA.isTube
    hψC.turn.isTube hψC.isTube hψ.isTube
  set B : Knot := (C.reparam (CircleReparam.shift (1 / 2))).move CapMoves.halfTurn
  have hB : ∀ p, p ∈ B.1.sphereImage ↔ sphereHalfTurn p ∈ C.1.sphereImage := fun p => by
    have e : ∀ t, toSphereThree (B.curve t) =
        sphereHalfTurn (toSphereThree (C.curve (t + 1 / 2))) := fun t => by
      rw [← toSphereThree_spaceHalfTurn, move_curve_apply, reparam_curve,
        CapMoves.halfTurn_apply]
      rfl
    simp only [mem_sphereImage_iff, e]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t + 1 / 2, (sphereHalfTurn_sphereHalfTurn _).symm⟩
    · rintro ⟨t, ht⟩
      exact ⟨t - 1 / 2, by rw [sub_add_cancel, ht, sphereHalfTurn_sphereHalfTurn]⟩
  have hcoreB : tubeCore (fun p : SolidTorus => tubeMap (turnLift ψC) (p.1, p.2)) =
      B.1.sphereImage := by
    ext p
    rw [hB, ← hcoreC, mem_tubeCore_iff, mem_tubeCore_iff, g.exists_turn_iff]
  have hcore : tubeCore (fun p : SolidTorus => tubeMap ψ (p.1, p.2)) = L.1.sphereImage := by
    ext p
    rcases le_total (p.1 0) 0 with hp | hp
    · rw [(mem_sphereImage_sum_iff hA hC hLc p).1 hp, ← hcoreA, mem_tubeCore_iff,
        mem_tubeCore_iff, g.exists_iff_left hfA hfC hc hp]
    · rw [(mem_sphereImage_sum_iff hA hC hLc p).2 hp, ← hcoreC, mem_tubeCore_iff,
        mem_tubeCore_iff, g.exists_iff_right hfA hfC hc hp]
  have hiB : K₂.1.IsIsotopic B.1 :=
    hC₁.trans ((C.isIsotopic_reparam _).trans (Knot.isIsotopic_move _ _))
  obtain ⟨φ₁, hφ₁⟩ := hA₁.symm.exists_image_sphereImage
  obtain ⟨φ₂, hφ₂⟩ := hiB.symm.exists_image_sphereImage
  obtain ⟨φ, hφ⟩ := (h.isIsotopic hL hA₁ hC₁).symm.exists_image_sphereImage
  have key : ∀ {χ : E → E} (_ : IsTubeLift χ) (φ : AmbientIsotopy) {S S' : Set SphereThree},
      IsSeifertFramed (fun p : SolidTorus => tubeMap χ (p.1, p.2)) →
      tubeCore (fun p : SolidTorus => tubeMap χ (p.1, p.2)) = S →
      φ.sphereHomeomorph '' S = S' →
      let τ := φ.sphereHomeomorph ∘ fun p : SolidTorus => tubeMap χ (p.1, p.2)
      IsOrientationPreservingTube τ ∧ IsSeifertFramed τ ∧ Canon.IsSmoothTube τ ∧
        tubeCore τ = S' := by
    rintro χ hχ φ S S' hS rfl rfl
    have h := hχ.comp_isotopy φ
    exact ⟨tubeMap_comp_isotopy φ χ ▸ h.isOrientationPreservingTube, hS.homeomorph_comp _,
      tubeMap_comp_isotopy φ χ ▸ h.isSmoothTube, tubeCore_homeomorph_comp _ _⟩
  exact ⟨_, _, _, hψA.isTube.homeomorph_comp φ₁.sphereHomeomorph,
    hψC.turn.isTube.homeomorph_comp φ₂.sphereHomeomorph,
    hψ.isTube.homeomorph_comp φ.sphereHomeomorph,
    key hψA φ₁ hSA hcoreA hφ₁, key hψC.turn φ₂ (hψC.isSeifertFramed_turn hSC) hcoreB hφ₂,
    key hψ φ (hsplit.isSeifertFramed hSA (hψC.isSeifertFramed_turn hSC)) hcore hφ,
    _, _, hsplit.image φ₁.sphereHomeomorph φ₂.sphereHomeomorph φ.sphereHomeomorph⟩

end Knot

end Canon
