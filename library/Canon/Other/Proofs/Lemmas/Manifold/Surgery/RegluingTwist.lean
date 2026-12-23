import Canon.Other.Proofs.Lemmas.Manifold.Open.Gluing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.AngleTwist
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FibreTurn
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SlamDunk

/-!
# Regluing by a twist is surgery

Let two 3-manifolds be glued along open sets, and let a tube in the overlap meet each level of its
normal coordinate, the imaginary part of the disc, in an annulus. Gluing again after a twist of
these annuli gives the result of surgery on the core of the tube, with framing one off the annulus.

## Main results

* `Canon.RegluingTwist.isFramedSurgery_regluing`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff ComplexConjugate

attribute [local instance] finrank_real_complex_fact'

namespace Canon.RegluingTwist

open AngleTwist
open BorromeanTubes (squeeze)
open UnknotTube (V)

/-- The twist of the levels of the tube in either sense. -/
def levelTwist (ε : ℤˣ) (x : ℂ) : Circle := annulusTwist x.re ^ (ε : ℤ)

/-- The turn which is trivial below the core and the twist above it. -/
def halfTwist (ε : ℤˣ) (x : ℂ) : Circle := angleTwist x ^ (ε : ℤ)

/-- The part of the disc outside which the half twist is trivial. -/
def lowerRegion : Set ℂ := {x | |x.re| ≤ 1 / 2 ∧ -(1 / 2) ≤ x.im}

/-- The part of the disc outside which the half twist is the twist of the levels. -/
def upperRegion : Set ℂ := {x | |x.re| ≤ 1 / 2 ∧ x.im ≤ 1}

/-- The knot along the core, framed one off the annulus. -/
def knotTube (ε : ℤˣ) (p : Circle × ℂ) : Circle × ℂ :=
  (p.1, squeeze (1 / 4) (p.2 * ((p.1 ^ (ε : ℤ) : Circle) : ℂ)))

/-- The identity or the conjugation of the disc, according to the sense of the twist. -/
def flip (ε : ℤˣ) : ℂ ≃L[ℝ] ℂ :=
  if ε = 1 then ContinuousLinearEquiv.refl ℝ ℂ else Complex.conjCLE

/-- The solid torus glued in by surgery on the knot. -/
def newTorus (ε : ℤˣ) (p : Circle × ℂ) : Circle × ℂ :=
  ((Circle.exp (Real.pi / 2) * p.1) ^ (-(ε : ℤ)), squeeze (1 / 4) ((p.1 : ℂ) * flip ε p.2))

/-- A power by a sign is a diffeomorphism of the circle. -/
def signPow (ε : ℤˣ) : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle where
  toFun z := z ^ (ε : ℤ)
  invFun z := z ^ (ε : ℤ)
  left_inv z := by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  right_inv z := by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  contMDiff_toFun := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simp only [Units.val_one, zpow_one]
      exact contMDiff_id
    · simpa using contMDiff_inv (𝓡 1) ∞
  contMDiff_invFun := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simp only [Units.val_one, zpow_one]
      exact contMDiff_id
    · simpa using contMDiff_inv (𝓡 1) ∞

/-- The disc turned by a power of the point of the circle. -/
def shear (ε : ℤˣ) : (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ) where
  toFun p := (p.1, p.2 * ((p.1 ^ (ε : ℤ) : Circle) : ℂ))
  invFun p := (p.1, p.2 * (((p.1 ^ (ε : ℤ))⁻¹ : Circle) : ℂ))
  left_inv p := by simp only [mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, mul_one]
  right_inv p := by simp only [mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, mul_one]
  contMDiff_toFun := contMDiff_fst.prodMk <|
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp (contMDiff_snd.prodMk_space
      ((contMDiff_coe_sphere (n := 1)).comp ((signPow ε).contMDiff.comp contMDiff_fst)))
  contMDiff_invFun := by
    have h : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 1) ∞
        fun p : Circle × ℂ => (p.1 ^ (ε : ℤ))⁻¹ :=
      (contMDiff_inv (𝓡 1) ∞).comp ((signPow ε).contMDiff.comp contMDiff_fst)
    exact contMDiff_fst.prodMk ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp
      (contMDiff_snd.prodMk_space ((contMDiff_coe_sphere (n := 1)).comp h)))

/-- The new solid torus before squeezing, as a diffeomorphism. -/
def newTorusChange (ε : ℤˣ) :
    (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ) where
  toFun p := ((Circle.exp (Real.pi / 2) * p.1) ^ (-(ε : ℤ)), (p.1 : ℂ) * flip ε p.2)
  invFun p := ((Circle.exp (Real.pi / 2))⁻¹ * p.1 ^ (-(ε : ℤ)),
    (flip ε).symm (((((Circle.exp (Real.pi / 2))⁻¹ * p.1 ^ (-(ε : ℤ)))⁻¹ : Circle) : ℂ) * p.2))
  left_inv p := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  right_inv p := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [← mul_assoc]
  contMDiff_toFun := by
    have h : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 1) ∞
        fun p : Circle × ℂ => (Circle.exp (Real.pi / 2) * p.1) ^ (-(ε : ℤ)) := by
      simp only [zpow_neg]
      exact (contMDiff_inv (𝓡 1) ∞).comp
        ((signPow ε).contMDiff.comp (contMDiff_const.mul contMDiff_fst))
    exact h.prodMk ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp
      (((contMDiff_coe_sphere (n := 1)).comp contMDiff_fst).prodMk_space
        ((flip ε).contDiff.contMDiff.comp contMDiff_snd)))
  contMDiff_invFun := by
    have h : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 1) ∞
        fun p : Circle × ℂ => (Circle.exp (Real.pi / 2))⁻¹ * p.1 ^ (-(ε : ℤ)) := by
      simp only [zpow_neg]
      exact contMDiff_const.mul
        ((contMDiff_inv (𝓡 1) ∞).comp ((signPow ε).contMDiff.comp contMDiff_fst))
    have hi : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 1) ∞
        fun p : Circle × ℂ => ((Circle.exp (Real.pi / 2))⁻¹ * p.1 ^ (-(ε : ℤ)))⁻¹ :=
      (contMDiff_inv (𝓡 1) ∞).comp h
    exact h.prodMk ((flip ε).symm.contDiff.contMDiff.comp
      ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp
        (((contMDiff_coe_sphere (n := 1)).comp hi).prodMk_space contMDiff_snd)))

/-- Squeezing each disc is a local diffeomorphism of the solid torus. -/
theorem isLocalDiffeomorphAt_squeezeDisc (q : Circle × ℂ) :
    IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      (fun p : Circle × ℂ => (p.1, squeeze (1 / 4) p.2)) q :=
  SlamDunk.isLocalDiffeomorphAt_prod (SlamDunk.isLocalDiffeomorphAt_circle_id _)
    (BorromeanTubes.isLocalDiffeomorph_squeeze (by norm_num) _)

/-- The knot tube is a local diffeomorphism of the solid torus. -/
theorem isLocalDiffeomorph_knotTube (ε : ℤˣ) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (knotTube ε) := fun p =>
  ((shear ε).isLocalDiffeomorph p).comp _ _ (isLocalDiffeomorphAt_squeezeDisc _)

/-- The new solid torus is a local diffeomorphism. -/
theorem isLocalDiffeomorph_newTorus (ε : ℤˣ) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (newTorus ε) := fun p =>
  ((newTorusChange ε).isLocalDiffeomorph p).comp _ _ (isLocalDiffeomorphAt_squeezeDisc _)

/-- The knot tube is injective. -/
theorem injective_knotTube (ε : ℤˣ) : Injective (knotTube ε) := fun _ _ h =>
  (shear ε).injective (Prod.ext (congrArg Prod.fst h :)
    (SlamDunk.injective_squeeze (congrArg Prod.snd h :)))

/-- The new solid torus is injective. -/
theorem injective_newTorus (ε : ℤˣ) : Injective (newTorus ε) := fun _ _ h =>
  (newTorusChange ε).injective (Prod.ext (congrArg Prod.fst h :)
    (SlamDunk.injective_squeeze (congrArg Prod.snd h :)))

/-- The shear in coordinates. -/
def shearCoord (ε : ℤˣ) (u : V) : V :=
  !₂[u 0, u 1 * Real.cos ((ε : ℤ) * u 0) - u 2 * Real.sin ((ε : ℤ) * u 0),
    u 1 * Real.sin ((ε : ℤ) * u 0) + u 2 * Real.cos ((ε : ℤ) * u 0)]

/-- At the origin the shear in coordinates has the identity as derivative. -/
theorem hasFDerivAt_shearCoord (ε : ℤˣ) :
    HasFDerivAt (shearCoord ε) (ContinuousLinearMap.id ℝ V) 0 := by
  have hc : ∀ i : Fin 3, HasFDerivAt (fun u : V => u i) (UnknotTube.coord i) 0 := fun i =>
    (UnknotTube.coord i).hasFDerivAt
  have ha := (hc 0).const_mul (((ε : ℤ) : ℝ))
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i
  · refine ((hc 0).congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun u => by simp [shearCoord])
    ext v; simp
  · refine ((((hc 1).mul ha.cos).sub ((hc 2).mul ha.sin)).congr_fderiv ?_).congr_of_eventuallyEq
      (.of_forall fun u => by simp [shearCoord])
    ext v; simp
  · refine ((((hc 1).mul ha.sin).add ((hc 2).mul ha.cos)).congr_fderiv ?_).congr_of_eventuallyEq
      (.of_forall fun u => by simp [shearCoord])
    ext v; simp

/-- Squeezing commutes with turning the disc. -/
theorem squeeze_mul_circle (w : ℂ) (z : Circle) :
    squeeze (1 / 4) (w * z) = squeeze (1 / 4) w * z := by
  simp [squeeze, OpenPartialHomeomorph.univUnitBall_apply, Complex.real_smul, mul_assoc,
    Circle.norm_coe]

/-- The framed knot in coordinates. -/
theorem knotTube_solidTorusCoord (ε : ℤˣ) (v : V) :
    knotTube ε (solidTorusCoord v) =
      solidTorusCoord (shearCoord ε (BorromeanTubes.squeezeCoord (1 / 4) v)) := by
  have h0 : BorromeanTubes.squeezeCoord (1 / 4) v 0 = v 0 := by
    simp [BorromeanTubes.squeezeCoord]
  have h : knotTube ε (solidTorusCoord v) = (Circle.exp (v 0),
      squeeze (1 / 4) ((⟨v 1, v 2⟩ : ℂ) * ((Circle.exp (v 0) ^ (ε : ℤ) : Circle) : ℂ))) := rfl
  rw [h, squeeze_mul_circle, SlamDunk.squeezeCoord_eq, ← Circle.exp_zsmul, zsmul_eq_mul,
    Circle.coe_exp]
  generalize BorromeanTubes.squeezeCoord (1 / 4) v = u at h0 ⊢
  refine Prod.ext (by simp [solidTorusCoord, shearCoord, h0]) ?_
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im] <;> simp [solidTorusCoord, shearCoord, h0]

/-- The unit complex number of a nonzero point. -/
theorem coe_exp_arg {z : ℂ} (hz : z ≠ 0) :
    (Circle.exp z.arg : ℂ) = (‖z‖ : ℂ)⁻¹ * z := by
  rw [eq_inv_mul_iff_mul_eq₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)), Circle.coe_exp,
    Complex.norm_mul_exp_arg_mul_I]

/-- The phase is multiplicative. -/
theorem exp_arg_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    Circle.exp (z * w).arg = Circle.exp z.arg * Circle.exp w.arg := by
  apply Circle.ext
  rw [Circle.coe_mul, coe_exp_arg hz, coe_exp_arg hw, coe_exp_arg (mul_ne_zero hz hw), norm_mul,
    Complex.ofReal_mul, mul_inv]
  ring

/-- Near the core the half twist carries the punctured knot tube to the new solid torus by the
exchange of circles. -/
theorem halfTwist_knotTube (ε : ℤˣ) (z : Circle) {x : ℂ} (hx : x ≠ 0) :
    ((knotTube ε (z, x)).1 * halfTwist ε (knotTube ε (z, x)).2, (knotTube ε (z, x)).2) =
      newTorus ε (exchangeCircles (z, x)) := by
  set u : Circle := z ^ (ε : ℤ)
  have hw : x * (u : ℂ) ≠ 0 := mul_ne_zero hx (Circle.coe_ne_zero _)
  have hflip : flip ε ((‖x‖ : ℂ) * z) = (‖x‖ : ℂ) * u := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [flip, u, ← Circle.coe_inv_eq_conj]
  have hsnd : squeeze (1 / 4) ((Circle.exp x.arg : ℂ) * flip ε ((‖x‖ : ℂ) * z)) =
      squeeze (1 / 4) (x * u) := by
    rw [hflip, ← mul_assoc, mul_comm (Circle.exp x.arg : ℂ), Circle.coe_exp,
      Complex.norm_mul_exp_arg_mul_I]
  refine Prod.ext ?_ hsnd.symm
  have hsq : squeeze (1 / 4) (x * u) =
      ((1 / 4 * (√(1 + ‖x * u‖ ^ 2))⁻¹ : ℝ) : ℂ) * (x * u) := by
    simp [squeeze, OpenPartialHomeomorph.univUnitBall_apply, Complex.real_smul, mul_assoc]
  have hpos : (0 : ℝ) < 1 / 4 * (√(1 + ‖x * u‖ ^ 2))⁻¹ := by positivity
  have hne : squeeze (1 / 4) (x * u) ≠ 0 := by
    rw [hsq]; exact mul_ne_zero (Complex.ofReal_ne_zero.2 hpos.ne') hw
  show z * halfTwist ε (squeeze (1 / 4) (x * u)) =
    (Circle.exp (Real.pi / 2) * Circle.exp x.arg) ^ (-(ε : ℤ))
  rw [halfTwist, angleTwist_of_norm_le hne (SlamDunk.norm_squeeze _).le, hsq, mul_left_comm,
    Complex.arg_real_mul _ hpos, exp_arg_mul Complex.I_ne_zero hw,
    exp_arg_mul hx (Circle.coe_ne_zero _), Complex.arg_I, Circle.exp_arg]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [u, mul_comm, mul_left_comm]

/-- Outside the lower region the half twist is trivial. -/
theorem halfTwist_of_notMem_lower (ε : ℤˣ) {x : ℂ} (hx : x ∉ lowerRegion) :
    halfTwist ε x = 1 := by
  simp only [lowerRegion, mem_ofPred_eq, not_and_or, not_le] at hx
  rcases hx with h | h
  · rw [halfTwist, angleTwist_of_abs_re h.le, one_zpow]
  · rw [halfTwist, angleTwist_of_im_le h.le, one_zpow]

/-- Outside the upper region the half twist is the twist of the levels. -/
theorem halfTwist_of_notMem_upper (ε : ℤˣ) {x : ℂ} (hx : x ∉ upperRegion) :
    halfTwist ε x = levelTwist ε x := by
  simp only [upperRegion, mem_ofPred_eq, not_and_or, not_le] at hx
  rcases hx with h | h
  · rw [halfTwist, levelTwist, angleTwist_of_abs_re h.le, annulusTwist_eq_one h.le]
  · rw [halfTwist, levelTwist, angleTwist_of_im_ge h.le]

/-- The half twist is smooth off the origin. -/
theorem contMDiffOn_halfTwist (ε : ℤˣ) :
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 1) ∞ (halfTwist ε) {0}ᶜ := fun x hx =>
  (((signPow ε).contMDiff _).comp x (contMDiffAt_angleTwist hx)).contMDiffWithinAt

section

variable {A B : Type*} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) A]
  [IsManifold (𝓡 3) ∞ A] [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) B]
  [IsManifold (𝓡 3) ∞ B]
  {oA : ManifoldOrientation (𝓡 3) A} {oB : ManifoldOrientation (𝓡 3) B}
  {Φ Φ' : PartialDiffeomorph (𝓡 3) (𝓡 3) B A ∞} {e : Circle × ℂ → A} {K : Set A}

/-- The comparison of the two glued manifolds: the half twist on the first piece. -/
def comparison (Φ Φ' : PartialDiffeomorph (𝓡 3) (𝓡 3) B A ∞) (e : Circle × ℂ → A) (ε : ℤˣ) :
    OpenGluing Φ → OpenGluing Φ'
  | .inl a => OpenGluing.left Φ' (fibreTurn e (halfTwist ε) a)
  | .inr b => OpenGluing.right Φ' b.1

omit [IsManifold (𝓡 3) ∞ A] [IsManifold (𝓡 3) ∞ B] in
/-- On the first piece the comparison is the half twist. -/
theorem comparison_left (ε : ℤˣ) (a : A) :
    comparison Φ Φ' e ε (OpenGluing.left Φ a) =
      OpenGluing.left Φ' (fibreTurn e (halfTwist ε) a) := rfl

omit [IsManifold (𝓡 3) ∞ A] [IsManifold (𝓡 3) ∞ B] in
/-- On the rest of the second piece the comparison is the inclusion. -/
theorem comparison_right (ε : ℤˣ) {b : B} (hb : b ∉ Φ.source) :
    comparison Φ Φ' e ε (OpenGluing.right Φ b) = OpenGluing.right Φ' b := by
  rw [OpenGluing.right_of_notMem hb]
  rfl

variable (ε : ℤˣ) (hsource : Φ'.source = Φ.source)
  (hmap : ∀ b ∈ Φ.source, Φ' b = fibreTurn e (levelTwist ε) (Φ b))
  (hΦ : ∀ b ∈ Φ.source, PreservesOrientationAt oB oA Φ b)
  (hΦ' : ∀ b ∈ Φ'.source, PreservesOrientationAt oB oA Φ' b)

omit [IsManifold (𝓡 3) ∞ A] [IsManifold (𝓡 3) ∞ B] in
include hsource in
/-- The comparison is a bijection. -/
theorem bijective_comparison (he : Injective e) : Bijective (comparison Φ Φ' e ε) := by
  have hinv : LeftInverse (fibreTurn e (halfTwist ε)⁻¹) (fibreTurn e (halfTwist ε)) := fun a => by
    rw [fibreTurn_fibreTurn he, mul_inv_cancel, fibreTurn_one he]
  have hinv' : RightInverse (fibreTurn e (halfTwist ε)⁻¹) (fibreTurn e (halfTwist ε)) := fun a => by
    rw [fibreTurn_fibreTurn he, inv_mul_cancel, fibreTurn_one he]
  constructor
  · intro m m' h
    obtain ⟨a, rfl⟩ | ⟨b, hb, rfl⟩ := OpenGluing.exists_left_or_right m <;>
      obtain ⟨a', rfl⟩ | ⟨b', hb', rfl⟩ := OpenGluing.exists_left_or_right m'
    · rw [comparison_left, comparison_left] at h
      rw [hinv.injective (OpenGluing.left_injective h)]
    · rw [comparison_left, comparison_right ε hb'] at h
      exact absurd (hsource ▸ (OpenGluing.left_eq_right_iff.1 h).1) hb'
    · rw [comparison_left, comparison_right ε hb] at h
      exact absurd (hsource ▸ (OpenGluing.left_eq_right_iff.1 h.symm).1) hb
    · rw [comparison_right ε hb, comparison_right ε hb'] at h
      rw [OpenGluing.right_injective h]
  · intro m
    obtain ⟨a, rfl⟩ | ⟨b, hb, rfl⟩ := OpenGluing.exists_left_or_right m
    · exact ⟨OpenGluing.left Φ (fibreTurn e (halfTwist ε)⁻¹ a), by rw [comparison_left, hinv' a]⟩
    · exact ⟨OpenGluing.right Φ b, comparison_right ε (hsource ▸ hb)⟩

include hsource hmap in
/-- Gluing again after the twist of the levels of a tube in the overlap is surgery on the core,
framed one off the level. The tube is closed in the first piece in the direction of its lower
end and in the second in that of its upper end. -/
theorem isFramedSurgery_regluing (he : IsOrientedTube oA K e)
    (hA : IsClosed (e '' (univ ×ˢ lowerRegion)))
    (hB : IsClosed (Φ.source ∩ Φ ⁻¹' (e '' (univ ×ˢ upperRegion)))) :
    IsFramedSurgery (OpenGluing.orientation hΦ) (OpenGluing.orientation hΦ')
      (fun _ : Unit => OpenGluing.left Φ ∘ e ∘ knotTube ε) := by
  have hinj := he.isOpenEmbedding.injective
  have hcore : ∀ m, m ∈ (⋃ _ : Unit, coreCircle (OpenGluing.left Φ ∘ e ∘ knotTube ε)) ↔
      ∃ z : Circle, OpenGluing.left Φ (e (z, 0)) = m := fun m => by
    simp [coreCircle, knotTube, BorromeanTubes.squeeze_zero]
  have hcore' : ∀ m, m ∈ (⋃ _ : Unit, coreCircle (OpenGluing.left Φ' ∘ e ∘ newTorus ε)) ↔
      ∃ z : Circle, OpenGluing.left Φ' (e (z, 0)) = m := fun m => by
    simp only [coreCircle, iUnion_const, mem_range, comp_apply, newTorus, map_zero, mul_zero,
      BorromeanTubes.squeeze_zero]
    refine ⟨fun ⟨z, hz⟩ => ⟨_, hz⟩, fun ⟨z, hz⟩ =>
      ⟨(Circle.exp (Real.pi / 2))⁻¹ * z ^ (-(ε : ℤ)), ?_⟩⟩
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simpa using hz
  -- the two charts at a point off the knot
  have hoff : ∀ a, OpenGluing.left Φ a ∈
      (⋃ _ : Unit, coreCircle (OpenGluing.left Φ ∘ e ∘ knotTube ε))ᶜ →
      ∀ q, e q = a → q.2 ∈ ({0}ᶜ : Set ℂ) := by
    rintro a ha q rfl (h0 : q.2 = 0)
    exact ha ((hcore _).2 ⟨q.1, by rw [← h0]⟩)
  have hld : ∀ a, (∀ q, e q = a → q.2 ∈ ({0}ᶜ : Set ℂ)) →
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fibreTurn e (halfTwist ε)) a ∧
        PreservesOrientationAt oA oA (fibreTurn e (halfTwist ε)) a := fun a ha =>
    ⟨isLocalDiffeomorphAt_fibreTurn he.isOpenEmbedding he.isLocalDiffeomorph hA
        (fun x hx => halfTwist_of_notMem_lower ε hx) isOpen_compl_singleton
        (contMDiffOn_halfTwist ε) ha,
      preservesOrientationAt_fibreTurn he.isOpenEmbedding he.isLocalDiffeomorph hA
        (fun x hx => halfTwist_of_notMem_lower ε hx) isOpen_compl_singleton
        (contMDiffOn_halfTwist ε) oA
        (isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) 0).2
        ⟨1, by simp, fun h => by simp [lowerRegion] at h; norm_num at h⟩ ha⟩
  have hright : ∀ b ∉ Φ.source, comparison Φ Φ' e ε ∘ OpenGluing.right Φ =ᶠ[𝓝 b]
      OpenGluing.right Φ' := by
    intro b hb
    filter_upwards [hB.isOpen_compl.mem_nhds fun h => hb h.1] with y hy
    by_cases hs : y ∈ Φ.source
    · rw [comp_apply, OpenGluing.right_of_mem hs, comparison_left,
        OpenGluing.right_of_mem (hsource ▸ hs), hmap y hs]
      refine congrArg _ ?_
      by_cases hr : Φ y ∈ range e
      · obtain ⟨q, hq⟩ := hr
        rw [← hq, fibreTurn_apply hinj, fibreTurn_apply hinj, halfTwist_of_notMem_upper ε
          fun h => hy ⟨hs, q, ⟨mem_univ _, h⟩, hq⟩]
      · rw [fibreTurn_of_notMem hr, fibreTurn_of_notMem hr]
    · exact comparison_right ε hs
  have hψ : ∀ m ∈ (⋃ _ : Unit, coreCircle (OpenGluing.left Φ ∘ e ∘ knotTube ε))ᶜ,
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (comparison Φ Φ' e ε) m ∧
        PreservesOrientationAt (OpenGluing.orientation hΦ) (OpenGluing.orientation hΦ')
          (comparison Φ Φ' e ε) m := by
    intro m hm
    obtain ⟨a, rfl⟩ | ⟨b, hb, rfl⟩ := OpenGluing.exists_left_or_right m
    · obtain ⟨hl, ho⟩ := hld a (hoff a hm)
      have h : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (comparison Φ Φ' e ε ∘ OpenGluing.left Φ) a :=
        hl.comp _ _ (OpenGluing.isLocalDiffeomorph_left _)
      have h' := (OpenGluing.isLocalDiffeomorph_left a).of_comp_right h
      refine ⟨h', PreservesOrientationAt.of_comp_right
        (OpenGluing.isOrientationPreserving_left hΦ a) ?_ (h'.mdifferentiableAt (by simp))
        ((OpenGluing.isLocalDiffeomorph_left a).mdifferentiableAt (by simp))⟩
      exact PreservesOrientationAt.comp (g := OpenGluing.left Φ')
        (OpenGluing.isOrientationPreserving_left hΦ' _) ho
        ((OpenGluing.isLocalDiffeomorph_left _).mdifferentiableAt (by simp))
        (hl.mdifferentiableAt (by simp))
    · have h' := (OpenGluing.isLocalDiffeomorph_right b).of_comp_right
        ((OpenGluing.isLocalDiffeomorph_right b).congr_of_eventuallyEq (hright b hb))
      refine ⟨h', PreservesOrientationAt.of_comp_right
        (OpenGluing.isOrientationPreserving_right hΦ b) ?_ (h'.mdifferentiableAt (by simp))
        ((OpenGluing.isLocalDiffeomorph_right b).mdifferentiableAt (by simp))⟩
      exact PreservesOrientationAt.congr (f := OpenGluing.right Φ')
        (OpenGluing.isOrientationPreserving_right hΦ' b) (hright b hb)
  refine ⟨fun _ => OpenGluing.left Φ' ∘ e ∘ newTorus ε, comparison Φ Φ' e ε,
    { link :=
        { tube := fun _ => ?_
          disjoint := fun i j h => absurd (Subsingleton.elim i j) h
          finite := inferInstance }
      newTube_isOpenEmbedding := fun _ => (OpenGluing.isOpenEmbedding_left).comp
        (he.isOpenEmbedding.comp (IsLocalHomeomorph.isOpenEmbedding_of_injective
          (isLocalDiffeomorph_newTorus ε).isLocalHomeomorph (injective_newTorus ε)))
      newTube_isLocalDiffeomorph := fun _ p => ((isLocalDiffeomorph_newTorus ε p).comp _ _
        (he.isLocalDiffeomorph _)).comp _ _ (OpenGluing.isLocalDiffeomorph_left _)
      newTube_disjoint := fun i j h => absurd (Subsingleton.elim i j) h
      contMDiffOn := fun p hp => (hψ p hp).1.contMDiffAt.contMDiffWithinAt
      injOn := (bijective_comparison ε hsource hinj).1.injOn
      image_compl := ?_
      orientation := fun p hp => (hψ p fun h => hp () (mem_iUnion.1 h).choose_spec).2
      gluing := fun _ z x hx => ?_ }⟩
  · have h := he.comp_of_subset (o₁ := OpenGluing.orientation hΦ) (subset_univ _)
      (OpenGluing.left_injective (Φ := Φ)).injOn
      (fun p _ => OpenGluing.isLocalDiffeomorph_left p)
      fun p _ => OpenGluing.isOrientationPreserving_left hΦ p
    exact SlamDunk.isOrientedTube_comp h (isLocalDiffeomorph_knotTube ε) (injective_knotTube ε)
      (L := shearCoord ε ∘ BorromeanTubes.squeezeCoord (1 / 4))
      (knotTube_solidTorusCoord ε)
      (((show BorromeanTubes.squeezeCoord (1 / 4) 0 = 0 by
          ext i; fin_cases i <;> simp [BorromeanTubes.squeezeCoord]).symm ▸
        hasFDerivAt_shearCoord ε).comp (0 : V) (BorromeanTubes.hasFDerivAt_squeezeCoord _))
      (by rw [ContinuousLinearMap.id_comp, BorromeanTubes.det_diagonal]; norm_num)
  · rw [image_compl_eq (bijective_comparison ε hsource hinj), compl_inj_iff]
    ext m
    simp only [mem_image, hcore, hcore']
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨z * halfTwist ε 0, by rw [comparison_left, fibreTurn_apply hinj]⟩
    · rintro ⟨z, rfl⟩
      exact ⟨_, ⟨z * (halfTwist ε 0)⁻¹, rfl⟩, by simp [comparison_left, fibreTurn_apply hinj]⟩
  · rw [comp_apply, comp_apply, comparison_left, fibreTurn_apply hinj, comp_apply, comp_apply]
    exact congrArg _ (congrArg e (halfTwist_knotTube ε z hx))

end

end Canon.RegluingTwist
