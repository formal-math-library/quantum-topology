/-
Fields in the coordinates of the solid torus of a filling.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.SolidTorusDatum
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.CoreField
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.ParityNatural
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.RaisedField

/-!
# Fields around the core of a filling

In the coordinates of the solid torus of a filling a vector has a part along the core and one in
the disc.  The field along the filled end points at the core, the turn of its first circle has
constant parts along the core and around it, and the core field of coordinates of the solid torus
runs along the core in the sense of their turn about it.  So an outward field of the solid torus
which is this core field on the compact part has the signs of the one which runs along the core
only near it.

## Main definitions

* `SeibergWitten.TorsionSide.coreImage`: a vector given by its two parts.
* `SeibergWitten.TorsionSide.TorusFilling.coreOutward`: the field running along the core near it.

## Main results

* `SeibergWitten.TorsionSide.TorusFilling.exists_mfderiv_coreImage`: the filled end.
* `SeibergWitten.TorsionSide.TorusFilling.fieldSign_coreOutward`: the signs.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Bundle SeibergWitten.SolidTorus

noncomputable section

namespace SeibergWitten.TorsionSide

attribute [local instance] finrank_real_complex_fact'

/-- Two outward fields joined by fields without zeros have one sign in every closing. -/
theorem TorusManifold.Closing.fieldSign_eq_of_segment_Icc {M : TorusManifold} (κ : M.Closing)
    (Q Q' : M.OutwardField)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, (1 - s) • Q.toFun x + s • Q'.toFun x ≠ 0) :
    κ.fieldSign Q = κ.fieldSign Q' := by
  have hseg : ∀ {Y : TorusManifold} (X X' : Y.Field),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) Y.carrier)) →
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X' x⟩ : TangentBundle (𝓡 3) Y.carrier)) →
      (∀ (s : ℝ) x, (1 - s) • X x + s • X' x ≠ 0) → Y.closedParity X = Y.closedParity X' :=
    fun X X' => closedParity_eq_of_segment X X'
  set b := max Q.bound Q'.bound with hb
  rw [← κ.fieldSign_raise Q hseg b (le_max_left _ _),
    ← κ.fieldSign_raise Q' hseg b (le_max_right _ _), Closing.fieldSign, Closing.fieldSign]
  refine congrArg _ (closedParity_eq_of_segment_Icc _ _ (κ.contMDiff_capField _)
    (κ.contMDiff_capField _) fun s hs x => ?_)
  let R : M.OutwardField :=
    { toFun := fun x => (1 - s) • Q.toFun x + s • Q'.toFun x
      contMDiff := (contMDiff_const.smul_section Q.contMDiff).add_section
        (contMDiff_const.smul_section Q'.contMDiff)
      ne_zero := h s hs
      bound := b
      apply_torusEnd := fun i p hp => by
        rw [Q.apply_torusEnd i p ((le_max_left _ _).trans hp),
          Q'.apply_torusEnd i p ((le_max_right _ _).trans hp), ← add_smul, sub_add_cancel,
          one_smul] }
  rw [← κ.capField_combination (Q.raise b (le_max_left _ _)) (Q'.raise b (le_max_right _ _)) R
    rfl rfl s (fun _ => rfl) x]
  exact κ.capField_ne_zero _ x

section Image

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W]

/-- A vector of the solid torus: `a` along the core and `z` in the disc. -/
def coreVector (q : Circle × ℂ) (a : ℝ) (z : ℂ) : EuclideanSpace ℝ (Fin 1) × ℂ :=
  (a • @id (EuclideanSpace ℝ (Fin 1)) (circleDirection q.1), z)

/-- Its image. -/
def coreImage (S : Circle × ℂ → W) (q : Circle × ℂ) (a : ℝ) (z : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  mfderiv tubeModel (𝓡 3) S q (coreVector q a z)

variable {S : Circle × ℂ → W}

/-- Images add. -/
theorem coreImage_add (q : Circle × ℂ) (a a' : ℝ) (z z' : ℂ) :
    coreImage S q (a + a') (z + z') = coreImage S q a z + coreImage S q a' z' := by
  refine (congrArg (mfderiv tubeModel (𝓡 3) S q) ?_).trans (map_add _ _ _)
  exact Prod.ext (add_smul a a' _) rfl

/-- Images scale. -/
theorem coreImage_smul (q : Circle × ℂ) (c a : ℝ) (z : ℂ) :
    coreImage S q (c * a) (c • z) = c • coreImage S q a z := by
  refine (congrArg (mfderiv tubeModel (𝓡 3) S q) ?_).trans (map_smul _ c _)
  exact Prod.ext (mul_smul c a _) rfl

/-- The cut field along the core. -/
theorem mfderiv_coreField (χ : ℂ → ℝ) (q : Circle × ℂ) :
    (mfderiv tubeModel (𝓡 3) S q (coreField χ q) : EuclideanSpace ℝ (Fin 3)) =
      coreImage S q (χ q.2) 0 :=
  congrArg (mfderiv tubeModel (𝓡 3) S q) (Prod.ext rfl (smul_zero (χ q.2)))

/-- Combinations of images. -/
theorem coreImage_combination (q : Circle × ℂ) (c c' a a' : ℝ) (z z' : ℂ) :
    c • coreImage S q a z + c' • coreImage S q a' z' =
      coreImage S q (c * a + c' * a') (c • z + c' • z') := by
  rw [coreImage_add, coreImage_smul, coreImage_smul]

/-- Zero is the image of no part. -/
theorem coreImage_zero (q : Circle × ℂ) : coreImage S q 0 0 = 0 := by
  refine (congrArg (mfderiv tubeModel (𝓡 3) S q) ?_).trans (map_zero _)
  exact Prod.ext (zero_smul ℝ _) rfl

/-- An image without zero part has none. -/
theorem coreImage_ne_zero (hS : IsLocalDiffeomorph tubeModel (𝓡 3) ∞ S) (q : Circle × ℂ) {a : ℝ}
    {z : ℂ} (h : a ≠ 0 ∨ z ≠ 0) : coreImage S q a z ≠ 0 := fun h0 => by
  have h1 := ((hS q).mfderivToContinuousLinearEquiv (by simp)).injective
    (h0.trans (map_zero _).symm)
  rcases h with h | h
  · exact (smul_ne_zero_iff.2 ⟨h, circleDirection_ne_zero q.1⟩) (congrArg Prod.fst h1)
  · exact h (congrArg Prod.snd h1)

/-- Images compose. -/
theorem mfderiv_coreImage {V : Type*} [TopologicalSpace V]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) V] {G : W → V} {S' : Circle × ℂ → V}
    (h : G ∘ S = S') {q : Circle × ℂ} (hG : MDifferentiableAt (𝓡 3) (𝓡 3) G (S q))
    (hS : MDifferentiableAt tubeModel (𝓡 3) S q) (a : ℝ) (z : ℂ) :
    mfderiv (𝓡 3) (𝓡 3) G (S q) (coreImage S q a z) = coreImage S' q a z := by
  subst h
  rw [coreImage, coreImage, mfderiv_comp q hG hS]
  rfl

/-- **Velocities**: the image of the velocity of a curve which turns evenly along the core. -/
theorem mfderiv_eq_coreImage {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} {P : Type*} [TopologicalSpace P]
    [ChartedSpace H P] {c : P → W} {γ : ℝ → P} {p : P} {γ' : ℝ →L[ℝ] E'}
    (hγ : HasMFDerivAt 𝓘(ℝ) I γ (0 : ℝ) γ') (hp : γ 0 = p)
    (hc : MDifferentiableAt I (𝓡 3) c p) (hS : IsLocalDiffeomorph tubeModel (𝓡 3) ∞ S)
    {q : Circle × ℂ} {m : ℝ} {F : ℝ → ℂ} {F' : ℂ} (hF : HasDerivAt F F' 0) (h0 : F 0 = q.2)
    (h : ∀ x, c (γ x) = S (q.1 * Circle.exp (m * x), F x)) :
    (mfderiv I (𝓡 3) c p (γ' 1) : EuclideanSpace ℝ (Fin 3)) = coreImage S q m F' := by
  subst hp
  obtain ⟨b, w⟩ := q
  obtain rfl : F 0 = w := h0
  set L := mfderiv 𝓘(ℝ) (𝓡 1) (fun s : ℝ => b * Circle.exp s) (0 : ℝ)
  have hexp : HasMFDerivAt 𝓘(ℝ) (𝓡 1) (fun s : ℝ => b * Circle.exp s)
      ((fun x : ℝ => m * x) 0) L := by
    rw [show (fun x : ℝ => m * x) 0 = 0 from mul_zero m]
    exact ((contMDiff_const.mul contMDiff_circleExp).mdifferentiableAt
      (by simp : (∞ : ℕ∞ω) ≠ 0)).hasMFDerivAt
  have hlin : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun x : ℝ => m * x) (0 : ℝ)
      (m • ContinuousLinearMap.id ℝ ℝ) :=
    hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id (0 : ℝ)).const_mul m)
  have hδ := (hexp.comp (0 : ℝ) hlin).prodMk (hasMFDerivAt_iff_hasFDerivAt.2 hF.hasFDerivAt)
  have hS' : HasMFDerivAt tubeModel (𝓡 3) S ((fun x : ℝ => (b * Circle.exp (m * x), F x)) 0)
      (mfderiv tubeModel (𝓡 3) S (b, F 0)) := by
    rw [show ((fun x : ℝ => (b * Circle.exp (m * x), F x)) 0) = (b, F 0) by simp]
    exact ((hS _).mdifferentiableAt (by simp)).hasMFDerivAt
  have hl := hc.hasMFDerivAt.comp (0 : ℝ) hγ
  rw [show c ∘ γ = S ∘ fun x : ℝ => (b * Circle.exp (m * x), F x) from funext h] at hl
  refine (DFunLike.congr_fun (hasMFDerivAt_unique hl (hS'.comp (0 : ℝ) hδ)) (1 : ℝ)).trans ?_
  refine congrArg (mfderiv tubeModel (𝓡 3) S (b, F 0)) (Prod.ext ?_ (one_smul ℝ F'))
  exact map_smul L m (1 : ℝ)

end Image

namespace TorusFilling

variable {E M : TorusManifold} (f : TorusFilling E M)

/-- **The filled end in the coordinates of the solid torus**: it points at the core, and the turn
of its first circle has constant parts along the core and around it. -/
theorem exists_mfderiv_coreImage (hf : f.IsSlopeStandard) :
    ∃ m k : ℝ, (m ≠ 0 ∨ k ≠ 0) ∧ ∀ q : Circle × ℂ, q.2 ≠ 0 →
      ∃ p : Torus × ℝ, f.incl (E.torusEnd f.slot p) = f.solidTorus q ∧
        p.2 = -Real.log ‖q.2‖ ∧
        (mfderiv endModel (𝓡 3) (f.incl ∘ E.torusEnd f.slot) p (endDirection p) :
          EuclideanSpace ℝ (Fin 3)) = coreImage f.solidTorus q 0 (-q.2) ∧
        (mfderiv endModel (𝓡 3) (f.incl ∘ E.torusEnd f.slot) p
            (((circleDirection p.1.1, 0), 0) :
              (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ) :
          EuclideanSpace ℝ (Fin 3)) =
            coreImage f.solidTorus q m (k • (Complex.I * q.2)) := by
  obtain ⟨p, q, r, s, hdet, hf⟩ := hf
  have hdetR : (s : ℝ) * p - q * r = 1 := by exact_mod_cast hdet
  refine ⟨p, -r, ?_, fun w hw => ?_⟩
  · by_contra h
    push Not at h
    rw [neg_eq_zero] at h
    rw [h.1, h.2] at hdetR
    norm_num at hdetR
  obtain ⟨⟨⟨b₁, b₂⟩, t⟩, rfl⟩ := range_coreCoordinates.ge hw
  obtain ⟨x, rfl⟩ := Circle.exp_surjective b₁
  obtain ⟨y, rfl⟩ := Circle.exp_surjective b₂
  -- the coordinates of the end over a point
  have hrel : ∀ u v τ : ℝ,
      f.incl (E.torusEnd f.slot ((Circle.exp u, Circle.exp v), τ)) =
        f.solidTorus (coreCoordinates ((Circle.exp (p * u - q * v),
          Circle.exp (-r * u + s * v)), τ)) := fun u v τ => by
    rw [← hf ((Circle.exp (p * u - q * v), Circle.exp (-r * u + s * v)), τ),
      slopeDiffeomorph_exp]
    congr 4 <;> congr 1
    · linear_combination -(u : ℝ) * hdetR
    · linear_combination -(v : ℝ) * hdetR
  set u₀ : ℝ := q * y + s * x
  set v₀ : ℝ := p * y + r * x
  have hx : (p : ℝ) * u₀ - q * v₀ = x := by linear_combination x * hdetR
  have hy : -(r : ℝ) * u₀ + s * v₀ = y := by linear_combination y * hdetR
  have hd : ∀ τ, MDifferentiableAt endModel (𝓡 3) (f.incl ∘ E.torusEnd f.slot) τ := fun τ =>
    ((f.isLocalDiffeomorph_incl _).mdifferentiableAt (by simp)).comp τ
      ((E.isLocalDiffeomorph_torusEnd _ τ).mdifferentiableAt (by simp))
  have he : f.incl (E.torusEnd f.slot ((Circle.exp u₀, Circle.exp v₀), t)) =
      f.solidTorus (coreCoordinates ((Circle.exp x, Circle.exp y), t)) := by
    rw [hrel, hx, hy]
  refine ⟨((Circle.exp u₀, Circle.exp v₀), t), he, ?_, ?_, ?_⟩
  · rw [norm_snd_coreCoordinates, Real.log_exp, neg_neg]
  · have hγ : HasMFDerivAt 𝓘(ℝ) endModel
        (fun h : ℝ => ((Circle.exp u₀, Circle.exp v₀), t + h)) (0 : ℝ)
        ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)).prod
          (ContinuousLinearMap.id ℝ ℝ)) :=
      (hasMFDerivAt_const _ (0 : ℝ)).prodMk
        (hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id (0 : ℝ)).const_add t))
    refine mfderiv_eq_coreImage hγ (by rw [add_zero]) (hd _) f.isLocalDiffeomorph_solidTorus
      (F := fun h : ℝ => Real.exp (-h) • (coreCoordinates ((Circle.exp x, Circle.exp y), t)).2)
      ?_ (by simp) fun h => ?_
    · simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp).smul_const
        (coreCoordinates ((Circle.exp x, Circle.exp y), t)).2
    · show f.incl (E.torusEnd f.slot _) = _
      rw [hrel, hx, hy]
      refine congrArg f.solidTorus (Prod.ext (by simp [coreCoordinates]) ?_)
      show Real.exp (-(t + h)) • (Circle.exp y : ℂ) =
        Real.exp (-h) • Real.exp (-t) • (Circle.exp y : ℂ)
      rw [smul_smul, ← Real.exp_add]
      ring_nf
  · have hexp : HasMFDerivAt 𝓘(ℝ) (𝓡 1) (fun h : ℝ => Circle.exp u₀ * Circle.exp h) (0 : ℝ)
        (mfderiv 𝓘(ℝ) (𝓡 1) (fun h : ℝ => Circle.exp u₀ * Circle.exp h) (0 : ℝ)) :=
      ((contMDiff_const.mul contMDiff_circleExp).mdifferentiableAt
        (by simp : (∞ : ℕ∞ω) ≠ 0)).hasMFDerivAt
    have hγ := (hexp.prodMk (hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := 𝓡 1) (Circle.exp v₀)
      (0 : ℝ))).prodMk (hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, ℝ)) t (0 : ℝ))
    have hz : HasDerivAt (fun h : ℝ => ((-r * h : ℝ) : ℂ) * Complex.I) (-r * Complex.I) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-r : ℝ)).ofReal_comp.mul_const Complex.I
    have hF : HasDerivAt (fun h : ℝ => Complex.exp ((-r * h : ℝ) * Complex.I) *
        (coreCoordinates ((Circle.exp x, Circle.exp y), t)).2)
        ((-r : ℝ) • (Complex.I * (coreCoordinates ((Circle.exp x, Circle.exp y), t)).2)) 0 := by
      refine (hz.cexp.mul_const _).congr_deriv ?_
      simp [Complex.real_smul, mul_assoc]
    refine mfderiv_eq_coreImage hγ (by simp [Circle.exp_zero]) (hd _)
      f.isLocalDiffeomorph_solidTorus hF (by simp) fun h => ?_
    show f.incl (E.torusEnd f.slot ((Circle.exp u₀ * Circle.exp h, Circle.exp v₀), t)) = _
    rw [← Circle.exp_add, hrel]
    refine congrArg f.solidTorus (Prod.ext ?_ ?_)
    · show Circle.exp _ = Circle.exp x * Circle.exp _
      rw [← Circle.exp_add]
      congr 1
      linear_combination hx
    · show Real.exp (-t) • (Circle.exp _ : ℂ) = _ * (Real.exp (-t) • (Circle.exp y : ℂ))
      rw [show (-(r : ℝ) * (u₀ + h) + s * v₀) = -r * h + y by linear_combination hy,
        Circle.exp_add, Circle.coe_mul, mul_smul_comm, Circle.coe_exp (-r * h)]

/-- The end of the piece points away from the core. -/
theorem mfderiv_solidPiece_torusEnd (i : Fin f.solidPiece.numEnds) (p : Torus × ℝ) :
    (mfderiv endModel (𝓡 3) (f.solidPiece.torusEnd i) p (endDirection p) :
      EuclideanSpace ℝ (Fin 3)) =
        coreImage f.solidPieceMap (awayCoordinates p) 0 (awayCoordinates p).2 := by
  have hγ : HasMFDerivAt 𝓘(ℝ) endModel (fun h : ℝ => (p.1, p.2 + h)) (0 : ℝ)
      ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)).prod
        (ContinuousLinearMap.id ℝ ℝ)) :=
    (hasMFDerivAt_const _ (0 : ℝ)).prodMk
      (hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id (0 : ℝ)).const_add p.2))
  refine mfderiv_eq_coreImage hγ (by rw [add_zero])
    ((f.solidPiece.isLocalDiffeomorph_torusEnd i p).mdifferentiableAt (by simp))
    f.isLocalDiffeomorph_solidPieceMap
    (F := fun h : ℝ => Real.exp h • (awayCoordinates p).2) ?_ (by simp) fun h => ?_
  · simpa using ((hasDerivAt_id (0 : ℝ)).exp).smul_const (awayCoordinates p).2
  · refine congrArg f.solidPieceMap (Prod.ext ?_ ?_)
    · simp [awayCoordinates, coreCoordinates]
    · show Real.exp (- -(p.2 + h)) • ((torusReverse p.1).2 : ℂ) =
        Real.exp h • Real.exp (- -p.2) • ((torusReverse p.1).2 : ℂ)
      rw [smul_smul, ← Real.exp_add]
      ring_nf

variable {A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}

/-- **The core field runs along the core in the sense of the turn about it.** -/
theorem exists_capField_coreImage (hA : IsCapCoordinates A) {δ : ℤˣ}
    (hδ : 0 < ((δ : ℤ) : ℝ) * A (Pi.single 0 1) 0) (q : Circle × ℂ) :
    ∃ a z, 0 < ((δ : ℤ) : ℝ) * a ∧
      (f.capField A (f.solidPieceMap q) : EuclideanSpace ℝ (Fin 3)) =
        coreImage f.solidPieceMap q a z := by
  have hΦ := f.isSolidTorusCover_capCover hA
  obtain ⟨w, hw⟩ := hΦ.surjective (f.solidPieceMap q)
  have hq := f.bijective_solidPieceMap.1 hw
  set σ := capTwist A
  set c := 2 * Real.pi * A (Pi.single 0 1) 0 / capScale A
  set g : ℝ → ℝ := fun S => capDrift A * radialLog S
  subst hq
  -- the orbit of the core field through a point
  set γ : ℝ → Fin 3 → ℝ := fun h => ![w 0 + h,
    Real.cos (σ * h) * w 1 + Real.sin (σ * h) * w 2,
    -Real.sin (σ * h) * w 1 + Real.cos (σ * h) * w 2] with hγdef
  have hγ : HasDerivAt γ (frameField cigar σ 0 w : Fin 3 → ℝ) 0 := by
    have hc : HasDerivAt (fun h : ℝ => Real.cos (σ * h)) 0 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul σ).cos
    have hs : HasDerivAt (fun h : ℝ => Real.sin (σ * h)) σ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul σ).sin
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · simpa [γ, frameField] using (hasDerivAt_id (0 : ℝ)).const_add (w 0)
    · simpa [γ, frameField] using (hc.mul_const (w 1)).fun_add (hs.mul_const (w 2))
    · simpa [γ, frameField] using (hs.neg.mul_const (w 1)).fun_add (hc.mul_const (w 2))
  have hγ0 : γ 0 = w := by funext i; fin_cases i <;> simp [γ]
  have hS : ∀ h, coreDistSq (γ h) = coreDistSq w := fun h => by
    simp [coreDistSq, γ]
    linear_combination (w 1 ^ 2 + w 2 ^ 2) * Real.sin_sq_add_cos_sq (σ * h)
  set F : ℝ → ℂ := fun h =>
    (radialCover c (capExponent A) (capTurn A) (coreShear g (γ h))).2 with hFdef
  have hshear : ContDiff ℝ ∞ (coreShear g) :=
    contDiff_id.add ((ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℝ) 0).contDiff.comp
      ((contDiff_const.mul contDiff_radialLog).comp contDiff_coreDistSq))
  have hF : DifferentiableAt ℝ F 0 := by
    show DifferentiableAt ℝ (fun h =>
      discStretch (capExponent A) (planeSplit (capTurn A) (coreShear g (γ h))).2) 0
    exact (contDiff_discStretch.differentiable (by simp)).differentiableAt.comp (0 : ℝ)
      ((planeSplit (capTurn A)).differentiableAt.snd.comp (0 : ℝ)
        ((hshear.differentiable (by simp)).differentiableAt.comp (0 : ℝ) hγ.differentiableAt))
  refine ⟨c, deriv F 0, ?_, ?_⟩
  · rw [show ((δ : ℤ) : ℝ) * c =
      2 * Real.pi / capScale A * (((δ : ℤ) : ℝ) * A (Pi.single 0 1) 0) by
      simp only [c]; ring]
    exact mul_pos (div_pos Real.two_pi_pos hA.capScale_pos) hδ
  · rw [← hw]
    refine (hΦ.coverField_apply periodic_torusFrame_zero w).trans ?_
    refine Eq.trans (congrArg (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (f.capCover A) w)
      (one_smul ℝ (frameField cigar σ 0 w : Fin 3 → ℝ)).symm) ?_
    refine mfderiv_eq_coreImage
      (γ' := ContinuousLinearMap.toSpanSingleton ℝ (frameField cigar σ 0 w : Fin 3 → ℝ))
      (hasMFDerivAt_iff_hasFDerivAt.2 hγ.hasFDerivAt) hγ0 (hΦ.mdifferentiableAt w)
      f.isLocalDiffeomorph_solidPieceMap hF.hasDerivAt
      (by simp [hFdef, hγ0]) fun h => ?_
    refine congrArg f.solidPieceMap (Prod.ext ?_ rfl)
    show Circle.exp (c * (coreShear g (γ h) 0)) =
      Circle.exp (c * (coreShear g w 0)) * Circle.exp (c * h)
    rw [← Circle.exp_add]
    simp only [coreShear, Pi.add_apply, Pi.single_eq_same, hS]
    congr 1
    simp [γ]
    ring

/-- The cut-off of the field running along the core near it. -/
def coreBump : ContDiffBump (0 : ℂ) where
  rIn := Real.exp (-1) / 4
  rOut := Real.exp (-1) / 2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith [Real.exp_pos (-1 : ℝ)]

/-- The field which points away from the core and runs along it near it, on the solid torus. -/
private def coreAway (δ : ℤˣ) (q : Circle × ℂ) : TangentSpace tubeModel q :=
  radialField (fun _ => -1) q + coreField (fun w => ((δ : ℤ) : ℝ) * coreBump w) q

private theorem mfderiv_coreAway {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] {S : Circle × ℂ → W} (δ : ℤˣ) (q : Circle × ℂ) :
    (mfderiv tubeModel (𝓡 3) S q (coreAway δ q) : EuclideanSpace ℝ (Fin 3)) =
      coreImage S q (((δ : ℤ) : ℝ) * coreBump q.2) q.2 := by
  refine congrArg (mfderiv tubeModel (𝓡 3) S q) (Prod.ext (zero_add _) ?_)
  show -((-1 : ℝ) • q.2) + _ • (0 : ℂ) = q.2
  simp

private theorem pushFieldZero_coreAway (δ : ℤˣ) (q : Circle × ℂ) :
    (pushFieldZero (I := 𝓡 3) f.solidPieceMap (coreAway δ) (f.solidPieceMap q) :
      EuclideanSpace ℝ (Fin 3)) =
        coreImage f.solidPieceMap q (((δ : ℤ) : ℝ) * coreBump q.2) q.2 :=
  (pushFieldZero_apply f.bijective_solidPieceMap.1 _ q).trans (mfderiv_coreAway δ q)

/-- **The outward field of the solid torus which runs along the core near it**, in the sense
`δ`. -/
def coreOutward (δ : ℤˣ) : f.solidPiece.OutwardField where
  toFun := pushFieldZero f.solidPieceMap (coreAway δ)
  contMDiff := contMDiff_pushFieldZero_of_isClosed_image f.isLocalDiffeomorph_solidPieceMap
    f.bijective_solidPieceMap.1
    ((contMDiff_radialField contDiff_const).add_section
      (contMDiff_coreField (contDiff_const.mul coreBump.contDiff)))
    (K := univ) (by rw [image_univ, f.bijective_solidPieceMap.2.range_eq]; exact isClosed_univ)
    fun p hp => absurd (mem_univ p) hp
  ne_zero x := by
    obtain ⟨q, rfl⟩ := f.bijective_solidPieceMap.2 x
    intro h
    refine coreImage_ne_zero f.isLocalDiffeomorph_solidPieceMap q ?_
      ((f.pushFieldZero_coreAway δ q).symm.trans h)
    by_cases hq : q.2 = 0
    · refine Or.inl ?_
      rw [hq, coreBump.one_of_mem_closedBall (Metric.mem_closedBall_self coreBump.rIn_pos.le)]
      simp [Int.cast_eq_zero, Units.ne_zero]
    · exact Or.inr hq
  bound := -1
  apply_torusEnd i p hp := by
    refine (f.pushFieldZero_coreAway δ (awayCoordinates p)).trans ?_
    rw [f.mfderiv_solidPiece_torusEnd i p, coreBump.zero_of_le_dist, mul_zero]
    rw [dist_zero_right, norm_snd_awayCoordinates]
    show Real.exp (-1) / 2 ≤ _
    linarith [Real.exp_pos (-1 : ℝ), Real.exp_le_exp.2 hp]

/-- Its values. -/
theorem coreOutward_apply (δ : ℤˣ) (q : Circle × ℂ) :
    ((f.coreOutward δ).toFun (f.solidPieceMap q) : EuclideanSpace ℝ (Fin 3)) =
      coreImage f.solidPieceMap q (((δ : ℤ) : ℝ) * coreBump q.2) q.2 :=
  f.pushFieldZero_coreAway δ q

/-- **The signs of the field running along the core**: those of every outward field which is the
core field up to the exhaustion one and a combination of it and the direction along the end
beyond. -/
theorem fieldSign_coreOutward (hA : IsCapCoordinates A) {δ : ℤˣ}
    (hδ : 0 < ((δ : ℤ) : ℝ) * A (Pi.single 0 1) 0) {Q : f.solidPiece.OutwardField}
    (hlow : ∀ x, f.capExhaustion A x ≤ 1 → Q.toFun x = f.capField A x)
    (hhigh : ∀ i p, 1 < p.2 → ∃ c ∈ Icc (0 : ℝ) 1, Q.toFun (f.solidPiece.torusEnd i p) =
      (1 - c) • f.capField A (f.solidPiece.torusEnd i p) +
        c • mfderiv endModel (𝓡 3) (f.solidPiece.torusEnd i) p (endDirection p))
    (κ : f.solidPiece.Closing) : κ.fieldSign Q = κ.fieldSign (f.coreOutward δ) := by
  refine κ.fieldSign_eq_of_segment_Icc _ _ fun s hs x => ?_
  obtain ⟨q, rfl⟩ := f.bijective_solidPieceMap.2 x
  obtain ⟨a, z, ha, hu⟩ := f.exists_capField_coreImage hA hδ q
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  by_cases hx : f.capExhaustion A (f.solidPieceMap q) ≤ 1
  · rcases eq_or_ne s 1 with rfl | hs1
    · rw [sub_self, zero_smul, zero_add, one_smul]
      exact (f.coreOutward δ).ne_zero _
    intro h
    have h' : (1 - s) • coreImage f.solidPieceMap q a z +
        s • coreImage f.solidPieceMap q (((δ : ℤ) : ℝ) * coreBump q.2) q.2 = 0 :=
      (congrArg₂ (fun u v : EuclideanSpace ℝ (Fin 3) => (1 - s) • u + s • v)
        ((hlow _ hx).trans hu).symm (f.coreOutward_apply δ q).symm).trans h
    rw [coreImage_combination] at h'
    refine coreImage_ne_zero f.isLocalDiffeomorph_solidPieceMap q (Or.inl fun h0 => ?_) h'
    have hd : ((δ : ℤ) : ℝ) * ((δ : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or δ with rfl | rfl <;> norm_num
    have h1 : 0 < (1 - s) * (((δ : ℤ) : ℝ) * a) :=
      mul_pos (sub_pos.2 (lt_of_le_of_ne hs.2 hs1)) ha
    have h2 : 0 ≤ s * coreBump q.2 := mul_nonneg hs.1 coreBump.nonneg
    have h3 := congrArg (((δ : ℤ) : ℝ) * ·) h0
    simp only [mul_zero] at h3
    nlinarith
  · obtain ⟨y, hy, he⟩ := f.exists_endMap_of_capExhaustion_pos hA ⟨0, Nat.one_pos⟩
      (zero_lt_one.trans (not_le.1 hx))
    set p := torusCover (A y) with hp
    have hp2 : 1 < p.2 := by
      show 1 < A y 2
      rw [hA.apply_two, ← f.capExhaustion_endMap hA ⟨0, Nat.one_pos⟩ hy.le, he]
      exact not_le.1 hx
    obtain rfl : awayCoordinates p = q := f.bijective_solidPieceMap.1 he
    obtain ⟨c, hc, hQ⟩ := hhigh ⟨0, Nat.one_pos⟩ p hp2
    have hR : ((f.coreOutward δ).toFun (f.solidPieceMap (awayCoordinates p)) :
        EuclideanSpace ℝ (Fin 3)) =
          coreImage f.solidPieceMap (awayCoordinates p) 0 (awayCoordinates p).2 :=
      ((f.coreOutward δ).apply_torusEnd ⟨0, Nat.one_pos⟩ p
        (show (-1 : ℝ) ≤ p.2 by linarith)).trans (f.mfderiv_solidPiece_torusEnd _ p)
    have hQ' : (Q.toFun (f.solidPieceMap (awayCoordinates p)) : EuclideanSpace ℝ (Fin 3)) =
        coreImage f.solidPieceMap (awayCoordinates p) ((1 - c) * a + c * 0)
          ((1 - c) • z + c • (awayCoordinates p).2) :=
      (hQ.trans (congrArg₂ (fun u v : EuclideanSpace ℝ (Fin 3) => (1 - c) • u + c • v) hu
        (f.mfderiv_solidPiece_torusEnd _ p))).trans (coreImage_combination ..)
    intro h
    have h' := (congrArg₂ (fun u v : EuclideanSpace ℝ (Fin 3) => (1 - s) • u + s • v)
      hQ'.symm hR.symm).trans h
    rw [coreImage_combination] at h'
    refine coreImage_ne_zero f.isLocalDiffeomorph_solidPieceMap _ ?_ h'
    by_cases h0 : (1 - s) * (1 - c) = 0
    · refine Or.inr ?_
      rcases mul_eq_zero.1 h0 with h0 | h0
      · rw [h0, show s = 1 by linarith, zero_smul, zero_add, one_smul]
        exact snd_coreCoordinates_ne_zero _
      · rw [h0, show c = 1 by linarith, zero_smul, zero_add, one_smul, ← add_smul,
          sub_add_cancel, one_smul]
        exact snd_coreCoordinates_ne_zero _
    · refine Or.inl ?_
      rw [mul_zero, add_zero, mul_zero, add_zero, ← mul_assoc]
      exact mul_ne_zero h0 ha0

end TorusFilling

end SeibergWitten.TorsionSide

end
