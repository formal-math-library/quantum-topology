import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Charts
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.StandardCharts
import Canon.Other.Proofs.Lemmas.FiniteType.ClasperClasp.SpaceExchange
import Canon.Other.Proofs.Lemmas.Manifold.BorromeanTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertTubeExists
import Canon.Other.Proofs.FiniteType.HomologySphere.FramedSurgery

/-!
# Tubes about the two circles of the clasp

The tube `tubeA δ` about the horizontal circle has real annulus in the horizontal plane, and the
half turn `flipLinear` carries it to a tube about the vertical circle. The exchange takes a
longitude of either tube to a meridian of a tube about the other circle.
-/

noncomputable section

open Complex Set Topology Function Module
open scoped Manifold ContDiff ComplexConjugate

namespace Canon.ClaspModel

open UnknotTube (V contDiff_coord)
open ClasperCharts (flipLinear flipLinear_apply)
open BorromeanTubes (squeeze norm_squeeze_lt injective_squeeze
  isLocalDiffeomorph_squeeze squeezeCoord contDiff_squeezeCoord hasFDerivAt_squeezeCoord
  diagonal det_diagonal)

/-- The half turn exchanges the two coordinates on the sphere. -/
lemma toPair_flipLinear (x : V) : toPair (flipLinear x) = (toPair x).swap := by
  have h : sq3 (flipLinear x) = sq3 x := by simp [sq3, flipLinear_apply]; ring
  simp only [toPair, h]
  simp [flipLinear_apply, Prod.swap]
  constructor <;> ring_nf

/-- The half turn of a projected point is the projection of the exchanged point. -/
lemma flipLinear_ofPair (q : ℂ × ℂ) : flipLinear (ofPair q) = ofPair q.swap := by
  have h : den q.swap = den q := by simp [den, add_comm]
  ext i
  fin_cases i <;> simp [flipLinear_apply, ofPair, h]
  ring

/-- The points of the open solid torus near its core. -/
def thinRim : Set (Circle × ℂ) := {q | ‖q.2‖ < 1 / 2}

/-- The points of space near the horizontal circle. -/
def nearA : Set V := {x | ‖(toPair x).2‖ < 1 / 2}

/-- The point of the sphere over a point of the thin solid torus. -/
def rim (q : Circle × ℂ) : ℂ × ℂ := ((√(1 - ‖q.2‖ ^ 2) : ℂ) * (q.1 : ℂ), q.2)

/-- The solid torus about the horizontal circle. -/
def circleTube (q : Circle × ℂ) : V := ofPair (rim q)

/-- The coordinates of the solid torus about the horizontal circle. -/
def circleCoord (x : V) : Circle × ℂ :=
  ((UnknotTube.tubeInv (UnknotTube.point (toPair x).1 0)).1, (toPair x).2)

/-- The direction of a nonzero number, as the solid torus reads it. -/
lemma coe_tubeInv_point {z : ℂ} (hz : z ≠ 0) :
    ((UnknotTube.tubeInv (UnknotTube.point z 0)).1 : ℂ) = ((‖z‖⁻¹ : ℝ) : ℂ) * z := by
  have h : UnknotTube.point z 0 ∈ UnknotTube.offAxis := by
    show UnknotTube.horiz _ ≠ 0
    simpa using hz
  have e : (UnknotTube.tubeInv (UnknotTube.point z 0)).1 = UnknotTube.angle ⟨_, h⟩ := dif_pos h
  rw [e]
  show ‖UnknotTube.horiz (UnknotTube.point z 0)‖⁻¹ • UnknotTube.horiz (UnknotTube.point z 0) = _
  rw [UnknotTube.horiz_point, Complex.real_smul]

/-- The thin solid torus stays away from the pole. -/
lemma rim_mem {q : Circle × ℂ} (hq : q ∈ thinRim) :
    rim q ∈ unitPairs ∧ rim q ≠ pole ∧ 0 < 1 - ‖q.2‖ ^ 2 := by
  have h0 : 0 < 1 - ‖q.2‖ ^ 2 := by
    have : ‖q.2‖ < 1 / 2 := hq
    nlinarith [norm_nonneg q.2]
  refine ⟨?_, fun e => ?_, h0⟩
  · simp only [rim, unitPairs, mem_ofPred_eq, normSq_eq_norm_sq, norm_mul, Circle.norm_coe,
      mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h0.le]
    ring
  · have h := congrArg (fun p : ℂ × ℂ => ‖p.2‖) e
    have := halfRoot_bounds.1
    simp [rim, pole, abs_of_pos (show (0 : ℝ) < halfRoot by linarith)] at h
    have hq' : ‖q.2‖ < 1 / 2 := hq
    linarith

/-- The projection undoes the stereographic projection on the thin solid torus. -/
lemma toPair_circleTube {q : Circle × ℂ} (hq : q ∈ thinRim) : toPair (circleTube q) = rim q :=
  toPair_ofPair (rim_mem hq).1 (rim_mem hq).2.1

/-- The coordinates undo the solid torus. -/
lemma circleCoord_circleTube {q : Circle × ℂ} (hq : q ∈ thinRim) :
    circleTube q ∈ nearA ∧ circleCoord (circleTube q) = q := by
  have h0 := Real.sqrt_pos.2 (rim_mem hq).2.2
  refine ⟨?_, Prod.ext (Circle.ext ?_) ?_⟩
  · show ‖(toPair (circleTube q)).2‖ < 1 / 2
    rw [toPair_circleTube hq]; exact hq
  · have hz : (rim q).1 ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 h0.ne') (Circle.coe_ne_zero _)
    show ((UnknotTube.tubeInv (UnknotTube.point (toPair (circleTube q)).1 0)).1 : ℂ) = _
    rw [toPair_circleTube hq, coe_tubeInv_point hz]
    simp only [rim, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg h0.le]
    rw [← mul_assoc, ← ofReal_mul, inv_mul_cancel₀ h0.ne', ofReal_one, one_mul]
  · simp [circleCoord, toPair_circleTube hq, rim]

/-- The solid torus covers the points near the horizontal circle. -/
lemma circleTube_circleCoord {x : V} (hx : x ∈ nearA) :
    circleCoord x ∈ thinRim ∧ (toPair x).1 ≠ 0 ∧ circleTube (circleCoord x) = x := by
  have hn := norm_toPair x
  have hw : ‖(toPair x).2‖ < 1 / 2 := hx
  have hz : (toPair x).1 ≠ 0 := fun e => by
    rw [e, norm_zero] at hn
    nlinarith [norm_nonneg (toPair x).2]
  refine ⟨hw, hz, ?_⟩
  conv_rhs => rw [← ofPair_toPair x]
  rw [circleTube]
  congr 1
  refine Prod.ext ?_ rfl
  simp only [rim, circleCoord, coe_tubeInv_point hz]
  rw [show 1 - ‖(toPair x).2‖ ^ 2 = ‖(toPair x).1‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _),
    ← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hz), ofReal_one, one_mul]

/-- The thin solid torus and the neighbourhood of the circle are open. -/
lemma isOpen_thinRim : IsOpen thinRim ∧ IsOpen nearA :=
  ⟨isOpen_lt (continuous_norm.comp continuous_snd) continuous_const,
    isOpen_lt (continuous_norm.comp (continuous_snd.comp contDiff_toPair.continuous))
      continuous_const⟩

/-- The solid torus is smooth on the thin part. -/
lemma contMDiffAt_circleTube {q : Circle × ℂ} (hq : q ∈ thinRim) :
    ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ circleTube q := by
  have : Fact (finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun c : Circle ↦ (c : ℂ)) :=
    contMDiff_coe_sphere (n := 1)
  obtain ⟨h1, h2, h0⟩ := rim_mem hq
  let g : ℂ × ℂ → V := fun p => ofPair ((√(1 - ‖p.2‖ ^ 2) : ℂ) * p.1, p.2)
  have hg : ContDiffAt ℝ ∞ g ((q.1 : ℂ), q.2) := by
    refine ContDiffAt.comp (g := ofPair)
      (f := fun p : ℂ × ℂ => ((√(1 - ‖p.2‖ ^ 2) : ℂ) * p.1, p.2)) ((q.1 : ℂ), q.2)
      (contDiffAt_ofPair (den_ne_zero h1 h2)) (ContDiffAt.prodMk ?_ contDiffAt_snd)
    exact (ofRealCLM.contDiff.contDiffAt.comp ((q.1 : ℂ), q.2) ((contDiffAt_const.sub
      ((contDiff_norm_sq ℝ).contDiffAt.comp ((q.1 : ℂ), q.2) contDiffAt_snd)).sqrt h0.ne')).mul
        contDiffAt_fst
  exact (hg.contMDiffAt.comp q
    (((hcoe.comp contMDiff_fst).prodMk_space contMDiff_snd) q) :)

/-- The coordinates are smooth near the circle. -/
lemma contMDiffAt_circleCoord {x : V} (hx : x ∈ nearA) :
    ContMDiffAt (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ circleCoord x := by
  have hz := (circleTube_circleCoord hx).2.1
  have hp : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ fun z : ℂ => UnknotTube.point z 0 :=
    (UnknotTube.contDiff_point.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun y => (toPair y).1) x :=
    (contDiff_fst.comp contDiff_toPair).contMDiff x
  have h2 := (UnknotTube.contMDiffAt_tubeInv (p := UnknotTube.point (toPair x).1 0)
    (by show UnknotTube.horiz _ ≠ 0; simpa using hz)).comp x ((hp _).comp x h1)
  exact (contMDiffAt_fst.comp x h2).prodMk ((contDiff_snd.comp contDiff_toPair).contMDiff x)

/-- The solid torus is a local diffeomorphism on the thin part. -/
lemma isLocalDiffeomorphAt_circleTube {q : Circle × ℂ} (hq : q ∈ thinRim) :
    IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ circleTube q :=
  ⟨{  toFun := circleTube
      invFun := circleCoord
      source := thinRim
      target := nearA
      map_source' := fun _ h => (circleCoord_circleTube h).1
      map_target' := fun _ h => (circleTube_circleCoord h).1
      left_inv' := fun _ h => (circleCoord_circleTube h).2
      right_inv' := fun _ h => (circleTube_circleCoord h).2.2
      open_source := isOpen_thinRim.1
      open_target := isOpen_thinRim.2
      contMDiffOn_toFun := fun _ h => (contMDiffAt_circleTube h).contMDiffWithinAt
      contMDiffOn_invFun := fun _ h => (contMDiffAt_circleCoord h).contMDiffWithinAt },
    hq, fun _ _ => rfl⟩

/-- The tube of thickness `δ` about the horizontal circle. -/
def tubeA (δ : ℝ) (p : Circle × ℂ) : V := circleTube (p.1, squeeze δ p.2)

section tubeA

variable {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4)

include hδ hδ'

/-- The tube lies in the thin part. -/
lemma mem_thinRim (p : Circle × ℂ) : (p.1, squeeze δ p.2) ∈ thinRim := by
  have := norm_squeeze_lt hδ p.2
  show ‖squeeze δ p.2‖ < 1 / 2
  linarith

/-- The tube is a local diffeomorphism. -/
lemma isLocalDiffeomorph_tubeA : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (tubeA δ) :=
  fun p => by
    have h₁ : IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
        (Prod.map id (squeeze δ)) (p.1, p.2) :=
      ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph p.1).prodMap
        (isLocalDiffeomorph_squeeze hδ.ne' p.2)
    exact h₁.comp _ _ (isLocalDiffeomorphAt_circleTube (mem_thinRim hδ hδ' p))

/-- The tube is an open embedding. -/
lemma isOpenEmbedding_tubeA : IsOpenEmbedding (tubeA δ) := by
  refine IsLocalHomeomorph.isOpenEmbedding_of_injective
    (isLocalDiffeomorph_tubeA hδ hδ').isLocalHomeomorph fun p q h => ?_
  have := congrArg circleCoord h
  simp only [tubeA, (circleCoord_circleTube (mem_thinRim hδ hδ' p)).2,
    (circleCoord_circleTube (mem_thinRim hδ hδ' q)).2, Prod.mk.injEq] at this
  exact Prod.ext this.1 (injective_squeeze hδ.ne' this.2)

/-- The image of the tube on the sphere. -/
lemma toPair_tubeA (p : Circle × ℂ) : toPair (tubeA δ p) = rim (p.1, squeeze δ p.2) :=
  toPair_circleTube (mem_thinRim hδ hδ' p)

/-- The tube stays near the circle. -/
lemma norm_snd_tubeA (p : Circle × ℂ) : ‖(toPair (tubeA δ p)).2‖ < δ := by
  rw [toPair_tubeA hδ hδ']; exact norm_squeeze_lt hδ p.2

/-- The core of the tube is the horizontal circle. -/
lemma coreCircle_tubeA : coreCircle (tubeA δ) = circleA := by
  ext x
  simp only [coreCircle, mem_range, circleA, mem_ofPred_eq]
  constructor
  · rintro ⟨z, rfl⟩
    simp [toPair_tubeA hδ hδ', rim, BorromeanTubes.squeeze_zero]
  · intro hx
    have hn : x ∈ nearA := by simp [nearA, hx]
    refine ⟨(circleCoord x).1, ?_⟩
    conv_rhs => rw [← (circleTube_circleCoord hn).2.2]
    simp [tubeA, BorromeanTubes.squeeze_zero, circleCoord, hx]

omit hδ hδ' in
/-- The real annulus of the tube lies in the horizontal plane. -/
lemma tubeA_ofReal_two (z : Circle) (t : ℝ) : tubeA δ (z, (t : ℂ)) 2 = 0 := by
  simp [tubeA, circleTube, ofPair, rim, squeeze, OpenPartialHomeomorph.univUnitBall_apply]

/-- The tube about the horizontal circle is oriented. -/
lemma isOrientedTube_tubeA : IsOrientedTube (standardOrientation 3) circleA (tubeA δ) := by
  have hl := isLocalDiffeomorph_tubeA hδ hδ'
  refine .of_preservesOrientationAt (isOpenEmbedding_tubeA hδ hδ') hl
    (coreCircle_tubeA hδ hδ') fun v => ?_
  have e : tubeA δ ∘ solidTorusCoord =
      (tubeA δ ∘ SolidTorus.cover) ∘ UnknotTube.splitEquiv := rfl
  have hcs : ContMDiff (𝓡 3) (𝓡 3) ∞ (tubeA δ ∘ solidTorusCoord) := by
    rw [e]
    exact (hl.contMDiff.comp SolidTorus.contMDiff_cover).comp
      (UnknotTube.splitEquiv : V →L[ℝ] ℝ × ℂ).contMDiff
  have hb : ∀ v, Bijective (differential (𝓡 3) (𝓡 3) (tubeA δ ∘ solidTorusCoord) v) := by
    intro v
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover
        (UnknotTube.splitEquiv v) :=
      SolidTorus.contMDiff_cover.mdifferentiableAt (by simp)
    have h2 := (hl (SolidTorus.cover (UnknotTube.splitEquiv v))).mdifferentiableAt (by simp)
    have h3 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) UnknotTube.splitEquiv v :=
      (UnknotTube.splitEquiv : V →L[ℝ] ℝ × ℂ).differentiableAt.mdifferentiableAt
    rw [e, differential_comp (h2.comp _ h1) h3, differential_comp h2 h1,
      ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
    refine ((bijective_differential (hl _) (by simp)).comp
      (SolidTorus.bijective_differential_cover _)).comp ?_
    rw [show differential (𝓡 3) 𝓘(ℝ, ℝ × ℂ) UnknotTube.splitEquiv v =
        (UnknotTube.splitEquiv : V →L[ℝ] ℝ × ℂ) from
      (UnknotTube.splitEquiv : V →L[ℝ] ℝ × ℂ).hasFDerivAt.hasMFDerivAt.mfderiv]
    exact UnknotTube.splitEquiv.bijective
  refine PreservesOrientationAt.of_isPreconnected (s := univ) isPreconnected_univ
    (fun y _ => (hcs y).of_le (by simp)) (fun y _ => hb y) (mem_univ (0 : V)) ?_ (mem_univ v)
  -- the derivative at the origin
  let s : V → ℝ := fun v => √(1 - (v 1 ^ 2 + v 2 ^ 2))
  let D : V → ℝ := fun v => 1 - halfRoot * (v 1 + s v * Real.cos (v 0))
  let G : V → V := fun v => !₂[halfRoot * (v 1 - s v * Real.cos (v 0)) * (D v)⁻¹,
    s v * Real.sin (v 0) * (D v)⁻¹, v 2 * (D v)⁻¹]
  have hG : tubeA δ ∘ solidTorusCoord = G ∘ squeezeCoord δ := by
    funext v
    have hs : squeeze δ (solidTorusCoord v).2 = ⟨squeezeCoord δ v 1, squeezeCoord δ v 2⟩ := by
      apply Complex.ext <;>
        simp [squeeze, squeezeCoord, solidTorusCoord, OpenPartialHomeomorph.univUnitBall_apply,
          ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] <;> simp [sq]
    have hn : ‖squeeze δ (solidTorusCoord v).2‖ ^ 2 =
        squeezeCoord δ v 1 ^ 2 + squeezeCoord δ v 2 ^ 2 := by
      rw [hs, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk]; ring
    have h0 : squeezeCoord δ v 0 = v 0 := by simp [squeezeCoord]
    ext i
    simp only [comp_apply, tubeA, circleTube, ofPair, den, rim, G, D, s]
    rw [hn, hs, h0]
    fin_cases i <;>
      simp [solidTorusCoord, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, div_eq_mul_inv]
  set c : ℝ := (1 - halfRoot)⁻¹ with hc
  set a : ℝ := halfRoot * (c - halfRoot * c ^ 2) with ha
  let L : V →L[ℝ] V := LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[a * v 1, c * v 0, c * v 2]
      map_add' := fun v w => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v => by ext i; fin_cases i <;> simp <;> ring }
  have hh := halfRoot_bounds
  have hc0 : 0 < c := inv_pos.2 (by linarith)
  have hco : ∀ i : Fin 3, HasFDerivAt (fun v : V => v i) (UnknotTube.coord i) (0 : V) :=
    fun i => (UnknotTube.coord i).hasFDerivAt
  have hs : HasFDerivAt s (0 : V →L[ℝ] ℝ) 0 :=
    (((((hco 1).pow 2).add ((hco 2).pow 2)).const_sub 1).sqrt (by simp)).congr_fderiv
      (by ext v; simp)
  have hcos : HasFDerivAt (fun v : V => Real.cos (v 0)) (0 : V →L[ℝ] ℝ) 0 :=
    ((hco 0).cos).congr_fderiv (by ext v; simp)
  have hsin : HasFDerivAt (fun v : V => Real.sin (v 0)) (UnknotTube.coord 0) 0 :=
    ((hco 0).sin).congr_fderiv (by ext v; simp)
  have hD : HasFDerivAt D (-halfRoot • UnknotTube.coord 1) 0 :=
    (((hco 1).add (hs.mul hcos)).const_mul halfRoot |>.const_sub 1).congr_fderiv
      (by ext v; simp)
  have hD0 : D 0 = 1 - halfRoot := by simp [D, s]
  have hI : HasFDerivAt (fun v => (D v)⁻¹) ((halfRoot * c ^ 2) • UnknotTube.coord 1) 0 :=
    ((hasDerivAt_inv (by rw [hD0]; linarith)).comp_hasFDerivAt (0 : V) hD).congr_fderiv
      (by ext v; simp [hD0, hc]; ring)
  have hd : HasFDerivAt G L 0 := by
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
    intro i
    rw [hasFDerivWithinAt_univ]
    fin_cases i
    · simp only [G]
      exact ((((hco 1).sub (hs.mul hcos)).const_mul halfRoot).mul hI).congr_fderiv
        (by ext v; simp [L, hD0, s, ← hc, ha]; ring)
    · simp only [G]
      exact ((hs.mul hsin).mul hI).congr_fderiv (by ext v; simp [L, hD0, s, ← hc, mul_comm])
    · simp only [G]
      exact ((hco 2).mul hI).congr_fderiv (by ext v; simp [L, hD0, ← hc])
  have hz : squeezeCoord δ 0 = 0 := by ext i; fin_cases i <;> simp [squeezeCoord]
  refine Canon.Clasper.preservesOrientationAt_affine (L := L.comp (diagonal δ)) ?_ ?_
  · rw [hG]
    exact (hz.symm ▸ hd).comp (0 : V) (hasFDerivAt_squeezeCoord δ)
  · rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, det_diagonal]
    refine mul_pos ?_ (sq_pos_of_pos hδ)
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
      Matrix.det_fin_three]
    have ha0 : a < 0 := by
      have : 1 < halfRoot * c := by rw [hc, ← div_eq_mul_inv, one_lt_div (by linarith)]; linarith
      rw [ha]
      nlinarith [mul_pos hc0 (sub_pos.2 this)]
    simp [L, LinearMap.toMatrix_apply]
    nlinarith [mul_pos hc0 hc0]

/-- The two tubes of the clasp are disjoint. -/
lemma disjoint_tubeA_flip : Disjoint (range (tubeA δ)) (range (flipLinear ∘ tubeA δ)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  have h1 := norm_snd_tubeA hδ hδ' p
  have h2 := norm_snd_tubeA hδ hδ' q
  have h3 := norm_toPair (tubeA δ p)
  rw [← hq, comp_apply, toPair_flipLinear] at h1 h3
  simp only [Prod.fst_swap, Prod.snd_swap] at h1 h3
  nlinarith [norm_nonneg (toPair (tubeA δ q)).1, norm_nonneg (toPair (tubeA δ q)).2]

end tubeA

/-- The half turn carries the horizontal circle onto the vertical one. -/
lemma flipLinear_image_circleA : flipLinear '' circleA = circleB := by
  ext x
  rw [ContinuousLinearEquiv.image_eq_preimage_symm, mem_preimage, circleA, circleB,
    mem_ofPred_eq, mem_ofPred_eq]
  conv_rhs => rw [← flipLinear.apply_symm_apply x, toPair_flipLinear]
  rfl

/-- The inversion of the circle factor. -/
def circleInv :
    (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ) where
  toFun p := (p.1⁻¹, p.2)
  invFun p := (p.1⁻¹, p.2)
  left_inv p := by simp
  right_inv p := by simp
  contMDiff_toFun := ((contMDiff_inv (𝓡 1) ∞).comp contMDiff_fst).prodMk contMDiff_snd
  contMDiff_invFun := ((contMDiff_inv (𝓡 1) ∞).comp contMDiff_fst).prodMk contMDiff_snd

/-- The inversion of the circle factor in coordinates. -/
lemma circleInv_apply (p : Circle × ℂ) : circleInv p = (p.1⁻¹, p.2) := rfl

/-- The new tube about the vertical circle. -/
def newTubeA (δ : ℝ) : Circle × ℂ → V := flipLinear ∘ tubeA δ ∘ discConj

/-- The new tube about the horizontal circle. -/
def newTubeB (δ : ℝ) : Circle × ℂ → V := tubeA δ ∘ circleInv

/-- The squeeze is multiplication by a positive number. -/
lemma squeeze_apply (δ : ℝ) (w : ℂ) :
    squeeze δ w = ((δ / √(1 + ‖w‖ ^ 2) : ℝ) : ℂ) * w := by
  simp [squeeze, OpenPartialHomeomorph.univUnitBall_apply, Complex.real_smul, div_eq_mul_inv]
  ring

/-- The exchange turns the longitudes of the two tubes into the meridians of the new tubes. -/
lemma spaceExchange_tubeA {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (z : Circle) {x : ℂ}
    (hx : x ≠ 0) :
    spaceExchange (tubeA δ (z, x)) = newTubeA δ (exchangeCircles (z, x)) ∧
      spaceExchange (flipLinear (tubeA δ (z, x))) = newTubeB δ (exchangeCircles (z, x)) := by
  have hs : 0 < ‖x‖ := norm_pos_iff.2 hx
  set c : ℝ := δ / √(1 + ‖x‖ ^ 2) with hc
  have hc0 : 0 < c := by positivity
  have hsq : squeeze δ x = (c : ℂ) * x := squeeze_apply δ x
  have hn : ‖squeeze δ x‖ = c * ‖x‖ := by
    rw [hsq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le]
  have hlt : c * ‖x‖ < 1 / 4 := hn ▸ (norm_squeeze_lt hδ x).trans_le hδ'
  set t : ℝ := c * ‖x‖ with ht
  have ht0 : 0 < t := mul_pos hc0 hs
  set r : ℝ := √(1 - t ^ 2) with hr
  have hr2 : r ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith)
  have hr0 : 0 < r := Real.sqrt_pos.2 (by nlinarith)
  set θ : Circle := Circle.exp x.arg with hθdef
  have hθ : x = (‖x‖ : ℂ) * (θ : ℂ) := by
    rw [hθdef, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  have hnz : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
  have hY : ∀ w : ℂ, ‖w‖ = 1 → squeeze δ ((‖x‖ : ℂ) * w) = (t : ℂ) * w ∧
      ‖squeeze δ ((‖x‖ : ℂ) * w)‖ = t := fun w hw => by
    have hw' : ‖(‖x‖ : ℂ) * w‖ = ‖x‖ := by simp [hw]
    have e : squeeze δ ((‖x‖ : ℂ) * w) = (t : ℂ) * w := by
      rw [squeeze_apply, hw', ← hc, ht, ofReal_mul, mul_assoc]
    exact ⟨e, by rw [e, norm_mul, hw, Complex.norm_real, Real.norm_of_nonneg ht0.le, mul_one]⟩
  have hA : toPair (tubeA δ (z, x)) = ((r : ℂ) * z, (t : ℂ) * θ) := by
    rw [toPair_tubeA hδ hδ', rim, hn, ← hr, hsq]
    conv_lhs => rw [hθ]
    rw [ht, ofReal_mul, mul_assoc]
  have hbias : ¬ ((r : ℂ) * z, (t : ℂ) * θ) ∈ turnRegion ∧
      ¬ ((t : ℂ) * θ, (r : ℂ) * z) ∈ turnRegion := by
    have key : 1 / 2 < (t ^ 2 - r ^ 2) ^ 2 := by rw [hr2]; nlinarith
    constructor <;> rintro ⟨-, -, h, -⟩ <;>
      simp only [bias, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        sq_abs] at h <;> nlinarith [sq_nonneg (tilt ((r : ℂ) * z, (t : ℂ) * θ)),
          sq_nonneg (tilt ((t : ℂ) * θ, (r : ℂ) * z))]
  have hnr : ‖(r : ℂ) * (z : ℂ)‖ = r := by simp [abs_of_pos hr0, hnz]
  have hnt : ‖(t : ℂ) * (θ : ℂ)‖ = t := by simp [abs_of_pos ht0, Circle.norm_coe θ]
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr0.ne'
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht0.ne'
  constructor
  · rw [spaceExchange, hA, exchange, turnPair, if_neg hbias.1]
    simp only [newTubeA, comp_apply, tubeA, circleTube]
    rw [flipLinear_ofPair]
    congr 1
    have hd : (discConj (exchangeCircles (z, x))) = (θ, (‖x‖ : ℂ) * conj (z : ℂ)) := by
      show (_, Complex.conjCLE _) = _
      simp [exchangeCircles, hθdef]
    rw [hd]
    obtain ⟨e1, e2⟩ := hY (conj (z : ℂ)) (by simp [hnz])
    simp only [rim, Prod.swap, flipPair, hnr, hnt, e2, ← hr]
    refine Prod.ext ?_ ?_ <;> simp only [e1, map_mul, conj_ofReal, ofReal_div] <;> field_simp
  · rw [spaceExchange, toPair_flipLinear, hA, Prod.swap_prod_mk, exchange, turnPair,
      if_neg hbias.2]
    simp only [newTubeB, comp_apply, tubeA, circleTube]
    congr 1
    have hd : (circleInv (exchangeCircles (z, x))) = (θ⁻¹, (‖x‖ : ℂ) * z) := by
      show (_, _) = _
      simp [exchangeCircles, hθdef]
    rw [hd]
    obtain ⟨e1, e2⟩ := hY (z : ℂ) hnz
    simp only [rim, flipPair, hnr, hnt, e2, ← hr]
    refine Prod.ext ?_ ?_ <;>
      simp only [e1, map_mul, conj_ofReal, ofReal_div, Circle.coe_inv_eq_conj] <;> field_simp

/-- The new tubes are smooth open embeddings, with cores the two circles. -/
lemma newTube_props {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    (IsOpenEmbedding (newTubeA δ) ∧
      IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (newTubeA δ) ∧
      coreCircle (newTubeA δ) = circleB) ∧
    IsOpenEmbedding (newTubeB δ) ∧
      IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (newTubeB δ) ∧
      coreCircle (newTubeB δ) = circleA := by
  have he := isOpenEmbedding_tubeA hδ hδ'
  have hl := isLocalDiffeomorph_tubeA hδ hδ'
  refine ⟨⟨flipLinear.toHomeomorph.isOpenEmbedding.comp
    (he.comp discConj.toHomeomorph.isOpenEmbedding), fun p =>
    ((discConj.isLocalDiffeomorph p).comp _ _ (hl _)).comp _ _
      (flipLinear.toDiffeomorph.isLocalDiffeomorph _), ?_⟩,
    he.comp circleInv.toHomeomorph.isOpenEmbedding, fun p =>
    (circleInv.isLocalDiffeomorph p).comp _ _ (hl _), ?_⟩
  · rw [← flipLinear_image_circleA, ← coreCircle_tubeA hδ hδ', coreCircle, coreCircle,
      ← range_comp]
    congr 1
    funext z
    rw [newTubeA, comp_apply, comp_apply, comp_apply,
      show discConj (z, (0 : ℂ)) = (z, 0) from Prod.ext rfl (map_zero Complex.conjCLE)]
  · rw [← coreCircle_tubeA hδ hδ', coreCircle, coreCircle]
    ext x
    constructor <;> rintro ⟨z, rfl⟩ <;> refine ⟨z⁻¹, ?_⟩ <;> simp [newTubeB, circleInv_apply]

/-- Inside a neighbourhood of the horizontal circle there is a thin tube about it. -/
lemma exists_tubeA_subset {U : Set V} (hU : IsOpen U) (hsub : circleA ⊆ U) :
    ∃ δ, 0 < δ ∧ δ ≤ 1 / 4 ∧ range (tubeA δ) ⊆ U := by
  have hopen : IsOpen (thinRim ∩ circleTube ⁻¹' U) :=
    ContinuousOn.isOpen_inter_preimage
      (fun q hq => (contMDiffAt_circleTube hq).continuousAt.continuousWithinAt)
      isOpen_thinRim.1 hU
  have hcore : (univ : Set Circle) ×ˢ ({0} : Set ℂ) ⊆ thinRim ∩ circleTube ⁻¹' U := by
    rintro ⟨z, w⟩ ⟨-, rfl : w = 0⟩
    refine ⟨by simp [thinRim], hsub ?_⟩
    have h : ((z, (0 : ℂ)) : Circle × ℂ) ∈ thinRim := by simp [thinRim]
    show (toPair (circleTube (z, 0))).2 = 0
    rw [toPair_circleTube h]; rfl
  obtain ⟨u, v, -, hv, hu', hv', huv⟩ := generalized_tube_lemma
    (isCompact_univ (X := Circle)) (isCompact_singleton (x := (0 : ℂ))) hopen hcore
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hv 0 (hv' rfl)
  refine ⟨min r (1 / 4), lt_min hr (by norm_num), min_le_right _ _, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact (huv (mk_mem_prod (hu' (mem_univ p.1)) (hball (mem_ball_zero_iff.2
    ((norm_squeeze_lt (lt_min hr (by norm_num)) p.2).trans_le (min_le_left _ _)))))).2

end Canon.ClaspModel

end
