import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.CurledLoop
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.Handlebody

/-!
# Loops of the top level in the thickened twice-punctured disc

The level of the time `18 / 100` lies in the solid torus `|z₂| < 3/5`, so its points off the sides
have coordinates in the thickened twice-punctured disc. A link there made of an inner link and of
a loop with these coordinates goes to the union of the image of the inner link and the band of
the loop, up to a power of `-A³`.

## Main definitions

* `Canon.PretzelTwoThree.topRadius`: the radius of the level.
* `Canon.PretzelTwoThree.topDiscPoint`: the coordinates of a point of the level in the disc.
* `Canon.PretzelTwoThree.topAnnulusHeight`: its height on the annulus.

## Main results

* `Canon.PretzelTwoThree.topDiscPoint_eq`
* `Canon.PretzelTwoThree.mk_map_union_isFramingMultiple`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff Topology ComplexConjugate
open Canon.Skein (twicePuncturedDisc)
open Canon.Skein.TwicePuncturedDisc (discModel spaceToDisc discToSpace discRegion
  discToSpace_spaceToDisc)

namespace Canon.PretzelTwoThree

/-- The distance from the inner circle of the top level. -/
def topRadius : ℝ := knotRadius (18 / 100)

lemma topRadius_mem : topRadius ∈ Ioo (1 / 5 : ℝ) (3 / 5) := by
  have h1 := pi_gt_d2
  have h2 := pi_lt_d2
  have hs := sin_gt_sub_cube (x := π * (18 / 100)) (by positivity)
  have h3 : (π * (18 / 100)) ^ 3 ≤ (57 / 100 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hl := sin_lt (x := π * (18 / 100)) (by positivity)
  rw [topRadius, knotRadius]
  constructor <;> linarith

/-- The coordinates in the thickened disc of the point of the top level at the two angles. -/
def topDiscPoint (x : ℝ × ℝ) : (ℝ × ℝ) × ℝ := handlebodyInv (torusVector x.1 x.2 topRadius)

/-- The height on the annulus of a point of the top level. -/
def topAnnulusHeight (w : ℝ) : ℝ :=
  -(topRadius * cos (2 * π * w)) * (√(9 / 25 - (topRadius * sin (2 * π * w)) ^ 2))⁻¹

/-- The coordinates of a point of the top level: the angle round the annulus is `u` less the shift
of the chord at the height `r sin 2πw`. -/
theorem topDiscPoint_eq (x : ℝ × ℝ) :
    topDiscPoint x = (Complex.equivRealProdCLM (discCoordInv
      (-((annulusRadius (topAnnulusHeight x.2) : ℂ) *
      Complex.exp ((2 * π * (x.1 - chordShift (topRadius * sin (2 * π * x.2))) : ℝ) * Complex.I)))),
      (1 + 5 / 3 * (topRadius * sin (2 * π * x.2))) / 2) := by
  have hr := topRadius_mem
  have ha : 0 < √(1 - topRadius ^ 2) := sqrt_pos.2 (by nlinarith [hr.1, hr.2])
  set a := √(1 - topRadius ^ 2) with ha'
  have hz : Complex.equivRealProdCLM.symm (a * cos (2 * π * x.1), a * sin (2 * π * x.1)) =
      (a : ℂ) * Complex.exp ((2 * π * x.1 : ℝ) * Complex.I) := by
    apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im]
  have hn : ‖(a : ℂ) * Complex.exp ((2 * π * x.1 : ℝ) * Complex.I)‖ = a := by
    rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, Real.norm_of_nonneg ha.le,
      mul_one]
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have he : Complex.exp ((2 * π * x.1 : ℝ) * Complex.I) *
      conj (chordPhase (topRadius * sin (2 * π * x.2))) =
      Complex.exp
        ((2 * π * (x.1 - chordShift (topRadius * sin (2 * π * x.2))) : ℝ) * Complex.I) := by
    rw [chordPhase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [topDiscPoint, handlebodyInv, torusVector, PiLp.toLp_apply, Matrix.cons_val, ← ha', hz,
    hn]
  rw [← he, show -(topRadius * cos (2 * π * x.2)) *
      (√(9 / 25 - (topRadius * sin (2 * π * x.2)) ^ 2))⁻¹ = topAnnulusHeight x.2 from rfl]
  refine Prod.ext (congrArg (fun v => Complex.equivRealProdCLM (discCoordInv v)) ?_) rfl
  field_simp

variable {n : ℤ}

lemma torusVector_side_sq (u w : ℝ) :
    torusVector u w topRadius 2 ^ 2 + torusVector u w topRadius 3 ^ 2 = topRadius ^ 2 := by
  simp only [torusVector, PiLp.toLp_apply, Matrix.cons_val]
  linear_combination topRadius ^ 2 * cos_sq_add_sin_sq (2 * π * w)

lemma straightPoint_top (x : ℝ × ℝ) :
    (toSphereThree (straightPoint n (x.1, x.2, 18 / 100))).1 =
      torusVector x.1 x.2 topRadius := by
  rw [straightPoint, levelShear_top (by norm_num),
    coe_toSphereThree_torusPoint (knotRadius_sq_lt_one _)]
  rfl

/-- Off the sides a point of the top level has coordinates in the thickened disc. -/
theorem topDiscPoint_mem {x : ℝ × ℝ} (hx : IsSideFree x) : topDiscPoint x ∈ discRegion := by
  have hr := topRadius_mem
  have h : (straightPoint 0 (x.1, x.2, 18 / 100)) ∉ (modelKnot 0).1.image :=
    straightPoint_notMem (c := fun _ : ℝ => (x.1, x.2, 18 / 100)) (t := 0) (fun _ => hx)
      ⟨by norm_num, by norm_num⟩
  refine handlebodyInv_mem (torusVector_sq (by nlinarith [hr.1, hr.2])) ?_ fun e => h ?_
  · rw [torusVector_side_sq]
    nlinarith [hr.1, hr.2]
  have hs : toSphereThree (straightPoint 0 (x.1, x.2, 18 / 100)) ∈ (modelKnot 0).1.sphereImage := by
    refine (mem_sphereImage_modelKnot_iff ?_).2 ?_
    · rw [straightPoint_top, torusVector_side_sq]
      nlinarith [hr.1, hr.2]
    · rw [straightPoint_top]
      exact e
  obtain ⟨p, hp, hpe⟩ := hs
  exact toSphereThree_injective hpe ▸ hp

/-- The embedding takes the coordinates back to the point of the level. -/
theorem handlebodyEmbedding_topDiscPoint {x : ℝ × ℝ} (hx : IsSideFree x) :
    (handlebodyEmbedding n (spaceToDisc (topDiscPoint x))).1 =
      toSphereThree (straightPoint n (x.1, x.2, 18 / 100)) := by
  have hr := topRadius_mem
  refine Subtype.ext ?_
  rw [coe_handlebodyEmbedding, discToSpace_spaceToDisc (topDiscPoint_mem hx), straightPoint_top]
  refine handlebodyVector_handlebodyInv (torusVector_sq (by nlinarith [hr.1, hr.2])) ?_
  rw [torusVector_side_sq]
  nlinarith [hr.1, hr.2]

/-- A link of the disc made of an inner link and a loop in the coordinates of the top level goes
to the union of the image of the inner link and the band of the loop, up to a power of `-A³`. -/
theorem mk_map_union_isFramingMultiple {b : ℝ → ℝ × ℝ} (hb : ∀ t, IsSideFree (b t))
    {D D₀ : FramedLink discModel (twicePuncturedDisc × openUnitInterval)}
    (e : Fin D₀.numComponents ⊕ Fin 1 ≃ Fin D.numComponents)
    (h₀ : ∀ i t, D.curve (e (.inl i)) t = D₀.curve i t)
    (h₁ : ∀ t, D.curve (e (.inr 0)) t = spaceToDisc (topDiscPoint (b t)))
    {ν : FramedLink (𝓡 3) (modelKnot n).sphereComplement}
    (hν : IsStraightBand n ν (levelCurve (18 / 100) b))
    (hd : Disjoint (D₀.map (contMDiff_handlebodyEmbedding n) (injective_handlebodyEmbedding n)
      (isOrientationPreserving_handlebodyEmbedding n).injective_mfderiv).image ν.image)
    {R : Type*} [CommRing R] (A : Rˣ) :
    Skein.IsFramingMultiple (modelKnot n).complementOrientation R A
      (SkeinModule.mk (modelKnot n).complementOrientation R A
        ((D₀.map (contMDiff_handlebodyEmbedding n) (injective_handlebodyEmbedding n)
          (isOrientationPreserving_handlebodyEmbedding n).injective_mfderiv).union ν hd))
      (SkeinModule.mk (modelKnot n).complementOrientation R A
        (D.map (contMDiff_handlebodyEmbedding n) (injective_handlebodyEmbedding n)
          (isOrientationPreserving_handlebodyEmbedding n).injective_mfderiv)) := by
  have hE := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)
  have hn : ν.numComponents = 1 := hν.1
  let e' : Fin (D₀.numComponents + ν.numComponents) ≃ Fin D.numComponents :=
    (finSumFinEquiv.symm.trans ((Equiv.refl _).sumCongr (finCongr hn))).trans e
  have he₀ : ∀ i, e' (Fin.castAdd _ i) = e (.inl i) := fun i => by simp [e']
  have he₁ : ∀ i, e' (Fin.natAdd _ i) = e (.inr 0) := fun i => by
    simp [e', Subsingleton.elim (finCongr hn i) 0]
  refine Skein.mk_isFramingMultiple_of_turn hE (Skein.turnScalesClass _ _ (hE := hE)) _ _
    e' fun (j : Fin (D₀.numComponents + ν.numComponents)) t => ?_
  induction j using Fin.addCases with
  | left i =>
    show handlebodyEmbedding n (D.curve (e' (Fin.castAdd _ i)) t) = _
    rw [he₀, h₀]
    exact (congrArg Bundle.TotalSpace.proj (congrFun
      (Fin.append_left (fun k => ((D₀.map (contMDiff_handlebodyEmbedding n)
        (injective_handlebodyEmbedding n)
        (isOrientationPreserving_handlebodyEmbedding n).injective_mfderiv).band k))
          ν.band i) t)).symm
  | right i =>
    show handlebodyEmbedding n (D.curve (e' (Fin.natAdd _ i)) t) = _
    rw [he₁, h₁]
    refine (Subtype.ext ((handlebodyEmbedding_topDiscPoint (hb t)).trans
      (hν.coe_curve i t).symm)).trans ?_
    exact (congrArg Bundle.TotalSpace.proj (congrFun
      (Fin.append_right (fun k => ((D₀.map (contMDiff_handlebodyEmbedding n)
        (injective_handlebodyEmbedding n)
        (isOrientationPreserving_handlebodyEmbedding n).injective_mfderiv).band k))
          ν.band i) t)).symm

/-- A link of the disc lies inside the top level if its points have that distance there. -/
theorem sq_lt_of_mem_image_map
    {D₀ : FramedLink discModel (twicePuncturedDisc × openUnitInterval)}
    (h : ∀ p ∈ D₀.image, sideCoord (discToSpace p) ^ 2 + chordHeight (discToSpace p).2 ^ 2 <
      knotRadius (18 / 100) ^ 2) :
    ∀ p ∈ (D₀.map (contMDiff_handlebodyEmbedding n) (injective_handlebodyEmbedding n)
      (isOrientationPreserving_handlebodyEmbedding n).injective_mfderiv).image,
      (p.1.1 2) ^ 2 + (p.1.1 3) ^ 2 < knotRadius (18 / 100) ^ 2 := by
  rw [FramedLink.image_map]
  rintro _ ⟨p, hp, rfl⟩
  rw [coe_handlebodyEmbedding]
  exact h p hp

end Canon.PretzelTwoThree

end
