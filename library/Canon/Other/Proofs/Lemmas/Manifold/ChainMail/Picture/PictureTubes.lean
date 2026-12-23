import Canon.Other.Proofs.Lemmas.Knot.Framing.Gradient
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.Arc
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.OfOpenArcs
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.BlockArcsRegular
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.HeightCharts

/-!
# Tubes along the picture of the rings

A link made of the pictures of the rings lies on regular levels of the height and so has tubes
along these levels. Their framing, the velocity crossed with the gradient of the height, points to
the side of the blackboard field or up where the two are at right angles: the height falls
downwards on legs and arches and below the equator of a block, and on a meridian and on the arc
over the top of a block the link runs with the outside on the right.

## Main results

* `Canon.ChainMail.exists_pictureTubes`: the tubes, with the properties asked of a placement;
* `Canon.ChainMail.gradientFrame_legStrand`, `gradientFrame_archStrand`,
  `gradientFrame_pairMeridian`, `gradientFrame_coreArc`: how the framing points.
-/

open Set Real Filter InnerProductSpace
open scoped Topology ContDiff Gradient

noncomputable section

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace ChainMail

attribute [local instance high] instBEqOfDecidableEq

variable {V : Type} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V} [Nontrivial V]

omit [Nontrivial V] in
/-- The velocity of a link on a level is at right angles to the gradient of the height. -/
theorem inner_deriv_gradient_pictureHeight {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {c : ℝ} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (hy : γ t ∈ smoothRegion T)
    (hc : ∀ᶠ s in 𝓝 t, pictureHeight T (γ s) = c) :
    ⟪deriv γ t, ∇ (pictureHeight T) (γ t)⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_gradient_left]
  exact (((interior_subset hy).2.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    hγ.hasDerivAt).unique ((hasDerivAt_const t c).congr_of_eventuallyEq hc)

/-- The picture of a ring lies on its height. -/
theorem pictureHeight_of_mem_ring {c : T.Simplex 1 ⊕ T.Simplex 2}
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ pictureMap T '' {x | x.1 ∈ ring T c}) :
    pictureHeight T y = ringHeight T c ∧ y ∈ pictureDomain T := by
  obtain ⟨x, hx, rfl⟩ := hy
  have hb : ringHeight T c < 2 / 3 := by rcases c with e | s <;> norm_num [ringHeight]
  have hlev : x.1 ∈ levelSet T (ringHeight T c) := by
    rcases c with e | s
    · exact edgeRing_subset_levelSet e hx
    · exact triangleRing_subset_levelSet s hx
  have he : height x.1 = ringHeight T c := le_antisymm
    ((mem_lowSet_iff_cutHeight (by linarith) _).1 hlev.1)
    ((mem_highSet_iff_cutHeight (by linarith) _).1 hlev.2)
  exact ⟨(pictureHeight_pictureMap x).trans he, x, show height x.1 < 2 / 3 by linarith, rfl⟩

/-- **Tubes along the picture.** A link of the pictures of the rings, on which the height is
smooth and regular, has tubes along the levels as asked of a placement. -/
theorem exists_pictureTubes {L : Link} (comp : T.Simplex 1 ⊕ T.Simplex 2 ≃ Fin L.numComponents)
    (hcomp : ∀ c, range (L.curve (comp c)) = pictureMap T '' {x | x.1 ∈ ring T c})
    (hreg : ∀ y ∈ L.image, y ∈ smoothRegion T ∧ fderiv ℝ (pictureHeight T) y ≠ 0) :
    ∃ (hW : ∀ i, IsFraming (L.curve i) (gradientFrame (pictureHeight T) (L.curve i)))
      (tube : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)),
      L.HasTubeFramings tube
          (⟨L, fun i => gradientFrame (pictureHeight T) (L.curve i), hW⟩ :
            SpatialFramedLink).framingNumber ∧
        (∀ c, range (tube (comp c)) ⊆ pictureMap T ''
          {x | x.1 ∈ lowSet T (ringHeight T c + 1 / 25) ∧
            x.1 ∈ highSet T (ringHeight T c - 1 / 25)}) ∧
        (∀ c p x, pictureMap T x = tube (comp c) p →
          (x.1 ∈ lowSet T (ringHeight T c) ↔ p.2.im ≤ 0)) ∧
        ∀ c p x, pictureMap T x = tube (comp c) p →
          (x.1 ∈ highSet T (ringHeight T c) ↔ 0 ≤ p.2.im) := by
  have hmem : ∀ i t, L.curve i t ∈ L.image := fun i t => mem_iUnion.2 ⟨i, t, rfl⟩
  have hval : ∀ i t, pictureHeight T (L.curve i t) = ringHeight T (comp.symm i) := fun i t => by
    refine (pictureHeight_of_mem_ring ?_).1
    rw [← hcomp, Equiv.apply_symm_apply]
    exact mem_range_self t
  obtain ⟨hW, τ, hτ, hnear, hlow, hhigh, -⟩ := L.exists_levelTubes
    (contDiffOn_pictureHeight (T := T)) (isOpen_smoothRegion T) (fun i t => (hreg _ (hmem i t)).1)
    hval (fun i t => (hreg _ (hmem i t)).2) (η := 1 / 25) (by norm_num)
  have hb : ∀ c, ringHeight T c + 1 / 25 < 1 ∧ 1 / 2 ≤ ringHeight T c := fun c => by
    rcases c with e | s <;> norm_num [ringHeight]
  refine ⟨hW, τ, hτ, fun c => ?_, fun c p x e => ?_, fun c p x e => ?_⟩
  · rintro _ ⟨p, rfl⟩
    obtain ⟨hU, hη⟩ := hnear (comp c) p
    obtain ⟨x, -, ex⟩ := smoothRegion_subset hU
    rw [← ex, pictureHeight_pictureMap, Equiv.symm_apply_apply, abs_lt] at hη
    exact ⟨x, ⟨(mem_lowSet_iff_cutHeight (hb c).1 _).2 (show height x.1 ≤ _ by linarith),
      (mem_highSet_iff_cutHeight (by linarith [(hb c).1]) _).2
        (show _ ≤ height x.1 by linarith)⟩, ex⟩
  · rw [← hlow (comp c) p, ← e, pictureHeight_pictureMap, Equiv.symm_apply_apply,
      mem_lowSet_iff_cutHeight (by linarith [(hb c).1])]
    rfl
  · rw [← hhigh (comp c) p, ← e, pictureHeight_pictureMap, Equiv.symm_apply_apply,
      mem_highSet_iff_cutHeight (by linarith [(hb c).1])]
    rfl

/-! ### Legs, arches and meridians -/

omit [Nontrivial V] in
theorem strandDisc_part (m : Fin 3) :
    |(strandDisc m).1| < 1 / 8 ∧ |(strandDisc m).2| < 1 / 8 ∧ (strandDisc m).2 < 0 ∧
      0 < (strandDisc m).1 ^ 2 + (strandDisc m).2 ^ 2 :=
  ⟨(abs_strandDisc_le m).1.trans_lt (by norm_num), (abs_strandDisc_le m).2.trans_lt (by norm_num),
    strandDisc_props.2.2.2.2.1 m, by rw [strandDisc_props.2.2.2.2.2 m]; norm_num⟩

/-- On a leg strand the height falls downwards. -/
theorem regular_legStrand {z : T.Simplex 2 × Bool} {m : Fin 3} {h : ℝ}
    (hh : h ∈ legInterval (blockRow T) (capRow T) z m)
    (hy : legStrand strandDisc (blockRow T) (capRow T) z m h ∈ pictureDomain T) :
    legStrand strandDisc (blockRow T) (capRow T) z m h ∈ smoothRegion T ∧
      fderiv ℝ (pictureHeight T) (legStrand strandDisc (blockRow T) (capRow T) z m h)
        !₂[0, 0, 1] < 0 := by
  obtain ⟨hu, hv, hneg, h0⟩ := strandDisc_part m
  have hp : IsLegPart z h (strandDisc m).1 (strandDisc m).2 := ⟨hu, hv, hh.1, hh.2⟩
  refine ⟨legPoint_mem_smoothRegion hp h0 hy, ?_⟩
  have e := fderiv_pictureHeight_legPoint hp h0 hy 0 1
  simp only [mul_zero, mul_one, zero_add] at e
  rw [legStrand, e]
  exact div_neg_of_neg_of_pos (by linarith) (sqrt_pos.2 h0)

/-- On an arch strand the height falls downwards. -/
theorem regular_archStrand {z : T.Simplex 2 × Bool} {m : Fin 3} {t : ℝ} (ht : |t| < 3 / 2)
    (hy : archStrand strandDisc (capRow T) z m t ∈ pictureDomain T) :
    archStrand strandDisc (capRow T) z m t ∈ smoothRegion T ∧
      fderiv ℝ (pictureHeight T) (archStrand strandDisc (capRow T) z m t) !₂[0, 0, 1] < 0 := by
  obtain ⟨hu, hv, hneg, h0⟩ := strandDisc_part m
  refine ⟨archPoint_mem_smoothRegion hu hv ht h0 hy, ?_⟩
  rw [archStrand, fderiv_pictureHeight_archPoint hu hv ht h0 hy]
  exact div_neg_of_neg_of_pos (by linarith) (sqrt_pos.2 h0)

omit [Nontrivial V] in
/-- Where the height falls downwards the framing is never at right angles to the blackboard
field. -/
theorem inner_gradientFrame_pos {L : Link} {c : ℝ} {i : Fin L.numComponents} {u : ℝ}
    (hc : ∀ s, pictureHeight T (L.curve i s) = c) (hy : L.curve i u ∈ smoothRegion T)
    (h : fderiv ℝ (pictureHeight T) (L.curve i u) !₂[0, 0, 1] < 0) :
    0 < ⟪gradientFrame (pictureHeight T) (L.curve i) u, blackboardField (L.curve i) u⟫_ℝ := by
  rw [inner_gradientFrame_blackboardField (inner_deriv_gradient_pictureHeight
    ((L.smooth i).differentiable (by simp) u) hy (Eventually.of_forall hc))]
  exact mul_pos (neg_pos.2 h) (pow_pos (norm_pos_iff.2 (L.deriv_ne_zero i u)) 2)

/-- **On a leg the framing is never at right angles to the blackboard field.** -/
theorem gradientFrame_legStrand {L : Link} {c : ℝ} {i : Fin L.numComponents} {u : ℝ}
    (hc : ∀ s, pictureHeight T (L.curve i s) = c) {z : T.Simplex 2 × Bool} {m : Fin 3} {h : ℝ}
    (hh : h ∈ legInterval (blockRow T) (capRow T) z m)
    (e : L.curve i u = legStrand strandDisc (blockRow T) (capRow T) z m h)
    (hy : L.curve i u ∈ pictureDomain T) :
    0 < ⟪gradientFrame (pictureHeight T) (L.curve i) u, blackboardField (L.curve i) u⟫_ℝ := by
  obtain ⟨h₁, h₂⟩ := regular_legStrand hh (e ▸ hy)
  exact inner_gradientFrame_pos hc (e ▸ h₁) (e ▸ h₂)

/-- **On an arch the framing is never at right angles to the blackboard field.** -/
theorem gradientFrame_archStrand {L : Link} {c : ℝ} {i : Fin L.numComponents} {u : ℝ}
    (hc : ∀ s, pictureHeight T (L.curve i s) = c) {z : T.Simplex 2 × Bool} {m : Fin 3} {t : ℝ}
    (ht : |t| < 3 / 2) (e : L.curve i u = archStrand strandDisc (capRow T) z m t)
    (hy : L.curve i u ∈ pictureDomain T) :
    0 < ⟪gradientFrame (pictureHeight T) (L.curve i) u, blackboardField (L.curve i) u⟫_ℝ := by
  obtain ⟨h₁, h₂⟩ := regular_archStrand ht (e ▸ hy)
  exact inner_gradientFrame_pos hc (e ▸ h₁) (e ▸ h₂)

omit [Nontrivial V] in
theorem legScale_eq_one (z : T.Simplex 2 × Bool) {h : ℝ} (hh : 25 ≤ h) :
    legScale (blockRow T) z h = 1 := by
  rw [legScale, uprightShare, smoothTransition.one_of_one_le (by linarith)]
  ring

omit [Nontrivial V] in
theorem isLegPart_pairMeridian (s : T.Simplex 2) (θ : ℝ) :
    IsLegPart (s, true) (joinHeight (capRow T) + 3 / 40 * sin θ / 4) (3 / 40 * cos θ)
      (3 / 40 * sin θ) ∧ stepStart (capRow T).length < joinHeight (capRow T) + 3 / 40 * sin θ / 4 ∧
      0 < (3 / 40 * cos θ) ^ 2 + (3 / 40 * sin θ) ^ 2 := by
  have hu : |3 / 40 * cos θ| < 1 / 8 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 40)]
    nlinarith [abs_cos_le_one θ]
  have hv : |3 / 40 * sin θ| < 1 / 8 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 40)]
    nlinarith [abs_sin_le_one θ]
  obtain ⟨v0, v1⟩ := abs_lt.1 hv
  obtain ⟨r0, r1⟩ := archRadius_mem ((capRow T).idxOf (s, true)) hu.le
  obtain ⟨l0, l1⟩ := legHeight_one_mem (holeOf (blockRow T) (s, true)) hu.le
  have := twentyFive_le_stepStart (capRow T).length
  refine ⟨⟨hu, hv, ?_, ?_⟩, ?_, ?_⟩
  · simp only [joinHeight]; linarith
  · simp only [joinHeight, archHeight]; linarith
  · simp only [joinHeight]; linarith
  · nlinarith [sin_sq_add_cos_sq θ]

/-- The height on a meridian and its derivatives there. -/
theorem regular_pairMeridian {s : T.Simplex 2} {θ : ℝ}
    (hy : pairMeridian (capRow T) ((capRow T).idxOf (s, true)) θ ∈ pictureDomain T) :
    pairMeridian (capRow T) ((capRow T).idxOf (s, true)) θ ∈ smoothRegion T ∧
      fderiv ℝ (pictureHeight T) (pairMeridian (capRow T) ((capRow T).idxOf (s, true)) θ)
          !₂[1, 0, 0] = 8 * cos θ ∧
      fderiv ℝ (pictureHeight T) (pairMeridian (capRow T) ((capRow T).idxOf (s, true)) θ)
          !₂[0, 1, 0] = 0 ∧
      fderiv ℝ (pictureHeight T) (pairMeridian (capRow T) ((capRow T).idxOf (s, true)) θ)
          !₂[0, 0, 1] = 8 * sin θ := by
  rw [pairMeridian_eq_legPoint (blockRow_perm_capRow T)] at hy ⊢
  obtain ⟨hp, hh, h0⟩ := isLegPart_pairMeridian s θ
  have hr : √((3 / 40 * cos θ) ^ 2 + (3 / 40 * sin θ) ^ 2) = 3 / 40 := by
    rw [show (3 / 40 * cos θ) ^ 2 + (3 / 40 * sin θ) ^ 2 = (3 / 40) ^ 2 by
      linear_combination (9 / 1600 : ℝ) * sin_sq_add_cos_sq θ, sqrt_sq (by norm_num)]
  have e := fderiv_pictureHeight_legPoint hp h0 hy
  have hs := legScale_eq_one (T := T) (s, true)
    (h := joinHeight (capRow T) + 3 / 40 * sin θ / 4)
    (by linarith [twentyFive_le_stepStart (capRow T).length])
  refine ⟨legPoint_mem_smoothRegion hp h0 hy, ?_, fderiv_pictureHeight_legPoint_up hh hp h0 hy,
    ?_⟩
  · have e₁ := e 1 0
    rw [hs, one_mul, hr] at e₁
    rw [e₁]
    ring
  · have e₁ := e 0 1
    rw [mul_zero, hr] at e₁
    rw [e₁]
    ring

/-- **A meridian run backwards has the framing up at its silhouette.** -/
theorem gradientFrame_pairMeridian {L : Link} {c : ℝ} {i : Fin L.numComponents} {u : ℝ}
    (hc : ∀ s, pictureHeight T (L.curve i s) = c) {s : T.Simplex 2}
    (hrun : L.RunsAlong (pairMeridian (capRow T) ((capRow T).idxOf (s, true))) univ false) {θ : ℝ}
    (e : L.curve i u = pairMeridian (capRow T) ((capRow T).idxOf (s, true)) θ)
    (hy : L.curve i u ∈ pictureDomain T)
    (h0 : ⟪gradientFrame (pictureHeight T) (L.curve i) u, blackboardField (L.curve i) u⟫_ℝ = 0) :
    0 < gradientFrame (pictureHeight T) (L.curve i) u 2 := by
  obtain ⟨h₁, hx, hyy, hz⟩ := regular_pairMeridian (e ▸ hy)
  rw [inner_gradientFrame_blackboardField (inner_deriv_gradient_pictureHeight
    ((L.smooth i).differentiable (by simp) u) (e ▸ h₁) (Eventually.of_forall hc)), e, hz] at h0
  have hsin : sin θ = 0 := by
    rcases mul_eq_zero.1 h0 with h | h
    · linarith
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h)
        (norm_ne_zero_iff.2 (L.deriv_ne_zero i u))
  obtain ⟨r, hr, hd⟩ := hrun i u θ (mem_univ θ) e
  have hr' : r < 0 := by simpa using hr
  have h1 : HasDerivAt (fun θ => pairMeridian (capRow T) ((capRow T).idxOf (s, true)) θ)
      (deriv (pairMeridian (capRow T) ((capRow T).idxOf (s, true))) θ) θ :=
    ((contDiff_euclidean.2 fun j => by fin_cases j <;> simp [pairMeridian] <;> fun_prop :
      ContDiff ℝ ∞ (pairMeridian (capRow T) ((capRow T).idxOf (s, true)))).differentiable
        (by simp) θ).hasDerivAt
  have hd1 : deriv (pairMeridian (capRow T) ((capRow T).idxOf (s, true))) θ 1 =
      3 / 40 * cos θ / 4 := by
    have h := (PiLp.hasStrictFDerivAt_apply (𝕜 := ℝ) 2
      (f := pairMeridian (capRow T) ((capRow T).idxOf (s, true)) θ) (1 : Fin 3)
        ).hasFDerivAt.comp_hasDerivAt θ h1
    exact h.unique (((((hasDerivAt_sin θ).const_mul (3 / 40 : ℝ)).div_const 4).const_add
      (joinHeight (capRow T))).congr_of_eventuallyEq
        (Eventually.of_forall fun x => by simp [pairMeridian]))
  rw [gradientFrame_apply_two, e, hx, hyy, hd]
  simp only [PiLp.smul_apply, hd1, smul_eq_mul]
  have hc1 : cos θ ^ 2 = 1 := by
    linear_combination sin_sq_add_cos_sq θ - sin θ * hsin
  nlinarith

/-! ### The arcs of the blocks -/

omit [Nontrivial V] in
/-- On the equator the arc on top runs across: clockwise about the middle of the block. -/
theorem cross_coreArc_pos (b : Bool) {τ : ℝ} (hz : coreArc b 5 τ 2 = 0) :
    0 < deriv (coreArc b 5) τ 0 * coreArc b 5 τ 1 - deriv (coreArc b 5) τ 1 * coreArc b 5 τ 0 := by
  have hF : 0 < blockGauge (coreArc b 5 τ) := by rw [blockGauge_coreArc]; norm_num
  obtain ⟨k, -, ek⟩ := exists_fderiv_blockGauge_up hF
  rw [hz, mul_zero] at ek
  have hs := coreArc_silhouette b ek
  have hq := fderiv_blockGauge_self hF
  have hv : fderiv ℝ blockGauge (coreArc b 5 τ) (deriv (coreArc b 5) τ) = 0 :=
    (((contDiffAt_blockGauge hF).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt τ
      ((contDiff_coreArc b 5).differentiable (by simp) τ).hasDerivAt).unique
        ((hasDerivAt_const τ (1 / 2 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun t => blockGauge_coreArc b 5 t))
  rw [blockGauge_coreArc] at hq
  set q := coreArc b 5 τ
  set v := deriv (coreArc b 5) τ
  set D := fderiv ℝ blockGauge q
  have hcoord : ∀ w : E3, D w = w 0 * D (EuclideanSpace.single 0 1) +
      w 1 * D (EuclideanSpace.single 1 1) := fun w => by
    conv_lhs => rw [show w = w 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      w 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      w 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) by ext j; fin_cases j <;> simp]
    simp [ek]
  rw [hcoord] at hq hv
  have key : (v 0 * D (EuclideanSpace.single 1 1) - v 1 * D (EuclideanSpace.single 0 1)) *
      (v 0 * q 1 - v 1 * q 0) = (v 0 ^ 2 + v 1 ^ 2) * (1 / 2) := by
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * hq - (v 0 * q 0 + v 1 * q 1) * hv
  have hvpos : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    by_contra! h
    have a0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have a1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    rw [a0, a1] at hs
    simp at hs
  exact (mul_pos_iff_of_pos_left hs).1 (key ▸ by positivity)

/-- The vertical derivative in a block is that of the gauge of the block. -/
theorem regular_coreArc {t : T.Simplex 3} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : ∀ᶠ q' in 𝓝 q, IsModelPoint q') (hpos : 0 < blockGauge q)
    (hy : !₂[16 * (4 * (tetPlace T t : ℝ) + 3 / 2), 0, 0] + upturn q ∈ pictureDomain T) :
    fderiv ℝ (pictureHeight T) (!₂[16 * (4 * (tetPlace T t : ℝ) + 3 / 2), 0, 0] + upturn q)
      !₂[0, 0, 1] = fderiv ℝ blockGauge q (EuclideanSpace.single 2 1) := by
  rw [(fderiv_pictureHeight_upturn hq hpos hy).1]
  congr 1
  ext j
  fin_cases j <;> simp

omit [Nontrivial V] in
/-- The plane part of the derivative of the turn is a linear map of determinant two. -/
theorem cross_fderiv_upturn (q a b : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ upturn q a 0 * fderiv ℝ upturn q b 1 - fderiv ℝ upturn q a 1 * fderiv ℝ upturn q b 0 =
      2 * (a 0 * b 1 - a 1 * b 0) := by
  set k := 3 * deriv smoothAbs (q 0 + q 1)
  have hd : ∀ w : E3, fderiv ℝ upturn q w 0 = w 0 + w 1 ∧
      fderiv ℝ upturn q w 1 = w 1 - w 0 + k * (w 0 + w 1) := fun w => by
    have hl : HasDerivAt (fun ε : ℝ => q + ε • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add q
    have h := (contDiff_upturn.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl
      (by simp)
    have hi : ∀ j : Fin 3, HasDerivAt (fun ε : ℝ => upturn (q + ε • w) j)
        (fderiv ℝ upturn q w j) 0 := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt 0 h
    have hx : ∀ j : Fin 3, HasDerivAt (fun ε : ℝ => q j + ε * w j) (w j) 0 := fun j => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w j)).const_add (q j)
    refine ⟨(hi 0).unique (((hx 0).add (hx 1)).congr_of_eventuallyEq
      (Eventually.of_forall fun ε => by simp [upturn])), (hi 1).unique ?_⟩
    refine (((hx 1).sub (hx 0)).add (((contDiff_smoothAbs.differentiable (by simp)
      (q 0 + q 1)).hasDerivAt.comp_of_eq 0 ((hx 0).add (hx 1)) (by simp)).const_mul 3)
      ).congr_of_eventuallyEq (Eventually.of_forall fun ε => by simp [upturn])
      |>.congr_deriv ?_
    simp only [k]
    ring
  rw [(hd a).1, (hd a).2, (hd b).1, (hd b).2]
  ring

/-- **In a block the framing keeps to its side of the blackboard field, or is up at the
silhouette of the arc on top.** -/
theorem gradientFrame_coreArc {L : Link} {c : ℝ} {i : Fin L.numComponents} {u : ℝ}
    (hc : ∀ s, pictureHeight T (L.curve i s) = c) {t : T.Simplex 3} {n : Fin 6} {d : Bool}
    (hd : n = 5 → d = true) {I : Set ℝ} (hI : IsOpen I)
    (hrun : L.RunsAlong (fun τ => !₂[16 * (4 * (tetPlace T t : ℝ) + 3 / 2), 0, 0] +
      upturn (coreArc (isPositive T t) n τ)) I d)
    (hsub : (fun τ => !₂[16 * (4 * (tetPlace T t : ℝ) + 3 / 2), 0, 0] +
      upturn (coreArc (isPositive T t) n τ)) '' I ⊆ L.image)
    (hmodel : ∀ τ ∈ I, ∀ᶠ q in 𝓝 (coreArc (isPositive T t) n τ), IsModelPoint q)
    (hdom : L.image ⊆ pictureDomain T) {τ : ℝ} (hτ : τ ∈ I)
    (e : L.curve i u = !₂[16 * (4 * (tetPlace T t : ℝ) + 3 / 2), 0, 0] +
      upturn (coreArc (isPositive T t) n τ))
    (h0 : ⟪gradientFrame (pictureHeight T) (L.curve i) u, blackboardField (L.curve i) u⟫_ℝ = 0) :
    0 < gradientFrame (pictureHeight T) (L.curve i) u 2 ∨ ∀ᶠ s in 𝓝 u,
      0 ≤ ⟪gradientFrame (pictureHeight T) (L.curve i) s, blackboardField (L.curve i) s⟫_ℝ := by
  set b := isPositive T t
  set C : E3 := !₂[16 * (4 * (tetPlace T t : ℝ) + 3 / 2), 0, 0]
  set δ := fun τ => C + upturn (coreArc b n τ) with hδ
  have hg : ∀ τ, 0 < blockGauge (coreArc b n τ) := fun τ => by
    rw [blockGauge_coreArc]; norm_num
  have horth : ∀ s, L.curve i s ∈ smoothRegion T →
      ⟪deriv (L.curve i) s, ∇ (pictureHeight T) (L.curve i s)⟫_ℝ = 0 := fun s hs =>
    inner_deriv_gradient_pictureHeight ((L.smooth i).differentiable (by simp) s) hs
      (Eventually.of_forall hc)
  have hγ : ContDiff ℝ ∞ δ :=
    contDiff_const.add (contDiff_upturn.comp (contDiff_coreArc b n))
  have hdir : ∀ i' u' τ', τ' ∈ I → L.curve i' u' = δ τ' →
      deriv δ τ' ≠ 0 := fun i' u' τ' hτ' e' h => by
    obtain ⟨r, -, hr⟩ := hrun i' u' τ' hτ' e'
    rw [h, smul_zero] at hr
    exact L.deriv_ne_zero i' u' hr
  by_cases hn : n = 5
  · left
    subst hn
    have hdt := hd rfl
    subst hdt
    have hin : δ τ ∈ pictureDomain T := hdom (hsub ⟨τ, hτ, rfl⟩)
    have hmem : L.curve i u ∈ smoothRegion T := e ▸ upturn_mem_smoothRegion (hmodel τ hτ) (hg τ) hin
    obtain ⟨k, hk, ek⟩ := exists_fderiv_blockGauge_up (hg τ)
    rw [← regular_coreArc (hmodel τ hτ) (hg τ) hin] at ek
    rw [inner_gradientFrame_blackboardField (horth u hmem), e, ek] at h0
    have hz : coreArc b 5 τ 2 = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · simpa [hk.ne'] using neg_eq_zero.1 h
      · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h)
          (norm_ne_zero_iff.2 (L.deriv_ne_zero i u))
    obtain ⟨r, hr, hrd⟩ := hrun i u τ hτ e
    have hr' : 0 < r := by simpa using hr
    set q := coreArc b 5 τ
    set v := deriv (coreArc b 5) τ
    set G := fderiv ℝ (pictureHeight T) (C + upturn q)
    have hlin : ∀ w, G (fderiv ℝ upturn q w) = fderiv ℝ blockGauge q w := fun w => by
      have hl : HasDerivAt (fun ε : ℝ => q + ε • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add q
      refine fderiv_pictureHeight_eq (e ▸ hmem) (γ := fun ε => C + upturn (q + ε • w))
        (by simp)
        (((contDiff_upturn.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl
          (by simp)).const_add C)
        (((contDiffAt_blockGauge (hg τ)).differentiableAt (by simp)
          ).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl
            (show q = q + (0 : ℝ) • w by simp)) ?_
      filter_upwards [hl.continuousAt.eventually (show ∀ᶠ q' in 𝓝 (q + (0 : ℝ) • w),
        IsModelPoint q' by rw [zero_smul, add_zero]; exact hmodel τ hτ)] with ε hε hd'
      exact pictureHeight_upturn t hε hd'
    have hδd : deriv δ τ = fderiv ℝ upturn q v := by
      have h₁ := ((contDiff_upturn.differentiable (by simp) q).hasFDerivAt).comp_hasDerivAt_of_eq
        τ ((contDiff_coreArc b 5).differentiable (by simp) τ).hasDerivAt (rfl : q = coreArc b 5 τ)
      exact (h₁.const_add C).deriv
    set Dv := fderiv ℝ upturn q v
    set Dq := fderiv ℝ upturn q q
    have hcoord : ∀ w : E3, G w = w 0 * G !₂[1, 0, 0] + w 1 * G !₂[0, 1, 0] +
        w 2 * G !₂[0, 0, 1] := fun w => by
      conv_lhs => rw [show w = w 0 • (!₂[1, 0, 0] : E3) + w 1 • !₂[0, 1, 0] + w 2 • !₂[0, 0, 1]
        by ext j; fin_cases j <;> simp]
      simp
    have hz' : G !₂[0, 0, 1] = 0 := by rw [ek, hz, mul_zero]
    have hq : G Dq = 1 / 2 := by
      rw [hlin, fderiv_blockGauge_self (hg τ), blockGauge_coreArc]
    have hv : G Dv = 0 := by
      have h := horth u hmem
      rw [real_inner_comm, inner_gradient_left, hrd, map_smul, smul_eq_mul, e,
        mul_eq_zero, or_iff_right hr'.ne'] at h
      rwa [hδd] at h
    have hcross : 0 < Dv 0 * Dq 1 - Dv 1 * Dq 0 := by
      rw [cross_fderiv_upturn]
      linarith [cross_coreArc_pos b hz]
    rw [hcoord, hz', mul_zero, add_zero] at hv hq
    rw [gradientFrame_apply_two, e, hrd, hδd]
    simp only [PiLp.smul_apply, smul_eq_mul]
    have key : (Dv 0 * G !₂[0, 1, 0] - Dv 1 * G !₂[1, 0, 0]) * (Dv 0 * Dq 1 - Dv 1 * Dq 0) =
        (Dv 0 ^ 2 + Dv 1 ^ 2) * (1 / 2) := by
      linear_combination (Dv 0 ^ 2 + Dv 1 ^ 2) * hq - (Dv 0 * Dq 0 + Dv 1 * Dq 1) * hv
    have hvpos : 0 < Dv 0 ^ 2 + Dv 1 ^ 2 := by
      by_contra! h
      have a0 : Dv 0 = 0 := by nlinarith [sq_nonneg (Dv 0), sq_nonneg (Dv 1)]
      have a1 : Dv 1 = 0 := by nlinarith [sq_nonneg (Dv 0), sq_nonneg (Dv 1)]
      rw [a0, a1] at hcross
      simp at hcross
    have hA : 0 < Dv 0 * G !₂[0, 1, 0] - Dv 1 * G !₂[1, 0, 0] :=
      (mul_pos_iff_of_pos_right hcross).1 (key ▸ by positivity)
    nlinarith
  · right
    filter_upwards [L.eventually_mem_arc hI hγ.contDiffOn hsub hτ (hdir i u τ hτ e) e]
      with s ⟨τ', hτ', e'⟩
    have hin : δ τ' ∈ pictureDomain T := hdom (hsub ⟨τ', hτ', rfl⟩)
    rw [inner_gradientFrame_blackboardField
      (horth s (e' ▸ upturn_mem_smoothRegion (hmodel τ' hτ') (hg τ') hin)), e',
      regular_coreArc (hmodel τ' hτ') (hg τ') hin]
    exact mul_nonneg (neg_nonneg.2 (fderiv_blockGauge_coreArc_nonpos b hn τ')) (sq_nonneg _)

end ChainMail

end Canon

end
