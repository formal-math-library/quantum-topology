/-
The 3-sphere is glued from two solid tori along the torus.
-/
import Canon.Lemmas.Bordism.CircleChart
import Canon.Lemmas.Bordism.CutBoth
import Canon.Lemmas.Bordism.FlatTorusCircleProduct
import Canon.Lemmas.CGP.UnitBall.Halves
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.WRT.CliffordSplitting
import Canon.Bordism.Extended

/-!
# A filling of genus one in the 3-sphere

The Clifford torus cuts the 3-sphere into two solid tori.  As extended bordisms between the empty
surface and the flat torus they glue to the 3-sphere of weight `0`, and the first is connected,
its boundary being the torus.

## Main results

* `WRT.exists_torusGluing`: the two solid tori and their gluing to the 3-sphere.
-/

open scoped Manifold ContDiff
open BordismB Set Metric Function WRT.Clifford

noncomputable section

namespace WRT

/-- The height of a number `r` between `0` and `1` over the Clifford torus: the inverse of
`WRT.Clifford.weight`. -/
private def levelHeight (r : ℝ) : ℝ := (r - (1 - r)) / (2 * √((1 - r) * r))

private theorem levelHeight_weight (t : ℝ) : levelHeight (weight t) = t := by
  have h := height_bicollar (((1 : Circle), (1 : Circle)), t)
  rwa [height, normSq₁_bicollar, normSq₂_bicollar] at h

/-- The two solid tori on the sides of the Clifford torus glue along the flat torus to the
3-sphere of weight `0`, and the first is connected; its image is the closed solid torus where
the second coordinate is the smaller one, and its boundary goes onto the torus.  Over the circle
with second coordinate `1` its collar is that of the Clifford torus. -/
theorem exists_torusGluing_collar :
    ∃ (H : ExtendedBordismB ExtendedSurface.empty flatTorusExtended)
      (N : ExtendedBordismB flatTorusExtended ExtendedSurface.empty)
      (j₁ : H.toBordismB.carrier → (BordismB.sphere 2).carrier)
      (j₂ : N.toBordismB.carrier → (BordismB.sphere 2).carrier),
      H.IsGluing N ⟨BordismB.sphere 2, 0⟩ j₁ j₂ ∧ ConnectedSpace H.toBordismB.carrier ∧
      range j₁ = {x | normSq₂ (CGP.UnitBall.s3Diffeo.symm x : EuclideanSpace ℝ (Fin 4)) ≤ 1 / 2} ∧
      (∀ w, w ∈ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier ↔
        normSq₂ (CGP.UnitBall.s3Diffeo.symm (j₁ w) : EuclideanSpace ℝ (Fin 4)) = 1 / 2) ∧
      ∃ ε > 0, ∀ r ∈ Ico (0 : ℝ) ε, ∀ s : ℝ, CGP.UnitBall.s3Diffeo.symm
        (j₁ (H.toBordismB.outCollar (Manifold.halfLineMk r, Manifold.FlatTorus.proj !₂[s, 0]))) =
          bicollar ((Circle.exp (2 * Real.pi * s), 1), -r) := by
  classical
  have hfact := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  let e := Manifold.FlatTorus.circleProd
  let σ : (ℝ × flatTorus.carrier) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 2), ((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)⟯
      (Circle × Circle) × ℝ :=
    (Diffeomorph.prodComm 𝓘(ℝ, ℝ) (𝓡 2) ℝ flatTorus.carrier ∞).trans
      (e.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞))
  let b : ℝ × flatTorus.carrier → (BordismB.sphere 2).carrier :=
    CGP.UnitBall.s3Diffeo ∘ bicollar ∘ σ
  let n₂ : (BordismB.sphere 2).carrier → ℝ := fun x =>
    normSq₂ (CGP.UnitBall.s3Diffeo.symm x : EuclideanSpace ℝ (Fin 4))
  have hn₂ : Continuous n₂ := contDiff_normSq₂.continuous.comp
    (continuous_subtype_val.comp CGP.UnitBall.s3Diffeo.symm.continuous)
  have hb : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ b := fun p =>
    ((σ.isLocalDiffeomorph p).comp _ _ (isLocalDiffeomorph_bicollar (σ p))).comp _ _
      (CGP.UnitBall.s3Diffeo.isLocalDiffeomorph _)
  have hbi : Injective b :=
    CGP.UnitBall.s3Diffeo.injective.comp (injective_bicollar.comp σ.injective)
  have hnb : ∀ p, n₂ (b p) = weight p.1 := fun p => by
    simp only [n₂, b, Function.comp_apply, Diffeomorph.symm_apply_apply, normSq₂_bicollar]
    rfl
  have hnflip : ∀ x, n₂ (CGP.UnitBall.ballFlip x) = n₂ x := fun x => by
    simp only [n₂, CGP.UnitBall.ballFlip, Diffeomorph.coe_trans, Function.comp_apply,
      Diffeomorph.symm_apply_apply]
    show normSq₂ (CGP.UnitBall.poleReflection _) = normSq₂ _
    rw [normSq₂, normSq₂, CGP.UnitBall.poleReflection_apply_of_ne _ (by decide),
      CGP.UnitBall.poleReflection_apply_three, neg_sq]
  obtain ⟨R, hR, hR3, hRo⟩ : ∃ R : (BordismB.sphere 2).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
      (BordismB.sphere 2).carrier, (∀ x, n₂ (R x) = n₂ x) ∧
      (∀ x, (CGP.UnitBall.s3Diffeo.symm x : EuclideanSpace ℝ (Fin 4)) 3 = 0 → R x = x) ∧
      (Manifold.lineOrientation.prod flatTorus.orientation).Preserves
        (BordismB.sphere 2).orientation (R ∘ b) := by
    have hb1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) 1 b :=
      hb.contMDiff.of_le (by norm_num)
    have hb' : ∀ x, Bijective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) b x) :=
      fun x => (hb.mfderivToContinuousLinearEquiv (by norm_num) x).bijective
    have : PreconnectedSpace (ℝ × flatTorus.carrier) := by
      have := Circle.connectedSpace
      exact σ.toHomeomorph.symm.surjective.denseRange.preconnectedSpace σ.symm.continuous
    rcases Manifold.Orientation.eq_or_eq_neg
        (Manifold.lineOrientation.prod flatTorus.orientation)
        ((BordismB.sphere 2).orientation.comap b hb1 hb') with h | h
    · exact ⟨Diffeomorph.refl _ _ _, fun _ => rfl, fun _ _ => rfl,
        (Manifold.Orientation.preserves_iff_eq_comap hb1 hb').2 h⟩
    · refine ⟨CGP.UnitBall.ballFlip, hnflip, fun x hx => CGP.UnitBall.ballVal_injective ?_,
        fun p => ?_⟩
      · have hx : CGP.UnitBall.ballVal x 3 = 0 := hx
        rw [CGP.UnitBall.ballVal_ballFlip, CGP.UnitBall.poleReflection_apply, hx]
        simp
      have h1 : (Manifold.lineOrientation.prod flatTorus.orientation).PreservesAt
          (-(BordismB.sphere 2).orientation) b p :=
        (Manifold.Orientation.preserves_iff_eq_comap hb1 hb').2
          (h.trans (Manifold.Orientation.comap_neg ..).symm) p
      exact (Manifold.Orientation.preservesAt_neg_left_iff.2
        (CGP.UnitBall.reverses_ballFlip (b p))).comp h1
        (CGP.UnitBall.ballFlip.contMDiff.mdifferentiableAt (by simp))
        (hb.contMDiff.mdifferentiableAt (by simp))
  have hlo := strictMono_weight (show (-2 : ℝ) < 0 by norm_num)
  have hhi := strictMono_weight (show (0 : ℝ) < 2 by norm_num)
  have h0 : weight 0 = 1 / 2 := by simp [weight]
  let r : (BordismB.sphere 2).carrier → ℝ := fun x =>
    min (weight 2) (max (weight (-2)) (n₂ x))
  have hrpos : ∀ x, 0 < r x ∧ r x < 1 := fun x =>
    ⟨lt_min (weight_pos 2) (lt_max_of_lt_left (weight_pos (-2))),
      (min_le_left _ _).trans_lt (weight_lt_one 2)⟩
  let g : (BordismB.sphere 2).carrier → ℝ := fun x => levelHeight (r x)
  have hg : Continuous g := by
    have hr : Continuous r := continuous_const.min (continuous_const.max hn₂)
    refine (hr.sub (continuous_const.sub hr)).div
      (continuous_const.mul ((continuous_const.sub hr).mul hr).sqrt) fun x => ?_
    exact (mul_pos two_pos (Real.sqrt_pos.2
      (mul_pos (sub_pos.2 (hrpos x).2) (hrpos x).1))).ne'
  have hgb : ∀ p : ℝ × flatTorus.carrier, |p.1| ≤ 2 → g (R (b p)) = p.1 := fun p hp => by
    rw [abs_le] at hp
    simp only [g, r, hR, hnb, max_eq_right (strictMono_weight.monotone hp.1),
      min_eq_right (strictMono_weight.monotone hp.2), levelHeight_weight]
  have hglo : ∀ x, n₂ x ≤ weight (-2) → g x = -2 := fun x hx => by
    simp only [g, r, max_eq_left hx, min_eq_right (hlo.trans hhi).le, levelHeight_weight]
  have hghi : ∀ x, weight 2 ≤ n₂ x → g x = 2 := fun x hx => by
    simp only [g, r, max_eq_right ((hlo.trans hhi).le.trans hx), min_eq_left hx,
      levelHeight_weight]
  have hmid : ∀ x, weight (-2) < n₂ x → n₂ x < weight 2 →
      ∃ p, R (b p) = x ∧ |p.1| ≤ 2 := fun x h1 h2 => by
    set y := CGP.UnitBall.s3Diffeo.symm (R.symm x) with hy
    have hny : normSq₂ (y : EuclideanSpace ℝ (Fin 4)) = n₂ x := by
      exact (hR (R.symm x)).symm.trans (congrArg n₂ (R.apply_symm_apply x))
    have hsum := normSq_add y
    obtain ⟨q, hq⟩ : y ∈ range bicollar := by
      rw [range_bicollar]
      exact ⟨(normSq₁_pos_iff _).1 (by linarith [weight_lt_one 2]),
        (normSq₂_pos_iff _).1 (by linarith [weight_pos (-2)])⟩
    refine ⟨σ.symm q, ?_, ?_⟩
    · simp only [b, Function.comp_apply, Diffeomorph.apply_symm_apply, hq, hy,
        Diffeomorph.apply_symm_apply]
    · have hw : weight q.2 = n₂ x := by rw [← normSq₂_bicollar, hq, hny]
      rw [← hw] at h1 h2
      exact abs_le.2 ⟨(strictMono_weight.lt_iff_lt.1 h1).le, (strictMono_weight.lt_iff_lt.1 h2).le⟩
  obtain ⟨W₁, W₂, j₁, j₂, hG, hj₁, -, hr₁, -, ⟨ε, hε, hc₁⟩, -⟩ :=
    exists_isGluing_both_of_bicollar (BordismB.sphere 2) (R ∘ b) g one_pos hg
      (fun p _ => (hb p).comp _ _ (R.isLocalDiffeomorph _))
      ((R.injective.comp hbi).injOn) (fun p _ => hRo p)
      (fun p hp => hgb p (by linarith))
      (fun x hx => by
        rcases le_or_gt (n₂ x) (weight (-2)) with h1 | h1
        · rw [hglo x h1] at hx; norm_num at hx
        rcases le_or_gt (weight 2) (n₂ x) with h2 | h2
        · rw [hghi x h2] at hx; norm_num at hx
        obtain ⟨p, rfl, hp⟩ := hmid x h1 h2
        exact ⟨p, by rwa [hgb p hp] at hx, rfl⟩)
      ⟨1, one_pos, fun p => isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) p.2⟩
      ⟨1, one_pos, fun p => isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) p.2⟩
  let H : ExtendedBordismB ExtendedSurface.empty flatTorusExtended := ⟨W₁, 0⟩
  let m := (Manifold.FlatTorus.periodForm ℝ).maslovIndexB
    (W₁.pushLagrangian ExtendedSurface.empty.lagrangian) flatTorusExtended.lagrangian
    (W₂.pullLagrangian ExtendedSurface.empty.lagrangian)
  refine ⟨H, ⟨W₂, m⟩, j₁, j₂,
    ⟨hG, _, isIntersectionForm_flatTorus_periodForm ℝ,
      by simp only [H, m, zero_add]; exact (sub_self _).symm⟩, ?_⟩
  -- the first solid torus is the image of the closed disc times the circle
  have hset : {x | g x ≤ 0} = {x | n₂ x ≤ 1 / 2} := Set.ext fun x => by
    show g x ≤ 0 ↔ n₂ x ≤ 1 / 2
    rcases le_or_gt (n₂ x) (weight (-2)) with h1 | h1
    · simp only [hglo x h1]
      exact iff_of_true (by norm_num) (h1.trans (hlo.le.trans h0.le))
    rcases le_or_gt (weight 2) (n₂ x) with h2 | h2
    · simp only [hghi x h2]
      exact iff_of_false (by norm_num) (not_le.2 ((h0 ▸ hhi).trans_le h2))
    obtain ⟨p, rfl, hp⟩ := hmid x h1 h2
    rw [hgb p hp, hR, hnb, ← h0, strictMono_weight.le_iff_le]
  let D := closedBall (0 : ℂ) √(1 / 2) ×ˢ (univ : Set Circle)
  have hle : ∀ q : D, ‖q.1.1‖ ^ 2 ≤ 1 / 2 := fun q => by
    have h := pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 q.2.1) 2
    rwa [Real.sq_sqrt (by norm_num)] at h
  let f : D → (BordismB.sphere 2).carrier := fun q =>
    CGP.UnitBall.s3Diffeo (Complex.spherePair ((√(1 - ‖q.1.1‖ ^ 2) : ℝ) * (q.1.2 : ℂ)) q.1.1 (by
      rw [norm_sq_ofReal_sqrt_mul (by linarith [hle q])]; ring))
  have hf : Continuous f := by
    refine CGP.UnitBall.s3Diffeo.continuous.comp (Continuous.subtype_mk ?_ _)
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> fun_prop)
  have hrange : range f = {x | n₂ x ≤ 1 / 2} := by
    refine Subset.antisymm (range_subset_iff.2 fun q => ?_) fun x hx => ?_
    · show normSq₂ _ ≤ _
      simp only [f, Diffeomorph.symm_apply_apply, normSq₂_spherePair]
      exact hle q
    · set y := CGP.UnitBall.s3Diffeo.symm x with hy
      have hsum := normSq_add y
      have hx' : normSq₂ (y : EuclideanSpace ℝ (Fin 4)) ≤ 1 / 2 := hx
      have hpos : (0 : ℝ) < ‖coord₁ (y : EuclideanSpace ℝ (Fin 4))‖ := norm_pos_iff.2
        ((normSq₁_pos_iff _).1 (by linarith))
      refine ⟨⟨(coord₂ y, PlanarDomain.dir (coord₁ y)), mem_closedBall_zero_iff.2 ?_, trivial⟩, ?_⟩
      · rw [norm_coord₂]; exact Real.sqrt_le_sqrt hx'
      · rw [← CGP.UnitBall.s3Diffeo.apply_symm_apply x, ← hy]
        refine congrArg CGP.UnitBall.s3Diffeo ?_
        have hs : √(1 - ‖coord₂ (y : EuclideanSpace ℝ (Fin 4))‖ ^ 2) =
            ‖coord₁ (y : EuclideanSpace ℝ (Fin 4))‖ := by
          rw [norm_coord₂_sq, norm_coord₁]; exact congrArg _ (by linarith)
        conv_rhs => rw [← spherePair_coord y (by rw [norm_coord₁_sq, norm_coord₂_sq]; linarith)]
        congr 1
        show ((√(1 - ‖coord₂ (y : EuclideanSpace ℝ (Fin 4))‖ ^ 2) : ℝ) : ℂ) * _ = _
        rw [hs]
        exact PlanarDomain.norm_mul_dir (norm_pos_iff.1 hpos)
  have hDc : ConnectedSpace D := isConnected_iff_connectedSpace.1
    (((convex_closedBall _ _).isConnected ⟨0, mem_closedBall_self (Real.sqrt_nonneg _)⟩).prod
      (have := Circle.connectedSpace; isConnected_univ))
  have hemb : Topology.IsInducing j₁ :=
    (hj₁.continuous.isClosedEmbedding (BordismB.IsGluing.injective_left hG)).isInducing
  have hc : IsConnected (j₁ '' univ) := by
    rw [image_univ, hr₁, hset, ← hrange]; exact isConnected_range hf
  refine ⟨connectedSpace_iff_univ.2
    ⟨image_nonempty.1 hc.nonempty, hemb.isPreconnected_image.1 hc.isPreconnected⟩,
    hr₁.trans hset, fun w => ?_, ε, hε, fun r hr s => ?_⟩
  swap
  · let y : flatTorus.carrier := Manifold.FlatTorus.proj !₂[s, 0]
    let q := bicollar ((Circle.exp (2 * Real.pi * s), 1), -r)
    have hr0 : (Manifold.halfLineMk r).1 0 = r := Manifold.halfLineCoord_mk_of_nonneg hr.1
    have hby : b (-r, y) = CGP.UnitBall.s3Diffeo q := by
      show CGP.UnitBall.s3Diffeo (bicollar (Manifold.FlatTorus.circleProd y, -r)) = _
      rw [Manifold.FlatTorus.circleProd_proj]
      simp [q]
    have hj : j₁ (W₁.outCollar (Manifold.halfLineMk r, y)) = CGP.UnitBall.s3Diffeo q := by
      rw [hc₁ _ (hr0.trans_lt hr.2), Function.comp_apply, hr0, hby]
      refine hR3 _ ?_
      rw [CGP.UnitBall.s3Diffeo.symm_apply_apply]
      simpa [coord₂] using congrArg Complex.im
        (coord₂_bicollar ((Circle.exp (2 * Real.pi * s), 1), -r))
    exact (congrArg CGP.UnitBall.s3Diffeo.symm hj).trans
      (CGP.UnitBall.s3Diffeo.symm_apply_apply q)
  have hseam : ∀ y, j₁ (W₁.outCollar (Manifold.halfLineMk 0, y)) = R (b (0, y)) := fun y => by
    have h0' : (Manifold.halfLineMk 0).1 0 = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
    rw [hc₁ _ (by rw [h0']; exact hε), Function.comp_apply, h0', neg_zero]
  show w ∈ (𝓡∂ (2 + 1)).boundary W₁.carrier ↔ n₂ (j₁ w) = 1 / 2
  rw [W₁.boundary_eq]
  constructor
  · rintro (⟨⟨t, y⟩, -, -⟩ | ⟨⟨t, y⟩, ht, rfl⟩)
    · exact isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) y
    · rw [Manifold.halfLine_ext (show Manifold.halfLineCoord t =
        Manifold.halfLineCoord (Manifold.halfLineMk 0) from
          ht.trans (Manifold.halfLineCoord_mk_of_nonneg le_rfl).symm), hseam, hR, hnb, h0]
  · intro hw
    obtain ⟨p, hp, hp2⟩ := hmid (j₁ w) (by linarith) (by linarith)
    have hp0 : p.1 = 0 := strictMono_weight.injective (by
      rw [← hnb p, ← hR, hp, hw, h0])
    refine Or.inr ⟨(Manifold.halfLineMk 0, p.2), Manifold.halfLineCoord_mk_of_nonneg le_rfl,
      BordismB.IsGluing.injective_left hG ?_⟩
    rw [hseam, ← hp0, hp]

/-- The two solid tori on the sides of the Clifford torus glue along the flat torus to the
3-sphere of weight `0`, and the first is connected; its image is the closed solid torus where
the second coordinate is the smaller one, and its boundary goes onto the torus. -/
theorem exists_torusGluing :
    ∃ (H : ExtendedBordismB ExtendedSurface.empty flatTorusExtended)
      (N : ExtendedBordismB flatTorusExtended ExtendedSurface.empty)
      (j₁ : H.toBordismB.carrier → (BordismB.sphere 2).carrier)
      (j₂ : N.toBordismB.carrier → (BordismB.sphere 2).carrier),
      H.IsGluing N ⟨BordismB.sphere 2, 0⟩ j₁ j₂ ∧ ConnectedSpace H.toBordismB.carrier ∧
      range j₁ = {x | normSq₂ (CGP.UnitBall.s3Diffeo.symm x : EuclideanSpace ℝ (Fin 4)) ≤ 1 / 2} ∧
      ∀ w, w ∈ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier ↔
        normSq₂ (CGP.UnitBall.s3Diffeo.symm (j₁ w) : EuclideanSpace ℝ (Fin 4)) = 1 / 2 := by
  obtain ⟨H, N, j₁, j₂, h, hc, hr, hb, -⟩ := exists_torusGluing_collar
  exact ⟨H, N, j₁, j₂, h, hc, hr, hb⟩

end WRT

end
