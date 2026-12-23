/-
The change of coordinates of the ball of the relation of a sink next to a source.
-/
import Canon.Lemmas.Skein.GridAnalysis
import Canon.Lemmas.Skein.SLnCounit.InteriorBends
import Canon.Lemmas.Skein.SLnCut.FramedPoints
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Skein.SLn.Relations

/-!
# The squashed and twisted pictures

A diffeomorphism of space which maps the standard ball onto itself with positive Jacobian changes
the pictures of a move in a ball. The squashing and the twists of the plane followed by a quarter
turn, times the identity of the heights, form such a diffeomorphism. It carries the pictures of
the sink next to the source and of the positive braids to the curves through the squashed and
twisted points, and near a vertex every edge becomes a straight ray.

## Main definitions

* `Skein.SLnCounit.turnLift`: a point of the plane, a quarter turn later, with a height.
* `Skein.SLnCounit.pictureMap`: the change of coordinates.

## Main results

* `Skein.FramedWeb.IsBallMove.precomp`: moves in changed coordinates.
* `Skein.SLnCounit.exists_diffeomorph_pictureMap`: the change of coordinates qualifies.
* `Skein.SLnCounit.tangentPairMap_pictureMap_sinkSource`, 
  `Skein.SLnCounit.tangentPairMap_pictureMap_braid`: the pictures.
* `Skein.SLnCounit.pictureMap_sink_ray`, `Skein.SLnCounit.pictureMap_source_ray`: the rays.
-/

open Set Real RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein

/-! ### Moves in changed coordinates -/

section Precomp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n : ℕ} {o : Manifold.Orientation I S} {ι : Type*}
  {W : ι → FramedWeb I S n}

/-- **A move in changed coordinates.**  A diffeomorphism of space with positive Jacobian which
maps the standard ball onto itself turns the pictures of a move into pictures of the same
move. -/
theorem FramedWeb.IsBallMove.precomp
    {A : ι → Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)))}
    {V : ι → Set (EuclideanSpace ℝ (Fin 3))} (h : IsBallMove o W A V)
    (Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))
    (hdet : ∀ p, 0 < (fderiv ℝ Φ p).det) (hball : Φ '' standardBall = standardBall) :
    IsBallMove o W (fun i => tangentPairMap (J' := 𝓡 3) Φ '' A i) fun i => Φ '' V i := by
  obtain ⟨φ, ⟨hφ, hφo, hφi⟩, hpic, hout⟩ := h
  have hmem : ∀ p, Φ p ∈ standardBall ↔ p ∈ standardBall := fun p =>
    ⟨fun hp => by
      rw [← hball] at hp
      obtain ⟨q, hq, e⟩ := hp
      rwa [← Φ.injective e], fun hp => hball ▸ mem_image_of_mem _ hp⟩
  have hsymm : Φ.symm '' standardBall = standardBall := by
    conv_lhs => rw [← hball, ← image_comp]
    simp
  have hdetsymm : ∀ p, 0 < (fderiv ℝ Φ.symm p).det := fun p => by
    have h1 : fderiv ℝ Φ.symm p * fderiv ℝ Φ (Φ.symm p) = 1 := by
      have h2 := fderiv_comp (𝕜 := ℝ) (Φ.symm p) (g := Φ.symm) (f := Φ)
        (Φ.symm.contMDiff.contDiff.differentiable (by simp) _)
        (Φ.contMDiff.contDiff.differentiable (by simp) _)
      rw [show ⇑Φ.symm ∘ ⇑Φ = id from funext Φ.symm_apply_apply, fderiv_id,
        Φ.apply_symm_apply] at h2
      exact h2.symm
    have h2 : (fderiv ℝ Φ.symm p).det * (fderiv ℝ Φ (Φ.symm p)).det = 1 :=
      (LinearMap.det_comp _ _).symm.trans
        ((congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => L.det)
          h1).trans LinearMap.det_id)
    exact pos_of_mul_pos_left (by rw [h2]; exact one_pos) (hdet _).le
  refine ⟨φ ∘ Φ.symm, ⟨hφ.comp Φ.symm.contMDiff, fun p => ?_, fun p hp q hq hpq => ?_⟩,
    fun i => ?_, fun i j => ?_⟩
  · exact (hφo _).comp (g := φ) (by
      rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
      exact (Manifold.Orientation.basisFun_det_apply_single
        (fderiv ℝ Φ.symm p : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))).symm ▸
        hdetsymm p) (hφ.mdifferentiable (by simp) _)
      (Φ.symm.contMDiff.mdifferentiable (by simp) _)
  · exact Φ.symm.injective (hφi (hsymm ▸ mem_image_of_mem _ hp) (hsymm ▸ mem_image_of_mem _ hq)
      hpq)
  · obtain ⟨h1, h2, h3⟩ := hpic i
    have himg : (φ ∘ Φ.symm) '' standardBall = φ '' standardBall := by rw [image_comp, hsymm]
    have hback : ∀ a : TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
        tangentPairMap (J' := I.prod 𝓘(ℝ, ℝ)) (φ ∘ Φ.symm) (tangentPairMap (J' := 𝓡 3) Φ a) =
          tangentPairMap φ a := fun a => by
      have hd := mfderiv_comp (I'' := I.prod 𝓘(ℝ, ℝ)) a.1 (g := φ ∘ Φ.symm) (f := Φ)
        ((hφ.comp Φ.symm.contMDiff).mdifferentiable (by simp) _)
        (Φ.contMDiff.mdifferentiable (by simp) _)
      rw [Function.comp_assoc, show ⇑Φ.symm ∘ ⇑Φ = id from funext Φ.symm_apply_apply,
        Function.comp_id] at hd
      exact tangentPair_ext (congrArg φ (Φ.symm_apply_apply a.1))
        (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] E × ℝ => L a.2.1) hd).symm
        (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] E × ℝ => L a.2.2) hd).symm
    refine ⟨?_, ?_, fun k => ?_⟩
    · rw [himg, h1]
      ext x
      constructor
      · rintro ⟨a, ⟨ha, haB⟩, rfl⟩
        exact ⟨tangentPairMap Φ a, ⟨mem_image_of_mem _ ha, (hmem a.1).2 haB⟩, hback a⟩
      · rintro ⟨_, ⟨⟨a, ha, rfl⟩, haB⟩, rfl⟩
        exact ⟨a, ⟨ha, (hmem a.1).1 haB⟩, (hback a).symm⟩
    · rw [himg, h2]
      ext x
      constructor
      · rintro ⟨a, ⟨ha, haB⟩, rfl⟩
        exact ⟨Φ a, ⟨mem_image_of_mem _ ha, (hmem a).2 haB⟩, by simp⟩
      · rintro ⟨_, ⟨⟨a, ha, rfl⟩, haB⟩, rfl⟩
        exact ⟨a, ⟨ha, (hmem a).1 haB⟩, by simp⟩
    · rw [himg, h3 k]
      simp
  · rw [show (φ ∘ Φ.symm) '' standardBall = φ '' standardBall by rw [image_comp, hsymm]]
    exact hout i j

end Precomp

namespace SLnCounit

/-! ### The change of coordinates -/

/-- A point of the plane a quarter turn later, with a height. -/
def turnLift (q : ℝ × ℝ) (a : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q.2, -q.1, a]

variable (n : ℕ)

/-- **The change of coordinates** of the pictures: squash, twist, a quarter turn. -/
def pictureMap (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  turnLift (twistPlane 1 (squashPlane n (p 0, p 1))) (p 2)

/-- The twist of one disc is the identity outside the square of the ball. -/
theorem twistPlane_of_square {s : ℝ} {q : ℝ × ℝ} (h : ¬(|q.1| ≤ 3 ∧ |q.2| ≤ 3)) :
    twistPlane s q = q := by
  have hs : squashScale < 1 / 100 := scaleBelow_lt (by norm_num)
  have key : ∀ c : ℝ, |c| ≤ 1 / 2 → squashScale ≤ (q.1 - c) ^ 2 + q.2 ^ 2 := fun c hc => by
    rw [not_and_or, not_le, not_le] at h
    rcases h with h | h
    · have h1 : 5 / 2 ≤ |q.1 - c| := by linarith [abs_sub_abs_le_abs_sub q.1 c]
      nlinarith [sq_abs (q.1 - c), sq_nonneg q.2]
    · nlinarith [sq_abs q.2, sq_nonneg (q.1 - c)]
  refine twistPlane_of_ge s (key _ (by norm_num)) ?_
  have := key (-1 / 2) (by norm_num [abs_le])
  rwa [show q.1 - -1 / 2 = q.1 + 1 / 2 by ring] at this

/-- The twists map the square of the ball onto itself. -/
theorem twistPlane_mem_square_iff (s : ℝ) (q : ℝ × ℝ) :
    (|(twistPlane s q).1| ≤ 3 ∧ |(twistPlane s q).2| ≤ 3) ↔ |q.1| ≤ 3 ∧ |q.2| ≤ 3 := by
  constructor
  · intro h
    by_contra hq
    rw [twistPlane_of_square hq] at h
    exact hq h
  · intro hq
    by_contra h
    have h1 := congrArg (untwistPlane s) (twistPlane_of_square (s := s) h)
    rw [untwistPlane_twistPlane, untwistPlane_twistPlane] at h1
    rw [h1] at h
    exact h hq

/-- The squashing keeps the interval of the ball. -/
theorem abs_squashLine_le_three_iff (hn : 0 < n) (b t : ℝ) :
    |squashLine n b t| ≤ 3 ↔ |t| ≤ 3 := by
  have hmono : StrictMono (squashLine n b) := strictMono_of_deriv_pos (deriv_squashLine_pos n hn b)
  have h3 : squashLine n b 3 = 3 := squashLine_of_le_abs n b (by norm_num)
  have h3' : squashLine n b (-3) = -3 := squashLine_of_le_abs n b (by norm_num)
  have e1 : -3 ≤ squashLine n b t ↔ -3 ≤ t := by
    nth_rewrite 1 [← h3']
    exact hmono.le_iff_le
  have e2 : squashLine n b t ≤ 3 ↔ t ≤ 3 := by
    nth_rewrite 1 [← h3]
    exact hmono.le_iff_le
  rw [abs_le, abs_le, e1, e2]

/-- The change of coordinates maps exactly the ball into the ball. -/
theorem pictureMap_mem_standardBall_iff (hn : 0 < n) (p : EuclideanSpace ℝ (Fin 3)) :
    pictureMap n p ∈ standardBall ↔ p ∈ standardBall := by
  have key : ∀ q : EuclideanSpace ℝ (Fin 3),
      q ∈ standardBall ↔ (|q 0| ≤ 3 ∧ |q 1| ≤ 3) ∧ |q 2| ≤ 3 := fun q =>
    ⟨fun h => ⟨⟨h 0, h 1⟩, h 2⟩, fun h k => by fin_cases k; exacts [h.1.1, h.1.2, h.2]⟩
  rw [key, key]
  simp only [pictureMap, turnLift, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    abs_neg]
  rw [and_comm (a := |(twistPlane 1 _).2| ≤ 3), twistPlane_mem_square_iff]
  simp only [squashPlane, abs_squashLine_le_three_iff n hn]

/-- The change of coordinates is smooth. -/
theorem contDiff_pictureMap : ContDiff ℝ ∞ (pictureMap n) := by
  have hp : ∀ k, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p k := fun k =>
    contDiff_piLp_apply (p := 2) (i := k)
  have hq : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) =>
      twistPlane 1 (squashPlane n (p 0, p 1)) :=
    contDiff_twistPlane contDiff_const
      ((contDiff_squashPlane n).comp ((hp 0).prodMk (hp 1)))
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k
  exacts [hq.snd, hq.fst.neg, hp 2]

/-- **The change of coordinates is a diffeomorphism with positive Jacobian of space which maps
the standard ball onto itself.** -/
theorem exists_diffeomorph_pictureMap (hn : 0 < n) :
    ∃ Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3),
      ⇑Φ = pictureMap n ∧ (∀ p, 0 < (fderiv ℝ Φ p).det) ∧ Φ '' standardBall = standardBall := by
  obtain ⟨G, hG, hGl, hGr⟩ := exists_squashPlane_inverse n hn
  have hp : ∀ k, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p k := fun k =>
    contDiff_piLp_apply (p := 2) (i := k)
  set g : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ := fun p => G (untwistPlane 1 (-p 1, p 0)) with hgdef
  have hg : ContDiff ℝ ∞ g :=
    hG.comp (contDiff_twistAt _ contDiff_const
      (contDiff_twistAt _ contDiff_const ((hp 1).neg.prodMk (hp 0))))
  set Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun p => !₂[(g p).1, (g p).2, p 2] with hΨdef
  have hΨ : ContDiff ℝ ∞ Ψ := by
    refine contDiff_euclidean.2 fun k => ?_
    fin_cases k
    exacts [hg.fst, hg.snd, hp 2]
  have hl : ∀ p, Ψ (pictureMap n p) = p := fun p => by
    ext k
    fin_cases k <;> simp [hΨdef, hgdef, pictureMap, turnLift, untwistPlane_twistPlane, hGl]
  have hr : ∀ p, pictureMap n (Ψ p) = p := fun p => by
    ext k
    fin_cases k <;> simp [hΨdef, hgdef, pictureMap, turnLift, hGr, twistPlane_untwistPlane]
  let Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) :=
    { toEquiv := ⟨pictureMap n, Ψ, hl, hr⟩
      contMDiff_toFun := (contDiff_pictureMap n).contMDiff
      contMDiff_invFun := hΨ.contMDiff }
  have hd := (contDiff_pictureMap n).differentiable (by simp)
  have hne : ∀ p, (fderiv ℝ (pictureMap n) p).det ≠ 0 := fun p h0 => by
    have h2 := fderiv_comp (𝕜 := ℝ) p (g := Ψ) (hΨ.differentiable (by simp) _) (hd p)
    rw [show Ψ ∘ pictureMap n = id from funext hl, fderiv_id] at h2
    have h3 : (fderiv ℝ Ψ (pictureMap n p)).det * (fderiv ℝ (pictureMap n) p).det = 1 :=
      (LinearMap.det_comp _ _).symm.trans
        ((congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => L.det)
          h2.symm).trans LinearMap.det_id)
    rw [h0, mul_zero] at h3
    exact zero_ne_one h3
  have hcont : Continuous fun p => (fderiv ℝ (pictureMap n) p).det :=
    ContinuousLinearMap.continuous_det.comp ((contDiff_pictureMap n).continuous_fderiv (by simp))
  -- far from the first axis it is the quarter turn
  set p₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 4, 0]
  have h1 : (fderiv ℝ (pictureMap n) p₀).det = 1 := by
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      LinearMap.toContinuousLinearMap
        (Matrix.toEuclideanLin (!![0, 1, 0; -1, 0, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ))
    have heq : pictureMap n =ᶠ[𝓝 p₀] L := by
      have hU : ∀ᶠ p : EuclideanSpace ℝ (Fin 3) in 𝓝 p₀, 3 < p 1 :=
        ((hp 1).continuous.continuousAt).eventually_const_lt (by simp [p₀]; norm_num)
      filter_upwards [hU] with p hp'
      have hs : squashPlane n (p 0, p 1) = (p 0, p 1) := by
        rw [squashPlane, squashLine_of_le_abs n _ (by rw [abs_of_pos (by linarith)]; linarith)]
      rw [pictureMap, hs, twistPlane_of_square fun h => by
        linarith [le_abs_self (p 1), h.2]]
      ext k
      fin_cases k <;>
        simp [turnLift, L, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
    rw [heq.fderiv_eq, L.fderiv, ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap,
      Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin, Matrix.det_fin_three]
    simp
  refine ⟨Φ, rfl, fun p => ?_, ?_⟩
  · by_contra hle
    obtain ⟨q, hq⟩ := intermediate_value_univ p p₀ hcont
      (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hle, by rw [h1]; exact zero_le_one⟩)
    exact hne q hq
  · ext q
    refine ⟨?_, fun hq => ⟨Ψ q, ?_, hr q⟩⟩
    · rintro ⟨p, hp', rfl⟩
      exact (pictureMap_mem_standardBall_iff n hn p).2 hp'
    · rw [← pictureMap_mem_standardBall_iff n hn, hr]
      exact hq

/-! ### The pictures -/

/-- The change of coordinates keeps the vertical vector. -/
theorem fderiv_pictureMap_vertical (p : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (pictureMap n) p (EuclideanSpace.single (2 : Fin 3) 1) =
      EuclideanSpace.single (2 : Fin 3) 1 := by
  have h := ((contDiff_pictureMap n).differentiable (by simp) p).hasFDerivAt.hasLineDerivAt
    (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  refine h.unique ?_
  have e : (fun r : ℝ => pictureMap n (p + r • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) =
      fun r => pictureMap n p + r • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    funext r
    ext k
    fin_cases k <;> simp [pictureMap, turnLift]
  rw [HasLineDerivAt, e]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
    (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add (pictureMap n p)

/-- **A curve with upward framing** goes to the image curve with upward framing. -/
theorem tangentPairMap_pictureMap_framedPoints {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hγ : DifferentiableOn ℝ γ s) :
    tangentPairMap (J' := 𝓡 3) (pictureMap n) '' framedPoints (WebPicture.spaceCurve γ) s =
      framedPoints (WebPicture.spaceCurve fun t => pictureMap n (γ t)) s := by
  have hd : ∀ p, MDifferentiableAt (𝓡 3) (𝓡 3) (pictureMap n) p :=
    (contDiff_pictureMap n).contMDiff.mdifferentiable (by simp)
  have key : ∀ t ∈ s, ∀ a b c : ℝ, _ := fun t ht =>
    tangentPairMap_framed (J' := 𝓡 3) (φ := pictureMap n) (F := WebPicture.spaceCurve γ)
      (G := WebPicture.spaceCurve fun t => pictureMap n (γ t)) (t := t) (s := s)
      (tangentBundle_ext rfl (by
        show _ = mfderiv (𝓡 3) (𝓡 3) (pictureMap n) (γ t) _
        rw [mfderiv_eq_fderiv]
        exact (fderiv_pictureMap_vertical n (γ t)).symm))
      (curveVelocity_comp_map hd (hs t ht) ht
        ((hγ t ht).mdifferentiableWithinAt) fun _ _ => rfl)
  ext x
  constructor
  · rintro ⟨_, ⟨t, ht, a, b, c, ha, hb, rfl⟩, rfl⟩
    exact ⟨t, ht, a, b, c, ha, hb, key t ht a b c⟩
  · rintro ⟨t, ht, a, b, c, ha, hb, rfl⟩
    exact ⟨_, ⟨t, ht, a, b, c, ha, hb, rfl⟩, key t ht a b c⟩

/-- A point close to the first axis is only scaled by the squashing. -/
theorem pictureMap_of_abs_le {t y a : ℝ} (hy : |y| ≤ 1) :
    pictureMap n !₂[t, y, a] = turnLift (twistPlane 1 (t, stretch n t * y)) a := by
  simp [pictureMap, squashPlane, squashLine_of_abs_le n t (hy.trans (by norm_num))]

/-- An edge of the picture of a sink next to a source is close to the first axis. -/
theorem abs_strandPos_mul_fan_le (i : Fin n) {u : ℝ} (hu : 0 ≤ u) :
    |WebPicture.strandPos n i * WebPicture.fan u| ≤ 1 := by
  have hfan : WebPicture.fan u ∈ Icc (0 : ℝ) 1 := by
    have h0 := smoothTransition.nonneg (1 - u)
    have h1 := smoothTransition.le_one (1 - u)
    rcases le_or_gt u 1 with h | h
    · constructor <;> simp only [WebPicture.fan] <;> nlinarith
    · simp [WebPicture.fan, smoothTransition.zero_of_nonpos (show 1 - u ≤ 0 by linarith)]
  rw [abs_mul, abs_of_nonneg hfan.1]
  exact mul_le_one₀ (abs_strandPos_le_one i) hfan.1 hfan.2

/-- **The picture of the sink next to the source in the changed coordinates.** -/
theorem tangentPairMap_pictureMap_sinkSource :
    tangentPairMap (J' := 𝓡 3) (pictureMap n) '' WebPicture.sinkSource n =
      (⋃ i : Fin n, framedPoints (WebPicture.spaceCurve fun t => turnLift (twistPlane 1
          (t, stretch n t * (WebPicture.strandPos n i * WebPicture.fan (-1 / 2 - t)))) 0)
        (Iic (-1 / 2))) ∪
      ⋃ i : Fin n, framedPoints (WebPicture.spaceCurve fun t => turnLift (twistPlane 1
          (t, stretch n t * (WebPicture.strandPos n i * WebPicture.fan (t - 1 / 2)))) 0)
        (Ici (1 / 2)) := by
  rw [WebPicture.sinkSource, image_union, image_iUnion, image_iUnion]
  have hd : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ∀ (i : Fin n) (s : Set ℝ), DifferentiableOn ℝ
      (fun t => (!₂[t, WebPicture.strandPos n i * WebPicture.fan (f t), 0] :
        EuclideanSpace ℝ (Fin 3))) s := fun {f} hf i s => by
    refine (ContDiff.differentiable (n := ∞) (contDiff_euclidean.2 fun k => ?_)
      (by simp)).differentiableOn
    fin_cases k
    · exact contDiff_id
    · exact contDiff_const.mul (contDiff_const.sub ((contDiff_const.sub hf).mul
        (smoothTransition.contDiff.comp (contDiff_const.sub hf))))
    · exact contDiff_const
  refine congrArg₂ (· ∪ ·) (iUnion_congr fun i => ?_) (iUnion_congr fun i => ?_)
  · rw [tangentPairMap_pictureMap_framedPoints n (uniqueDiffOn_Iic _)
      (hd (f := fun t => -1 / 2 - t) (contDiff_const.sub contDiff_id) i _)]
    refine framedPoints_eq_of_framing (a := fun _ => 0) (b := fun _ => 1) (fun _ _ => one_pos)
      (fun t ht => ?_)
      fun t _ => by rw [zero_smul, one_smul]; exact (add_zero _).symm
    simp only [WebPicture.spaceCurve]
    rw [pictureMap_of_abs_le n (abs_strandPos_mul_fan_le n i (by linarith [mem_Iic.1 ht]))]
  · rw [tangentPairMap_pictureMap_framedPoints n (uniqueDiffOn_Ici _)
      (hd (f := fun t => t - 1 / 2) (contDiff_id.sub contDiff_const) i _)]
    refine framedPoints_eq_of_framing (a := fun _ => 0) (b := fun _ => 1) (fun _ _ => one_pos)
      (fun t ht => ?_)
      fun t _ => by rw [zero_smul, one_smul]; exact (add_zero _).symm
    simp only [WebPicture.spaceCurve]
    rw [pictureMap_of_abs_le n (abs_strandPos_mul_fan_le n i (by linarith [mem_Ici.1 ht]))]

/-- **The picture of a positive braid in the changed coordinates.** -/
theorem tangentPairMap_pictureMap_braid (σ : Equiv.Perm (Fin n)) :
    tangentPairMap (J' := 𝓡 3) (pictureMap n) '' WebPicture.braid σ =
      ⋃ i : Fin n, framedPoints (WebPicture.spaceCurve fun t =>
        turnLift (twistPlane 1 (braidPoint n σ i t)) (braidLift n i t)) univ := by
  rw [WebPicture.braid, image_iUnion]
  refine iUnion_congr fun i => ?_
  rw [WebPicture.strand, tangentPairMap_pictureMap_framedPoints n uniqueDiffOn_univ]
  · refine framedPoints_eq_of_framing (a := fun _ => 0) (b := fun _ => 1) (fun _ _ => one_pos)
      (fun t _ => ?_)
      fun t _ => by rw [zero_smul, one_smul]; exact (add_zero _).symm
    simp only [WebPicture.spaceCurve]
    have hy : |WebPicture.strandPos n i + (WebPicture.strandPos n (σ i) -
        WebPicture.strandPos n i) * smoothTransition ((t + 1) / 2)| ≤ 1 := by
      obtain ⟨a0, a1⟩ := abs_le.1 (abs_strandPos_le_one i)
      obtain ⟨b0, b1⟩ := abs_le.1 (abs_strandPos_le_one (σ i))
      have s0 := smoothTransition.nonneg ((t + 1) / 2)
      have s1 := smoothTransition.le_one ((t + 1) / 2)
      rw [abs_le]
      constructor <;> nlinarith
    rw [pictureMap_of_abs_le n hy]
    rfl
  · refine (ContDiff.differentiable (n := ∞) (contDiff_euclidean.2 fun k => ?_)
      (by simp)).differentiableOn
    fin_cases k
    · exact contDiff_id
    · exact contDiff_const.add (contDiff_const.mul
        (smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)))
    · exact contDiff_const.mul contDiff_hill

/-! ### The vertices -/

/-- At its centre a twist fixes the point. -/
theorem twistAt_centre (c a : ℝ) : twistAt c a (c, 0) = (c, 0) := by
  simp [twistAt]

/-- **The vertices in the changed coordinates.** -/
theorem pictureMap_image_sinkSourceVertices :
    pictureMap n '' WebPicture.sinkSourceVertices =
      {turnLift (-1 / 2, 0) 0, turnLift (1 / 2, 0) 0} := by
  have hs : squashScale < 1 / 100 := scaleBelow_lt (by norm_num)
  have h1 : twistPlane 1 ((-1 : ℝ) / 2, (0 : ℝ)) = ((-1 : ℝ) / 2, (0 : ℝ)) := by
    rw [twistPlane, twistAt_centre, twistAt_of_ge (by norm_num; linarith)]
  have h2 : twistPlane 1 ((1 : ℝ) / 2, (0 : ℝ)) = ((1 : ℝ) / 2, (0 : ℝ)) := by
    have e : twistAt (-1 / 2) (1 * (π / 2)) ((1 : ℝ) / 2, (0 : ℝ)) = (1 / 2, 0) :=
      twistAt_of_ge (by norm_num; linarith)
    rw [twistPlane, e, twistAt_centre]
  rw [WebPicture.sinkSourceVertices, image_pair, pictureMap_of_abs_le n (by norm_num),
    pictureMap_of_abs_le n (by norm_num), mul_zero, mul_zero, h1, h2]

/-- The slope of an edge at its vertex is half the slope of a leg of a spider. -/
theorem legScale_mul_strandPos (i : Fin n) :
    legScale n * WebPicture.strandPos n i = spiderSlope n i / 2 := by
  have hn : (n : ℝ) ≠ 0 := by
    have := i.pos
    exact_mod_cast this.ne'
  rw [legScale, WebPicture.strandPos, spiderSlope]
  field_simp
  ring

/-- An edge near its vertex: the factor of the squashing makes it straight. -/
theorem stretch_mul_fan_near (i : Fin n) {b u : ℝ} (hu : 2 * u ^ 2 ≤ twistScale)
    (hb : b = -1 / 2 - u ∨ b = 1 / 2 + u) :
    stretch n b * (WebPicture.strandPos n i * WebPicture.fan u) = spiderSlope n i / 2 * u := by
  have h1 : squashScale < 1 / 100 := scaleBelow_lt (by norm_num)
  have h2 : twistScale < squashScale := scaleBelow_lt squashScale_pos
  have hu2 : u ^ 2 ≤ squashScale := by nlinarith [sq_nonneg u]
  have hone : window u = 1 := by
    rw [window, smoothStep_of_le (by norm_num) (by linarith), sub_zero]
  have hzero : window (-1 - u) = 0 := by
    rw [window, smoothStep_of_ge (by norm_num) (by nlinarith [sq_nonneg (u + 1 / 10)]), sub_self]
  have hst : stretch n b = legScale n / fanQuot u := by
    rcases hb with rfl | rfl
    · rw [stretch, show (-1 / 2 - u) - 1 / 2 = -1 - u by ring,
        show -(-1 / 2 - u) - 1 / 2 = u by ring, hzero, hone, zero_mul, one_mul,
        nearScale.eq_def n u, slowStep_of_le squashScale_pos (sq_nonneg u) hu2]
      ring
    · rw [stretch, show (1 / 2 + u) - 1 / 2 = u by ring,
        show -(1 / 2 + u) - 1 / 2 = -1 - u by ring, hzero, hone, zero_mul, one_mul,
        nearScale.eq_def n u, slowStep_of_le squashScale_pos (sq_nonneg u) hu2]
      ring
  rw [hst, ← mul_fanQuot, ← legScale_mul_strandPos]
  field_simp [(fanQuot_pos u).ne']

/-- The slope of an edge at its vertex is at most `1/4` in absolute value. -/
theorem sq_spiderSlope_mul_le (i : Fin n) (u : ℝ) :
    (spiderSlope n i / 2 * u) ^ 2 ≤ u ^ 2 := by
  obtain ⟨h0, h1⟩ := spiderSlope_mem n i
  have h : (spiderSlope n i / 2) ^ 2 ≤ 1 := by nlinarith
  calc (spiderSlope n i / 2 * u) ^ 2 = (spiderSlope n i / 2) ^ 2 * u ^ 2 := by ring
    _ ≤ 1 * u ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg u)
    _ = u ^ 2 := one_mul _

/-- **An edge near the sink is a straight ray.** -/
theorem pictureMap_sink_ray (i : Fin n) {t : ℝ} (h : 2 * (t + 1 / 2) ^ 2 ≤ twistScale) :
    turnLift (twistPlane 1
        (t, stretch n t * (WebPicture.strandPos n i * WebPicture.fan (-1 / 2 - t)))) 0 =
      !₂[t + 1 / 2, 1 / 2 + spiderSlope n i / 2 * (-1 / 2 - t), 0] := by
  have hu : 2 * (-1 / 2 - t) ^ 2 ≤ twistScale := by
    rwa [show (-1 / 2 - t) ^ 2 = (t + 1 / 2) ^ 2 by ring]
  have h1 : squashScale < 1 / 100 := scaleBelow_lt (by norm_num)
  have h2 : twistScale < squashScale := scaleBelow_lt squashScale_pos
  have hL := sq_spiderSlope_mul_le n i (-1 / 2 - t)
  rw [stretch_mul_fan_near n i hu (.inl (by ring)), twistPlane]
  set L := spiderSlope n i / 2 * (-1 / 2 - t) with hLdef
  have hang : ∀ a, twistAngle a ((t - -1 / 2) ^ 2 + L ^ 2) = a := fun a => by
    rw [twistAngle, slowStep_of_le twistScale_pos (by positivity) (by nlinarith)]
    ring
  have e : twistAt (-1 / 2) (1 * (π / 2)) (t, L) = (-1 / 2 - L, t + 1 / 2) := by
    simp only [twistAt, hang, one_mul, Real.cos_pi_div_two, Real.sin_pi_div_two]
    exact Prod.ext (by ring) (by ring)
  rw [e, twistAt_of_ge (by nlinarith [sq_nonneg (L + 1 / 10)])]
  ext k
  fin_cases k <;> simp [turnLift]
  ring

/-- **An edge near the source is a straight ray.** -/
theorem pictureMap_source_ray (i : Fin n) {t : ℝ} (h : 2 * (t - 1 / 2) ^ 2 ≤ twistScale) :
    turnLift (twistPlane 1
        (t, stretch n t * (WebPicture.strandPos n i * WebPicture.fan (t - 1 / 2)))) 0 =
      !₂[-(t - 1 / 2), -1 / 2 - spiderSlope n i / 2 * (t - 1 / 2), 0] := by
  have h1 : squashScale < 1 / 100 := scaleBelow_lt (by norm_num)
  have h2 : twistScale < squashScale := scaleBelow_lt squashScale_pos
  have hL := sq_spiderSlope_mul_le n i (t - 1 / 2)
  rw [stretch_mul_fan_near n i h (.inr (by ring)), twistPlane]
  set L := spiderSlope n i / 2 * (t - 1 / 2) with hLdef
  have hfar : squashScale ≤ (t - -1 / 2) ^ 2 + L ^ 2 := by
    nlinarith [sq_nonneg (t - 1 / 2 + 1 / 10)]
  have hang : ∀ a, twistAngle a ((t - 1 / 2) ^ 2 + L ^ 2) = a := fun a => by
    rw [twistAngle, slowStep_of_le twistScale_pos (by positivity) (by nlinarith)]
    ring
  rw [twistAt_of_ge (c := -1 / 2) (a := 1 * (π / 2)) (p := (t, L)) hfar]
  simp only [twistAt, hang, one_mul, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  ext k
  fin_cases k <;> simp [turnLift]
  ring

end SLnCounit

end Skein

end
