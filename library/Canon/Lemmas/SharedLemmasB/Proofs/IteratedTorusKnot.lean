/-
Cables and iterated torus knots in two forms.
-/
import Canon.Bridge.Proofs.Knot.Cable
import Canon.Bridge.Proofs.Knot.SphereUnknot
import Canon.Lemmas.Knot.ClaspCurve
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold3.SlamDunk.HasMeridian

/-!
# Iterated torus knots in two forms

`Canon.Knot.IsIteratedTorusKnot` lets a knot of space be an unknot or a non-trivial cable of an
iterated torus knot, where a cable is read off a solid torus. Such a solid torus is that of a tube
of the official kind, up to complex conjugation of the disc, so a knot of the 3-sphere is an
iterated torus knot exactly when the knots of space that represent it are.

## Main results

* `SharedLemmasB.exists_tube_solidTorus_eq`
* `SharedLemmasB.isIteratedTorusKnot_iff`
-/

noncomputable section

open Set Metric Knot Module
open scoped Manifold ContDiff

namespace SharedLemmasB

/-- A smooth solid torus in the 3-sphere is that of a tube of a knot. -/
theorem exists_tube_solidTorus_eq {τ : Canon.SolidTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : Canon.IsSmoothTube τ) :
    ∃ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Tube K),
      T.solidTorus = τ := by
  obtain ⟨f, hf, hs, hi, hτ⟩ := h
  obtain ⟨F, hF⟩ : ∃ F : ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      F = fun p => f (Circle.exp p.1, p.2) := ⟨_, rfl⟩
  have hl : ∀ p : ℝ × ℂ, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ F p := fun p => by
    have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℂ) =
        finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      simp [Complex.finrank_real_complex]
    rw [hF]
    exact ((isLocalDiffeomorphAt_circleExp p.1).prodMap
      ((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph p.2)).comp _ _
      (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint (.of_forall hs)
        ⟨hi _, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (f := (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) f _).toLinearMap) hfin).1 (hi _)⟩)
  have hper : ∀ t w, F (t + 2 * Real.pi, w) = F (t, w) := fun t w => by simp [hF, Circle.exp_add]
  have hinj : ∀ s t w w', F (s, w) = F (t, w') → w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
    fun s t w w' e => by
      rw [hF] at e
      have e' := hf.injective e
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst e')
      exact ⟨congrArg Prod.snd e', k, by linarith⟩
  have hF' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ F := fun p => (hl p).contMDiffAt
  have hd : ∀ p, Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) F p) := fun p =>
    ((hl p).mfderivToContinuousLinearEquiv (by simp)).injective
  let K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
    { toFun := fun _ t => F (t, 0)
      contMDiff' := fun _ => Tube.contMDiff_comp_curve hF' contDiff_id contDiff_const
      periodic' := fun _ t => hper t 0
      mfderiv_ne_zero' := fun _ t => Tube.mfderiv_comp_ne_zero hF' (hasDerivAt_id t)
        (hasDerivAt_const t (0 : ℂ)) (Or.inl one_ne_zero) (hd _)
      injective' := fun _ _ s t e => ⟨Subsingleton.elim _ _, (hinj s t 0 0 e).2⟩ }
  let T : Tube K :=
    { toFun := fun _ => F
      contMDiff' := fun _ => hF'
      periodic' := fun _ => hper
      mfderiv_injective' := fun _ => hd
      injective' := fun _ _ s t w w' e => ⟨Subsingleton.elim _ _, hinj s t w w' e⟩
      core' := fun _ _ => rfl }
  refine ⟨K, T, funext fun p => ?_⟩
  show F (Complex.arg (p.1 : ℂ), (p.2 : ℂ)) = τ p
  rw [hF, hτ]
  exact congrArg f (Prod.ext (Circle.exp_arg p.1) rfl)

variable {K C : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {p q : ℤ}

/-- A tube whose solid torus is Seifert framed is zero-framed. -/
theorem isZeroFramed_of_isSeifertFramed {T : Tube K} (h : Canon.IsSeifertFramed T.solidTorus) :
    T.IsZeroFramed := by
  obtain ⟨hτ, h⟩ := h
  intro i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have hS : (Canon.tubeCore T.solidTorus)ᶜ = (range (K 0))ᶜ := by
    rw [T.tubeCore_solidTorus, Tube.range_eq_carrier]
  exact (T.parallelHomology_eq_one_iff 0 hS _ fun s => T.circleTube_exp 0 _ _).2 h

/-- A cable of a knot of space comes from a cable in the 3-sphere. If the solid torus reverses the
orientation of the tube, the curve turns the other way around the knot. -/
theorem exists_isCable_of_isCable {J J' : Canon.Knot} (h : Canon.Knot.IsCable p q J J') :
    ∃ K C : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      K.carrier = J.1.sphereImage ∧ AmbientIsotopic C.carrier J'.1.sphereImage ∧
        (IsCable p q K C ∨ IsCable (-p) q K C) := by
  obtain ⟨hpq, τ, L, -, hf, hs, hJ, hL, hiso⟩ := h
  obtain ⟨K, T, rfl⟩ := exists_tube_solidTorus_eq hs
  have hT := isZeroFramed_of_isSeifertFramed hf
  let C := T.torusKnot 0 p q 1 one_ne_zero hpq
  have hC : T.IsTorusCurve p q C := fun t => by rw [Tube.torusKnot_apply, one_mul]
  refine ⟨K, C, T.tubeCore_solidTorus.symm.trans hJ, ?_, ?_⟩
  · have h := (T.torusKnot_isotopic 0 p q one_ne_zero (z' := 1 / 2) (by norm_num)
      hpq).areAmbientIsotopic_carrier
    rw [← T.image_cablePattern_solidTorus hpq, ← hL] at h
    exact (ambientIsotopic_of_areAmbientIsotopic h).trans
      (ambientIsotopic_of_areAmbientIsotopic hiso.areAmbientIsotopic_sphereImage).symm
  · obtain ⟨T', ho, hT'⟩ := T.exists_preservesOrientation_eq
    have hext : ∀ R : Tube K, T' 0 = R 0 → T' = R := fun R h => by
      cases T'
      cases R
      simp only [Tube.mk.injEq]
      exact funext fun i => Subsingleton.elim 0 i ▸ h
    rcases hT' 0 with h0 | h0
    · obtain rfl := hext T h0
      exact .inl ⟨T', hT, ho, C, hC, .refl C⟩
    · obtain rfl := hext T.conj h0
      refine .inr ⟨T.conj, T.isZeroFramed_conj_iff.2 hT, ho, C, fun t => ?_, .refl C⟩
      rw [hC t, Tube.conj_apply, ← Complex.exp_conj]
      simp

/-- Every knot of space is the period-one form of one of period `2π`. -/
theorem exists_toPeriodOneKnot_eq (J : Canon.Knot) :
    ∃ k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, k.toPeriodOneKnot = J := by
  obtain ⟨M, hM⟩ := J
  obtain ⟨k, hk⟩ : ∃ k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, k.toPeriodOne = M := by
    have h := Link.toPeriodOne_ofPeriodOne M
    revert h
    generalize Link.ofPeriodOne M (Equiv.refl _) = k
    intro h
    have hM' : M.numComponents = 1 := hM
    revert k
    rw [hM']
    exact fun k h => ⟨k, h⟩
  exact ⟨k, Subtype.ext hk⟩

/-- Chains of cablings can be joined. -/
theorem isCableChain_append {m : List (ℤ × ℤ)} : ∀ (l : List (ℤ × ℤ))
    {K C : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1},
    IsCableChain (l ++ m) K C ↔ ∃ J, IsCableChain l K J ∧ IsCableChain m J C
  | [], K, C => by simp [IsCableChain]
  | a :: l, K, C => by
    simp only [List.cons_append, IsCableChain, isCableChain_append l]
    exact ⟨fun ⟨J, h, J', h', hC⟩ => ⟨J', ⟨J, h, h'⟩, hC⟩,
      fun ⟨J', ⟨J, h, h'⟩, hC⟩ => ⟨J, h, J', h', hC⟩⟩

/-- The iterated torus knots are the non-trivial cables of trivial knots and of iterated torus
knots. -/
theorem isIteratedTorusKnot_iff_exists_isCable :
    IsIteratedTorusKnot C ↔ ∃ J p q, (J.IsotopicB unknot.toSphere ∨ IsIteratedTorusKnot J) ∧
      1 < |q| ∧ IsCable p q J C := by
  constructor
  · rintro ⟨l, U, hU, hne, hl, hc⟩
    obtain rfl | ⟨l', a, rfl⟩ := l.eq_nil_or_concat'
    · exact absurd rfl hne
    · obtain ⟨J, hJ, J', hC, rfl⟩ := (isCableChain_append l').1 hc
      refine ⟨J, a.1, a.2, ?_, hl a (by simp), hC⟩
      by_cases h : l' = []
      · subst h
        obtain rfl : J = U := hJ
        exact .inl hU
      · exact .inr ⟨l', U, hU, h, fun b hb => hl b (by simp [hb]), hJ⟩
  · rintro ⟨J, p, q, hJ | ⟨l, U, hU, hne, hl, hc⟩, hq, hC⟩
    · exact ⟨[(p, q)], J, hJ, by simp, by simpa, C, hC, rfl⟩
    · refine ⟨l ++ [(p, q)], U, hU, by simp, fun a ha => ?_,
        (isCableChain_append l).2 ⟨J, hc, C, hC, rfl⟩⟩
      rcases List.mem_append.1 ha with ha | ha
      · exact hl a ha
      · obtain rfl := List.mem_singleton.1 ha
        exact hq

/-- Whether a knot of the 3-sphere is an iterated torus knot can be read off its image. -/
theorem isIteratedTorusKnot_of_carrier (hC : IsIteratedTorusKnot C)
    (h : AmbientIsotopic K.carrier C.carrier) : IsIteratedTorusKnot K := by
  obtain ⟨J, p, q, hJ, hq, T, hz, ho, C', hC', hi⟩ := isIteratedTorusKnot_iff_exists_isCable.1 hC
  rw [isIteratedTorusKnot_iff_exists_isCable]
  rcases Link.isotopicB_or_reverse_of_ambientIsotopic_carrier h with h | h
  · exact ⟨J, p, q, hJ, hq, T, hz, ho, C', hC', h.trans hi⟩
  · refine ⟨J, -p, -q, hJ, by rwa [abs_neg], T, hz, ho, C'.reverse, fun t => ?_,
      Link.reverse_reverse K ▸ (h.trans hi).reverse⟩
    rw [Link.reverse_apply, hC' (-t)]
    simp

/-- The unknot is an iterated torus knot. -/
theorem isIteratedTorusKnot_unknot : IsIteratedTorusKnot unknot.toSphere := by
  refine isIteratedTorusKnot_iff_exists_isCable.2
    ⟨unknot.toSphere, 1, 2, .inl (.refl _), by norm_num, ?_⟩
  rw [← SphereTube.greatCircle_eq_unknot_toSphere]
  exact ⟨SphereTube.tube 0, (SphereTube.tube_isZeroFramed_iff 0).2 rfl,
    SphereTube.preservesOrientation_tube 0, torusKnot 1 2 rfl,
    SphereTube.torusKnot_apply_eq_tube 1 2 rfl, SphereTube.greatCircle_isotopic_torusKnot_one 2 rfl⟩

/-- A knot of the 3-sphere with the image of an iterated torus knot of space is an iterated torus
knot. -/
theorem isIteratedTorusKnot_of_sphereImage {J : Canon.Knot}
    (h : Canon.Knot.IsIteratedTorusKnot J) :
    ∀ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      AmbientIsotopic K.carrier J.1.sphereImage → IsIteratedTorusKnot K := by
  induction h with
  | @unknot J hJ =>
    intro K hK
    obtain ⟨k, rfl⟩ := exists_toPeriodOneKnot_eq J
    have hk : k.IsotopicB unknot := Link.isUnknot_toPeriodOne_iff.1 hJ
    refine isIteratedTorusKnot_of_carrier isIteratedTorusKnot_unknot (AmbientIsotopic.trans ?_
      (ambientIsotopic_of_areAmbientIsotopic hk.toSphere.areAmbientIsotopic_carrier))
    rwa [← Link.sphereImage_toPeriodOne]
  | cable _ hc ih =>
    intro K hK
    obtain ⟨K₀, C, h₀, hC, h⟩ := exists_isCable_of_isCable hc.2
    have hi := ih K₀ (h₀ ▸ .refl _)
    refine isIteratedTorusKnot_of_carrier (h.elim (fun h => ?_) fun h => ?_) (hK.trans hC.symm) <;>
      exact isIteratedTorusKnot_iff_exists_isCable.2 ⟨K₀, _, _, .inr hi, hc.1, h⟩

/-- A knot of the 3-sphere is an iterated torus knot exactly when a knot of space that represents
it is one. -/
theorem isIteratedTorusKnot_iff {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K.IsotopicB k.toSphere) :
    IsIteratedTorusKnot K ↔ Canon.Knot.IsIteratedTorusKnot k.toPeriodOneKnot :=
  ⟨fun hK => hK.toOther h, fun hk => isIteratedTorusKnot_of_sphereImage hk K <|
    (Link.sphereImage_toPeriodOne k).symm ▸
      ambientIsotopic_of_areAmbientIsotopic h.areAmbientIsotopic_carrier⟩

end SharedLemmasB
