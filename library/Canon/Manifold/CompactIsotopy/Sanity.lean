/-
Tests for compactly supported isotopies.
-/
import Canon.Lemmas.Manifold.MovingTwist
import Canon.Lemmas.Manifold.RoughTurn
import Canon.Manifold.CompactIsotopy
import Canon.Lemmas.Skein.AmbientIsotopyStages
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Tests for `Manifold.IsCompactlySupportedIsotopy`

* The constant family at the identity is a compactly supported isotopy of every manifold.
* The rotations `z ↦ exp (t i) z` of the circle form a compactly supported isotopy which moves
  every point.
* On the cylinder `S¹ × ℝ`, which is not compact, the twists in a fixed band form a compactly
  supported isotopy which moves points.
* The translations `x ↦ x + t` of the real line are a smooth family of diffeomorphisms starting
  at the identity, but no compact set contains all the points that they move.
* The constant family at the half turn of the circle does not start at the identity.
* A family of rotations which jumps at `t = 0` is not smooth in the parameter.
* On a compact manifold, compactness of the support is automatic.
* On a manifold that is not compact, every stage of a compactly supported isotopy has a fixed
  point.
* Ambient isotopy of subsets (`Skein.AmbientIsotopic`) is the relation that compactly supported
  isotopies give: ambient isotopic subsets of any manifold are carried onto each other by the
  stage at time `1` of a compactly supported isotopy; in a finite-dimensional normed space this is
  an equivalence; on the circle, the rotations carry the point `1` to the point `exp (i)`.
-/

namespace Manifold
namespace CompactIsotopySanity

open scoped Manifold ContDiff

/-- Example: the constant family at the identity is a compactly supported isotopy of any
manifold, with empty support. -/
theorem isCompactlySupportedIsotopy_refl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (N : Type*) [TopologicalSpace N] [ChartedSpace H N] :
    IsCompactlySupportedIsotopy I (fun _ : ℝ => Diffeomorph.refl I N ∞) :=
  ⟨contMDiff_snd, rfl, ∅, isCompact_empty, fun _ _ _ => rfl⟩

/-- The rotation of the circle by the angle `t`, as a diffeomorphism. -/
noncomputable def rotation (t : ℝ) : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle where
  toFun z := Circle.exp t * z
  invFun z := (Circle.exp t)⁻¹ * z
  left_inv z := by simp
  right_inv z := by simp
  contMDiff_toFun := contMDiff_const.mul contMDiff_id
  contMDiff_invFun := contMDiff_const.mul contMDiff_id

theorem rotation_apply (t : ℝ) (z : Circle) : rotation t z = Circle.exp t * z := rfl

/-- Example: the rotations of the circle form a compactly supported isotopy. -/
theorem isCompactlySupportedIsotopy_rotation : IsCompactlySupportedIsotopy (𝓡 1) rotation := by
  refine ⟨?_, ?_, Set.univ, isCompact_univ, fun t x hx => (hx (Set.mem_univ x)).elim⟩
  · exact (contMDiff_circleExp.comp contMDiff_fst).mul contMDiff_snd
  · ext z
    simp [rotation_apply]

/-- The rotation isotopy really moves points: at time `π` it sends `1` to `-1`. -/
theorem rotation_pi_one : (rotation Real.pi 1 : Circle) ≠ 1 := by
  rw [rotation_apply, mul_one]
  intro h
  have h2 := congrArg (fun z : Circle => (z : ℂ)) h
  simp only [Circle.coe_exp, Circle.coe_one] at h2
  rw [Complex.exp_pi_mul_I] at h2
  norm_num at h2

/-- The twist of the cylinder in a fixed band: at time `t` the circle at height `x` turns by the
angle `t · b (x)`, with `b` a bump function at `0`. -/
noncomputable def bandTwist (t : ℝ) :
    (Circle × ℝ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℝ), (𝓡 1).prod 𝓘(ℝ, ℝ)⟯ (Circle × ℝ) where
  toFun p := (Circle.exp (t * twistBump p.2) * p.1, p.2)
  invFun p := (Circle.exp (-(t * twistBump p.2)) * p.1, p.2)
  left_inv p := by simp [Circle.exp_neg]
  right_inv p := by simp [Circle.exp_neg]
  contMDiff_toFun :=
    ((contMDiff_circleExp.comp ((contDiff_const.mul twistBump.contDiff).contMDiff.comp
      contMDiff_snd)).mul contMDiff_fst).prodMk contMDiff_snd
  contMDiff_invFun :=
    ((contMDiff_circleExp.comp ((contDiff_const.mul twistBump.contDiff).neg.contMDiff.comp
      contMDiff_snd)).mul contMDiff_fst).prodMk contMDiff_snd

/-- Example on a manifold that is not compact: the twists of the cylinder `S¹ × ℝ` in a fixed band
are a compactly supported isotopy, and at time `π` the twist moves the point `(1, 0)` to
`(-1, 0)`. -/
theorem isCompactlySupportedIsotopy_bandTwist :
    IsCompactlySupportedIsotopy ((𝓡 1).prod 𝓘(ℝ, ℝ)) bandTwist ∧
      bandTwist Real.pi (1, 0) = (-1, 0) := by
  have hbump : ∀ x : ℝ, 2 ≤ |x| → twistBump x = 0 := fun x hx =>
    ContDiffBump.zero_of_le_dist _ (by simpa [twistBump, Real.dist_eq] using hx)
  refine ⟨⟨?_, Diffeomorph.ext fun p => ?_, Set.univ ×ˢ Metric.closedBall 0 2,
    isCompact_univ.prod (isCompact_closedBall 0 2), fun t p hp => ?_⟩, ?_⟩
  · have hpair : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ × ℝ) ∞
        (fun p : ℝ × Circle × ℝ => (p.1, p.2.2)) :=
      contMDiff_fst.prodMk_space (contMDiff_snd.comp contMDiff_snd)
    have hangle : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 * twistBump p.2 :=
      contDiff_fst.mul (twistBump.contDiff.comp contDiff_snd)
    exact ((contMDiff_circleExp.comp (hangle.contMDiff.comp hpair)).mul
      (contMDiff_fst.comp contMDiff_snd)).prodMk (contMDiff_snd.comp contMDiff_snd)
  · change (Circle.exp (0 * twistBump p.2) * p.1, p.2) = p
    simp
  · have hx : 2 ≤ |p.2| := by
      by_contra h
      exact hp ⟨Set.mem_univ _, by simpa using (not_le.1 h).le⟩
    change (Circle.exp (t * twistBump p.2) * p.1, p.2) = p
    simp [hbump _ hx]
  · have h1 : twistBump 0 = 1 :=
      ContDiffBump.one_of_mem_closedBall _ (by simp [twistBump])
    change (Circle.exp (Real.pi * twistBump 0) * 1, (0 : ℝ)) = (-1, 0)
    rw [h1, mul_one, mul_one]
    exact Prod.ext (Circle.ext (by simp [Circle.coe_exp])) rfl

/-- The translation of the real line by `t`, as a diffeomorphism. -/
noncomputable def translation (t : ℝ) : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ where
  toFun x := x + t
  invFun x := x - t
  left_inv x := by simp
  right_inv x := by simp
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff

theorem translation_apply (t x : ℝ) : translation t x = x + t := rfl

/-- The translations of the line depend smoothly on the parameter and start at the identity. -/
theorem translation_smooth :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × ℝ => translation p.1 p.2) ∧
      translation 0 = Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞ := by
  refine ⟨?_, ?_⟩
  · exact contMDiff_snd.add contMDiff_fst
  · ext x
    simp [translation_apply]

/-- Non-example: the translations of the real line are not a compactly supported isotopy, since
at time `1` every point is moved. -/
theorem not_isCompactlySupportedIsotopy_translation :
    ¬ IsCompactlySupportedIsotopy 𝓘(ℝ, ℝ) translation := by
  rintro ⟨-, -, K, hK, hfix⟩
  have hne : K ≠ Set.univ := fun h => noncompact_univ ℝ (h ▸ hK)
  obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem K).1 hne
  have := hfix 1 x hx
  rw [translation_apply] at this
  linarith

/-- Non-example: the constant family at the half turn of the circle is smooth and has compact
support, but it does not start at the identity. -/
theorem not_isCompactlySupportedIsotopy_const_rotation :
    ¬ IsCompactlySupportedIsotopy (𝓡 1) (fun _ : ℝ => rotation Real.pi) := by
  rintro ⟨-, h0, -⟩
  have h0' : rotation Real.pi = Diffeomorph.refl (𝓡 1) Circle ∞ := h0
  exact rotation_pi_one (by rw [h0']; rfl)

open scoped Classical in
/-- Non-example: the family which is the identity at time `0` and the half turn at every other
time starts at the identity and has compact support, but is not continuous in the parameter. -/
theorem not_isCompactlySupportedIsotopy_jump :
    ¬ IsCompactlySupportedIsotopy (𝓡 1)
      (fun t : ℝ => if t = 0 then Diffeomorph.refl (𝓡 1) Circle ∞ else rotation Real.pi) := by
  rintro ⟨hsm, -, -⟩
  have hc : Continuous (fun t : ℝ =>
      (if t = 0 then Diffeomorph.refl (𝓡 1) Circle ∞ else rotation Real.pi) (1 : Circle)) :=
    hsm.continuous.comp (Continuous.prodMk continuous_id continuous_const)
  have hlim := hc.tendsto 0
  simp only [if_true] at hlim
  have hev : (fun t : ℝ =>
      (if t = 0 then Diffeomorph.refl (𝓡 1) Circle ∞ else rotation Real.pi) (1 : Circle))
      =ᶠ[nhdsWithin 0 {0}ᶜ] fun _ => rotation Real.pi 1 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    rw [if_neg ht']
  have h1 : Filter.Tendsto (fun _ : ℝ => rotation Real.pi (1 : Circle)) (nhdsWithin 0 {0}ᶜ)
      (nhds ((Diffeomorph.refl (𝓡 1) Circle ∞) 1)) :=
    (hlim.mono_left nhdsWithin_le_nhds).congr' hev
  have h2 := tendsto_nhds_unique h1 tendsto_const_nhds
  exact rotation_pi_one (by rw [← h2]; rfl)

/-- Property: on a compact manifold, every smooth family of diffeomorphisms starting at the
identity is a compactly supported isotopy. -/
theorem isCompactlySupportedIsotopy_of_compactSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [CompactSpace N]
    (ψ : ℝ → N ≃ₘ⟮I, I⟯ N)
    (hsm : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × N => ψ p.1 p.2))
    (h0 : ψ 0 = Diffeomorph.refl I N ∞) : IsCompactlySupportedIsotopy I ψ :=
  ⟨hsm, h0, Set.univ, isCompact_univ, fun _ x hx => (hx (Set.mem_univ x)).elim⟩

/-- Property: a compactly supported isotopy is the identity at time `0`. -/
theorem apply_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] (ψ : ℝ → N ≃ₘ⟮I, I⟯ N)
    (h : IsCompactlySupportedIsotopy I ψ) (x : N) : ψ 0 x = x := by
  rw [h.2.1]
  rfl

/-- Property: every stage of a compactly supported isotopy maps a suitable compact set onto
itself and fixes its complement pointwise. -/
theorem exists_compact_image_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] (ψ : ℝ → N ≃ₘ⟮I, I⟯ N)
    (h : IsCompactlySupportedIsotopy I ψ) :
    ∃ K : Set N, IsCompact K ∧ ∀ t, ψ t '' K = K ∧ ∀ x ∉ K, ψ t x = x := by
  obtain ⟨-, -, K, hK, hfix⟩ := h
  refine ⟨K, hK, fun t => ⟨?_, hfix t⟩⟩
  have hsub : ∀ x ∈ K, ψ t x ∈ K := by
    intro x hx
    by_contra hy
    have h1 : ψ t (ψ t x) = ψ t x := hfix t _ hy
    have h2 : ψ t x = x := (ψ t).injective h1
    rw [h2] at hy
    exact hy hx
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact hsub x hx
  · intro y hy
    obtain ⟨x, rfl⟩ := (ψ t).surjective y
    refine ⟨x, ?_, rfl⟩
    by_contra hx
    exact hx (by rw [← hfix t x hx]; exact hy)

/-- Property: on a manifold that is not compact, every stage of a compactly supported isotopy
has a fixed point, since its support is not the whole manifold. -/
theorem exists_apply_eq_self_of_noncompactSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [NoncompactSpace N]
    (ψ : ℝ → N ≃ₘ⟮I, I⟯ N) (h : IsCompactlySupportedIsotopy I ψ) (t : ℝ) :
    ∃ x, ψ t x = x := by
  obtain ⟨-, -, K, hK, hfix⟩ := h
  have hne : K ≠ Set.univ := fun h => noncompact_univ N (h ▸ hK)
  obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem K).1 hne
  exact ⟨x, hfix t x hx⟩

/-! ### Ambient isotopy of subsets -/

/-- Link with `Skein.AmbientIsotopic`: two ambient isotopic subsets of a manifold are carried
onto each other by the stage at time `1` of a compactly supported isotopy. -/
theorem exists_isotopy_image_eq_of_ambientIsotopic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] {S T : Set N}
    (h : Skein.AmbientIsotopic I S T) :
    ∃ ψ : ℝ → N ≃ₘ⟮I, I⟯ N, IsCompactlySupportedIsotopy I ψ ∧ ψ 1 '' S = T := by
  obtain ⟨ψ, hψ, h0, hK, h1⟩ := h.exists_diffeomorph_family
  exact ⟨ψ, ⟨hψ, h0, hK⟩, h1⟩

/-- Link with `Skein.AmbientIsotopic`, both ways: in a finite-dimensional normed space, two
subsets are ambient isotopic exactly when the stage at time `1` of some compactly supported
isotopy carries the first onto the second. -/
theorem ambientIsotopic_iff_exists_isotopy_image_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S T : Set E} :
    Skein.AmbientIsotopic 𝓘(ℝ, E) S T ↔
      ∃ ψ : ℝ → E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E,
        IsCompactlySupportedIsotopy 𝓘(ℝ, E) ψ ∧ ψ 1 '' S = T := by
  refine ⟨exists_isotopy_image_eq_of_ambientIsotopic 𝓘(ℝ, E), ?_⟩
  rintro ⟨ψ, ⟨hψ, h0, K, hK, hfix⟩, rfl⟩
  exact Skein.ambientIsotopic_image_of_diffeomorph_family ψ hψ h0 hK hfix S

/-- Example on a manifold that is not a vector space: the rotations of the circle, a compactly
supported isotopy, carry at time `1` the point `1` to the point `exp (i)`, and the two one-point
subsets are ambient isotopic in the sense of `Skein.AmbientIsotopic`. -/
theorem ambientIsotopic_circle_singletons :
    rotation 1 '' ({1} : Set Circle) = {Circle.exp 1} ∧
      Skein.AmbientIsotopic (𝓡 1) ({1} : Set Circle) {Circle.exp 1} := by
  have himg : rotation 1 '' ({1} : Set Circle) = {Circle.exp 1} := by
    rw [Set.image_singleton, rotation_apply, mul_one]
  refine ⟨himg, ?_⟩
  have hexp : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞ (fun p : ℝ × Circle => Circle.exp p.1) :=
    contMDiff_circleExp.comp contMDiff_fst
  have hneg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞
      (fun p : ℝ × Circle => Circle.exp (-p.1)) :=
    contMDiff_circleExp.comp (contMDiff_fst.neg)
  refine ⟨
    { toFun := fun p => (p.1, Circle.exp p.1 * p.2)
      invFun := fun p => (p.1, Circle.exp (-p.1) * p.2)
      left_inv := fun p => by simp [Circle.exp_neg]
      right_inv := fun p => by simp [Circle.exp_neg]
      contMDiff_toFun := contMDiff_fst.prodMk (hexp.mul contMDiff_snd)
      contMDiff_invFun := contMDiff_fst.prodMk (hneg.mul contMDiff_snd) },
    fun _ => rfl, fun x => ?_, ⟨Set.univ, isCompact_univ, fun _ x hx => (hx (Set.mem_univ x)).elim⟩,
    ?_⟩
  · change ((0 : ℝ), Circle.exp 0 * x) = (0, x)
    simp
  · change (fun x : Circle => Circle.exp 1 * x) '' {1} = {Circle.exp 1}
    rw [Set.image_singleton, mul_one]

/-- Non-example: the moving twist of the cylinder is smooth, starts at the identity and has all
its stages compactly supported, each stage in a band about the height `t`, but no single compact
set carries all of them, so it is not a compactly supported isotopy. -/
theorem not_isCompactlySupportedIsotopy_movingTwist :
    ¬ IsCompactlySupportedIsotopy ((𝓡 1).prod 𝓘(ℝ, ℝ)) movingTwist := by
  rintro ⟨-, -, K, hK, hfix⟩
  obtain ⟨R, hR⟩ := (hK.image continuous_snd).bddAbove
  refine movingTwist_ne_self (t := max R 0 + 1) ?_ 1 (hfix _ _ fun hmem => ?_)
  · linarith [le_max_right R 0]
  · linarith [le_max_left R 0, hR ⟨_, hmem, rfl⟩]

/-- Non-example: rotations of the circle by an angle that is continuously differentiable in the
parameter and not smooth in it are not an isotopy: smooth means infinitely differentiable. -/
theorem not_isCompactlySupportedIsotopy_roughTurn :
    ¬ IsCompactlySupportedIsotopy (𝓡 1) roughTurn :=
  fun h => not_contMDiff_roughTurn h.1

end CompactIsotopySanity
end Manifold
