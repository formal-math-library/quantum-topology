import Canon.Lemmas.LanglandsSpectral.HK.DiscMonogenic
import Canon.Lemmas.MainEquivalence.Iwasawa.DiscFractions

/-!
# Ideals of functions on a disc over a field

Over a field the functions on the disc of a tuple of points of a curve are semilocal, and finitely
generated ideals that contain a power of the ideal of the points are principal.  So a tuple of
functions on the punctured disc without common zeros is the multiple of one on the disc.

## Main results

* `MainEquivalence.isPrincipal_of_discKer_pow_le`, `MainEquivalence.finite_maximalSpectrum_discRing`
* `MainEquivalence.exists_eq_mul_algebraMap_of_span_eq_top`: tuples without common zeros.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
open LanglandsSpectral Polynomial

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {K : Type u} [Field K] [Algebra k K]
  {y : I → ((Spec (.of K)).asOver (Spec (.of k)) ⟶ X)}

/-- Over a field the functions on the disc have finitely many maximal ideals. -/
theorem finite_maximalSpectrum_discRing : Finite (MaximalSpectrum (discRing y)) := by
  have := (isBandIdeal_discKer y).finite_quotient 1
  rw [pow_one] at this
  have : IsArtinianRing (discRing y ⧸ discKer y 0) := .of_finite K _
  have hle (m : MaximalSpectrum (discRing y)) : discKer y 0 ≤ m.1 :=
    (discKer_le_jacobson y).trans fun _ hs => Ideal.mem_sInf.1 hs ⟨bot_le, m.2⟩
  refine Finite.of_injective (fun m => (⟨m.1.map (Ideal.Quotient.mk (discKer y 0)),
    have := m.2
    .map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective (by simpa using hle m)⟩ :
      MaximalSpectrum (discRing y ⧸ discKer y 0))) fun m n h => ?_
  ext1
  rw [← Ideal.comap_map_mk (hle m), ← Ideal.comap_map_mk (hle n)]
  exact congrArg (Ideal.comap _) (congrArg MaximalSpectrum.asIdeal h)

/-- **Over a field finitely generated ideals of functions on the disc** that contain a power of the
ideal of the points are principal. -/
theorem isPrincipal_of_discKer_pow_le {𝔟 : Ideal (discRing y)} (h𝔟 : 𝔟.FG) {M : ℕ}
    (hM : discKer y 0 ^ M ≤ 𝔟) : 𝔟.IsPrincipal := by
  obtain ⟨t, ht⟩ := (isMonogenicOfDegree_discKer (isDiscInclusion_discInclusion y)).exists_generator
    ⊥ Ideal.bot_isMaximal (M + 1)
  let f : K[X] →ₐ[K] discRing y := aeval t
  obtain ⟨p, hp⟩ := IsPrincipalIdealRing.principal (𝔟.comap f)
  refine ⟨f p, le_antisymm ?_ ?_⟩
  · refine Submodule.le_of_le_smul_of_le_jacobson_bot h𝔟 (discKer_le_jacobson y) fun s hs => ?_
    obtain ⟨q, hq⟩ := ht s
    rw [Ideal.map_bot, sup_bot_eq, pow_succ'] at hq
    have hq' : s - f q ∈ discKer y 0 • 𝔟 := Ideal.mul_mono_right hM hq
    have hqp : q ∈ 𝔟.comap f := by
      have h := sub_mem hs (Submodule.smul_le_right hq')
      rwa [sub_sub_cancel] at h
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 (hp.le hqp)
    exact Submodule.mem_sup.2 ⟨f (r * p),
      Ideal.mem_span_singleton'.2 ⟨f r, (map_mul f r p).symm⟩, _, hq', add_sub_cancel _ _⟩
  · rw [Ideal.submodule_span_eq, Ideal.span_singleton_le_iff_mem]
    exact hp.ge (Ideal.mem_span_singleton_self p)

/-- Over a field the functions on the punctured disc are fractions whose denominators are powers of
one function. -/
theorem exists_isLocalization_puncturedRing : ∃ ϖ : discRing y, discKer y 0 = Ideal.span {ϖ} ∧
    IsLocalization.Away ϖ (puncturedRing y) := by
  have hy := isBandIdeal_discKer y
  obtain ⟨ϖ, hϖ⟩ := isPrincipal_of_discKer_pow_le hy.fg (pow_one (discKer y 0)).le
  have hu : IsUnit (algebraMap (discRing y) (puncturedRing y) ϖ) := by
    rw [← Ideal.span_singleton_eq_top, ← hy.map_eq_top, hϖ]
    exact (Set.image_singleton ▸ Ideal.map_span _ _).symm
  refine ⟨ϖ, hϖ, .mk ϖ hu (fun z => ?_) fun a b h => ⟨0, by rw [hy.injective h]⟩⟩
  obtain ⟨N, hN⟩ := hy.exists_pow_mul_mem z
  obtain ⟨a, ha⟩ := hN (ϖ ^ N) (Ideal.pow_mem_pow (hϖ ▸ Ideal.mem_span_singleton_self ϖ) N)
  exact ⟨N, a, by rw [ha, map_pow, mul_comm]⟩

/-- **A tuple of functions on the punctured disc without common zeros** is, over a field, the
multiple of a tuple of functions on the disc without common zeros. -/
theorem exists_eq_mul_algebraMap_of_span_eq_top {ι : Type*} [Finite ι] {w : ι → puncturedRing y}
    (hw : Ideal.span (Set.range w) = ⊤) : ∃ b : puncturedRing y, IsUnit b ∧ ∃ u : ι → discRing y,
      Ideal.span (Set.range u) = ⊤ ∧ ∀ i, w i = b * algebraMap _ _ (u i) := by
  have := Fintype.ofFinite ι
  obtain ⟨ϖ, hϖ, _⟩ := exists_isLocalization_puncturedRing (y := y)
  have hy := isBandIdeal_discKer y
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers ϖ) w
  choose a ha using hs
  obtain ⟨c, hc⟩ := IsLocalization.map_units (puncturedRing y) s
  have hw' (i) : w i = ↑c⁻¹ * algebraMap _ _ (a i) := by
    rw [ha, Algebra.smul_def, ← hc, Units.inv_mul_cancel_left]
  -- the ideal of the regular multiples contains a power of the ideal of the points
  have htop : (Ideal.span (Set.range a)).map (algebraMap _ (puncturedRing y)) = ⊤ := by
    rw [← top_le_iff, ← hw, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [hw']
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩))
  obtain ⟨_, ⟨M, rfl⟩, hM⟩ := Set.not_disjoint_iff.1 fun h =>
    (IsLocalization.map_algebraMap_ne_top_iff_disjoint (Submonoid.powers ϖ) _ _).2 h htop
  obtain ⟨b, hb⟩ := isPrincipal_of_discKer_pow_le ⟨Set.finite_range a |>.toFinset, by simp⟩
    (show discKer y 0 ^ M ≤ Ideal.span (Set.range a) by
      rwa [hϖ, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem])
  have hbu : IsUnit (algebraMap _ (puncturedRing y) b) := by
    rw [← Ideal.span_singleton_eq_top, ← htop, hb]
    exact (Set.image_singleton ▸ Ideal.map_span _ _).symm
  choose u hu using fun i => Ideal.mem_span_singleton'.1 (hb.le (Ideal.subset_span ⟨i, rfl⟩))
  refine ⟨↑c⁻¹ * algebraMap _ _ b, c⁻¹.isUnit.mul hbu, u, ?_, fun i => ?_⟩
  · obtain ⟨r, hr⟩ := Ideal.mem_span_range_iff_exists_fun.1
      (hb.ge (Ideal.mem_span_singleton_self b))
    refine (Ideal.eq_top_iff_one _).2 (Ideal.mem_span_range_iff_exists_fun.2 ⟨r, hy.injective
      (hbu.mul_right_cancel ?_)⟩)
    rw [← map_mul, ← map_mul, one_mul, Finset.sum_mul]
    refine congrArg _ (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hr)
    rw [mul_assoc, hu]
  · rw [hw', ← hu, map_mul]
    ring

end MainEquivalence
