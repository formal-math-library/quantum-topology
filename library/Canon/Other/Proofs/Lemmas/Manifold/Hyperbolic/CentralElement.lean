import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Commutation

/-!
# A uniformizing group with a central element has infinite covolume

If a fixed-point-free Poincaré extension is conjugated to a translation or to a dilation, a
rescaling of the height, respectively of the base, commutes with every isometry that commutes with
it and multiplies the hyperbolic measure by a constant other than one. So it carries a fundamental
domain to one of different measure, unless both are infinite.

## Main results

* `Canon.IsUniformizingGroup.measure_eq_top_of_central`
-/

noncomputable section

open MeasureTheory Set Topology
open scoped MatrixGroups ComplexConjugate ENNReal

namespace Canon.UpperHalfSpace3

/-- The map `(z, t) ↦ (a z, c t)` for positive `a` and `c`. -/
def stretch (a c : ℝ) (ha : 0 < a) (hc : 0 < c) : UpperHalfSpace3 ≃ₜ UpperHalfSpace3 where
  toFun p := ⟨a * p.base, c * p.height, mul_pos hc p.height_pos⟩
  invFun p := ⟨(a : ℂ)⁻¹ * p.base, c⁻¹ * p.height, mul_pos (inv_pos.2 hc) p.height_pos⟩
  left_inv p := by
    have : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
    ext1 <;> simp [this, hc.ne']
  right_inv p := by
    have : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
    ext1 <;> simp [this, hc.ne']
  continuous_toFun := by
    refine isInducing_toEuclidean.continuous_iff.2 ?_
    have h := (coordinateMap a 0 1 c).continuous.comp continuous_toEuclidean
    convert h using 1
    funext p
    simp [coordinateMap_apply, toEuclidean]
  continuous_invFun := by
    refine isInducing_toEuclidean.continuous_iff.2 ?_
    have h := (coordinateMap a⁻¹ 0 1 c⁻¹).continuous.comp continuous_toEuclidean
    convert h using 1
    funext p
    simp [coordinateMap_apply, toEuclidean, ← Complex.ofReal_inv]

theorem stretch_apply {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (p : UpperHalfSpace3) :
    stretch a c ha hc p = ⟨a * p.base, c * p.height, mul_pos hc p.height_pos⟩ := rfl

/-- The preimage of a set under `(z, t) ↦ (a z, c t)` has `c² / a²` times its measure. -/
theorem map_stretch_hyperbolicMeasure {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    hyperbolicMeasure.map (stretch a c ha hc) =
      ENNReal.ofReal (c ^ 2 / a ^ 2) • hyperbolicMeasure := by
  set Ψ := stretch a c ha hc
  set L := coordinateMap a 0 1 c with hL
  have hΨ : ∀ p, L p.toEuclidean = (Ψ p).toEuclidean := fun p => by
    simp [L, Ψ, stretch, coordinateMap_apply, toEuclidean]
  refine Measure.ext fun s hs => ?_
  have ht : MeasurableSet (Ψ ⁻¹' s) := hs.preimage Ψ.continuous.measurable
  rw [Measure.map_apply Ψ.continuous.measurable hs, Measure.smul_apply, smul_eq_mul,
    hyperbolicMeasure_apply ht, hyperbolicMeasure_apply hs,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have himage : toEuclidean '' s = L '' (toEuclidean '' (Ψ ⁻¹' s)) := by
    rw [← image_comp, show L ∘ toEuclidean = toEuclidean ∘ Ψ from funext hΨ, image_comp,
      image_preimage_eq s Ψ.surjective]
  have hinj : InjOn L (toEuclidean '' (Ψ ⁻¹' s)) := by
    rintro _ ⟨p, _, rfl⟩ _ ⟨q, _, rfl⟩ h
    rw [hΨ, hΨ] at h
    exact congrArg _ (Ψ.injective (toEuclidean_injective h))
  rw [himage, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (measurableEmbedding_toEuclidean.measurableSet_image.2 ht) (f' := fun _ => L)
    (fun x _ => L.hasFDerivAt.hasFDerivWithinAt) hinj]
  refine setLIntegral_congr_fun (measurableEmbedding_toEuclidean.measurableSet_image.2 ht) ?_
  rintro _ ⟨p, _, rfl⟩
  have hp : (p.toEuclidean 2) = p.height := rfl
  have h2 : (Ψ p).toEuclidean 2 = c * p.height := rfl
  dsimp only
  rw [hΨ, hp, h2]
  simp only [hL, det_coordinateMap]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  have := p.height_pos
  rw [abs_of_nonneg (by positivity)]
  field_simp
  ring

/-- A triangular matrix acts affinely on the base and linearly on the height. -/
theorem triangular_smul {g : SL(2, ℂ)} (hg : g 1 0 = 0) (p : UpperHalfSpace3) :
    (g • p).base = (g 0 0 * p.base + g 0 1) / g 1 1 ∧
      (g • p).height = p.height / Complex.normSq (g 1 1) := by
  have hd : g 1 1 ≠ 0 := fun h => by
    have hdet := g.det_coe
    rw [Matrix.det_fin_two, h, hg] at hdet
    simp at hdet
  constructor
  · rw [smul_def]
    simp [poincareExtension, heightFactor, hg]
    rw [Complex.normSq_eq_conj_mul_self]
    have hd' : conj (g 1 1) ≠ 0 := by simpa using hd
    field_simp
  · rw [smul_def]
    simp [poincareExtension, heightFactor, hg]

/-- A rescaling that commutes with all isometries commuting with `toIsometryEquiv g` and
multiplies the measure by a constant other than one. -/
def HasScaling (g : SL(2, ℂ)) : Prop :=
  ∃ (Ψ : UpperHalfSpace3 ≃ₜ UpperHalfSpace3) (r : ℝ≥0∞), r ≠ 1 ∧ r ≠ 0 ∧
    hyperbolicMeasure.map Ψ = r • hyperbolicMeasure ∧
    ∀ e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3, Commute e (toIsometryEquiv g) →
      ∀ p, Ψ (e p) = e (Ψ p)

/-- A Poincaré extension whose conjugate has such a rescaling has one itself. -/
theorem HasScaling.of_conj {g : SL(2, ℂ)} (k : SL(2, ℂ)) (h : HasScaling (k * g * k⁻¹)) :
    HasScaling g := by
  obtain ⟨Ψ, r, hr, hr0, hm, hcomm⟩ := h
  set K : UpperHalfSpace3 ≃ₜ UpperHalfSpace3 := (toIsometryEquiv k).toHomeomorph with hK
  have hKm : hyperbolicMeasure.map K = hyperbolicMeasure :=
    (measurePreserving_isometryEquiv (toIsometryEquiv k)).map_eq
  have hKm' : hyperbolicMeasure.map K.symm = hyperbolicMeasure :=
    (measurePreserving_isometryEquiv (toIsometryEquiv k).symm).map_eq
  refine ⟨(K.trans Ψ).trans K.symm, r, hr, hr0, ?_, fun e he p => ?_⟩
  · rw [show ⇑((K.trans Ψ).trans K.symm) = K.symm ∘ (Ψ ∘ K) from rfl,
      ← Measure.map_map K.symm.continuous.measurable (Ψ.continuous.comp K.continuous).measurable,
      ← Measure.map_map Ψ.continuous.measurable K.continuous.measurable, hKm, hm,
      Measure.map_smul (c := r), hKm']
  · set k' := toIsometryEquiv k
    have hc : Commute (k' * e * k'⁻¹) (toIsometryEquiv (k * g * k⁻¹)) := by
      rw [map_mul, map_mul, map_inv]
      exact (Commute.conj_iff k').2 he
    show k'.symm (Ψ (k' (e p))) = e (k'.symm (Ψ (k' p)))
    have := hcomm _ hc (k' p)
    simp only [IsometryEquiv.mul_apply] at this
    rw [show k'⁻¹ (k' p) = p from k'.symm_apply_apply p] at this
    rw [this, k'.symm_apply_apply]
    rfl

/-- An isometry commuting with `toIsometryEquiv g` comes from a matrix that commutes with `g`, or
carries its conjugate to it, up to sign. -/
theorem exists_entries_of_commute {g : SL(2, ℂ)} {e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3}
    (h : Commute e (toIsometryEquiv g)) :
    ∃ (k : SL(2, ℂ)) (u : ℂ), (u = 1 ∨ u = -1) ∧
      (((∀ p, e p = k • p) ∧ ∀ i j, (k * g) i j = u * (g * k) i j) ∨
        ((∀ p, e p = k • conjugation p) ∧
          ∀ i j, (k * Matrix.SpecialLinearGroup.map (starRingEnd ℂ) g) i j = u * (g * k) i j)) := by
  have key : ∀ A B : SL(2, ℂ), (∀ p : UpperHalfSpace3, A • p = B • p) →
      ∃ u : ℂ, (u = 1 ∨ u = -1) ∧ ∀ i j, A i j = u * B i j := fun A B hAB => by
    rcases eq_one_or_eq_neg_one_of_forall_smul_eq (a := B⁻¹ * A)
      (fun p => by rw [mul_smul, inv_smul_eq_iff, hAB]) with h1 | h1
    · refine ⟨1, Or.inl rfl, fun i j => ?_⟩
      rw [one_mul, eq_mul_of_inv_mul_eq h1, mul_one]
    · refine ⟨-1, Or.inr rfl, fun i j => ?_⟩
      rw [eq_mul_of_inv_mul_eq h1, mul_neg, mul_one, Matrix.SpecialLinearGroup.coe_neg,
        neg_one_mul]
      rfl
  have happ : ∀ p, e (g • p) = g • e p := fun p => by
    simpa [IsometryEquiv.mul_apply, toIsometryEquiv_apply] using
      congrArg (fun f : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3 => f p) h.eq
  obtain ⟨k, hk | hk⟩ := exists_eq_smul_or_eq_smul_conjugation e.isometry
  · obtain ⟨u, hu, hent⟩ := key (k * g) (g * k) fun p => by
      rw [mul_smul, mul_smul, ← hk, ← hk, happ]
    exact ⟨k, u, hu, Or.inl ⟨hk, hent⟩⟩
  · obtain ⟨u, hu, hent⟩ := key (k * Matrix.SpecialLinearGroup.map (starRingEnd ℂ) g) (g * k)
      fun p => by
      obtain ⟨q, rfl⟩ : ∃ q, conjugation q = p := conjugation.surjective p
      rw [mul_smul, mul_smul, ← conjugation_smul, ← hk, ← hk, happ]
    exact ⟨k, u, hu, Or.inr ⟨hk, hent⟩⟩

/-- A translation has a rescaling: the height is stretched. -/
theorem hasScaling_of_translation {g : SL(2, ℂ)} (hg : g 1 0 = 0) (hsq : g 0 0 * g 0 0 = 1)
    (hb : g 0 1 ≠ 0) : HasScaling g := by
  have hdet := g.det_coe
  rw [Matrix.det_fin_two, hg] at hdet
  have hd : g 1 1 = g 0 0 := by linear_combination g 0 0 * hdet - g 1 1 * hsq
  have ha : g 0 0 = 1 ∨ g 0 0 = -1 := mul_self_eq_one_iff.1 hsq
  refine ⟨stretch 1 2 one_pos two_pos, _, ?_, ?_, map_stretch_hyperbolicMeasure one_pos two_pos,
    fun e he p => ?_⟩
  · norm_num
  · norm_num
  obtain ⟨k, u, hu, hcase⟩ := exists_entries_of_commute he
  have hk : k 1 0 = 0 ∧ ((∀ p, e p = k • p) ∨ ∀ p, e p = k • conjugation p) := by
    rcases hcase with ⟨hk, hent⟩ | ⟨hk, hent⟩
    · refine ⟨?_, Or.inl hk⟩
      have h10 := hent 1 0
      have h11 := hent 1 1
      simp [Matrix.mul_apply, Fin.sum_univ_two, hg, hd] at h10 h11
      rcases hu with rfl | rfl <;> rcases ha with h | h <;> simp [h] at h10 h11 <;> grind
    · refine ⟨?_, Or.inr hk⟩
      have h10 := hent 1 0
      have h11 := hent 1 1
      simp [Matrix.mul_apply, Fin.sum_univ_two, hg, hd] at h10 h11
      rcases hu with rfl | rfl <;> rcases ha with h | h <;> simp [h] at h10 h11 <;> grind
  obtain ⟨hk0, hk | hk⟩ := hk
  · rw [hk, hk, stretch_apply, stretch_apply]
    ext1
    · simp [(triangular_smul hk0 _).1]
    · simp [(triangular_smul hk0 _).2]; ring
  · rw [hk, hk, stretch_apply, stretch_apply]
    ext1
    · simp [(triangular_smul hk0 _).1, conjugation]
    · simp [(triangular_smul hk0 _).2, conjugation]; ring

/-- A dilation has a rescaling: the base is stretched. -/
theorem hasScaling_of_diagonal {g : SL(2, ℂ)} (hg : g 1 0 = 0) (hb : g 0 1 = 0)
    (hn : Complex.normSq (g 0 0) ≠ 1) : HasScaling g := by
  have hdet := g.det_coe
  rw [Matrix.det_fin_two, hg, hb] at hdet
  simp at hdet
  refine ⟨stretch 2 1 two_pos one_pos, _, ?_, ?_, map_stretch_hyperbolicMeasure two_pos one_pos,
    fun e he p => ?_⟩
  · rw [Ne, ENNReal.ofReal_eq_one]; norm_num
  · norm_num
  obtain ⟨k, u, hu, hcase⟩ := exists_entries_of_commute he
  have hnorm : Complex.normSq (g 0 0) * Complex.normSq (g 1 1) = 1 := by
    rw [← map_mul, hdet, map_one]
  have hne : Complex.normSq (g 0 0) ≠ Complex.normSq (g 1 1) := fun h => hn (by
    rw [← h] at hnorm
    nlinarith [Complex.normSq_nonneg (g 0 0)])
  have hus : Complex.normSq u = 1 := by rcases hu with rfl | rfl <;> simp
  have hzero : ∀ {a b x : ℂ}, x * a = u * (b * x) → Complex.normSq a ≠ Complex.normSq b → x = 0 :=
    fun {a b x} h hab => by
      by_contra hx
      have := congrArg Complex.normSq h
      simp only [map_mul, hus, one_mul] at this
      rw [mul_comm (Complex.normSq b)] at this
      exact hab (mul_left_cancel₀ (by simpa using hx) this)
  have hk : k 1 0 = 0 ∧ k 0 1 = 0 ∧ ((∀ p, e p = k • p) ∨ ∀ p, e p = k • conjugation p) := by
    rcases hcase with ⟨hk, hent⟩ | ⟨hk, hent⟩
    · have h10 := hent 1 0
      have h01 := hent 0 1
      simp [Matrix.mul_apply, Fin.sum_univ_two, hg, hb] at h10 h01
      exact ⟨hzero h10 hne, hzero h01 hne.symm, Or.inl hk⟩
    · have h10 := hent 1 0
      have h01 := hent 0 1
      simp [Matrix.mul_apply, Fin.sum_univ_two, hg, hb] at h10 h01
      exact ⟨hzero h10 (by rw [Complex.normSq_conj]; exact hne),
        hzero h01 (by rw [Complex.normSq_conj]; exact hne.symm), Or.inr hk⟩
  obtain ⟨hk0, hk1, hk | hk⟩ := hk
  · rw [hk, hk, stretch_apply, stretch_apply]
    ext1
    · simp [(triangular_smul hk0 _).1, hk1]; ring
    · simp [(triangular_smul hk0 _).2]
  · rw [hk, hk, stretch_apply, stretch_apply]
    ext1
    · simp [(triangular_smul hk0 _).1, hk1, conjugation,
        Complex.conj_ofNat]; ring
    · simp [(triangular_smul hk0 _).2, conjugation,
        Complex.conj_ofNat]

/-- A Poincaré extension without fixed points has a rescaling. -/
theorem hasScaling_of_free {g : SL(2, ℂ)} (hfree : ∀ p : UpperHalfSpace3, g • p ≠ p) :
    HasScaling g := by
  suffices key : ∀ g : SL(2, ℂ), g 1 0 = 0 → (∀ p : UpperHalfSpace3, g • p ≠ p) → HasScaling g by
    by_cases hc : g 1 0 = 0
    · exact key g hc hfree
    obtain ⟨z, hz⟩ : ∃ z : ℂ, g 1 0 * (z * z) + (g 1 1 - g 0 0) * z + -g 0 1 = 0 :=
      let ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (k := ℂ)
        (discrim (g 1 0) (g 1 1 - g 0 0) (-g 0 1)) two_pos
      exists_quadratic_eq_zero hc ⟨s, by rw [← hs, sq]⟩
    set h : SL(2, ℂ) := inversionMatrix * translationMatrix (-z)
    refine .of_conj h (key _ ?_ fun p hp => hfree (h⁻¹ • p) ?_)
    · simp only [h, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv]
      simp [inversionMatrix, translationMatrix, Matrix.adjugate_fin_two, Matrix.mul_apply,
        Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      linear_combination hz
    · rw [mul_smul, mul_smul] at hp
      exact eq_inv_smul_iff.2 hp
  intro g hg hfree
  have hdet := g.det_coe
  rw [Matrix.det_fin_two, hg] at hdet
  simp at hdet
  by_cases hsq : g 0 0 * g 0 0 = 1
  · refine hasScaling_of_translation hg hsq fun hb => hfree default ?_
    have hd : g 1 1 = g 0 0 := by linear_combination g 0 0 * hdet - g 1 1 * hsq
    ext1 <;> rcases mul_self_eq_one_iff.1 hsq with h | h <;>
      simp [(triangular_smul hg _).1, (triangular_smul hg _).2, hb, hd, h]
  have hne : g 0 0 - g 1 1 ≠ 0 := fun h => hsq (by linear_combination hdet + g 0 0 * h)
  set t : SL(2, ℂ) := translationMatrix (g 0 1 / (g 0 0 - g 1 1))
  refine .of_conj t (hasScaling_of_diagonal ?_ ?_ fun hn => ?_)
  · simp only [t, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv]
    simp [translationMatrix, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two, hg]
  · simp only [t, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv]
    simp [translationMatrix, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two, hg]
    field_simp
    ring
  · have hn' : Complex.normSq (g 0 0) = 1 := by
      simp only [t, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv] at hn
      simpa [translationMatrix, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two, hg]
        using hn
    have hd : Complex.normSq (g 1 1) = 1 := by
      have := congrArg Complex.normSq hdet
      rwa [map_mul, hn', one_mul, map_one] at this
    have hd0 : g 1 1 ≠ 0 := fun h => by simp [h] at hd
    refine hfree ⟨g 0 1 / (g 1 1 - g 0 0), 1, one_pos⟩ ?_
    have hne' : g 1 1 - g 0 0 ≠ 0 := fun h => hne (by linear_combination -h)
    ext1
    · rw [(triangular_smul hg _).1]
      field_simp
      ring
    · rw [(triangular_smul hg _).2, hd, div_one]

end Canon.UpperHalfSpace3

namespace Canon.IsUniformizingGroup

open UpperHalfSpace3

/-- A uniformizing group with a central element that acts as a non-trivial Poincaré extension has
infinite covolume. -/
theorem measure_eq_top_of_central {X : Type*} [TopologicalSpace X]
    {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} (h : IsUniformizingGroup Γ X)
    {g : SL(2, ℂ)} (hg : toIsometryEquiv g ∈ Γ) (hne : toIsometryEquiv g ≠ 1)
    (hc : ∀ e ∈ Γ, Commute e (toIsometryEquiv g))
    {s : Set UpperHalfSpace3} (hs : IsFundamentalDomain Γ s hyperbolicMeasure) :
    hyperbolicMeasure s = ⊤ := by
  have hfree : ∀ p : UpperHalfSpace3, g • p ≠ p := fun p hp =>
    hne (congrArg Subtype.val (h.eq_one_of_smul_eq ⟨_, hg⟩ p hp))
  obtain ⟨Ψ, r, hr, hr0, hm, hcomm⟩ := hasScaling_of_free hfree
  have hq : Measure.QuasiMeasurePreserving Ψ hyperbolicMeasure hyperbolicMeasure :=
    ⟨Ψ.continuous.measurable, by rw [hm]; exact Measure.smul_absolutelyContinuous⟩
  have hfd : IsFundamentalDomain Γ (Ψ ⁻¹' s) hyperbolicMeasure :=
    hs.preimage_of_equiv hq Function.bijective_id fun γ x => hcomm γ (hc γ γ.2) x
  have heq : r * hyperbolicMeasure s = hyperbolicMeasure s := by
    have h1 : hyperbolicMeasure.map Ψ s = hyperbolicMeasure (Ψ ⁻¹' s) :=
      Ψ.toMeasurableEquiv.map_apply s
    rwa [hm, Measure.smul_apply, smul_eq_mul, h.measure_eq hfd hs] at h1
  by_contra htop
  have h0 : hyperbolicMeasure s = 0 := by
    by_contra h0
    exact hr ((ENNReal.mul_eq_right h0 htop).1 heq)
  have := h.countable
  have huniv := hs.measure_eq_tsum univ
  simp only [measure_mono_null inter_subset_right h0, tsum_zero] at huniv
  exact ENNReal.top_ne_zero (top_le_iff.1
    (hyperbolicMeasure_strip.ge.trans (measure_mono (subset_univ _))) ▸ huniv)

end Canon.IsUniformizingGroup

end
