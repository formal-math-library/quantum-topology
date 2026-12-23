import Canon.Other.Proofs.Knot.Sphere.Unknot

/-!
# The standard tube about the great circle

The map `(z, w) ↦ (z, w) / √(1 + |w|²)` identifies `S¹ × ℂ` with the part of the sphere where the
first two coordinates do not both vanish, that is the complement of the complementary great circle.
-/

noncomputable section

namespace Canon

open Topology SphereThree

/-- The squared distance from the axis plane of the complementary circle. -/
def axisRadiusSq (q : SphereThree) : ℝ := q.1 0 ^ 2 + q.1 1 ^ 2

lemma one_add_normSq_pos (w : ℂ) : 0 < 1 + Complex.normSq w := by
  linarith [Complex.normSq_nonneg w]

lemma sq_re_add_sq_im (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have := Circle.normSq_coe z
  rw [Complex.normSq_apply] at this
  linear_combination this

lemma axisRadiusSq_standardTubeMap (p : Circle × ℂ) :
    axisRadiusSq (standardTubeMap p) = 1 / (1 + Complex.normSq p.2) := by
  have hp := one_add_normSq_pos p.2
  simp only [axisRadiusSq, standardTubeMap, mk', Matrix.cons_val]
  rw [div_pow, div_pow, Real.sq_sqrt hp.le, ← add_div, sq_re_add_sq_im]

lemma axisRadiusSq_standardTubeMap_pos (p : Circle × ℂ) :
    0 < axisRadiusSq (standardTubeMap p) := by
  rw [axisRadiusSq_standardTubeMap]
  exact div_pos one_pos (one_add_normSq_pos _)

lemma continuous_standardTubeMap : Continuous standardTubeMap := by
  have h : Continuous fun p : Circle × ℂ => Real.sqrt (1 + Complex.normSq p.2) :=
    Real.continuous_sqrt.comp (continuous_const.add
      (Complex.continuous_normSq.comp continuous_snd))
  have hne : ∀ p : Circle × ℂ, Real.sqrt (1 + Complex.normSq p.2) ≠ 0 :=
    fun p => (Real.sqrt_pos.2 (one_add_normSq_pos p.2)).ne'
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i <;> simp <;> refine Continuous.div ?_ h hne <;> fun_prop

/-- The circle coordinate of the inverse of the standard tube. -/
def standardTubeAngle (q : {q : SphereThree // 0 < axisRadiusSq q}) : Circle :=
  ⟨⟨q.1.1 0 / Real.sqrt (axisRadiusSq q.1), q.1.1 1 / Real.sqrt (axisRadiusSq q.1)⟩,
    mem_sphere_zero_iff_norm.2 <| by
      rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one, ← sq, ← sq, div_pow, div_pow,
        Real.sq_sqrt q.2.le, ← add_div]
      exact div_self q.2.ne'⟩

/-- `S¹ × ℂ` is the part of the sphere off the complementary great circle. -/
def standardTubeHomeomorph : Circle × ℂ ≃ₜ {q : SphereThree // 0 < axisRadiusSq q} where
  toFun p := ⟨standardTubeMap p, axisRadiusSq_standardTubeMap_pos p⟩
  invFun q := (standardTubeAngle q,
    ⟨q.1.1 2 / Real.sqrt (axisRadiusSq q.1), q.1.1 3 / Real.sqrt (axisRadiusSq q.1)⟩)
  left_inv p := by
    have hr := one_add_normSq_pos p.2
    have hs : Real.sqrt (axisRadiusSq (standardTubeMap p)) =
        1 / Real.sqrt (1 + Complex.normSq p.2) := by
      rw [axisRadiusSq_standardTubeMap, Real.sqrt_div zero_le_one, Real.sqrt_one]
    have hne := (Real.sqrt_pos.2 hr).ne'
    refine Prod.ext (Subtype.ext ?_) ?_ <;> apply Complex.ext <;>
      simp [standardTubeAngle, hs] <;> simp [standardTubeMap, mk'] <;> field_simp
  right_inv q := by
    obtain ⟨q, hq⟩ := q
    have hne := (Real.sqrt_pos.2 hq).ne'
    have hn : Real.sqrt (1 + Complex.normSq ⟨q.1 2 / Real.sqrt (axisRadiusSq q),
        q.1 3 / Real.sqrt (axisRadiusSq q)⟩) = 1 / Real.sqrt (axisRadiusSq q) := by
      have e : 1 + Complex.normSq ⟨q.1 2 / Real.sqrt (axisRadiusSq q),
          q.1 3 / Real.sqrt (axisRadiusSq q)⟩ = 1 / axisRadiusSq q := by
        rw [Complex.normSq_mk, ← sq, ← sq, div_pow, div_pow, Real.sq_sqrt hq.le]
        have := hq.ne'
        field_simp
        have := sq_sum_eq_one q
        simp only [axisRadiusSq] at this ⊢
        linarith
      rw [e, Real.sqrt_div zero_le_one, Real.sqrt_one]
    refine Subtype.ext (Subtype.ext ?_)
    ext i
    fin_cases i <;> simp only [standardTubeMap, mk', standardTubeAngle, hn] <;> simp <;> field_simp
  continuous_toFun := continuous_standardTubeMap.subtype_mk _
  continuous_invFun := by
    have h : Continuous fun q : {q : SphereThree // 0 < axisRadiusSq q} =>
        Real.sqrt (axisRadiusSq q.1) := by unfold axisRadiusSq; fun_prop
    have hne : ∀ q : {q : SphereThree // 0 < axisRadiusSq q},
        Real.sqrt (axisRadiusSq q.1) ≠ 0 := fun q => (Real.sqrt_pos.2 q.2).ne'
    have hc : ∀ i : Fin 4, Continuous fun q : {q : SphereThree // 0 < axisRadiusSq q} =>
        q.1.1 i / Real.sqrt (axisRadiusSq q.1) := fun i => by
      refine Continuous.div ?_ h hne
      fun_prop
    exact (((Complex.equivRealProdCLM.symm.continuous.comp ((hc 0).prodMk (hc 1)))).subtype_mk
      _).prodMk (Complex.equivRealProdCLM.symm.continuous.comp ((hc 2).prodMk (hc 3)))

lemma isOpen_axisRadiusSq_pos : IsOpen {q : SphereThree | 0 < axisRadiusSq q} :=
  isOpen_lt continuous_const (by unfold axisRadiusSq; fun_prop)

lemma isOpenEmbedding_standardTubeMap : IsOpenEmbedding standardTubeMap :=
  isOpen_axisRadiusSq_pos.isOpenEmbedding_subtypeVal.comp standardTubeHomeomorph.isOpenEmbedding

lemma range_standardTubeMap :
    Set.range standardTubeMap = {q : SphereThree | 0 < axisRadiusSq q} :=
  Set.Subset.antisymm (Set.range_subset_iff.2 axisRadiusSq_standardTubeMap_pos) fun q hq =>
    ⟨standardTubeHomeomorph.symm ⟨q, hq⟩,
      congrArg Subtype.val (standardTubeHomeomorph.apply_symm_apply ⟨q, hq⟩)⟩

lemma isTube_standardTube : IsTube standardTube :=
  ⟨standardTubeMap, isOpenEmbedding_standardTubeMap, fun _ => rfl⟩

lemma tubeCore_standardTube : tubeCore standardTube = standardCircle := by
  ext q
  constructor
  · rintro ⟨z, rfl⟩
    constructor <;> simp [standardTube, SolidTorus.core, standardTubeMap, mk']
  · rintro ⟨h2, h3⟩
    have hs := sq_sum_eq_one q
    rw [h2, h3] at hs
    refine ⟨⟨⟨q.1 0, q.1 1⟩, mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
    · rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
      linarith
    · show standardTubeMap (_, 0) = q
      ext i
      fin_cases i <;> simp [standardTubeMap, mk', h2, h3] <;> rfl

/-- The exchange of the two coordinate planes, `(a, b, c, d) ↦ (c, d, a, b)`. -/
def planeSwap : SphereThree ≃ₜ SphereThree where
  toFun q := mk' !₂[q.1 2, q.1 3, q.1 0, q.1 1] (by
    have := sq_sum_eq_one q
    simp only [Matrix.cons_val]
    linarith)
  invFun q := mk' !₂[q.1 2, q.1 3, q.1 0, q.1 1] (by
    have := sq_sum_eq_one q
    simp only [Matrix.cons_val]
    linarith)
  left_inv q := by ext i; fin_cases i <;> simp [mk']
  right_inv q := by ext i; fin_cases i <;> simp [mk']
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i <;> simp <;> fun_prop

lemma isTameKnot_standardCircle : IsTameKnot standardCircle :=
  ⟨standardTube, isTube_standardTube, tubeCore_standardTube⟩

lemma range_planeSwap_comp_standardTubeMap :
    Set.range (planeSwap ∘ standardTubeMap) = standardCircleᶜ := by
  ext q
  rw [Set.range_comp, range_standardTubeMap, ← Homeomorph.preimage_symm]
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_compl_iff, standardCircle, axisRadiusSq]
  show 0 < q.1 2 ^ 2 + q.1 3 ^ 2 ↔ _
  constructor
  · rintro h ⟨h2, h3⟩
    rw [h2, h3] at h
    norm_num at h
  · intro h
    rcases not_and_or.1 h with h2 | h3
    · positivity
    · positivity

/-- The complement of the great circle is an open solid torus. -/
def standardCircleComplHomeomorph : Circle × ℂ ≃ₜ ↥standardCircleᶜ :=
  ((planeSwap.isOpenEmbedding.comp isOpenEmbedding_standardTubeMap).isEmbedding.toHomeomorph).trans
    (Homeomorph.setCongr range_planeSwap_comp_standardTubeMap)

end Canon
