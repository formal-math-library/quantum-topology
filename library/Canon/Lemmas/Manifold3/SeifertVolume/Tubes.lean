/-
Standard neighbourhoods in the space of fibres.
-/
import Canon.Lemmas.Manifold3.SeifertBoundary
import Canon.Lemmas.Manifold3.SeifertFibred.Base
import Canon.Lemmas.SingularHomology.Bounded.CircleModel
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Standard neighbourhoods in the space of fibres

In a compact Seifert fibred space, possibly with boundary, every point of the space of fibres has
arbitrarily small neighbourhoods whose preimages have bounded primitives relative to the boundary:
they are a disc times the circle around the core, and a box times the circle around a regular
fibre.  Every point also has a compact neighbourhood that embeds in the plane.

## Main results

* `Manifold3.SeifertFibration.exists_hasBoundedPrimitives_preimage`: the small neighbourhoods.
* `Manifold3.SeifertFibration.exists_isCompact_planar`: the planar neighbourhoods.
-/

noncomputable section

open Set Topology Metric SingularSubdivision

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M} {N : Set M} {p : ℤ} {q : ℕ}
  {e : N ≃ₜ closedBall (0 : ℂ) 1 × Circle}

/-- The projection of a point of a local model to the plane of its fibres. -/
def modelProj (p : ℤ) (q : ℕ) (e : N ≃ₜ closedBall (0 : ℂ) 1 × Circle) (y : N) : ℂ :=
  tubeProj p q (((e y).1 : ℂ), (e y).2)

theorem continuous_modelProj : Continuous (modelProj p q e) :=
  continuous_tubeProj.comp ((continuous_subtype_val.comp (continuous_fst.comp e.continuous)).prodMk
    (continuous_snd.comp e.continuous))

theorem modelProj_eq_iff (hpq : IsCoprime p q) (hq : q ≠ 0)
    (he : ∀ a b : N, S.fibres.r a b ↔ ∃ θ, e b = solidTorusAct p q θ (e a)) {a b : N} :
    modelProj p q e a = modelProj p q e b ↔ S.fibreMk a = S.fibreMk b := by
  rw [modelProj, modelProj, tubeProj_eq_iff hpq hq, S.fibreMk_eq_iff, he]
  refine exists_congr fun θ => ?_
  simp only [tubeAct, Prod.ext_iff, Subtype.ext_iff, solidTorusAct_fst, solidTorusAct_snd,
    zpow_natCast]

theorem norm_modelProj (y : N) : ‖modelProj p q e y‖ = ‖((e y).1 : ℂ)‖ ^ q := norm_tubeProj _

theorem mem_boundary_iff_norm_fst {U : Set M} (hU : IsOpen U) (hUN : U ⊆ N) {y : N}
    (hy : (y : M) ∈ U) :
    (y : M) ∈ TopManifold.boundary 3 M ↔ ‖((e y).1 : ℂ)‖ = 1 := by
  have hι : IsOpenEmbedding (inclusion hUN) := by
    refine ⟨IsEmbedding.inclusion hUN, ?_⟩
    rw [range_inclusion]
    exact hU.preimage continuous_subtype_val
  have h1 : e y ∈ TopManifold.boundary 3 (closedBall (0 : ℂ) 1 × Circle) ↔
      ‖((e y).1 : ℂ)‖ = 1 := by
    rw [TopManifold.boundary_solidTorus]
    rfl
  rw [← h1, TopManifold.mem_boundary_iff_of_isOpenEmbedding e.isOpenEmbedding]
  exact (TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 3) hU.isOpenEmbedding_subtypeVal
    ⟨y, hy⟩).trans (TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 3) hι ⟨y, hy⟩).symm

/-- A parametrised product in a local model gives a subset of the space of fibres whose preimage
has bounded primitives relative to the boundary. -/
theorem hasBoundedPrimitives_preimage_of_model [T2Space M] {U : Set M} (hU : IsOpen U)
    (hUN : U ⊆ N)
    (hsat : ∀ a ∈ N, ∀ b, S.fibres.r a b → b ∈ N)
    (he : ∀ a b : N, S.fibres.r a b ↔ ∃ θ, e b = solidTorusAct p q θ (e a))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C A : Set E} (hC : IsCompact C)
    (hCc : Convex ℝ C) (hA : Convex ℝ A) (hAC : A ⊆ C)
    (Φ : C(↥C × Circle, closedBall (0 : ℂ) 1 × Circle)) (hΦ : Function.Injective Φ)
    (hinv : ∀ z θ, solidTorusAct p q θ (Φ z) ∈ range Φ)
    (hΦU : ∀ z, (e.symm (Φ z) : M) ∈ U)
    (hΦA : ∀ z, ‖((Φ z).1 : ℂ)‖ = 1 ↔ (z.1 : E) ∈ A) :
    HasBoundedPrimitives (S.fibreMk ⁻¹' (S.fibreMk '' range fun z => (e.symm (Φ z) : M)))
      (TopManifold.boundary 3 M) := by
  have := isCompact_iff_compactSpace.1 hC
  let f : C(↥C × Circle, M) := ⟨fun z => (e.symm (Φ z) : M),
    continuous_subtype_val.comp (e.symm.continuous.comp Φ.continuous)⟩
  have hf : IsEmbedding f := (f.continuous.isClosedEmbedding
    (Subtype.val_injective.comp (e.symm.injective.comp hΦ))).isEmbedding
  have hrange : S.fibreMk ⁻¹' (S.fibreMk '' range f) = range f := by
    refine subset_antisymm ?_ (subset_preimage_image _ _)
    rintro y ⟨_, ⟨z, rfl⟩, hzy⟩
    have hr : S.fibres.r (e.symm (Φ z) : M) y := S.fibreMk_eq_iff.1 hzy
    have hyN : y ∈ N := hsat _ (e.symm (Φ z)).2 y hr
    obtain ⟨θ, hθ⟩ := (he _ ⟨y, hyN⟩).1 hr
    rw [e.apply_symm_apply] at hθ
    obtain ⟨z', hz'⟩ := hinv z θ
    refine ⟨z', ?_⟩
    change ((e.symm (Φ z') : N) : M) = y
    rw [hz', ← hθ, e.symm_apply_apply]
  rw [show (fun z => (e.symm (Φ z) : M)) = f from rfl, hrange]
  refine (hasBoundedPrimitives_prod_circle hCc hA hAC).image f hf ?_
  ext z
  exact (mem_boundary_iff_norm_fst hU hUN (hΦU z)).trans (by rw [e.apply_symm_apply]; exact hΦA z)

/-- A compact local model projects to a compact set that embeds in the plane. -/
theorem exists_continuousOn_injOn (hN : IsCompact N) (hpq : IsCoprime p q) (hq : q ≠ 0)
    (he : ∀ a b : N, S.fibres.r a b ↔ ∃ θ, e b = solidTorusAct p q θ (e a)) :
    ∃ χ : Quotient S.fibres → ℂ, ContinuousOn χ (S.fibreMk '' N) ∧
      InjOn χ (S.fibreMk '' N) := by
  classical
  have := isCompact_iff_compactSpace.1 hN
  have := S.t2Space_fibreSpace
  let χ : Quotient S.fibres → ℂ := fun b =>
    if h : ∃ y : N, S.fibreMk y = b then modelProj p q e h.choose else 0
  have hχ : ∀ y : N, χ (S.fibreMk y) = modelProj p q e y := fun y => by
    have h : ∃ y' : N, S.fibreMk y' = S.fibreMk y := ⟨y, rfl⟩
    change dite _ _ _ = _
    rw [dif_pos h, modelProj_eq_iff hpq hq he]
    exact h.choose_spec
  refine ⟨χ, ?_, ?_⟩
  · let g : N → ↥(S.fibreMk '' N) := fun y => ⟨S.fibreMk y, mem_image_of_mem _ y.2⟩
    have hg : Continuous g := (S.continuous_fibreMk.comp continuous_subtype_val).subtype_mk _
    have hgs : Function.Surjective g := by
      rintro ⟨_, y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
    rw [continuousOn_iff_continuous_domRestrict,
      (hg.isClosedMap.isQuotientMap hg hgs).continuous_iff]
    exact (continuous_modelProj (p := p) (q := q) (e := e)).congr fun y => (hχ y).symm
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    rw [hχ ⟨a, ha⟩, hχ ⟨b, hb⟩] at h
    exact (modelProj_eq_iff hpq hq he).1 h

/-- Every point of the space of fibres has a compact neighbourhood that embeds in the plane. -/
theorem SeifertFibration.exists_isCompact_planar (S : SeifertFibration M) (b : Quotient S.fibres) :
    ∃ K ∈ 𝓝 b, IsCompact K ∧
      ∃ χ : Quotient S.fibres → ℂ, ContinuousOn χ K ∧ InjOn χ K := by
  obtain ⟨x, rfl⟩ := S.fibreMk_surjective b
  obtain ⟨N, p, q, e, hN, -, hpq, hq, he⟩ := S.exists_nhds_nat x
  have hNc : IsCompact N := by
    have : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    exact isCompact_iff_compactSpace.2 e.symm.compactSpace
  exact ⟨_, S.isOpenMap_fibreMk.image_mem_nhds (mem_nhdsSet_iff_forall.1 hN x (S.fibres.refl x)),
    hNc.image S.continuous_fibreMk, exists_continuousOn_injOn hNc hpq hq he⟩

/-- In the plane of fibres the standard products around one fibre are small and wide. -/
theorem exists_product_parametrisation (hpq : IsCoprime p q) (hq : q ≠ 0)
    (a : closedBall (0 : ℂ) 1 × Circle) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C A : Set (ℝ × ℝ)) (Φ : C(↥C × Circle, closedBall (0 : ℂ) 1 × Circle)),
      IsCompact C ∧ Convex ℝ C ∧ Convex ℝ A ∧ A ⊆ C ∧ Function.Injective Φ ∧
        (∀ z θ, solidTorusAct p q θ (Φ z) ∈ range Φ) ∧
        (∀ z, dist (tubeProj p q (((Φ z).1 : ℂ), (Φ z).2))
          (tubeProj p q ((a.1 : ℂ), a.2)) < ε) ∧
        (∀ z, ‖((Φ z).1 : ℂ)‖ = 1 ↔ (z.1 : ℝ × ℝ) ∈ A) ∧
        range Φ ∈ 𝓝 a := by
  obtain ⟨⟨z₀, hz₀⟩, w₀⟩ := a
  by_cases h0 : z₀ = 0
  · subst h0
    -- a disc around the core, parametrised by the plane
    obtain ⟨η, hη, hη'⟩ := Metric.continuousAt_iff.1
      ((continuous_pow q (M := ℝ)).continuousAt (x := 0)) ε hε
    set r := min (η / 2) (1 / 2)
    have hr : 0 < r := lt_min (by positivity) (by norm_num)
    have hr1 : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
    let ι : ℝ × ℝ → ℂ := fun v => ⟨v.1, v.2⟩
    have hι : Continuous ι := Complex.equivRealProdCLM.symm.continuous
    let L : ℂ ≃ₗ[ℝ] ℝ × ℝ := Complex.equivRealProdLm
    set C : Set (ℝ × ℝ) := L '' closedBall (0 : ℂ) r
    have hιC : ∀ v ∈ C, ‖ι v‖ ≤ r := by
      rintro _ ⟨w, hw, rfl⟩
      exact mem_closedBall_zero_iff.1 hw
    have hC : IsCompact C :=
      (isCompact_closedBall _ _).image (by exact Complex.equivRealProdCLM.continuous)
    let Φ : C(↥C × Circle, closedBall (0 : ℂ) 1 × Circle) :=
      ⟨fun z => (⟨ι z.1, mem_closedBall_zero_iff.2 ((hιC _ z.1.2).trans hr1.le)⟩, z.2),
        ((hι.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk continuous_snd⟩
    have hrange : ∀ y : closedBall (0 : ℂ) 1 × Circle, ‖(y.1 : ℂ)‖ ≤ r → y ∈ range Φ := by
      intro y hy
      exact ⟨(⟨((y.1 : ℂ).re, (y.1 : ℂ).im), _, mem_closedBall_zero_iff.2 hy, rfl⟩, y.2),
        Prod.ext (Subtype.ext (Complex.ext rfl rfl)) rfl⟩
    refine ⟨C, ∅, Φ, hC, (convex_closedBall _ _).linear_image L.toLinearMap, convex_empty,
      empty_subset _, ?_, fun z θ => hrange _ ?_, fun z => ?_, fun z => ?_, ?_⟩
    · rintro ⟨u, s⟩ ⟨u', s'⟩ h
      simp only [Φ, ContinuousMap.coe_mk, Prod.mk.injEq, Subtype.mk.injEq] at h
      exact Prod.ext (Subtype.ext (Prod.ext (congrArg Complex.re h.1) (congrArg Complex.im h.1)))
        h.2
    · rw [solidTorusAct_fst, norm_mul, Circle.norm_coe, one_mul]
      exact hιC _ z.1.2
    · have hzero : tubeProj p q (((0 : ℂ)), w₀) = 0 := (tubeProj_eq_zero_iff hq).2 rfl
      rw [hzero, dist_zero_right, norm_tubeProj]
      have hsmall := hη' (x := ‖ι z.1‖) (by
        rw [dist_zero_right, norm_norm]
        exact ((hιC _ z.1.2).trans (min_le_left _ _)).trans_lt (by linarith))
      rwa [zero_pow hq, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hsmall
    · simp only [mem_empty_iff_false, iff_false]
      exact ne_of_lt ((hιC _ z.1.2).trans_lt hr1)
    · refine Filter.mem_of_superset ((isOpen_lt (continuous_norm.comp
        (continuous_subtype_val.comp continuous_fst)) continuous_const).mem_nhds
          (show ‖(0 : ℂ)‖ < r by rwa [norm_zero])) fun y hy => hrange y hy.le
  -- a box transverse to a regular fibre
  set ρ₀ := ‖z₀‖ with hρ₀
  have hρpos : 0 < ρ₀ := norm_pos_iff.2 h0
  have hρ1 : ρ₀ ≤ 1 := mem_closedBall_zero_iff.1 hz₀
  set v : ℂ := z₀ / (ρ₀ : ℂ) with hv
  have hvn : ‖v‖ = 1 := by
    rw [hv, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρpos, ← hρ₀,
      div_self hρpos.ne']
  let box : ℝ × ℝ → ℂ := fun u => (u.1 : ℂ) * Complex.exp ((u.2 : ℂ) * Complex.I) * v
  have hbox : Continuous box := by fun_prop
  have hbox0 : box (ρ₀, 0) = z₀ := by
    simp only [box, hv, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hρpos.ne')
  have hnorm : ∀ u : ℝ × ℝ, 0 ≤ u.1 → ‖box u‖ = u.1 := fun u hu => by
    simp [box, hvn, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hu]
  obtain ⟨η, hη, hη'⟩ := Metric.continuousAt_iff.1
    (((continuous_tubeProj (p := p) (q := q)).comp
      (hbox.prodMk continuous_const)).continuousAt (x := (ρ₀, (0 : ℝ)))
        : ContinuousAt (fun u : ℝ × ℝ => tubeProj p q (box u, w₀)) (ρ₀, 0)) ε hε
  set δ := min (η / 2) (min (ρ₀ / 2) (1 / q))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  set C : Set (ℝ × ℝ) := Icc (ρ₀ - δ) (min (ρ₀ + δ) 1) ×ˢ Icc (-δ) δ
  have hCpos : ∀ u ∈ C, 0 < u.1 := fun u hu => by
    have h1 : δ ≤ ρ₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [hu.1.1]
  have hC1 : ∀ u ∈ C, u.1 ≤ 1 := fun u hu => hu.1.2.trans (min_le_right _ _)
  let Φ : C(↥C × Circle, closedBall (0 : ℂ) 1 × Circle) :=
    ⟨fun z => solidTorusAct p q z.2 (⟨box z.1, mem_closedBall_zero_iff.2
        ((hnorm _ (hCpos _ z.1.2).le).le.trans (hC1 _ z.1.2))⟩, w₀),
      (continuous_solidTorusAct p q).comp (continuous_snd.prodMk
        ((((hbox.comp (continuous_subtype_val.comp continuous_fst))).subtype_mk _).prodMk
          continuous_const))⟩
  have hΦproj : ∀ z : ↥C × Circle,
      tubeProj p q (((Φ z).1 : ℂ), (Φ z).2) = tubeProj p q (box z.1, w₀) := fun z => by
    have h := tubeProj_tubeAct (p := p) (q := q) z.2 (box z.1, w₀)
    simp only [tubeAct] at h
    simp only [Φ, ContinuousMap.coe_mk, solidTorusAct_fst, solidTorusAct_snd, zpow_natCast]
    exact h
  have hfst : ∀ z : ↥C × Circle, ‖((Φ z).1 : ℂ)‖ = (z.1 : ℝ × ℝ).1 := fun z => by
    simp only [Φ, ContinuousMap.coe_mk, solidTorusAct_fst, norm_mul, Circle.norm_coe, one_mul]
    exact hnorm _ (hCpos _ z.1.2).le
  refine ⟨C, {u ∈ C | u.1 = 1}, Φ, isCompact_Icc.prod isCompact_Icc,
    (convex_Icc _ _).prod (convex_Icc _ _),
    ((convex_Icc _ _).prod (convex_Icc _ _)).inter
      (convex_hyperplane (LinearMap.fst ℝ ℝ ℝ).isLinear 1),
    fun u hu => hu.1, ?_, fun z θ => ⟨(z.1, θ * z.2), solidTorusAct_mul p q θ z.2 _⟩,
    fun z => ?_, fun z => ?_, ?_⟩
  · rintro ⟨⟨u, hu⟩, s⟩ ⟨⟨u', hu'⟩, s'⟩ h
    have h₁ : u.1 = u'.1 := (hfst _).symm.trans ((congrArg (fun y => ‖(y.1 : ℂ)‖) h).trans (hfst _))
    have h₂ := (hΦproj (⟨u, hu⟩, s)).symm.trans ((congrArg
      (fun y : closedBall (0 : ℂ) 1 × Circle => tubeProj p q ((y.1 : ℂ), y.2)) h).trans (hΦproj _))
    simp only [tubeProj, box, mul_pow, ← Complex.exp_nat_mul] at h₂
    have h₃ := mul_right_cancel₀ (pow_ne_zero q (norm_pos_iff.1 (by rw [hvn]; exact one_pos)))
      (mul_right_cancel₀ (Circle.coe_ne_zero _) h₂)
    rw [h₁] at h₃
    have h₄ := mul_left_cancel₀ (pow_ne_zero q (Complex.ofReal_ne_zero.2 (hCpos u' hu').ne')) h₃
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h₄
    have hk' : (q : ℝ) * u.2 = q * u'.2 + k * (2 * Real.pi) := by
      simpa using congrArg Complex.im hk
    have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero hq)
    have hδq : δ * q ≤ 1 := by
      rw [← le_div_iff₀ hq0]
      exact (min_le_right _ _).trans (min_le_right _ _)
    have hk0 : k = 0 := by
      have hb : ∀ t ∈ Icc (-δ) δ, |(q : ℝ) * t| ≤ 1 := fun t ht => by
        rw [abs_mul, Nat.abs_cast, mul_comm]
        exact (mul_le_mul_of_nonneg_right (abs_le.2 ⟨ht.1, ht.2⟩) hq0.le).trans hδq
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have h2 : |(k : ℝ) * (2 * Real.pi)| ≤ 2 := by
        have := abs_sub ((q : ℝ) * u.2) (q * u'.2)
        rw [hk', add_sub_cancel_left] at this
        rw [← hk'] at this
        linarith [hb _ hu.2, hb _ hu'.2]
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h2
      nlinarith [Real.pi_gt_three]
    rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk'
    obtain rfl : u = u' := Prod.ext h₁ (mul_left_cancel₀ hq0.ne' hk')
    refine Prod.ext rfl (solidTorusAct_injective (by exact hpq) ?_ h)
    exact norm_pos_iff.1 (by rw [hnorm _ (hCpos u hu).le]; exact hCpos u hu)
  · rw [hΦproj]
    have hb := congrArg (fun y => tubeProj p q (y, w₀)) hbox0
    change dist _ (tubeProj p q (z₀, w₀)) < ε
    rw [← hb]
    refine hη' ?_
    have hu := z.1.2
    have h1 : δ < η := (min_le_left _ _).trans_lt (by linarith)
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff, sub_zero, abs_lt, abs_lt]
    exact ⟨⟨by linarith [hu.1.1], by linarith [hu.1.2.trans (min_le_left _ _)]⟩,
      by linarith [hu.2.1], by linarith [hu.2.2]⟩
  · rw [hfst]
    exact ⟨fun h => ⟨z.1.2, h⟩, fun h => h.2⟩
  -- the box is a neighbourhood
  let P : Set ℂ := {z | z / v ∈ Complex.slitPlane ∧ |(z / v).arg| < δ ∧ |‖z / v‖ - ρ₀| < δ}
  have hv0 : v ≠ 0 := norm_pos_iff.1 (by rw [hvn]; exact one_pos)
  have hdiv : Continuous fun z : ℂ => z / v := continuous_id.div_const v
  have hP : IsOpen P := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hz, hz1, hz2⟩
    refine Filter.mem_of_superset (Filter.inter_mem
      (hdiv.continuousAt.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds hz))
      (Filter.inter_mem
        ((ContinuousAt.comp (f := fun z : ℂ => z / v) (Complex.continuousAt_arg hz)
          hdiv.continuousAt).abs.eventually_lt
          continuousAt_const hz1)
        (((hdiv.norm.sub continuous_const).abs.continuousAt).eventually_lt
          continuousAt_const hz2))) fun y hy => hy
  have hzP : z₀ ∈ P := by
    have hzv : z₀ / v = (ρ₀ : ℂ) := by
      rw [hv, div_div_eq_mul_div, mul_comm, mul_div_assoc, div_self h0, mul_one]
    change _ / v ∈ _ ∧ _
    rw [hzv, Complex.arg_ofReal_of_nonneg hρpos.le, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hρpos, sub_self, abs_zero]
    exact ⟨Complex.ofReal_mem_slitPlane.2 hρpos, hδ, hδ⟩
  have hO := (isOpenMap_tubeAct_slice (p := p) hq w₀) _ (hP.prod (isOpen_univ (X := Circle)))
  have ha : (z₀, w₀) ∈ (fun b : ℂ × Circle => tubeAct p q b.2 (b.1, w₀)) '' P ×ˢ univ :=
    ⟨(z₀, 1), ⟨hzP, mem_univ _⟩, tubeAct_one _⟩
  have hcont : Continuous fun y : closedBall (0 : ℂ) 1 × Circle => ((y.1 : ℂ), y.2) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  refine Filter.mem_of_superset (hcont.continuousAt.preimage_mem_nhds (hO.mem_nhds ha)) ?_
  rintro ⟨⟨y, hy⟩, w⟩ ⟨⟨z, θ⟩, ⟨⟨-, hz1, hz2⟩, -⟩, hzy⟩
  simp only [tubeAct, Prod.mk.injEq] at hzy
  have hzn : ‖z / v‖ = ‖z‖ := by rw [norm_div, hvn, div_one]
  have hy1 : ‖z‖ ≤ 1 := by
    have := congrArg norm hzy.1
    rw [norm_mul, Circle.norm_coe, one_mul] at this
    rw [this]
    exact mem_closedBall_zero_iff.1 hy
  rw [hzn, abs_lt] at hz2
  rw [abs_lt] at hz1
  refine ⟨(⟨(‖z‖, (z / v).arg), ⟨by linarith, le_min (by linarith) hy1⟩, hz1.1.le, hz1.2.le⟩, θ),
    Prod.ext (Subtype.ext ?_) ?_⟩
  · refine Eq.trans (show ((Φ (_, θ)).1 : ℂ) = ((θ ^ p : Circle) : ℂ) * box _ from rfl)
      (Eq.trans (congrArg _ ?_) hzy.1)
    simp only [box]
    rw [← hzn, Complex.norm_mul_exp_arg_mul_I, div_mul_cancel₀ _ hv0]
  · rw [show (Φ (_, θ)).2 = θ ^ (q : ℤ) * w₀ from rfl, zpow_natCast]
    exact hzy.2

/-- Every point of the space of fibres has arbitrarily small neighbourhoods whose preimages have
bounded primitives relative to the boundary. -/
theorem SeifertFibration.exists_hasBoundedPrimitives_preimage (S : SeifertFibration M)
    {b : Quotient S.fibres} {W : Set (Quotient S.fibres)} (hW : W ∈ 𝓝 b) :
    ∃ T ∈ 𝓝 b, T ⊆ W ∧ HasBoundedPrimitives (S.fibreMk ⁻¹' T) (TopManifold.boundary 3 M) := by
  have : T2Space M := S.isOrientableManifold.t2Space
  obtain ⟨x, rfl⟩ := S.fibreMk_surjective b
  obtain ⟨W', hW'W, hW', hxW⟩ := mem_nhds_iff.1 hW
  obtain ⟨N, p, q, e, hN, hsat, hpq, hq, he⟩ := S.exists_nhds_nat x
  obtain ⟨U₀, hU₀, hcU, hUN₀⟩ := mem_nhdsSet_iff_exists.1 hN
  set U := U₀ ∩ S.fibreMk ⁻¹' W'
  have hU : IsOpen U := hU₀.inter (hW'.preimage S.continuous_fibreMk)
  have hUN : U ⊆ N := inter_subset_left.trans hUN₀
  have hxU : x ∈ U := ⟨hcU (S.fibres.refl x), hxW⟩
  have hfib : ∀ y, S.fibreMk y = S.fibreMk x → y ∈ U := fun y hy =>
    ⟨hcU (S.fibreMk_eq_iff.1 hy), by rw [mem_preimage, hy]; exact hxW⟩
  set x₀ : N := ⟨x, hUN hxU⟩
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have : CompactSpace N := e.symm.compactSpace
  -- the fibres near `x` in the plane stay in `U`
  have hK : IsCompact (modelProj p q e '' {y | (y : M) ∉ U}) :=
    ((hU.preimage continuous_subtype_val).isClosed_compl.isCompact).image continuous_modelProj
  have hnot : modelProj p q e x₀ ∉ modelProj p q e '' {y | (y : M) ∉ U} := by
    rintro ⟨y, hy, hyx⟩
    exact hy (hfib y ((modelProj_eq_iff hpq hq he).1 hyx))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl _ hnot
  obtain ⟨C, A, Φ, hC, hCc, hA, hAC, hΦ, hinv, hdist, hΦA, hnhds⟩ :=
    exists_product_parametrisation hpq hq (e x₀) hε
  have hΦU : ∀ z, (e.symm (Φ z) : M) ∈ U := fun z => by
    by_contra hz
    refine hball (?_ : modelProj p q e (e.symm (Φ z)) ∈ ball _ ε) ⟨_, hz, rfl⟩
    rw [mem_ball, modelProj, modelProj, e.apply_symm_apply]
    exact hdist z
  refine ⟨S.fibreMk '' range fun z => (e.symm (Φ z) : M), ?_, ?_,
    hasBoundedPrimitives_preimage_of_model hU hUN hsat he hC hCc hA hAC Φ hΦ hinv hΦU hΦA⟩
  · refine S.isOpenMap_fibreMk.image_mem_nhds ?_
    have h1 : e ⁻¹' range Φ ∈ 𝓝 x₀ := e.continuous.continuousAt.preimage_mem_nhds hnhds
    rw [nhds_subtype_eq_comap] at h1
    obtain ⟨V, hV, hVsub⟩ := h1
    refine Filter.mem_of_superset (Filter.inter_mem hV (hU.mem_nhds hxU)) ?_
    rintro y ⟨hyV, hyU⟩
    obtain ⟨z, hz⟩ := hVsub (show (⟨y, hUN hyU⟩ : N) ∈ Subtype.val ⁻¹' V from hyV)
    exact ⟨z, by simp [hz]⟩
  · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    exact hW'W (hΦU z).2

end Manifold3
