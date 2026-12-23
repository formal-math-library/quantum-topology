/-
The unbounded side of a bicollared sphere in a normed space.
-/
import Canon.Lemmas.Schoenflies.Push
import Canon.Lemmas.Schoenflies.Inversion

/-!
# The unbounded side of a bicollared sphere

Let `c : sphere 0 1 × ℝ → E` be an open embedding of the cylinder over the unit sphere into a
nontrivial real normed space `E` with compact closed balls: a bicollared sphere `c (sphere × 0)`.
Suppose that the complement of the open band `c (sphere × (-1, 1))` is the union of two disjoint
closed sets, `A` containing the lower end of the collar and `B` containing the upper end, and that
`A` is bounded. Then the closed unbounded side `B ∪ c (sphere × [0, 1])` of the sphere is the
image of a closed embedding of the complement of the open unit ball which restricts to
`z ↦ c (z, 0)` on the unit sphere.

The proof feeds Brown's trick (`Schoenflies.exists_homeomorph_compl_of_chart`) with the chart
`z ↦ c (z / ‖z‖, 1 - ‖z‖)` of the punctured space: its puncture is filled by `B`, so the complement
of `B` is homeomorphic to `E` by a homeomorphism which is the identity off the part `t > 1 / 2` of
the collar, and precomposing the chart with the inversion `Schoenflies.unitInversion 0` in the unit
sphere gives the embedding.

* `Schoenflies.polarChart`: polar coordinates `z ↦ (z / ‖z‖, 1 - ‖z‖)` on the punctured space.
* `Schoenflies.collarChart`: the chart `z ↦ c (z / ‖z‖, 1 - ‖z‖)` given by a collar.
* `Schoenflies.exists_isClosedEmbedding_of_unbounded_side`: the result.
-/

open Set Metric Topology

namespace Schoenflies

section Polar

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

/-- The unit sphere of a nontrivial real normed space is nonempty. -/
theorem nonempty_unit_sphere : Nonempty (sphere (0 : E) 1) :=
  ((NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1)).2 zero_le_one).to_subtype

open Classical in
/-- Polar coordinates on the punctured space, with the radius reversed: the open partial
homeomorphism `z ↦ (z / ‖z‖, 1 - ‖z‖)` from `E ∖ 0` onto the part `t < 1` of the cylinder
`sphere 0 1 × ℝ`, with inverse `(x, t) ↦ (1 - t) • x`. (Compare `homeomorphUnitSphereProd`, the
homeomorphism `z ↦ (z / ‖z‖, ‖z‖)` between subtypes.) -/
noncomputable def polarChart : OpenPartialHomeomorph E (sphere (0 : E) 1 × ℝ) where
  toFun z :=
    (if h : z = 0 then (nonempty_unit_sphere E).some
      else ⟨‖z‖⁻¹ • z, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩,
      1 - ‖z‖)
  invFun p := (1 - p.2) • (p.1 : E)
  source := {0}ᶜ
  target := univ ×ˢ Iio 1
  map_source' := by
    intro z hz
    have hz' : z ≠ 0 := hz
    simp [norm_pos_iff.2 hz']
  map_target' := by
    rintro ⟨x, t⟩ ⟨-, ht⟩
    have ht' : t < 1 := ht
    have hx : (x : E) ≠ 0 := ne_zero_of_mem_unit_sphere x
    simp only [mem_compl_iff, mem_singleton_iff, smul_eq_zero, not_or]
    exact ⟨by linarith, hx⟩
  left_inv' := by
    intro z hz
    have hz' : z ≠ 0 := hz
    have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz'
    simp only [dif_neg hz', sub_sub_cancel, smul_smul, mul_inv_cancel₀ hn, one_smul]
  right_inv' := by
    rintro ⟨x, t⟩ ⟨-, ht⟩
    have ht' : t < 1 := ht
    have hx : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
    have hn : ‖(1 - t) • (x : E)‖ = 1 - t := by
      rw [norm_smul, hx, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hne : (1 - t) • (x : E) ≠ 0 := by
      rw [← norm_pos_iff, hn]
      linarith
    refine Prod.ext (Subtype.ext ?_) ?_
    · simp only [dif_neg hne, hn, smul_smul]
      rw [inv_mul_cancel₀ (by linarith), one_smul]
    · simp only [hn, sub_sub_cancel]
  open_source := isOpen_compl_singleton
  open_target := isOpen_univ.prod isOpen_Iio
  continuousOn_toFun := by
    refine ContinuousOn.prodMk ?_ (by fun_prop)
    rw [continuousOn_iff_continuous_domRestrict, Topology.IsInducing.subtypeVal.continuous_iff]
    have hcont : Continuous fun z : ({0}ᶜ : Set E) => ‖(z : E)‖⁻¹ • (z : E) := by
      refine Continuous.smul (Continuous.inv₀ (by fun_prop) fun z => ?_) (by fun_prop)
      exact norm_ne_zero_iff.2 z.2
    refine hcont.congr fun z => ?_
    have hz : (z : E) ≠ 0 := z.2
    simp [Set.domRestrict, dif_neg hz]
  continuousOn_invFun := by fun_prop

/-- The polar chart is defined off the origin. -/
theorem polarChart_source : (polarChart E).source = {0}ᶜ := rfl

variable {E}

open Classical in
/-- The first coordinate of the polar chart at a nonzero point is the direction `z / ‖z‖`. -/
theorem polarChart_apply_fst {z : E} (hz : z ≠ 0) : ((polarChart E z).1 : E) = ‖z‖⁻¹ • z := by
  show ((if h : z = 0 then _ else _ : sphere (0 : E) 1) : E) = _
  rw [dif_neg hz]

/-- The inverse of the polar chart is `(x, t) ↦ (1 - t) • x`. -/
theorem polarChart_symm_apply (p : sphere (0 : E) 1 × ℝ) :
    (polarChart E).symm p = (1 - p.2) • (p.1 : E) := rfl

end Polar

section Reversed

/-- The punctured closed ball of radius `ρ` in terms of the reversed radius. -/
theorem closedBall_diff_eq {E : Type*} [NormedAddCommGroup E] (ρ : ℝ) :
    (closedBall (0 : E) ρ \ {0}) = {z | z ≠ 0 ∧ 1 - ‖z‖ ∈ Ico (1 - ρ) 1} := by
  ext z
  simp only [mem_sdiff, mem_closedBall, dist_zero_right, mem_singleton_iff, mem_ofPred_eq, mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, by linarith, by linarith [norm_pos_iff.2 h2]⟩
  · rintro ⟨h1, h2, -⟩
    exact ⟨by linarith, h1⟩

/-- The punctured open ball of radius `ρ` in terms of the reversed radius. -/
theorem ball_diff_eq {E : Type*} [NormedAddCommGroup E] (ρ : ℝ) :
    (ball (0 : E) ρ \ {0}) = {z | z ≠ 0 ∧ 1 - ‖z‖ ∈ Ioo (1 - ρ) 1} := by
  ext z
  simp only [mem_sdiff, mem_ball, dist_zero_right, mem_singleton_iff, mem_ofPred_eq, mem_Ioo]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, by linarith, by linarith [norm_pos_iff.2 h2]⟩
  · rintro ⟨h1, h2, -⟩
    exact ⟨by linarith, h1⟩

end Reversed

section Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
  {c : sphere (0 : E) 1 × ℝ → E}

/-- The chart of the punctured space given by a collar `c : sphere 0 1 × ℝ → E`: the point `z ≠ 0`
goes to `c (z / ‖z‖, 1 - ‖z‖)`, so that the puncture corresponds to the level `t = 1`. -/
noncomputable def collarChart (hc : IsOpenEmbedding c) : OpenPartialHomeomorph E E :=
  haveI : Nonempty (sphere (0 : E) 1 × ℝ) := ⟨((nonempty_unit_sphere E).some, 0)⟩
  (polarChart E).trans (hc.toOpenPartialHomeomorph c)

/-- The collar chart is defined off the origin. -/
theorem collarChart_source (hc : IsOpenEmbedding c) : (collarChart hc).source = {0}ᶜ := by
  simp [collarChart, polarChart_source]

/-- The collar chart sends the point of radius `1 - t` in the direction `x` to `c (x, t)`. -/
theorem collarChart_smul (hc : IsOpenEmbedding c) (x : sphere (0 : E) 1) {t : ℝ} (ht : t < 1) :
    collarChart hc ((1 - t) • (x : E)) = c (x, t) := by
  have h := (polarChart E).right_inv (x := (x, t)) ⟨mem_univ _, ht⟩
  rw [polarChart_symm_apply] at h
  show c (polarChart E ((1 - t) • (x : E))) = c (x, t)
  rw [h]

/-- The image under the collar chart of the nonzero points whose reversed radius `1 - ‖z‖` lies in
a set `T` of levels below `1` is the part `sphere × T` of the collar. -/
theorem collarChart_image (hc : IsOpenEmbedding c) {T : Set ℝ} (hT : T ⊆ Iio 1) :
    collarChart hc '' {z | z ≠ 0 ∧ 1 - ‖z‖ ∈ T} = c '' (univ ×ˢ T) := by
  ext y
  constructor
  · rintro ⟨z, ⟨-, hzT⟩, rfl⟩
    exact ⟨((polarChart E z).1, 1 - ‖z‖), ⟨mem_univ _, hzT⟩, rfl⟩
  · rintro ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩
    have ht1 : t < 1 := hT ht
    have hn : ‖(1 - t) • (x : E)‖ = 1 - t := by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 x.2, mul_one, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
    refine ⟨(1 - t) • (x : E), ⟨?_, ?_⟩, collarChart_smul hc x ht1⟩
    · rw [← norm_pos_iff, hn]
      linarith
    · rw [hn]
      simpa using ht

/-- **The unbounded side of a bicollared sphere.** Let `c : sphere 0 1 × ℝ → E` be an open
embedding into a nontrivial proper real normed space, and let the complement of the open collar
`c (sphere × (-1, 1))` be the union of two disjoint closed sets `A ⊇ c (sphere × (-∞, -1])` and
`B ⊇ c (sphere × [1, ∞))`, with `A` bounded. Then the closed unbounded side
`B ∪ c (sphere × [0, 1])` of the sphere `c (sphere × 0)` is the image of a closed embedding of the
complement of the open unit ball, which on the unit sphere is `z ↦ c (z, 0)`. -/
theorem exists_isClosedEmbedding_of_unbounded_side [ProperSpace E] (hc : IsOpenEmbedding c)
    {A B : Set E} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hcover : A ∪ B = (c '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ)
    (hcA : c '' (univ ×ˢ Iic (-1 : ℝ)) ⊆ A) (hcB : c '' (univ ×ˢ Ici (1 : ℝ)) ⊆ B)
    (hbdd : Bornology.IsBounded A) :
    ∃ e : {z : E // 1 ≤ ‖z‖} → E, IsClosedEmbedding e ∧
      range e = B ∪ c '' (univ ×ˢ Icc (0 : ℝ) 1) ∧
      ∀ (z : E) (hz : ‖z‖ = 1), e ⟨z, hz.ge⟩ = c (⟨z, mem_sphere_zero_iff_norm.2 hz⟩, 0) := by
  set Ψ : OpenPartialHomeomorph E E := collarChart hc with hΨdef
  have hΨs : Ψ.source = {0}ᶜ := collarChart_source hc
  have hsrc : ∀ z : E, z ∈ Ψ.source ↔ z ≠ 0 := by
    intro z
    rw [hΨs]
    simp
  have hΨz : ∀ z : E, Ψ z = c ((polarChart E z).1, 1 - ‖z‖) := fun z => rfl
  -- the collar and the two sides
  have hcol : ∀ (x : sphere (0 : E) 1) (t : ℝ), -1 < t → t < 1 → c (x, t) ∉ A ∪ B := by
    intro x t h1 h2
    rw [hcover]
    exact fun h => h ⟨(x, t), ⟨mem_univ _, h1, h2⟩, rfl⟩
  have hcolB : ∀ (x : sphere (0 : E) 1) (t : ℝ), t < 1 → c (x, t) ∉ B := by
    intro x t ht hB'
    by_cases h1 : t ≤ -1
    · exact Set.disjoint_left.1 hAB (hcA ⟨(x, t), ⟨mem_univ _, h1⟩, rfl⟩) hB'
    · exact hcol x t (not_le.1 h1) ht (Or.inr hB')
  have hΨB : ∀ z : E, z ≠ 0 → Ψ z ∉ B := by
    intro z hz
    rw [hΨz]
    exact hcolB _ _ (by linarith [norm_pos_iff.2 hz])
  have hdisj : Disjoint B Ψ.target := by
    rw [Set.disjoint_left]
    intro y hyB hyt
    have h1 : Ψ.symm y ≠ 0 := (hsrc _).1 (Ψ.map_target hyt)
    have h2 := hΨB _ h1
    rw [Ψ.right_inv hyt] at h2
    exact h2 hyB
  have hcompact : ∀ a b : ℝ, IsCompact (c '' (univ ×ˢ Icc a b)) := fun a b =>
    (isCompact_univ.prod isCompact_Icc).image hc.continuous
  have himgc : ∀ ρ : ℝ, Ψ '' (closedBall 0 ρ \ {0}) = c '' (univ ×ˢ Ico (1 - ρ) 1) := by
    intro ρ
    rw [closedBall_diff_eq, hΨdef, collarChart_image hc fun t ht => ht.2]
  have himgo : ∀ ρ : ℝ, Ψ '' (ball 0 ρ \ {0}) = c '' (univ ×ˢ Ioo (1 - ρ) 1) := by
    intro ρ
    rw [ball_diff_eq, hΨdef, collarChart_image hc fun t ht => ht.2]
  have hclosed : ∀ ρ : ℝ, 0 < ρ → IsClosed (B ∪ Ψ '' (closedBall 0 ρ \ {0})) := by
    intro ρ _
    have h : B ∪ Ψ '' (closedBall 0 ρ \ {0}) = B ∪ c '' (univ ×ˢ Icc (1 - ρ) 1) := by
      rw [himgc]
      ext y
      constructor
      · rintro (h | ⟨p, ⟨-, hp⟩, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨p, ⟨mem_univ _, hp.1, hp.2.le⟩, rfl⟩
      · rintro (h | ⟨⟨x, t⟩, ⟨-, hp⟩, rfl⟩)
        · exact Or.inl h
        · rcases hp.2.lt_or_eq with h1 | h1
          · exact Or.inr ⟨(x, t), ⟨mem_univ _, hp.1, h1⟩, rfl⟩
          · exact Or.inl (hcB ⟨(x, t), ⟨mem_univ _, h1.ge⟩, rfl⟩)
    rw [h]
    exact hB.union (hcompact _ _).isClosed
  have hopen : ∀ ρ : ℝ, 0 < ρ → IsOpen (B ∪ Ψ '' (ball 0 ρ \ {0})) := by
    intro ρ hρ
    have h : B ∪ Ψ '' (ball 0 ρ \ {0}) =
        (Aᶜ \ c '' (univ ×ˢ Icc (-1) (1 - ρ))) ∪ c '' (univ ×ˢ Ioo (1 - ρ) 1) := by
      rw [himgo]
      ext y
      constructor
      · rintro (h | h)
        · refine Or.inl ⟨fun hA' => Set.disjoint_left.1 hAB hA' h, ?_⟩
          rintro ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩
          exact hcolB x t (by linarith [ht.2]) h
        · exact Or.inr h
      · rintro (⟨hyA, hy⟩ | h)
        · by_cases hyc : y ∈ c '' (univ ×ˢ Ioo (-1 : ℝ) 1)
          · obtain ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩ := hyc
            refine Or.inr ⟨(x, t), ⟨mem_univ _, ?_, ht.2⟩, rfl⟩
            by_contra hlt
            exact hy ⟨(x, t), ⟨mem_univ _, ht.1.le, not_lt.1 hlt⟩, rfl⟩
          · have : y ∈ A ∪ B := by
              rw [hcover]
              exact hyc
            exact Or.inl (this.resolve_left hyA)
        · exact Or.inr h
    rw [h]
    exact (hA.isOpen_compl.sdiff (hcompact _ _).isClosed).union
      (hc.isOpenMap _ (isOpen_univ.prod isOpen_Ioo))
  have hnhds : ∀ U : Set E, IsOpen U → B ⊆ U →
      ∃ ρ : ℝ, 0 < ρ ∧ Ψ '' (ball 0 ρ \ {0}) ⊆ U := by
    intro U hU hBU
    have hn : IsOpen (c ⁻¹' U) := hU.preimage hc.continuous
    have hsub : (univ : Set (sphere (0 : E) 1)) ×ˢ ({1} : Set ℝ) ⊆ c ⁻¹' U := by
      rintro ⟨x, t⟩ ⟨-, ht⟩
      exact hBU (hcB ⟨(x, t), ⟨mem_univ _, (mem_singleton_iff.1 ht).ge⟩, rfl⟩)
    obtain ⟨u, v, -, hv, huu, hvv, huv⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton hn hsub
    obtain ⟨ρ, hρ, hρv⟩ := Metric.isOpen_iff.1 hv 1 (hvv rfl)
    refine ⟨ρ, hρ, ?_⟩
    rintro _ ⟨z, ⟨hz, hz0⟩, rfl⟩
    rw [hΨz]
    refine huv ⟨huu (mem_univ _), hρv ?_⟩
    rw [mem_ball, Real.dist_eq]
    have hzn : ‖z‖ < ρ := by simpa using hz
    rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (norm_nonneg _)]
    exact hzn
  have hcobdd : ∃ R : ℝ, ∀ y : E, R ≤ ‖y‖ → y ∈ B := by
    obtain ⟨r, hr⟩ := hbdd.subset_closedBall (0 : E)
    obtain ⟨r', hr'⟩ := (hcompact (-1) 1).isBounded.subset_closedBall (0 : E)
    refine ⟨max r r' + 1, fun y hy => ?_⟩
    have hyA : y ∉ A := by
      intro h
      have := hr h
      rw [mem_closedBall, dist_zero_right] at this
      linarith [le_max_left r r']
    have hyc : y ∉ c '' (univ ×ˢ Ioo (-1 : ℝ) 1) := by
      rintro ⟨p, ⟨-, hp⟩, rfl⟩
      have := hr' ⟨p, ⟨mem_univ _, hp.1.le, hp.2.le⟩, rfl⟩
      rw [mem_closedBall, dist_zero_right] at this
      linarith [le_max_right r r']
    have : y ∈ A ∪ B := by
      rw [hcover]
      exact hyc
    exact this.resolve_left hyA
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_compl_of_chart hΨs hB hdisj hclosed hopen hnhds hcobdd
    (ρ := 1 / 2) (by norm_num)
  -- the inversion in the unit sphere
  have hJn : ∀ z : E, ‖unitInversion 0 z‖ = ‖z‖⁻¹ := fun z => by
    simpa using norm_unitInversion_sub (0 : E) z
  have hJJ : ∀ z : E, unitInversion 0 (unitInversion 0 z) = z := unitInversion_involutive 0
  have hJ0 : ∀ z : E, z ≠ 0 → unitInversion 0 z ≠ 0 := fun z hz h =>
    hz (unitInversion_eq_center_iff.1 h)
  have hJ1 : ∀ z : E, ‖z‖ = 1 → unitInversion 0 z = z := fun z hz =>
    unitInversion_of_norm_eq_one (by simpa using hz)
  -- the embedding
  have hnz : ∀ z : {z : E // 1 ≤ ‖z‖}, (z : E) ≠ 0 := by
    intro z h
    have := z.2
    rw [h, norm_zero] at this
    linarith
  have hinvB : ∀ z : {z : E // 1 ≤ ‖z‖}, Ψ (unitInversion 0 (z : E)) ∈ Bᶜ := fun z =>
    hΨB _ (hJ0 _ (hnz z))
  -- the set `D = Ψ (closedBall 0 1 ∖ 0)` and its complement in `Bᶜ`
  have hfix : ∀ y : ↥Bᶜ, (y : E) ∉ Ψ '' (closedBall 0 1 \ {0}) → Φ y = y := by
    intro y hy
    refine hΦ y ?_
    rintro (h | h)
    · exact y.2 h
    · exact hy (image_mono (sdiff_subset_sdiff_left (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by norm_num)))) h)
  have hDrange : ∀ y : E, (∃ z : {z : E // 1 ≤ ‖z‖}, Ψ (unitInversion 0 (z : E)) = y) ↔
      y ∈ Ψ '' (closedBall 0 1 \ {0}) := by
    intro y
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨unitInversion 0 (z : E), ⟨?_, hJ0 _ (hnz z)⟩, rfl⟩
      rw [mem_closedBall, dist_zero_right, hJn]
      exact inv_le_one_of_one_le₀ z.2
    · rintro ⟨w, ⟨hw, hw0⟩, rfl⟩
      have hw0' : w ≠ 0 := hw0
      have hwn : ‖w‖ ≤ 1 := by simpa using hw
      refine ⟨⟨unitInversion 0 w, ?_⟩, ?_⟩
      · rw [hJn]
        exact (one_le_inv₀ (norm_pos_iff.2 hw0')).2 hwn
      · show Ψ (unitInversion 0 (unitInversion 0 w)) = Ψ w
        rw [hJJ]
  -- the range of the embedding
  have hBD : B ∪ Ψ '' (closedBall 0 1 \ {0}) = B ∪ c '' (univ ×ˢ Icc (0 : ℝ) 1) := by
    rw [himgc 1, sub_self]
    ext y
    constructor
    · rintro (h | ⟨p, ⟨-, hp⟩, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨p, ⟨mem_univ _, hp.1, hp.2.le⟩, rfl⟩
    · rintro (h | ⟨⟨x, t⟩, ⟨-, hp⟩, rfl⟩)
      · exact Or.inl h
      · rcases hp.2.lt_or_eq with h1 | h1
        · exact Or.inr ⟨(x, t), ⟨mem_univ _, hp.1, h1⟩, rfl⟩
        · exact Or.inl (hcB ⟨(x, t), ⟨mem_univ _, h1.ge⟩, rfl⟩)
  have hr : range (fun z : {z : E // 1 ≤ ‖z‖} => (Φ ⟨Ψ (unitInversion 0 (z : E)), hinvB z⟩ : E)) =
      B ∪ c '' (univ ×ˢ Icc (0 : ℝ) 1) := by
    rw [← hBD]
    ext y'
    constructor
    · rintro ⟨z, rfl⟩
      by_contra hy'
      have hy'B : Φ ⟨Ψ (unitInversion 0 (z : E)), hinvB z⟩ ∉ B := fun h => hy' (Or.inl h)
      have hy'D : Φ ⟨Ψ (unitInversion 0 (z : E)), hinvB z⟩ ∉ Ψ '' (closedBall 0 1 \ {0}) :=
        fun h => hy' (Or.inr h)
      have h1 : Φ ⟨Φ ⟨Ψ (unitInversion 0 (z : E)), hinvB z⟩, hy'B⟩ =
          Φ ⟨Ψ (unitInversion 0 (z : E)), hinvB z⟩ :=
        hfix ⟨_, hy'B⟩ hy'D
      have h2 : (⟨Φ ⟨Ψ (unitInversion 0 (z : E)), hinvB z⟩, hy'B⟩ : ↥Bᶜ) =
          ⟨Ψ (unitInversion 0 (z : E)), hinvB z⟩ :=
        Φ.injective h1
      have h3 : Φ ⟨Ψ (unitInversion 0 (z : E)), hinvB z⟩ = Ψ (unitInversion 0 (z : E)) :=
        congrArg Subtype.val h2
      rw [h3] at hy'D
      exact hy'D ((hDrange _).1 ⟨z, rfl⟩)
    · intro hy'
      by_cases hq : ((Φ.symm y' : ↥Bᶜ) : E) ∈ Ψ '' (closedBall 0 1 \ {0})
      · obtain ⟨z, hz⟩ := (hDrange _).2 hq
        refine ⟨z, ?_⟩
        have : (⟨Ψ (unitInversion 0 (z : E)), hinvB z⟩ : ↥Bᶜ) = Φ.symm y' := Subtype.ext hz
        show Φ ⟨Ψ (unitInversion 0 (z : E)), hinvB z⟩ = y'
        rw [this, Φ.apply_symm_apply]
      · exfalso
        have h1 : Φ (Φ.symm y') = ((Φ.symm y' : ↥Bᶜ) : E) := hfix _ hq
        rw [Φ.apply_symm_apply] at h1
        rcases hy' with h | h
        · exact (Φ.symm y').2 (h1 ▸ h)
        · exact hq (h1 ▸ h)
  refine ⟨fun z => Φ ⟨Ψ (unitInversion 0 (z : E)), hinvB z⟩, ⟨?_, ?_⟩, hr, ?_⟩
  · -- embedding
    have hj : IsEmbedding (fun z : {z : E // 1 ≤ ‖z‖} =>
        (⟨unitInversion 0 (z : E), (hsrc _).2 (hJ0 _ (hnz z))⟩ : ↥Ψ.source)) := by
      have hcj : Continuous (fun z : {z : E // 1 ≤ ‖z‖} =>
          (⟨unitInversion 0 (z : E), (hsrc _).2 (hJ0 _ (hnz z))⟩ :
            ↥Ψ.source)) := by
        refine Continuous.subtype_mk ?_ _
        exact (continuousOn_unitInversion (0 : E)).comp_continuous continuous_subtype_val
          fun z => hnz z
      have hcg : Continuous (fun w : ↥Ψ.source => unitInversion 0 (w : E)) :=
        (continuousOn_unitInversion (0 : E)).comp_continuous continuous_subtype_val
          fun w => (hsrc _).1 w.2
      have hcomp : (fun w : ↥Ψ.source => unitInversion 0 (w : E)) ∘ (fun z : {z : E // 1 ≤ ‖z‖} =>
          (⟨unitInversion 0 (z : E), (hsrc _).2 (hJ0 _ (hnz z))⟩ :
            ↥Ψ.source)) = Subtype.val := by
        funext z
        exact hJJ z
      refine ⟨IsInducing.of_comp hcj hcg ?_, ?_⟩
      · rw [hcomp]
        exact IsInducing.subtypeVal
      · intro z z' h
        have := congrArg (fun w : ↥Ψ.source => unitInversion 0 (w : E)) h
        simp only [hJJ] at this
        exact Subtype.ext this
    have hΨj : IsEmbedding (fun z : {z : E // 1 ≤ ‖z‖} => Ψ (unitInversion 0 (z : E))) :=
      Ψ.isOpenEmbedding_restrict.isEmbedding.comp hj
    exact Φ.isEmbedding.comp (hΨj.codRestrict _ hinvB)
  · -- closed range
    rw [hr]
    exact hB.union (hcompact _ _).isClosed
  · intro z hz
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, norm_zero] at hz
      exact zero_ne_one hz
    have hp : polarChart E z = (⟨z, mem_sphere_zero_iff_norm.2 hz⟩, 0) := by
      refine Prod.ext (Subtype.ext ?_) ?_
      · rw [polarChart_apply_fst hz0]
        show ‖z‖⁻¹ • z = z
        rw [hz, inv_one, one_smul]
      · show 1 - ‖z‖ = 0
        rw [hz, sub_self]
    have h1 : Ψ (unitInversion 0 z) = c (⟨z, mem_sphere_zero_iff_norm.2 hz⟩, 0) := by
      rw [hJ1 z hz]
      show c (polarChart E z) = _
      rw [hp]
    have h2 : Φ ⟨Ψ (unitInversion 0 z), hΨB _ (hJ0 _ hz0)⟩ =
        Ψ (unitInversion 0 z) := by
      refine hΦ _ ?_
      rintro (h | ⟨w, ⟨hw, hw0⟩, hwz⟩)
      · exact hΨB _ (hJ0 _ hz0) h
      · have hw0' : w ≠ 0 := hw0
        have : w = unitInversion 0 z :=
          Ψ.injOn ((hsrc _).2 hw0') ((hsrc _).2 (hJ0 _ hz0)) hwz
        rw [this, mem_ball, dist_zero_right, hJn, hz] at hw
        norm_num at hw
    rw [← h1]
    exact h2

end Collar

end Schoenflies
