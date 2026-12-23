/-
The product of tangles is well defined up to isotopy with free ends: products of factors with
vertical ends that are isotopic with free ends are isotopic with free ends
(`TangleB.IsProduct.freeEndIsotopic`).

The isotopies with free ends of the two factors become fixed-end isotopies after horizontal
shears of their boxes (`Canon.Lemmas.Tangle.XShearIsotopy`); the two shears agree at the points
of the junction, where the product consists of vertical segments, so they can be glued to one
horizontal shear of the product; the fixed-end case is `TangleB.IsProduct.exists_fixedEndIsotopic`.
-/
import Canon.Lemmas.Tangle.XShearIsotopy
import Canon.Lemmas.Tangle.ProductIsotopy
import Canon.Lemmas.Tangle.Components
import Canon.Lemmas.Tangle.ProductClass
import Canon.Lemmas.Tangle.TensorIsotopy

open Set Filter Topology
open scoped ContDiff

/-- A strictly increasing map that maps a finite set into itself fixes every point of the
set. -/
theorem StrictMono.apply_eq_of_mapsTo_finite {α : Type*} [LinearOrder α] {φ : α → α}
    (hφ : StrictMono φ) {P : Set α} (hP : P.Finite) (hmaps : ∀ x ∈ P, φ x ∈ P) {x : α}
    (hx : x ∈ P) : φ x = x := by
  have hmem : ∀ n : ℕ, φ^[n] x ∈ P := by
    intro n
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hmaps _ ih
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hanti : StrictAnti fun n : ℕ => φ^[n] x := by
      refine strictAnti_nat_of_succ_lt fun n => ?_
      induction n with
      | zero => simpa using hlt
      | succ n ih =>
        have e1 : φ^[n + 1 + 1] x = φ (φ^[n + 1] x) := Function.iterate_succ_apply' _ _ _
        have e2 : φ^[n + 1] x = φ (φ^[n] x) := Function.iterate_succ_apply' _ _ _
        rw [e1]
        conv_rhs => rw [e2]
        exact hφ ih
    exact (Set.infinite_of_injective_forall_mem hanti.injective hmem) hP
  · have hmono : StrictMono fun n : ℕ => φ^[n] x := by
      refine strictMono_nat_of_lt_succ fun n => ?_
      induction n with
      | zero => simpa using hgt
      | succ n ih =>
        have e1 : φ^[n + 1 + 1] x = φ (φ^[n + 1] x) := Function.iterate_succ_apply' _ _ _
        have e2 : φ^[n + 1] x = φ (φ^[n] x) := Function.iterate_succ_apply' _ _ _
        rw [e1]
        conv_lhs => rw [e2]
        exact hφ ih
    exact (Set.infinite_of_injective_forall_mem hmono.injective hmem) hP

namespace TangleB

variable {a c a' c' a₁ c₁ a₂ c₂ : ℕ}

/-! ### Vertical ends -/

/-- **The points of a tangle near a face.**  For every `ε > 0` there is `δ > 0` such that
every point of an arc at distance less than `δ` from the face of height `z₀` has a parameter
within `ε` of an end of the arc that lies on this face, and such that the closed components
stay at distance at least `δ` from the face. -/
theorem exists_face_collar (S : TangleB a c) {z₀ : ℝ} (hz₀ : z₀ = 0 ∨ z₀ = S.height) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, |(S.arc i t).2.2 - z₀| < δ →
        ((S.arc i 0).2.2 = z₀ ∧ t < ε) ∨ ((S.arc i 1).2.2 = z₀ ∧ 1 - ε < t)) ∧
      ∀ j t, δ ≤ |(S.circle j t).2.2 - z₀| := by
  -- away from its ends on the face, an arc keeps a distance from the face
  have harcK : ∀ i, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      ((S.arc i 0).2.2 = z₀ → ε ≤ t) → ((S.arc i 1).2.2 = z₀ → t ≤ 1 - ε) →
        δ ≤ |(S.arc i t).2.2 - z₀| := by
    intro i
    obtain ⟨K, hKdef⟩ : ∃ K : Set ℝ, K = Icc (0 : ℝ) 1 ∩
        ({t | (S.arc i 0).2.2 = z₀ → ε ≤ t} ∩ {t | (S.arc i 1).2.2 = z₀ → t ≤ 1 - ε}) :=
      ⟨_, rfl⟩
    have hKc : IsCompact K := by
      rw [hKdef]
      refine isCompact_Icc.inter_right (IsClosed.inter ?_ ?_)
      · by_cases h0 : (S.arc i 0).2.2 = z₀
        · have : {t : ℝ | (S.arc i 0).2.2 = z₀ → ε ≤ t} = Ici ε := by
            ext t
            simp [h0]
          rw [this]
          exact isClosed_Ici
        · have : {t : ℝ | (S.arc i 0).2.2 = z₀ → ε ≤ t} = univ := by
            ext t
            simp [h0]
          rw [this]
          exact isClosed_univ
      · by_cases h1 : (S.arc i 1).2.2 = z₀
        · have : {t : ℝ | (S.arc i 1).2.2 = z₀ → t ≤ 1 - ε} = Iic (1 - ε) := by
            ext t
            simp [h1]
          rw [this]
          exact isClosed_Iic
        · have : {t : ℝ | (S.arc i 1).2.2 = z₀ → t ≤ 1 - ε} = univ := by
            ext t
            simp [h1]
          rw [this]
          exact isClosed_univ
    have hcont : Continuous fun t => |(S.arc i t).2.2 - z₀| :=
      ((S.arc_contDiff i).continuous.snd.snd.sub continuous_const).abs
    have hposK : ∀ t ∈ K, 0 < |(S.arc i t).2.2 - z₀| := by
      intro t ht
      rw [hKdef] at ht
      obtain ⟨ht01, ht0, ht1⟩ := ht
      rw [abs_pos, sub_ne_zero]
      intro hz
      by_cases hint : t ∈ Ioo (0 : ℝ) 1
      · obtain ⟨-, -, -, -, h5, h6⟩ := S.arc_mem_openBox i t hint
        rcases hz₀ with rfl | rfl
        · exact h5.ne' hz
        · exact h6.ne hz
      · have hend : t = 0 ∨ t = 1 := by
          by_contra hcon
          rw [not_or] at hcon
          exact hint ⟨lt_of_le_of_ne ht01.1 (Ne.symm hcon.1), lt_of_le_of_ne ht01.2 hcon.2⟩
        rcases hend with rfl | rfl
        · linarith [ht0 hz]
        · linarith [ht1 hz]
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · refine Eventually.of_forall fun δ t ht h0 h1 => ?_
      have : t ∈ K := by
        rw [hKdef]
        exact ⟨ht, h0, h1⟩
      rw [hKe] at this
      exact absurd this (notMem_empty t)
    · obtain ⟨t₀, ht₀, hmin⟩ := hKc.exists_isMinOn hKne hcont.continuousOn
      filter_upwards [Ioo_mem_nhdsGT (hposK t₀ ht₀)] with δ hδ t ht h0 h1
      have : t ∈ K := by
        rw [hKdef]
        exact ⟨ht, h0, h1⟩
      exact hδ.2.le.trans (hmin this)
  have hcircK : ∀ j, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t, δ ≤ |(S.circle j t).2.2 - z₀| := by
    intro j
    have hcont : Continuous fun t => |(S.circle j t).2.2 - z₀| :=
      ((S.circle_contDiff j).continuous.snd.snd.sub continuous_const).abs
    have hposK : ∀ t, 0 < |(S.circle j t).2.2 - z₀| := by
      intro t
      rw [abs_pos, sub_ne_zero]
      intro hz
      obtain ⟨-, -, -, -, h5, h6⟩ := S.circle_mem_openBox j t
      rcases hz₀ with rfl | rfl
      · exact h5.ne' hz
      · exact h6.ne hz
    obtain ⟨t₀, -, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
      ⟨0, ⟨le_rfl, zero_le_one⟩⟩ hcont.continuousOn
    filter_upwards [Ioo_mem_nhdsGT (hposK t₀)] with δ hδ t
    rw [← S.circle_fract j t]
    exact hδ.2.le.trans (hmin ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩)
  obtain ⟨δ, ⟨hδa, hδc⟩, hδ⟩ := (((eventually_all.2 harcK).and
    (eventually_all.2 hcircK)).and self_mem_nhdsWithin).exists
  refine ⟨δ, hδ, fun i t ht hq => ?_, hδc⟩
  have hnot : ¬ (((S.arc i 0).2.2 = z₀ → ε ≤ t) ∧ ((S.arc i 1).2.2 = z₀ → t ≤ 1 - ε)) :=
    fun hcon => absurd (hδa i t ht hcon.1 hcon.2) (not_le.2 hq)
  rw [not_and_or] at hnot
  rcases hnot with h0 | h1
  · rw [Classical.not_imp, not_le] at h0
    exact Or.inl h0
  · rw [Classical.not_imp, not_le] at h1
    exact Or.inr h1

/-- **The collars of a tangle with vertical ends.**  Near its bottom face and near its top face
a tangle with vertical ends consists of vertical segments over its end points on that face: at
distance less than some `δ` from the face of height `z₀`, every point of the oriented image lies
in the plane `y = 0` over an end point on that face, and its directions are vertical. -/
theorem HasVerticalEnds.exists_collar {S : TangleB a c} (hv : S.HasVerticalEnds) {z₀ : ℝ}
    (hz₀ : z₀ = 0 ∨ z₀ = S.height) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ S.orientedCarrier, |q.1.2.2 - z₀| < δ →
      q.1.2.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2.1 = 0 ∧
        ∃ e : Fin a × Bool, (S.endPoint e).2.2 = z₀ ∧ q.1.1 = (S.endPoint e).1 := by
  -- a common length of the vertical pieces
  obtain ⟨ε, hεv, hε⟩ : ∃ ε : ℝ, (∀ i, ∀ t ∈ Icc 0 ε ∪ Icc (1 - ε) 1,
      (deriv (S.arc i) t).1 = 0 ∧ (deriv (S.arc i) t).2.1 = 0) ∧ ε ∈ Ioi (0 : ℝ) := by
    have key : ∀ i, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 ε ∪ Icc (1 - ε) 1,
        (deriv (S.arc i) t).1 = 0 ∧ (deriv (S.arc i) t).2.1 = 0 := by
      intro i
      obtain ⟨ε, hε, hc⟩ := hv i
      filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ t ht
      refine hc t ?_
      rcases ht with ht | ht
      · exact Or.inl ⟨ht.1, ht.2.trans hδ.2.le⟩
      · exact Or.inr ⟨by linarith [ht.1, hδ.2], ht.2⟩
    exact ((eventually_all.2 key).and self_mem_nhdsWithin).exists
  have hε : 0 < ε := hε
  have hdiff : ∀ i x, DifferentiableAt ℝ (S.arc i) x := fun i x =>
    ((S.arc_contDiff i).differentiable (by simp)).differentiableAt
  -- on the vertical pieces the horizontal position is that of the end point
  have hpos : ∀ (i : Fin a) (K : Set ℝ), Convex ℝ K → K ⊆ Icc 0 ε ∪ Icc (1 - ε) 1 →
      ∀ e ∈ K, ∀ t ∈ K, (S.arc i t).1 = (S.arc i e).1 ∧ (S.arc i t).2.1 = (S.arc i e).2.1 := by
    intro i K hK hsub e heK t htK
    have hc := fun x => hasDerivAt_coords (hdiff i x).hasDerivAt
    have hx := hK.norm_image_sub_le_of_norm_deriv_le (f := fun s => (S.arc i s).1) (C := 0)
      (fun x _ => (hc x).1.differentiableAt) (fun x hx => by
        rw [(hc x).1.deriv, (hεv i x (hsub hx)).1, norm_zero]) heK htK
    have hy := hK.norm_image_sub_le_of_norm_deriv_le (f := fun s => (S.arc i s).2.1) (C := 0)
      (fun x _ => (hc x).2.1.differentiableAt) (fun x hx => by
        rw [(hc x).2.1.deriv, (hεv i x (hsub hx)).2, norm_zero]) heK htK
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hx hy
    exact ⟨hx, hy⟩
  obtain ⟨δ, hδ, hδa, hδc⟩ := S.exists_face_collar hz₀ hε
  refine ⟨δ, hδ, ?_⟩
  rintro q (⟨i, t, ht, k, hk, rfl⟩ | ⟨j, t, k, hk, rfl⟩) hq
  · rcases hδa i t ht hq with h0 | h1
    · have htm : t ∈ Icc 0 ε := ⟨ht.1, h0.2.le⟩
      obtain ⟨hx, hy⟩ := hpos i (Icc 0 ε) (convex_Icc 0 ε) subset_union_left 0
        ⟨le_rfl, hε.le⟩ t htm
      obtain ⟨d1, d2⟩ := hεv i t (Or.inl htm)
      refine ⟨hy.trans (S.arc_zero_mem i).2.2.1, ?_, ?_, (i, false), h0.1, hx⟩
      · show (k • deriv (S.arc i) t).1 = 0
        rw [Prod.smul_fst, d1, smul_zero]
      · show (k • deriv (S.arc i) t).2.1 = 0
        rw [Prod.smul_snd, Prod.smul_fst, d2, smul_zero]
    · have htm : t ∈ Icc (1 - ε) 1 := ⟨h1.2.le, ht.2⟩
      obtain ⟨hx, hy⟩ := hpos i (Icc (1 - ε) 1) (convex_Icc (1 - ε) 1) subset_union_right 1
        ⟨by linarith, le_rfl⟩ t htm
      obtain ⟨d1, d2⟩ := hεv i t (Or.inr htm)
      refine ⟨hy.trans (S.arc_one_mem i).2.2.1, ?_, ?_, (i, true), h1.1, hx⟩
      · show (k • deriv (S.arc i) t).1 = 0
        rw [Prod.smul_fst, d1, smul_zero]
      · show (k • deriv (S.arc i) t).2.1 = 0
        rw [Prod.smul_snd, Prod.smul_fst, d2, smul_zero]
  · exact absurd (hδc j t) (not_le.2 hq)

/-- The derivative of a smooth function of `(x, z)` in the direction of the `z`-axis. -/
theorem fderiv_apply_zero_snd {χ : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (x z u : ℝ) :
    fderiv ℝ χ (x, z) (0, u) = u * deriv (fun z => χ (x, z)) z := by
  have h1 : HasDerivAt (fun z : ℝ => (x, z)) ((0 : ℝ), (1 : ℝ)) z :=
    (hasDerivAt_const z x).prodMk (hasDerivAt_id z)
  have h3 : HasFDerivAt χ (fderiv ℝ χ (x, z)) (x, z) :=
    ((hχ.differentiable (by simp)) _).hasFDerivAt
  have h2 : deriv (fun z => χ (x, z)) z = fderiv ℝ χ (x, z) ((0 : ℝ), (1 : ℝ)) :=
    (h3.comp_hasDerivAt z h1).deriv
  have h : ((0, u) : ℝ × ℝ) = u • ((0 : ℝ), (1 : ℝ)) := by simp
  rw [h2, h, map_smul, smul_eq_mul]

/-- The differential of a horizontal shear fixes a vector without component along the `x`-axis
at a point near which the shear does not depend on the height. -/
theorem xShearVec_of_eventually_const {χ : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {p v : ℝ × ℝ × ℝ}
    {b : ℝ} (hv : v.1 = 0) (hc : ∀ᶠ z in 𝓝 p.2.2, χ (p.1, z) = b) : xShearVec χ p v = v := by
  have hd : deriv (fun z => χ (p.1, z)) p.2.2 = 0 := by
    have he : (fun z => χ (p.1, z)) =ᶠ[𝓝 p.2.2] fun _ => b := hc
    rw [he.deriv_eq, deriv_const]
  refine Prod.ext ?_ rfl
  show fderiv ℝ χ (p.1, p.2.2) (v.1, v.2.2) = v.1
  rw [hv, fderiv_apply_zero_snd hχ, hd, mul_zero]

/-- Every end point of a tangle is a point of its oriented image. -/
theorem exists_endPoint_mem_orientedCarrier (T : TangleB a c) (e : Fin a × Bool) :
    ∃ v, (T.endPoint e, v) ∈ T.orientedCarrier :=
  ⟨_, T.mem_orientedCarrier_arc e.1 (t := if e.2 then 1 else 0)
    (by split_ifs <;> simp) one_pos⟩

/-- A horizontal shear that does not depend on the height near the bottom and near the top face
keeps the ends of a tangle vertical. -/
theorem HasVerticalEnds.xShear {S : TangleB a c} (hv : S.HasVerticalEnds) {χ : ℝ × ℝ → ℝ}
    (h : IsXShear χ S.width) {δ : ℝ} (hδ : 0 < δ) (hlo : ∀ x z, z ≤ δ → χ (x, z) = χ (x, 0))
    (hhi : ∀ x z, S.height - δ ≤ z → χ (x, z) = χ (x, S.height)) :
    (S.xShear χ h).HasVerticalEnds := by
  intro i
  obtain ⟨ε, hε, hc⟩ := hv i
  -- near the end points the arc is near the faces
  have hU : IsOpen {t : ℝ | (S.arc i t).2.2 < δ ∨ S.height - δ < (S.arc i t).2.2} := by
    have hz : Continuous fun t => (S.arc i t).2.2 := (S.arc_contDiff i).continuous.snd.snd
    exact (isOpen_lt hz continuous_const).union (isOpen_lt continuous_const hz)
  have hmem : ∀ p ∈ endLines S.width S.height, p.2.2 < δ ∨ S.height - δ < p.2.2 := by
    rintro p ⟨-, -, -, hp | hp⟩
    · exact Or.inl (by rw [hp]; exact hδ)
    · exact Or.inr (by rw [hp]; linarith)
  obtain ⟨ε₀, hε₀, hb₀⟩ := Metric.isOpen_iff.1 hU 0 (hmem _ (S.arc_zero_mem i))
  obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.isOpen_iff.1 hU 1 (hmem _ (S.arc_one_mem i))
  refine ⟨min ε (min ε₀ ε₁ / 2), lt_min hε (half_pos (lt_min hε₀ hε₁)), fun t ht => ?_⟩
  have h1 : min ε (min ε₀ ε₁ / 2) ≤ ε := min_le_left _ _
  have h2 : min ε (min ε₀ ε₁ / 2) < ε₀ := by
    have := min_le_right ε (min ε₀ ε₁ / 2)
    have := min_le_left ε₀ ε₁
    linarith [lt_min hε₀ hε₁]
  have h3 : min ε (min ε₀ ε₁ / 2) < ε₁ := by
    have := min_le_right ε (min ε₀ ε₁ / 2)
    have := min_le_right ε₀ ε₁
    linarith [lt_min hε₀ hε₁]
  have htc : t ∈ Icc 0 ε ∪ Icc (1 - ε) 1 := by
    rcases ht with ht | ht
    · exact Or.inl ⟨ht.1, ht.2.trans h1⟩
    · exact Or.inr ⟨by linarith [ht.1], ht.2⟩
  have htU : (S.arc i t).2.2 < δ ∨ S.height - δ < (S.arc i t).2.2 := by
    rcases ht with ht | ht
    · refine hb₀ ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans_lt h2
    · refine hb₁ ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]
      linarith [ht.1]
  obtain ⟨d1, d2⟩ := hc t htc
  have key : xShearVec χ (S.arc i t) (deriv (S.arc i) t) = deriv (S.arc i) t := by
    rcases htU with hz | hz
    · exact xShearVec_of_eventually_const h.contDiff d1
        (eventually_of_mem (Iio_mem_nhds hz) fun z hz' => hlo _ z (le_of_lt hz'))
    · exact xShearVec_of_eventually_const h.contDiff d1
        (eventually_of_mem (Ioi_mem_nhds hz) fun z hz' => hhi _ z (le_of_lt hz'))
  rw [deriv_xShear_arc, key]
  exact ⟨d1, d2⟩


/-! ### Shearing a product -/

/-- **Shearing a product, with the values of the glued shear.**  Let `T` be a product of `S₁`
and `S₂`, both with vertical ends, and let horizontal shears of `S₁` and of `S₂` be given that
do not depend on the height near the junction and agree at the points of the junction.  Then
some horizontal shear `χ` carries `T` to a product of the two sheared tangles.  Moreover, for
some `η > 0`, the shear `χ` and its differential act at the points of `S₂` as the shear of
`S₂`, and at the points of `S₁`, moved up, as the shear of `S₁`, on all vectors away from the
junction and on the vectors without component along the `x`-axis at distance less than `η` from
the junction. -/
theorem IsProduct.exists_xShear_apply {S₁ : TangleB a₁ c₁} {S₂ : TangleB a₂ c₂} {T : TangleB a c}
    (h : IsProduct S₁ S₂ T) (hv₁ : S₁.HasVerticalEnds) (hv₂ : S₂.HasVerticalEnds)
    {χ₁ χ₂ : ℝ × ℝ → ℝ} (h₁ : IsXShear χ₁ S₁.width) (h₂ : IsXShear χ₂ S₂.width) {δ : ℝ}
    (hδ : 0 < δ) (hlo : ∀ x z, z ≤ δ → χ₁ (x, z) = χ₁ (x, 0))
    (hhi : ∀ x z, S₂.height - δ ≤ z → χ₂ (x, z) = χ₂ (x, S₂.height))
    (hmatch : ∀ x v, ((x, 0, 0), v) ∈ S₁.orientedCarrier → χ₁ (x, 0) = χ₂ (x, S₂.height)) :
    ∃ (χ : ℝ × ℝ → ℝ) (hχ : IsXShear χ T.width) (η : ℝ), 0 < η ∧ η ≤ δ ∧
      (∀ p ν : ℝ × ℝ × ℝ, (∃ v, (p, v) ∈ S₂.orientedCarrier) →
        (S₂.height - η < p.2.2 → ν.1 = 0) →
          xShearMap χ p = xShearMap χ₂ p ∧ xShearVec χ p ν = xShearVec χ₂ p ν) ∧
      (∀ p ν : ℝ × ℝ × ℝ, (∃ v, (p, v) ∈ S₁.orientedCarrier) → (p.2.2 < η → ν.1 = 0) →
        xShearMap χ (p + (0, 0, S₂.height)) = xShearMap χ₁ p + (0, 0, S₂.height) ∧
          xShearVec χ (p + (0, 0, S₂.height)) ν = xShearVec χ₁ p ν) ∧
      IsProduct (S₁.xShear χ₁ h₁) (S₂.xShear χ₂ h₂) (T.xShear χ hχ) := by
  obtain ⟨hw₁, hTw, hTh, hends, hoc⟩ := h
  obtain ⟨δ₁, hδ₁, hcol₁⟩ := hv₁.exists_collar (z₀ := 0) (Or.inl rfl)
  obtain ⟨δ₂, hδ₂, hcol₂⟩ := hv₂.exists_collar (z₀ := S₂.height) (Or.inr rfl)
  obtain ⟨η, hη, hηδ, hη₁, hη₂⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ δ ∧ η ≤ δ₁ ∧ η ≤ δ₂ :=
    ⟨min δ (min δ₁ δ₂), lt_min hδ (lt_min hδ₁ hδ₂), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  -- the transition across the junction
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ → ℝ,
      ρ = fun z => Real.smoothTransition ((z - (S₂.height - η / 2)) / η) := ⟨_, rfl⟩
  have hρc : ContDiff ℝ ∞ ρ := by
    rw [hρ]
    exact Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hρ01 : ∀ z, ρ z ∈ Icc (0 : ℝ) 1 := fun z => by
    rw [hρ]
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hρlo : ∀ z, z ≤ S₂.height - η / 2 → ρ z = 0 := fun z hz => by
    rw [hρ]
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)
  have hρhi : ∀ z, S₂.height + η / 2 ≤ z → ρ z = 1 := fun z hz => by
    rw [hρ]
    refine Real.smoothTransition.one_of_one_le ?_
    rw [le_div_iff₀ hη]
    linarith
  -- the glued shear
  have hsub : ∀ x z : ℝ, ((x, z) : ℝ × ℝ) - (0, S₂.height) = (x, z - S₂.height) := by
    intro x z
    simp
  obtain ⟨χ, hχdef⟩ : ∃ χ : ℝ × ℝ → ℝ,
      χ = fun p => (1 - ρ p.2) * χ₂ p + ρ p.2 * χ₁ (p - (0, S₂.height)) := ⟨_, rfl⟩
  have hχv : ∀ x z, χ (x, z) = (1 - ρ z) * χ₂ (x, z) + ρ z * χ₁ (x, z - S₂.height) := by
    intro x z
    rw [hχdef]
    show (1 - ρ z) * χ₂ (x, z) + ρ z * χ₁ ((x, z) - (0, S₂.height)) = _
    rw [hsub]
  have hχ : IsXShear χ T.width := by
    refine ⟨?_, fun z => ?_, fun z => ?_, fun z => ?_⟩
    · rw [hχdef]
      exact ((contDiff_const.sub (hρc.comp contDiff_snd)).mul h₂.contDiff).add
        ((hρc.comp contDiff_snd).mul (h₁.contDiff.comp (contDiff_id.sub contDiff_const)))
    · have e : (fun x => χ (x, z)) =
          fun x => (1 - ρ z) * χ₂ (x, z) + ρ z * χ₁ (x, z - S₂.height) := funext fun x => hχv x z
      rw [e]
      exact (h₂.isIncrDiffeo z).lerp (h₁.isIncrDiffeo (z - S₂.height)) (hρ01 z).1 (hρ01 z).2
    · rw [hχv, h₂.apply_zero, h₁.apply_zero]
      ring
    · rw [hχv, hTw, h₂.apply_width]
      conv_lhs => rw [← hw₁, h₁.apply_width, hw₁]
      ring
  -- the glued shear below and above the junction
  have hbelow : ∀ p : ℝ × ℝ, p.2 < S₂.height - η / 2 → χ =ᶠ[𝓝 p] χ₂ := by
    intro p hp
    have ho : IsOpen {p : ℝ × ℝ | p.2 < S₂.height - η / 2} :=
      isOpen_lt continuous_snd continuous_const
    filter_upwards [ho.mem_nhds hp] with r hr
    rw [show r = (r.1, r.2) from rfl, hχv, hρlo _ (le_of_lt hr)]
    ring
  have habove : ∀ p : ℝ × ℝ, S₂.height + η / 2 < p.2 →
      χ =ᶠ[𝓝 p] fun r => χ₁ (r - (0, S₂.height)) := by
    intro p hp
    have ho : IsOpen {p : ℝ × ℝ | S₂.height + η / 2 < p.2} :=
      isOpen_lt continuous_const continuous_snd
    filter_upwards [ho.mem_nhds hp] with r hr
    rw [show r = (r.1, r.2) from rfl, hχv, hρhi _ (le_of_lt hr), hsub]
    ring
  -- the glued shear on the vertical lines through the points of the junction
  have hcolumn : ∀ x, (∃ v, ((x, 0, 0), v) ∈ S₁.orientedCarrier) → ∀ z, S₂.height - η < z →
      z < S₂.height + η → χ (x, z) = χ₂ (x, S₂.height) := by
    rintro x ⟨v, hx⟩ z hz1 hz2
    rw [hχv, hhi x z (by linarith), hlo x (z - S₂.height) (by linarith), hmatch x v hx]
    ring
  have hvec : ∀ p v : ℝ × ℝ × ℝ, (∃ v', ((p.1, 0, 0), v') ∈ S₁.orientedCarrier) →
      S₂.height - η < p.2.2 → p.2.2 < S₂.height + η → v.1 = 0 → xShearVec χ p v = v := by
    intro p v hx hz1 hz2 hv
    refine xShearVec_of_eventually_const hχ.contDiff hv (b := χ₂ (p.1, S₂.height)) ?_
    filter_upwards [Ioo_mem_nhds hz1 hz2] with z hz
    exact hcolumn p.1 hx z hz.1 hz.2
  have hvec₁ : ∀ p v : ℝ × ℝ × ℝ, p.2.2 < δ → v.1 = 0 → xShearVec χ₁ p v = v := by
    intro p v hz hv
    exact xShearVec_of_eventually_const h₁.contDiff hv
      (eventually_of_mem (Iio_mem_nhds hz) fun z hz' => hlo _ z (le_of_lt hz'))
  have hvec₂ : ∀ p v : ℝ × ℝ × ℝ, S₂.height - δ < p.2.2 → v.1 = 0 → xShearVec χ₂ p v = v := by
    intro p v hz hv
    exact xShearVec_of_eventually_const h₂.contDiff hv
      (eventually_of_mem (Ioi_mem_nhds hz) fun z hz' => hhi _ z (le_of_lt hz'))
  -- the collars of the two factors at the junction
  have hC₁ : ∀ q ∈ S₁.orientedCarrier, q.1.2.2 < δ₁ →
      q.1.2.1 = 0 ∧ q.2.1 = 0 ∧ ∃ v', ((q.1.1, 0, 0), v') ∈ S₁.orientedCarrier := by
    intro q hq hz
    have h0 := (S₁.snd_snd_mem_Icc_of_mem_orientedCarrier hq).1
    obtain ⟨hy, hv1, -, e, he, hxe⟩ := hcol₁ q hq (by rw [sub_zero, abs_of_nonneg h0]; exact hz)
    obtain ⟨v', hv'⟩ := S₁.exists_endPoint_mem_orientedCarrier e
    refine ⟨hy, hv1, v', ?_⟩
    have hpt : S₁.endPoint e = (q.1.1, 0, 0) :=
      Prod.ext hxe.symm (Prod.ext (S₁.endPoint_mem_endLines e).2.2.1 he)
    rw [← hpt]
    exact hv'
  have hC₂ : ∀ q ∈ S₂.orientedCarrier, S₂.height - δ₂ < q.1.2.2 →
      q.1.2.1 = 0 ∧ q.2.1 = 0 ∧ ∃ v', ((q.1.1, 0, 0), v') ∈ S₁.orientedCarrier := by
    intro q hq hz
    have h0 := (S₂.snd_snd_mem_Icc_of_mem_orientedCarrier hq).2
    obtain ⟨hy, hv1, -, e, he, hxe⟩ := hcol₂ q hq (by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith)
    obtain ⟨v', hv'⟩ := S₂.exists_endPoint_mem_orientedCarrier e
    refine ⟨hy, hv1, v', ?_⟩
    have hpt : S₂.endPoint e = (q.1.1, 0, S₂.height) :=
      Prod.ext hxe.symm (Prod.ext (S₂.endPoint_mem_endLines e).2.2.1 he)
    rw [hends, ← hpt]
    exact hv'
  -- the glued shear on the lower factor
  have hFA : ∀ p ν : ℝ × ℝ × ℝ, (∃ v, (p, v) ∈ S₂.orientedCarrier) →
      (S₂.height - η < p.2.2 → ν.1 = 0) →
        xShearMap χ p = xShearMap χ₂ p ∧ xShearVec χ p ν = xShearVec χ₂ p ν := by
    rintro p ν ⟨v, hpv⟩ hν
    by_cases hz : p.2.2 < S₂.height - η / 2
    · have he := hbelow (p.1, p.2.2) hz
      refine ⟨Prod.ext he.self_of_nhds rfl, Prod.ext ?_ rfl⟩
      show fderiv ℝ χ (p.1, p.2.2) (ν.1, ν.2.2) = fderiv ℝ χ₂ (p.1, p.2.2) (ν.1, ν.2.2)
      rw [he.fderiv_eq]
    · rw [not_lt] at hz
      have hz2 := (S₂.snd_snd_mem_Icc_of_mem_orientedCarrier hpv).2
      have hz2' : p.2.2 ≤ S₂.height := hz2
      have hν1 := hν (by linarith)
      obtain ⟨-, -, hx⟩ := hC₂ (p, v) hpv (by show S₂.height - δ₂ < p.2.2; linarith)
      rw [hvec p ν hx (by linarith) (by linarith) hν1, hvec₂ p ν (by linarith) hν1]
      refine ⟨Prod.ext ?_ rfl, rfl⟩
      show χ (p.1, p.2.2) = χ₂ (p.1, p.2.2)
      rw [hcolumn p.1 hx _ (by linarith) (by linarith)]
      exact (hhi _ _ (by linarith)).symm
  -- the glued shear on the upper factor
  have hFB : ∀ p ν : ℝ × ℝ × ℝ, (∃ v, (p, v) ∈ S₁.orientedCarrier) → (p.2.2 < η → ν.1 = 0) →
      xShearMap χ (p + (0, 0, S₂.height)) = xShearMap χ₁ p + (0, 0, S₂.height) ∧
        xShearVec χ (p + (0, 0, S₂.height)) ν = xShearVec χ₁ p ν := by
    rintro p ν ⟨v, hpv⟩ hν
    have hp : p + (0, 0, S₂.height) = (p.1, p.2.1, p.2.2 + S₂.height) := by
      ext <;> simp
    have hz0 := (S₁.snd_snd_mem_Icc_of_mem_orientedCarrier hpv).1
    have hz0' : 0 ≤ p.2.2 := hz0
    rw [hp]
    by_cases hz : η / 2 < p.2.2
    · have he := habove (p.1, p.2.2 + S₂.height) (by show _ < _ + _; linarith)
      have hval : χ (p.1, p.2.2 + S₂.height) = χ₁ (p.1, p.2.2) := by
        rw [he.self_of_nhds]
        show χ₁ ((p.1, p.2.2 + S₂.height) - (0, S₂.height)) = _
        rw [hsub, add_sub_cancel_right]
      refine ⟨Prod.ext ?_ (Prod.ext ?_ ?_), Prod.ext ?_ rfl⟩
      · show χ (p.1, p.2.2 + S₂.height) = χ₁ (p.1, p.2.2) + 0
        rw [hval, add_zero]
      · show p.2.1 = p.2.1 + 0
        rw [add_zero]
      · rfl
      · show fderiv ℝ χ (p.1, p.2.2 + S₂.height) (ν.1, ν.2.2) =
          fderiv ℝ χ₁ (p.1, p.2.2) (ν.1, ν.2.2)
        rw [he.fderiv_eq, fderiv_comp_sub, hsub, add_sub_cancel_right]
    · rw [not_lt] at hz
      have hν1 := hν (by linarith)
      obtain ⟨-, -, v', hv'⟩ := hC₁ (p, v) hpv (by show p.2.2 < δ₁; linarith)
      rw [hvec (p.1, p.2.1, p.2.2 + S₂.height) ν ⟨v', hv'⟩ (by show _ < _ + _; linarith)
        (by show _ + _ < _; linarith) hν1, hvec₁ p ν (by linarith) hν1]
      refine ⟨Prod.ext ?_ (Prod.ext ?_ ?_), rfl⟩
      · show χ (p.1, p.2.2 + S₂.height) = χ₁ (p.1, p.2.2) + 0
        rw [hcolumn p.1 ⟨v', hv'⟩ _ (by linarith) (by linarith), hlo _ _ (by linarith),
          hmatch _ v' hv', add_zero]
      · show p.2.1 = p.2.1 + 0
        rw [add_zero]
      · rfl
  -- the two factors are vertical at distance less than `η` from the junction
  have hA : ∀ q ∈ S₂.orientedCarrier, (xShearMap χ q.1, xShearVec χ q.1 q.2) =
      (xShearMap χ₂ q.1, xShearVec χ₂ q.1 q.2) := by
    intro q hq
    obtain ⟨e1, e2⟩ := hFA q.1 q.2 ⟨q.2, hq⟩ fun hz => (hC₂ q hq (by linarith)).2.1
    rw [e1, e2]
  have hB : ∀ q ∈ S₁.orientedCarrier,
      (xShearMap χ (q.1 + (0, 0, S₂.height)), xShearVec χ (q.1 + (0, 0, S₂.height)) q.2) =
        (xShearMap χ₁ q.1 + (0, 0, S₂.height), xShearVec χ₁ q.1 q.2) := by
    intro q hq
    obtain ⟨e1, e2⟩ := hFB q.1 q.2 ⟨q.2, hq⟩ fun hz => (hC₁ q hq (by linarith)).2.1
    rw [e1, e2]
  refine ⟨χ, hχ, η, hη, hηδ, hFA, hFB, hw₁, hTw, hTh, fun x v => ?_, ?_⟩
  · -- the ends of the sheared factors at the junction
    rw [orientedCarrier_xShear, orientedCarrier_xShear]
    constructor
    · rintro ⟨q, hq, e⟩
      have e1 : χ₁ (q.1.1, q.1.2.2) = x := congrArg (fun r => r.1.1) e
      have e2 : q.1.2.1 = 0 := congrArg (fun r => r.1.2.1) e
      have e3 : q.1.2.2 = 0 := congrArg (fun r => r.1.2.2) e
      have e4 : xShearVec χ₁ q.1 q.2 = v := congrArg Prod.snd e
      obtain ⟨-, hv1, -⟩ := hC₁ q hq (by rw [e3]; exact hδ₁)
      rw [hvec₁ q.1 q.2 (by rw [e3]; exact hδ) hv1] at e4
      have hq' : ((q.1.1, 0, 0), q.2) ∈ S₁.orientedCarrier := by
        have : q = ((q.1.1, 0, 0), q.2) := Prod.ext (Prod.ext rfl (Prod.ext e2 e3)) rfl
        rw [← this]
        exact hq
      refine ⟨((q.1.1, 0, S₂.height), q.2), (hends _ _).1 hq', ?_⟩
      show (xShearMap χ₂ (q.1.1, 0, S₂.height), xShearVec χ₂ (q.1.1, 0, S₂.height) q.2) =
        ((x, 0, S₂.height), v)
      rw [hvec₂ (q.1.1, 0, S₂.height) q.2 (by show _ < S₂.height; linarith) hv1, e4]
      refine Prod.ext (Prod.ext ?_ rfl) rfl
      show χ₂ (q.1.1, S₂.height) = x
      rw [← hmatch _ _ hq', ← e1, e3]
    · rintro ⟨q, hq, e⟩
      have e1 : χ₂ (q.1.1, q.1.2.2) = x := congrArg (fun r => r.1.1) e
      have e2 : q.1.2.1 = 0 := congrArg (fun r => r.1.2.1) e
      have e3 : q.1.2.2 = S₂.height := congrArg (fun r => r.1.2.2) e
      have e4 : xShearVec χ₂ q.1 q.2 = v := congrArg Prod.snd e
      obtain ⟨-, hv1, -⟩ := hC₂ q hq (by rw [e3]; linarith)
      rw [hvec₂ q.1 q.2 (by rw [e3]; linarith) hv1] at e4
      have hq' : ((q.1.1, 0, S₂.height), q.2) ∈ S₂.orientedCarrier := by
        have : q = ((q.1.1, 0, S₂.height), q.2) := Prod.ext (Prod.ext rfl (Prod.ext e2 e3)) rfl
        rw [← this]
        exact hq
      have hq'' := (hends _ _).2 hq'
      refine ⟨((q.1.1, 0, 0), q.2), hq'', ?_⟩
      show (xShearMap χ₁ (q.1.1, 0, 0), xShearVec χ₁ (q.1.1, 0, 0) q.2) = ((x, 0, 0), v)
      rw [hvec₁ (q.1.1, 0, 0) q.2 (by show (0 : ℝ) < δ; exact hδ) hv1, e4]
      refine Prod.ext (Prod.ext ?_ rfl) rfl
      show χ₁ (q.1.1, 0) = x
      rw [hmatch _ _ hq'', ← e1, e3]
  · -- the oriented image of the sheared product
    rw [orientedCarrier_xShear, orientedCarrier_xShear, orientedCarrier_xShear, hoc, image_union,
      image_image, image_image]
    congr 1
    · exact image_congr hA
    · exact image_congr hB

/-- **Shearing a product.**  Let `T` be a product of `S₁` and `S₂`, both with vertical ends, and
let horizontal shears of `S₁` and of `S₂` be given that do not depend on the height near the
junction and agree at the points of the junction.  Then some horizontal shear carries `T` to a
product of the two sheared tangles. -/
theorem IsProduct.exists_xShear {S₁ : TangleB a₁ c₁} {S₂ : TangleB a₂ c₂} {T : TangleB a c}
    (h : IsProduct S₁ S₂ T) (hv₁ : S₁.HasVerticalEnds) (hv₂ : S₂.HasVerticalEnds)
    {χ₁ χ₂ : ℝ × ℝ → ℝ} (h₁ : IsXShear χ₁ S₁.width) (h₂ : IsXShear χ₂ S₂.width) {δ : ℝ}
    (hδ : 0 < δ) (hlo : ∀ x z, z ≤ δ → χ₁ (x, z) = χ₁ (x, 0))
    (hhi : ∀ x z, S₂.height - δ ≤ z → χ₂ (x, z) = χ₂ (x, S₂.height))
    (hmatch : ∀ x v, ((x, 0, 0), v) ∈ S₁.orientedCarrier → χ₁ (x, 0) = χ₂ (x, S₂.height)) :
    ∃ (χ : ℝ × ℝ → ℝ) (hχ : IsXShear χ T.width),
      IsProduct (S₁.xShear χ₁ h₁) (S₂.xShear χ₂ h₂) (T.xShear χ hχ) := by
  obtain ⟨χ, hχ, -, -, -, -, -, hP⟩ := h.exists_xShear_apply hv₁ hv₂ h₁ h₂ hδ hlo hhi hmatch
  exact ⟨χ, hχ, hP⟩

/-! ### The points of the junction -/

/-- The end points on the bottom or the top face of the box are the points of the oriented
image there. -/
theorem exists_endPoint_eq_iff (S : TangleB a c) {x z₀ : ℝ} (hz₀ : z₀ = 0 ∨ z₀ = S.height) :
    (∃ e, S.endPoint e = (x, 0, z₀)) ↔ ∃ v, ((x, 0, z₀), v) ∈ S.orientedCarrier := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨v, hv⟩ := S.exists_endPoint_mem_orientedCarrier e
    exact ⟨v, he ▸ hv⟩
  · rintro ⟨v, hv⟩
    obtain ⟨i, t, ht, hp, -⟩ := (S.mem_orientedCarrier_face_iff (p := (x, 0, z₀)) hz₀).1 hv
    rcases ht with rfl | rfl
    · exact ⟨(i, false), hp⟩
    · exact ⟨(i, true), hp⟩

/-- If a horizontal shear carries a tangle to a tangle that is fixed-end isotopic to a second
one, it carries the end points of the first tangle on a face onto the end points of the second
on that face. -/
theorem FixedEndIsotopic.xShear_ends {S S' : TangleB a c} {χ : ℝ × ℝ → ℝ}
    {h : IsXShear χ S.width} (i : (S.xShear χ h).FixedEndIsotopic S') {z₀ : ℝ}
    (hz₀ : z₀ = 0 ∨ z₀ = S.height) :
    (∀ x, (∃ v, ((x, 0, z₀), v) ∈ S.orientedCarrier) →
      ∃ v, ((χ (x, z₀), 0, z₀), v) ∈ S'.orientedCarrier) ∧
    ∀ x', (∃ v, ((x', 0, z₀), v) ∈ S'.orientedCarrier) →
      ∃ x, (∃ v, ((x, 0, z₀), v) ∈ S.orientedCarrier) ∧ χ (x, z₀) = x' := by
  have hz₀' : z₀ = 0 ∨ z₀ = S'.height := by
    rw [← i.height_eq]
    exact hz₀
  obtain ⟨σ, hσ⟩ := i.exists_perm_endPoint
  have hend : ∀ e, S'.endPoint (σ e.1, e.2) = xShearMap χ (S.endPoint e) := fun e => hσ e
  constructor
  · intro x hx
    obtain ⟨e, he⟩ := (S.exists_endPoint_eq_iff hz₀).2 hx
    refine (S'.exists_endPoint_eq_iff hz₀').1 ⟨(σ e.1, e.2), ?_⟩
    rw [hend e, he]
    rfl
  · intro x' hx'
    obtain ⟨e', he'⟩ := (S'.exists_endPoint_eq_iff hz₀').2 hx'
    have h1 := hend (σ.symm e'.1, e'.2)
    rw [Equiv.apply_symm_apply, he'] at h1
    have e1 : x' = χ ((S.endPoint (σ.symm e'.1, e'.2)).1, (S.endPoint (σ.symm e'.1, e'.2)).2.2) :=
      congrArg Prod.fst h1
    have e2 : (0 : ℝ) = (S.endPoint (σ.symm e'.1, e'.2)).2.1 :=
      congrArg (fun r : ℝ × ℝ × ℝ => r.2.1) h1
    have e3 : z₀ = (S.endPoint (σ.symm e'.1, e'.2)).2.2 :=
      congrArg (fun r : ℝ × ℝ × ℝ => r.2.2) h1
    refine ⟨(S.endPoint (σ.symm e'.1, e'.2)).1,
      (S.exists_endPoint_eq_iff hz₀).1 ⟨(σ.symm e'.1, e'.2), ?_⟩, ?_⟩
    · exact Prod.ext rfl (Prod.ext e2.symm e3.symm)
    · rw [e1, ← e3]

/-- **The shears of the two factors agree at the junction.**  Let the end points of `S₁` on its
bottom face be those of `S₂` on its top face, and likewise for `S₁'` and `S₂'`.  If horizontal
shears carry `S₁` and `S₂` to tangles that are fixed-end isotopic to `S₁'` and to `S₂'`, then
the two shears move each point of the junction to the same place. -/
theorem xShear_junction_eq {S₁ S₁' : TangleB a₁ c₁} {S₂ S₂' : TangleB a₂ c₂}
    (hends : ∀ x v, ((x, 0, 0), v) ∈ S₁.orientedCarrier ↔
      ((x, 0, S₂.height), v) ∈ S₂.orientedCarrier)
    (hends' : ∀ x v, ((x, 0, 0), v) ∈ S₁'.orientedCarrier ↔
      ((x, 0, S₂'.height), v) ∈ S₂'.orientedCarrier)
    {χ₁ χ₂ : ℝ × ℝ → ℝ} {h₁ : IsXShear χ₁ S₁.width} {h₂ : IsXShear χ₂ S₂.width}
    (i₁ : (S₁.xShear χ₁ h₁).FixedEndIsotopic S₁') (i₂ : (S₂.xShear χ₂ h₂).FixedEndIsotopic S₂')
    (x : ℝ) (v : ℝ × ℝ × ℝ) (hx : ((x, 0, 0), v) ∈ S₁.orientedCarrier) :
    χ₁ (x, 0) = χ₂ (x, S₂.height) := by
  have hh₂ : S₂.height = S₂'.height := i₂.height_eq
  obtain ⟨-, hb₁⟩ := i₁.xShear_ends (z₀ := 0) (Or.inl rfl)
  obtain ⟨ha₂, -⟩ := i₂.xShear_ends (z₀ := S₂.height) (Or.inr rfl)
  have hd₁ := h₁.isIncrDiffeo 0
  have hd₂ := h₂.isIncrDiffeo S₂.height
  -- the points of the junction
  obtain ⟨P, hPdef⟩ : ∃ P : Set ℝ, P = {x | ∃ v, ((x, 0, 0), v) ∈ S₁.orientedCarrier} :=
    ⟨_, rfl⟩
  have hPfin : P.Finite := by
    refine (Set.finite_range fun e => (S₁.endPoint e).1).subset ?_
    intro y hy
    rw [hPdef] at hy
    obtain ⟨e, he⟩ := (S₁.exists_endPoint_eq_iff (Or.inl rfl)).2 hy
    exact ⟨e, by show (S₁.endPoint e).1 = y; rw [he]⟩
  -- the second shear followed by the inverse of the first maps the junction into itself
  have hmaps : ∀ y ∈ P, Function.invFun (fun x => χ₁ (x, 0)) (χ₂ (y, S₂.height)) ∈ P := by
    intro y hy
    rw [hPdef] at hy
    obtain ⟨u, hu⟩ := hy
    obtain ⟨u', hu'⟩ := ha₂ y ⟨u, (hends y u).1 hu⟩
    have hu'' : ((χ₂ (y, S₂.height), 0, S₂'.height), u') ∈ S₂'.orientedCarrier := by
      rw [← hh₂]
      exact hu'
    obtain ⟨y', hy', hyy'⟩ := hb₁ _ ⟨u', (hends' _ u').2 hu''⟩
    rw [← hyy', hd₁.invFun_apply y', hPdef]
    exact hy'
  have hmono : StrictMono fun y => Function.invFun (fun x => χ₁ (x, 0)) (χ₂ (y, S₂.height)) :=
    hd₁.invFun.strictMono.comp hd₂.strictMono
  have hfix := hmono.apply_eq_of_mapsTo_finite hPfin hmaps (x := x) (by
    rw [hPdef]
    exact ⟨v, hx⟩)
  have := hd₁.apply_invFun (χ₂ (x, S₂.height))
  rw [hfix] at this
  exact this

/-! ### Rescaling a product -/

/-- The velocity of an arc of a rescaled tangle. -/
theorem deriv_rescale_arc (T : TangleB a c) {f g : ℝ → ℝ} (hf : IsIncrDiffeo f)
    (hg : IsIncrDiffeo g) (hf0 : f 0 = 0) (hg0 : g 0 = 0) (i : Fin a) (t : ℝ) :
    deriv ((T.rescale f g hf hg hf0 hg0).arc i) t =
      (deriv f (T.arc i t).1 * (deriv (T.arc i) t).1, (deriv (T.arc i) t).2.1,
        deriv g (T.arc i t).2.2 * (deriv (T.arc i) t).2.2) :=
  (hasDerivAt_scale (hf.hasDerivAt _) (hg.hasDerivAt _)
    (((T.arc_contDiff i).differentiable (by simp)) t).hasDerivAt).deriv

/-- The velocity of a closed component of a rescaled tangle. -/
theorem deriv_rescale_circle (T : TangleB a c) {f g : ℝ → ℝ} (hf : IsIncrDiffeo f)
    (hg : IsIncrDiffeo g) (hf0 : f 0 = 0) (hg0 : g 0 = 0) (j : Fin c) (t : ℝ) :
    deriv ((T.rescale f g hf hg hf0 hg0).circle j) t =
      (deriv f (T.circle j t).1 * (deriv (T.circle j) t).1, (deriv (T.circle j) t).2.1,
        deriv g (T.circle j t).2.2 * (deriv (T.circle j) t).2.2) :=
  (hasDerivAt_scale (hf.hasDerivAt _) (hg.hasDerivAt _)
    (((T.circle_contDiff j).differentiable (by simp)) t).hasDerivAt).deriv

/-- The oriented image of a rescaled tangle is the image of the oriented image of the tangle
under the rescaling and its differential. -/
theorem orientedCarrier_rescale (T : TangleB a c) {f g : ℝ → ℝ} (hf : IsIncrDiffeo f)
    (hg : IsIncrDiffeo g) (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    (T.rescale f g hf hg hf0 hg0).orientedCarrier =
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => ((f q.1.1, q.1.2.1, g q.1.2.2),
        (deriv f q.1.1 * q.2.1, q.2.2.1, deriv g q.1.2.2 * q.2.2.2))) '' T.orientedCarrier := by
  have key : ∀ (k d d' : ℝ) (v : ℝ × ℝ × ℝ), k • ((d * v.1, v.2.1, d' * v.2.2) : ℝ × ℝ × ℝ) =
      (d * (k • v).1, (k • v).2.1, d' * (k • v).2.2) := by
    intro k d d' v
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · simp only [Prod.smul_fst, smul_eq_mul]
      ring
    · simp only [Prod.smul_snd, smul_eq_mul]
      ring
  ext q
  constructor
  · rintro (⟨i, t, ht, k, hk, rfl⟩ | ⟨j, t, k, hk, rfl⟩)
    · refine ⟨_, T.mem_orientedCarrier_arc i ht hk, ?_⟩
      rw [deriv_rescale_arc, key]
      rfl
    · refine ⟨_, T.mem_orientedCarrier_circle j t hk, ?_⟩
      rw [deriv_rescale_circle, key]
      rfl
  · rintro ⟨p, hp | hp, rfl⟩
    · obtain ⟨i, t, ht, k, hk, rfl⟩ := hp
      refine Or.inl ⟨i, t, ht, k, hk, ?_⟩
      rw [deriv_rescale_arc, key]
      rfl
    · obtain ⟨j, t, k, hk, rfl⟩ := hp
      refine Or.inr ⟨j, t, k, hk, ?_⟩
      rw [deriv_rescale_circle, key]
      rfl

/-- A rescaling of the box keeps the ends of a tangle vertical. -/
theorem HasVerticalEnds.rescale {S : TangleB a c} (hv : S.HasVerticalEnds) {f g : ℝ → ℝ}
    (hf : IsIncrDiffeo f) (hg : IsIncrDiffeo g) (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    (S.rescale f g hf hg hf0 hg0).HasVerticalEnds := by
  intro i
  obtain ⟨ε, hε, hc⟩ := hv i
  refine ⟨ε, hε, fun t ht => ?_⟩
  obtain ⟨d1, d2⟩ := hc t ht
  rw [deriv_rescale_arc]
  exact ⟨by show deriv f _ * _ = 0; rw [d1, mul_zero], d2⟩

/-- **Rescaling a product.**  The image of a product of `S₁` and `S₂` under a rescaling of its
box is a product of the images of `S₁` and `S₂` under the rescalings of their boxes with the
same rescaling of the width; the rescaling `g₁` of the height of the upper factor `S₁` is the
rescaling `g` of the height of the product, read from the height of the junction. -/
theorem IsProduct.rescale {S₁ : TangleB a₁ c₁} {S₂ : TangleB a₂ c₂} {T : TangleB a c}
    (h : IsProduct S₁ S₂ T) {f g g₁ : ℝ → ℝ} (hf : IsIncrDiffeo f) (hg : IsIncrDiffeo g)
    (hg₁ : IsIncrDiffeo g₁) (hf0 : f 0 = 0) (hg0 : g 0 = 0) (hg₁0 : g₁ 0 = 0)
    (hgg : ∀ z, g₁ z = g (z + S₂.height) - g S₂.height) :
    IsProduct (S₁.rescale f g₁ hf hg₁ hf0 hg₁0) (S₂.rescale f g hf hg hf0 hg0)
      (T.rescale f g hf hg hf0 hg0) := by
  obtain ⟨hw₁, hTw, hTh, hends, hoc⟩ := h
  have hd : ∀ z, deriv g₁ z = deriv g (z + S₂.height) := by
    intro z
    have e : g₁ = fun z => g (z + S₂.height) - g S₂.height := funext hgg
    have h1 : HasDerivAt (fun z : ℝ => z + S₂.height) 1 z := (hasDerivAt_id z).add_const _
    have h2 : HasDerivAt (fun z => g (z + S₂.height) - g S₂.height)
        (deriv g (z + S₂.height) * 1) z :=
      ((hg.hasDerivAt (z + S₂.height)).comp z h1).sub_const (g S₂.height)
    rw [e, h2.deriv, mul_one]
  refine ⟨congrArg f hw₁, congrArg f hTw, ?_, fun x v => ?_, ?_⟩
  · show g T.height = g₁ S₁.height + g S₂.height
    rw [hgg, hTh]
    ring
  · rw [orientedCarrier_rescale, orientedCarrier_rescale]
    show _ ↔ ((x, 0, g S₂.height), v) ∈ _
    constructor
    · rintro ⟨q, hq, e⟩
      have e1 : f q.1.1 = x := congrArg (fun r => r.1.1) e
      have e2 : q.1.2.1 = 0 := congrArg (fun r => r.1.2.1) e
      have e3 : g₁ q.1.2.2 = 0 := congrArg (fun r => r.1.2.2) e
      have e4 : (deriv f q.1.1 * q.2.1, q.2.2.1, deriv g₁ q.1.2.2 * q.2.2.2) = v :=
        congrArg Prod.snd e
      have e5 : q.1.2.2 = 0 := hg₁.strictMono.injective (e3.trans hg₁0.symm)
      have hq' : ((q.1.1, 0, 0), q.2) ∈ S₁.orientedCarrier := by
        have : q = ((q.1.1, 0, 0), q.2) := Prod.ext (Prod.ext rfl (Prod.ext e2 e5)) rfl
        rw [← this]
        exact hq
      refine ⟨((q.1.1, 0, S₂.height), q.2), (hends _ _).1 hq', ?_⟩
      show ((f q.1.1, 0, g S₂.height), (deriv f q.1.1 * q.2.1, q.2.2.1,
        deriv g S₂.height * q.2.2.2)) = ((x, 0, g S₂.height), v)
      rw [e1, ← e4, e5, hd, zero_add]
    · rintro ⟨q, hq, e⟩
      have e1 : f q.1.1 = x := congrArg (fun r => r.1.1) e
      have e2 : q.1.2.1 = 0 := congrArg (fun r => r.1.2.1) e
      have e3 : g q.1.2.2 = g S₂.height := congrArg (fun r => r.1.2.2) e
      have e4 : (deriv f q.1.1 * q.2.1, q.2.2.1, deriv g q.1.2.2 * q.2.2.2) = v :=
        congrArg Prod.snd e
      have e5 : q.1.2.2 = S₂.height := hg.strictMono.injective e3
      have hq' : ((q.1.1, 0, S₂.height), q.2) ∈ S₂.orientedCarrier := by
        have : q = ((q.1.1, 0, S₂.height), q.2) := Prod.ext (Prod.ext rfl (Prod.ext e2 e5)) rfl
        rw [← this]
        exact hq
      refine ⟨((q.1.1, 0, 0), q.2), (hends _ _).2 hq', ?_⟩
      show ((f q.1.1, 0, g₁ 0), (deriv f q.1.1 * q.2.1, q.2.2.1, deriv g₁ 0 * q.2.2.2)) =
        ((x, 0, 0), v)
      rw [e1, ← e4, e5, hd, zero_add, hg₁0]
  · rw [orientedCarrier_rescale, orientedCarrier_rescale, orientedCarrier_rescale, hoc,
      image_union, image_image, image_image]
    congr 1
    refine image_congr fun q _ => ?_
    show ((f (q.1 + (0, 0, S₂.height)).1, (q.1 + (0, 0, S₂.height)).2.1,
        g (q.1 + (0, 0, S₂.height)).2.2),
      (deriv f (q.1 + (0, 0, S₂.height)).1 * q.2.1, q.2.2.1,
        deriv g (q.1 + (0, 0, S₂.height)).2.2 * q.2.2.2)) =
      ((f q.1.1, q.1.2.1, g₁ q.1.2.2) + (0, 0, g S₂.height),
        (deriv f q.1.1 * q.2.1, q.2.2.1, deriv g₁ q.1.2.2 * q.2.2.2))
    have hp1 : (q.1 + (0, 0, S₂.height)).1 = q.1.1 := by simp
    have hp2 : (q.1 + (0, 0, S₂.height)).2.1 = q.1.2.1 := by simp
    have hp3 : (q.1 + (0, 0, S₂.height)).2.2 = q.1.2.2 + S₂.height := by simp
    rw [hp1, hp2, hp3, hd, hgg]
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) rfl
    · simp
    · simp
    · simp

/-- **Rescalings for two stacked boxes.**  For two boxes of width `w` and heights `h₁` (above)
and `h₂` (below) and two boxes of width `w'` and heights `h₁'` and `h₂'` there are a rescaling
`f` of the width, a rescaling `g` of the height of the stack and a rescaling `g₁` of the height
of the upper box, which is `g` read from the height `h₂` of the junction, that carry the first
two boxes onto the other two. -/
theorem exists_isIncrDiffeo_stack {w w' h₁ h₂ h₁' h₂' : ℝ} (hw : 0 < w) (hw' : 0 < w')
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hh₁' : 0 < h₁') (hh₂' : 0 < h₂') :
    ∃ f g g₁ : ℝ → ℝ, IsIncrDiffeo f ∧ IsIncrDiffeo g ∧ IsIncrDiffeo g₁ ∧ f 0 = 0 ∧ g 0 = 0 ∧
      g₁ 0 = 0 ∧ f w = w' ∧ g h₂ = h₂' ∧ g₁ h₁ = h₁' ∧ ∀ z, g₁ z = g (z + h₂) - g h₂ := by
  -- the rescaling of the width
  obtain ⟨f, hfdef⟩ : ∃ f : ℝ → ℝ, f = fun x => w' / w * x := ⟨_, rfl⟩
  have hf : IsIncrDiffeo f := by
    rw [hfdef]
    exact ⟨contDiff_const.mul contDiff_id, fun t => by
      rw [deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
      exact div_pos hw' hw, fun y => ⟨y / (w' / w), mul_div_cancel₀ y (div_pos hw' hw).ne'⟩⟩
  have hf0 : f 0 = 0 := by rw [hfdef]; simp
  have hfw : f w = w' := by
    rw [hfdef]
    exact div_mul_cancel₀ _ hw.ne'
  -- the rescaling of the height
  obtain ⟨g, hg, hgc, hgm⟩ := exists_isIncrDiffeo_map_eq [h₂, h₁ + h₂] [h₂', h₁' + h₂'] 0 rfl
    (by simp; exact ⟨⟨hh₂, add_pos hh₁ hh₂⟩, hh₁⟩)
    (by simp; exact ⟨⟨hh₂', add_pos hh₁' hh₂'⟩, hh₁'⟩)
  have hg : IsIncrDiffeo g := hg
  have hg0 : g 0 = 0 := hgc 0 le_rfl
  have hg2 : g h₂ = h₂' := by
    have := congrArg (fun l => l.head?) hgm
    simpa using this
  have hg12 : g (h₁ + h₂) = h₁' + h₂' := by
    have := congrArg (fun l => l.tail.head?) hgm
    simpa using this
  have hg₁ : IsIncrDiffeo fun z => g (z + h₂) - g h₂ := by
    have e : (fun z => g (z + h₂) - g h₂) = fun x => g (x - -h₂) + -g h₂ := by
      funext x
      rw [sub_neg_eq_add, ← sub_eq_add_neg]
    rw [e]
    exact hg.shift _ _
  refine ⟨f, g, fun z => g (z + h₂) - g h₂, hf, hg, hg₁, hf0, hg0, ?_, hfw, hg2, ?_,
    fun z => rfl⟩
  · show g (0 + h₂) - g h₂ = 0
    rw [zero_add, sub_self]
  · show g (h₁ + h₂) - g h₂ = h₁'
    rw [hg12, hg2]
    ring

/-! ### The product on classes up to isotopy with free ends -/

/-- The product is well defined up to isotopy with free ends, for factors in the same boxes: see
`TangleB.IsProduct.exists_freeEndIsotopic`. -/
theorem IsProduct.exists_freeEndIsotopic_of_box_eq {S₁ S₁' : TangleB a₁ c₁}
    {S₂ S₂' : TangleB a₂ c₂} {T : TangleB a c} {T' : TangleB a' c'} (h : IsProduct S₁ S₂ T)
    (h' : IsProduct S₁' S₂' T') (hv₁ : S₁.HasVerticalEnds) (hv₁' : S₁'.HasVerticalEnds)
    (hv₂ : S₂.HasVerticalEnds) (hv₂' : S₂'.HasVerticalEnds) (i₁ : S₁.FreeEndIsotopic S₁')
    (i₂ : S₂.FreeEndIsotopic S₂') (hw₁ : S₁.width = S₁'.width) (hh₁ : S₁.height = S₁'.height)
    (hw₂ : S₂.width = S₂'.width) (hh₂ : S₂.height = S₂'.height) :
    ∃ T'' : TangleB a c, T.FreeEndIsotopic T'' ∧ T''.width = T'.width ∧
      T''.height = T'.height ∧ T''.orientedCarrier = T'.orientedCarrier := by
  obtain ⟨χ₁, hχ₁, hlo₁, hhi₁, j₁⟩ := i₁.exists_xShear_fixedEndIsotopic hw₁ hh₁
  obtain ⟨χ₂, hχ₂, hlo₂, hhi₂, j₂⟩ := i₂.exists_xShear_fixedEndIsotopic hw₂ hh₂
  have hp₁ := S₁.height_pos
  have hp₂ := S₂.height_pos
  obtain ⟨δ, hδ, hδ₁, hδ₂⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ S₁.height / 3 ∧ δ ≤ S₂.height / 3 :=
    ⟨min (S₁.height / 3) (S₂.height / 3), lt_min (by linarith) (by linarith), min_le_left _ _,
      min_le_right _ _⟩
  obtain ⟨χ, hχ, hP⟩ := h.exists_xShear hv₁ hv₂ hχ₁ hχ₂ hδ
    (fun x z hz => hlo₁ x z (hz.trans hδ₁)) (fun x z hz => hhi₂ x z (by linarith))
    (xShear_junction_eq h.ends_iff h'.ends_iff j₁ j₂)
  have hvx₁ : (S₁.xShear χ₁ hχ₁).HasVerticalEnds :=
    hv₁.xShear hχ₁ (δ := S₁.height / 3) (by linarith) hlo₁
      (fun x z hz => hhi₁ x z (by linarith))
  have hvx₂ : (S₂.xShear χ₂ hχ₂).HasVerticalEnds :=
    hv₂.xShear hχ₂ (δ := S₂.height / 3) (by linarith) hlo₂
      (fun x z hz => hhi₂ x z (by linarith))
  obtain ⟨T'', hiso, hoc⟩ := hP.exists_fixedEndIsotopic h' hvx₁ hv₁' hvx₂ hv₂' j₁ j₂
  refine ⟨T'', (T.freeEndIsotopic_xShear hχ).trans hiso.isotopic.freeEndIsotopic, ?_, ?_, hoc⟩
  · rw [← hiso.width_eq, h'.width_right, ← hw₂]
    exact h.width_right
  · rw [← hiso.height_eq, h'.height_eq, ← hh₁, ← hh₂]
    exact h.height_eq

/-- **The product is well defined up to isotopy with free ends.**  Let `T` be a product of `S₁`
and `S₂` and `T'` a product of `S₁'` and `S₂'`, all four factors being vertical near their end
points.  If `S₁` is isotopic with free ends to `S₁'` and `S₂` to `S₂'`, then `T` is isotopic
with free ends to a tangle in the box of `T'` with the oriented image of `T'`.  The numbers of
components of `T` and `T'` are not assumed to agree.

The product is first rescaled so that its factors lie in the boxes of `S₁'` and `S₂'`; then
horizontal shears of the two factors that turn the isotopies with free ends into fixed-end
isotopies are glued across the junction, where the product consists of vertical segments. -/
theorem IsProduct.exists_freeEndIsotopic {S₁ S₁' : TangleB a₁ c₁} {S₂ S₂' : TangleB a₂ c₂}
    {T : TangleB a c} {T' : TangleB a' c'} (h : IsProduct S₁ S₂ T) (h' : IsProduct S₁' S₂' T')
    (hv₁ : S₁.HasVerticalEnds) (hv₁' : S₁'.HasVerticalEnds) (hv₂ : S₂.HasVerticalEnds)
    (hv₂' : S₂'.HasVerticalEnds) (i₁ : S₁.FreeEndIsotopic S₁') (i₂ : S₂.FreeEndIsotopic S₂') :
    ∃ T'' : TangleB a c, T.FreeEndIsotopic T'' ∧ T''.width = T'.width ∧
      T''.height = T'.height ∧ T''.orientedCarrier = T'.orientedCarrier := by
  obtain ⟨f, g, g₁, hf, hg, hg₁, hf0, hg0, hg₁0, hfw, hg2, hg1, hgg⟩ :=
    exists_isIncrDiffeo_stack S₂.width_pos S₂'.width_pos S₁.height_pos S₂.height_pos
      S₁'.height_pos S₂'.height_pos
  -- the rescaled product and its factors
  have hP := h.rescale hf hg hg₁ hf0 hg0 hg₁0 hgg
  have r₁ : S₁.IsRescaling (S₁.rescale f g₁ hf hg₁ hf0 hg₁0) :=
    ⟨f, g₁, isRescalingVia_rescale S₁ hf hg₁ hf0 hg₁0⟩
  have r₂ : S₂.IsRescaling (S₂.rescale f g hf hg hf0 hg0) :=
    ⟨f, g, isRescalingVia_rescale S₂ hf hg hf0 hg0⟩
  have r : T.IsRescaling (T.rescale f g hf hg hf0 hg0) :=
    ⟨f, g, isRescalingVia_rescale T hf hg hf0 hg0⟩
  obtain ⟨T'', hiso, hw'', hh'', hoc⟩ := hP.exists_freeEndIsotopic_of_box_eq h'
    (hv₁.rescale hf hg₁ hf0 hg₁0) hv₁' (hv₂.rescale hf hg hf0 hg0) hv₂'
    (r₁.isotopic.freeEndIsotopic.symm.trans i₁) (r₂.isotopic.freeEndIsotopic.symm.trans i₂)
    (by
      show f S₁.width = S₁'.width
      rw [h.width_eq, hfw, h'.width_eq])
    hg1 hfw hg2
  exact ⟨T'', r.isotopic.freeEndIsotopic.trans hiso, hw'', hh'', hoc⟩

/-- **The product is well defined up to isotopy with free ends.**  Let `T` be a product of `S₁`
and `S₂` and `T'` a product of `S₁'` and `S₂'`, all four factors being vertical near their end
points.  If `S₁` is isotopic with free ends to `S₁'` and `S₂` to `S₂'`, then `T` is isotopic
with free ends to `T'`. -/
theorem IsProduct.freeEndIsotopic {S₁ S₁' : TangleB a₁ c₁} {S₂ S₂' : TangleB a₂ c₂}
    {T T' : TangleB a c} (h : IsProduct S₁ S₂ T) (h' : IsProduct S₁' S₂' T')
    (hv₁ : S₁.HasVerticalEnds) (hv₁' : S₁'.HasVerticalEnds) (hv₂ : S₂.HasVerticalEnds)
    (hv₂' : S₂'.HasVerticalEnds) (i₁ : S₁.FreeEndIsotopic S₁') (i₂ : S₂.FreeEndIsotopic S₂') :
    T.FreeEndIsotopic T' := by
  obtain ⟨T'', hiso, hw, hh, hoc⟩ := h.exists_freeEndIsotopic h' hv₁ hv₁' hv₂ hv₂' i₁ i₂
  exact hiso.trans
    (isReparam_of_orientedCarrier_eq hw hh hoc).fixedEndIsotopic.isotopic.freeEndIsotopic

end TangleB
