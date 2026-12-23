/-
Families of discs of the standing cylinder.
-/
import Canon.Lemmas.SkeinCount.Cylinder.Discs
import Canon.Lemmas.SkeinCount.Sections
import Canon.Lemmas.SkeinCount.StableMaps

/-!
# Families of discs

For every space of parameters and every choice of positions on a line for each of them there is a
family of stable maps to the standing cylinder of which the parameter selects the discs at these
positions.  In one such family two discs are born at the parameter zero.

## Main definitions

* `SkeinsOnBranes.Cylinder.DiscFamily`: families of stable maps of the class of these discs.
* `SkeinsOnBranes.Cylinder.discs`: the discs `z ↦ (z, x, 0)`.
* `SkeinsOnBranes.Cylinder.birth`: the discs at the square roots of the parameter.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff
open EuclideanHalfSpace Canon.Models.CayleyDisc

namespace SkeinsOnBranes.Cylinder

/-- The families of stable maps to the standing cylinder of the class of its discs. -/
abbrev DiscFamily : Type 1 :=
  CurveFamily standing (flatDiscClass 0)

/-- The discs `z ↦ (z, x, 0)`, of which the parameter `l` selects those with `x` in `m l`. -/
abbrev discs {P : Type} [TopologicalSpace P] [PathConnectedSpace P] (m : P → Set ℝ) :
    DiscFamily where
  Label := ℝ
  curve x := discAt (x, 0)
  eq_of_isomorphic _ _ h := congrArg Prod.fst (eq_of_isomorphic h)
  hasCurveTopology := hasCurveTopology_withMap discCurve (fun x => contMDiff_discAt (x, 0))
    (continuous_tangentMap_discAt.comp
      (((Continuous.prodMk_left (0 : ℝ)).comp continuous_fst).prodMk continuous_snd))
  Param := P
  pathConnected := inferInstance
  time _ := 0
  continuous_time := continuous_const
  moduli := m
  isCurveAt _ := ⟨0, isCurveAt_discAt _ _⟩
  isCurveAt_time _ _ _ := isCurveAt_discAt _ _

section

variable {P : Type} [TopologicalSpace P] [PathConnectedSpace P] {m : P → Set ℝ}

theorem isEmbedded_discs {c : (discs m).Point} (hc : c ∈ range (discs m).point) :
    ((discs m).map c).IsEmbedded ∧ ((discs m).map c).IsTransverse standing.toBraneFamily 0 := by
  obtain ⟨x, rfl⟩ := hc
  have h := (discs m).map_point x
  exact (congrArg (fun u : NodalMap _ _ => u.IsEmbedded ∧ u.IsTransverse standing.toBraneFamily 0)
    h).mpr
    ⟨isEmbedded_discAt _, isTransverse_discAt _ _⟩

theorem topologicalType_discs {c : (discs m).Point} (hc : c ∈ range (discs m).point) :
    ((discs m).map c).topologicalType = discCurve.topologicalType := by
  obtain ⟨x, rfl⟩ := hc
  exact (congrArg NodalMap.topologicalType ((discs m).map_point x)).trans rfl

theorem coherence_discs (l : P) (c : (discs m).Point)
    (hc : ((discs m).map c).IsCurveAt standing.toBraneFamily (flatDiscClass 0) 0) :
    c ∈ (discs m).point '' m l ↔ ∃ c' ∈ (discs m).point '' m l,
      ((discs m).map c').Isomorphic ((discs m).map c).normalisation :=
  (discs m).coherence (fun _ x _ => ⟨rfl, (isEmbedded_discAt (x, 0)).2.1,
    fun _ hp => notMem_standing_discAt (x, 0) _ hp⟩) l c hc

/-- A compact set of discs has a compact set of positions. -/
theorem isCompact_of_discs {T : Set ℝ} (h : IsCompact {c ∈ (discs m).point '' T |
    ((discs m).map c).topologicalType = discCurve.topologicalType}) : IsCompact T := by
  refine ((discs m).isOpenEmbedding_point.isInducing.isCompact_iff).2 ?_
  convert h using 1
  exact (sep_eq_self_iff_mem_true.2 fun c hc =>
    topologicalType_discs (image_subset_range _ _ hc)).symm

end

theorem not_isCompact_range_intCast : ¬ IsCompact (range ((↑) : ℤ → ℝ)) := fun h => by
  obtain ⟨R, hR⟩ := h.bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt R
  exact hn.not_ge (hR ⟨n, by simp⟩)

/-- The disc at the position of the parameter. -/
abbrev moving : CurveFamily standing (flatDiscClass 0) :=
  discs fun x : ℝ => {x}

/-- A weight of the moving disc that jumps at zero. -/
def jump (l : ℝ) (_ : moving.Point) : ℤ :=
  if l < 0 then 1 else 2

/-- A disc that is there until the parameter zero. -/
abbrev vanishing : CurveFamily standing (flatDiscClass 0) :=
  discs fun l : ℝ => {x | x = 0 ∧ l ≤ 0}

/-- The discs of two births at the same parameter. -/
abbrev twoBirths : CurveFamily standing (flatDiscClass 0) :=
  discs fun l : ℝ => {x | x ^ 2 = l ∨ (x - 5) ^ 2 = l}

/-- The discs at the square roots of the parameter: two of them are born at zero. -/
abbrev birth : CurveFamily standing (flatDiscClass 0) :=
  discs fun l : ℝ => {x | x ^ 2 = l}

/-- The weights of the two discs: opposite signs. -/
def sign (_ x : ℝ) : ℤ :=
  if 0 < x then 1 else -1

/-- The affine path from `a` to `b`. -/
def affinePath (a b : ℝ) : Path a b where
  toFun t := a + t * (b - a)
  source' := by simp
  target' := by simp

theorem affinePath_extend {a b t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (affinePath a b).extend t = a + t * (b - a) :=
  (affinePath a b).extend_apply ht

/-- The affine path between numbers other than zero is zero at one time at most, which is not one
of its ends. -/
theorem eq_of_affinePath_eq_zero {a b t : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (ht : (affinePath a b).extend t = 0) :
    t ∈ Ioo (0 : ℝ) 1 ∧ b - a ≠ 0 ∧ t = -a / (b - a) := by
  have h0 : 0 < t := by
    by_contra h
    exact ha (((affinePath a b).extend_of_le_zero (not_lt.1 h)).symm.trans ht)
  have h1 : t < 1 := by
    by_contra h
    exact hb (((affinePath a b).extend_of_one_le (not_lt.1 h)).symm.trans ht)
  have h := (affinePath_extend (a := a) (b := b) ⟨h0.le, h1.le⟩).symm.trans ht
  have hab : b - a ≠ 0 := fun h' => ha (by simpa [h'] using h)
  exact ⟨⟨h0, h1⟩, hab, by field_simp; linarith⟩

theorem point_mem_birth {l x : ℝ} : birth.point x ∈ birth.point '' birth.moduli l ↔ x ^ 2 = l :=
  birth.point_injective.mem_set_image

theorem finite_moduli_birth (l : ℝ) : (birth.point '' birth.moduli l).Finite := by
  refine (((finite_singleton (-√l)).insert √l).image birth.point).subset ?_
  rintro _ ⟨(x : ℝ), rfl, rfl⟩
  refine mem_image_of_mem _ ?_
  rw [Real.sqrt_sq_eq_abs]
  rcases abs_choice (x : ℝ) with h | h
  · exact Or.inl h.symm
  · exact Or.inr (neg_eq_iff_eq_neg.1 h.symm)

/-- Where the parameter is positive, the discs with positions of one sign are a section. -/
theorem section_birth {e : ℝ} (he : e = 1 ∨ e = -1) {l : ℝ} (hl : 0 < l) :
    birth.point '' {x : ℝ | 0 < e * x} ∩ birth.point '' birth.moduli l =
      {birth.point (e * √l : ℝ)} := by
  have he2 : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨(x : ℝ), hx, rfl⟩, h⟩
    have h2 : √l = e * x := by
      rw [← point_mem_birth.1 h, ← Real.sqrt_sq (le_of_lt hx)]
      congr 1
      linear_combination -(x ^ 2) * he2
    rw [h2, ← mul_assoc, he2, one_mul]
    rfl
  · rintro _ rfl
    refine ⟨⟨_, ?_, rfl⟩, point_mem_birth.2 ?_⟩
    · show 0 < e * (e * √l)
      rw [← mul_assoc, he2, one_mul]
      exact Real.sqrt_pos.2 hl
    · rw [mul_pow, Real.sq_sqrt hl.le]
      linear_combination l * he2

theorem pos_or_neg {P : Type} [TopologicalSpace P] [PreconnectedSpace P] {γ : P → ℝ}
    (hγ : Continuous γ) (h : ∀ t, γ t ≠ 0) : (∀ t, 0 < γ t) ∨ ∀ t, γ t < 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨t, ht⟩, ⟨t', ht'⟩⟩ := hcon
  obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hγ ⟨t, ht⟩ ⟨t', ht'⟩
  exact h s hs

theorem isCoveringMap_birth {g : unitInterval → ℝ} (hg : Continuous g) (h : ∀ t, g t ≠ 0) :
    IsCoveringMap fun q :
      {q : unitInterval × birth.Point | q.2 ∈ birth.point '' birth.moduli (g q.1)} => q.1.1 := by
  have hpt := birth.isOpenEmbedding_point
  rcases pos_or_neg hg h with hpos | hneg
  · refine isCoveringMap_of_sections (m := fun t => birth.point '' birth.moduli (g t)) (ι := Bool)
      (a := fun i t => birth.point (if i then √(g t) else -√(g t) : ℝ)) (fun i => ?_) ?_ ?_
    · cases i
      · exact hpt.continuous.comp hg.sqrt.neg
      · exact hpt.continuous.comp hg.sqrt
    · intro i j t hij
      have h' : (if i then √(g t) else -√(g t) : ℝ) = if j then √(g t) else -√(g t) :=
        birth.point_injective hij
      have h0 := Real.sqrt_pos.2 (hpos t)
      cases i <;> cases j <;> simp at h' ⊢ <;> linarith
    · intro t
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨(x : ℝ), hx, rfl⟩
        have h' : √(g t) = |x| := by rw [← show x ^ 2 = g t from hx, Real.sqrt_sq_eq_abs]
        rcases abs_choice x with h | h
        · exact ⟨true, congrArg birth.point (h'.trans h)⟩
        · exact ⟨false, congrArg birth.point (by rw [h', h]; exact neg_neg x)⟩
      · rintro _ ⟨i, rfl⟩
        refine point_mem_birth.2 ?_
        cases i <;> simp [Real.sq_sqrt (hpos t).le]
  · refine isCoveringMap_of_sections (m := fun t => birth.point '' birth.moduli (g t)) (ι := Empty)
      (a := fun i _ => i.elim) (fun i => i.elim) (fun i => i.elim) fun t => ?_
    rw [range_eq_empty]
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨(x : ℝ), hx, rfl⟩
    exact (sq_nonneg x).not_gt ((show x ^ 2 = g t from hx) ▸ hneg t)

theorem isLocallyConstant_birth {T : Type} [TopologicalSpace T] {g : T → ℝ} (h : ∀ t, g t ≠ 0) :
    IsLocallyConstant fun q : {q : T × birth.Point | q.2 ∈ birth.point '' birth.moduli (g q.1)} =>
      birth.weight sign (g q.1.1) q.1.2 := by
  have hpt := birth.isOpenEmbedding_point
  refine (IsLocallyConstant.iff_eventually_eq _).2 ?_
  rintro ⟨⟨t, c⟩, hc⟩
  obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, x ^ 2 = g t ∧ birth.point x = c := hc
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact h t (by simpa using hx.symm)
  obtain ⟨O, hO, hxO, hsign⟩ : ∃ O : Set ℝ, IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O, sign 0 y = sign 0 x := by
    rcases hx0.lt_or_gt with h | h
    · exact ⟨Iio 0, isOpen_Iio, h, fun y hy => by
        simp [sign, not_lt.2 (mem_Iio.1 hy).le, not_lt.2 h.le]⟩
    · exact ⟨Ioi 0, isOpen_Ioi, h, fun y hy => by simp [sign, mem_Ioi.1 hy, h]⟩
  filter_upwards [((hpt.isOpenMap O hO).preimage
    (continuous_snd.comp continuous_subtype_val)).mem_nhds (mem_image_of_mem _ hxO)]
  rintro ⟨⟨t', c⟩, hc⟩ hy
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ O, birth.point y = c := hy
  exact (birth.weight_point sign _ y).trans ((hsign y hy).trans (birth.weight_point sign _ x).symm)

/-- A path from a negative number to a positive one has a last zero. -/
theorem exists_last_zero {g : ℝ → ℝ} (hg : Continuous g) (h0 : g 0 < 0) (h1 : 0 < g 1) :
    ∃ t₀ ∈ Ioo (0 : ℝ) 1, g t₀ = 0 ∧ ∀ t ∈ Ioc t₀ 1, 0 < g t := by
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | g t ≤ 0}
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_le hg continuous_const)
  obtain ⟨ht, hle⟩ : sSup S ∈ S := hS.sSup_mem ⟨0, ⟨left_mem_Icc.2 zero_le_one, h0.le⟩⟩
  have hlast : ∀ t ∈ Ioc (sSup S) 1, 0 < g t := fun t ht' => by
    by_contra h
    exact ht'.1.not_ge (le_csSup hS.bddAbove ⟨⟨ht.1.trans ht'.1.le, ht'.2⟩, not_lt.1 h⟩)
  have hne1 : sSup S ≠ 1 := fun h => by
    rw [h] at hle
    exact h1.not_ge hle
  have hlt : sSup S < 1 := lt_of_le_of_ne ht.2 hne1
  have hge : 0 ≤ g (sSup S) := by
    refine ge_of_tendsto (hg.continuousWithinAt (s := Ioi (sSup S))) ?_
    filter_upwards [Ioc_mem_nhdsGT hlt] with t ht using (hlast t ht).le
  have h : g (sSup S) = 0 := le_antisymm hle hge
  exact ⟨sSup S, ⟨lt_of_le_of_ne ht.1 fun h' => h0.ne (h' ▸ h), hlt⟩, h, hlast⟩

/-- Just after a birth at the position `c` there are two discs near the one being born. -/
theorem exists_pair_mem {Y : Type*} [TopologicalSpace Y] {p : ℝ → Y} (hp : Continuous p) {g : ℝ → ℝ}
    (hg : Continuous g) {t₀ : ℝ} (h0 : g t₀ = 0) (h : ∀ᶠ t in 𝓝[>] t₀, 0 < g t) {c : ℝ}
    {O : Set (ℝ × Y)} (hO : O ∈ 𝓝 (t₀, p c)) :
    ∃ t, 0 < g t ∧ (t, p (c + √(g t))) ∈ O ∧ (t, p (c + -√(g t))) ∈ O := by
  have hc : ∀ f : ℝ → ℝ, Continuous f → f t₀ = 0 → ∀ᶠ t in 𝓝[>] t₀, (t, p (c + f t)) ∈ O :=
    fun f hf hf0 => by
      have : ContinuousAt (fun t => (t, p (c + f t))) t₀ :=
        (continuous_id.prodMk (hp.comp (continuous_const.add hf))).continuousAt
      refine nhdsWithin_le_nhds (this.preimage_mem_nhds ?_)
      rwa [hf0, add_zero]
  exact (h.and ((hc _ hg.sqrt (by simp [h0])).and (hc _ hg.sqrt.neg (by simp [h0])))).exists

end SkeinsOnBranes.Cylinder
