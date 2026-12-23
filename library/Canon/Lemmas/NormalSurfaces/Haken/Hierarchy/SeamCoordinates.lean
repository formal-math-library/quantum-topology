/-
Coordinates of a seam around a subcomplex of a simplex.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Trace.Position

/-!
# The seam around a subcomplex

For a family of sets of labels, read as a subcomplex, the height of a weight is the largest of the
smallest weights on the sets outside the family.  Cut at this height, a weight splits into a part
on the subcomplex and a part away from it; the share of the second is the level.  Between the
levels zero and one the two shares can be rescaled, which makes this region a product face by
face.

## Main definitions and results

* `NormalSurfaces.Haken.seamHeight`, `NormalSurfaces.Haken.seamLevel`.
* `NormalSurfaces.Haken.seamMove`: rescales the two parts.
* `NormalSurfaces.Haken.seamSlide`: moves to a given level.
* `NormalSurfaces.Haken.seamShrink`: shrinks the level, down to the subcomplex.
* `NormalSurfaces.Haken.eventually_seamLevel_mul_neg`: the level changes across a half on edges.
* `NormalSurfaces.Haken.exists_nhds_joinedIn_seamLevel`: the two sides of a half on faces.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Topology

namespace NormalSurfaces.Haken

noncomputable section

open scoped Classical

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {B : Set (Finset ι)} {z : ι → ℝ} {α β : ℝ}

/-- The largest of the smallest weights on the sets of labels outside the family. -/
def seamHeight (B : Set (Finset ι)) (z : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun τ : Finset ι =>
    if h : τ.Nonempty ∧ τ ∉ B then τ.inf' h.1 z else 0

/-- The share of a weight up to the height. -/
def seamLevel (B : Set (Finset ι)) (z : ι → ℝ) : ℝ := ∑ v, min (z v) (seamHeight B z)

/-- The two parts of a weight, rescaled. -/
def seamMove (B : Set (Finset ι)) (α β : ℝ) (z : ι → ℝ) : ι → ℝ := fun v =>
  α * min (z v) (seamHeight B z) + β * (z v - min (z v) (seamHeight B z))

/-- The weight moved to the level `s`. -/
def seamSlide (B : Set (Finset ι)) (s : ℝ) (z : ι → ℝ) : ι → ℝ :=
  seamMove B (s / seamLevel B z) ((1 - s) / (1 - seamLevel B z)) z

/-- The weight with its level shrunk by the factor `t`. -/
def seamShrink (B : Set (Finset ι)) (t : ℝ) (z : ι → ℝ) : ι → ℝ :=
  seamMove B t ((1 - t * seamLevel B z) / (1 - seamLevel B z)) z

/-- The height is not negative. -/
theorem seamHeight_nonneg (B : Set (Finset ι)) (z : ι → ℝ) : 0 ≤ seamHeight B z :=
  Finset.le_sup'_of_le _ (Finset.mem_univ ∅) (by simp)

/-- The height is continuous. -/
theorem continuous_seamHeight (B : Set (Finset ι)) : Continuous (seamHeight B) := by
  refine Continuous.finset_sup'_apply Finset.univ_nonempty fun τ _ => ?_
  split_ifs with h
  · exact Continuous.finset_inf'_apply h.1 fun v _ => continuous_apply v
  · exact continuous_const

/-- The level is continuous. -/
theorem continuous_seamLevel (B : Set (Finset ι)) : Continuous (seamLevel B) :=
  continuous_finsetSum _ fun v _ => (continuous_apply v).min (continuous_seamHeight B)

/-- Rescaling is continuous in all three arguments. -/
theorem continuous_seamMove (B : Set (Finset ι)) :
    Continuous fun p : ℝ × ℝ × (ι → ℝ) => seamMove B p.1 p.2.1 p.2.2 := by
  have := continuous_seamHeight B
  unfold seamMove
  fun_prop

/-- Sliding is continuous between the levels zero and one. -/
theorem continuousOn_seamSlide (B : Set (Finset ι)) :
    ContinuousOn (fun p : ℝ × (ι → ℝ) => seamSlide B p.1 p.2)
      {p | seamLevel B p.2 ∈ Ioo (0 : ℝ) 1} := by
  have hφ := continuous_seamLevel B
  have h : ContinuousOn (fun p : ℝ × (ι → ℝ) =>
      (p.1 / seamLevel B p.2, (1 - p.1) / (1 - seamLevel B p.2), p.2))
      {p | seamLevel B p.2 ∈ Ioo (0 : ℝ) 1} :=
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => hp.1.ne').prodMk
      ((ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => (sub_pos.2 hp.2).ne').prodMk
        (by fun_prop))
  exact (continuous_seamMove B).comp_continuousOn h

/-- The height commutes with monotone maps that fix zero. -/
theorem seamHeight_comp {g : ℝ → ℝ} (hg : Monotone g) (hg0 : g 0 = 0) (z : ι → ℝ) :
    seamHeight B (g ∘ z) = g (seamHeight B z) := by
  rw [seamHeight, seamHeight, Finset.apply_sup'_eq_sup'_comp _ g fun a b => hg.map_sup a b]
  refine Finset.sup'_congr _ rfl fun τ _ => ?_
  simp only [comp_apply]
  split_ifs with h
  · exact (Finset.apply_inf'_eq_inf'_comp _ g fun a b => hg.map_inf a b).symm
  · exact hg0.symm

/-- Read through an injective map of labels, the height is that of the family pulled back. -/
theorem seamHeight_of_injective {B : Set (Finset κ)} (V : ι ↪ κ) {w : κ → ℝ}
    (hz : ∀ b, w (V b) = z b) (h0 : ∀ v, v ∉ range V → w v = 0) :
    seamHeight B w = seamHeight {σ : Finset ι | σ.map V ∈ B} z := by
  refine le_antisymm (Finset.sup'_le _ _ fun τ _ => ?_) (Finset.sup'_le _ _ fun σ _ => ?_)
  · split_ifs with h
    · by_cases hτ : ∀ v ∈ τ, v ∈ range V
      · obtain ⟨σ, rfl⟩ : ∃ σ : Finset ι, σ.map V = τ := by
          refine ⟨Finset.univ.filter fun b => V b ∈ τ, Finset.ext fun v => ?_⟩
          rw [Finset.mem_map]
          refine ⟨fun ⟨b, hb, e⟩ => e ▸ (Finset.mem_filter.1 hb).2, fun hv => ?_⟩
          obtain ⟨b, rfl⟩ := hτ v hv
          exact ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩, rfl⟩
        refine Finset.le_sup'_of_le _ (Finset.mem_univ σ) ?_
        rw [dif_pos ⟨Finset.map_nonempty.1 h.1, h.2⟩, Finset.inf'_map]
        exact (Finset.inf'_congr _ rfl fun b _ => hz b).le
      · push Not at hτ
        obtain ⟨v, hv, hvV⟩ := hτ
        exact (Finset.inf'_le _ hv).trans ((h0 v hvV).le.trans (seamHeight_nonneg _ _))
    · exact seamHeight_nonneg _ _
  · split_ifs with h
    · refine Finset.le_sup'_of_le _ (Finset.mem_univ (σ.map V)) ?_
      rw [dif_pos ⟨Finset.map_nonempty.2 h.1, h.2⟩, Finset.inf'_map]
      exact (Finset.inf'_congr _ rfl fun b _ => (hz b).symm).le
    · exact seamHeight_nonneg _ _

/-- Read through an injective map of labels, the level is that of the family pulled back. -/
theorem seamLevel_of_injective {B : Set (Finset κ)} (V : ι ↪ κ) {w : κ → ℝ}
    (hz : ∀ b, w (V b) = z b) (h0 : ∀ v, v ∉ range V → w v = 0) :
    seamLevel B w = seamLevel {σ : Finset ι | σ.map V ∈ B} z := by
  refine (Fintype.sum_of_injective V V.injective _ _ (fun v hv => ?_) fun b => ?_).symm
  · rw [h0 v hv, min_eq_left (seamHeight_nonneg _ _)]
  · rw [hz, seamHeight_of_injective V hz h0]

/-- The level of a weight that is not negative is not negative. -/
theorem seamLevel_nonneg (hz : ∀ v, 0 ≤ z v) : 0 ≤ seamLevel B z :=
  Finset.sum_nonneg fun v _ => le_min (hz v) (seamHeight_nonneg _ _)

/-- **The level vanishes exactly on the subcomplex.** -/
theorem seamLevel_eq_zero_iff (hB : ∀ σ ∈ B, ∀ τ ⊆ σ, τ.Nonempty → τ ∈ B)
    (hz : z ∈ stdSimplex ℝ ι) :
    seamLevel B z = 0 ↔ Finset.univ.filter (0 < z ·) ∈ B := by
  have hpos : (Finset.univ.filter (0 < z ·)).Nonempty := by
    obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hz.2.trans_ne one_ne_zero)
    exact ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, (hz.1 v).lt_of_ne' hv⟩⟩
  constructor
  · refine fun h => by_contra fun hn => ?_
    have hθ : 0 < seamHeight B z := by
      refine lt_of_lt_of_le ?_ (Finset.le_sup' _ (Finset.mem_univ (Finset.univ.filter (0 < z ·))))
      rw [dif_pos ⟨hpos, hn⟩]
      exact (Finset.lt_inf'_iff _).2 fun v hv => (Finset.mem_filter.1 hv).2
    obtain ⟨v, hv⟩ := hpos
    have h' := (Finset.sum_eq_zero_iff_of_nonneg fun v _ =>
      le_min (hz.1 v) (seamHeight_nonneg B z)).1 h v (Finset.mem_univ v)
    exact (lt_min (Finset.mem_filter.1 hv).2 hθ).ne' h'
  · intro h
    have hθ : seamHeight B z = 0 := by
      refine le_antisymm (Finset.sup'_le _ _ fun τ _ => ?_) (seamHeight_nonneg B z)
      split_ifs with hτ
      · obtain ⟨v, hv, hv0⟩ := Finset.not_subset.1 fun hs => hτ.2 (hB _ h τ hs hτ.1)
        exact (Finset.inf'_le _ hv).trans (not_lt.1 fun hlt => hv0 (Finset.mem_filter.2
          ⟨Finset.mem_univ v, hlt⟩))
      · exact le_rfl
    rw [seamLevel, hθ]
    exact Finset.sum_eq_zero fun v _ => min_eq_right (hz.1 v)

/-- A vertex has level zero or one. -/
theorem seamLevel_single [DecidableEq ι] (a : ι) :
    seamLevel B (Pi.single a 1) = 0 ∨ seamLevel B (Pi.single a 1) = 1 := by
  set θ := seamHeight B (Pi.single a (1 : ℝ))
  have hval : θ = 0 ∨ θ = 1 := by
    obtain ⟨τ, -, hτ⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Finset ι))
      fun τ => if h : τ.Nonempty ∧ τ ∉ B then τ.inf' h.1 (Pi.single a (1 : ℝ)) else 0
    rw [show θ = _ from hτ]
    split_ifs with h
    · obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_inf' h.1 (Pi.single a (1 : ℝ))
      rw [hv, Pi.single_apply]
      split_ifs <;> simp
    · exact Or.inl rfl
  have hsum : seamLevel B (Pi.single a 1) = min 1 θ := by
    rw [seamLevel, Finset.sum_eq_single a (fun v _ hv => ?_) fun h => absurd (Finset.mem_univ a) h,
      Pi.single_eq_same]
    rw [Pi.single_eq_of_ne hv]
    exact min_eq_left (seamHeight_nonneg _ _)
  rw [hsum]
  rcases hval with h | h <;> simp [h]

/-- A rescaled weight has no new labels. -/
theorem seamMove_apply_eq_zero {v : ι} (hv : z v = 0) : seamMove B α β z v = 0 := by
  simp [seamMove, hv, min_eq_left (seamHeight_nonneg B z)]

/-- Rescaling by one changes nothing. -/
theorem seamMove_one (z : ι → ℝ) : seamMove B 1 1 z = z := funext fun v => by simp [seamMove]

/-- Rescaling the part up to the height changes nothing at level zero. -/
theorem seamMove_of_level_eq_zero (hz : ∀ v, 0 ≤ z v) (h : seamLevel B z = 0) :
    seamMove B α 1 z = z :=
  funext fun v => by
    have h' := (Finset.sum_eq_zero_iff_of_nonneg fun v _ =>
      le_min (hz v) (seamHeight_nonneg B z)).1 h v (Finset.mem_univ v)
    simp [seamMove, h']

/-- The height of a rescaled weight. -/
theorem seamHeight_seamMove (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    seamHeight B (seamMove B α β z) = α * seamHeight B z := by
  set θ := seamHeight B z
  have hθ : 0 ≤ θ := seamHeight_nonneg B z
  have hmono : Monotone fun a : ℝ => α * min a θ + β * (a - min a θ) := fun a b hab => by
    refine add_le_add (mul_le_mul_of_nonneg_left (min_le_min_right θ hab) hα)
      (mul_le_mul_of_nonneg_left ?_ hβ)
    rcases min_choice a θ with h | h <;> rcases min_choice b θ with h' | h' <;> rw [h, h'] <;>
      linarith [min_le_left a θ, min_le_right a θ, min_le_left b θ, min_le_right b θ]
  show seamHeight B ((fun a => α * min a θ + β * (a - min a θ)) ∘ z) = _
  rw [seamHeight_comp hmono (by simp [min_eq_left hθ])]
  show α * min θ θ + β * (θ - min θ θ) = _
  simp

/-- The part of a rescaled weight up to its height. -/
theorem min_seamMove (hα : 0 ≤ α) (hβ : 0 ≤ β) (v : ι) :
    min (seamMove B α β z v) (seamHeight B (seamMove B α β z)) =
      α * min (z v) (seamHeight B z) := by
  rw [seamHeight_seamMove hα hβ, seamMove]
  rcases le_total (z v) (seamHeight B z) with h | h
  · simp [min_eq_left h, mul_le_mul_of_nonneg_left h hα]
  · rw [min_eq_right h]
    exact min_eq_right (le_add_of_nonneg_right (mul_nonneg hβ (sub_nonneg.2 h)))

/-- The level of a rescaled weight. -/
theorem seamLevel_seamMove (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    seamLevel B (seamMove B α β z) = α * seamLevel B z := by
  rw [seamLevel, seamLevel, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => min_seamMove hα hβ v

/-- Rescalings compose. -/
theorem seamMove_seamMove {α' β' : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    seamMove B α' β' (seamMove B α β z) = seamMove B (α' * α) (β' * β) z := by
  funext v
  rw [seamMove, min_seamMove hα hβ]
  simp only [seamMove]
  ring

/-- A rescaling that keeps the total stays in the simplex. -/
theorem seamMove_mem (hz : z ∈ stdSimplex ℝ ι) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h : α * seamLevel B z + β * (1 - seamLevel B z) = 1) :
    seamMove B α β z ∈ stdSimplex ℝ ι := by
  refine ⟨fun v => add_nonneg (mul_nonneg hα (le_min (hz.1 v) (seamHeight_nonneg _ _)))
    (mul_nonneg hβ (sub_nonneg.2 (min_le_left _ _))), ?_⟩
  simp only [seamMove, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hz.2]
  exact h

/-- Sliding lands in the simplex. -/
theorem seamSlide_mem (hz : z ∈ stdSimplex ℝ ι) (h : seamLevel B z ∈ Ioo (0 : ℝ) 1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : seamSlide B s z ∈ stdSimplex ℝ ι :=
  seamMove_mem hz (div_nonneg hs.1 h.1.le) (div_nonneg (sub_nonneg.2 hs.2) (sub_pos.2 h.2).le)
    (by rw [div_mul_cancel₀ _ h.1.ne', div_mul_cancel₀ _ (sub_pos.2 h.2).ne', add_sub_cancel])

/-- Sliding reaches its level. -/
theorem seamLevel_seamSlide (h : seamLevel B z ∈ Ioo (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    seamLevel B (seamSlide B s z) = s := by
  rw [seamSlide, seamLevel_seamMove (div_nonneg hs.1 h.1.le)
    (div_nonneg (sub_nonneg.2 hs.2) (sub_pos.2 h.2).le), div_mul_cancel₀ _ h.1.ne']

/-- Sliding to the own level changes nothing. -/
theorem seamSlide_self (h : seamLevel B z ∈ Ioo (0 : ℝ) 1) :
    seamSlide B (seamLevel B z) z = z := by
  rw [seamSlide, div_self h.1.ne', div_self (sub_pos.2 h.2).ne', seamMove_one]

/-- Shrinking is continuous below the level one. -/
theorem continuousOn_seamShrink (B : Set (Finset ι)) :
    ContinuousOn (fun p : ℝ × (ι → ℝ) => seamShrink B p.1 p.2) {p | seamLevel B p.2 < 1} := by
  have hφ := continuous_seamLevel B
  have h : ContinuousOn (fun p : ℝ × (ι → ℝ) =>
      (p.1, (1 - p.1 * seamLevel B p.2) / (1 - seamLevel B p.2), p.2))
      {p | seamLevel B p.2 < 1} :=
    ContinuousOn.prodMk (by fun_prop)
      ((ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp =>
        (sub_pos.2 (show seamLevel B p.2 < 1 from hp)).ne').prodMk (by fun_prop))
  exact (continuous_seamMove B).comp_continuousOn h

/-- A shrunk point is in the simplex and has the shrunk level. -/
theorem seamShrink_mem (hz : z ∈ stdSimplex ℝ ι) (h : seamLevel B z < 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    seamShrink B t z ∈ stdSimplex ℝ ι ∧ seamLevel B (seamShrink B t z) = t * seamLevel B z := by
  have hβ : 0 ≤ (1 - t * seamLevel B z) / (1 - seamLevel B z) :=
    div_nonneg (sub_nonneg.2 ((mul_le_of_le_one_left (seamLevel_nonneg hz.1) ht.2).trans h.le))
      (sub_pos.2 h).le
  exact ⟨seamMove_mem hz ht.1 hβ (by rw [div_mul_cancel₀ _ (sub_pos.2 h).ne', add_sub_cancel]),
    seamLevel_seamMove ht.1 hβ⟩

/-- Shrinking by the factor one changes nothing. -/
theorem seamShrink_one (h : seamLevel B z < 1) : seamShrink B 1 z = z := by
  rw [seamShrink, one_mul, div_self (sub_pos.2 h).ne', seamMove_one]

/-- On the subcomplex shrinking changes nothing. -/
theorem seamShrink_of_level_eq_zero (hz : ∀ v, 0 ≤ z v) (h : seamLevel B z = 0) (t : ℝ) :
    seamShrink B t z = z := by
  rw [seamShrink, h, mul_zero, sub_zero, div_one, seamMove_of_level_eq_zero hz h]

/-- Shrinking to the subcomplex forgets a slide. -/
theorem seamShrink_seamSlide (h : seamLevel B z ∈ Ioo (0 : ℝ) 1) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) : seamShrink B 0 (seamSlide B s z) = seamShrink B 0 z := by
  rw [seamShrink, seamLevel_seamSlide h (Ioo_subset_Icc_self hs), seamSlide,
    seamMove_seamMove (div_nonneg hs.1.le h.1.le)
      (div_nonneg (sub_pos.2 hs.2).le (sub_pos.2 h.2).le), seamShrink]
  have h1 := (sub_pos.2 hs.2).ne'
  congr 1 <;> field_simp <;> ring

/-- Near a weight at level a half on an edge the level lies above on one side and below on the
other. -/
theorem eventually_seamLevel_mul_neg {B : Set (Finset (Fin 4))} {x y : Fin 4} (hxy : x ≠ y)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (h : seamLevel B (edgeParam x y s : Fin 4 → ℝ) = 1 / 2) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), (seamLevel B (edgeParam x y (s - u) : Fin 4 → ℝ) - 1 / 2) *
      (seamLevel B (edgeParam x y (s + u) : Fin 4 → ℝ) - 1 / 2) < 0 := by
  set z : Fin 4 → ℝ := ⇑(edgeParam x y s)
  have hz : z ∈ stdSimplex ℝ (Fin 4) := (edgeParam x y s).2
  have hI : seamLevel B z ∈ Ioo (0 : ℝ) 1 := by rw [h]; norm_num
  have hsub : Icc (1 / 4 : ℝ) (3 / 4) ⊆ Icc 0 1 := Icc_subset_Icc (by norm_num) (by norm_num)
  set pos : ℝ → ℝ := fun t => seamSlide B t z y with hpos
  have hcoord : ∀ r ∈ Icc (0 : ℝ) 1, ∀ v : Fin 4, (edgeParam x y r : Fin 4 → ℝ) v =
      (1 - r) * (if v = x then (1 : ℝ) else 0) + r * (if v = y then (1 : ℝ) else 0) := by
    intro r hr v
    change ((1 - (projIcc 0 1 zero_le_one r : ℝ)) • (Pi.single x 1 : Fin 4 → ℝ) +
      (projIcc 0 1 zero_le_one r : ℝ) • (Pi.single y 1 : Fin 4 → ℝ)) v = _
    simp [projIcc_of_mem zero_le_one hr, Pi.single_apply]
  have hzval : z y = s := by
    simp [z, hcoord s (Ioo_subset_Icc_self hs), hxy.symm]
  have hw : ∀ t ∈ Icc (1 / 4 : ℝ) (3 / 4),
      (edgeParam x y (pos t) : Fin 4 → ℝ) = seamSlide B t z ∧ pos t ∈ Icc (0 : ℝ) 1 := by
    intro t ht
    have hm := seamSlide_mem hz hI (hsub ht)
    have h0 : ∀ v, v ≠ x → v ≠ y → seamSlide B t z v = 0 := fun v hvx hvy =>
      seamMove_apply_eq_zero (by simp [z, hcoord s (Ioo_subset_Icc_self hs), hvx, hvy])
    have hp : pos t ∈ Icc (0 : ℝ) 1 := mem_Icc_of_mem_stdSimplex hm y
    have htot : seamSlide B t z x + pos t = 1 := by
      rw [← hm.2, ← Finset.sum_pair (f := seamSlide B t z) hxy]
      refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
      rw [Finset.mem_insert, Finset.mem_singleton] at hv
      exact h0 v (fun e => hv (Or.inl e)) fun e => hv (Or.inr e)
    refine ⟨funext fun v => ?_, hp⟩
    rw [hcoord _ hp]
    rcases eq_or_ne v x with rfl | hvx
    · simp [hxy, eq_sub_of_add_eq htot]
    · rcases eq_or_ne v y with rfl | hvy
      · simp [hvx, hpos]
      · simp [hvx, hvy, h0 v hvx hvy]
  have hlevel : ∀ t ∈ Icc (1 / 4 : ℝ) (3 / 4),
      seamLevel B (edgeParam x y (pos t) : Fin 4 → ℝ) = t := fun t ht => by
    rw [(hw t ht).1, seamLevel_seamSlide hI (hsub ht)]
  have hcont : ContinuousOn pos (Icc (1 / 4) (3 / 4)) :=
    (continuous_apply y).comp_continuousOn ((continuousOn_seamSlide B).comp
      (continuousOn_id.prodMk continuousOn_const) fun _ _ => hI)
  have hinj : InjOn pos (Icc (1 / 4) (3 / 4)) := fun a ha b hb e => by
    rw [← hlevel a ha, ← hlevel b hb, e]
  have hmid : pos (1 / 2) = s := by
    show seamSlide B (1 / 2) z y = s
    rw [← h, seamSlide_self hI, hzval]
  have hhi : ∀ r ∈ pos '' Ioo (1 / 2) (3 / 4),
      0 < seamLevel B (edgeParam x y r : Fin 4 → ℝ) - 1 / 2 := by
    rintro _ ⟨t, ht, rfl⟩
    rw [hlevel t ⟨by linarith [ht.1], ht.2.le⟩]
    linarith [ht.1]
  have hlo : ∀ r ∈ pos '' Ioo (1 / 4) (1 / 2),
      seamLevel B (edgeParam x y r : Fin 4 → ℝ) - 1 / 2 < 0 := by
    rintro _ ⟨t, ht, rfl⟩
    rw [hlevel t ⟨ht.1.le, by linarith [ht.2]⟩]
    linarith [ht.2]
  have hc1 : ContinuousOn pos (Icc (1 / 4) (1 / 2)) :=
    hcont.mono (Icc_subset_Icc_right (by norm_num))
  have hc2 : ContinuousOn pos (Icc (1 / 2) (3 / 4)) :=
    hcont.mono (Icc_subset_Icc_left (by norm_num))
  have hnear : ∀ δ : ℝ, 0 < δ → ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Ioo (0 : ℝ) δ := fun δ hδ =>
    Ioo_mem_nhdsGT hδ
  rcases hcont.strictMonoOn_of_injOn_Icc' (by norm_num) hinj with hm | hm
  · have ha : pos (1 / 4) < s := hmid ▸ hm (by norm_num) (by norm_num) (by norm_num)
    have hb : s < pos (3 / 4) := hmid ▸ hm (by norm_num) (by norm_num) (by norm_num)
    filter_upwards [hnear _ (lt_min (sub_pos.2 ha) (sub_pos.2 hb))] with u hu
    have hu1 := hu.2.trans_le (min_le_left _ _)
    have hu2 := hu.2.trans_le (min_le_right _ _)
    refine mul_neg_of_neg_of_pos (hlo _ ?_) (hhi _ ?_)
    · exact intermediate_value_Ioo (by norm_num) hc1 ⟨by linarith, by linarith [hu.1, hmid]⟩
    · exact intermediate_value_Ioo (by norm_num) hc2 ⟨by linarith [hu.1, hmid], by linarith⟩
  · have ha : s < pos (1 / 4) := hmid ▸ hm (by norm_num) (by norm_num) (by norm_num)
    have hb : pos (3 / 4) < s := hmid ▸ hm (by norm_num) (by norm_num) (by norm_num)
    filter_upwards [hnear _ (lt_min (sub_pos.2 ha) (sub_pos.2 hb))] with u hu
    have hu1 := hu.2.trans_le (min_le_left _ _)
    have hu2 := hu.2.trans_le (min_le_right _ _)
    refine mul_neg_of_pos_of_neg (hhi _ ?_) (hlo _ ?_)
    · exact intermediate_value_Ioo' (by norm_num) hc2 ⟨by linarith, by linarith [hu.1, hmid]⟩
    · exact intermediate_value_Ioo' (by norm_num) hc1 ⟨by linarith [hu.1, hmid], by linarith⟩

/-- Between the levels zero and one the points of a face at levels in an interval are joined. -/
theorem joinedIn_seamLevel {j : ι} {p q : ι → ℝ} {L : Set ℝ} (hL : Convex ℝ L)
    (hL' : L ⊆ Icc 0 1) (hp : p ∈ stdSimplex ℝ ι) (hq : q ∈ stdSimplex ℝ ι) (hpj : p j = 0)
    (hqj : q j = 0) (hpq : ∀ w ∈ segment ℝ p q, seamLevel B w ∈ Ioo (0 : ℝ) 1)
    (hpL : seamLevel B p ∈ L) (hqL : seamLevel B q ∈ L) :
    JoinedIn {w | w ∈ stdSimplex ℝ ι ∧ w j = 0 ∧ seamLevel B w ∈ L} p q := by
  set a := seamLevel B p
  have hp' := hpq p (left_mem_segment ℝ p q)
  have hq' := hpq q (right_mem_segment ℝ p q)
  have hline : ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap p q t ∈ segment ℝ p q := fun t ht => by
    rw [segment_eq_image_lineMap]
    exact mem_image_of_mem _ ht
  have hlev : ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap a (seamLevel B q) t ∈ L := fun t ht =>
    hL.segment_subset hpL hqL (by rw [segment_eq_image_lineMap]; exact mem_image_of_mem _ ht)
  have hmem : ∀ w ∈ segment ℝ p q, w ∈ stdSimplex ℝ ι ∧ w j = 0 := fun w hw => by
    refine ⟨(convex_stdSimplex ℝ ι).segment_subset hp hq hw, ?_⟩
    obtain ⟨a, b, -, -, -, rfl⟩ := hw
    simp [hpj, hqj]
  refine JoinedIn.trans (y := seamSlide B a q) ?_ ?_
  · refine JoinedIn.ofLine (f := fun t : ℝ => seamSlide B a (AffineMap.lineMap p q t)) ?_
      (by simp [a, seamSlide_self hp']) (by simp) (image_subset_iff.2 fun t ht => ?_)
    · exact (continuousOn_seamSlide B).comp
        (continuousOn_const.prodMk AffineMap.lineMap_continuous.continuousOn)
        fun t ht => hpq _ (hline t ht)
    · have hw := hmem _ (hline t ht)
      have hI := hpq _ (hline t ht)
      exact ⟨seamSlide_mem hw.1 hI (hL' hpL), seamMove_apply_eq_zero hw.2,
        (seamLevel_seamSlide hI (hL' hpL)).symm ▸ hpL⟩
  · refine JoinedIn.ofLine
      (f := fun t : ℝ => seamSlide B (AffineMap.lineMap a (seamLevel B q) t) q) ?_ (by simp)
      (by simp [seamSlide_self hq']) (image_subset_iff.2 fun t ht => ?_)
    · exact (continuousOn_seamSlide B).comp
        (AffineMap.lineMap_continuous.continuousOn.prodMk continuousOn_const) fun t _ => hq'
    · exact ⟨seamSlide_mem hq hq' (hL' (hlev t ht)), seamMove_apply_eq_zero hqj,
        (seamLevel_seamSlide hq' (hL' (hlev t ht))).symm ▸ hlev t ht⟩

/-- Near a point of a face at level a half the levels above and those below are each joined, and
the point is a limit of both. -/
theorem exists_nhds_joinedIn_seamLevel {j : ι} {z : stdSimplex ℝ ι} (hzj : (z : ι → ℝ) j = 0)
    (h : seamLevel B (z : ι → ℝ) = 1 / 2) :
    ∃ U ∈ 𝓝 z,
      (∀ p ∈ U ∩ {w : stdSimplex ℝ ι | (w : ι → ℝ) j = 0 ∧ seamLevel B w - 1 / 2 ∈ Ioi (0 : ℝ)},
        ∀ q ∈ U ∩ {w : stdSimplex ℝ ι | (w : ι → ℝ) j = 0 ∧ seamLevel B w - 1 / 2 ∈ Ioi (0 : ℝ)},
        JoinedIn {w : stdSimplex ℝ ι | (w : ι → ℝ) j = 0 ∧ seamLevel B w - 1 / 2 ∈ Ioi (0 : ℝ)}
          p q) ∧
      (∀ p ∈ U ∩ {w : stdSimplex ℝ ι | (w : ι → ℝ) j = 0 ∧ seamLevel B w - 1 / 2 ∈ Iio (0 : ℝ)},
        ∀ q ∈ U ∩ {w : stdSimplex ℝ ι | (w : ι → ℝ) j = 0 ∧ seamLevel B w - 1 / 2 ∈ Iio (0 : ℝ)},
        JoinedIn {w : stdSimplex ℝ ι | (w : ι → ℝ) j = 0 ∧ seamLevel B w - 1 / 2 ∈ Iio (0 : ℝ)}
          p q) ∧
      z ∈ closure {w : stdSimplex ℝ ι | (w : ι → ℝ) j = 0 ∧ seamLevel B w - 1 / 2 ∈ Ioi (0 : ℝ)} ∧
      z ∈ closure
        {w : stdSimplex ℝ ι | (w : ι → ℝ) j = 0 ∧ seamLevel B w - 1 / 2 ∈ Iio (0 : ℝ)} := by
  have hI : seamLevel B (z : ι → ℝ) ∈ Ioo (0 : ℝ) 1 := by rw [h]; norm_num
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (isOpen_Ioo.preimage (continuous_seamLevel B)) (z : ι → ℝ) hI
  refine ⟨Subtype.val ⁻¹' Metric.ball (z : ι → ℝ) ε,
    continuous_subtype_val.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε),
    fun p hp q hq => ?_, fun p hp q hq => ?_, ?_, ?_⟩
  · rw [← IsInducing.subtypeVal.joinedIn_image hp.2 hq.2]
    refine (joinedIn_seamLevel (convex_Ioo (1 / 2 : ℝ) 1) (fun t ht => ⟨by linarith [ht.1],
      ht.2.le⟩) p.2 q.2 hp.2.1 hq.2.1
      (fun w hw => hball ((convex_ball _ ε).segment_subset hp.1 hq.1 hw))
      ⟨sub_pos.1 hp.2.2, (hball hp.1).2⟩ ⟨sub_pos.1 hq.2.2, (hball hq.1).2⟩).mono ?_
    exact fun w hw => ⟨⟨w, hw.1⟩, ⟨hw.2.1, sub_pos.2 hw.2.2.1⟩, rfl⟩
  · rw [← IsInducing.subtypeVal.joinedIn_image hp.2 hq.2]
    refine (joinedIn_seamLevel (convex_Ioo (0 : ℝ) (1 / 2)) (fun t ht => ⟨ht.1.le,
      by linarith [ht.2]⟩) p.2 q.2 hp.2.1 hq.2.1
      (fun w hw => hball ((convex_ball _ ε).segment_subset hp.1 hq.1 hw))
      ⟨(hball hp.1).1, sub_neg.1 hp.2.2⟩ ⟨(hball hq.1).1, sub_neg.1 hq.2.2⟩).mono ?_
    exact fun w hw => ⟨⟨w, hw.1⟩, ⟨hw.2.1, sub_neg.2 hw.2.2.2⟩, rfl⟩
  all_goals
    rw [closure_subtype]
    have ht : Tendsto (fun t : ℝ => seamSlide B t (z : ι → ℝ)) (𝓝 (1 / 2)) (𝓝 (z : ι → ℝ)) := by
      have hc : ContinuousAt (fun t : ℝ => seamSlide B t (z : ι → ℝ)) (1 / 2) :=
        (((continuousOn_seamSlide B).comp (continuousOn_id.prodMk continuousOn_const)
          fun _ _ => hI) : ContinuousOn _ univ).continuousAt univ_mem
      have hval : seamSlide B (1 / 2) (z : ι → ℝ) = z := h ▸ seamSlide_self hI
      have := hc.tendsto
      rwa [hval] at this
  · refine mem_closure_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Ioi (1 / 2)))) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (1 / 2 : ℝ) < 1 by norm_num)] with t ht
    have hs : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2.le⟩
    exact ⟨⟨_, seamSlide_mem z.2 hI hs⟩, ⟨seamMove_apply_eq_zero hzj,
      sub_pos.2 ((seamLevel_seamSlide hI hs).symm ▸ ht.1)⟩, rfl⟩
  · refine mem_closure_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Iio (1 / 2)))) ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
    have hs : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, by linarith [ht.2]⟩
    exact ⟨⟨_, seamSlide_mem z.2 hI hs⟩, ⟨seamMove_apply_eq_zero hzj,
      sub_neg.2 ((seamLevel_seamSlide hI hs).symm ▸ ht.2)⟩, rfl⟩

end

end NormalSurfaces.Haken
