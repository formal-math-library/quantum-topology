import Canon.Other.Proofs.Lemmas.Knot.IsotopyExtension
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Polygon.Smoothing

/-!
# The knot type of an embedded polygon

The smoothings of an embedded polygon in space, for every timing of its vertices and every small
width, are knots of one type, the type of the polygon. It is unchanged when the vertices move
through embedded polygons, when a vertex is added inside an edge and when the vertices are
renumbered cyclically.
-/

noncomputable section

open scoped ContDiff
open Set Function

namespace Canon.Polygon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {m : ℕ}

/-- The times `0, 1 / m, 2 / m, …` of the vertices. -/
def uniformTime (m k : ℕ) : ℝ := k / m

/-- Uniform times make a timed polygon of a closed one. -/
theorem isTimed_uniformTime {p : ℕ → E} (hm : 0 < m) (hp : p m = p 0) :
    IsTimed m p (uniformTime m) where
  pos := hm
  closed := hp
  time_zero := by simp [uniformTime]
  time_last := by simp [uniformTime, hm.ne']
  time_lt k _ := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    simp only [uniformTime]
    push_cast
    gcongr
    linarith

/-- Timed polygons that differ in vertices and times are joined by timed polygons. -/
theorem IsTimed.interpolate {p q : ℕ → E} {τ τ' : ℕ → ℝ} (h : IsTimed m p τ)
    (h' : IsTimed m q τ') {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    IsTimed m (fun k => (1 - u) • p k + u • q k) (fun k => (1 - u) * τ k + u * τ' k) where
  pos := h.pos
  closed := by simp only [h.closed, h'.closed]
  time_zero := by simp [h.time_zero, h'.time_zero]
  time_last := by simp [h.time_last, h'.time_last]
  time_lt k hk := by
    rcases h0.lt_or_eq with hu | rfl
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (h.time_lt k hk).le (by linarith))
        (mul_lt_mul_of_pos_left (h'.time_lt k hk) hu)
    · simpa using h.time_lt k hk

/-- For all small widths the smoothing of an embedded polygon is a knot. -/
theorem exists_knot {p : ℕ → E} {τ : ℕ → ℝ} (he : IsEmbedded m p) (hτ : IsTimed m p τ) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∃ K : Knot, K.curve = curve m p τ (smoothedMax δ) := by
  obtain ⟨δ₀, hδ₀, H⟩ := exists_width (U := ℝ) (P := fun _ => p) (T := fun _ => τ)
    isCompact_singleton (singleton_nonempty (0 : ℝ)) (fun _ => continuous_const)
    (fun _ => continuous_const) (fun _ => hτ) fun _ _ => he
  refine ⟨δ₀, hδ₀, fun δ hδ => ?_⟩
  obtain ⟨hgap, hreg, hinj⟩ := H 0 rfl δ hδ
  have hs : ContDiff ℝ ∞ (curve m p τ (smoothedMax δ)) :=
    (contDiff_curve_smoothedMax (U := ℝ) (P := fun _ => p) (T := fun _ => τ) (δ := fun _ => δ)
      (fun _ => contDiff_const) (fun _ => contDiff_const) contDiff_const (fun _ => hτ)
      (fun _ => hδ.1) fun _ => hgap).comp (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id)
  exact ⟨Knot.ofCurve _ hs (curve_periodic _) hreg hinj, rfl⟩

/-- Small smoothings at the two ends of a straight motion through embedded polygons and timings
have one type. -/
theorem type_eq_of_interpolate {p q : ℕ → E} {τ τ' : ℕ → ℝ} (hp : IsTimed m p τ)
    (hq : IsTimed m q τ')
    (he : ∀ u ∈ Icc (0 : ℝ) 1, IsEmbedded m fun k => (1 - u) • p k + u • q k) :
    ∃ δ₀ > 0, ∀ a ∈ Ioo 0 δ₀, ∀ b ∈ Ioo 0 δ₀, ∀ Ka Kb : Knot,
      Ka.curve = curve m p τ (smoothedMax a) → Kb.curve = curve m q τ' (smoothedMax b) →
        Ka.type = Kb.type := by
  let σ := Real.smoothTransition
  let P : ℝ → ℕ → E := fun u k => (1 - σ u) • p k + σ u • q k
  let T : ℝ → ℕ → ℝ := fun u k => (1 - σ u) * τ k + σ u * τ' k
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hP : ∀ k, ContDiff ℝ ∞ fun u => P u k := fun k =>
    ((contDiff_const.sub hσ).smul contDiff_const).add (hσ.smul contDiff_const)
  have hT : ∀ k, ContDiff ℝ ∞ fun u => T u k := fun k =>
    ((contDiff_const.sub hσ).mul contDiff_const).add (hσ.mul contDiff_const)
  have hmem : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have htimed : ∀ u, IsTimed m (P u) (T u) := fun u => hp.interpolate hq (hmem u).1 (hmem u).2
  obtain ⟨δ₀, hδ₀, H⟩ := exists_width isCompact_Icc (nonempty_Icc.2 zero_le_one)
    (fun k => (hP k).continuous) (fun k => (hT k).continuous) htimed
    fun u _ => he _ (hmem u)
  have Hall : ∀ u δ, δ ∈ Ioo 0 δ₀ → (∀ k < m, 2 * δ < T u (k + 1) - T u k) ∧
      (∀ t, deriv (curve m (P u) (T u) (smoothedMax δ)) t ≠ 0) ∧
      ∀ s t, curve m (P u) (T u) (smoothedMax δ) s = curve m (P u) (T u) (smoothedMax δ) t →
        (s : UnitAddCircle) = t := fun u δ hδ => by
    have e : σ u = σ (projIcc (0 : ℝ) 1 zero_le_one u) := Real.smoothTransition.projIcc.symm
    simp only [P, T, e]
    exact H _ (projIcc (0 : ℝ) 1 zero_le_one u).2 δ hδ
  refine ⟨δ₀, hδ₀, fun a ha b hb Ka Kb hKa hKb => ?_⟩
  let d : ℝ → ℝ := fun u => (1 - σ u) * a + σ u * b
  have hd : ∀ u, d u ∈ Ioo 0 δ₀ := fun u =>
    convex_Ioo (𝕜 := ℝ) 0 δ₀ ha hb (sub_nonneg.2 (hmem u).2) (hmem u).1 (sub_add_cancel 1 (σ u))
  have hdd : ContDiff ℝ ∞ d :=
    ((contDiff_const.sub hσ).mul contDiff_const).add (hσ.mul contDiff_const)
  have hH : ContDiff ℝ ∞ (uncurry fun u => curve m (P u) (T u) (smoothedMax (d u))) :=
    contDiff_curve_smoothedMax hP hT hdd htimed (fun u => (hd u).1)
      fun u => (Hall u _ (hd u)).1
  refine Knot.type_eq_of_family hH (a := 0) (b := 1) (fun u _ => ?_) ?_ ?_
  · obtain ⟨-, hreg, hinj⟩ := Hall u _ (hd u)
    have hs : ContDiff ℝ ∞ (curve m (P u) (T u) (smoothedMax (d u))) :=
      ContDiff.comp (g := uncurry fun u => curve m (P u) (T u) (smoothedMax (d u)))
        (f := fun t : ℝ => (u, t)) hH (contDiff_prodMk_right u)
    exact ⟨Knot.ofCurve _ hs (curve_periodic _) hreg hinj, rfl⟩
  · rw [hKa]; simp [P, T, d, σ]
  · rw [hKb]; simp [P, T, d, σ]

/-- All small smoothings of an embedded polygon, in every timing, have one type. -/
theorem exists_type {p : ℕ → E} (he : IsEmbedded m p) :
    ∃ κ : KnotType, ∀ τ, IsTimed m p τ → ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ K : Knot,
      K.curve = curve m p τ (smoothedMax δ) → K.type = κ := by
  have he' : ∀ u ∈ Icc (0 : ℝ) 1, IsEmbedded m fun k => (1 - u) • p k + u • p k := fun u _ => by
    simpa [← add_smul] using he
  have h₀ := isTimed_uniformTime (p := p) he.pos he.closed
  obtain ⟨a, ha, hK⟩ := exists_knot he h₀
  obtain ⟨b, hb, hsame⟩ := type_eq_of_interpolate h₀ h₀ he'
  have hc : min a b / 2 ∈ Ioo 0 a ∧ min a b / 2 ∈ Ioo 0 b := by
    have := min_le_left a b
    have := min_le_right a b
    have : 0 < min a b := lt_min ha hb
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  obtain ⟨K₀, hK₀⟩ := hK _ hc.1
  refine ⟨K₀.type, fun τ hτ => ?_⟩
  obtain ⟨c, hc', hmove⟩ := type_eq_of_interpolate h₀ hτ he'
  refine ⟨c, hc', fun δ hδ K hKδ => ?_⟩
  have he2 : min (min a b) c / 2 ∈ Ioo 0 a ∧ min (min a b) c / 2 ∈ Ioo 0 b ∧
      min (min a b) c / 2 ∈ Ioo 0 c := by
    have := min_le_left (min a b) c
    have := min_le_right (min a b) c
    have := min_le_left a b
    have := min_le_right a b
    have : 0 < min (min a b) c := lt_min (lt_min ha hb) hc'
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  obtain ⟨K₁, hK₁⟩ := hK _ he2.1
  exact (hmove _ he2.2.2 δ hδ K₁ K hK₁ hKδ).symm.trans (hsame _ he2.2.1 _ hc.2 K₁ K₀ hK₁ hK₀)

/-- The type of an embedded polygon: that of its small smoothings. -/
def type (p : ℕ → E) (he : IsEmbedded m p) : KnotType := (exists_type he).choose

/-- Small smoothings in any timing have the type of the polygon. -/
theorem type_eq_of_smoothing {p : ℕ → E} (he : IsEmbedded m p) {τ : ℕ → ℝ}
    (hτ : IsTimed m p τ) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ K : Knot,
      K.curve = curve m p τ (smoothedMax δ) → K.type = type p he :=
  (exists_type he).choose_spec τ hτ

/-- Some knot is a smoothing of every small width and has the type of the polygon. -/
theorem exists_knot_type {p : ℕ → E} (he : IsEmbedded m p) {τ : ℕ → ℝ} (hτ : IsTimed m p τ) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀,
      ∃ K : Knot, K.curve = curve m p τ (smoothedMax δ) ∧ K.type = type p he := by
  obtain ⟨a, ha, hK⟩ := exists_knot he hτ
  obtain ⟨b, hb, hT⟩ := type_eq_of_smoothing he hτ
  refine ⟨min a b, lt_min ha hb, fun δ hδ => ?_⟩
  obtain ⟨K, hKδ⟩ := hK δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
  exact ⟨K, hKδ, hT δ ⟨hδ.1, hδ.2.trans_le (min_le_right _ _)⟩ K hKδ⟩

/-- Moving the vertices straight through embedded polygons keeps the type. -/
theorem type_eq_of_motion {p q : ℕ → E} (hp : IsEmbedded m p) (hq : IsEmbedded m q)
    (he : ∀ u ∈ Icc (0 : ℝ) 1, IsEmbedded m fun k => (1 - u) • p k + u • q k) :
    type p hp = type q hq := by
  have h₀ := isTimed_uniformTime (p := p) hp.pos hp.closed
  have h₁ := isTimed_uniformTime (p := q) hq.pos hq.closed
  obtain ⟨a, ha, hA⟩ := exists_knot_type hp h₀
  obtain ⟨b, hb, hB⟩ := exists_knot_type hq h₁
  obtain ⟨c, hc, hC⟩ := type_eq_of_interpolate h₀ h₁ he
  have hpos : 0 < min (min a b) c := lt_min (lt_min ha hb) hc
  have hlt : min (min a b) c / 2 < min (min a b) c := half_lt_self hpos
  obtain ⟨K, hK, hKt⟩ := hA _ ⟨half_pos hpos,
    hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  obtain ⟨K', hK', hKt'⟩ := hB _ ⟨half_pos hpos,
    hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  rw [← hKt, ← hKt']
  exact hC _ ⟨half_pos hpos, hlt.trans_le (min_le_right _ _)⟩ _
    ⟨half_pos hpos, hlt.trans_le (min_le_right _ _)⟩ K K' hK hK'

/-- Equal polygons on the vertices `0, …, m` have one type. -/
theorem type_congr {p q : ℕ → E} (hp : IsEmbedded m p) (hq : IsEmbedded m q)
    (h : ∀ k ≤ m, p k = q k) : type p hp = type q hq := by
  refine type_eq_of_motion hp hq fun u _ => ⟨hp.pos, by simp only [hp.closed, hq.closed], ?_⟩
  intro i hi j hj a ha b hb e
  have f : ∀ k ≤ m, (1 - u) • p k + u • q k = p k := fun k hk => by
    rw [← h k hk, ← add_smul]; simp
  rw [f i hi.le, f (i + 1) hi, f j hj.le, f (j + 1) hj] at e
  exact hp.injective i hi j hj a ha b hb e

/-- The vertices with `c` put in between the last two. -/
def insertLast (m : ℕ) (p : ℕ → E) (c : E) (k : ℕ) : E :=
  if k < m then p k else if k = m then c else p 0

/-- A vertex inserted inside the last edge leaves the polygon embedded. -/
theorem IsEmbedded.insertLast_inEdge {p : ℕ → E} (h : IsEmbedded m p) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    IsEmbedded (m + 1) (insertLast m p (p (m - 1) + θ • (p m - p (m - 1)))) := by
  have hm := h.pos
  obtain ⟨hθ0, hθ1⟩ := hθ
  refine ⟨Nat.succ_pos m, by simp [Polygon.insertLast, hm], ?_⟩
  let φ : ℕ → ℝ → ℝ := fun i a =>
    if i + 1 < m then a else if i + 1 = m then θ * a else θ + (1 - θ) * a
  have hφ : ∀ i a, a ∈ Ico (0 : ℝ) 1 → φ i a ∈ Ico (0 : ℝ) 1 := fun i a ha => by
    simp only [φ]
    split_ifs
    · exact ha
    · constructor <;> nlinarith [ha.1, ha.2]
    · constructor <;> nlinarith [ha.1, ha.2]
  set q := Polygon.insertLast m p (p (m - 1) + θ • (p m - p (m - 1))) with hq
  have key : ∀ i < m + 1, ∀ a : ℝ, q i + a • (q (i + 1) - q i) =
      p (min i (m - 1)) + φ i a • (p (min i (m - 1) + 1) - p (min i (m - 1))) := fun i hi a => by
    have hml : m - 1 + 1 = m := Nat.sub_add_cancel hm
    rcases lt_trichotomy (i + 1) m with h1 | h1 | h1
    · simp only [hq, Polygon.insertLast, φ, show i < m by omega, h1, if_true,
        show min i (m - 1) = i by omega]
    · obtain rfl : i = m - 1 := by omega
      simp only [hq, Polygon.insertLast, φ, h1, lt_irrefl, if_false, if_true, min_self,
        show m - 1 < m by omega]
      module
    · have e : i = m := by omega
      rw [e]
      simp only [hq, Polygon.insertLast, φ, lt_irrefl, if_false, if_true,
        show ¬ m + 1 < m by omega, show ¬ m + 1 = m by omega,
        show min m (m - 1) = m - 1 by omega, hml, ← h.closed]
      module
  intro i hi j hj a ha b hb e
  rw [key i hi a, key j hj b] at e
  obtain ⟨hij, hab⟩ := h.injective _ (by omega) _ (by omega) _ (hφ i a ha) _ (hφ j b hb) e
  simp only [φ] at hab
  rcases lt_trichotomy (i + 1) m with h1 | h1 | h1 <;>
    rcases lt_trichotomy (j + 1) m with h2 | h2 | h2 <;> try omega
  · obtain rfl : i = j := by omega
    simp only [h1, if_true] at hab
    exact ⟨rfl, hab⟩
  · obtain rfl : i = j := by omega
    simp only [h1, lt_irrefl, if_false, if_true] at hab
    exact ⟨rfl, mul_left_cancel₀ hθ0.ne' hab⟩
  · simp only [h1, lt_irrefl, if_false, if_true, show ¬ j + 1 < m by omega,
      show ¬ j + 1 = m by omega] at hab
    nlinarith [ha.2, hb.1]
  · simp only [h2, lt_irrefl, if_false, if_true, show ¬ i + 1 < m by omega,
      show ¬ i + 1 = m by omega] at hab
    nlinarith [hb.2, ha.1]
  · obtain rfl : i = j := by omega
    simp only [show ¬ i + 1 < m by omega, show ¬ i + 1 = m by omega, if_false] at hab
    exact ⟨rfl, mul_left_cancel₀ (show 1 - θ ≠ 0 by linarith) (by linarith)⟩

/-- A vertex added inside the last edge does not change the type. -/
theorem type_insertLast_inEdge {p : ℕ → E} (h : IsEmbedded m p) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    type (insertLast m p (p (m - 1) + θ • (p m - p (m - 1)))) (h.insertLast_inEdge hθ) =
      type p h := by
  have hm := h.pos
  have hml : m - 1 + 1 = m := Nat.sub_add_cancel hm
  set q := insertLast m p (p (m - 1) + θ • (p m - p (m - 1))) with hqdef
  have hτ := isTimed_uniformTime (p := p) hm h.closed
  set τ := uniformTime m
  let τ' : ℕ → ℝ := fun k =>
    if k < m then τ k else if k = m then τ (m - 1) + θ * (τ m - τ (m - 1)) else 1
  have hlast := hτ.time_lt (m - 1) (Nat.sub_lt hm one_pos)
  rw [hml] at hlast
  have hτ' : IsTimed (m + 1) q τ' := by
    refine ⟨Nat.succ_pos m, (h.insertLast_inEdge hθ).closed, by simp [τ', hm, hτ.time_zero],
      by simp [τ'],
      fun k hk => ?_⟩
    rcases lt_trichotomy (k + 1) m with h1 | h1 | h1
    · simp [τ', show k < m by omega, h1, hτ.time_lt k (by omega)]
    · subst h1
      simp only [τ', show k < k + 1 by omega, lt_irrefl, if_false, if_true, Nat.add_sub_cancel]
      nlinarith [hθ.1, hτ.time_lt k (by omega)]
    · obtain rfl : k = m := by omega
      simp only [τ', lt_irrefl, if_false, if_true, show ¬ k + 1 < k by omega,
        show ¬ k + 1 = k by omega, hτ.time_last]
      rw [hτ.time_last] at hlast
      nlinarith [hθ.2]
  have gθ : θ * (τ m - τ (m - 1)) ≠ 0 := mul_ne_zero hθ.1.ne' (sub_pos.2 hlast).ne'
  -- both edges cut from the last one have its velocity
  have v1 : ∀ k < m - 1, velocity (m + 1) q τ' k = velocity m p τ k := fun k hk => by
    rw [velocity_of_lt (by omega), velocity_of_lt (by omega)]
    simp [q, insertLast, τ', show k < m by omega, show k + 1 < m by omega]
  have v2 : velocity (m + 1) q τ' (m - 1) = velocity m p τ (m - 1) := by
    rw [velocity_of_lt (by omega), velocity_of_lt (by omega), hml]
    simp only [q, insertLast, τ', show m - 1 < m by omega, lt_irrefl, if_false, if_true,
      add_sub_cancel_left, smul_smul]
    congr 1
    field_simp [gθ, (sub_pos.2 hlast).ne', hθ.1.ne']
  have v3 : velocity (m + 1) q τ' m = velocity m p τ (m - 1) := by
    rw [velocity_of_lt (by omega), velocity_of_lt (by omega), hml]
    simp only [q, insertLast, τ', lt_irrefl, if_false, if_true, show ¬ m + 1 < m by omega,
      show ¬ m + 1 = m by omega, hτ.time_last]
    rw [hτ.time_last] at hlast
    rw [← h.closed, show p m - (p (m - 1) + θ • (p m - p (m - 1))) =
      (1 - θ) • (p m - p (m - 1)) by module, smul_smul]
    congr 1
    have : 1 - τ (m - 1) ≠ 0 := (sub_pos.2 hlast).ne'
    have : 1 - θ ≠ 0 := (sub_pos.2 hθ.2).ne'
    rw [show 1 - (τ (m - 1) + θ * (1 - τ (m - 1))) = (1 - θ) * (1 - τ (m - 1)) by ring]
    field_simp
  have vq : ∀ k < m, velocity (m + 1) q τ' k = velocity m p τ k := fun k hk =>
    (Nat.lt_or_ge k (m - 1)).elim (v1 k) fun hk' => by rw [show k = m - 1 by omega]; exact v2
  have bend_lt : ∀ k < m, bend (m + 1) q τ' k = bend m p τ k := fun k hk => by
    rw [bend, bend, vq k hk, Nat.add_sub_cancel]
    congr 1
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · rw [Nat.zero_add, Nat.zero_add, v3]
    · have e1 : k + m = k - 1 + (m + 1) := by omega
      have e2 : k + (m - 1) = k - 1 + m := by omega
      rw [e1, velocity_add_self, vq _ (by omega), e2, velocity_add_self]
  have bend_m : bend (m + 1) q τ' m = 0 := by
    rw [bend, v3, Nat.add_sub_cancel, show m + m = m - 1 + (m + 1) by omega, velocity_add_self, v2,
      sub_self]
  have same : ∀ r, curve (m + 1) q τ' r = curve m p τ r := fun r => funext fun t => by
    have hsum : ∀ s, ∑ k ∈ Finset.range m, r (s - τ' k) • bend (m + 1) q τ' k =
        ∑ k ∈ Finset.range m, r (s - τ k) • bend m p τ k := fun s =>
      Finset.sum_congr rfl fun k hk => by
        have hk' := Finset.mem_range.1 hk
        rw [bend_lt k hk', show τ' k = τ k from if_pos hk']
    simp only [curve, hinged, Nat.add_sub_cancel, v3,
      Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ _ m, bend_m, smul_zero, add_zero,
      hsum]
    rw [bend_self, bend_self, bend_lt 0 hm]
    simp [q, insertLast, hm, τ', hτ.time_last]
  obtain ⟨a, ha, hA⟩ := exists_knot_type h hτ
  obtain ⟨b, hb, hB⟩ := exists_knot_type (h.insertLast_inEdge hθ) hτ'
  have hpos : 0 < min a b := lt_min ha hb
  obtain ⟨K, hK, hKt⟩ := hA _ ⟨half_pos hpos, (half_lt_self hpos).trans_le (min_le_left _ _)⟩
  obtain ⟨K', hK', hKt'⟩ := hB _ ⟨half_pos hpos, (half_lt_self hpos).trans_le (min_le_right _ _)⟩
  rw [← hKt, ← hKt']
  exact Knot.type_eq_of_curve_eq (by rw [hK, hK', same])

/-- The vertices numbered from the `n`th on. -/
def rotate (m n : ℕ) (p : ℕ → E) (k : ℕ) : E := p ((k + n) % m)

/-- On a closed polygon an index may be reduced modulo `m`. -/
theorem closed_mod {p : ℕ → E} (hp : p m = p 0) {k : ℕ} (hk : k ≤ m) : p (k % m) = p k := by
  rcases hk.lt_or_eq with h | rfl
  · rw [Nat.mod_eq_of_lt h]
  · rw [Nat.mod_self, hp]

/-- Renumbering cyclically leaves the polygon embedded. -/
theorem IsEmbedded.rotate {p : ℕ → E} (h : IsEmbedded m p) (n : ℕ) :
    IsEmbedded m (rotate m n p) := by
  have hm := h.pos
  refine ⟨hm, by simp [Polygon.rotate], fun i hi j hj a ha b hb e => ?_⟩
  have key : ∀ i < m, Polygon.rotate m n p i = p ((i + n) % m) ∧
      Polygon.rotate m n p (i + 1) = p ((i + n) % m + 1) := fun i _ => ⟨rfl, by
    rw [← closed_mod h.closed (show (i + n) % m + 1 ≤ m from Nat.mod_lt _ hm), Polygon.rotate,
      Nat.mod_add_mod, Nat.add_right_comm]⟩
  rw [(key i hi).1, (key i hi).2, (key j hj).1, (key j hj).2] at e
  obtain ⟨hij, hab⟩ := h.injective _ (Nat.mod_lt _ hm) _ (Nat.mod_lt _ hm) a ha b hb e
  refine ⟨?_, hab⟩
  have := Nat.ModEq.add_right_cancel' n (show i + n ≡ j + n [MOD m] from hij)
  rwa [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this

/-- Renumbering cyclically keeps the type. -/
theorem type_rotate {p : ℕ → E} (h : IsEmbedded m p) (n : ℕ) :
    type (rotate m n p) (h.rotate n) = type p h := by
  have hm := h.pos
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hτ := isTimed_uniformTime (p := p) hm h.closed
  have hτ' := isTimed_uniformTime (p := rotate m n p) hm (h.rotate n).closed
  set τ := uniformTime m
  have hstep : ∀ k, τ (k + 1) - τ k = 1 / m := fun k => by
    simp only [τ, uniformTime]; push_cast; ring
  have hv : ∀ k, velocity m (rotate m n p) τ k = velocity m p τ (k + n) := fun k => by
    simp only [velocity, hstep, rotate]
    rw [Nat.mod_add_mod, ← closed_mod h.closed (show (k + n) % m + 1 ≤ m from Nat.mod_lt _ hm),
      Nat.mod_add_mod, Nat.add_right_comm (k % m), Nat.add_assoc (k % m), Nat.mod_add_mod,
      ← Nat.add_assoc]
  obtain ⟨a, ha, hA⟩ := exists_knot_type h hτ
  obtain ⟨b, hb, hB⟩ := exists_knot_type (h.rotate n) hτ'
  set δ := min (min a b) (1 / (2 * m)) / 2 with hδ
  have hpos : 0 < min (min a b) (1 / (2 * (m : ℝ))) := lt_min (lt_min ha hb) (by positivity)
  have hlt : δ < min (min a b) (1 / (2 * (m : ℝ))) := half_lt_self hpos
  obtain ⟨K, hK, hKt⟩ := hA δ ⟨half_pos hpos,
    hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  obtain ⟨K', hK', hKt'⟩ := hB δ ⟨half_pos hpos,
    hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  rw [← hKt, ← hKt']
  refine Knot.type_eq_of_ambientIsotopy .refl (CircleReparam.shift ((n : ℝ) / m)) fun t => ?_
  show K'.curve t = K.curve _
  rw [hK, hK']
  have hr := isHinge_smoothedMax (half_pos hpos)
  have hgap : ∀ k < m, 2 * δ < τ (k + 1) - τ k := fun k _ => by
    rw [hstep]
    have h2 : (1 : ℝ) / m = 2 * (1 / (2 * m)) := by field_simp
    linarith [hlt.trans_le (min_le_right _ _)]
  obtain ⟨j, z, x, hj, ht, hdom⟩ := hτ'.exists_inDomain hgap t
  conv_lhs => rw [ht]
  rw [hτ'.curve_eq_corner hr hj hdom z]
  have hpv : ∀ i < m, τ i - prevTime m τ i = 1 / m := fun i hi => by
    obtain ⟨k, -, e⟩ := hτ.exists_prev_gap hi
    rw [e, hstep]
  have hx : InDomain m τ δ ((j + n) % m) x := by
    obtain ⟨h1, h2⟩ := hdom
    have a1 := hpv j hj
    have a2 := hstep j
    have b1 := hpv _ (Nat.mod_lt (j + n) hm)
    have b2 := hstep ((j + n) % m)
    constructor <;> linarith
  have hq : ((j + n : ℕ) : ℝ) = ((j + n) / m : ℕ) * (m : ℝ) + ((j + n) % m : ℕ) := by
    exact_mod_cast (Nat.div_add_mod' (j + n) m).symm
  generalize hN : (j + n) / m = N at hq
  have harg : (CircleReparam.shift ((n : ℝ) / m)).toFun t =
      ((z + (N : ℕ) : ℤ) : ℝ) + (τ ((j + n) % m) + x) := by
    show t + (n : ℝ) / m = _
    rw [ht]
    simp only [τ, uniformTime]
    push_cast at hq ⊢
    field_simp
    linarith
  rw [harg, hτ.curve_eq_corner hr (Nat.mod_lt _ hm) hx]
  have hm1 : velocity m p τ ((j + n) % m + (m - 1)) = velocity m p τ (j + (m - 1) + n) := by
    simp only [velocity]
    rw [Nat.mod_add_mod, Nat.add_right_comm j]
  have hm2 : velocity m p τ ((j + n) % m) = velocity m p τ (j + n) := by
    simp only [velocity, Nat.mod_mod]
  simp only [corner, bend, hv, hm1, hm2]
  rfl

end Canon.Polygon
