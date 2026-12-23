/-
Supporting hyperplanes of a system of null sites.
-/
import Canon.Lemmas.SpineCalculus.EpsteinPenner.LightCone
import Canon.Lemmas.Hyperbolic.SiteCells.Equivariant
import Canon.Lemmas.ThreeDIndex.Farkas

/-!
# The convex hull of a system of null sites

For a system of sites on the light cone, a vector `x` is supporting when the polar form with it is
at least one at all sites, so that the hyperplane where it is one bounds their convex hull. Such
a vector lies in the open future cone and has finitely many sites in contact with it. When these
span the space it is a vertex vector and the sites in contact are those of a cell: the cones over
the cells cover the open future cone and meet in the cones over their common sites.

## Main definitions

* `SpineCalculus.EpsteinPenner.IsSupport`, `contact`, `IsVertex`.

## Main results

* `SpineCalculus.EpsteinPenner.IsSupport.mem_future`
* `SpineCalculus.EpsteinPenner.exists_isVertex_combination`: the cones over the cells cover.
* `SpineCalculus.EpsteinPenner.IsVertex.eq_zero_of_combination_eq`: they meet in common sites.
* `SpineCalculus.EpsteinPenner.span_eq_ker`: three sites on a hyperplane span it.
-/

noncomputable section

open Filter Set Hyperbolic Hyperbolic.SiteCells
open scoped Topology

namespace SpineCalculus.EpsteinPenner

variable {ι : Type*} (S : Sites ι)

/-- The vector `x` supports the convex hull of the sites: all values are at least one. -/
def IsSupport (x : Space) : Prop := ∀ a, 1 ≤ S.value a x

/-- The sites in contact with `x`: those of value one. -/
def contact (x : Space) : Set ι := {a | S.value a x = 1}

/-- The vector `x` gives a facet of the convex hull: it supports and the sites in contact span. -/
def IsVertex (x : Space) : Prop :=
  IsSupport S x ∧ Submodule.span ℝ (S.site '' contact S x) = ⊤

variable {S}

/-- Membership in the contact set. -/
theorem mem_contact {x : Space} {a : ι} : a ∈ contact S x ↔ S.value a x = 1 := Iff.rfl

/-- The sites are on the light cone, so their values at a point are positive. -/
theorem value_pos {x : Space} (hx : x ∈ future) (a : ι) : 0 < S.value a x :=
  (polar_comm x (S.site a)) ▸ polar_pos hx (S.site_mem a) (S.site_ne a)

/-- Near a boundary vector of the closed cone some site has an arbitrarily small value. -/
theorem exists_value_lt {x : Space} (hx : x ∈ causal) (hq : quad x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ a, S.value a x < ε := by
  let u : Space := (1, 1, 0)
  have hu : u ∈ future := ⟨one_pos, by simp [u, quad]⟩
  set B := max S.bound 1
  have hB : 0 < B := lt_max_of_lt_right one_pos
  set p := polar x u
  -- the point of determinant one on the ray of `x + δ u`
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ B * δ * p < (ε / (B + 1)) ^ 2 := by
    refine ⟨(ε / (B + 1)) ^ 2 / (B * (|p| + 1)), by positivity, ?_⟩
    have e : B * ((ε / (B + 1)) ^ 2 / (B * (|p| + 1))) * p =
        (ε / (B + 1)) ^ 2 * (p / (|p| + 1)) := by
      field_simp
    rw [e]
    exact mul_lt_of_lt_one_right (by positivity)
      ((div_lt_one (by positivity)).2 (lt_of_le_of_lt (le_abs_self p) (lt_add_one _)))
  set y := x + δ • u
  have hy : y ∈ future := by
    rw [show y = δ • u + x from add_comm _ _]
    exact add_mem_future (smul_mem_future hδ hu) hx
  set s := √(quad y) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hy.2
  set z := s⁻¹ • y
  have hz : z ∈ future := smul_mem_future (inv_pos.2 hs0) hy
  have hz1 : quad z = 1 := by
    rw [quad_smul, inv_pow, hs, Real.sq_sqrt hy.2.le, inv_mul_cancel₀ hy.2.ne']
  obtain ⟨a, ha⟩ := S.exists_le z hz
  rw [hz1, Real.sqrt_one, mul_one] at ha
  refine ⟨a, lt_of_le_of_lt (polar_le_polar_mul_polar (S.site_mem a) hx hz hz1) ?_⟩
  have hxz : polar x z = δ * p / s := by
    show polar x (s⁻¹ • (x + δ • u)) = _
    rw [map_smul, map_add, map_smul, polar_self, hq, smul_eq_mul, smul_eq_mul, mul_zero, zero_add,
      inv_mul_eq_div]
  have hp : 0 ≤ δ * p / s :=
    div_nonneg (mul_nonneg hδ.le (polar_nonneg hx (future_subset_causal hu))) hs0.le
  rw [hxz]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (ha.trans (le_max_left _ 1)) hp) ?_
  have hs2 : δ * p ≤ s ^ 2 := by
    rw [hs, Real.sq_sqrt hy.2.le]
    show δ * p ≤ quad (x + δ • u)
    rw [quad_add, quad_smul, hq, map_smul, smul_eq_mul]
    linarith [mul_pos (pow_pos hδ 2) hu.2]
  have h1 : δ * p / s ≤ √(δ * p) := by
    rw [div_le_iff₀ hs0]
    have hsq : √(δ * p) ≤ s :=
      (Real.sqrt_le_left hs0.le).2 hs2
    calc δ * p = √(δ * p) * √(δ * p) :=
          (Real.mul_self_sqrt (mul_nonneg hδ.le (polar_nonneg hx (future_subset_causal hu)))).symm
      _ ≤ √(δ * p) * s := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
  have h2 : √(δ * p) < ε / B := by
    refine (Real.sqrt_lt' (div_pos hε hB)).2 ?_
    have h3 : δ * p < (ε / (B + 1)) ^ 2 := by
      refine lt_of_le_of_lt ?_ hδε
      rw [mul_assoc]
      exact le_mul_of_one_le_left (mul_nonneg hδ.le (polar_nonneg hx (future_subset_causal hu)))
        (le_max_right _ _)
    exact h3.trans_le (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left hε.le hB (le_add_of_nonneg_right one_pos.le)) 2)
  calc B * (δ * p / s) ≤ B * √(δ * p) := mul_le_mul_of_nonneg_left h1 hB.le
    _ < B * (ε / B) := mul_lt_mul_of_pos_left h2 hB
    _ = ε := by field_simp

/-- The values of the sites at a fixed point of the open cone are bounded below. -/
theorem exists_le_value {x : Space} (hx : x ∈ future) : ∃ c > 0, ∀ a, c ≤ S.value a x := by
  obtain ⟨a, ha⟩ := S.exists_isMin hx
  exact ⟨S.value a x, value_pos hx a, ha⟩

/-- A vector that is nonnegative at all sites lies in the closed cone. -/
theorem mem_causal_of_value_nonneg {x : Space} (hx : ∀ a, 0 ≤ S.value a x) : x ∈ causal := by
  by_contra hc
  obtain ⟨w, hw, hwq, hwx⟩ : ∃ w ∈ causal, quad w = 0 ∧ polar w x < 0 := by
    set r := ‖x.2.2‖
    simp only [causal, mem_ofPred_eq, not_and_or, not_le] at hc
    rcases hc with h | h | h
    · exact ⟨(0, 1, 0), by simp [causal, quad], by simp [quad], by simpa [polar_apply] using h⟩
    · exact ⟨(1, 0, 0), by simp [causal, quad], by simp [quad], by simpa [polar_apply] using h⟩
    · rw [quad, ← Complex.sq_norm] at h
      by_cases ha : x.1 < 0
      · exact ⟨(0, 1, 0), by simp [causal, quad], by simp [quad], by simpa [polar_apply] using ha⟩
      by_cases hb : x.2.1 < 0
      · exact ⟨(1, 0, 0), by simp [causal, quad], by simp [quad], by simpa [polar_apply] using hb⟩
      have hr : 0 < r := lt_of_le_of_ne (norm_nonneg _) fun h0 => by
        nlinarith [mul_nonneg (not_lt.1 ha) (not_lt.1 hb)]
      obtain ⟨k, hk, hk0⟩ : ∃ k : ℝ, x.1 + x.2.1 * k ^ 2 < 2 * k * r ∧ 0 < k := by
        rcases (not_lt.1 hb).lt_or_eq with hb' | hb'
        · refine ⟨r / x.2.1, ?_, div_pos hr hb'⟩
          field_simp
          linarith
        · refine ⟨(x.1 + 1) / r, ?_, div_pos (by linarith) hr⟩
          rw [← hb', zero_mul, add_zero]
          field_simp
          linarith
      have en : Complex.normSq (((k / r : ℝ) : ℂ) * x.2.2) = k ^ 2 := by
        rw [Complex.normSq_mul, Complex.normSq_ofReal, ← Complex.sq_norm]
        field_simp
        rfl
      refine ⟨(k ^ 2, 1, ((k / r : ℝ) : ℂ) * x.2.2), ⟨sq_nonneg k, zero_le_one, ?_⟩, ?_, ?_⟩
      · rw [quad, en, mul_one, sub_self]
      · rw [quad, en, mul_one, sub_self]
      · rw [polar_apply]
        have e : (((k / r : ℝ) : ℂ) * x.2.2 * (starRingEnd ℂ) x.2.2).re = k * r := by
          rw [mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
            Complex.ofReal_re]
          simp only [r]
          field_simp
        simp only [e]
        linarith
  let u : Space := (1, 1, 0)
  have hu : u ∈ future := ⟨one_pos, by simp [u, quad]⟩
  obtain ⟨c, hc0, hcle⟩ := exists_le_value (S := S) hu
  -- on the vectors of the cone of value one at `u`, being close to `w` in polar form forces `x < 0`
  set K := {v | v ∈ causal ∧ polar u v ≤ 1} ∩ {v | polar u v = 1}
  have hK : IsCompact K := (isCompact_polar_le hu 1).inter_right
    (isClosed_eq (continuous_polar u) continuous_const)
  set K' := K ∩ {v | 0 ≤ polar x v}
  have hK' : IsCompact K' := hK.inter_right (isClosed_le continuous_const (continuous_polar x))
  obtain ⟨m, hm, hmle⟩ := hK'.exists_forall_le' (f := fun v => polar w v) (a := 0)
    (continuous_polar w).continuousOn fun v hv => by
      refine lt_of_le_of_ne (polar_nonneg hw hv.1.1.1) fun h0 => ?_
      obtain ⟨e, he⟩ := exists_smul_eq_of_polar_eq_zero hv.1.1.1 hw (fun h1 => by
        rw [h1] at hwx; simp at hwx) h0.symm
      have h1 : polar u v = 1 := hv.1.2
      have h2 : 0 ≤ polar x v := hv.2
      rw [← he, map_smul, smul_eq_mul] at h1 h2
      have : 0 < e := by
        nlinarith [polar_nonneg (future_subset_causal hu) hw]
      rw [polar_comm x w] at h2
      nlinarith
  obtain ⟨a, ha⟩ := exists_value_lt (S := S) hw hwq (ε := m * c) (mul_pos hm hc0)
  have hpos : 0 < S.value a u := value_pos hu a
  set v := (S.value a u)⁻¹ • S.site a
  have huv : polar u v = 1 := by
    rw [map_smul, smul_eq_mul, polar_comm u, inv_mul_cancel₀ hpos.ne']
  have hv : v ∈ K' := by
    refine ⟨⟨⟨smul_mem_causal (inv_nonneg.2 hpos.le) (S.site_mem a), huv.le⟩, huv⟩, ?_⟩
    show 0 ≤ polar x v
    rw [map_smul, smul_eq_mul, polar_comm x]
    exact mul_nonneg (inv_nonneg.2 hpos.le) (hx a)
  have := hmle v hv
  rw [map_smul, smul_eq_mul, polar_comm w, le_inv_mul_iff₀ hpos] at this
  nlinarith [hcle a, (show S.value a w < m * c from ha)]

/-- A supporting vector lies in the open cone. -/
theorem IsSupport.mem_future {x : Space} (h : IsSupport S x) : x ∈ future := by
  have hx : x ∈ causal := mem_causal_of_value_nonneg fun a => zero_le_one.trans (h a)
  refine mem_future_of_quad_pos hx (hx.2.2.lt_of_ne fun hq => ?_)
  obtain ⟨a, ha⟩ := exists_value_lt (S := S) hx hq.symm one_pos
  exact (h a).not_gt ha

/-- Only finitely many sites are in contact with a supporting vector. -/
theorem IsSupport.finite_contact {x : Space} (h : IsSupport S x) : (contact S x).Finite :=
  (S.finite_value_le h.mem_future 1).subset fun _ ha => (mem_contact.1 ha).le

/-- The supporting vectors form a closed set. -/
theorem isClosed_isSupport : IsClosed {x | IsSupport S x} := by
  simp only [IsSupport, ofPred_forall]
  exact isClosed_iInter fun a => isClosed_le continuous_const (continuous_polar _)

/-- Near a supporting vector the sites not in contact stay above one. -/
theorem IsSupport.eventually_one_lt {x : Space} (h : IsSupport S x) :
    ∀ᶠ y in 𝓝 x, ∀ a, a ∉ contact S x → 1 < S.value a y := by
  obtain ⟨D, hD, hxD, hDf⟩ := exists_compact_subset isOpen_future h.mem_future
  have hfin := S.finite_le D hD hDf 1
  have h₂ : ∀ᶠ y in 𝓝 x, ∀ a ∈ hfin.toFinset, a ∉ contact S x → 1 < S.value a y := by
    refine (Finset.eventually_all _).2 fun a _ => ?_
    by_cases ha : a ∈ contact S x
    · exact Eventually.of_forall fun _ h' => absurd ha h'
    · exact (continuousAt_const.eventually_lt (continuous_polar (S.site a)).continuousAt
        (lt_of_le_of_ne (h a) (Ne.symm ha))).mono fun _ h' _ => h'
  filter_upwards [h₂, mem_interior_iff_mem_nhds.1 hxD] with y hy hyD a ha
  by_contra hcon
  exact hcon (hy a (hfin.mem_toFinset.2 ⟨y, hyD, not_lt.1 hcon⟩) ha)

/-- From a supporting vector one can move a little in every direction that is nonnegative at the
sites in contact. -/
theorem IsSupport.eventually_add_smul {x d : Space} (h : IsSupport S x)
    (hd : ∀ a ∈ contact S x, 0 ≤ S.value a d) : ∀ᶠ t : ℝ in 𝓝[≥] 0, IsSupport S (x + t • d) := by
  have hc : Tendsto (fun t : ℝ => x + t • d) (𝓝[≥] 0) (𝓝 x) := by
    have : Continuous fun t : ℝ => x + t • d := by fun_prop
    simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ici (0 : ℝ)))
  filter_upwards [hc.eventually h.eventually_one_lt, self_mem_nhdsWithin] with t ht ht0 a
  by_cases ha : a ∈ contact S x
  · simp only [map_add, map_smul, smul_eq_mul, mem_contact.1 ha]
    exact le_add_of_nonneg_right (mul_nonneg ht0 (hd a ha))
  · exact (ht a ha).le

/-- Moving from a supporting vector in a direction outside the closed cone that is nonnegative at
the sites in contact, one comes to a new contact at which the direction is negative. -/
theorem IsSupport.exists_new_contact {x d : Space} (h : IsSupport S x) (hd0 : d ∉ causal)
    (hd : ∀ a ∈ contact S x, 0 ≤ S.value a d) :
    ∃ t : ℝ, 0 < t ∧ IsSupport S (x + t • d) ∧ ∃ a ∈ contact S (x + t • d), S.value a d < 0 := by
  obtain ⟨a₀, ha₀⟩ : ∃ a, S.value a d < 0 := by
    by_contra! hall
    exact hd0 (mem_causal_of_value_nonneg hall)
  set T := {t : ℝ | 0 ≤ t ∧ IsSupport S (x + t • d)}
  have hval : ∀ a t, S.value a (x + t • d) = S.value a x + t * S.value a d := fun a t => by
    simp
  have hTc : IsClosed T := isClosed_Ici.inter
    (isClosed_isSupport.preimage (by fun_prop : Continuous fun t : ℝ => x + t • d))
  have hT0 : (0 : ℝ) ∈ T := ⟨le_rfl, by simpa using h⟩
  have hTb : BddAbove T := ⟨(S.value a₀ x - 1) / -S.value a₀ d, fun t ht => by
    have := ht.2 a₀
    rw [hval] at this
    rw [le_div_iff₀ (neg_pos.2 ha₀)]
    linarith⟩
  set t := sSup T
  have htT : t ∈ T := hTc.csSup_mem ⟨0, hT0⟩ hTb
  have hpos : 0 < t := by
    obtain ⟨ε, hε, hε'⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 (h.eventually_add_smul hd)
    exact lt_of_lt_of_le hε (le_csSup hTb ⟨le_of_lt hε, hε' ⟨le_of_lt hε, le_rfl⟩⟩)
  refine ⟨t, hpos, htT.2, ?_⟩
  by_contra! hall
  obtain ⟨ε, hε, hε'⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 (htT.2.eventually_add_smul hall)
  have := le_csSup hTb (show t + ε ∈ T from ⟨by linarith [htT.1, hε], by
    have := hε' ⟨le_of_lt hε, le_rfl⟩
    rwa [mem_ofPred_eq, add_assoc, ← add_smul] at this⟩)
  linarith [hε]

/-- A vertex is determined by its sites. -/
theorem IsVertex.eq_of_contact_subset {x y : Space} (hx : IsVertex S x)
    (h : contact S x ⊆ contact S y) : x = y := by
  refine sub_eq_zero.1 (eq_zero_of_forall_polar_eq_zero fun z => ?_)
  have hz : z ∈ Submodule.span ℝ (S.site '' contact S x) := hx.2 ▸ Submodule.mem_top
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, ha, rfl⟩ := hz
    rw [polar_comm, map_sub]
    exact sub_eq_zero.2 ((mem_contact.1 ha).trans (mem_contact.1 (h ha)).symm)
  | zero => simp
  | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
  | smul c u _ hu => rw [map_smul, hu, smul_zero]

/-- At a supporting vector, the value at a combination of sites is at least the sum of the
coefficients. -/
theorem IsSupport.sum_le_polar {x : Space} (h : IsSupport S x) (s : Finset ι) {c : ι → ℝ}
    (hc : ∀ a ∈ s, 0 ≤ c a) : ∑ a ∈ s, c a ≤ polar x (∑ a ∈ s, c a • S.site a) := by
  rw [map_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [map_smul, smul_eq_mul, polar_comm x]
  exact le_mul_of_one_le_right (hc a ha) (h a)

/-- The value at a combination of sites in contact is the sum of the coefficients. -/
theorem polar_eq_sum {x : Space} (s : Finset ι) (hs : ∀ a ∈ s, a ∈ contact S x) (c : ι → ℝ) :
    polar x (∑ a ∈ s, c a • S.site a) = ∑ a ∈ s, c a := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_smul, smul_eq_mul, polar_comm x, show polar (S.site a) x = 1 from hs a ha, mul_one]

/-- A combination of sites of one cell that is one of sites of another cell uses only common
sites: cells meet in their common faces. -/
theorem IsVertex.eq_zero_of_combination_eq {x x' : Space} (hx : IsVertex S x)
    (hx' : IsSupport S x') {s s' : Finset ι} (hs : ∀ a ∈ s, a ∈ contact S x)
    (hs' : ∀ a ∈ s', a ∈ contact S x') {c c' : ι → ℝ} (hc : ∀ a ∈ s, 0 ≤ c a)
    (hc' : ∀ a ∈ s', 0 ≤ c' a)
    (he : ∑ a ∈ s, c a • S.site a = ∑ a ∈ s', c' a • S.site a) :
    ∀ a ∈ s', a ∉ contact S x → c' a = 0 := by
  have h1 : ∑ a ∈ s, c a ≤ ∑ a ∈ s', c' a := by
    rw [← polar_eq_sum s' hs' c', ← he]
    exact hx'.sum_le_polar s hc
  have h2 : polar x (∑ a ∈ s', c' a • S.site a) = ∑ a ∈ s, c a := by
    rw [← he, polar_eq_sum s hs c]
  rw [map_sum, Finset.sum_congr rfl (g := fun b => c' b * S.value b x) fun b _ => by
    rw [map_smul, smul_eq_mul, polar_comm x]] at h2
  intro a ha hax
  by_contra hne
  have h3 : ∑ b ∈ s', c' b < ∑ b ∈ s', c' b * S.value b x :=
    Finset.sum_lt_sum (fun b hb => le_mul_of_one_le_right (hc' b hb) (hx.1 b))
      ⟨a, ha, lt_mul_of_one_lt_right (lt_of_le_of_ne (hc' a ha) (Ne.symm hne))
        (lt_of_le_of_ne (hx.1 a) (Ne.symm hax))⟩
  linarith

/-- **The cones over the cells cover the open cone.** -/
theorem exists_isVertex_combination {y : Space} (hy : y ∈ future) :
    ∃ x, IsVertex S x ∧ ∃ (s : Finset ι) (c : ι → ℝ), (∀ a ∈ s, a ∈ contact S x) ∧
      (∀ a ∈ s, 0 ≤ c a) ∧ ∑ a ∈ s, c a • S.site a = y := by
  classical
  -- a supporting vector
  obtain ⟨m, hm, hmle⟩ := exists_le_value (S := S) hy
  set x₀ := m⁻¹ • y
  have hx₀ : IsSupport S x₀ := fun a => by
    simp only [x₀, map_smul, smul_eq_mul]
    rw [le_inv_mul_iff₀ hm, mul_one]
    exact hmle a
  -- the supporting vectors of least value at `y`
  set K := {x | x ∈ causal ∧ polar y x ≤ polar y x₀} ∩ {x | IsSupport S x}
  have hK : IsCompact K := (isCompact_polar_le hy _).inter_right isClosed_isSupport
  obtain ⟨x₁, hx₁, hmin⟩ := hK.exists_isMinOn
    ⟨x₀, ⟨future_subset_causal hx₀.mem_future, le_rfl⟩, hx₀⟩ (continuous_polar y).continuousOn
  have hbest : ∀ x, IsSupport S x → polar y x₁ ≤ polar y x := fun x hx => by
    rcases le_or_gt (polar y x) (polar y x₀) with h | h
    · exact hmin ⟨⟨future_subset_causal hx.mem_future, h⟩, hx⟩
    · exact hx₁.1.2.trans h.le
  -- at each of them `y` is a combination of the sites in contact
  have hcone : ∀ x, IsSupport S x → polar y x = polar y x₁ → ∃ (s : Finset ι) (c : ι → ℝ),
      (∀ a ∈ s, a ∈ contact S x) ∧ (∀ a ∈ s, 0 ≤ c a) ∧ ∑ a ∈ s, c a • S.site a = y := by
    intro x hx hxy
    rcases ThreeDIndex.mem_cone_or_exists_neg (K := ℝ) hx.finite_contact.toFinset S.site y with
      ⟨c, hc, hv⟩ | ⟨φ, hφ, hφy⟩
    · exact ⟨_, c, fun a ha => hx.finite_contact.mem_toFinset.1 ha, hc, hv⟩
    · exfalso
      obtain ⟨d, rfl⟩ := exists_polar_eq φ
      obtain ⟨ε, hε, hε'⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 (hx.eventually_add_smul (d := d)
        fun a ha => by
          simp only [Hyperbolic.SiteCells.Sites.value, polar_comm (S.site a)]
          exact hφ a (hx.finite_contact.mem_toFinset.2 ha))
      have hlt := hbest _ (hε' ⟨le_of_lt hε, le_rfl⟩)
      rw [map_add, map_smul, smul_eq_mul, polar_comm y d, hxy] at hlt
      nlinarith [hε]
  -- move among them until the sites in contact span
  suffices ∀ n, ∀ x, IsSupport S x → polar y x = polar y x₁ →
      Module.finrank ℝ Space ≤ Module.finrank ℝ (Submodule.span ℝ (S.site '' contact S x)) + n →
      ∃ x', IsVertex S x' ∧ polar y x' = polar y x₁ by
    obtain ⟨x, hx, hxy⟩ := this _ x₁ hx₁.2 rfl (Nat.le_add_left _ _)
    exact ⟨x, hx, hcone x hx.1 hxy⟩
  intro n
  induction n with
  | zero =>
    intro x hx hxy hn
    exact ⟨x, ⟨hx, Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hn)⟩, hxy⟩
  | succ n ih =>
    intro x hx hxy hn
    by_cases htop : Submodule.span ℝ (S.site '' contact S x) = ⊤
    · exact ⟨x, ⟨hx, htop⟩, hxy⟩
    obtain ⟨φ, hφ, hφW⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (R := ℝ) (M := Space)
      (Ne.lt_top htop) inferInstance
    obtain ⟨d₀, rfl⟩ := exists_polar_eq φ
    have hd₀ : d₀ ≠ 0 := fun h => hφ (by rw [h, map_zero])
    obtain ⟨d, hdW, hdc⟩ : ∃ d, (∀ a ∈ contact S x, S.value a d = 0) ∧ d ∉ causal := by
      have h0 : ∀ a ∈ contact S x, S.value a d₀ = 0 := fun a ha => by
        rw [Hyperbolic.SiteCells.Sites.value, polar_comm]
        exact (Submodule.mem_bot ℝ).1 (hφW.le (Submodule.mem_map_of_mem
          (Submodule.subset_span ⟨a, ha, rfl⟩)))
      by_cases hc : d₀ ∈ causal
      · exact ⟨-d₀, fun a ha => by rw [map_neg, h0 a ha, neg_zero], fun hn => by
          have := height_pos hc hd₀
          have := height_pos hn (neg_ne_zero.2 hd₀)
          rw [map_neg] at this
          linarith⟩
      · exact ⟨d₀, h0, hc⟩
    obtain ⟨t, -, hsup, a, ha, hneg⟩ := hx.exists_new_contact hdc fun a ha => (hdW a ha).ge
    have hyd : polar y d = 0 := by
      obtain ⟨s, c, hs, -, hv⟩ := hcone x hx hxy
      rw [← hv, polar_comm, map_sum]
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [map_smul, smul_eq_mul, polar_comm d]
      exact mul_eq_zero_of_right _ (hdW b (hs b hb))
    refine ih _ hsup (by rw [map_add, map_smul, hyd, smul_zero, add_zero, hxy]) ?_
    have hsub : Submodule.span ℝ (S.site '' contact S x) <
        Submodule.span ℝ (S.site '' contact S (x + t • d)) := by
      refine lt_of_le_of_ne (Submodule.span_mono (image_mono fun b hb => ?_)) fun he => hneg.ne ?_
      · rw [mem_contact, map_add, map_smul, hdW b hb, smul_zero, add_zero]
        exact hb
      · have hmem : S.site a ∈ Submodule.span ℝ (S.site '' contact S x) :=
          he ▸ Submodule.subset_span ⟨a, ha, rfl⟩
        have hle : Submodule.span ℝ (S.site '' contact S x) ≤ LinearMap.ker (polar d) :=
          Submodule.span_le.2 fun z ⟨b, hb, hz⟩ => by
            rw [SetLike.mem_coe, LinearMap.mem_ker, ← hz, polar_comm]
            exact hdW b hb
        rw [Hyperbolic.SiteCells.Sites.value, polar_comm]
        exact hle hmem
    have := Submodule.finrank_lt_finrank_of_lt hsub
    omega

/-- The two sides of a face with at least three sites: such a face spans the hyperplane. -/
theorem span_eq_ker {d : Space} (hd : d ≠ 0) {F : Set ι} (hnull : ∀ a, quad (S.site a) = 0)
    (hF : ∀ a ∈ F, S.value a d = 0) {a b c : ι} (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Submodule.span ℝ (S.site '' F) = LinearMap.ker (polar d) := by
  have hne : ∀ {u v : ι}, u ≠ v → polar (S.site u) (S.site v) ≠ 0 := fun {u v} h => by
    have := S.polar_lt h
    rw [polar_self, hnull, mul_zero] at this
    exact this.ne'
  have hind : LinearIndependent ℝ ![S.site a, S.site b, S.site c] := by
    refine Fintype.linearIndependent_iff.2 fun r h i => ?_
    rw [Fin.sum_univ_three] at h
    obtain ⟨h₁, h₂, h₃⟩ :=
      eq_zero_of_sum_three (hnull a) (hnull b) (hnull c) (hne hab) (hne hac) (hne hbc) h
    fin_cases i <;> assumption
  refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_
  · rintro z ⟨e, he, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, polar_comm]
    exact hF e he
  · have h3 : 3 ≤ Module.finrank ℝ (Submodule.span ℝ (S.site '' F)) := by
      have := finrank_span_eq_card hind
      simp only [Fintype.card_fin] at this
      refine this.symm.le.trans (Submodule.finrank_mono (Submodule.span_mono ?_))
      rintro z ⟨i, rfl⟩
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
      exacts [⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, ⟨c, hc, rfl⟩]
    have hlt : Module.finrank ℝ (LinearMap.ker (polar d)) < Module.finrank ℝ Space := by
      refine Submodule.finrank_lt fun h => hd (eq_zero_of_forall_polar_eq_zero fun z => ?_)
      exact LinearMap.mem_ker.1 (h.symm ▸ Submodule.mem_top)
    rw [finrank_space] at hlt
    omega

end SpineCalculus.EpsteinPenner
