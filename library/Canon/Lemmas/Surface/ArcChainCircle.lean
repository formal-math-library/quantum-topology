/-
Closed chains of arcs are circles.
-/
import Canon.Lemmas.Surface.ArcChain

/-!
# Closed chains are circles

The arcs of the unit circle between the consecutive angles of an increasing sequence form a closed
chain; two closed chains with the same number of arcs are matched by a homeomorphism of their
unions; so the union of a closed chain is an embedded circle.

* `Surface.isClosedChain_angleArc`, `Surface.iUnion_range_angleArc`: the chains of the circle;
* `Surface.IsClosedChain.exists_homeomorph`: matching two closed chains;
* `Surface.IsClosedChain.exists_circle`: a closed chain is the range of an embedding of the circle.
-/

open Set Function

noncomputable section

namespace Surface

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### The closed chains of the circle -/

/-- The arc of the circle between two angles, at a parameter. -/
private theorem angleArc_apply (θ₀ θ₁ : ℝ) (s : unitInterval) :
    angleArc θ₀ θ₁ s = Circle.exp ((1 - (s : ℝ)) * θ₀ + s * θ₁) := rfl

/-- The angle of a point of the arc of the circle between two angles lies between them. -/
private theorem angleArc_angle_mem_Icc {θ₀ θ₁ : ℝ} (h : θ₀ ≤ θ₁) (s : unitInterval) :
    (1 - (s : ℝ)) * θ₀ + s * θ₁ ∈ Icc θ₀ θ₁ := by
  have h0 := s.2.1
  have h1 := s.2.2
  constructor <;> nlinarith

/-- The arc of the circle between two angles less than a full turn apart is injective. -/
private theorem angleArc_injective {θ₀ θ₁ : ℝ} (h : θ₀ < θ₁) (h' : θ₁ - θ₀ < 2 * Real.pi) :
    Injective (angleArc θ₀ θ₁) := by
  intro s t hst
  have key := Circle.exp_injOn_Icc h' (angleArc_angle_mem_Icc h.le s)
    (angleArc_angle_mem_Icc h.le t) hst
  have h2 : ((s : ℝ) - t) * (θ₁ - θ₀) = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact Subtype.ext (by linarith)
  · linarith

section Angles

variable {r : ℕ} {θ : ℕ → ℝ}

/-- An increasing sequence of angles is monotone up to its last index. -/
private theorem angle_le (hθ : ∀ a < r, θ a < θ (a + 1)) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ r) :
    θ a ≤ θ b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih => exact (ih (by omega)).trans (hθ b (by omega)).le

/-- An increasing sequence of angles is strictly monotone up to its last index. -/
private theorem angle_lt (hθ : ∀ a < r, θ a < θ (a + 1)) {a b : ℕ} (hab : a < b) (hb : b ≤ r) :
    θ a < θ b :=
  (hθ a (by omega)).trans_le (angle_le hθ (Nat.succ_le_of_lt hab) hb)

/-- Two consecutive angles of an increasing sequence of at least two steps that makes one full
turn are less than a full turn apart. -/
private theorem angle_succ_sub_lt (hr : 2 ≤ r) (hθ : ∀ a < r, θ a < θ (a + 1))
    (hθr : θ r = θ 0 + 2 * Real.pi) {a : ℕ} (ha : a < r) : θ (a + 1) - θ a < 2 * Real.pi := by
  have h1 : θ (a + 1) ≤ θ r := angle_le hθ (by omega) le_rfl
  rcases Nat.eq_zero_or_pos a with rfl | ha0
  · have h2 : θ (0 + 1) < θ r := angle_lt hθ (by omega) le_rfl
    linarith
  · have h2 : θ 0 < θ a := angle_lt hθ ha0 ha.le
    linarith

/-- Two arcs of the circle between consecutive angles of an increasing sequence that makes one
full turn only meet at a common end: the end of the earlier one where the next one begins, or
the beginning of the first one where the last one ends. -/
private theorem angleArc_eq_of_lt (hθ : ∀ a < r, θ a < θ (a + 1)) (hθr : θ r = θ 0 + 2 * Real.pi)
    {i j : ℕ} (hij : i < j) (hj : j < r) {s t : unitInterval}
    (hst : angleArc (θ i) (θ (i + 1)) s = angleArc (θ j) (θ (j + 1)) t) :
    (j = i + 1 ∧ s = 1 ∧ t = 0) ∨ (i = 0 ∧ j + 1 = r ∧ s = 0 ∧ t = 1) := by
  have hi := hθ i (by omega)
  have hj' := hθ j hj
  have h1 : θ (i + 1) ≤ θ j := angle_le hθ (by omega) (by omega)
  have h2 : θ 0 ≤ θ i := angle_le hθ (Nat.zero_le _) (by omega)
  have h3 : θ (j + 1) ≤ θ r := angle_le hθ (by omega) le_rfl
  obtain ⟨hx1, hx2⟩ := angleArc_angle_mem_Icc hi.le s
  obtain ⟨hy1, hy2⟩ := angleArc_angle_mem_Icc hj'.le t
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hst
  have hpi := Real.pi_pos
  have hm1 : (m : ℝ) < 1 := by
    by_contra hcon
    have : (1 : ℝ) * (2 * Real.pi) ≤ m * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right (not_lt.1 hcon) (by positivity)
    linarith
  have hm2 : (-2 : ℝ) < m := by
    by_contra hcon
    have : (m : ℝ) * (2 * Real.pi) ≤ (-2 : ℝ) * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right (not_lt.1 hcon) (by positivity)
    linarith
  have hm1' : m < 1 := by exact_mod_cast hm1
  have hm2' : -2 < m := by exact_mod_cast hm2
  obtain rfl | rfl : m = 0 ∨ m = -1 := by omega
  · left
    simp only [Int.cast_zero, zero_mul, add_zero] at hm
    have hji : j = i + 1 := by
      by_contra hne
      have := angle_lt hθ (a := i + 1) (b := j) (by omega) (by omega)
      linarith
    subst hji
    have hs : (1 - (s : ℝ)) * (θ (i + 1) - θ i) = 0 := by linarith
    have ht : (t : ℝ) * (θ (i + 1 + 1) - θ (i + 1)) = 0 := by linarith
    refine ⟨rfl, Subtype.ext ?_, Subtype.ext ?_⟩
    · rcases mul_eq_zero.1 hs with h4 | h4
      · change (s : ℝ) = 1
        linarith
      · linarith
    · rcases mul_eq_zero.1 ht with h4 | h4
      · exact h4
      · linarith
  · right
    simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hm
    have hi0 : i = 0 := by
      by_contra hne
      have := angle_lt hθ (a := 0) (b := i) (by omega) (by omega)
      linarith
    have hjr : j + 1 = r := by
      by_contra hne
      have := angle_lt hθ (a := j + 1) (b := r) (by omega) le_rfl
      linarith
    subst hi0
    have hs : (s : ℝ) * (θ (0 + 1) - θ 0) = 0 := by linarith
    have ht : (1 - (t : ℝ)) * (θ (j + 1) - θ j) = 0 := by linarith
    refine ⟨rfl, hjr, Subtype.ext ?_, Subtype.ext ?_⟩
    · rcases mul_eq_zero.1 hs with h4 | h4
      · exact h4
      · linarith
    · rcases mul_eq_zero.1 ht with h4 | h4
      · change (t : ℝ) = 1
        linarith
      · linarith

end Angles

/-- The arcs of the unit circle between consecutive angles of an increasing sequence
`θ 0 < θ 1 < ... < θ r = θ 0 + 2π`, with `r ≥ 2`, form a closed chain. -/
theorem isClosedChain_angleArc {r : ℕ} (hr : 2 ≤ r) (θ : ℕ → ℝ)
    (hθ : ∀ a < r, θ a < θ (a + 1)) (hθr : θ r = θ 0 + 2 * Real.pi) :
    IsClosedChain (List.ofFn fun a : Fin r => angleArc (θ a) (θ (a + 1))) := by
  have hget : ∀ (i : ℕ)
      (hi : i < (List.ofFn fun a : Fin r => angleArc (θ a) (θ (a + 1))).length),
      (List.ofFn fun a : Fin r => angleArc (θ a) (θ (a + 1)))[i] =
        angleArc (θ i) (θ (i + 1)) := by
    intro i hi
    rw [List.getElem_ofFn]
  refine ⟨by rw [List.length_ofFn]; exact hr, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hc
    exact angleArc_injective (hθ a a.2) (angle_succ_sub_lt hr hθ hθr a.2)
  · intro i hi
    rw [hget, hget]
    have hi' : i < r := by rwa [List.length_ofFn] at hi
    simp only [List.length_ofFn, angleArc_apply, Set.Icc.coe_one, Set.Icc.coe_zero]
    rcases Nat.lt_or_ge (i + 1) r with h1 | h1
    · rw [Nat.mod_eq_of_lt h1]
      congr 1
      ring
    · have h2 : i + 1 = r := by omega
      rw [h2, Nat.mod_self, Circle.exp_eq_exp]
      exact ⟨1, by rw [hθr]; ring⟩
  · intro i j hi hj s t hij hst
    rw [hget, hget] at hst
    have hi' : i < r := by rwa [List.length_ofFn] at hi
    have hj' : j < r := by rwa [List.length_ofFn] at hj
    simp only [List.length_ofFn]
    rcases Nat.lt_or_gt_of_ne hij with h1 | h1
    · rcases angleArc_eq_of_lt hθ hθr h1 hj' hst with ⟨rfl, rfl, rfl⟩ | ⟨rfl, h2, rfl, rfl⟩
      · exact Or.inl ⟨(Nat.mod_eq_of_lt hj').symm, rfl, rfl⟩
      · exact Or.inr ⟨by rw [h2, Nat.mod_self], rfl, rfl⟩
    · rcases angleArc_eq_of_lt hθ hθr h1 hi' hst.symm with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, h2, rfl, rfl⟩
      · exact Or.inr ⟨(Nat.mod_eq_of_lt hi').symm, rfl, rfl⟩
      · exact Or.inl ⟨by rw [h2, Nat.mod_self], rfl, rfl⟩

/-- The arcs of the unit circle between consecutive angles of an increasing sequence
`θ 0 < θ 1 < ... < θ r = θ 0 + 2π` cover the circle. -/
theorem iUnion_range_angleArc {r : ℕ} (θ : ℕ → ℝ)
    (hθ : ∀ a < r, θ a < θ (a + 1)) (hθr : θ r = θ 0 + 2 * Real.pi) :
    ⋃ c ∈ List.ofFn (fun a : Fin r => angleArc (θ a) (θ (a + 1))), range c = univ := by
  refine eq_univ_of_forall fun z => ?_
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ Ico (θ 0) (θ 0 + 2 * Real.pi), Circle.exp x = z := by
    refine ⟨toIcoMod Real.two_pi_pos (θ 0) (Complex.arg z.1), toIcoMod_mem_Ico _ _ _, ?_⟩
    rw [← Circle.exp_arg z, Circle.exp_eq_exp]
    refine ⟨-toIcoDiv Real.two_pi_pos (θ 0) (Complex.arg z.1), ?_⟩
    rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, Circle.exp_arg]
    push_cast
    ring
  have hex : ∃ b, b ≤ r ∧ x < θ b := ⟨r, le_rfl, by rw [hθr]; exact hx.2⟩
  obtain ⟨hbr, hxb⟩ := Nat.find_spec hex
  have hb0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0] at hxb
    exact absurd hx.1 (not_le.2 hxb)
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero hb0
  rw [ha] at hbr hxb
  have hxa : θ a ≤ x := by
    by_contra hcon
    exact Nat.find_min hex (m := a) (by omega) ⟨by omega, not_le.1 hcon⟩
  have har : a < r := by omega
  have hpos : 0 < θ (a + 1) - θ a := sub_pos.2 (hθ a har)
  refine mem_iUnion₂.2 ⟨angleArc (θ a) (θ (a + 1)), List.mem_ofFn.2 ⟨⟨a, har⟩, rfl⟩,
    ⟨(x - θ a) / (θ (a + 1) - θ a), div_nonneg (by linarith) hpos.le,
      (div_le_one hpos).2 (by linarith)⟩, ?_⟩
  rw [angleArc_apply]
  congr 1
  simp only
  field_simp
  ring

/-! ### Matching two closed chains -/

section Match

variable {l : List C(unitInterval, X)} {l' : List C(unitInterval, Y)}

/-- A point of an arc of a list lies in the union of the arcs of the list. -/
private theorem getElem_apply_mem_iUnion {i : ℕ} (hi : i < l.length) (s : unitInterval) :
    l[i] s ∈ ⋃ c ∈ l, range c :=
  mem_iUnion₂.2 ⟨l[i], List.getElem_mem hi, s, rfl⟩

/-- A point of the union of the arcs of a list is a point of the arc with some index. -/
private theorem exists_getElem_apply_eq {p : X} (hp : p ∈ ⋃ c ∈ l, range c) :
    ∃ (i : ℕ) (hi : i < l.length) (s : unitInterval), l[i] s = p := by
  obtain ⟨c, hc, s, rfl⟩ := mem_iUnion₂.1 hp
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  exact ⟨i, hi, s, rfl⟩

/-- Where two arcs of a closed chain meet, the arcs with the same indices of any closed chain
with the same number of arcs meet too, at the same parameters. -/
private theorem IsClosedChain.apply_eq_of_apply_eq (h : IsClosedChain l) (h' : IsClosedChain l')
    (hlen : l.length = l'.length) {i j : ℕ} (hi : i < l.length) (hj : j < l.length)
    {s t : unitInterval} (hst : l[i] s = l[j] t) :
    (l'[i]'(hlen ▸ hi)) s = (l'[j]'(hlen ▸ hj)) t := by
  by_cases hij : i = j
  · subst hij
    rw [h.injective _ (List.getElem_mem hi) hst]
  · rcases h.separated i j hi hj s t hij hst with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have key := h'.next i (hlen ▸ hi)
      simp only [← hlen] at key
      exact key
    · have key := h'.next j (hlen ▸ hj)
      simp only [← hlen] at key
      exact key.symm

/-- In a Hausdorff space, the union of the arcs of a list carries the quotient topology of its
parametrisation by the index of an arc and the parameter on it. -/
private theorem isQuotientMap_arcParam [T2Space X] (l : List C(unitInterval, X)) :
    Topology.IsQuotientMap fun x : Fin l.length × unitInterval =>
      (⟨l[x.1] x.2, getElem_apply_mem_iUnion x.1.2 x.2⟩ : ↥(⋃ c ∈ l, range c)) := by
  have hc : Continuous fun x : Fin l.length × unitInterval =>
      (⟨l[x.1] x.2, getElem_apply_mem_iUnion x.1.2 x.2⟩ : ↥(⋃ c ∈ l, range c)) :=
    Continuous.subtype_mk (continuous_prod_of_discrete_left.2 fun a => (l[a]).continuous) _
  refine hc.isClosedMap.isQuotientMap hc ?_
  rintro ⟨p, hp⟩
  obtain ⟨i, hi, s, rfl⟩ := exists_getElem_apply_eq hp
  exact ⟨(⟨i, hi⟩, s), rfl⟩

/-- Between the unions of two closed chains with the same number of arcs, the first one in a
Hausdorff space, there is a continuous map that sends every point of an arc to the point with
the same parameter of the arc with the same index. -/
private theorem IsClosedChain.exists_continuous_map [T2Space X] (h : IsClosedChain l)
    (h' : IsClosedChain l') (hlen : l.length = l'.length) :
    ∃ f : ↥(⋃ c ∈ l, range c) → ↥(⋃ c ∈ l', range c), Continuous f ∧
      ∀ (i : ℕ) (hi : i < l.length) (s : unitInterval) (hs : l[i] s ∈ ⋃ c ∈ l, range c),
        (f ⟨l[i] s, hs⟩ : Y) = (l'[i]'(hlen ▸ hi)) s := by
  choose idx hidx par hpar using fun p : ↥(⋃ c ∈ l, range c) => exists_getElem_apply_eq p.2
  have hf : ∀ (i : ℕ) (hi : i < l.length) (s : unitInterval) (hs : l[i] s ∈ ⋃ c ∈ l, range c),
      (l'[idx ⟨l[i] s, hs⟩]'(hlen ▸ hidx _)) (par ⟨l[i] s, hs⟩) = (l'[i]'(hlen ▸ hi)) s :=
    fun i hi s hs => h.apply_eq_of_apply_eq h' hlen (hidx _) hi (hpar _)
  refine ⟨fun p => ⟨(l'[idx p]'(hlen ▸ hidx p)) (par p), getElem_apply_mem_iUnion _ _⟩, ?_, hf⟩
  refine (isQuotientMap_arcParam l).continuous_iff.2 ?_
  have h1 : ((fun p => (⟨(l'[idx p]'(hlen ▸ hidx p)) (par p), getElem_apply_mem_iUnion _ _⟩ :
        ↥(⋃ c ∈ l', range c))) ∘ fun x : Fin l.length × unitInterval =>
        (⟨l[x.1] x.2, getElem_apply_mem_iUnion x.1.2 x.2⟩ : ↥(⋃ c ∈ l, range c))) =
      fun x => ⟨(l'[x.1]'(hlen ▸ x.1.2)) x.2, getElem_apply_mem_iUnion _ _⟩ := by
    funext x
    exact Subtype.ext (hf x.1 x.1.2 x.2 _)
  rw [h1]
  exact Continuous.subtype_mk
    (continuous_prod_of_discrete_left.2 fun a => (l'[a]'(hlen ▸ a.2)).continuous) _

end Match

/-- **Matching two closed chains.**  Two closed chains with the same number of arcs, in Hausdorff
spaces, are matched arc by arc, parameter by parameter, by a homeomorphism of their unions. -/
theorem IsClosedChain.exists_homeomorph [T2Space X] [T2Space Y] {l : List C(unitInterval, X)}
    {l' : List C(unitInterval, Y)} (h : IsClosedChain l) (h' : IsClosedChain l')
    (hlen : l.length = l'.length) :
    ∃ e : ↥(⋃ c ∈ l, range c) ≃ₜ ↥(⋃ c ∈ l', range c),
      ∀ (i : ℕ) (hi : i < l.length) (s : unitInterval) (hs : l[i] s ∈ ⋃ c ∈ l, range c),
        (e ⟨l[i] s, hs⟩ : Y) = (l'[i]'(hlen ▸ hi)) s := by
  obtain ⟨f, hfc, hf⟩ := h.exists_continuous_map h' hlen
  obtain ⟨g, hgc, hg⟩ := h'.exists_continuous_map h hlen.symm
  refine ⟨⟨⟨f, g, ?_, ?_⟩, hfc, hgc⟩, hf⟩
  · rintro ⟨p, hp⟩
    obtain ⟨i, hi, s, rfl⟩ := exists_getElem_apply_eq hp
    have h1 : f ⟨l[i] s, hp⟩ = ⟨(l'[i]'(hlen ▸ hi)) s, getElem_apply_mem_iUnion _ _⟩ :=
      Subtype.ext (hf i hi s hp)
    rw [h1]
    exact Subtype.ext (hg i (hlen ▸ hi) s _)
  · rintro ⟨p, hp⟩
    obtain ⟨i, hi, s, rfl⟩ := exists_getElem_apply_eq hp
    have h1 : g ⟨l'[i] s, hp⟩ = ⟨(l[i]'(hlen ▸ hi)) s, getElem_apply_mem_iUnion _ _⟩ :=
      Subtype.ext (hg i hi s hp)
    rw [h1]
    exact Subtype.ext (hf i (hlen ▸ hi) s _)

/-- **A closed chain is a circle.**  The union of a closed chain in a Hausdorff space is the
range of an embedding of the unit circle which runs through the `i`-th arc, at its own speed,
while the angle runs from `2π i / r` to `2π (i + 1) / r`, where `r` is the number of arcs. -/
theorem IsClosedChain.exists_circle [T2Space X] {l : List C(unitInterval, X)}
    (h : IsClosedChain l) :
    ∃ γ : Circle → X, Continuous γ ∧ Injective γ ∧ range γ = ⋃ c ∈ l, range c ∧
      ∀ (i : ℕ) (hi : i < l.length) (s : unitInterval),
        γ (Circle.exp (2 * Real.pi * ((i : ℝ) + s) / l.length)) = l[i] s := by
  have hr2 : 2 ≤ l.length := h.two_le
  have hr0 : (0 : ℝ) < l.length := by exact_mod_cast (by omega : 0 < l.length)
  have hpi := Real.pi_pos
  have hθ : ∀ a < l.length,
      2 * Real.pi * (a : ℝ) / l.length < 2 * Real.pi * ((a + 1 : ℕ) : ℝ) / l.length := by
    intro a _
    push_cast
    exact div_lt_div_of_pos_right (by nlinarith) hr0
  have hθr : 2 * Real.pi * (l.length : ℝ) / l.length =
      2 * Real.pi * ((0 : ℕ) : ℝ) / l.length + 2 * Real.pi := by
    field_simp
    simp
  obtain ⟨l₀, hl₀⟩ : ∃ l₀ : List C(unitInterval, Circle), l₀ = List.ofFn fun a : Fin l.length =>
      angleArc (2 * Real.pi * ((a : ℕ) : ℝ) / l.length)
        (2 * Real.pi * (((a : ℕ) + 1 : ℕ) : ℝ) / l.length) := ⟨_, rfl⟩
  have h₀ : IsClosedChain l₀ :=
    hl₀ ▸ isClosedChain_angleArc hr2 (fun a => 2 * Real.pi * (a : ℝ) / l.length) hθ hθr
  have hcov : ⋃ c ∈ l₀, range c = univ :=
    hl₀ ▸ iUnion_range_angleArc (fun a => 2 * Real.pi * (a : ℝ) / l.length) hθ hθr
  have hlen : l₀.length = l.length := by rw [hl₀, List.length_ofFn]
  obtain ⟨e, he⟩ := h₀.exists_homeomorph h hlen
  have hmem : ∀ z : Circle, z ∈ ⋃ c ∈ l₀, range c := fun z => hcov ▸ mem_univ z
  refine ⟨fun z => (e ⟨z, hmem z⟩ : X), ?_, ?_, ?_, ?_⟩
  · exact continuous_subtype_val.comp (e.continuous.comp (continuous_id.subtype_mk _))
  · intro z w hzw
    exact congrArg Subtype.val (e.injective (Subtype.ext hzw))
  · ext p
    constructor
    · rintro ⟨z, rfl⟩
      exact (e ⟨z, hmem z⟩).2
    · intro hp
      obtain ⟨⟨z, hz⟩, hzp⟩ := e.surjective ⟨p, hp⟩
      exact ⟨z, congrArg Subtype.val hzp⟩
  · intro i hi s
    have hi₀ : i < l₀.length := hlen.symm ▸ hi
    have harc : l₀[i] s = Circle.exp (2 * Real.pi * ((i : ℝ) + s) / l.length) := by
      have h1 : l₀[i] = angleArc (2 * Real.pi * (i : ℝ) / l.length)
          (2 * Real.pi * ((i + 1 : ℕ) : ℝ) / l.length) := by
        simp only [hl₀, List.getElem_ofFn]
      rw [h1, angleArc_apply]
      congr 1
      push_cast
      field_simp
      ring
    have key := he i hi₀ s (hmem _)
    simp only [harc] at key
    exact key

end Surface
