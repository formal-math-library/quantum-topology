/-
ProjRegular projections of polygonal configurations are stable in continuous families.
-/
import Canon.Lemmas.Reidemeister.EdgeData

/-!
# Stability of regular projections of polygons

In a continuous family of polygonal configurations each of the following holds for all
configurations near a given one as soon as it holds for that one: two projected edges are
disjoint; two consecutive projected edges do not fold back onto each other; an edge is not
vertical.  Together with the persistence of crossings (`Reidemeister.Crosses.eventually`) this
shows that a regular projection stays regular, with the same crossing pairs, the same upper
strands, the same signs and the same order of the crossings along every edge
(`Reidemeister.ProjRegular.eventually`).

The conditions are stated pair by pair (`Reidemeister.PairRegular`), so that they can also be
used at the finitely many times of a slide at which the projection is not regular: there all
pairs of edges but a few are still covered by the lemmas of this file.
-/

open Set Filter Topology Diagram

namespace Reidemeister

/-- The scalar product of two plane vectors, in coordinates. -/
def planeDot (u w : EuclideanSpace ℝ (Fin 2)) : ℝ := u 0 * w 0 + u 1 * w 1

theorem planeDot_self_nonneg (u : EuclideanSpace ℝ (Fin 2)) : 0 ≤ planeDot u u := by
  unfold planeDot; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]

theorem planeDot_self_eq_zero {u : EuclideanSpace ℝ (Fin 2)} (h : planeDot u u = 0) : u = 0 := by
  unfold planeDot at h
  have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  ext i; fin_cases i <;> simp [h0, h1]

theorem planeDot_smul_left (c : ℝ) (u w : EuclideanSpace ℝ (Fin 2)) :
    planeDot (c • u) w = c * planeDot u w := by
  simp [planeDot]; ring

theorem planeDot_smul_right (c : ℝ) (u w : EuclideanSpace ℝ (Fin 2)) :
    planeDot u (c • w) = c * planeDot u w := by
  simp [planeDot]; ring

/-- The scalar product of two plane vectors is continuous. -/
theorem continuous_planeDot :
    Continuous fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
      planeDot p.1 p.2 := by
  unfold planeDot
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 0 := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 1 := PiLp.continuous_apply 2 _ 1
  exact ((h0.comp continuous_fst).mul (h0.comp continuous_snd)).add
    ((h1.comp continuous_fst).mul (h1.comp continuous_snd))

/-- The scalar product of two plane vectors that depend continuously on a parameter is
continuous. -/
theorem continuousAt_planeDot_comp {X : Type*} [TopologicalSpace X]
    {f g : X → EuclideanSpace ℝ (Fin 2)} {x : X} (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun y => planeDot (f y) (g y)) x := by
  have h : ContinuousAt (fun y => (f y, g y)) x := hf.prodMk hg
  exact ContinuousAt.comp (g := fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
    planeDot p.1 p.2) continuous_planeDot.continuousAt h

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (π : E →L[ℝ] EuclideanSpace ℝ (Fin 2)) (z : E →L[ℝ] ℝ)

/-- The double points of the projection that lie on the edges `a` and `b` are accounted for: two
points of these edges (parametrised by the half-open interval) with the same projection are the
same point, or the two points of a crossing of the two edges. -/
def PairRegular (next : ι → ι) (v : ι → E) (a b : ι) : Prop :=
  ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1,
    π (edgePoint next v a s) = π (edgePoint next v b t) → (a = b ∧ s = t) ∨ Crosses π next v a b

/-- The projected edge `a` and the next projected edge do not fold back onto each other: their
directions are independent, or they make an angle of less than a right angle at the common
vertex when the first edge is prolonged. -/
def NoFold (next : ι → ι) (v : ι → E) (a : ι) : Prop :=
  planeDet (pdir π next v a) (pdir π next v (next a)) ≠ 0 ∨
    0 < planeDot (pdir π next v a) (pdir π next v (next a))

variable {π z} {next : ι → ι}

theorem PairRegular.symm {v : ι → E} {a b : ι} (h : PairRegular π next v a b) :
    PairRegular π next v b a := by
  intro s hs t ht hst
  rcases h t ht s hs hst.symm with ⟨rfl, rfl⟩ | hc
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr hc.symm

/-- Crossing edges form a regular pair. -/
theorem Crosses.pairRegular {v : ι → E} {a b : ι} (h : Crosses π next v a b) :
    PairRegular π next v a b := fun _ _ _ _ _ => Or.inr h

/-- Edges with disjoint projections form a regular pair. -/
theorem ProjDisjoint.pairRegular {v : ι → E} {a b : ι} (h : ProjDisjoint π next v a b) :
    PairRegular π next v a b := fun s hs t ht hst =>
  absurd hst (h s ⟨hs.1, hs.2.le⟩ t ⟨ht.1, ht.2.le⟩)

/-- An edge that is not vertical forms a regular pair with itself. -/
theorem pairRegular_self {v : ι → E} {a : ι} (h : pdir π next v a ≠ 0) :
    PairRegular π next v a a := by
  intro s _ t _ hst
  rw [map_edgePoint, map_edgePoint, add_right_inj] at hst
  refine Or.inl ⟨rfl, ?_⟩
  by_contra hne
  apply h
  have : (s - t) • pdir π next v a = 0 := by rw [sub_smul, hst, sub_self]
  exact (smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)

/-- An edge and the next one form a regular pair when they do not fold back. -/
theorem NoFold.pairRegular {v : ι → E} {a : ι} (h : NoFold π next v a) :
    PairRegular π next v a (next a) := by
  intro s hs t ht hst
  exfalso
  rw [map_edgePoint, map_edgePoint] at hst
  -- the start of the next edge is the end of this one
  have hv : π (v (next a)) = π (v a) + pdir π next v a := by rw [pdir]; abel
  rw [hv] at hst
  have key : (s - 1) • pdir π next v a = t • pdir π next v (next a) := by
    have h1 : s • pdir π next v a = pdir π next v a + t • pdir π next v (next a) := by
      have := hst
      rw [add_assoc] at this
      exact add_left_cancel this
    rw [sub_smul, one_smul, h1]; abel
  rcases h with hd | hp
  · -- independent directions: both coefficients vanish
    have h1 := congrArg (fun x => planeDet x (pdir π next v (next a))) key
    simp only [planeDet_smul_left, planeDet_self, mul_zero] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · linarith [hs.2]
    · exact hd h2
  · -- acute angle: the scalar products with the first direction have opposite signs
    have h1 := congrArg (fun x => planeDot x (pdir π next v a)) key
    simp only [planeDot_smul_left] at h1
    have h2 : planeDot (pdir π next v (next a)) (pdir π next v a) =
        planeDot (pdir π next v a) (pdir π next v (next a)) := by
      unfold planeDot; ring
    rw [h2] at h1
    have h3 : 0 < planeDot (pdir π next v a) (pdir π next v a) := by
      rcases (planeDot_self_nonneg (pdir π next v a)).eq_or_lt with h0 | h0
      · exfalso
        have hz := planeDot_self_eq_zero h0.symm
        rw [hz] at hp
        simp [planeDot] at hp
      · exact h0
    nlinarith [hs.2, ht.1]

section Family

variable {X : Type*} [TopologicalSpace X] {v : X → ι → E} {x₀ : X}

/-- Disjointness of two projected edges persists in a continuous family of configurations. -/
theorem ProjDisjoint.eventually (hv : ∀ a, ContinuousAt (fun x => v x a) x₀) {a b : ι}
    (h : ProjDisjoint π next (v x₀) a b) : ∀ᶠ x in 𝓝 x₀, ProjDisjoint π next (v x) a b := by
  have key : ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ᶠ w : X × (ℝ × ℝ) in 𝓝 (x₀, y),
      π (edgePoint next (v w.1) a w.2.1) ≠ π (edgePoint next (v w.1) b w.2.2) := by
    intro y hy
    have hv' : ∀ c, ContinuousAt (fun w : X × (ℝ × ℝ) => v w.1 c) (x₀, y) := fun c =>
      (hv c).fst'
    have hs : ContinuousAt (fun w : X × (ℝ × ℝ) => w.2.1) (x₀, y) :=
      (continuous_fst.comp continuous_snd).continuousAt
    have ht : ContinuousAt (fun w : X × (ℝ × ℝ) => w.2.2) (x₀, y) :=
      (continuous_snd.comp continuous_snd).continuousAt
    have c1 := π.continuous.continuousAt.comp (continuousAt_edgePoint (next := next) hv' a hs)
    have c2 := π.continuous.continuousAt.comp (continuousAt_edgePoint (next := next) hv' b ht)
    have hne : π (edgePoint next (v x₀) a y.1) - π (edgePoint next (v x₀) b y.2) ≠ 0 :=
      sub_ne_zero.mpr (h y.1 hy.1 y.2 hy.2)
    filter_upwards [(c1.sub c2).eventually_ne hne] with w hw
    exact sub_ne_zero.mp hw
  have := (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually (x₀ := x₀)
    (P := fun x (y : ℝ × ℝ) =>
      π (edgePoint next (v x) a y.1) ≠ π (edgePoint next (v x) b y.2)) key
  filter_upwards [this] with x hx s hs t ht
  exact hx (s, t) ⟨hs, ht⟩

/-- The condition that two consecutive projected edges do not fold back persists in a continuous
family of configurations. -/
theorem NoFold.eventually (hv : ∀ a, ContinuousAt (fun x => v x a) x₀) {a : ι}
    (h : NoFold π next (v x₀) a) : ∀ᶠ x in 𝓝 x₀, NoFold π next (v x) a := by
  rcases h with hd | hp
  · filter_upwards [(continuousAt_planeDet_pdir (π := π) (next := next) hv a (next a)).eventually_ne
      hd] with x hx
    exact Or.inl hx
  · have hc := continuousAt_planeDot_comp (continuousAt_pdir (π := π) (next := next) hv a)
      (continuousAt_pdir (π := π) (next := next) hv (next a))
    filter_upwards [hc.eventually (lt_mem_nhds hp)] with x hx
    exact Or.inr hx

/-- Non-verticality of an edge persists in a continuous family of configurations. -/
theorem eventually_pdir_ne_zero (hv : ∀ a, ContinuousAt (fun x => v x a) x₀) {a : ι}
    (h : pdir π next (v x₀) a ≠ 0) : ∀ᶠ x in 𝓝 x₀, pdir π next (v x) a ≠ 0 :=
  (continuousAt_pdir hv a).eventually_ne h

/-- A real function that is continuous at a point where it does not vanish keeps its sign near
that point. -/
theorem eventually_pos_iff_of_ne_zero {f : X → ℝ} (hf : ContinuousAt f x₀) (h : f x₀ ≠ 0) :
    ∀ᶠ x in 𝓝 x₀, (0 < f x ↔ 0 < f x₀) := by
  rcases h.lt_or_gt with h1 | h1
  · filter_upwards [hf.eventually (gt_mem_nhds h1)] with x hx
    exact ⟨fun h2 => absurd h2 (not_lt.mpr hx.le), fun h2 => absurd h2 (not_lt.mpr h1.le)⟩
  · filter_upwards [hf.eventually (lt_mem_nhds h1)] with x hx
    exact ⟨fun _ => h1, fun _ => hx⟩

end Family

/-! ### Consequences of the regularity of single pairs of edges -/

/-- An edge that forms a regular pair with itself is not vertical. -/
theorem PairRegular.pdir_ne_zero {v : ι → E} {a : ι} (h : PairRegular π next v a a) :
    pdir π next v a ≠ 0 := by
  intro h0
  have e : π (edgePoint next v a 0) = π (edgePoint next v a (1 / 2)) := by
    rw [map_edgePoint, map_edgePoint, h0, smul_zero, smul_zero]
  rcases h 0 ⟨le_rfl, zero_lt_one⟩ (1 / 2) ⟨by norm_num, by norm_num⟩ e with ⟨-, h1⟩ | h1
  · norm_num at h1
  · exact not_crosses_self v a h1

/-- An edge never crosses the next edge: the two projected lines meet at the common vertex. -/
theorem not_crosses_next (v : ι → E) (a : ι) : ¬ Crosses π next v a (next a) := by
  intro h
  have e : π (edgePoint next v a 1) = π (edgePoint next v (next a) 0) := by
    rw [edgePoint_one, edgePoint_zero]
  have := (xParam_of_map_edgePoint_eq h.1 e).1
  have h2 := h.2.1.2
  rw [← this] at h2
  exact lt_irrefl _ h2

/-- Projected edges that are disjoint do not cross. -/
theorem ProjDisjoint.not_crosses {v : ι → E} {a b : ι} (h : ProjDisjoint π next v a b) :
    ¬ Crosses π next v a b := fun hc =>
  h _ ⟨hc.2.1.1.le, hc.2.1.2.le⟩ _ ⟨hc.2.2.1.le, hc.2.2.2.le⟩ hc.map_edgePoint_eq

/-- If an edge and the next one form a regular pair, and neither is vertical, then they do not
fold back onto each other. -/
theorem PairRegular.noFold {v : ι → E} {a : ι} (h : PairRegular π next v a (next a))
    (ha0 : pdir π next v a ≠ 0) (hb0 : pdir π next v (next a) ≠ 0) : NoFold π next v a := by
  by_contra hcon
  obtain ⟨hd, hp⟩ := not_or.mp hcon
  replace hd := not_not.mp hd
  replace hp := not_lt.mp hp
  set da := pdir π next v a with hda
  set db := pdir π next v (next a) with hdb
  have hN : 0 < planeDot da da := by
    rcases (planeDot_self_nonneg da).eq_or_lt with h0 | h0
    · exact absurd (planeDot_self_eq_zero h0.symm) ha0
    · exact h0
  -- the two directions are proportional
  have hprop : planeDot da da • db = planeDot da db • da := by
    unfold planeDet at hd
    unfold planeDot
    ext i
    fin_cases i
    · simp
      linear_combination (-(da 1)) * hd
    · simp
      linear_combination (da 0) * hd
  have hneg : planeDot da db < 0 := by
    rcases hp.eq_or_lt with h0 | h0
    · exfalso
      rw [h0, zero_smul] at hprop
      exact hb0 ((smul_eq_zero.mp hprop).resolve_left hN.ne')
    · exact h0
  -- a small piece of the next edge lies on this edge
  set ε := min (1 / (2 * planeDot da da)) (1 / (2 * (-planeDot da db))) with hε
  have hpos : 0 < -planeDot da db := by linarith
  have hε0 : 0 < ε := by
    rw [hε]
    exact lt_min (div_pos one_pos (by linarith)) (div_pos one_pos (by linarith))
  have hε1 : ε * planeDot da da ≤ 1 / 2 := by
    have : ε ≤ 1 / (2 * planeDot da da) := min_le_left _ _
    calc ε * planeDot da da ≤ 1 / (2 * planeDot da da) * planeDot da da :=
          mul_le_mul_of_nonneg_right this hN.le
      _ = 1 / 2 := by field_simp
  have hε2 : ε * (-planeDot da db) ≤ 1 / 2 := by
    have : ε ≤ 1 / (2 * (-planeDot da db)) := min_le_right _ _
    have hne : -planeDot da db ≠ 0 := hpos.ne'
    calc ε * (-planeDot da db) ≤ 1 / (2 * (-planeDot da db)) * (-planeDot da db) :=
          mul_le_mul_of_nonneg_right this hpos.le
      _ = 1 / 2 := by
          generalize -planeDot da db = m at hne
          field_simp
  have e : π (edgePoint next v a (1 + ε * planeDot da db)) =
      π (edgePoint next v (next a) (ε * planeDot da da)) := by
    rw [map_edgePoint, map_edgePoint]
    have hv : π (v (next a)) = π (v a) + da := by rw [hda, pdir]; abel
    rw [hv, add_assoc, add_right_inj, ← hda, ← hdb, add_smul, one_smul, add_right_inj, mul_smul,
      mul_smul, hprop]
  have hs : 1 + ε * planeDot da db ∈ Ico (0 : ℝ) 1 := by
    constructor
    · nlinarith
    · nlinarith
  have ht : ε * planeDot da da ∈ Ico (0 : ℝ) 1 := by
    constructor
    · positivity
    · linarith
  rcases h _ hs _ ht e with ⟨h1, -⟩ | h1
  · apply ha0
    rw [hda, pdir, ← h1, sub_self]
  · exact not_crosses_next v a h1

/-- Two different edges that are not consecutive cross or have disjoint projections, provided
they and their successors form regular pairs. -/
theorem crosses_or_projDisjoint_of_pairRegular {v : ι → E} (hnext : Function.Injective next)
    {a b : ι} (hab : a ≠ b) (h1 : next a ≠ b) (h2 : next b ≠ a)
    (p₁ : PairRegular π next v a b) (p₂ : PairRegular π next v (next a) b)
    (p₃ : PairRegular π next v a (next b)) (p₄ : PairRegular π next v (next a) (next b)) :
    Crosses π next v a b ∨ ProjDisjoint π next v a b := by
  by_cases hc : Crosses π next v a b
  · exact Or.inl hc
  refine Or.inr fun s hs t ht hst => ?_
  rcases hs.2.eq_or_lt with rfl | hs1
  · rw [edgePoint_one, ← edgePoint_zero next v (next a)] at hst
    rcases ht.2.eq_or_lt with rfl | ht1
    · rw [edgePoint_one, ← edgePoint_zero next v (next b)] at hst
      rcases p₄ 0 ⟨le_rfl, zero_lt_one⟩ 0 ⟨le_rfl, zero_lt_one⟩ hst with ⟨e, -⟩ | hcr
      · exact hab (hnext e)
      · have := (xParam_of_map_edgePoint_eq hcr.1 hst).1
        have h0 := hcr.2.1.1
        rw [← this] at h0
        exact lt_irrefl _ h0
    · rcases p₂ 0 ⟨le_rfl, zero_lt_one⟩ t ⟨ht.1, ht1⟩ hst with ⟨e, -⟩ | hcr
      · exact h1 e
      · have := (xParam_of_map_edgePoint_eq hcr.1 hst).1
        have h0 := hcr.2.1.1
        rw [← this] at h0
        exact lt_irrefl _ h0
  · rcases ht.2.eq_or_lt with rfl | ht1
    · rw [edgePoint_one, ← edgePoint_zero next v (next b)] at hst
      rcases p₃ s ⟨hs.1, hs1⟩ 0 ⟨le_rfl, zero_lt_one⟩ hst with ⟨e, -⟩ | hcr
      · exact h2 e.symm
      · have := (xParam_of_map_edgePoint_eq hcr.1 hst).2
        have h0 := hcr.2.2.1
        rw [← this] at h0
        exact lt_irrefl _ h0
    · rcases p₁ s ⟨hs.1, hs1⟩ t ⟨ht.1, ht1⟩ hst with ⟨e, -⟩ | hcr
      · exact hab e
      · exact hc hcr

/-- In a regular projection no edge is vertical. -/
theorem ProjRegular.pdir_ne_zero {v : ι → E} (h : ProjRegular π next v) (a : ι) :
    pdir π next v a ≠ 0 :=
  PairRegular.pdir_ne_zero (h.1 a a)

/-- In a regular projection consecutive edges do not fold back onto each other. -/
theorem ProjRegular.noFold {v : ι → E} (h : ProjRegular π next v) (a : ι) : NoFold π next v a :=
  PairRegular.noFold (h.1 a (next a)) (h.pdir_ne_zero a) (h.pdir_ne_zero (next a))

/-- In a regular projection two different edges that are not consecutive cross or have disjoint
projections. -/
theorem ProjRegular.crosses_or_projDisjoint {v : ι → E} (hnext : Function.Injective next)
    (h : ProjRegular π next v) {a b : ι} (hab : a ≠ b) (h1 : next a ≠ b) (h2 : next b ≠ a) :
    Crosses π next v a b ∨ ProjDisjoint π next v a b :=
  crosses_or_projDisjoint_of_pairRegular hnext hab h1 h2 (h.1 _ _) (h.1 _ _) (h.1 _ _) (h.1 _ _)

/-! ### Stability -/

section Stability

variable {X : Type*} [TopologicalSpace X] {v : X → ι → E} {x₀ : X}

/-- Near a configuration of a continuous family in which the edges `a`, `b` and their successors
form regular pairs, the edges `a` and `b` form a regular pair and cross exactly when they cross
in that configuration. -/
theorem eventually_pairRegular (hnext : Function.Injective next)
    (hv : ∀ a, ContinuousAt (fun x => v x a) x₀) (a b : ι)
    (haa : PairRegular π next (v x₀) a a) (hbb : PairRegular π next (v x₀) b b)
    (hna : PairRegular π next (v x₀) (next a) (next a))
    (hnb : PairRegular π next (v x₀) (next b) (next b))
    (p₁ : PairRegular π next (v x₀) a b) (p₂ : PairRegular π next (v x₀) (next a) b)
    (p₃ : PairRegular π next (v x₀) a (next b))
    (p₄ : PairRegular π next (v x₀) (next a) (next b)) :
    ∀ᶠ x in 𝓝 x₀, PairRegular π next (v x) a b ∧
      (Crosses π next (v x) a b ↔ Crosses π next (v x₀) a b) := by
  by_cases hab : a = b
  · subst hab
    filter_upwards [eventually_pdir_ne_zero hv haa.pdir_ne_zero] with x hx
    exact ⟨pairRegular_self hx, iff_of_false (not_crosses_self _ _) (not_crosses_self _ _)⟩
  by_cases h1 : next a = b
  · subst h1
    filter_upwards [(p₁.noFold haa.pdir_ne_zero hbb.pdir_ne_zero).eventually hv] with x hx
    exact ⟨hx.pairRegular, iff_of_false (not_crosses_next _ _) (not_crosses_next _ _)⟩
  by_cases h2 : next b = a
  · subst h2
    filter_upwards [(p₁.symm.noFold hbb.pdir_ne_zero haa.pdir_ne_zero).eventually hv] with x hx
    exact ⟨hx.pairRegular.symm, iff_of_false (fun hc => not_crosses_next _ _ hc.symm)
      (fun hc => not_crosses_next _ _ hc.symm)⟩
  rcases crosses_or_projDisjoint_of_pairRegular hnext hab h1 h2 p₁ p₂ p₃ p₄ with hc | hd
  · filter_upwards [hc.eventually hv] with x hx
    exact ⟨hx.pairRegular, iff_of_true hx hc⟩
  · filter_upwards [hd.eventually hv] with x hx
    exact ⟨hx.pairRegular, iff_of_false hx.not_crosses hd.not_crosses⟩

/-- Near a configuration of a continuous family, two crossings on one edge that lie at different
points of the edge keep their order. -/
theorem eventually_order (hv : ∀ a, ContinuousAt (fun x => v x a) x₀) (a b c : ι) :
    ∀ᶠ x in 𝓝 x₀, Crosses π next (v x₀) a b → Crosses π next (v x₀) a c →
      xParam π next (v x₀) a b ≠ xParam π next (v x₀) a c →
      (xParam π next (v x) a b < xParam π next (v x) a c ↔
        xParam π next (v x₀) a b < xParam π next (v x₀) a c) := by
  by_cases hb : Crosses π next (v x₀) a b
  swap
  · exact Eventually.of_forall fun x hb' => absurd hb' hb
  by_cases hc : Crosses π next (v x₀) a c
  swap
  · exact Eventually.of_forall fun x _ hc' => absurd hc' hc
  by_cases hne : xParam π next (v x₀) a b = xParam π next (v x₀) a c
  · exact Eventually.of_forall fun x _ _ hne' => absurd hne hne'
  rcases (Ne.lt_or_gt hne) with hlt | hgt
  · filter_upwards [eventually_xParam_lt hv hb.1 hc.1 hlt] with x hx _ _ _
    exact iff_of_true hx hlt
  · filter_upwards [eventually_xParam_lt hv hc.1 hb.1 hgt] with x hx _ _ _
    exact iff_of_false (not_lt.mpr hx.le) (not_lt.mpr hgt.le)

/-- **Stability of the crossing data.**  In a continuous family of configurations, consider a
configuration in which all pairs of edges are regular pairs (three edges may cross at one point).
In all configurations near it all pairs of edges are regular pairs, the same pairs of edges
cross, the crossings have the same signs and the same upper strands, and two crossings on one
edge that lie at different points of the edge keep their order. -/
theorem eventually_of_pairRegular [Finite ι] (hnext : Function.Injective next)
    (hv : ∀ a, ContinuousAt (fun x => v x a) x₀)
    (h : ∀ a b, PairRegular π next (v x₀) a b) :
    ∀ᶠ x in 𝓝 x₀, (∀ a b, PairRegular π next (v x) a b) ∧
      (∀ a b, Crosses π next (v x) a b ↔ Crosses π next (v x₀) a b) ∧
      (∀ a b, Crosses π next (v x₀) a b →
        (0 < planeDet (pdir π next (v x) a) (pdir π next (v x) b) ↔
          0 < planeDet (pdir π next (v x₀) a) (pdir π next (v x₀) b))) ∧
      (∀ a b, Crosses π next (v x₀) a b → gap π z next (v x₀) a b ≠ 0 →
        (0 < gap π z next (v x) a b ↔ 0 < gap π z next (v x₀) a b)) ∧
      ∀ a b c, Crosses π next (v x₀) a b → Crosses π next (v x₀) a c →
        xParam π next (v x₀) a b ≠ xParam π next (v x₀) a c →
        (xParam π next (v x) a b < xParam π next (v x) a c ↔
          xParam π next (v x₀) a b < xParam π next (v x₀) a c) := by
  have e1 : ∀ᶠ x in 𝓝 x₀, ∀ a b, PairRegular π next (v x) a b ∧
      (Crosses π next (v x) a b ↔ Crosses π next (v x₀) a b) :=
    eventually_all.2 fun a => eventually_all.2 fun b =>
      eventually_pairRegular hnext hv a b (h _ _) (h _ _) (h _ _) (h _ _) (h _ _) (h _ _) (h _ _)
        (h _ _)
  have e2 : ∀ᶠ x in 𝓝 x₀, ∀ a b, Crosses π next (v x₀) a b →
      (0 < planeDet (pdir π next (v x) a) (pdir π next (v x) b) ↔
        0 < planeDet (pdir π next (v x₀) a) (pdir π next (v x₀) b)) := by
    refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
    by_cases hc : Crosses π next (v x₀) a b
    · filter_upwards [eventually_pos_iff_of_ne_zero (continuousAt_planeDet_pdir hv a b) hc.1]
        with x hx _
      exact hx
    · exact Eventually.of_forall fun x hc' => absurd hc' hc
  have e3 : ∀ᶠ x in 𝓝 x₀, ∀ a b, Crosses π next (v x₀) a b → gap π z next (v x₀) a b ≠ 0 →
      (0 < gap π z next (v x) a b ↔ 0 < gap π z next (v x₀) a b) := by
    refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
    by_cases hc : Crosses π next (v x₀) a b ∧ gap π z next (v x₀) a b ≠ 0
    · filter_upwards [eventually_pos_iff_of_ne_zero (continuousAt_gap hv hc.1.1) hc.2]
        with x hx _ _
      exact hx
    · exact Eventually.of_forall fun x h1 h2 => absurd ⟨h1, h2⟩ hc
  have e4 : ∀ᶠ x in 𝓝 x₀, ∀ a b c, Crosses π next (v x₀) a b → Crosses π next (v x₀) a c →
      xParam π next (v x₀) a b ≠ xParam π next (v x₀) a c →
      (xParam π next (v x) a b < xParam π next (v x) a c ↔
        xParam π next (v x₀) a b < xParam π next (v x₀) a c) :=
    eventually_all.2 fun a => eventually_all.2 fun b => eventually_all.2 fun c =>
      eventually_order hv a b c
  filter_upwards [e1, e2, e3, e4] with x h1 h2 h3 h4
  exact ⟨fun a b => (h1 a b).1, fun a b => (h1 a b).2, h2, h3, h4⟩

/-- **Stability of regular projections.**  In a continuous family of configurations, all
configurations near a regular one are regular, with the same pairs of crossing edges, the same
signs of the crossings, the same upper strands, and the same order of the crossings along every
edge. -/
theorem ProjRegular.eventually [Finite ι] (hnext : Function.Injective next)
    (hv : ∀ a, ContinuousAt (fun x => v x a) x₀) (h : ProjRegular π next (v x₀)) :
    ∀ᶠ x in 𝓝 x₀, ProjRegular π next (v x) ∧
      (∀ a b, Crosses π next (v x) a b ↔ Crosses π next (v x₀) a b) ∧
      (∀ a b, Crosses π next (v x₀) a b →
        (0 < planeDet (pdir π next (v x) a) (pdir π next (v x) b) ↔
          0 < planeDet (pdir π next (v x₀) a) (pdir π next (v x₀) b))) ∧
      (∀ a b, Crosses π next (v x₀) a b → gap π z next (v x₀) a b ≠ 0 →
        (0 < gap π z next (v x) a b ↔ 0 < gap π z next (v x₀) a b)) ∧
      ∀ a b c, Crosses π next (v x₀) a b → Crosses π next (v x₀) a c →
        (xParam π next (v x) a b < xParam π next (v x) a c ↔
          xParam π next (v x₀) a b < xParam π next (v x₀) a c) := by
  filter_upwards [eventually_of_pairRegular (z := z) hnext hv h.1] with x ⟨h0, h1, h2, h3, h4⟩
  have h4' : ∀ a b c, Crosses π next (v x₀) a b → Crosses π next (v x₀) a c →
      (xParam π next (v x) a b < xParam π next (v x) a c ↔
        xParam π next (v x₀) a b < xParam π next (v x₀) a c) := by
    intro a b c hb hc
    by_cases hbc : b = c
    · subst hbc
      exact iff_of_false (lt_irrefl _) (lt_irrefl _)
    · exact h4 a b c hb hc (h.2 a b c hb hc hbc)
  refine ⟨⟨h0, fun a b c hb hc hbc heq => ?_⟩, h1, h2, h3, h4'⟩
  have hb0 := (h1 a b).1 hb
  have hc0 := (h1 a c).1 hc
  have i1 := h4' a b c hb0 hc0
  have i2 := h4' a c b hc0 hb0
  rw [heq] at i1 i2
  have n1 : ¬ xParam π next (v x₀) a b < xParam π next (v x₀) a c := fun hlt =>
    lt_irrefl _ (i1.2 hlt)
  have n2 : ¬ xParam π next (v x₀) a c < xParam π next (v x₀) a b := fun hlt =>
    lt_irrefl _ (i2.2 hlt)
  exact h.2 a b c hb0 hc0 hbc (le_antisymm (not_lt.mp n2) (not_lt.mp n1))

end Stability

end Reidemeister
