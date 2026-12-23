/-
The orbits of the pairings of a normal surface are its components.
-/
import Canon.Models.Published5.PointNumbering
import Canon.Lemmas.NormalSurface.GluingPieces

/-!
# Orbits are components

Agol, Hass and Thurston count the components of a normal surface as the orbits of its pairings.
This file proves that the count is right.

In one tetrahedron, a disc of the surface is the zero set of a function that is positive on the side
of a given corner.  Every other disc lies on one side.  So the discs that cut off the corner `b` in
a face are the first ones, from `b` on, on both sides of the face at `b`, and they come in the same
order on both (`Published5.exists_nearer`).  Hence a pairing joins two points of one disc, and all
points of one disc on the edges lie in one orbit.  Discs that meet in a glued face have a point on
an edge in common.  So the discs whose points lie in a given orbit form a closed subset of the
surface, and so do the others, whence a component of the surface stays in one orbit.

## Main results

* `Published5.num_place_eq_iff`: the numbering is a numbering of the points of the surface.
* `Published5.exists_equiv_points`: orbits are components.
-/

open NormalSurface NormalSurfaces Set

open TetrahedralGluing (relabelPoint)

namespace Published5

/-- A continuous function without zeros on a preconnected set is positive there if it is positive
somewhere. -/
theorem pos_of_isPreconnected {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsPreconnected K)
    {f : X → ℝ} (hf : Continuous f) (h0 : ∀ y ∈ K, f y ≠ 0) {x y : X} (hx : x ∈ K) (hy : y ∈ K)
    (h : 0 < f x) : 0 < f y := by
  by_contra h'
  obtain ⟨z, hz, hz'⟩ := hK.intermediate_value hy hx hf.continuousOn ⟨not_lt.1 h', h.le⟩
  exact h0 z hz hz'

/-- A normal disc is the zero set of a continuous function that is positive on the faces on the one
side of it, that of the corner `b`, and negative on those on the other. -/
theorem exists_sideFunction {P : Finset (Fin 4)} {D : Set (stdSimplex ℝ (Fin 4))}
    (h : IsDiscSeparating P D) (b : Fin 4) :
    ∃ f : stdSimplex ℝ (Fin 4) → ℝ, Continuous f ∧ D = {y | f y = 0} ∧
      (∀ y : stdSimplex ℝ (Fin 4), (∀ i, (y : Fin 4 → ℝ) i ≠ 0 → (i ∈ P ↔ b ∈ P)) → 0 < f y) ∧
      ∀ y : stdSimplex ℝ (Fin 4), (∀ i, (y : Fin 4 → ℝ) i ≠ 0 → (i ∈ P ↔ b ∉ P)) → f y < 0 := by
  obtain ⟨φ, c, hφ, hneg, hpos, rfl⟩ := h
  have hsym : ∀ y i, (φ.symm y : Fin 4 → ℝ) i = 0 ↔ (y : Fin 4 → ℝ) i = 0 := fun y i => by
    rw [← hφ, φ.apply_symm_apply]
  have hlt : ∀ c : Fin 4 → ℝ, ∀ x : stdSimplex ℝ (Fin 4),
      (∀ i, (x : Fin 4 → ℝ) i ≠ 0 → 0 < c i) → 0 < affineValue c x := by
    intro c x hx
    obtain ⟨i, hi⟩ : ∃ i, (x : Fin 4 → ℝ) i ≠ 0 := by
      by_contra h0
      push Not at h0
      have := coord_sum x
      simp [h0] at this
    refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ i, mul_pos (hx i hi)
      ((coord_nonneg x i).lt_of_ne' hi)⟩
    by_cases hj : (x : Fin 4 → ℝ) j = 0
    · simp [hj]
    · exact mul_nonneg (hx j hj).le (coord_nonneg x j)
  have hnegv : ∀ x, affineValue (-c) x = - affineValue c x := fun x => by
    simp [affineValue, Finset.sum_neg_distrib]
  have hD : φ '' {x | affineValue c x = 0} = {y | affineValue c (φ.symm y) = 0} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · exact fun hy => ⟨φ.symm y, hy, φ.apply_symm_apply y⟩
  have hcont : Continuous fun y => affineValue c (φ.symm y) :=
    (continuous_affineValue c).comp φ.symm.continuous
  by_cases hb : b ∈ P
  · refine ⟨fun y => - affineValue c (φ.symm y), hcont.neg, by simp [hD], fun y hy => ?_,
      fun y hy => ?_⟩
    · change 0 < - affineValue c (φ.symm y)
      rw [← hnegv]
      refine hlt _ _ fun i hi => ?_
      have := hneg i ((hy i (mt (hsym y i).2 hi)).2 hb)
      simpa using this
    · have := hlt c (φ.symm y) fun i hi => hpos i fun h => (hy i (mt (hsym y i).2 hi)).1 h hb
      linarith
  · refine ⟨fun y => affineValue c (φ.symm y), hcont, hD, fun y hy => ?_, fun y hy => ?_⟩
    · exact hlt c _ fun i hi => hpos i fun h => hb ((hy i (mt (hsym y i).2 hi)).1 h)
    · have := hlt (-c) (φ.symm y) fun i hi => by
        have := hneg i ((hy i (mt (hsym y i).2 hi)).2 hb)
        simpa using this
      rw [hnegv] at this
      linarith

/-- The part of a normal disc in a face of the tetrahedron, or all of it, is connected. -/
theorem isPreconnected_disc_inter {P : Finset (Fin 4)} {D : Set (stdSimplex ℝ (Fin 4))}
    (h : IsDiscSeparating P D) (F : Finset (Fin 4)) :
    IsPreconnected (D ∩ {y | ∀ i ∈ F, (y : Fin 4 → ℝ) i = 0}) := by
  obtain ⟨φ, c, hφ, -, -, rfl⟩ := h
  have h1 : φ '' {x | affineValue c x = 0} ∩ {y | ∀ i ∈ F, (y : Fin 4 → ℝ) i = 0} =
      φ '' {x | affineValue c x = 0 ∧ ∀ i ∈ F, (x : Fin 4 → ℝ) i = 0} := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact ⟨x, ⟨hx, fun i hi => (hφ x i).1 (hy i hi)⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, fun i hi => (hφ x i).2 (hx' i hi)⟩
  rw [h1]
  refine IsPreconnected.image ?_ _ φ.continuous.continuousOn
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  refine Convex.isPreconnected ?_
  rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩ _ ⟨y, ⟨hy, hy'⟩, rfl⟩ s t hs ht hst
  have hmem : s • (x : Fin 4 → ℝ) + t • (y : Fin 4 → ℝ) ∈ stdSimplex ℝ (Fin 4) :=
    convex_stdSimplex ℝ (Fin 4) x.2 y.2 hs ht hst
  refine ⟨⟨_, hmem⟩, ⟨?_, fun i hi => ?_⟩, rfl⟩
  · have h2 : affineValue c ⟨_, hmem⟩ = s * affineValue c x + t * affineValue c y := by
      simp only [affineValue, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change c i * (s * (x : Fin 4 → ℝ) i + t * (y : Fin 4 → ℝ) i) = _
      ring
    rw [h2, hx, hy]
    simp
  · change s * (x : Fin 4 → ℝ) i + t * (y : Fin 4 → ℝ) i = 0
    simp [hx' i hi, hy' i hi]

/-- A part of an edge given by an interval of coordinates is connected. -/
theorem isPreconnected_edge_inter (b c : Fin 4) {s : Set ℝ} (hs : Convex ℝ s) :
    IsPreconnected {w : stdSimplex ℝ (Fin 4) | w ∈ edgeOf b c ∧ (w : Fin 4 → ℝ) b ∈ s} := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  refine Convex.isPreconnected ?_
  rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩ _ ⟨y, ⟨hy, hy'⟩, rfl⟩ r t hr ht hrt
  have hmem : r • (x : Fin 4 → ℝ) + t • (y : Fin 4 → ℝ) ∈ stdSimplex ℝ (Fin 4) :=
    convex_stdSimplex ℝ (Fin 4) x.2 y.2 hr ht hrt
  refine ⟨⟨_, hmem⟩, ⟨fun i hib hic => ?_, ?_⟩, rfl⟩
  · change r * (x : Fin 4 → ℝ) i + t * (y : Fin 4 → ℝ) i = 0
    rw [hx i hib hic, hy i hib hic]
    simp
  · exact hs hx' hy' hr ht hrt

/-- A disc meets an edge in one point at most. -/
theorem eq_of_mem_disc {P : Finset (Fin 4)} {D : Set (stdSimplex ℝ (Fin 4))}
    (h : IsDiscSeparating P D) {b c : Fin 4} (hbc : b ≠ c) {y z : stdSimplex ℝ (Fin 4)}
    (hy : y ∈ D) (hy' : y ∈ edgeOf b c) (hz : z ∈ D) (hz' : z ∈ edgeOf b c) : y = z := by
  have hP := (h.inter_edgeOf_nonempty_iff hbc).1 ⟨y, hy, hy'⟩
  have hn : IsNormalDisc D := by
    by_cases hb : b ∈ P
    · exact h.isNormalDisc ⟨b, hb⟩ fun e => hP.1 hb (e ▸ Finset.mem_univ c)
    · exact h.isNormalDisc ⟨c, not_not.1 (mt hP.2 hb)⟩ fun e => hb (e ▸ Finset.mem_univ b)
  exact hn.inter_edgeOf_subsingleton hbc ⟨hy, hy'⟩ ⟨hz, hz'⟩

/-- Along an edge that a disc crosses, the points nearer to the corner `b` lie on its side. -/
theorem side_of_lt {P : Finset (Fin 4)} {D : Set (stdSimplex ℝ (Fin 4))}
    (h : IsDiscSeparating P D) {b c : Fin 4} (hbc : b ≠ c) (hP : b ∈ P ↔ c ∉ P)
    {f : stdSimplex ℝ (Fin 4) → ℝ} (hf : Continuous f) (hD : D = {y | f y = 0})
    (h1 : ∀ y : stdSimplex ℝ (Fin 4), (∀ i, (y : Fin 4 → ℝ) i ≠ 0 → (i ∈ P ↔ b ∈ P)) → 0 < f y)
    (h2 : ∀ y : stdSimplex ℝ (Fin 4), (∀ i, (y : Fin 4 → ℝ) i ≠ 0 → (i ∈ P ↔ b ∉ P)) → f y < 0)
    {e z : stdSimplex ℝ (Fin 4)} (he : e ∈ D) (he' : e ∈ edgeOf b c) (hz : z ∈ edgeOf b c) :
    ((e : Fin 4 → ℝ) b < (z : Fin 4 → ℝ) b → 0 < f z) ∧
      ((z : Fin 4 → ℝ) b < (e : Fin 4 → ℝ) b → f z < 0) := by
  have hzero : ∀ w, w ∈ edgeOf b c → f w = 0 → w = e := fun w hw hw0 =>
    eq_of_mem_disc h hbc (hD ▸ hw0) hw he he'
  have hcorner : ∀ a i, (cornerPoint a : Fin 4 → ℝ) i ≠ 0 → i = a := fun a i hi => by
    by_contra hia
    exact hi (by rw [cornerPoint_apply, Pi.single_eq_of_ne hia])
  constructor
  · intro hlt
    refine pos_of_isPreconnected (isPreconnected_edge_inter b c (convex_Ioi ((e : Fin 4 → ℝ) b))) hf
      (fun w hw hw0 => ?_) (x := cornerPoint b) ⟨fun i hib _ => ?_, ?_⟩ ⟨hz, hlt⟩
      (h1 _ fun i hi => ?_)
    · have := hzero w hw.1 hw0
      subst this
      exact lt_irrefl _ (mem_Ioi.1 hw.2)
    · rw [cornerPoint_apply, Pi.single_eq_of_ne hib]
    · rw [cornerPoint_apply, Pi.single_eq_same]
      exact hlt.trans_le (coord_le_one z b)
    · rw [hcorner b i hi]
  · intro hlt
    have := pos_of_isPreconnected (isPreconnected_edge_inter b c (convex_Iio ((e : Fin 4 → ℝ) b)))
      hf.neg (fun w hw hw0 => ?_) (x := cornerPoint c) ⟨fun i _ hic => ?_, ?_⟩ ⟨hz, hlt⟩ ?_
    · exact neg_pos.1 this
    · have := hzero w hw.1 (neg_eq_zero.1 hw0)
      subst this
      exact lt_irrefl _ (mem_Iio.1 hw.2)
    · rw [cornerPoint_apply, Pi.single_eq_of_ne hic]
    · rw [cornerPoint_apply, Pi.single_eq_of_ne hbc]
      exact (coord_nonneg z b).trans_lt hlt
    · exact neg_pos.2 (h2 (cornerPoint c) fun i hi => by
        rw [hcorner c i hi]
        tauto)

section Tetrahedron

variable {ι : Type*} {P : ι → Finset (Fin 4)} {D : ι → Set (stdSimplex ℝ (Fin 4))}

/-- If two discs cross one side of a face and the one farther from the corner `b` cuts off `b`
there, then so does the nearer one, and it is the nearer one on the other side at `b` too. -/
theorem exists_nearer (hD : ∀ p, IsDiscSeparating (P p) (D p))
    (hdis : Pairwise fun p q => Disjoint (D p) (D q)) {b c d : Fin 4} (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) {p q : ι} {y z w : stdSimplex ℝ (Fin 4)} (hy : y ∈ D p) (hy' : y ∈ edgeOf b c)
    (hz : z ∈ D p) (hz' : z ∈ edgeOf b d) (hw : w ∈ D q) (hw' : w ∈ edgeOf b c)
    (hlt : (y : Fin 4 → ℝ) b < (w : Fin 4 → ℝ) b) :
    ∃ v ∈ D q, v ∈ edgeOf b d ∧ (z : Fin 4 → ℝ) b < (v : Fin 4 → ℝ) b := by
  have hpc := ((hD p).inter_edgeOf_nonempty_iff hbc).1 ⟨y, hy, hy'⟩
  have hpd := ((hD p).inter_edgeOf_nonempty_iff hbd).1 ⟨z, hz, hz'⟩
  have hqc := ((hD q).inter_edgeOf_nonempty_iff hbc).1 ⟨w, hw, hw'⟩
  obtain ⟨f, hf, hDf, h1, h2⟩ := exists_sideFunction (hD p) b
  have hfw : 0 < f w := (side_of_lt (hD p) hbc hpc hf hDf h1 h2 hy hy' hw').1 hlt
  have hpq : p ≠ q := fun e => by
    subst e
    rw [hDf] at hw
    exact hfw.ne' hw
  have hpos : ∀ v ∈ D q, 0 < f v := fun v hv => by
    refine pos_of_isPreconnected (K := D q) ?_ hf (fun u hu hu0 => ?_) hw hv hfw
    · simpa using isPreconnected_disc_inter (hD q) ∅
    · exact (hdis hpq).le_bot ⟨hDf ▸ hu0, hu⟩
  have hqd : b ∈ P q ↔ d ∉ P q := by
    by_contra hqd
    obtain ⟨v, hv, hv'⟩ := ((hD q).inter_edgeOf_nonempty_iff hcd).2 (by tauto)
    refine (hpos v hv).not_gt (h2 v fun i hi => ?_)
    have : i = c ∨ i = d := by
      by_contra hi'
      push Not at hi'
      exact hi (hv' i hi'.1 hi'.2)
    rcases this with rfl | rfl <;> tauto
  obtain ⟨v, hv, hv'⟩ := ((hD q).inter_edgeOf_nonempty_iff hbd).2 hqd
  refine ⟨v, hv, hv', ?_⟩
  by_contra hle
  rcases (not_lt.1 hle).lt_or_eq with h | h
  · exact (hpos v hv).not_gt ((side_of_lt (hD p) hbd hpd hf hDf h1 h2 hz hz' hv').2 h)
  · have : v = z := by
      rw [eq_edgePoint_of_mem hbd hv', eq_edgePoint_of_mem hbd hz']
      simp only [h]
    subst this
    exact (hdis hpq).le_bot ⟨hz, hv⟩

/-- The place of the point `y` on the edge from the corner `i` to the corner `j`: the number of
points of the set `A` on this edge that are nearer to `i`. -/
noncomputable def place (A : Set (stdSimplex ℝ (Fin 4))) (i j : Fin 4)
    (y : stdSimplex ℝ (Fin 4)) : ℕ :=
  {z | (z ∈ A ∧ z ∈ edgeOf i j) ∧ (y : Fin 4 → ℝ) i < (z : Fin 4 → ℝ) i}.ncard

/-- A point of an edge is determined by its coordinate at one end. -/
theorem eq_of_edge {i j : Fin 4} (hij : i ≠ j) {y z : stdSimplex ℝ (Fin 4)} (hy : y ∈ edgeOf i j)
    (hz : z ∈ edgeOf i j) (h : (y : Fin 4 → ℝ) i = (z : Fin 4 → ℝ) i) : y = z := by
  rw [eq_edgePoint_of_mem hij hy, eq_edgePoint_of_mem hij hz]
  simp only [h]

/-- In a finite set of points with different values, every number less than that of the points is
the number of points with greater values than some point, and of one only. -/
theorem exists_rank {X : Type*} {F : Set X} (hF : F.Finite) {g : X → ℝ} (hg : InjOn g F) :
    (∀ y ∈ F, {z | z ∈ F ∧ g y < g z}.ncard < F.ncard) ∧
      (∀ y ∈ F, ∀ y' ∈ F, {z | z ∈ F ∧ g y < g z}.ncard = {z | z ∈ F ∧ g y' < g z}.ncard →
        y = y') ∧
      ∀ m < F.ncard, ∃ y ∈ F, {z | z ∈ F ∧ g y < g z}.ncard = m := by
  have h1 : ∀ y ∈ F, {z | z ∈ F ∧ g y < g z}.ncard < F.ncard := fun y hy =>
    ncard_lt_ncard ⟨fun z hz => hz.1, fun h => lt_irrefl _ (h hy).2⟩ hF
  have h2 : ∀ y ∈ F, ∀ y' ∈ F, g y < g y' →
      {z | z ∈ F ∧ g y' < g z}.ncard < {z | z ∈ F ∧ g y < g z}.ncard := fun y _ y' hy' h =>
    ncard_lt_ncard ⟨fun z hz => ⟨hz.1, h.trans hz.2⟩, fun h' => lt_irrefl _ (h' ⟨hy', h⟩).2⟩
      (hF.subset fun z hz => hz.1)
  have h3 : ∀ y ∈ F, ∀ y' ∈ F,
      {z | z ∈ F ∧ g y < g z}.ncard = {z | z ∈ F ∧ g y' < g z}.ncard → y = y' := by
    intro y hy y' hy' h
    rcases lt_trichotomy (g y) (g y') with hlt | heq | hlt
    · exact absurd h (h2 y hy y' hy' hlt).ne'
    · exact hg hy hy' heq
    · exact absurd h (h2 y' hy' y hy hlt).ne
  refine ⟨h1, h3, fun m hm => ?_⟩
  obtain ⟨y, hy, h⟩ := surj_on_of_inj_on_of_ncard_le (s := F) (t := Iio F.ncard)
    (fun y _ => {z | z ∈ F ∧ g y < g z}.ncard) h1 (fun y y' hy hy' => h3 y hy y' hy')
    (by rw [← Nat.card_coe_set_eq]; simp) (finite_Iio _) m hm
  exact ⟨y, hy, h.symm⟩

/-- The discs that cross an edge correspond to the points on it. -/
theorem ncard_edge (hD : ∀ p, IsDiscSeparating (P p) (D p))
    (hdis : Pairwise fun p q => Disjoint (D p) (D q)) {i j : Fin 4} (hij : i ≠ j)
    (h : stdSimplex ℝ (Fin 4) → Prop) :
    {z | (z ∈ ⋃ p, D p ∧ z ∈ edgeOf i j) ∧ h z}.ncard =
      {q | ∃ w ∈ D q, w ∈ edgeOf i j ∧ h w}.ncard := by
  symm
  refine ncard_congr (fun q hq => hq.choose) (fun q hq => ?_) (fun q q' hq hq' he => ?_)
    fun z hz => ?_
  · exact ⟨⟨mem_iUnion.2 ⟨q, hq.choose_spec.1⟩, hq.choose_spec.2.1⟩, hq.choose_spec.2.2⟩
  · by_contra hne
    exact (hdis hne).le_bot ⟨hq.choose_spec.1, he ▸ hq'.choose_spec.1⟩
  · obtain ⟨⟨hz, hz'⟩, hh⟩ := hz
    obtain ⟨q, hq⟩ := mem_iUnion.1 hz
    have hq' : ∃ w ∈ D q, w ∈ edgeOf i j ∧ h w := ⟨z, hq, hz', hh⟩
    exact ⟨q, hq', eq_of_mem_disc (hD q) hij hq'.choose_spec.1 hq'.choose_spec.2.1 hq hz'⟩

/-- A disc that cuts off the corner `b` in a face has the same place on the two sides at `b`. -/
theorem place_eq (hD : ∀ p, IsDiscSeparating (P p) (D p))
    (hdis : Pairwise fun p q => Disjoint (D p) (D q)) {b c d : Fin 4} (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) {p : ι} {y z : stdSimplex ℝ (Fin 4)} (hy : y ∈ D p) (hy' : y ∈ edgeOf b c)
    (hz : z ∈ D p) (hz' : z ∈ edgeOf b d) : place (⋃ p, D p) b c y = place (⋃ p, D p) b d z := by
  rw [place, place, ncard_edge hD hdis hbc, ncard_edge hD hdis hbd]
  congr 1
  ext q
  constructor
  · rintro ⟨w, hw, hw', hlt⟩
    obtain ⟨v, hv⟩ := exists_nearer hD hdis hbc hbd hcd hy hy' hz hz' hw hw' hlt
    exact ⟨v, hv⟩
  · rintro ⟨w, hw, hw', hlt⟩
    obtain ⟨v, hv⟩ := exists_nearer hD hdis hbd hbc hcd.symm hz hz' hy hy' hw hw' hlt
    exact ⟨v, hv⟩

variable [Finite ι]

/-- The discs that cut off the corner `b` in a face are the first ones on a side at `b`. -/
theorem place_lt_iff (hD : ∀ p, IsDiscSeparating (P p) (D p))
    (hdis : Pairwise fun p q => Disjoint (D p) (D q)) {b c d : Fin 4} (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) {p : ι} {y : stdSimplex ℝ (Fin 4)} (hy : y ∈ D p) (hy' : y ∈ edgeOf b c) :
    place (⋃ p, D p) b c y < {q | (b ∈ P q ↔ c ∉ P q) ∧ (b ∈ P q ↔ d ∉ P q)}.ncard ↔
      ∃ z ∈ D p, z ∈ edgeOf b d := by
  have hc := fun q => (hD q).inter_edgeOf_nonempty_iff hbc
  have hd := fun q => (hD q).inter_edgeOf_nonempty_iff hbd
  rw [place, ncard_edge hD hdis hbc]
  constructor
  · intro hlt
    by_contra hno
    refine hlt.not_ge (ncard_le_ncard (fun q hq => ?_) (toFinite _))
    obtain ⟨w, hw, hw'⟩ := (hc q).2 hq.1
    obtain ⟨v, hv, hv'⟩ := (hd q).2 hq.2
    refine ⟨w, hw, hw', ?_⟩
    by_contra hle
    rcases (not_lt.1 hle).lt_or_eq with h | h
    · obtain ⟨u, hu, hu', -⟩ := exists_nearer hD hdis hbc hbd hcd hw hw' hv hv' hy hy' h
      exact hno ⟨u, hu, hu'⟩
    · have := eq_of_edge hbc hw' hy' h
      subst this
      by_cases hpq : p = q
      · subst hpq
        exact hno ⟨v, hv, hv'⟩
      · exact (hdis hpq).le_bot ⟨hy, hw⟩
  · rintro ⟨z, hz, hz'⟩
    refine ncard_lt_ncard ⟨fun q hq => ?_, fun h => ?_⟩ (toFinite _)
    · obtain ⟨w, hw, hw', hlt⟩ := hq
      obtain ⟨v, hv, hv', -⟩ := exists_nearer hD hdis hbc hbd hcd hy hy' hz hz' hw hw' hlt
      exact ⟨(hc q).1 ⟨w, hw, hw'⟩, (hd q).1 ⟨v, hv, hv'⟩⟩
    · obtain ⟨w, hw, hw', hlt⟩ := h ⟨(hc p).1 ⟨y, hy, hy'⟩, (hd p).1 ⟨z, hz, hz'⟩⟩
      exact hlt.ne (congrArg (fun y : stdSimplex ℝ (Fin 4) => (y : Fin 4 → ℝ) b)
        (eq_of_mem_disc (hD p) hbc hy hy' hw hw'))

end Tetrahedron

/-! ### The points on the edges of the triangulation -/

variable {n : ℕ}

/-- The discs of the types that satisfy a condition are counted by their coordinates. -/
theorem ncard_types (x : Fin n × Fin 7 → ℕ) (t : Fin n) (h : Fin 7 → Prop) [DecidablePred h] :
    {q : Σ k : Fin 7, Fin (x (t, k)) | h q.1}.ncard = ∑ k with h k, x (t, k) := by
  have : {q : Σ k : Fin 7, Fin (x (t, k)) | h q.1} =
      ((Finset.univ.filter h).sigma fun k => (Finset.univ : Finset (Fin (x (t, k))))) := by
    ext q
    simp
  rw [this, ncard_coe_finset, Finset.card_sigma]
  simp

/-- The discs that separate two corners are as many as the points between these. -/
theorem ncard_separating (x : Fin n × Fin 7 → ℕ) (t : Fin n) (i j : Fin 4) :
    {q : Σ k : Fin 7, Fin (x (t, k)) | i ∈ discSide q.1 ↔ j ∉ discSide q.1}.ncard =
      edgePoints x t i j := by
  rw [ncard_types x t fun k => (i ∈ discSide k ↔ j ∉ discSide k), edgePoints]
  refine Finset.sum_congr (Finset.filter_congr fun k _ => ?_) fun _ _ => rfl
  tauto

/-- The types of discs with an arc that cuts off the corner `b` in the face opposite to `a`. -/
theorem filter_arcs : ∀ a b c d : Fin 4, [a, b, c, d].Nodup →
    (Finset.univ.filter fun k : Fin 7 =>
      (b ∈ discSide k ↔ c ∉ discSide k) ∧ (b ∈ discSide k ↔ d ∉ discSide k)) =
      insert (b.castLE (by norm_num)) (Finset.univ.filter fun k : Fin 7 =>
        4 ≤ k.val ∧ (a ∈ discSide k ↔ b ∈ discSide k)) := by
  decide

/-- The discs with an arc that cuts off the corner `b` in a face are as many as these arcs. -/
theorem ncard_cutting (x : Fin n × Fin 7 → ℕ) (t : Fin n) {a b c d : Fin 4}
    (h : [a, b, c, d].Nodup) :
    {q : Σ k : Fin 7, Fin (x (t, k)) | (b ∈ discSide q.1 ↔ c ∉ discSide q.1) ∧
      (b ∈ discSide q.1 ↔ d ∉ discSide q.1)}.ncard = arcsAt x t a b := by
  rw [ncard_types x t fun k => (b ∈ discSide k ↔ c ∉ discSide k) ∧
    (b ∈ discSide k ↔ d ∉ discSide k), filter_arcs a b c d h, Finset.sum_insert ?_, arcsAt]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castLE, not_and]
  intro h4
  have := b.isLt
  omega

/-- The part of a subset of the glued space in a tetrahedron. -/
def part {G : PartialGluing n} (S : Set G.space) (t : Fin n) : Set (stdSimplex ℝ (Fin 4)) :=
  {y | Quot.mk G.Glued ⟨t, y⟩ ∈ S}

/-- The points in which the surface `S` meets the edge of the tetrahedron `t` from the corner `i`
to the corner `j`, with the place `m`: there is one at most. -/
def pointsAt {G : PartialGluing n} (S : Set G.space) (q : Fin n × Fin 4 × Fin 4 × ℕ) :
    Set G.space :=
  {w | ∃ y ∈ part S q.1, y ∈ edgeOf q.2.1 q.2.2.1 ∧ q.2.1 ≠ q.2.2.1 ∧
    place (part S q.1) q.2.1 q.2.2.1 y = q.2.2.2 ∧ w = Quot.mk G.Glued ⟨q.1, y⟩}

section Surface

variable {G : PartialGluing n} {S : Set G.space} {x : Fin n × Fin 7 → ℕ}

/-- An edge has as many points of the surface as the coordinates say. -/
theorem ncard_edge_part (hS : HasNormalCoordinates G S x) (t : Fin n) {i j : Fin 4} (hij : i ≠ j) :
    {z | z ∈ part S t ∧ z ∈ edgeOf i j}.ncard = edgePoints x t i j ∧
      {z | z ∈ part S t ∧ z ∈ edgeOf i j}.Finite := by
  obtain ⟨D, hD, hdis, hDS⟩ := hS t
  have h1 := ncard_edge hD hdis hij fun _ => True
  have h2 : {q | ∃ w ∈ D q, w ∈ edgeOf i j ∧ True} =
      {q | i ∈ discSide q.1 ↔ j ∉ discSide q.1} := by
    ext q
    rw [mem_ofPred_eq, mem_ofPred_eq, ← (hD q).inter_edgeOf_nonempty_iff hij]
    simp [Set.Nonempty]
  have hpart : part S t = ⋃ p, D p := hDS
  rw [hpart]
  simp only [and_true] at h1
  refine ⟨h1.trans ?_, ?_⟩
  · rw [← ncard_separating, ← h2]
    simp
  · have : {z | z ∈ ⋃ p, D p ∧ z ∈ edgeOf i j} ⊆ ⋃ p, (D p ∩ edgeOf i j) := by
      rintro z ⟨hz, hz'⟩
      obtain ⟨p, hp⟩ := mem_iUnion.1 hz
      exact mem_iUnion.2 ⟨p, hp, hz'⟩
    exact (finite_iUnion fun p => Set.Subsingleton.finite fun y hy z hz =>
      eq_of_mem_disc (hD p) hij hy.1 hy.2 hz.1 hz.2).subset this

/-- Along an edge from the one end and from the other. -/
theorem place_add_place (hS : HasNormalCoordinates G S x) (t : Fin n) {i j : Fin 4} (hij : i ≠ j)
    {y : stdSimplex ℝ (Fin 4)} (hy : y ∈ part S t) (hy' : y ∈ edgeOf i j) :
    place (part S t) i j y + place (part S t) j i y + 1 = edgePoints x t i j := by
  obtain ⟨hc, hf⟩ := ncard_edge_part hS t hij
  have hcomm : edgeOf j i = edgeOf i j := by
    ext z
    simp only [edgeOf, mem_ofPred_eq]
    tauto
  have hsum : ∀ z ∈ edgeOf i j, (z : Fin 4 → ℝ) i + (z : Fin 4 → ℝ) j = 1 := fun z hz => by
    rw [eq_edgePoint_of_mem hij hz, edgePoint_apply_left hij, edgePoint_apply_right hij]
    ring
  let A := {z | (z ∈ part S t ∧ z ∈ edgeOf i j) ∧ (y : Fin 4 → ℝ) i < (z : Fin 4 → ℝ) i}
  let B := {z | (z ∈ part S t ∧ z ∈ edgeOf i j) ∧ (z : Fin 4 → ℝ) i < (y : Fin 4 → ℝ) i}
  have hA : A.Finite := hf.subset fun z hz => hz.1
  have hB : B.Finite := hf.subset fun z hz => hz.1
  have hBj : place (part S t) j i y = B.ncard := by
    rw [place, hcomm]
    congr 1
    ext z
    refine and_congr_right fun hz => ?_
    have h1 := hsum z hz.2
    have h2 := hsum y hy'
    constructor <;> intro h <;> linarith
  have hdis : Disjoint A B := Set.disjoint_left.2 fun z hz hz' => hz.2.not_gt hz'.2
  have hyAB : y ∉ A ∪ B := fun h => h.elim (fun h => lt_irrefl _ h.2) fun h => lt_irrefl _ h.2
  have hU : {z | z ∈ part S t ∧ z ∈ edgeOf i j} = insert y (A ∪ B) := by
    ext z
    constructor
    · intro hz
      rcases lt_trichotomy ((y : Fin 4 → ℝ) i) ((z : Fin 4 → ℝ) i) with h | h | h
      · exact Or.inr (Or.inl ⟨hz, h⟩)
      · exact Or.inl (eq_of_edge hij hz.2 hy' h.symm)
      · exact Or.inr (Or.inr ⟨hz, h⟩)
    · rintro (rfl | h | h)
      · exact ⟨hy, hy'⟩
      · exact h.1
      · exact h.1
  rw [← hc, hU, ncard_insert_of_notMem hyAB (hA.union hB), ncard_union_eq hdis hA hB, hBj]
  rfl

/-- The place of a point does not change when it is looked at through a glued face. -/
theorem place_relabel {t : Fin n} {a : Fin 4} {u : Fin n × Fin 4} {σ : Equiv.Perm (Fin 4)}
    (h : G.pairing (t, a) = some (u, σ)) {i j : Fin 4} (hi : i ≠ a) (hj : j ≠ a)
    (y : stdSimplex ℝ (Fin 4)) :
    place (part S u.1) (σ i) (σ j) (relabelPoint σ⁻¹ y) = place (part S t) i j y := by
  have hinj : Function.Injective (relabelPoint σ⁻¹) := fun y z h => by
    apply Subtype.ext
    funext c
    have h' : (relabelPoint σ⁻¹ y : Fin 4 → ℝ) (σ c) = (relabelPoint σ⁻¹ z : Fin 4 → ℝ) (σ c) := by
      rw [h]
    have h'' : (y : Fin 4 → ℝ) c = (z : Fin 4 → ℝ) c := by simpa using h'
    exact h''
  rw [place, place, ← ncard_image_of_injective
    {z | (z ∈ part S t ∧ z ∈ edgeOf i j) ∧ (y : Fin 4 → ℝ) i < (z : Fin 4 → ℝ) i} hinj]
  congr 1
  ext z
  constructor
  · rintro ⟨⟨hz, hz'⟩, hlt⟩
    have hz0 : (z : Fin 4 → ℝ) (σ a) = 0 :=
      hz' _ (σ.injective.ne hi.symm) (σ.injective.ne hj.symm)
    refine ⟨relabelPoint σ z, ⟨⟨?_, fun c hci hcj => ?_⟩, ?_⟩, ?_⟩
    · have : Quot.mk G.Glued ⟨t, relabelPoint σ z⟩ = Quot.mk G.Glued ⟨u.1, z⟩ :=
        Quot.sound ⟨a, u, σ, h, hz0, rfl, fun c => rfl⟩
      change Quot.mk G.Glued ⟨t, relabelPoint σ z⟩ ∈ S
      rw [this]
      exact hz
    · exact hz' _ (σ.injective.ne hci) (σ.injective.ne hcj)
    · simpa using hlt
    · apply Subtype.ext
      funext c
      change (z : Fin 4 → ℝ) (σ (σ⁻¹ c)) = (z : Fin 4 → ℝ) c
      simp
  · rintro ⟨w, ⟨⟨hw, hw'⟩, hlt⟩, rfl⟩
    have hw0 : (w : Fin 4 → ℝ) a = 0 := hw' _ hi.symm hj.symm
    refine ⟨⟨?_, fun c hci hcj => ?_⟩, ?_⟩
    · have : Quot.mk G.Glued ⟨t, w⟩ = Quot.mk G.Glued ⟨u.1, relabelPoint σ⁻¹ w⟩ :=
        Quot.sound ⟨a, u, σ, h, hw0, rfl, fun c => by simp⟩
      change Quot.mk G.Glued ⟨u.1, relabelPoint σ⁻¹ w⟩ ∈ S
      rw [← this]
      exact hw
    · refine hw' _ (fun e => hci ?_) (fun e => hcj ?_)
      · rw [← e]; simp
      · rw [← e]; simp
    · simpa using hlt

/-- A glued point and its partner. -/
theorem mk_relabel {t : Fin n} {a : Fin 4} {u : Fin n × Fin 4} {σ : Equiv.Perm (Fin 4)}
    (h : G.pairing (t, a) = some (u, σ)) {y : stdSimplex ℝ (Fin 4)} (hy : (y : Fin 4 → ℝ) a = 0) :
    (Quot.mk G.Glued ⟨t, y⟩ : G.space) = Quot.mk G.Glued ⟨u.1, relabelPoint σ⁻¹ y⟩ :=
  Quot.sound ⟨a, u, σ, h, hy, rfl, fun c => by simp⟩

/-- Points that are the same by the data are the same in the surface. -/
theorem pointsAt_subset {t : Fin n} {a : Fin 4} {u : Fin n × Fin 4} {σ : Equiv.Perm (Fin 4)}
    (h : G.pairing (t, a) = some (u, σ)) {i j : Fin 4} (hi : i ≠ a) (hj : j ≠ a) (m : ℕ) :
    pointsAt S (t, i, j, m) ⊆ pointsAt S (u.1, σ i, σ j, m) := by
  rintro w ⟨y, hy, hy', hij, hm, rfl⟩
  have hy0 : (y : Fin 4 → ℝ) a = 0 := hy' _ hi.symm hj.symm
  refine ⟨relabelPoint σ⁻¹ y, ?_, fun c hci hcj => hy' _ (fun e => hci ?_) (fun e => hcj ?_),
    σ.injective.ne hij, (place_relabel h hi hj y).trans hm, mk_relabel h hy0⟩
  · change Quot.mk G.Glued ⟨u.1, relabelPoint σ⁻¹ y⟩ ∈ S
    rw [← mk_relabel h hy0]
    exact hy
  · simp only at e
    rw [← e]; simp
  · simp only at e
    rw [← e]; simp

/-- Quadruples that stand for one point are represented by the same points of the surface. -/
theorem pointsAt_eq (hS : HasNormalCoordinates G S x) {p q : Fin n × Fin 4 × Fin 4 × ℕ}
    (h : SamePoint G x p q) : pointsAt S p = pointsAt S q := by
  induction h with
  | refl p => rfl
  | symm p q _ ih => exact ih.symm
  | trans p q r _ _ ih ih' => exact ih.trans ih'
  | rel p q h =>
    obtain ⟨t, i, j, m⟩ := p
    rcases h with ⟨m', hm, rfl⟩ | ⟨a, u, σ, h, hi, hj, rfl⟩
    · have hrev : ∀ i j m m', m + m' + 1 = edgePoints x t i j →
          pointsAt S (t, i, j, m) ⊆ pointsAt S (t, j, i, m') := by
        rintro i j m m' hm w ⟨y, hy, hy', hij, hm', rfl⟩
        have := place_add_place (i := i) (j := j) hS t hij hy hy'
        refine ⟨y, hy, fun c hcj hci => hy' c hci hcj, hij.symm, ?_, rfl⟩
        change place (part S t) i j y = m at hm'
        change place (part S t) j i y = m'
        omega
      exact (hrev i j m m' hm).antisymm (hrev j i m' m (by rw [edgePoints_comm]; omega))
    · refine (pointsAt_subset h hi hj m).antisymm ?_
      have h' := G.pairing_symm _ _ _ h
      have hσ := G.pairing_opposite _ _ _ h
      have := pointsAt_subset (S := S) (i := σ i) (j := σ j) h'
        (fun e => hi (σ.injective (e.trans hσ.symm)))
        (fun e => hj (σ.injective (e.trans hσ.symm))) m
      simpa using this

/-- A normal surface misses the corners, so its points on an edge lie between the ends. -/
theorem coord_ne_zero (hS : HasNormalCoordinates G S x) {t : Fin n} {i j : Fin 4}
    {y : stdSimplex ℝ (Fin 4)} (hy : y ∈ part S t) (hy' : y ∈ edgeOf i j) :
    (y : Fin 4 → ℝ) i ≠ 0 := by
  intro h0
  obtain ⟨D, hD, hdis, hDS⟩ := hS t
  have hpart : part S t = ⋃ p, D p := hDS
  rw [hpart] at hy
  obtain ⟨p, hp⟩ := mem_iUnion.1 hy
  have hyj : y = cornerPoint j := (eq_cornerPoint_iff j y).2 fun c hc => by
    by_cases hci : c = i
    · rw [hci, h0]
    · exact hy' c hci hc
  have h1 : ∀ k : Fin 7, (discSide k).Nonempty ∧ discSide k ≠ Finset.univ := by decide
  exact ((hD p).isNormalDisc (h1 p.1).1 (h1 p.1).2).cornerPoint_notMem j (hyj ▸ hp)

/-- One identification leads from a point of an edge to the same point of an edge. -/
theorem exists_samePoint_of_glued (hS : HasNormalCoordinates G S x)
    {p q : Σ _ : Fin n, stdSimplex ℝ (Fin 4)} (h : G.Glued p q) (hp : p.2 ∈ part S p.1)
    {i j : Fin 4} (hij : i ≠ j) (hpe : p.2 ∈ edgeOf i j) :
    ∃ k l, k ≠ l ∧ q.2 ∈ edgeOf k l ∧
      SamePoint G x (p.1, i, j, place (part S p.1) i j p.2)
        (q.1, k, l, place (part S q.1) k l q.2) := by
  obtain ⟨t, y⟩ := p
  obtain ⟨u', z⟩ := q
  obtain ⟨a, u, σ, h, hy0, hu, hz⟩ := h
  change u.1 = u' at hu
  subst hu
  have hjy : y ∈ edgeOf j i := fun c hcj hci => hpe c hci hcj
  have hi : i ≠ a := fun e => coord_ne_zero hS hp hpe (e ▸ hy0)
  have hj : j ≠ a := fun e => coord_ne_zero hS hp hjy (e ▸ hy0)
  have hzy : z = relabelPoint σ⁻¹ y := by
    apply Subtype.ext
    funext c
    have h1 : (z : Fin 4 → ℝ) (σ (σ⁻¹ c)) = (y : Fin 4 → ℝ) (σ⁻¹ c) := hz (σ⁻¹ c)
    rwa [show σ (σ⁻¹ c) = c by simp] at h1
  refine ⟨σ i, σ j, σ.injective.ne hij, fun c hci hcj => ?_, ?_⟩
  · have h1 : (z : Fin 4 → ℝ) (σ (σ⁻¹ c)) = (y : Fin 4 → ℝ) (σ⁻¹ c) := hz (σ⁻¹ c)
    rw [show σ (σ⁻¹ c) = c by simp] at h1
    change (z : Fin 4 → ℝ) c = 0
    rw [h1]
    exact hpe _ (fun e => hci (by rw [← e]; simp)) (fun e => hcj (by rw [← e]; simp))
  · simp only [hzy]
    rw [place_relabel h hi hj]
    exact .rel _ _ (Or.inr ⟨a, u, σ, h, hi, hj, rfl⟩)

/-- Different names of one point of the surface on an edge stand for the same point. -/
theorem samePoint_of_eq (hS : HasNormalCoordinates G S x) {t u : Fin n} {i j k l : Fin 4}
    (hij : i ≠ j) (hkl : k ≠ l) {y z : stdSimplex ℝ (Fin 4)} (hy : y ∈ part S t)
    (hy' : y ∈ edgeOf i j) (hz' : z ∈ edgeOf k l)
    (h : (Quot.mk G.Glued ⟨t, y⟩ : G.space) = Quot.mk G.Glued ⟨u, z⟩) :
    SamePoint G x (t, i, j, place (part S t) i j y) (u, k, l, place (part S u) k l z) := by
  have key : ∀ p q : Σ _ : Fin n, stdSimplex ℝ (Fin 4), Relation.EqvGen G.Glued p q →
      ((p.2 ∈ part S p.1 ↔ q.2 ∈ part S q.1) ∧
      (p.2 ∈ part S p.1 → ∀ i j, i ≠ j → p.2 ∈ edgeOf i j → ∃ k l, k ≠ l ∧ q.2 ∈ edgeOf k l ∧
        SamePoint G x (p.1, i, j, place (part S p.1) i j p.2)
          (q.1, k, l, place (part S q.1) k l q.2)) ∧
      (q.2 ∈ part S q.1 → ∀ i j, i ≠ j → q.2 ∈ edgeOf i j → ∃ k l, k ≠ l ∧ p.2 ∈ edgeOf k l ∧
        SamePoint G x (q.1, i, j, place (part S q.1) i j q.2)
          (p.1, k, l, place (part S p.1) k l p.2))) := by
    intro p q h
    induction h with
    | refl p =>
      exact ⟨Iff.rfl, fun _ i j hij hp => ⟨i, j, hij, hp, .refl _⟩,
        fun _ i j hij hp => ⟨i, j, hij, hp, .refl _⟩⟩
    | symm p q _ ih => exact ⟨ih.1.symm, ih.2.2, ih.2.1⟩
    | trans p q r _ _ ih ih' =>
      refine ⟨ih.1.trans ih'.1, fun hp i j hij hpe => ?_, fun hr i j hij hre => ?_⟩
      · obtain ⟨k, l, hkl, hqe, h1⟩ := ih.2.1 hp i j hij hpe
        obtain ⟨k', l', hkl', hre, h2⟩ := ih'.2.1 (ih.1.1 hp) k l hkl hqe
        exact ⟨k', l', hkl', hre, .trans _ _ _ h1 h2⟩
      · obtain ⟨k, l, hkl, hqe, h1⟩ := ih'.2.2 hr i j hij hre
        obtain ⟨k', l', hkl', hpe, h2⟩ := ih.2.2 (ih'.1.2 hr) k l hkl hqe
        exact ⟨k', l', hkl', hpe, .trans _ _ _ h1 h2⟩
    | rel p q h =>
      have hpq : p.2 ∈ part S p.1 ↔ q.2 ∈ part S q.1 := by
        change Quot.mk G.Glued p ∈ S ↔ Quot.mk G.Glued q ∈ S
        rw [Quot.sound h]
      refine ⟨hpq, fun hp i j hij hpe => exists_samePoint_of_glued hS h hp hij hpe,
        fun hq i j hij hqe => exists_samePoint_of_glued hS ?_ hq hij hqe⟩
      obtain ⟨a, u, σ, h, hy0, hu, hz⟩ := h
      have h' := G.pairing_symm _ _ _ h
      have hσ := G.pairing_opposite _ _ _ h
      refine ⟨u.2, _, _, by rw [← hu]; exact h', ?_, rfl, fun c => ?_⟩
      · rw [← hσ, hz, hy0]
      · have h1 := hz (σ⁻¹ c)
        rw [show σ (σ⁻¹ c) = c by simp] at h1
        exact h1.symm
  obtain ⟨hpq, h1, -⟩ := key _ _ (Quot.eqvGen_exact h)
  obtain ⟨k', l', hkl', hz'', h2⟩ := h1 hy i j hij hy'
  have hz : z ∈ part S u := hpq.1 hy
  refine .trans _ _ _ h2 ?_
  have hk := coord_ne_zero hS hz hz''
  have hl := coord_ne_zero hS hz (show z ∈ edgeOf l' k' from fun c h1 h2 => hz'' c h2 h1)
  have hk' : k' = k ∨ k' = l := by
    by_contra h'
    push Not at h'
    exact hk (hz' _ h'.1 h'.2)
  have hl' : l' = k ∨ l' = l := by
    by_contra h'
    push Not at h'
    exact hl (hz' _ h'.1 h'.2)
  rcases hk' with rfl | rfl <;> rcases hl' with rfl | rfl
  · exact absurd rfl hkl'
  · exact .refl _
  · exact .rel _ _ (Or.inl ⟨_, place_add_place hS u hkl' hz hz'', rfl⟩)
  · exact absurd rfl hkl'

/-- There is one point at a place. -/
theorem subsingleton_pointsAt (hS : HasNormalCoordinates G S x) (q : Fin n × Fin 4 × Fin 4 × ℕ) :
    (pointsAt S q).Subsingleton := by
  rintro _ ⟨y, hy, hy', hij, hm, rfl⟩ _ ⟨z, hz, hz', -, hm', rfl⟩
  have hinj : InjOn (fun y : stdSimplex ℝ (Fin 4) => (y : Fin 4 → ℝ) q.2.1)
      {z | z ∈ part S q.1 ∧ z ∈ edgeOf q.2.1 q.2.2.1} := fun y hy z hz h =>
    eq_of_edge hij hy.2 hz.2 h
  rw [(exists_rank (ncard_edge_part hS q.1 hij).2 hinj).2.1 y ⟨hy, hy'⟩ z ⟨hz, hz'⟩
    (hm.trans hm'.symm)]

/-- There is a point at every place before the last. -/
theorem nonempty_pointsAt (hS : HasNormalCoordinates G S x) {t : Fin n} {i j : Fin 4} {m : ℕ}
    (hm : m < edgePoints x t i j) : (pointsAt S (t, i, j, m)).Nonempty := by
  have hij : i ≠ j := fun e => by
    rw [e, edgePoints_self] at hm
    omega
  have hinj : InjOn (fun y : stdSimplex ℝ (Fin 4) => (y : Fin 4 → ℝ) i)
      {z | z ∈ part S t ∧ z ∈ edgeOf i j} := fun y hy z hz h => eq_of_edge hij hy.2 hz.2 h
  obtain ⟨hc, hf⟩ := ncard_edge_part hS t hij
  obtain ⟨y, hy, hm'⟩ := (exists_rank hf hinj).2.2 m (hc.symm ▸ hm)
  exact ⟨_, y, hy.1, hy.2, hij, hm', rfl⟩

/-- The place of a point of the surface on an edge is less than the number of points there. -/
theorem place_lt (hS : HasNormalCoordinates G S x) {t : Fin n} {i j : Fin 4} (hij : i ≠ j)
    {y : stdSimplex ℝ (Fin 4)} (hy : y ∈ part S t) (hy' : y ∈ edgeOf i j) :
    place (part S t) i j y < edgePoints x t i j := by
  have := place_add_place hS t hij hy hy'
  omega

/-- **The numbering is a numbering of the points of the surface** on the edges: names of points get
the same number exactly when they name the same point, and all numbers up to `N` occur. -/
theorem num_place_eq_iff (hS : HasNormalCoordinates G S x) (ν : PointNumbering G x) {t u : Fin n}
    {i j k l : Fin 4} (hij : i ≠ j) (hkl : k ≠ l) {y z : stdSimplex ℝ (Fin 4)} (hy : y ∈ part S t)
    (hy' : y ∈ edgeOf i j) (hz : z ∈ part S u) (hz' : z ∈ edgeOf k l) :
    ν.num t i j (place (part S t) i j y) = ν.num u k l (place (part S u) k l z) ↔
      (Quot.mk G.Glued ⟨t, y⟩ : G.space) = Quot.mk G.Glued ⟨u, z⟩ := by
  have h0 : ν.num t i j (place (part S t) i j y) ≠ 0 := fun h =>
    ((ν.num_eq_zero_iff _ _ _ _).1 h).not_gt (place_lt hS hij hy hy')
  rw [ν.num_eq_num_iff _ _ _ _ _ _ _ _ h0]
  refine ⟨fun h => ?_, samePoint_of_eq hS hij hkl hy hy' hz'⟩
  have h1 : Quot.mk G.Glued ⟨t, y⟩ ∈ pointsAt S (t, i, j, place (part S t) i j y) :=
    ⟨y, hy, hy', hij, rfl, rfl⟩
  rw [pointsAt_eq hS h] at h1
  exact subsingleton_pointsAt hS _ h1 ⟨z, hz, hz', hkl, rfl, rfl⟩

/-- Every number from `1` to `N` is the number of a point of the surface. -/
theorem exists_num_place_eq (hS : HasNormalCoordinates G S x) (ν : PointNumbering G x) {p : ℕ}
    (hp : p ≠ 0) (hpN : p ≤ ν.N) :
    ∃ t i j, i ≠ j ∧ ∃ y ∈ part S t, y ∈ edgeOf i j ∧
      ν.num t i j (place (part S t) i j y) = p := by
  obtain ⟨t, i, j, m, rfl⟩ := (ν.exists_num_eq_iff p hp).2 hpN
  have hm : m < edgePoints x t i j := not_le.1 fun h => hp ((ν.num_eq_zero_iff _ _ _ _).2 h)
  obtain ⟨_, y, hy, hy', hij, hm', -⟩ := nonempty_pointsAt hS hm
  exact ⟨t, i, j, hij, y, hy, hy', congrArg (ν.num t i j) hm'⟩

/-- The numbers of the points of the surface are those from `1` to `N`. -/
theorem num_place_mem (hS : HasNormalCoordinates G S x) (ν : PointNumbering G x) {t : Fin n}
    {i j : Fin 4} (hij : i ≠ j) {y : stdSimplex ℝ (Fin 4)} (hy : y ∈ part S t)
    (hy' : y ∈ edgeOf i j) : ν.num t i j (place (part S t) i j y) ∈ Icc 1 ν.N := by
  have h0 : ν.num t i j (place (part S t) i j y) ≠ 0 := fun h =>
    ((ν.num_eq_zero_iff _ _ _ _).1 h).not_gt (place_lt hS hij hy hy')
  exact ⟨Nat.one_le_iff_ne_zero.2 h0, (ν.exists_num_eq_iff _ h0).1 ⟨t, i, j, _, rfl⟩⟩

/-- A pairing joins two points of one disc. -/
theorem exists_disc_of_sends (hS : HasNormalCoordinates G S x) (ν : PointNumbering G x)
    {g : IntervalPairing} (hg : g ∈ ν.pairings) {p q : ℕ} (h : g.Sends p q) :
    ∃ t i j k l, i ≠ j ∧ k ≠ l ∧ ∃ K ⊆ part S t, IsPreconnected K ∧
      ∃ y ∈ K, ∃ z ∈ K, y ∈ edgeOf i j ∧ z ∈ edgeOf k l ∧
        ν.num t i j (place (part S t) i j y) = p ∧ ν.num t k l (place (part S t) k l z) = q := by
  obtain ⟨t, a, b, c, d, hn, hw, hg⟩ := hg
  obtain ⟨m, hm, rfl, rfl⟩ := (hg p q).1 h
  obtain ⟨hac, hbc, hbd, hcd, hab⟩ : c ≠ a ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ b ≠ a := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at hn
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> tauto
  have h1 : edgePoints x t b c = arcsAt x t a b + arcsAt x t a c :=
    edgePoints_eq_arcsAt_add x t hab hac hbc
  obtain ⟨_, y, hy, hy', -, hym, -⟩ :=
    nonempty_pointsAt hS (t := t) (i := b) (j := c) (m := m) (by omega)
  change place (part S t) b c y = m at hym
  change y ∈ part S t at hy
  change y ∈ edgeOf b c at hy'
  obtain ⟨D, hD, hdis, hDS⟩ := hS t
  have hpart : part S t = ⋃ p, D p := hDS
  obtain ⟨r, hr⟩ := mem_iUnion.1 (hpart ▸ hy)
  obtain ⟨z, hz, hz'⟩ := (place_lt_iff hD hdis hbc hbd hcd hr hy').1 (by
    rw [← hpart, hym, ncard_cutting x t hn]
    exact hm)
  have hzm : place (part S t) b d z = m := by
    rw [← hym, hpart, place_eq hD hdis hbc hbd hcd hr hy' hz hz']
  refine ⟨t, b, c, b, d, hbc, hbd, D r, hpart ▸ subset_iUnion D r, ?_, y, hr, z, hz, hy', hz',
    congrArg _ hym, congrArg _ hzm⟩
  simpa using isPreconnected_disc_inter (hD r) ∅

/-- The points of a disc on two edges with a common corner lie in one orbit. -/
theorem sameOrbit_of_corner (ν : PointNumbering G x) (t : Fin n)
    {D : (Σ k : Fin 7, Fin (x (t, k))) → Set (stdSimplex ℝ (Fin 4))}
    (hD : ∀ p, IsDiscSeparating (discSide p.1) (D p))
    (hdis : Pairwise fun p q => Disjoint (D p) (D q)) (hpart : part S t = ⋃ p, D p)
    {r : Σ k : Fin 7, Fin (x (t, k))} {b c d : Fin 4} (hbc : b ≠ c) (hbd : b ≠ d)
    {y z : stdSimplex ℝ (Fin 4)} (hy : y ∈ D r) (hy' : y ∈ edgeOf b c) (hz : z ∈ D r)
    (hz' : z ∈ edgeOf b d) :
    SameOrbit ν.pairings (ν.num t b c (place (part S t) b c y))
      (ν.num t b d (place (part S t) b d z)) := by
  by_cases hcd : c = d
  · subst hcd
    rw [eq_of_mem_disc (hD r) hbc hy hy' hz hz']
    exact .refl _
  have h4 : ∀ b c d : Fin 4, b ≠ c → b ≠ d → c ≠ d → ∃ a, [a, b, c, d].Nodup := by decide
  obtain ⟨a, ha⟩ := h4 b c d hbc hbd hcd
  have hlt : place (part S t) b c y < arcsAt x t a b := by
    rw [← ncard_cutting x t ha, hpart]
    exact (place_lt_iff hD hdis hbc hbd hcd hy hy').2 ⟨z, hz, hz'⟩
  obtain ⟨g, hg, hgs⟩ := exists_mem_pairings ν t ha (by omega)
  refine .rel _ _ ⟨g, hg, (hgs _ _).2 ⟨_, hlt, rfl, ?_⟩⟩
  rw [hpart, place_eq hD hdis hbc hbd hcd hy hy' hz hz']

/-- A point of the surface on an edge has the same number from both ends. -/
theorem num_place_comm (hS : HasNormalCoordinates G S x) (ν : PointNumbering G x) {t : Fin n}
    {i j : Fin 4} (hij : i ≠ j) {y : stdSimplex ℝ (Fin 4)} (hy : y ∈ part S t)
    (hy' : y ∈ edgeOf i j) : ν.num t i j (place (part S t) i j y) =
      ν.num t j i (place (part S t) j i y) :=
  (num_place_eq_iff hS ν hij hij.symm hy hy' hy fun c h1 h2 => hy' c h2 h1).2 rfl

/-- All points of a disc on the edges lie in one orbit. -/
theorem sameOrbit_of_disc (hS : HasNormalCoordinates G S x) (ν : PointNumbering G x) (t : Fin n)
    {D : (Σ k : Fin 7, Fin (x (t, k))) → Set (stdSimplex ℝ (Fin 4))}
    (hD : ∀ p, IsDiscSeparating (discSide p.1) (D p))
    (hdis : Pairwise fun p q => Disjoint (D p) (D q)) (hpart : part S t = ⋃ p, D p)
    {r : Σ k : Fin 7, Fin (x (t, k))} {i j k l : Fin 4} (hij : i ≠ j) (hkl : k ≠ l)
    {y z : stdSimplex ℝ (Fin 4)} (hy : y ∈ D r) (hy' : y ∈ edgeOf i j) (hz : z ∈ D r)
    (hz' : z ∈ edgeOf k l) :
    SameOrbit ν.pairings (ν.num t i j (place (part S t) i j y))
      (ν.num t k l (place (part S t) k l z)) := by
  have hsub : ∀ w ∈ D r, w ∈ part S t := fun w hw => hpart ▸ mem_iUnion.2 ⟨r, hw⟩
  have hcomm : ∀ {i j : Fin 4} {w : stdSimplex ℝ (Fin 4)}, w ∈ edgeOf i j → w ∈ edgeOf j i :=
    fun h c h1 h2 => h c h2 h1
  -- first for edges that start on the marked side of the disc
  have key : ∀ {i j k l : Fin 4} {y z : stdSimplex ℝ (Fin 4)}, i ∈ discSide r.1 →
      j ∉ discSide r.1 → k ∈ discSide r.1 → l ∉ discSide r.1 → y ∈ D r → y ∈ edgeOf i j →
      z ∈ D r → z ∈ edgeOf k l →
      SameOrbit ν.pairings (ν.num t i j (place (part S t) i j y))
        (ν.num t k l (place (part S t) k l z)) := by
    intro i j k l y z hi hj hk hl hy hy' hz hz'
    have hij : i ≠ j := fun e => hj (e ▸ hi)
    have hil : i ≠ l := fun e => hl (e ▸ hi)
    have hkl : k ≠ l := fun e => hl (e ▸ hk)
    obtain ⟨w, hw, hw'⟩ := ((hD r).inter_edgeOf_nonempty_iff hil).2 (by tauto)
    refine .trans _ _ _ (sameOrbit_of_corner ν t hD hdis hpart hij hil hy hy' hw hw') ?_
    rw [num_place_comm hS ν hil (hsub w hw) hw', num_place_comm hS ν hkl (hsub z hz) hz']
    exact sameOrbit_of_corner ν t hD hdis hpart hil.symm hkl.symm hw (hcomm hw') hz (hcomm hz')
  have h1 := ((hD r).inter_edgeOf_nonempty_iff hij).1 ⟨y, hy, hy'⟩
  have h2 := ((hD r).inter_edgeOf_nonempty_iff hkl).1 ⟨z, hz, hz'⟩
  by_cases hi : i ∈ discSide r.1 <;> by_cases hk : k ∈ discSide r.1
  · exact key hi (h1.1 hi) hk (h2.1 hk) hy hy' hz hz'
  · rw [num_place_comm hS ν hkl (hsub z hz) hz']
    exact key hi (h1.1 hi) (not_not.1 (mt h2.2 hk)) hk hy hy' hz (hcomm hz')
  · rw [num_place_comm hS ν hij (hsub y hy) hy']
    exact key (not_not.1 (mt h1.2 hi)) hi hk (h2.1 hk) hy (hcomm hy') hz hz'
  · rw [num_place_comm hS ν hkl (hsub z hz) hz', num_place_comm hS ν hij (hsub y hy) hy']
    exact key (not_not.1 (mt h1.2 hi)) hi (not_not.1 (mt h2.2 hk)) hk hy (hcomm hy') hz (hcomm hz')

/-- A connected set in a finite union of pairwise disjoint closed sets that meets one of them lies
in it. -/
theorem subset_of_isPreconnected {X ι : Type*} [TopologicalSpace X] [Finite ι] {D : ι → Set X}
    (hD : ∀ p, IsClosed (D p)) (hdis : Pairwise fun p q => Disjoint (D p) (D q)) {K : Set X}
    (hK : IsPreconnected K) (hKD : K ⊆ ⋃ p, D p) {p : ι} (hp : (K ∩ D p).Nonempty) : K ⊆ D p := by
  have hU : IsClosed (⋃ q : {q // q ≠ p}, D q) := isClosed_iUnion_of_finite fun q => hD q
  have hsub : K ⊆ D p ∪ ⋃ q : {q // q ≠ p}, D q := fun y hy => by
    obtain ⟨q, hq⟩ := mem_iUnion.1 (hKD hy)
    by_cases hqp : q = p
    · exact Or.inl (hqp ▸ hq)
    · exact Or.inr (mem_iUnion.2 ⟨⟨q, hqp⟩, hq⟩)
  have hno : ∀ y ∈ D p, y ∉ ⋃ q : {q // q ≠ p}, D q := fun y hy h => by
    obtain ⟨q, hq⟩ := mem_iUnion.1 h
    exact (hdis q.2).le_bot ⟨hq, hy⟩
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hK _ _ (hD p) hU hsub
    (eq_empty_of_forall_notMem fun y hy => hno y hy.2.1 hy.2.2) with h | h
  · exact h
  · obtain ⟨y, hy, hy'⟩ := hp
    exact (hno y hy' (h hy)).elim

/-- A disc that meets a glued face is continued by the disc at its partner: some point of the one on
an edge is a point of the other. -/
theorem exists_common_point (hS : HasNormalCoordinates G S x) (ν : PointNumbering G x)
    {D : ∀ t, (Σ k : Fin 7, Fin (x (t, k))) → Set (stdSimplex ℝ (Fin 4))}
    (hD : ∀ t p, IsDiscSeparating (discSide p.1) (D t p))
    (hdis : ∀ t, Pairwise fun p q => Disjoint (D t p) (D t q)) (hpart : ∀ t, part S t = ⋃ p, D t p)
    {p q : Σ _ : Fin n, stdSimplex ℝ (Fin 4)} (h : G.Glued p q) {r s} (hp : p.2 ∈ D p.1 r)
    (hq : q.2 ∈ D q.1 s) :
    ∃ i j k l, i ≠ j ∧ k ≠ l ∧ ∃ y ∈ D p.1 r, ∃ z ∈ D q.1 s, y ∈ edgeOf i j ∧ z ∈ edgeOf k l ∧
      ν.num p.1 i j (place (part S p.1) i j y) = ν.num q.1 k l (place (part S q.1) k l z) := by
  obtain ⟨t, y⟩ := p
  obtain ⟨u', z⟩ := q
  obtain ⟨a, u, σ, h, hy0, hu, hz⟩ := h
  change u.1 = u' at hu
  subst hu
  simp only at hp hq hy0 hz
  have hzy : z = relabelPoint σ⁻¹ y := by
    apply Subtype.ext
    funext c
    have h1 := hz (σ⁻¹ c)
    rwa [show σ (σ⁻¹ c) = c by simp] at h1
  -- the disc crosses an edge of the face
  obtain ⟨i, j, hij, hi, hj, hsep⟩ : ∃ i j, i ≠ j ∧ i ≠ a ∧ j ≠ a ∧
      (i ∈ discSide r.1 ↔ j ∉ discSide r.1) := by
    by_contra hno
    push Not at hno
    obtain ⟨b, hb⟩ : ∃ b, (y : Fin 4 → ℝ) b ≠ 0 := by
      by_contra h0
      push Not at h0
      have := coord_sum y
      simp [h0] at this
    have hba : b ≠ a := fun e => hb (e ▸ hy0)
    obtain ⟨f, -, hDf, h1, -⟩ := exists_sideFunction (hD t r) b
    have hfy : f y = 0 := by
      have := hp
      rw [hDf] at this
      exact this
    refine (h1 y fun i hi => ?_).ne' hfy
    by_cases hib : i = b
    · rw [hib]
    · have := hno i b hib (fun e => hi (e ▸ hy0)) hba
      tauto
  obtain ⟨e, he, he'⟩ := ((hD t r).inter_edgeOf_nonempty_iff hij).2 hsep
  have hcl : ∀ p, IsClosed (D u.1 p) := fun p => by
    obtain ⟨f, hf, hDf, -, -⟩ := exists_sideFunction (hD u.1 p) 0
    rw [hDf]
    exact isClosed_eq hf continuous_const
  have hsub : relabelPoint σ⁻¹ '' (D t r ∩ {y | ∀ i ∈ ({a} : Finset (Fin 4)),
      (y : Fin 4 → ℝ) i = 0}) ⊆ D u.1 s := by
    refine subset_of_isPreconnected hcl (hdis u.1) ((isPreconnected_disc_inter (hD t r) {a}).image _
      (TetrahedralGluing.continuous_relabelPoint _).continuousOn) ?_
      ⟨z, ⟨y, ⟨hp, by simpa using hy0⟩, hzy.symm⟩, hq⟩
    rintro _ ⟨w, ⟨hw, hw0⟩, rfl⟩
    have hw0 : (w : Fin 4 → ℝ) a = 0 := by simpa using hw0
    rw [← hpart]
    change Quot.mk G.Glued ⟨u.1, relabelPoint σ⁻¹ w⟩ ∈ S
    rw [← mk_relabel h hw0]
    have : w ∈ part S t := hpart t ▸ mem_iUnion.2 ⟨r, hw⟩
    exact this
  have hea : (e : Fin 4 → ℝ) a = 0 := he' a hi.symm hj.symm
  have he2 : relabelPoint σ⁻¹ e ∈ D u.1 s := hsub ⟨e, ⟨he, by simpa using hea⟩, rfl⟩
  have he3 : relabelPoint σ⁻¹ e ∈ edgeOf (σ i) (σ j) := fun c hci hcj =>
    he' _ (fun e => hci (by rw [← e]; simp)) fun e => hcj (by rw [← e]; simp)
  refine ⟨i, j, σ i, σ j, hij, σ.injective.ne hij, e, he, _, he2, he', he3, ?_⟩
  exact (num_place_eq_iff hS ν hij (σ.injective.ne hij) (hpart t ▸ mem_iUnion.2 ⟨r, he⟩) he'
    (hpart u.1 ▸ mem_iUnion.2 ⟨s, he2⟩) he3).2 (mk_relabel h hea)

/-- The point `w` of the surface lies on an edge and has the number `p`. -/
def HasNumber (S : Set G.space) (ν : PointNumbering G x) (w : G.space) (p : ℕ) : Prop :=
  ∃ t i j, i ≠ j ∧ ∃ y ∈ part S t, y ∈ edgeOf i j ∧
    ν.num t i j (place (part S t) i j y) = p ∧ w = Quot.mk G.Glued ⟨t, y⟩

/-- Points with one number are equal. -/
theorem HasNumber.eq_iff (hS : HasNormalCoordinates G S x) {ν : PointNumbering G x} {w v : G.space}
    {p q : ℕ} (h : HasNumber S ν w p) (h' : HasNumber S ν v q) : w = v ↔ p = q := by
  obtain ⟨t, i, j, hij, y, hy, hy', rfl, rfl⟩ := h
  obtain ⟨u, k, l, hkl, z, hz, hz', rfl, rfl⟩ := h'
  exact (num_place_eq_iff hS ν hij hkl hy hy' hz hz').symm

/-- Points whose numbers lie in one orbit lie in a connected subset of the surface. -/
theorem exists_connected_of_sameOrbit (hS : HasNormalCoordinates G S x) (ν : PointNumbering G x)
    {p q : ℕ} (h : SameOrbit ν.pairings p q) :
    p = q ∨ ∃ K ⊆ S, IsPreconnected K ∧ (∃ w ∈ K, HasNumber S ν w p) ∧
      ∃ v ∈ K, HasNumber S ν v q := by
  induction h with
  | refl p => exact Or.inl rfl
  | symm p q _ ih =>
    rcases ih with rfl | ⟨K, hKS, hK, hp, hq⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨K, hKS, hK, hq, hp⟩
  | trans p r q _ _ ih ih' =>
    rcases ih with rfl | ⟨K, hKS, hK, hp, v, hv, hvr⟩
    · exact ih'
    rcases ih' with rfl | ⟨K', hKS', hK', ⟨w, hw, hwr⟩, hq⟩
    · exact Or.inr ⟨K, hKS, hK, hp, v, hv, hvr⟩
    have hvw : v = w := (hvr.eq_iff hS hwr).2 rfl
    obtain ⟨a, ha, hap⟩ := hp
    obtain ⟨b, hb, hbq⟩ := hq
    exact Or.inr ⟨K ∪ K', union_subset hKS hKS', hK.union v hv (hvw ▸ hw) hK',
      ⟨a, Or.inl ha, hap⟩, b, Or.inr hb, hbq⟩
  | rel p q h =>
    obtain ⟨g, hg, hgs⟩ := h
    obtain ⟨t, i, j, k, l, hij, hkl, K, hKS, hK, y, hy, z, hz, hy', hz', hp, hq⟩ :=
      exists_disc_of_sends hS ν hg hgs
    refine Or.inr ⟨(fun y => Quot.mk G.Glued ⟨t, y⟩) '' K, ?_, hK.image _ ?_,
      ⟨_, ⟨y, hy, rfl⟩, t, i, j, hij, y, hKS hy, hy', hp, rfl⟩,
      ⟨_, ⟨z, hz, rfl⟩, t, k, l, hkl, z, hKS hz, hz', hq, rfl⟩⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact hKS hw
    · exact (continuous_quot_mk.comp (continuous_sigmaMk
        (σ := fun _ : Fin n => stdSimplex ℝ (Fin 4)))).continuousOn

/-- Points in a connected subset of the surface have numbers in one orbit. -/
theorem sameOrbit_of_connected (hS : HasNormalCoordinates G S x) (ν : PointNumbering G x)
    {K : Set G.space} (hKS : K ⊆ S) (hK : IsPreconnected K) {w v : G.space} (hw : w ∈ K)
    (hv : v ∈ K) {p q : ℕ} (hp : HasNumber S ν w p) (hq : HasNumber S ν v q) :
    SameOrbit ν.pairings p q := by
  have hS' := hS
  choose D hD hdis hDS using hS'
  have hpart : ∀ t, part S t = ⋃ p, D t p := hDS
  -- the discs whose points on the edges lie in the orbit of `p`
  let In : ∀ t, (Σ k : Fin 7, Fin (x (t, k))) → Prop := fun t r =>
    ∃ i j, i ≠ j ∧ ∃ y ∈ D t r, y ∈ edgeOf i j ∧
      SameOrbit ν.pairings p (ν.num t i j (place (part S t) i j y))
  have hIn : ∀ t r, In t r → ∀ i j, i ≠ j → ∀ y ∈ D t r, y ∈ edgeOf i j →
      SameOrbit ν.pairings p (ν.num t i j (place (part S t) i j y)) := by
    rintro t r ⟨i, j, hij, y, hy, hy', h⟩ k l hkl z hz hz'
    exact .trans _ _ _ h
      (sameOrbit_of_disc hS ν t (hD t) (hdis t) (hpart t) hij hkl hy hy' hz hz')
  have hstep : ∀ a b : Σ _ : Fin n, stdSimplex ℝ (Fin 4), G.Glued a b → ∀ r s, a.2 ∈ D a.1 r →
      b.2 ∈ D b.1 s → (In a.1 r ↔ In b.1 s) := by
    intro a b h r s ha hb
    obtain ⟨i, j, k, l, hij, hkl, y, hy, z, hz, hy', hz', he⟩ :=
      exists_common_point hS ν hD hdis hpart h ha hb
    constructor
    · exact fun hr => ⟨k, l, hkl, z, hz, hz', he ▸ hIn _ _ hr i j hij y hy hy'⟩
    · exact fun hs => ⟨i, j, hij, y, hy, hy', he ▸ hIn _ _ hs k l hkl z hz hz'⟩
  have hall : ∀ a b : Σ _ : Fin n, stdSimplex ℝ (Fin 4), Relation.EqvGen G.Glued a b →
      ∀ r s, a.2 ∈ D a.1 r → b.2 ∈ D b.1 s → (In a.1 r ↔ In b.1 s) := by
    intro a b h
    induction h with
    | rel a b h => exact hstep a b h
    | refl a =>
      intro r s hr hs
      by_cases hrs : r = s
      · rw [hrs]
      · exact ((hdis a.1 hrs).le_bot ⟨hr, hs⟩).elim
    | symm a b _ ih => exact fun r s hr hs => (ih s r hs hr).symm
    | trans a b c hab _ ih ih' =>
      intro r s hr hs
      have hb : b.2 ∈ part S b.1 := by
        have : a.2 ∈ part S a.1 := hpart a.1 ▸ mem_iUnion.2 ⟨r, hr⟩
        change Quot.mk G.Glued b ∈ S
        rw [← Quot.eqvGen_sound hab]
        exact this
      obtain ⟨m, hm⟩ := mem_iUnion.1 (hpart b.1 ▸ hb)
      exact (ih r m hr hm).trans (ih' m s hm hs)
  -- the surface is the disjoint union of two closed sets of discs
  have hclosed : ∀ B : ∀ t, (Σ k : Fin 7, Fin (x (t, k))) → Prop,
      (∀ a b : Σ _ : Fin n, stdSimplex ℝ (Fin 4), Relation.EqvGen G.Glued a b → ∀ r s,
        a.2 ∈ D a.1 r → b.2 ∈ D b.1 s → B a.1 r → B b.1 s) →
      IsClosed {w : G.space | ∃ a r, a.2 ∈ D a.1 r ∧ B a.1 r ∧ Quot.mk G.Glued a = w} := by
    intro B hB
    have hq : @Topology.IsQuotientMap _ G.space _ _ (Quot.mk G.Glued) := isQuotientMap_quot_mk
    refine hq.isClosed_preimage.1 (isClosed_sigma_iff.2 fun t => ?_)
    have : Sigma.mk t ⁻¹' (Quot.mk G.Glued ⁻¹'
        {w : G.space | ∃ a r, a.2 ∈ D a.1 r ∧ B a.1 r ∧ Quot.mk G.Glued a = w}) =
        ⋃ r : {r // B t r}, D t r := by
      ext y
      constructor
      · rintro ⟨a, r, har, hr, he⟩
        have hy : y ∈ part S t := by
          have : a.2 ∈ part S a.1 := hpart a.1 ▸ mem_iUnion.2 ⟨r, har⟩
          change Quot.mk G.Glued ⟨t, y⟩ ∈ S
          rw [← he]
          exact this
        obtain ⟨s, hs⟩ := mem_iUnion.1 (hpart t ▸ hy)
        exact mem_iUnion.2 ⟨⟨s, hB a ⟨t, y⟩ (Quot.eqvGen_exact he) r s har hs hr⟩, hs⟩
      · intro hy
        obtain ⟨⟨r, hr⟩, hyr⟩ := mem_iUnion.1 hy
        exact ⟨⟨t, y⟩, r, hyr, hr, rfl⟩
    refine (congrArg IsClosed this).mpr (isClosed_iUnion_of_finite fun r => ?_)
    obtain ⟨f, hf, hDf, -, -⟩ := exists_sideFunction (hD t r) 0
    rw [hDf]
    exact isClosed_eq hf continuous_const
  have hT := hclosed In fun a b h r s hr hs => (hall a b h r s hr hs).1
  have hT' := hclosed (fun t r => ¬ In t r) fun a b h r s hr hs => mt (hall a b h r s hr hs).2
  have hdisj : ∀ a r b s, a.2 ∈ D a.1 r → b.2 ∈ D b.1 s → Quot.mk G.Glued a = Quot.mk G.Glued b →
      In a.1 r → In b.1 s := fun a r b s hr hs h => (hall a b (Quot.eqvGen_exact h) r s hr hs).1
  obtain ⟨t, i, j, hij, y, hy, hy', hyp, rfl⟩ := hp
  obtain ⟨u, k, l, hkl, z, hz, hz', hzq, rfl⟩ := hq
  obtain ⟨r, hr⟩ := mem_iUnion.1 (hpart t ▸ hy)
  obtain ⟨s, hs⟩ := mem_iUnion.1 (hpart u ▸ hz)
  have hrIn : In t r := ⟨i, j, hij, y, hr, hy', hyp ▸ .refl _⟩
  have hcover : K ⊆ {w | ∃ a r, a.2 ∈ D a.1 r ∧ In a.1 r ∧ Quot.mk G.Glued a = w} ∪
      {w | ∃ a r, a.2 ∈ D a.1 r ∧ ¬ In a.1 r ∧ Quot.mk G.Glued a = w} := by
    intro w hw
    induction w using Quot.ind with
    | mk a =>
      obtain ⟨m, hm⟩ := mem_iUnion.1 (hpart a.1 ▸ (show a.2 ∈ part S a.1 from hKS hw))
      by_cases h : In a.1 m
      · exact Or.inl ⟨a, m, hm, h, rfl⟩
      · exact Or.inr ⟨a, m, hm, h, rfl⟩
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hK _ _ hT hT' hcover
    (eq_empty_of_forall_notMem fun w hw => by
      obtain ⟨-, ⟨a, m, ham, hm, ha⟩, b, m', hbm, hm', hb⟩ := hw
      exact hm' (hdisj a m b m' ham hbm (ha.trans hb.symm) hm)) with h | h
  · obtain ⟨a, m, ham, hm, he⟩ := h hv
    rw [← hzq]
    exact hIn u s (hdisj a m ⟨u, z⟩ s ham hs he hm) k l hkl z hs hz'
  · obtain ⟨a, m, ham, hm, he⟩ := h hw
    exact (hm (hdisj ⟨t, y⟩ r a m hr ham he.symm hrIn)).elim

/-- A surface meets every one of its discs in a point of an edge. -/
theorem exists_hasNumber (hS : HasNormalCoordinates G S x) (ν : PointNumbering G x) {w : G.space}
    (hw : w ∈ S) : ∃ K ⊆ S, IsPreconnected K ∧ w ∈ K ∧ ∃ v ∈ K, ∃ p ∈ Icc 1 ν.N,
      HasNumber S ν v p := by
  induction w using Quot.ind with
  | mk a =>
    obtain ⟨t, y⟩ := a
    obtain ⟨D, hD, hdis, hDS⟩ := hS t
    have hpart : part S t = ⋃ p, D p := hDS
    obtain ⟨r, hr⟩ := mem_iUnion.1 (hpart ▸ (show y ∈ part S t from hw))
    have h1 : ∀ k : Fin 7, ∃ i j, i ≠ j ∧ (i ∈ discSide k ↔ j ∉ discSide k) := by decide
    obtain ⟨i, j, hij, hsep⟩ := h1 r.1
    obtain ⟨z, hz, hz'⟩ := ((hD r).inter_edgeOf_nonempty_iff hij).2 hsep
    have hzS : z ∈ part S t := hpart ▸ mem_iUnion.2 ⟨r, hz⟩
    refine ⟨(fun y => Quot.mk G.Glued ⟨t, y⟩) '' D r, ?_, IsPreconnected.image ?_ _ ?_,
      ⟨y, hr, rfl⟩, _, ⟨z, hz, rfl⟩, _, num_place_mem hS ν hij hzS hz',
      t, i, j, hij, z, hzS, hz', rfl, rfl⟩
    · rintro _ ⟨v, hv, rfl⟩
      have : v ∈ part S t := hpart ▸ mem_iUnion.2 ⟨r, hv⟩
      exact this
    · simpa using isPreconnected_disc_inter (hD r) ∅
    · exact (continuous_quot_mk.comp (continuous_sigmaMk
        (σ := fun _ : Fin n => stdSimplex ℝ (Fin 4)))).continuousOn

/-- Points of a subspace lie in one component exactly when some connected part contains both. -/
theorem mk_eq_mk_iff {X : Type*} [TopologicalSpace X] {A : Set X} {w v : A} :
    ConnectedComponents.mk w = ConnectedComponents.mk v ↔
      ∃ K ⊆ A, IsPreconnected K ∧ (w : X) ∈ K ∧ (v : X) ∈ K := by
  constructor
  · intro h
    refine ⟨Subtype.val '' connectedComponent w, ?_, ?_, ⟨w, mem_connectedComponent, rfl⟩,
      ⟨v, ?_, rfl⟩⟩
    · rintro _ ⟨u, -, rfl⟩
      exact u.2
    · exact isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn
    · rw [ConnectedComponents.coe_eq_coe.1 h]
      exact mem_connectedComponent
  · rintro ⟨K, hKA, hK, hw, hv⟩
    have hK' : IsPreconnected (Subtype.val ⁻¹' K : Set A) := by
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        inter_eq_right.2 hKA]
      exact hK
    exact ConnectedComponents.coe_eq_coe.2
      (connectedComponent_eq (hK'.subset_connectedComponent hw hv))

/-- **Orbits are components** (Agol, Hass and Thurston): the numbers from `1` to `N` correspond to
the points of the surface on the edges, two numbers lie in one orbit of the pairings exactly when
the points lie in one component of the surface, and every component has such points. -/
theorem exists_equiv_points (hS : HasNormalCoordinates G S x) (ν : PointNumbering G x) :
    ∃ e : Icc 1 ν.N ≃ {w : S // ∃ (t : Fin n) (y : stdSimplex ℝ (Fin 4)) (i j : Fin 4),
        (∀ k, k ≠ i → k ≠ j → (y : Fin 4 → ℝ) k = 0) ∧ (w : G.space) = Quot.mk G.Glued ⟨t, y⟩},
      (∀ p q : Icc 1 ν.N, SameOrbit ν.pairings p q ↔
        ConnectedComponents.mk (e p).1 = ConnectedComponents.mk (e q).1) ∧
      ∀ w : S, ∃ p, ConnectedComponents.mk (e p).1 = ConnectedComponents.mk w := by
  have hex : ∀ p : Icc 1 ν.N, ∃ w, HasNumber S ν w p := fun p => by
    obtain ⟨t, i, j, hij, y, hy, hy', h⟩ :=
      exists_num_place_eq hS ν (Nat.one_le_iff_ne_zero.1 p.2.1) p.2.2
    exact ⟨_, t, i, j, hij, y, hy, hy', h, rfl⟩
  choose f hf using hex
  have hfS : ∀ p, f p ∈ S := fun p => by
    obtain ⟨t, i, j, hij, y, hy, hy', h, hw⟩ := hf p
    rw [hw]
    exact hy
  have hfe : ∀ p, ∃ (t : Fin n) (y : stdSimplex ℝ (Fin 4)) (i j : Fin 4),
      (∀ k, k ≠ i → k ≠ j → (y : Fin 4 → ℝ) k = 0) ∧ f p = Quot.mk G.Glued ⟨t, y⟩ := fun p => by
    obtain ⟨t, i, j, hij, y, hy, hy', h, hw⟩ := hf p
    exact ⟨t, y, i, j, hy', hw⟩
  refine ⟨Equiv.ofBijective (fun p => ⟨⟨f p, hfS p⟩, hfe p⟩) ⟨fun p q h => ?_, fun w => ?_⟩,
    fun p q => ?_, fun w => ?_⟩
  · exact Subtype.ext (((hf p).eq_iff hS (hf q)).1
      (congrArg (fun w => ((Subtype.val w : S) : G.space)) h))
  · obtain ⟨⟨w, hw⟩, t, y, i, j, hy', hwy⟩ := w
    simp only at hwy
    subst hwy
    have hij : i ≠ j := fun e => by
      subst e
      obtain ⟨j, hj⟩ := exists_ne i
      exact coord_ne_zero hS (t := t) (i := j) (j := i) (y := y) hw (fun k _ hk => hy' k hk hk)
        (hy' j hj hj)
    have hn := num_place_mem hS ν hij (t := t) (y := y) hw hy'
    refine ⟨⟨_, hn⟩, Subtype.ext (Subtype.ext ?_)⟩
    exact ((hf ⟨_, hn⟩).eq_iff hS ⟨t, i, j, hij, y, hw, hy', rfl, rfl⟩).2 rfl
  · rw [mk_eq_mk_iff]
    constructor
    · intro h
      rcases exists_connected_of_sameOrbit hS ν h with e | ⟨K, hKS, hK, ⟨w, hw, hwp⟩, v, hv, hvq⟩
      · have : p = q := Subtype.ext e
        subst this
        exact ⟨{f p}, singleton_subset_iff.2 (hfS p), isPreconnected_singleton, rfl, rfl⟩
      · refine ⟨K, hKS, hK, ?_, ?_⟩
        · change f p ∈ K
          rwa [((hf p).eq_iff hS hwp).2 rfl]
        · change f q ∈ K
          rwa [((hf q).eq_iff hS hvq).2 rfl]
    · rintro ⟨K, hKS, hK, hp, hq⟩
      exact sameOrbit_of_connected hS ν hKS hK hp hq (hf p) (hf q)
  · obtain ⟨K, hKS, hK, hw, v, hv, p, hp, hvp⟩ := exists_hasNumber hS ν w.2
    refine ⟨⟨p, hp⟩, mk_eq_mk_iff.2 ⟨K, hKS, hK, ?_, hw⟩⟩
    change f ⟨p, hp⟩ ∈ K
    rwa [((hf ⟨p, hp⟩).eq_iff hS hvp).2 rfl]

end Surface

end Published5
