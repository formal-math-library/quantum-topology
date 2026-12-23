import Canon.Lemmas.StatementNotions.PLManifold.CubeManifold
import Canon.Lemmas.StatementNotions.PLProducts.CubeFibres
import Canon.Lemmas.StatementNotions.PLTopology.Embeddings

/-!
# The Möbius band

The Möbius band is a compact piecewise-linear manifold in `ℝ⁴`.  Its projection to the core is
locally a product with an interval, but no continuous function on it is injective on all fibres.

## Main definitions

* `PLBlob.PLProducts.moebius`, `PLBlob.PLProducts.core`: the Möbius band and its core, a circle.
* `PLBlob.PLProducts.moebiusProj`: the projection.

## Main results

* `PLBlob.PLProducts.exists_isDegeneracy_moebius`: the projection is locally a product.
* `PLBlob.PLProducts.exists_moebiusProj_eq`: it is twisted.
-/

open Set Function Topology
open DefectTQFT (IsPiecewiseAffine)

noncomputable section

namespace PLBlob.PLProducts

/-- A piecewise-linear function that has the sign of the product: the number `s` is clipped to the
interval between `-a` and `a`, with the sign of `a`. -/
def clip (a s : ℝ) : ℝ := (|a + s| - |a - s|) / 2

theorem clip_comm (a s : ℝ) : clip a s = clip s a := by rw [clip, clip, add_comm, abs_sub_comm]

theorem clip_neg (a s : ℝ) : clip a (-s) = -clip a s := by
  rw [clip, clip, sub_neg_eq_add, ← sub_eq_add_neg]; ring

theorem neg_clip (a s : ℝ) : clip (-a) s = -clip a s := by
  rw [clip_comm, clip_neg, clip_comm]

theorem clip_of_abs_le {a s : ℝ} (h : |s| ≤ a) : clip a s = s := by
  have := abs_le.1 h
  rw [clip, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring

theorem clip_eq_zero {a s : ℝ} (h : clip a s = 0) : a = 0 ∨ s = 0 := by
  have h1 : |a + s| = |a - s| := by rw [clip] at h; linarith
  have h2 := sq_abs (a + s)
  rw [h1, sq_abs] at h2
  exact mul_eq_zero.1 (by linarith)

/-- The points of the band: `(a, b)` runs twice around its core while it runs once around the
boundary of a square. -/
def bandPoint (p : ℝ × ℝ) (s : ℝ) : Fin 4 → ℝ :=
  ![|p.1| - |p.2|, clip p.1 p.2, clip p.1 s, clip p.2 s]

theorem bandPoint_neg (p : ℝ × ℝ) (s : ℝ) : bandPoint (-p) s = bandPoint p (-s) := by
  simp [bandPoint, clip_neg, neg_clip]

/-- The boundary of the square, on which `(a, b)` runs. -/
def diamond : Set (ℝ × ℝ) := {p | |p.1| + |p.2| = 2}

theorem eq_or_eq_neg {p q : ℝ × ℝ} (hp : p ∈ diamond) (hq : q ∈ diamond)
    (h0 : |p.1| - |p.2| = |q.1| - |q.2|) (h1 : clip p.1 p.2 = clip q.1 q.2) : q = p ∨ q = -p := by
  have hp : |p.1| + |p.2| = 2 := hp
  have hq : |q.1| + |q.2| = 2 := hq
  obtain ⟨a, b⟩ := p
  obtain ⟨a', b'⟩ := q
  dsimp only at *
  have ha : |a'| = |a| := by linarith
  have hb : |b'| = |b| := by linarith
  rcases abs_eq_abs.1 ha with rfl | rfl <;> rcases abs_eq_abs.1 hb with rfl | rfl
  · exact .inl rfl
  · rw [clip_neg] at h1
    rcases clip_eq_zero (show clip a' b = 0 by linarith) with rfl | rfl
    · exact .inr (by simp)
    · exact .inl (by simp)
  · rw [neg_clip] at h1
    rcases clip_eq_zero (show clip a b' = 0 by linarith) with rfl | rfl
    · exact .inl (by simp)
    · exact .inr (by simp)
  · exact .inr rfl

theorem bandPoint_injective {p : ℝ × ℝ} (hp : p ∈ diamond) {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1)
    (h : bandPoint p s = bandPoint p t) : s = t := by
  have h2 : clip p.1 s = clip p.1 t := congrFun h 2
  have h3 : clip p.2 s = clip p.2 t := congrFun h 3
  have key {a : ℝ} (ha : 1 ≤ |a|) (h : clip a s = clip a t) : s = t := by
    rcases le_total 0 a with h0 | h0
    · rw [abs_of_nonneg h0] at ha
      rwa [clip_of_abs_le (hs.trans ha), clip_of_abs_le (ht.trans ha)] at h
    · rw [abs_of_nonpos h0] at ha
      rw [← neg_neg a, neg_clip, neg_clip (-a), neg_inj] at h
      rwa [clip_of_abs_le (hs.trans ha), clip_of_abs_le (ht.trans ha)] at h
  have hp : |p.1| + |p.2| = 2 := hp
  rcases le_total 1 |p.1| with h | h
  exacts [key h h2, key (by linarith) h3]

/-- The **Möbius band** of width `r`; for `r = 0` it is its core, a circle. -/
def band (r : ℝ) : Set (Fin 4 → ℝ) := {x | ∃ p ∈ diamond, ∃ s, |s| ≤ r ∧ bandPoint p s = x}

/-- Two arcs of the boundary of the square, each a bit shorter than a half of it. -/
def arc (c : Bool) (t : ℝ) : ℝ × ℝ := cond c (2 - |t|, t) (t, 2 - |t|)

theorem arc_mem {c : Bool} {t : ℝ} (ht : |t| ≤ 3 / 2) : arc c t ∈ diamond := by
  have h : |(2 - |t|)| = 2 - |t| := abs_of_nonneg (by linarith)
  cases c
  · exact (congrArg (|t| + ·) h).trans (add_sub_cancel _ _)
  · exact (congrArg (· + |t|) h).trans (sub_add_cancel _ _)

theorem arc_ne_neg {c : Bool} {t u : ℝ} (ht : |t| ≤ 3 / 2) (hu : |u| ≤ 3 / 2) :
    arc c t ≠ -arc c u := by
  intro h
  have : 2 - |t| = -(2 - |u|) := by
    cases c
    exacts [congrArg Prod.snd h, congrArg Prod.fst h]
  linarith

theorem arc_injective {c : Bool} : Injective (arc c) := fun t u h => by
  cases c
  exacts [congrArg Prod.fst h, congrArg Prod.snd h]

/-- The arcs pass the points with one coordinate at least `1 / 2`, up to sign. -/
theorem exists_arc_eq {p : ℝ × ℝ} (hp : p ∈ diamond) {c : Bool}
    (h : 2⁻¹ ≤ cond c |p.1| |p.2|) : ∃ t, |t| ≤ 3 / 2 ∧ (p = arc c t ∨ p = -arc c t) := by
  have key {a b : ℝ} (hab : |a| + |b| = 2) (h : 2⁻¹ ≤ |b|) :
      ∃ t, |t| ≤ 3 / 2 ∧ (a = t ∧ b = 2 - |t| ∨ a = -t ∧ b = -(2 - |t|)) := by
    norm_num at h
    rcases le_total 0 b with h0 | h0
    · rw [abs_of_nonneg h0] at hab h
      exact ⟨a, by linarith, .inl ⟨rfl, by linarith⟩⟩
    · rw [abs_of_nonpos h0] at hab h
      exact ⟨-a, by rw [abs_neg]; linarith, .inr ⟨(neg_neg a).symm, by rw [abs_neg]; linarith⟩⟩
  cases c
  · exact (key hp h).imp fun t ⟨ht, h⟩ => ⟨ht, h.imp (fun h => Prod.ext h.1 h.2)
      fun h => Prod.ext h.1 h.2⟩
  · exact (key ((add_comm _ _).trans hp) h).imp fun t ⟨ht, h⟩ => ⟨ht,
      h.imp (fun h => Prod.ext h.2 h.1) fun h => Prod.ext h.2 h.1⟩

/-- The part of the band over an arc. -/
theorem mem_image_arc {r : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ band r) {c : Bool}
    (h : -1 ≤ cond c (x 0) (-x 0)) : ∃ t s, |t| ≤ 3 / 2 ∧ |s| ≤ r ∧ bandPoint (arc c t) s = x := by
  obtain ⟨p, hp, s, hs, rfl⟩ := hx
  have hp' : |p.1| + |p.2| = 2 := hp
  obtain ⟨t, ht, rfl | rfl⟩ := exists_arc_eq hp (c := c) (by
    cases c
    · have h : -1 ≤ -(|p.1| - |p.2|) := h
      show 2⁻¹ ≤ |p.2|
      norm_num; linarith
    · have h : -1 ≤ |p.1| - |p.2| := h
      show 2⁻¹ ≤ |p.1|
      norm_num; linarith)
  · exact ⟨t, s, ht, hs, rfl⟩
  · exact ⟨t, -s, ht, by rwa [abs_neg], (bandPoint_neg _ _).symm⟩

theorem isPiecewiseAffine_abs {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → ℝ}
    (hf : IsPiecewiseAffine f) : IsPiecewiseAffine fun x => |f x| := hf.max hf.neg

theorem isPiecewiseAffine_clip {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : V → ℝ}
    (hf : IsPiecewiseAffine f) (hg : IsPiecewiseAffine g) :
    IsPiecewiseAffine fun x => clip (f x) (g x) := by
  simp only [clip, div_eq_mul_inv]
  exact ((isPiecewiseAffine_abs (hf.add hg)).sub (isPiecewiseAffine_abs (hf.sub hg))).mul_const _

theorem isPiecewiseAffine_bandPoint (c : Bool) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : V → ℝ} (hf : IsPiecewiseAffine f) (hg : IsPiecewiseAffine g) :
    IsPiecewiseAffine fun x => bandPoint (arc c (f x)) (g x) := by
  have h1 : IsPiecewiseAffine fun x => (arc c (f x)).1 := by
    cases c
    exacts [hf, (IsPiecewiseAffine.const 2).sub (isPiecewiseAffine_abs hf)]
  have h2 : IsPiecewiseAffine fun x => (arc c (f x)).2 := by
    cases c
    exacts [(IsPiecewiseAffine.const 2).sub (isPiecewiseAffine_abs hf), hf]
  refine .pi fun i => ?_
  fin_cases i
  exacts [(isPiecewiseAffine_abs h1).sub (isPiecewiseAffine_abs h2), isPiecewiseAffine_clip h1 h2,
    isPiecewiseAffine_clip h1 hg, isPiecewiseAffine_clip h2 hg]

/-- The position on the arc. -/
def pos {n : ℕ} (u : Fin (n + 1) → ℝ) : ℝ := 3 * u 0 - 3 / 2

theorem abs_pos_le {n : ℕ} (u : cube (n + 1)) : |pos u.1| ≤ 3 / 2 := by
  have h0 : 0 ≤ u.1 0 := u.2.1 0
  have h1 : u.1 0 ≤ 1 := u.2.2 0
  exact abs_le.2 ⟨by rw [pos]; linarith, by rw [pos]; linarith⟩

theorem isPiecewiseAffine_pos {n : ℕ} : IsPiecewiseAffine (pos : (Fin (n + 1) → ℝ) → ℝ) :=
  ((IsPiecewiseAffine.id.apply 0).const_mul 3).sub (.const _)

/-- A chart of the core. -/
def coreChart (c : Bool) (u : cube 1) : band 0 :=
  ⟨bandPoint (arc c (pos u.1)) 0, _, arc_mem (abs_pos_le u), 0, abs_zero.le, rfl⟩

/-- A chart of the band. -/
def bandChart (c : Bool) (u : cube 2) : band 1 :=
  ⟨bandPoint (arc c (pos u.1)) (2 * u.1 1 - 1), _, arc_mem (abs_pos_le u), 2 * u.1 1 - 1, by
    have h0 : 0 ≤ u.1 1 := u.2.1 1
    have h1 : u.1 1 ≤ 1 := u.2.2 1
    exact abs_le.2 ⟨by linarith, by linarith⟩, rfl⟩

theorem isPL_coreChart (c : Bool) : IsPL (coreChart c) :=
  isPL_of_isPiecewiseAffine (isPiecewiseAffine_bandPoint c isPiecewiseAffine_pos (.const 0))
    fun u hu => (coreChart c ⟨u, hu⟩).2

theorem isPL_bandChart (c : Bool) : IsPL (bandChart c) :=
  isPL_of_isPiecewiseAffine (isPiecewiseAffine_bandPoint c isPiecewiseAffine_pos
    (((IsPiecewiseAffine.id.apply 1).const_mul 2).sub (.const 1)))
    fun u hu => (bandChart c ⟨u, hu⟩).2

/-- Points of the arcs over one point of the core are equal. -/
theorem eq_of_bandPoint_eq {c : Bool} {t u s s' : ℝ} (ht : |t| ≤ 3 / 2) (hu : |u| ≤ 3 / 2)
    (h0 : bandPoint (arc c t) s 0 = bandPoint (arc c u) s' 0)
    (h1 : bandPoint (arc c t) s 1 = bandPoint (arc c u) s' 1) : t = u := by
  rcases eq_or_eq_neg (arc_mem ht) (arc_mem hu) h0 h1 with h | h
  exacts [arc_injective h.symm, (arc_ne_neg hu ht h).elim]

theorem coreChart_injective (c : Bool) : Injective (coreChart c) := fun u v h => by
  have h := congrArg Subtype.val h
  have h1 := eq_of_bandPoint_eq (s := 0) (s' := 0) (abs_pos_le u) (abs_pos_le v) (congrFun h 0)
    (congrFun h 1)
  refine Subtype.ext (funext (Fin.forall_fin_one.2 ?_))
  rw [pos, pos] at h1
  linarith

theorem abs_two_mul_sub_one_le (u : cube 2) : |2 * u.1 1 - 1| ≤ 1 := by
  have h0 : 0 ≤ u.1 1 := u.2.1 1
  have h1 : u.1 1 ≤ 1 := u.2.2 1
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem bandChart_injective (c : Bool) : Injective (bandChart c) := fun u v h => by
  have h := congrArg Subtype.val h
  have h1 := eq_of_bandPoint_eq (s := 2 * u.1 1 - 1) (s' := 2 * v.1 1 - 1) (abs_pos_le u)
    (abs_pos_le v) (congrFun h 0) (congrFun h 1)
  have h2 : bandPoint (arc c (pos u.1)) (2 * u.1 1 - 1) =
    bandPoint (arc c (pos v.1)) (2 * v.1 1 - 1) := h
  rw [h1] at h2
  have h3 := bandPoint_injective (arc_mem (abs_pos_le v)) (abs_two_mul_sub_one_le u)
    (abs_two_mul_sub_one_le v) h2
  refine Subtype.ext (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
  · rw [pos, pos] at h1
    linarith
  · linarith

/-- The part of the band over an arc is a neighbourhood of its interior points. -/
theorem eventually_exists_arc {r : ℝ} {x : band r} {c : Bool} (hx : -1 < cond c (x.1 0) (-x.1 0)) :
    ∀ᶠ z : band r in 𝓝 x, ∃ v ∈ Icc (0 : ℝ) 1, ∃ s, |s| ≤ r ∧
      bandPoint (arc c (3 * v - 3 / 2)) s = z.1 := by
  have h : Continuous fun z : band r => cond c (z.1 0) (-z.1 0) := by
    have : Continuous fun z : band r => z.1 0 := (continuous_apply 0).comp continuous_subtype_val
    cases c
    exacts [this.neg, this]
  filter_upwards [h.continuousAt.eventually (eventually_ge_nhds hx)] with z hz
  obtain ⟨t, s, ht, hs, hz⟩ := mem_image_arc z.2 hz
  have := abs_le.1 ht
  refine ⟨(t + 3 / 2) / 3, ⟨by linarith, by linarith⟩, s, hs, ?_⟩
  rwa [show 3 * ((t + 3 / 2) / 3) - 3 / 2 = t by ring]

/-- The charts cover neighbourhoods of the points of the core. -/
theorem range_coreChart_mem {x : band 0} {c : Bool} (hx : -1 < cond c (x.1 0) (-x.1 0)) :
    range (coreChart c) ∈ 𝓝 x := by
  filter_upwards [eventually_exists_arc hx] with z ⟨v, hv, s, hs, hz⟩
  obtain rfl : s = 0 := abs_nonpos_iff.1 hs
  exact ⟨⟨fun _ => v, fun _ => hv.1, fun _ => hv.2⟩, Subtype.ext hz⟩

theorem exists_bandChart_eq {c : Bool} {v s : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (hs : |s| ≤ 1) :
    ∃ u : cube 2, u.1 0 = v ∧ (bandChart c u).1 = bandPoint (arc c (3 * v - 3 / 2)) s := by
  have := abs_le.1 hs
  refine ⟨⟨![v, (s + 1) / 2], Fin.forall_fin_two.2 ⟨hv.1, ?_⟩, Fin.forall_fin_two.2 ⟨hv.2, ?_⟩⟩,
    rfl, congrArg (bandPoint (arc c (3 * v - 3 / 2))) ?_⟩
  · show 0 ≤ (s + 1) / 2
    linarith
  · show (s + 1) / 2 ≤ 1
    linarith
  · show 2 * ((s + 1) / 2) - 1 = s
    ring

/-- The charts cover neighbourhoods of the points of the band. -/
theorem range_bandChart_mem {x : band 1} {c : Bool} (hx : -1 < cond c (x.1 0) (-x.1 0)) :
    range (bandChart c) ∈ 𝓝 x := by
  filter_upwards [eventually_exists_arc hx] with z ⟨v, hv, s, hs, hz⟩
  obtain ⟨u, -, hu⟩ := exists_bandChart_eq (c := c) hv hs
  exact ⟨u, Subtype.ext (hu.trans hz)⟩

theorem exists_lt_cond (x : ℝ) : ∃ c : Bool, -1 < cond c x (-x) := by
  rcases lt_or_ge (-1) x with h | h
  exacts [⟨true, h⟩, ⟨false, show -1 < -x by linarith⟩]

/-- A compact set with charts from cubes is a manifold. -/
theorem isLocallyCube_of_range {k : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {P : Set V} {x : P} {f : cube k → P} (hf : IsPL f) (hfi : Injective f)
    (h : range f ∈ 𝓝 x) : IsLocallyCube k P x.1 := by
  obtain ⟨e, -⟩ := PLTopology.exists_plHomeo_range (X := cubeManifold k) hf hfi
  exact ⟨_, Subtype.coe_image_subset _ _, mem_nhds_subtype_iff_nhdsWithin.1 h, ⟨e.symm⟩⟩

theorem isCompact_of_range {k : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : Set V} {f : Bool → cube k → P} (hf : ∀ c, IsPL (f c)) (h : ∀ x, ∃ c, range (f c) ∈ 𝓝 x) :
    IsCompact P := by
  refine isCompact_iff_compactSpace.2 ⟨?_⟩
  rw [← eq_univ_of_forall (s := ⋃ c, range (f c)) fun x =>
    let ⟨c, hc⟩ := h x; mem_iUnion.2 ⟨c, mem_of_mem_nhds hc⟩]
  exact isCompact_iUnion fun c => isCompact_range (hf c).continuous

/-- The core of the Möbius band, a circle. -/
def core : Manifold 1 where
  ambientDim := 4
  carrier := band 0
  isCompact := isCompact_of_range isPL_coreChart fun x =>
    (exists_lt_cond (x.1 0)).imp fun _ => range_coreChart_mem
  isLocallyCube x hx :=
    let ⟨c, hc⟩ := exists_lt_cond (x 0)
    isLocallyCube_of_range (isPL_coreChart c) (coreChart_injective c)
      (range_coreChart_mem (x := ⟨x, hx⟩) hc)

/-- The **Möbius band**. -/
def moebius : Manifold 2 where
  ambientDim := 4
  carrier := band 1
  isCompact := isCompact_of_range isPL_bandChart fun x =>
    (exists_lt_cond (x.1 0)).imp fun _ => range_bandChart_mem
  isLocallyCube x hx :=
    let ⟨c, hc⟩ := exists_lt_cond (x 0)
    isLocallyCube_of_range (isPL_bandChart c) (bandChart_injective c)
      (range_bandChart_mem (x := ⟨x, hx⟩) hc)

theorem clip_zero (a : ℝ) : clip a 0 = 0 := by simp [clip]

/-- The projection of the Möbius band to its core. -/
def moebiusProj (x : moebius) : core :=
  ⟨![x.1 (0 : Fin 4), x.1 (1 : Fin 4), 0, 0], by
    obtain ⟨p, hp, s, -, hx⟩ := x.2
    refine ⟨p, hp, 0, abs_zero.le, ?_⟩
    rw [← hx, bandPoint, bandPoint, clip_zero, clip_zero]
    rfl⟩

theorem moebiusProj_eq_iff {x : moebius} {y : core} :
    moebiusProj x = y ↔ x.1 (0 : Fin 4) = y.1 (0 : Fin 4) ∧ x.1 (1 : Fin 4) = y.1 (1 : Fin 4) := by
  refine ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ => Subtype.ext (funext fun i => ?_)⟩
  obtain ⟨p, -, s, hs, hy⟩ := y.2
  obtain rfl : s = 0 := abs_nonpos_iff.1 hs
  have h2 : y.1 (2 : Fin 4) = 0 := (congrFun hy 2).symm.trans (clip_zero _)
  have h3 : y.1 (3 : Fin 4) = 0 := (congrFun hy 3).symm.trans (clip_zero _)
  fin_cases i
  exacts [h0, h1, h2.symm, h3.symm]

/-- **The Möbius band is twisted**: no continuous function on it is injective on all fibres. -/
theorem exists_moebiusProj_eq {h : moebius → ℝ} (hh : Continuous h) :
    ∃ x y, x ≠ y ∧ moebiusProj x = moebiusProj y ∧ h x = h y := by
  have hp (a : Icc (-2 : ℝ) 2) : arc false a ∈ diamond := by
    have h : |(2 - |a.1|)| = 2 - |a.1| := abs_of_nonneg (sub_nonneg.2 (abs_le.2 a.2))
    exact (congrArg (|a.1| + ·) h).trans (add_sub_cancel _ _)
  have hs (c : Bool) : |cond c (1 : ℝ) (-1)| ≤ 1 := by cases c <;> simp
  let x (c : Bool) (a : Icc (-2 : ℝ) 2) : moebius :=
    ⟨bandPoint (arc false a) (cond c 1 (-1)), _, hp a, _, hs c, rfl⟩
  have hx (c) : Continuous fun a => h (x c a) :=
    hh.comp (((isPiecewiseAffine_bandPoint false .id (.const _)).continuous.comp
      continuous_subtype_val).subtype_mk _)
  have h2 (c) : x c ⟨-2, by norm_num⟩ = x (!c) ⟨2, by norm_num⟩ := by
    refine Subtype.ext ?_
    have h3 : arc false (-2) = -arc false 2 := by simp [arc]
    show bandPoint (arc false (-2)) _ = bandPoint (arc false 2) _
    rw [h3, bandPoint_neg]
    cases c <;> simp
  obtain ⟨a, ha⟩ : ∃ a, h (x true a) - h (x false a) = 0 := by
    have hc := (hx true).sub (hx false)
    have : PreconnectedSpace (Icc (-2 : ℝ) 2) :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
    rcases le_total (h (x true ⟨2, by norm_num⟩)) (h (x false ⟨2, by norm_num⟩)) with h' | h'
    · refine mem_range_of_exists_le_of_exists_ge hc ⟨_, sub_nonpos.2 h'⟩ ⟨⟨-2, by norm_num⟩, ?_⟩
      rw [h2, h2]
      exact sub_nonneg.2 h'
    · refine mem_range_of_exists_le_of_exists_ge hc ⟨⟨-2, by norm_num⟩, ?_⟩ ⟨_, sub_nonneg.2 h'⟩
      rw [h2, h2]
      exact sub_nonpos.2 h'
  refine ⟨x true a, x false a, fun h => ?_, Subtype.ext rfl, sub_eq_zero.1 ha⟩
  have h := bandPoint_injective (hp a) (hs true) (hs false) (congrArg Subtype.val h)
  norm_num at h

/-- The square is the product of two intervals. -/
def squareHomeo : PLHomeo (cube 2) (cube 1 ×ˢ cube 1) :=
  .ofPiecewiseAffine (f := fun x => (fun _ => x 0, fun _ => x 1)) (g := fun p => ![p.1 0, p.2 0])
    ((IsPiecewiseAffine.pi fun _ => .apply .id 0).prodMk (.pi fun _ => .apply .id 1))
    (.pi (Fin.forall_fin_two.2 ⟨.apply .fst 0, .apply .snd 0⟩))
    (fun _ hx => ⟨⟨fun _ => hx.1 0, fun _ => hx.2 0⟩, fun _ => hx.1 1, fun _ => hx.2 1⟩)
    (fun _ hp => ⟨Fin.forall_fin_two.2 ⟨hp.1.1 0, hp.2.1 0⟩,
      Fin.forall_fin_two.2 ⟨hp.1.2 0, hp.2.2 0⟩⟩)
    (fun _ _ => funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)) fun _ _ => Prod.ext
      (funext (Fin.forall_fin_one.2 rfl)) (funext (Fin.forall_fin_one.2 rfl))

theorem bijOn_bandChart (c : Bool) (u : cube 1) :
    BijOn (bandChart c) {z | (squareHomeo z).1.1 = u} (moebiusProj ⁻¹' {coreChart c u}) := by
  refine ⟨fun z hz => ?_, (bandChart_injective c).injOn, fun x hx => ?_⟩
  · have h : pos z.1 = pos u.1 := congrArg (fun t => 3 * t - 3 / 2) (congrFun hz 0)
    refine moebiusProj_eq_iff.2 ⟨congrArg (fun t => |(arc c t).1| - |(arc c t).2|) h,
      congrArg (fun t => clip (arc c t).1 (arc c t).2) h⟩
  · obtain ⟨h0, h1⟩ := moebiusProj_eq_iff.1 hx
    obtain ⟨p, hp, s, hs, hxs⟩ := x.2
    have hu := arc_mem (c := c) (abs_pos_le u)
    have key : ∃ s, |s| ≤ 1 ∧ bandPoint (arc c (pos u.1)) s = x.1 := by
      rcases eq_or_eq_neg hu hp ((h0.symm.trans (congrFun hxs 0).symm))
        (h1.symm.trans (congrFun hxs 1).symm) with rfl | rfl
      exacts [⟨s, hs, hxs⟩, ⟨-s, by rwa [abs_neg], by rw [← bandPoint_neg, hxs]⟩]
    obtain ⟨s, hs, hxs⟩ := key
    obtain ⟨z, hz, hz'⟩ := exists_bandChart_eq (c := c) ⟨u.2.1 0, u.2.2 0⟩ hs
    exact ⟨z, funext (Fin.forall_fin_one.2 hz), Subtype.ext (hz'.trans hxs)⟩

/-- **The Möbius band is locally a product.** -/
theorem exists_isDegeneracy_moebius (y : core) :
    ∃ (i : stdSimplex ℝ (Fin 2) → core) (j : stdSimplex ℝ (Fin 3) → moebius)
      (b : stdSimplex ℝ (Fin 2)), IsPL i ∧ IsPL j ∧ i b = y ∧ 0 < b 0 ∧
        ∃ B ∈ 𝓝 b, IsClosed B ∧ InjOn i B ∧ i '' B ∈ 𝓝 y ∧
          ∀ c ∈ B, BijOn j (stdSimplex.map (collapse 1 1) ⁻¹' {c}) (moebiusProj ⁻¹' {i c}) := by
  obtain ⟨c, hc⟩ := exists_lt_cond (y.1 (0 : Fin 4))
  exact exists_isDegeneracy_of_chart (m := 1) (X := cubeManifold 1) (Z := cubeManifold 2)
    squareHomeo (isPL_coreChart c) (coreChart_injective c) (isPL_bandChart c) (bijOn_bandChart c)
    (range_coreChart_mem hc)

end PLBlob.PLProducts

end
