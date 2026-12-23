/-
The cusp chart of a boundary cusp of a tree of translates of finitely many ideal triangles.
-/
import Canon.Lemmas.QuantumTrace.Isotopy.HalfPlaneCuspChart
import Canon.Lemmas.Surface.IdealRealization.FanChain
import Canon.Lemmas.Surface.IdealRealization.Incidence

/-!
# The cusp chart of a boundary cusp of the universal cover

Let the triangles of a tree of ideal triangles be the translates `(g, f)` of finitely many
triangles `f` by the elements of a group `G` acting on the glued space by translation of the
triangles, with the vertices named by cusps, as in
`Canon/Lemmas/QuantumTrace/Isotopy/TranslateCuspChart.lean`: the shape of the universal cover of
a surface with an ideal triangulation.

At a cusp `v` with a corner that is followed by no corner, or follows no corner, the corners
form a finite chain (`Surface.IdealRealization.exists_cornerNext_chain`): this is a cusp over a
puncture on the boundary of the surface.  The points of height at least `2 / 3` at `v` are then
the image of a boundary cusp chart in the sense of `Surface.IsBoundaryCuspChart`: a closed
embedding of the half strip `[0, 1] × (0, 1]`, whose two vertical sides go to the two boundary
sides of the glued space that end at the cusp, and which no element of the group other than the
identity moves to a set meeting it.

The chart is also given on the half strip `{0 < im, 0 ≤ re ≤ 1}` of the complex plane, the cusp
lying at `im → +∞`, in the form in which a homeomorphism of the glued space is normalised near
the cusp.

## Main statements

* `Surface.IdealRealization.IsFan.isClosedEmbedding_fanMap_Ico`: the map of the rectangle of a
  finite fan is a closed embedding.
* `Surface.IdealRealization.exists_isBoundaryCuspChart`: the cusp chart at a boundary cusp, with
  the height at the cusp of the point with the coordinates `(x, r)` equal to `1 - r / 3`.
* `Surface.IdealRealization.exists_halfStrip_cuspChart`: the chart on the half strip of the
  complex plane.
* `Surface.IdealRealization.exists_le_of_tendsto_cusp`: what a map that keeps the cusp does to a
  chart with a height function.
* `Surface.IdealRealization.re_eq_iff_of_image_sideSet`: a map that keeps the two boundary sides
  at the cusp keeps the two vertical sides of the half strip.
-/

open Set Topology Filter

namespace Surface

namespace IdealRealization

section Fan

variable {F E : Type*} {side : F → Fin 3 → E} {a : ℤ → F} {k : ℤ → Fin 3}

/-- Every number `t` of the interval `[0, n]` lies between `i` and `i + 1`, where `i` is the
smaller of the integral part of `t` and `n - 1`. -/
theorem min_floor_mem {n : ℕ} (hn : 0 < n) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) n) :
    min ⌊t⌋ ((n : ℤ) - 1) ∈ Ico (0 : ℤ) n ∧ ((min ⌊t⌋ ((n : ℤ) - 1) : ℤ) : ℝ) ≤ t ∧
      t ≤ (min ⌊t⌋ ((n : ℤ) - 1) : ℤ) + 1 := by
  obtain ⟨h0, h1⟩ := ht
  have hf0 : 0 ≤ ⌊t⌋ := Int.floor_nonneg.2 h0
  have hfn : ⌊t⌋ ≤ n := by
    have : ⌊t⌋ ≤ ⌊(n : ℝ)⌋ := Int.floor_le_floor h1
    simpa using this
  rcases le_or_gt ⌊t⌋ ((n : ℤ) - 1) with h | h
  · rw [min_eq_left h]
    exact ⟨⟨hf0, by omega⟩, Int.floor_le t, (Int.lt_floor_add_one t).le⟩
  · rw [min_eq_right h.le]
    have e : ⌊t⌋ = n := by omega
    have ht' : (n : ℝ) ≤ t := by
      have := Int.floor_le t
      rw [e] at this
      exact_mod_cast this
    refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
    · push_cast
      linarith
    · push_cast
      linarith

/-- The intervals `[i, i + 1]`, for `0 ≤ i < n`, cover the interval `[0, n]`. -/
theorem fanDomain_Ico {n : ℕ} (hn : 0 < n) : fanDomain (Ico (0 : ℤ) n) = Icc (0 : ℝ) n := by
  ext t
  rw [mem_fanDomain]
  constructor
  · rintro ⟨i, ⟨hi0, hin⟩, h1, h2⟩
    have h3 : (0 : ℝ) ≤ i := by exact_mod_cast hi0
    have h4 : (i : ℝ) + 1 ≤ n := by exact_mod_cast Int.add_one_le_iff.2 hin
    exact ⟨by linarith, by linarith⟩
  · intro ht
    obtain ⟨h1, h2, h3⟩ := min_floor_mem hn t ht
    exact ⟨_, h1, h2, h3⟩

/-- **The map of the rectangle of a finite fan is a closed embedding** of the half strip
`[0, 1] × (0, 1]` in the glued space, for a fan of `n` corners: the abscissa is multiplied by
`n`. -/
theorem IsFan.isClosedEmbedding_fanMap_Ico (hs : SideLeTwo side) {n : ℕ} (hn : 0 < n)
    (h : IsFan side a k (Ico (0 : ℤ) n)) :
    IsClosedEmbedding fun q : Icc (0 : ℝ) 1 × Ioc (0 : ℝ) 1 =>
      fanMap side a k (fun t => min ⌊t⌋ ((n : ℤ) - 1)) ((n : ℝ) * q.1, q.2) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hidx : ∀ t ∈ fanDomain (Ico (0 : ℤ) n), min ⌊t⌋ ((n : ℤ) - 1) ∈ Ico (0 : ℤ) n ∧
      ((min ⌊t⌋ ((n : ℤ) - 1) : ℤ) : ℝ) ≤ t ∧ t ≤ (min ⌊t⌋ ((n : ℤ) - 1) : ℤ) + 1 :=
    fun t ht => min_floor_mem hn t (by rwa [fanDomain_Ico hn] at ht)
  -- the half strip, as a rectangle of the strip
  let σ : Icc (0 : ℝ) 1 × Ioc (0 : ℝ) 1 → ℝ × Ioc (0 : ℝ) 1 := fun q => ((n : ℝ) * q.1, q.2)
  have hσ : IsClosedEmbedding σ :=
    ((Homeomorph.mulLeft₀ (n : ℝ) hn0).isClosedEmbedding.comp
      isClosed_Icc.isClosedEmbedding_subtypeVal).prodMap IsClosedEmbedding.id
  have hσD : ∀ q, σ q ∈ fanDomain (Ico (0 : ℤ) n) ×ˢ (univ : Set (Ioc (0 : ℝ) 1)) := by
    intro q
    refine ⟨?_, mem_univ _⟩
    rw [fanDomain_Ico hn]
    have h0 := q.1.2.1
    have h1 := q.1.2.2
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    exact ⟨by positivity, by nlinarith⟩
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap ?_ ?_ ?_
  · exact (h.continuousOn_fanMap hidx).comp_continuous hσ.continuous hσD
  · intro q q' e
    exact hσ.injective (h.injOn_fanMap hs hidx (hσD q) (hσD q') e)
  · intro A hA
    have himage : (fun q : Icc (0 : ℝ) 1 × Ioc (0 : ℝ) 1 =>
        fanMap side a k (fun t => min ⌊t⌋ ((n : ℤ) - 1)) ((n : ℝ) * q.1, q.2)) '' A =
          fanMap side a k (fun t => min ⌊t⌋ ((n : ℤ) - 1)) '' (σ '' A) := by
      rw [image_image]
    rw [himage]
    refine h.isClosed_image_fanMap hs hidx (hσ.isClosedMap A hA) ?_
    rintro _ ⟨q, -, rfl⟩
    exact hσD q

/-- Two corners of the ideal triangle that share a point of height at least `2 / 3` are corners
at the same vertex. -/
theorem eq_of_cornerPoint_eq {k k' : Fin 3} {θ θ' : ℝ} {r r' : Ioc (0 : ℝ) 1}
    (h : cornerPoint k θ r = cornerPoint k' θ' r') : k = k' := by
  by_contra hne
  have h1 : (cornerPoint k θ r : Fin 3 → ℝ) k' = 1 - r' / 3 := by
    rw [h]
    exact cornerPoint_self _ _ _
  have h2 : (cornerPoint k θ r : Fin 3 → ℝ) k = 1 - r / 3 := cornerPoint_self _ _ _
  have hsum := (cornerPoint k θ r).2.1.2
  have hnn := (cornerPoint k θ r).2.1.1
  have hle : (cornerPoint k θ r : Fin 3 → ℝ) k + (cornerPoint k θ r : Fin 3 → ℝ) k' ≤
      ∑ x, (cornerPoint k θ r : Fin 3 → ℝ) x := by
    rw [← Finset.sum_pair hne]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => hnn x
  rw [hsum] at hle
  have := r.2.2
  have := r'.2.2
  linarith

end Fan

variable {G F₀ E C : Type*} [Group G] {side' : G × F₀ → Fin 3 → E}
  {vert : G × F₀ → Fin 3 → C} [MulAction G (IdealRealization side')] [MulAction G C]

omit [MulAction G C] in
/-- **The cusp chart of a boundary cusp.**  Let the triangles of a tree be the translates
`(g, f)` of finitely many triangles by the elements of a group `G` that acts on the glued
space by translation of the triangles, respecting the labels of the sides.  Let `v` be a cusp
with a corner that is followed by no corner or follows no corner, any two corners at `v` being
joined by a chain of adjacent corners.  Then there is a boundary cusp chart `χ` whose image is
the set of the points of height at least `2 / 3` at `v`: the height at `v` of the point with
the coordinates `(x, r)` is `1 - r / 3`.  The points with `x = 0` are the points of the chart
on one boundary side of the glued space, and the points with `x = 1` those on another boundary
side. -/
theorem exists_isBoundaryCuspChart [Finite F₀] (htree : IsTreeLabelling side')
    (hV : IsVertexLabelling side' vert)
    (hmk : ∀ (g : G) (p : G × F₀) (x : idealTriangle),
      g • IdealRealization.mk side' p x = IdealRealization.mk side' (g * p.1, p.2) x)
    (hmul : ∀ (g : G) (p q : G × F₀) (k l : Fin 3), side' p k = side' q l →
      side' (g * p.1, p.2) k = side' (g * q.1, q.2) l)
    {v : C}
    (hbd : ∃ p : (G × F₀) × Fin 3, vert p.1 p.2 = v ∧
      ((∀ q, ¬ CornerNext side' p q) ∨ ∀ q, ¬ CornerNext side' q p))
    (hfan : ∀ p q : (G × F₀) × Fin 3, vert p.1 p.2 = v → vert q.1 q.2 = v →
      Relation.ReflTransGen (FanAdj side') p q) :
    ∃ (χ : Icc (0 : ℝ) 1 × Ioc (0 : ℝ) 1 → IdealRealization side') (a₀ : G × F₀) (k₀ : Fin 3)
      (a₁ : G × F₀) (k₁ : Fin 3), IsBoundaryCuspChart G χ ∧
      (∀ q, hV.cuspHeight v (χ q) = 1 - q.2 / 3) ∧
      (∀ z, 2 / 3 ≤ hV.cuspHeight v z → z ∈ range χ) ∧
      IsBoundarySide side' a₀ k₀ ∧ IsBoundarySide side' a₁ k₁ ∧
      (∀ q, χ q ∈ sideSet side' a₀ k₀ ↔ (q.1 : ℝ) = 0) ∧
      ∀ q, χ q ∈ sideSet side' a₁ k₁ ↔ (q.1 : ℝ) = 1 := by
  have hs := htree.sideLeTwo
  obtain ⟨n, s, hn, hstep, hfirst, hlast, hsv, hall, hinjb⟩ :=
    exists_cornerNext_chain hs hV hmul hbd hfan
  set a : ℤ → G × F₀ := fun i => (s i).1 with ha
  set k : ℤ → Fin 3 := fun i => (s i).2 with hk
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn0 : (n : ℝ) ≠ 0 := hn'.ne'
  -- the two boundary sides at the cusp
  have hb0 : IsBoundarySide side' (a 0) (k 0 + 2) := by
    rintro ⟨g, l⟩ e
    by_contra hne
    exact hfirst (g, l) ⟨e, hne⟩
  have hb1 : IsBoundarySide side' (a (n - 1)) (k (n - 1)) := by
    rintro ⟨g, l⟩ e
    by_contra hne
    refine hlast (g, l + 1) ⟨?_, ?_⟩
    · change side' (s (n - 1)).1 (s (n - 1)).2 = side' g (l + 1 + 2)
      rw [fin3_add_one_add_two]
      exact e.symm
    · change ((s (n - 1)).1, (s (n - 1)).2) ≠ (g, l + 1 + 2)
      rw [fin3_add_one_add_two]
      exact fun e' => hne e'.symm
  -- the fan
  have hF : IsFan side' a k (Ico (0 : ℤ) n) := by
    refine htree.isFan ordConnected_Ico (fun i hi hi1 => hstep i hi.1 hi1.2) ?_ ?_
    · intro i hi hi1 g l e
      obtain rfl : i = (n : ℤ) - 1 := by
        have h1 := hi.1
        have h2 := hi.2
        have h3 : ¬ (0 ≤ i + 1 ∧ i + 1 < n) := hi1
        omega
      exact hb1 (g, l) e
    · intro i hi hi1 g l e
      obtain rfl : i = 0 := by
        have h1 := hi.1
        have h2 := hi.2
        have h3 : ¬ (0 ≤ i - 1 ∧ i - 1 < n) := hi1
        omega
      exact hb0 (g, l) e
  have hidx : ∀ t ∈ fanDomain (Ico (0 : ℤ) n), min ⌊t⌋ ((n : ℤ) - 1) ∈ Ico (0 : ℤ) n ∧
      ((min ⌊t⌋ ((n : ℤ) - 1) : ℤ) : ℝ) ≤ t ∧ t ≤ (min ⌊t⌋ ((n : ℤ) - 1) : ℤ) + 1 :=
    fun t ht => min_floor_mem hn t (by rwa [fanDomain_Ico hn] at ht)
  have hemb := hF.isClosedEmbedding_fanMap_Ico hs hn
  set χ : Icc (0 : ℝ) 1 × Ioc (0 : ℝ) 1 → IdealRealization side' := fun q =>
    fanMap side' a k (fun t => min ⌊t⌋ ((n : ℤ) - 1)) ((n : ℝ) * q.1, q.2) with hχ
  have hmem : ∀ q : Icc (0 : ℝ) 1 × Ioc (0 : ℝ) 1,
      (n : ℝ) * q.1 ∈ fanDomain (Ico (0 : ℤ) n) := by
    intro q
    rw [fanDomain_Ico hn]
    have h0 := q.1.2.1
    have h1 := q.1.2.2
    exact ⟨by positivity, by nlinarith⟩
  -- the value of the chart on the rectangle of a corner
  have hχi : ∀ (q : Icc (0 : ℝ) 1 × Ioc (0 : ℝ) 1) (i : ℤ), i ∈ Ico (0 : ℤ) n →
      (i : ℝ) ≤ n * q.1 → (n : ℝ) * q.1 ≤ i + 1 →
      χ q = IdealRealization.mk side' (a i) (cornerPoint (k i) ((n : ℝ) * q.1 - i) q.2) :=
    fun q i hi h1 h2 => hF.fanMap_eq hidx hi h1 h2 q.2
  have hheight : ∀ q, hV.cuspHeight v (χ q) = 1 - q.2 / 3 := fun q =>
    cuspHeight_fanMap hV (fun i hi => hsv i hi.1 hi.2) hidx (hmem q) _
  have hsurj : ∀ z, 2 / 3 ≤ hV.cuspHeight v z → z ∈ range χ := by
    intro z hz
    obtain ⟨t, r, ht, e⟩ := hF.exists_fanMap_eq hV
      (fun f j hfj => by
        obtain ⟨i, hi0, hin, hi⟩ := hall (f, j) hfj
        exact ⟨i, ⟨hi0, hin⟩, (congrArg Prod.fst hi).symm, (congrArg Prod.snd hi).symm⟩)
      hidx hz
    rw [fanDomain_Ico hn] at ht
    refine ⟨(⟨t / n, div_nonneg ht.1 hn'.le, (div_le_one hn').2 ht.2⟩, r), ?_⟩
    rw [← e]
    change fanMap side' a k (fun t => min ⌊t⌋ ((n : ℤ) - 1)) ((n : ℝ) * (t / n), r) = _
    rw [mul_div_cancel₀ _ hn0]
  -- only the identity moves the region to a set that meets it
  have hone : ∀ g : G, ((fun z => g • z) '' range χ ∩ range χ).Nonempty → g = 1 := by
    rintro g ⟨z, ⟨y, ⟨q, rfl⟩, rfl⟩, ⟨q', e⟩⟩
    simp only at e
    obtain ⟨hi, hi1, hi2⟩ := hidx _ (hmem q)
    set i : ℤ := min ⌊(n : ℝ) * q.1⌋ ((n : ℤ) - 1) with hi_def
    have e' : IdealRealization.mk side' (g * (a i).1, (a i).2)
        (cornerPoint (k i) ((n : ℝ) * q.1 - i) q.2) =
          fanMap side' a k (fun t => min ⌊t⌋ ((n : ℤ) - 1)) ((n : ℝ) * q'.1, q'.2) := by
      rw [← hmk, ← hχi q i hi hi1 hi2]
      exact e.symm
    obtain ⟨j, hj, haj, -, -, hx⟩ := (hF.mk_eq_fanMap_iff hs hidx (hmem q') _ _ _).1 e'
    have hkk : k i = k j := eq_of_cornerPoint_eq hx
    have h6 : (a i).2 = (a j).2 := (Prod.mk.inj haj).2
    have hij : i = j := hinjb i j hi.1 hi.2 hj.1 hj.2 h6 hkk
    have h5 : g * (a i).1 = (a j).1 := (Prod.mk.inj haj).1
    rw [← hij] at h5
    exact mul_eq_right.1 h5
  refine ⟨χ, a 0, k 0 + 2, a (n - 1), k (n - 1), ⟨hemb, ?_, hone⟩, hheight, hsurj, hb0, hb1,
    ?_, ?_⟩
  · -- the part below the height `1` is open
    have himage : χ '' {q | (q.2 : ℝ) < 1} = {z | 2 / 3 < hV.cuspHeight v z} := by
      ext z
      constructor
      · rintro ⟨q, hq, rfl⟩
        change 2 / 3 < hV.cuspHeight v (χ q)
        rw [hheight]
        have hq' : (q.2 : ℝ) < 1 := hq
        linarith
      · intro hz
        have hz' : 2 / 3 < hV.cuspHeight v z := hz
        obtain ⟨q, rfl⟩ := hsurj z hz'.le
        refine ⟨q, ?_, rfl⟩
        rw [hheight] at hz'
        change (q.2 : ℝ) < 1
        linarith
    rw [himage]
    exact isOpen_lt continuous_const (hV.continuous_cuspHeight v)
  · -- the side `x = 0`
    intro q
    have hr0 : (0 : ℝ) < q.2 := q.2.2.1
    constructor
    · intro hq
      obtain ⟨hi, hi1, hi2⟩ := hidx _ (hmem q)
      set i : ℤ := min ⌊(n : ℝ) * q.1⌋ ((n : ℤ) - 1) with hi_def
      rw [hχi q i hi hi1 hi2] at hq
      obtain ⟨m, hm, hu⟩ := (mk_mem_sideSet_iff hs).1 hq
      have hm' := hb0 (a i, m) hm
      have hai : a i = a 0 := (Prod.mk.inj hm').1
      have hi0 : i = 0 := hF.injective i 0 hi ⟨le_rfl, by exact_mod_cast hn⟩ hai
      obtain rfl : m = k 0 + 2 := (Prod.mk.inj hm').2
      rw [hi0] at hu hi1 hi2
      rw [fin3_add_two_add_two, cornerPoint_add_one _ (by linarith) (by linarith)] at hu
      have h3 : (n : ℝ) * q.1 - ((0 : ℤ) : ℝ) = 0 := by
        rcases mul_eq_zero.1 hu with h | h
        · exact absurd h (by positivity)
        · exact h
      have h4 : (n : ℝ) * q.1 = 0 := by
        push_cast at h3
        linarith
      rcases mul_eq_zero.1 h4 with h | h
      · exact absurd h hn0
      · exact h
    · intro hq
      have h0 : (n : ℝ) * q.1 = 0 := by rw [hq, mul_zero]
      rw [hχi q 0 ⟨le_rfl, by exact_mod_cast hn⟩ (by rw [h0]; simp) (by rw [h0]; simp)]
      refine (mk_mem_sideSet_iff hs).2 ⟨k 0 + 2, rfl, ?_⟩
      rw [fin3_add_two_add_two, h0, cornerPoint_add_one _ (by simp) (by simp)]
      simp
  · -- the side `x = 1`
    intro q
    have hr0 : (0 : ℝ) < q.2 := q.2.2.1
    have hmem1 : (n : ℤ) - 1 ∈ Ico (0 : ℤ) n := ⟨by omega, by omega⟩
    constructor
    · intro hq
      obtain ⟨hi, hi1, hi2⟩ := hidx _ (hmem q)
      set i : ℤ := min ⌊(n : ℝ) * q.1⌋ ((n : ℤ) - 1) with hi_def
      rw [hχi q i hi hi1 hi2] at hq
      obtain ⟨m, hm, hu⟩ := (mk_mem_sideSet_iff hs).1 hq
      have hm' := hb1 (a i, m) hm
      have hai : a i = a ((n : ℤ) - 1) := (Prod.mk.inj hm').1
      have hi0 : i = (n : ℤ) - 1 := hF.injective i _ hi hmem1 hai
      obtain rfl : m = k ((n : ℤ) - 1) := (Prod.mk.inj hm').2
      rw [hi0] at hu hi1 hi2
      rw [cornerPoint_add_two _ (by linarith) (by linarith)] at hu
      have h3 : 1 - ((n : ℝ) * q.1 - (((n : ℤ) - 1 : ℤ) : ℝ)) = 0 := by
        rcases mul_eq_zero.1 hu with h | h
        · exact absurd h (by positivity)
        · exact h
      have h4 : (n : ℝ) * q.1 = n := by
        push_cast at h3
        linarith
      have h5 : (n : ℝ) * ((q.1 : ℝ) - 1) = 0 := by linarith
      rcases mul_eq_zero.1 h5 with h | h
      · exact absurd h hn0
      · linarith
    · intro hq
      have h0 : (n : ℝ) * q.1 = n := by rw [hq, mul_one]
      rw [hχi q ((n : ℤ) - 1) hmem1 (by rw [h0]; push_cast; linarith)
        (by rw [h0]; push_cast; linarith)]
      refine (mk_mem_sideSet_iff hs).2 ⟨k ((n : ℤ) - 1), rfl, ?_⟩
      rw [h0, cornerPoint_add_two _ (by push_cast; linarith) (by push_cast; linarith)]
      push_cast
      ring

/-- The map from the half strip `{0 < im, 0 ≤ re ≤ 1}` of the complex plane to the half strip
`[0, 1] × (0, 1]` that sends `w` to the point with the abscissa `re w` at the level
`1 / (1 + im w)`. -/
noncomputable def halfStripToRect (w : {w : ℂ // 0 < w.im ∧ 0 ≤ w.re ∧ w.re ≤ 1}) :
    Icc (0 : ℝ) 1 × Ioc (0 : ℝ) 1 :=
  (⟨(w : ℂ).re, w.2.2⟩, ⟨1 / (1 + (w : ℂ).im), by
    have := w.2.1
    exact ⟨by positivity, by rw [div_le_one (by linarith)]; linarith⟩⟩)

/-- The map from the half strip of the complex plane to the half strip `[0, 1] × (0, 1]` is an
embedding. -/
theorem isEmbedding_halfStripToRect : IsEmbedding halfStripToRect := by
  have hcont : Continuous halfStripToRect := by
    refine ((Complex.continuous_re.comp continuous_subtype_val).subtype_mk _).prodMk
      (Continuous.subtype_mk ?_ _)
    have him : Continuous fun w : {w : ℂ // 0 < w.im ∧ 0 ≤ w.re ∧ w.re ≤ 1} =>
        1 + (w : ℂ).im :=
      continuous_const.add (Complex.continuous_im.comp continuous_subtype_val)
    exact continuous_const.div him fun w => by
      have := w.2.1
      exact ne_of_gt (by linarith)
  -- a continuous left inverse, up to the inclusion of the half strip in the plane
  let ρ : Icc (0 : ℝ) 1 × Ioc (0 : ℝ) 1 → ℂ := fun q => ⟨q.1, 1 / (q.2 : ℝ) - 1⟩
  have hρ : Continuous ρ := by
    have h1 : Continuous fun q : Icc (0 : ℝ) 1 × Ioc (0 : ℝ) 1 => (q.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have h2 : Continuous fun q : Icc (0 : ℝ) 1 × Ioc (0 : ℝ) 1 => (q.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    have h3 : Continuous fun q : Icc (0 : ℝ) 1 × Ioc (0 : ℝ) 1 => 1 / (q.2 : ℝ) - 1 :=
      (continuous_const.div h2 fun q => q.2.2.1.ne').sub continuous_const
    exact (Complex.equivRealProdCLM.symm.continuous.comp (h1.prodMk h3)).congr fun q => rfl
  refine IsEmbedding.of_comp hcont hρ ?_
  have hcomp : ρ ∘ halfStripToRect = Subtype.val := by
    funext w
    have hw := w.2.1
    apply Complex.ext
    · rfl
    · change 1 / (1 / (1 + (w : ℂ).im)) - 1 = (w : ℂ).im
      rw [one_div_one_div]
      ring
  rw [hcomp]
  exact IsEmbedding.subtypeVal

/-- The image of the half strip of the complex plane in the half strip `[0, 1] × (0, 1]` is the
part below the level `1`. -/
theorem range_halfStripToRect : range halfStripToRect = {q | (q.2 : ℝ) < 1} := by
  ext q
  constructor
  · rintro ⟨w, rfl⟩
    have hw := w.2.1
    change 1 / (1 + (w : ℂ).im) < 1
    rw [div_lt_one (by linarith)]
    linarith
  · intro hq
    have hq' : (q.2 : ℝ) < 1 := hq
    have hq0 : (0 : ℝ) < q.2 := q.2.2.1
    have him : 0 < 1 / (q.2 : ℝ) - 1 := by
      rw [sub_pos, lt_div_iff₀ hq0]
      linarith
    refine ⟨⟨⟨q.1, 1 / (q.2 : ℝ) - 1⟩, him, q.1.2.1, q.1.2.2⟩,
      Prod.ext (Subtype.ext rfl) (Subtype.ext ?_)⟩
    change 1 / (1 + (1 / (q.2 : ℝ) - 1)) = q.2
    rw [add_sub_cancel, one_div_one_div]

/-- **The cusp chart of a boundary cusp, on the half strip of the complex plane.**  In the
setting of `Surface.IdealRealization.exists_isBoundaryCuspChart`, with `p` a quotient covering
map of the action of the group, there is an open embedding `χ` of the half strip
`{0 < im, 0 ≤ re ≤ 1}` in the glued space such that only the identity of the group carries a
point of the image of `χ` to a point of this image, the image under `p` of `χ '' {R ≤ im}` is
closed for every `R > 0`, the height at `v` of `χ w` is `1 - 1 / (3 (1 + im w))`, every point of
height more than `2 / 3` at `v` is in the image of `χ`, and the points `χ w` with `re w = 0`,
and those with `re w = 1`, are the points of the image of `χ` on a boundary side of the glued
space. -/
theorem exists_halfStrip_cuspChart [Finite F₀] (htree : IsTreeLabelling side')
    (hV : IsVertexLabelling side' vert)
    (hmk : ∀ (g : G) (p : G × F₀) (x : idealTriangle),
      g • IdealRealization.mk side' p x = IdealRealization.mk side' (g * p.1, p.2) x)
    (hmul : ∀ (g : G) (p q : G × F₀) (k l : Fin 3), side' p k = side' q l →
      side' (g * p.1, p.2) k = side' (g * q.1, q.2) l)
    (hvert : ∀ (g : G) (p : G × F₀) (j : Fin 3), vert (g * p.1, p.2) j = g • vert p j)
    {v : C}
    (hbd : ∃ p : (G × F₀) × Fin 3, vert p.1 p.2 = v ∧
      ((∀ q, ¬ CornerNext side' p q) ∨ ∀ q, ¬ CornerNext side' q p))
    (hfan : ∀ p q : (G × F₀) × Fin 3, vert p.1 p.2 = v → vert q.1 q.2 = v →
      Relation.ReflTransGen (FanAdj side') p q)
    {S : Type*} [TopologicalSpace S] {p : IdealRealization side' → S}
    (hp : IsQuotientCoveringMap p G) :
    ∃ (χ : {w : ℂ // 0 < w.im ∧ 0 ≤ w.re ∧ w.re ≤ 1} → IdealRealization side') (a₀ : G × F₀)
      (k₀ : Fin 3) (a₁ : G × F₀) (k₁ : Fin 3),
      IsOpenEmbedding χ ∧
      (∀ (g : G) (w w' : {w : ℂ // 0 < w.im ∧ 0 ≤ w.re ∧ w.re ≤ 1}), g • χ w = χ w' → g = 1) ∧
      (∀ R : ℝ, 0 < R → IsClosed (p '' (χ '' {w | R ≤ (w : ℂ).im}))) ∧
      (∀ w, hV.cuspHeight v (χ w) = 1 - 1 / (3 * (1 + (w : ℂ).im))) ∧
      (∀ z, 2 / 3 < hV.cuspHeight v z → z ∈ range χ) ∧
      IsBoundarySide side' a₀ k₀ ∧ IsBoundarySide side' a₁ k₁ ∧
      (∀ w, χ w ∈ sideSet side' a₀ k₀ ↔ (w : ℂ).re = 0) ∧
      ∀ w, χ w ∈ sideSet side' a₁ k₁ ↔ (w : ℂ).re = 1 := by
  obtain ⟨χ₀, a₀, k₀, a₁, k₁, hχ₀, hheight, hsurj, hb0, hb1, h0, h1⟩ :=
    exists_isBoundaryCuspChart htree hV hmk hmul hbd hfan
  have hH : ∀ w : {w : ℂ // 0 < w.im ∧ 0 ≤ w.re ∧ w.re ≤ 1},
      hV.cuspHeight v (χ₀ (halfStripToRect w)) = 1 - 1 / (3 * (1 + (w : ℂ).im)) := by
    intro w
    rw [hheight]
    change 1 - 1 / (1 + (w : ℂ).im) / 3 = _
    rw [div_div, mul_comm]
  have hsurj' : ∀ z, 2 / 3 < hV.cuspHeight v z → z ∈ range (χ₀ ∘ halfStripToRect) := by
    intro z hz
    obtain ⟨q, rfl⟩ := hsurj z hz.le
    rw [hheight] at hz
    have hq : q ∈ range halfStripToRect := by
      rw [range_halfStripToRect]
      change (q.2 : ℝ) < 1
      linarith
    obtain ⟨w, rfl⟩ := hq
    exact ⟨w, rfl⟩
  refine ⟨χ₀ ∘ halfStripToRect, a₀, k₀, a₁, k₁, ?_, ?_, ?_, hH, hsurj', hb0, hb1,
    fun w => h0 _, fun w => h1 _⟩
  · refine (isOpenEmbedding_iff _).2
      ⟨hχ₀.isClosedEmbedding.isEmbedding.comp isEmbedding_halfStripToRect, ?_⟩
    rw [range_comp, range_halfStripToRect]
    exact hχ₀.isOpen_image
  · intro g w w' e
    exact hχ₀.eq_one g ⟨_, ⟨_, mem_range_self (halfStripToRect w), rfl⟩,
      ⟨halfStripToRect w', e.symm⟩⟩
  · intro R hR
    have himage : (χ₀ ∘ halfStripToRect) '' {w | R ≤ (w : ℂ).im} =
        {z | 1 - 1 / (3 * (1 + R)) ≤ hV.cuspHeight v z} := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hw' : R ≤ (w : ℂ).im := hw
        change 1 - 1 / (3 * (1 + R)) ≤ hV.cuspHeight v (χ₀ (halfStripToRect w))
        rw [hH]
        have : 1 / (3 * (1 + (w : ℂ).im)) ≤ 1 / (3 * (1 + R)) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith
      · intro hz
        have hz' : 1 - 1 / (3 * (1 + R)) ≤ hV.cuspHeight v z := hz
        have h1 : 1 / (3 * (1 + R)) < 1 / 3 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          linarith
        obtain ⟨w, rfl⟩ := hsurj' z (by linarith)
        refine ⟨w, ?_, rfl⟩
        have hw := w.2.1
        rw [Function.comp_apply, hH] at hz'
        have h2 : 1 / (3 * (1 + (w : ℂ).im)) ≤ 1 / (3 * (1 + R)) := by linarith
        rw [div_le_div_iff₀ (by positivity) (by positivity)] at h2
        change R ≤ (w : ℂ).im
        linarith
    rw [himage]
    refine isClosed_image_cuspHeight_ge hV hmk hvert hp v ?_
    have h1 : 1 / (3 * (1 + R)) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith

/-- **A map that keeps a cusp, read in a chart with a height function.**  Let `χ` be a map to
the glued space and `ht` a positive function on its domain such that the height at the cusp `v`
of `χ w` is `1 - 1 / (3 (1 + ht w))`, and every point of height more than `2 / 3` is in the
image of `χ`: the chart of an interior cusp on the upper half-plane, or of a boundary cusp on the
half strip, with `ht w = im w`.  If a map `Φ` of the glued space tends to the cusp `v` along the
neighbourhoods of `v`, then it sends `χ w` into the image of `χ` as soon as `ht w` is large, and
`Φ (χ w) = χ w'` with `ht w` large forces `ht w'` to be large. -/
theorem exists_le_of_tendsto_cusp {F : Type*} {side : F → Fin 3 → E} {vert : F → Fin 3 → C}
    (hV : IsVertexLabelling side vert) {v : C} {W : Type*} {χ : W → IdealRealization side}
    {ht : W → ℝ} (hpos : ∀ w, 0 < ht w)
    (hheight : ∀ w, hV.cuspHeight v (χ w) = 1 - 1 / (3 * (1 + ht w)))
    (hsurj : ∀ z, 2 / 3 < hV.cuspHeight v z → z ∈ range χ)
    {Φ : IdealRealization side → IdealRealization side}
    (hΦ : Tendsto Φ (hV.cusp v) (hV.cusp v)) :
    (∃ R₀ : ℝ, 0 < R₀ ∧ ∀ w, R₀ ≤ ht w → Φ (χ w) ∈ range χ) ∧
      ∀ M : ℝ, ∃ R : ℝ, ∀ w w', R ≤ ht w → Φ (χ w) = χ w' → M ≤ ht w' := by
  -- for every level `c < 1`, points high enough at the cusp are sent above the level `c`
  have key : ∀ c : ℝ, c < 1 → ∃ R : ℝ, 0 < R ∧ ∀ w, R ≤ ht w →
      c < hV.cuspHeight v (Φ (χ w)) := by
    intro c hc
    have hmem : {z | c < hV.cuspHeight v z} ∈ hV.cusp v :=
      preimage_mem_comap (Ioi_mem_nhds hc)
    obtain ⟨t, ht', hts⟩ := hΦ hmem
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 ht'
    refine ⟨1 / ε, by positivity, fun w hw => ?_⟩
    have hw0 := hpos w
    refine hts (hball ?_)
    show hV.cuspHeight v (χ w) ∈ Metric.ball (1 : ℝ) ε
    rw [hheight, Metric.mem_ball, Real.dist_eq, show (1 : ℝ) - 1 / (3 * (1 + ht w)) - 1 =
      -(1 / (3 * (1 + ht w))) by ring, abs_neg, abs_of_pos (by positivity),
      div_lt_iff₀ (by positivity)]
    have h1 : 1 ≤ ε * ht w := by
      rw [div_le_iff₀ hε] at hw
      linarith
    nlinarith
  constructor
  · obtain ⟨R, hR, h⟩ := key (2 / 3) (by norm_num)
    exact ⟨R, hR, fun w hw => hsurj _ (h w hw)⟩
  · intro M
    obtain ⟨R, -, h⟩ := key (1 - 1 / (3 * (1 + max M 0))) (by
      have : (0 : ℝ) < 1 / (3 * (1 + max M 0)) := by positivity
      linarith)
    refine ⟨R, fun w w' hw e => ?_⟩
    have hw0 := hpos w'
    have h1 := h w hw
    rw [e, hheight] at h1
    have h2 : 1 / (3 * (1 + ht w')) < 1 / (3 * (1 + max M 0)) := by linarith
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h2
    have := le_max_left M 0
    linarith

/-- **A map that keeps two sides, read in the chart of a boundary cusp.**  Let `χ` be a map of
the half strip `{0 < im, 0 ≤ re ≤ 1}` to the glued space whose points on a side of the glued
space are the points `χ w` with `re w = 0`, and whose points on another side are those with
`re w = 1`.  If an injective map `Φ` of the glued space maps each of the two sides onto itself
and `Φ (χ w) = χ w'`, then `re w' = 0` exactly when `re w = 0`, and `re w' = 1` exactly when
`re w = 1`. -/
theorem re_eq_iff_of_image_sideSet {F : Type*} {side : F → Fin 3 → E}
    {χ : {w : ℂ // 0 < w.im ∧ 0 ≤ w.re ∧ w.re ≤ 1} → IdealRealization side}
    {a₀ a₁ : F} {k₀ k₁ : Fin 3}
    (h0 : ∀ w, χ w ∈ sideSet side a₀ k₀ ↔ (w : ℂ).re = 0)
    (h1 : ∀ w, χ w ∈ sideSet side a₁ k₁ ↔ (w : ℂ).re = 1)
    {Φ : IdealRealization side → IdealRealization side} (hΦ : Function.Injective Φ)
    (hΦ0 : Φ '' sideSet side a₀ k₀ = sideSet side a₀ k₀)
    (hΦ1 : Φ '' sideSet side a₁ k₁ = sideSet side a₁ k₁)
    {w w' : {w : ℂ // 0 < w.im ∧ 0 ≤ w.re ∧ w.re ≤ 1}} (e : Φ (χ w) = χ w') :
    ((w' : ℂ).re = 0 ↔ (w : ℂ).re = 0) ∧ ((w' : ℂ).re = 1 ↔ (w : ℂ).re = 1) := by
  have key : ∀ A : Set (IdealRealization side), Φ '' A = A → (χ w' ∈ A ↔ χ w ∈ A) := by
    intro A hA
    rw [← e]
    constructor
    · intro h
      rw [← hA] at h
      exact hΦ.mem_set_image.1 h
    · intro h
      rw [← hA]
      exact mem_image_of_mem Φ h
  exact ⟨by rw [← h0, ← h0]; exact key _ hΦ0, by rw [← h1, ← h1]; exact key _ hΦ1⟩

end IdealRealization

end Surface
