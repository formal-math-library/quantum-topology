/-
The cusp chart of an interior cusp of a tree of translates of finitely many ideal triangles.
-/
import Canon.Lemmas.QuantumTrace.Isotopy.CuspChart
import Canon.Lemmas.Surface.IdealRealization.FanSequence

/-!
# The cusp chart of an interior cusp of the universal cover

Let the triangles of a tree of ideal triangles be the translates `(g, f)` of finitely many
triangles `f` by the elements of a group `G`, the translations respecting the gluing, so that
`G` acts on the glued space: this is the shape of the universal cover of a surface with an
ideal triangulation.  Let the vertices of the triangles be named by cusps, compatibly with the
gluing and with the action of the group.

At a cusp `v` all of whose corners are followed by a corner and follow a corner, the corners
form a sequence indexed by the integers, periodic up to a translation `γ`.  The points of height
at least `2 / 3` at `v` are then the image of a cusp chart for `γ` in the sense of
`Surface.IsCuspChart`: a closed embedding of the strip `ℝ × (0, 1]` which turns the translation
by `1` into the action of `γ`.

## Main statements

* `Surface.IdealRealization.IsFan.isClosedEmbedding_fanMap`: the map of the strip of a fan
  indexed by all the integers is a closed embedding.
* `Surface.IdealRealization.exists_nhds_cuspHeight_lt`: every point has a neighbourhood that
  meets the points of height at least `2 / 3` at a cusp for at most one cusp.
* `Surface.IdealRealization.cuspHeight_smul`: the heights at the cusps are permuted by the
  group.
* `Surface.IdealRealization.exists_isCuspChart`: the cusp chart at an interior cusp, with the
  height at the cusp of the point with the coordinates `(x, r)` equal to `1 - r / 3`.
-/

open Set Topology

namespace Surface

namespace IdealRealization

section Fan

variable {F E : Type*} {side : F → Fin 3 → E} {a : ℤ → F} {k : ℤ → Fin 3}

/-- Every real number lies between its integral part and the next integer. -/
theorem floor_mem (t : ℝ) (_ : t ∈ fanDomain univ) :
    ⌊t⌋ ∈ (univ : Set ℤ) ∧ ((⌊t⌋ : ℤ) : ℝ) ≤ t ∧ t ≤ (⌊t⌋ : ℤ) + 1 :=
  ⟨mem_univ _, Int.floor_le t, (Int.lt_floor_add_one t).le⟩

/-- The intervals `[i, i + 1]` cover the real line. -/
theorem fanDomain_univ : fanDomain univ = univ :=
  eq_univ_of_forall fun t =>
    mem_fanDomain.2 ⟨⌊t⌋, mem_univ _, Int.floor_le t, (Int.lt_floor_add_one t).le⟩

/-- **The map of the strip of a fan indexed by all the integers is a closed embedding** of the
strip `ℝ × (0, 1]` in the glued space. -/
theorem IsFan.isClosedEmbedding_fanMap (hs : SideLeTwo side) (h : IsFan side a k univ) :
    IsClosedEmbedding (fanMap side a k fun t => ⌊t⌋) := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap ?_ ?_ ?_
  · have := h.continuousOn_fanMap floor_mem
    rwa [fanDomain_univ, univ_prod_univ, continuousOn_univ] at this
  · have := h.injOn_fanMap hs floor_mem
    rwa [fanDomain_univ, univ_prod_univ, injOn_univ] at this
  · intro A hA
    exact h.isClosed_image_fanMap hs floor_mem hA
      (by rw [fanDomain_univ, univ_prod_univ]; exact subset_univ _)

/-- **The horoballs are locally finite.**  Every point of the glued space has a neighbourhood
that meets the set of the points of height at least `2 / 3` at a cusp for at most one cusp. -/
theorem exists_nhds_cuspHeight_lt {C : Type*} {vert : F → Fin 3 → C}
    (hV : IsVertexLabelling side vert)
    (z : IdealRealization side) :
    ∃ (U : Set (IdealRealization side)) (w₀ : C), U ∈ 𝓝 z ∧
      ∀ w z', z' ∈ U → 2 / 3 ≤ hV.cuspHeight w z' → w = w₀ := by
  classical
  by_cases hz : ∃ w, 2 / 3 ≤ hV.cuspHeight w z
  · obtain ⟨w₀, hw₀⟩ := hz
    refine ⟨{z' | 1 / 2 < hV.cuspHeight w₀ z'}, w₀,
      (isOpen_lt continuous_const (hV.continuous_cuspHeight w₀)).mem_nhds ?_, ?_⟩
    · change 1 / 2 < hV.cuspHeight w₀ z
      linarith
    · intro w z' hz' hw
      by_contra hne
      have := hV.cuspHeight_add_le hne z'
      have hz'' : 1 / 2 < hV.cuspHeight w₀ z' := hz'
      linarith
  · push Not at hz
    obtain ⟨f₀, -, -⟩ := exists_rep z
    refine ⟨{z' | ∀ w, hV.cuspHeight w z' < 2 / 3}, vert f₀ 0, IsOpen.mem_nhds ?_ hz, ?_⟩
    · rw [isOpen_iff]
      intro f
      have hset : {x : idealTriangle | IdealRealization.mk side f x ∈
            {z' | ∀ w, hV.cuspHeight w z' < 2 / 3}} =
          ⋂ j : Fin 3, {x : idealTriangle | (x : Fin 3 → ℝ) j < 2 / 3} := by
        ext x
        simp only [mem_ofPred_eq, mem_iInter]
        constructor
        · intro hx j
          have := hx (vert f j)
          rwa [hV.cuspHeight_mk_of_eq rfl] at this
        · intro hx w
          by_cases hw : ∃ j, vert f j = w
          · obtain ⟨j, hj⟩ := hw
            rw [hV.cuspHeight_mk_of_eq hj]
            exact hx j
          · push Not at hw
            rw [hV.cuspHeight_mk_of_ne hw]
            norm_num
      rw [hset]
      exact isOpen_iInter_of_finite fun j =>
        isOpen_lt ((continuous_apply j).comp continuous_subtype_val) continuous_const
    · intro w z' hz' hw
      have := hz' w
      linarith

end Fan

variable {G F₀ E C : Type*} [Group G] {side' : G × F₀ → Fin 3 → E}
  {vert : G × F₀ → Fin 3 → C} [MulAction G (IdealRealization side')] [MulAction G C]

/-- The height at a translate of a cusp, at the translate of a point, is the height at the cusp
at the point, when the group permutes the names of the vertices as it permutes the
triangles. -/
theorem cuspHeight_smul (hV : IsVertexLabelling side' vert)
    (hmk : ∀ (g : G) (p : G × F₀) (x : idealTriangle),
      g • IdealRealization.mk side' p x = IdealRealization.mk side' (g * p.1, p.2) x)
    (hvert : ∀ (g : G) (p : G × F₀) (j : Fin 3), vert (g * p.1, p.2) j = g • vert p j)
    (g : G) (w : C) (z : IdealRealization side') :
    hV.cuspHeight (g • w) (g • z) = hV.cuspHeight w z := by
  classical
  obtain ⟨p, x, rfl⟩ := exists_rep z
  rw [hmk, IsVertexLabelling.cuspHeight_mk, IsVertexLabelling.cuspHeight_mk]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [hvert, smul_left_cancel_iff]

/-- **The cusp chart of an interior cusp.**  Let the triangles of a tree be the translates
`(g, f)` of finitely many triangles by the elements of a group `G` that acts on the glued
space by translation of the triangles, respecting the labels of the sides and the names of the
vertices.  Let `v` be a cusp which is a vertex of a triangle, such that every corner at `v` is
followed by a corner and follows a corner, and any two corners at `v` are joined by a chain of
adjacent corners.  Then there are an element `γ` of `G` fixing `v` and a cusp chart `χ` for
`γ` whose image is the set of the points of height at least `2 / 3` at `v`: the height at `v`
of the point with the coordinates `(x, r)` is `1 - r / 3`. -/
theorem exists_isCuspChart [Finite F₀] (htree : IsTreeLabelling side')
    (hV : IsVertexLabelling side' vert)
    (hmk : ∀ (g : G) (p : G × F₀) (x : idealTriangle),
      g • IdealRealization.mk side' p x = IdealRealization.mk side' (g * p.1, p.2) x)
    (hmul : ∀ (g : G) (p q : G × F₀) (k l : Fin 3), side' p k = side' q l →
      side' (g * p.1, p.2) k = side' (g * q.1, q.2) l)
    (hvert : ∀ (g : G) (p : G × F₀) (j : Fin 3), vert (g * p.1, p.2) j = g • vert p j)
    {v : C} (hv : ∃ p j, vert p j = v)
    (hnext : ∀ p : (G × F₀) × Fin 3, vert p.1 p.2 = v → ∃ q, CornerNext side' p q)
    (hprev : ∀ p : (G × F₀) × Fin 3, vert p.1 p.2 = v → ∃ q, CornerNext side' q p)
    (hfan : ∀ p q : (G × F₀) × Fin 3, vert p.1 p.2 = v → vert q.1 q.2 = v →
      Relation.ReflTransGen (FanAdj side') p q) :
    ∃ (γ : G) (χ : ℝ × Ioc (0 : ℝ) 1 → IdealRealization side'), IsCuspChart γ χ ∧ γ • v = v ∧
      (∀ q, hV.cuspHeight v (χ q) = 1 - q.2 / 3) ∧
      ∀ z, 2 / 3 ≤ hV.cuspHeight v z → z ∈ range χ := by
  have hs := htree.sideLeTwo
  obtain ⟨p₀, j₀, hp₀⟩ := hv
  obtain ⟨s, -, hstep, hsv, hall⟩ :=
    exists_cornerNext_sequence hs hV hnext hprev hfan (p₀ := (p₀, j₀)) hp₀
  obtain ⟨m, γ, hm, hper, hmin⟩ := exists_period hs hmul hstep
  set a : ℤ → G × F₀ := fun i => (s i).1 with ha
  set k : ℤ → Fin 3 := fun i => (s i).2 with hk
  have hF : IsFan side' a k univ :=
    htree.isFan ordConnected_univ (fun i _ _ => hstep i) (fun i _ hi => absurd (mem_univ _) hi)
      fun i _ hi => absurd (mem_univ _) hi
  have hemb := hF.isClosedEmbedding_fanMap hs
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  -- the strip, with the period brought to `1`
  let σ : ℝ × Ioc (0 : ℝ) 1 ≃ₜ ℝ × Ioc (0 : ℝ) 1 :=
    (Homeomorph.mulLeft₀ (m : ℝ) hm0).prodCongr (Homeomorph.refl _)
  have hσ : ∀ q : ℝ × Ioc (0 : ℝ) 1, σ q = ((m : ℝ) * q.1, q.2) := fun q => rfl
  let χ : ℝ × Ioc (0 : ℝ) 1 → IdealRealization side' := fanMap side' a k (fun t => ⌊t⌋) ∘ σ
  have hχ : ∀ q : ℝ × Ioc (0 : ℝ) 1, χ q = fanMap side' a k (fun t => ⌊t⌋) ((m : ℝ) * q.1, q.2) :=
    fun q => rfl
  have hheight : ∀ q, hV.cuspHeight v (χ q) = 1 - q.2 / 3 := fun q => by
    rw [hχ]
    exact cuspHeight_fanMap hV (fun i _ => hsv i) floor_mem (by rw [fanDomain_univ]; trivial) _
  have hsurj : ∀ z, 2 / 3 ≤ hV.cuspHeight v z → z ∈ range χ := by
    intro z hz
    obtain ⟨t, r, -, e⟩ := hF.exists_fanMap_eq hV
      (fun f j hfj => by
        obtain ⟨i, hi⟩ := hall (f, j) hfj
        exact ⟨i, mem_univ _, (congrArg Prod.fst hi).symm, (congrArg Prod.snd hi).symm⟩)
      floor_mem hz
    refine ⟨(t / m, r), ?_⟩
    rw [hχ, ← e]
    simp only
    rw [mul_div_cancel₀ _ hm0]
  -- the sequence moved by the powers of `γ`
  have hpow : ∀ (n i : ℤ), s (i + m * n) = translateCorner (γ ^ n) (s i) := by
    intro n
    induction n using Int.induction_on with
    | zero => intro i; simp
    | succ n ih =>
      intro i
      rw [show i + (m : ℤ) * ((n : ℤ) + 1) = i + m * n + m by ring, hper, ih, ← translateCorner_mul,
        add_comm (n : ℤ) 1, zpow_one_add]
    | pred n ih =>
      intro i
      have h1 := hper (i + m * (-(n : ℤ) - 1))
      rw [show i + (m : ℤ) * (-(n : ℤ) - 1) + m = i + m * -(n : ℤ) by ring, ih] at h1
      have h2 : translateCorner γ⁻¹ (translateCorner (γ ^ (-(n : ℤ))) (s i)) =
          s (i + m * (-(n : ℤ) - 1)) := by
        rw [h1, ← translateCorner_mul, inv_mul_cancel, translateCorner_one]
      rw [← h2, ← translateCorner_mul, show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add,
        zpow_neg_one]
  refine ⟨γ, χ, ⟨hemb.comp σ.isClosedEmbedding, ?_, ?_, ?_⟩, ?_, hheight, hsurj⟩
  · -- the open horoball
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
  · -- the translation by `1`
    intro q
    rw [hχ, hχ]
    have e1 : (m : ℝ) * (q.1 + 1) = (m : ℝ) * q.1 + m := by ring
    have e2 := hper ⌊(m : ℝ) * q.1⌋
    unfold fanMap
    simp only
    rw [e1, Int.floor_add_natCast, hmk]
    have e3 : a (⌊(m : ℝ) * q.1⌋ + m) = (γ * (a ⌊(m : ℝ) * q.1⌋).1, (a ⌊(m : ℝ) * q.1⌋).2) :=
      congrArg Prod.fst e2
    have e4 : k (⌊(m : ℝ) * q.1⌋ + m) = k ⌊(m : ℝ) * q.1⌋ := by
      have := congrArg Prod.snd e2
      exact this
    rw [e3, e4]
    congr 2
    push_cast
    ring
  · -- the stabiliser of the horoball
    rintro g ⟨z, ⟨y, ⟨q, rfl⟩, rfl⟩, ⟨q', e⟩⟩
    simp only at e
    rw [hχ q, hχ q'] at e
    set i : ℤ := ⌊(m : ℝ) * q.1⌋ with hi
    have e' : IdealRealization.mk side' (g * (a i).1, (a i).2)
        (cornerPoint (k i) ((m : ℝ) * q.1 - i) q.2) =
          fanMap side' a k (fun t => ⌊t⌋) ((m : ℝ) * q'.1, q'.2) := by
      rw [e, ← hmk]
      rfl
    obtain ⟨j, -, haj, -, -, hx⟩ := (hF.mk_eq_fanMap_iff hs floor_mem
      (by rw [fanDomain_univ]; trivial) _ _ _).1 e'
    -- the two corners are the same corner of the triangle
    have hkk : k i = k j := by
      by_contra hne
      have h1 := congrArg (fun x : idealTriangle => (x : Fin 3 → ℝ) (k j)) hx
      simp only [cornerPoint_self] at h1
      have h2 : (cornerPoint (k i) ((m : ℝ) * q.1 - i) q.2 : Fin 3 → ℝ) (k i) = 1 - q.2 / 3 :=
        cornerPoint_self _ _ _
      have hsum := (cornerPoint (k i) ((m : ℝ) * q.1 - i) q.2).2.1.2
      have hnn := (cornerPoint (k i) ((m : ℝ) * q.1 - i) q.2).2.1.1
      have hle : (cornerPoint (k i) ((m : ℝ) * q.1 - i) q.2 : Fin 3 → ℝ) (k i) +
          (cornerPoint (k i) ((m : ℝ) * q.1 - i) q.2 : Fin 3 → ℝ) (k j) ≤
            ∑ x, (cornerPoint (k i) ((m : ℝ) * q.1 - i) q.2 : Fin 3 → ℝ) x := by
        rw [← Finset.sum_pair hne]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => hnn x
      rw [hsum] at hle
      have := q.2.2.2
      have := q'.2.2.2
      linarith
    have h6 : (a i).2 = (a j).2 := by
      have := congrArg Prod.snd haj
      exact this
    have hdvd := hmin i j h6 hkk
    obtain ⟨n, hn⟩ := hdvd
    have hj : j = i + m * n := by omega
    have h3 := hpow n i
    rw [← hj] at h3
    have h4 : (a j).1 = γ ^ n * (a i).1 := congrArg (fun p : (G × F₀) × Fin 3 => p.1.1) h3
    have h5 : g * (a i).1 = (a j).1 := congrArg Prod.fst haj
    rw [h4] at h5
    exact ⟨n, (mul_right_cancel h5).symm⟩
  · -- `γ` fixes the cusp
    have h1 := hper 0
    rw [zero_add] at h1
    have h2 := hsv m
    rw [h1] at h2
    have h3 : vert (γ * (s 0).1.1, (s 0).1.2) (s 0).2 = v := h2
    rw [hvert, hsv 0] at h3
    exact h3

end IdealRealization

end Surface
