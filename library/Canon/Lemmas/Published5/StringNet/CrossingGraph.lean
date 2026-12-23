import Canon.Lemmas.BordismPresentation.StringNet.Marked.CrossData
import Canon.Lemmas.Published5.StringNet.AnnulusEquiv
import Canon.Lemmas.Published5.StringNet.CrossingColour

/-!
# A loop around the annulus that crosses a strand

On the annulus a strand coloured by an object of the Drinfeld centre runs down, and a loop runs
around the annulus to the right. They cross at a vertex coloured by the half-braiding (Kirillov,
*String-net model of Turaev–Viro invariants*, Figure 16).

## Main definitions

* `Published5.StringNet.onePoint`: the boundary value with one point.
* `Published5.StringNet.crossingData`, `Published5.StringNet.crossingGraph`: the graph.
-/

open CategoryTheory MonoidalCategory TensorCat Set
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets

noncomputable section

universe v u

namespace Published5.StringNet

/-- The boundary value with one point. -/
def onePoint {C : Type u} (P : C) : CircleValue C :=
  ⟨[(0, P)], List.pairwise_singleton _ _, by norm_num⟩

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RigidCategory C]

/-- A strand down the annulus and a loop around it to the right, with a vertex where they cross. -/
def crossingData (Y : DrinfeldCenter C) (X : C) : GraphData C Cylinder where
  numVertices := 3
  numEdges := 3
  vertex := ![proj ⟨0, 2⟩, proj ⟨0, 1 / 2⟩, proj ⟨0, -1⟩]
  edge := ![fun t => proj ⟨0, 2 - 3 / 2 * t⟩, fun t => proj ⟨0, 1 / 2 - 3 / 2 * t⟩,
    fun t => proj ⟨t, 1 / 2⟩]
  source := ![0, 1, 1]
  target := ![1, 2, 1]
  colour := ![(DrinfeldCenter.forget C).obj Y, (DrinfeldCenter.forget C).obj Y, X]
  halfEdges := ![[(0, true)], [(1, true), (2, true), (0, false), (2, false)], [(1, false)]]
  vertexColour := fun v => match v with
    | 0 => 0
    | 1 => crossColour Y X
    | 2 => 0

variable (Y : DrinfeldCenter C) (X : C)

/-- A line on the cylinder. -/
theorem isPLPath_line (a b c d : ℝ) : IsPLPath fun t : ℝ => proj ⟨a + b * t, c + d * t⟩ := by
  have := isPLPath_proj (AffineMap.lineMap (k := ℝ) (⟨a, c⟩ : ℂ) ⟨a + b, c + d⟩)
  convert this using 2 with t
  simp only [Function.comp_apply]
  congr 1
  apply Complex.ext
  · simp [AffineMap.lineMap_apply]
    ring
  · simp [AffineMap.lineMap_apply]
    ring

/-- The edges are lines. -/
theorem isPLPath_crossingData (e) : IsPLPath ((crossingData Y X).edge e) := by
  fin_cases e
  · convert isPLPath_line 0 0 2 (-3 / 2) using 2 with t
    change proj ⟨0, 2 - 3 / 2 * t⟩ = _
    congr 1
    apply Complex.ext <;> simp
    ring
  · convert isPLPath_line 0 0 (1 / 2) (-3 / 2) using 2 with t
    change proj ⟨0, 1 / 2 - 3 / 2 * t⟩ = _
    congr 1
    apply Complex.ext <;> simp
    ring
  · convert isPLPath_line 0 1 (1 / 2) 0 using 2 with t
    change proj ⟨t, 1 / 2⟩ = _
    congr 1
    apply Complex.ext <;> simp

/-- The vertices lie on the strand. -/
theorem exists_vertex_crossingData (v) : ∃ y : ℝ, (y = 2 ∨ y = 1 / 2 ∨ y = -1) ∧
    (crossingData Y X).vertex v = proj ⟨0, y⟩ := by
  fin_cases v
  exacts [⟨2, .inl rfl, rfl⟩, ⟨1 / 2, .inr (.inl rfl), rfl⟩, ⟨-1, .inr (.inr rfl), rfl⟩]

/-- The half-edges are the starts and the ends of the edges. -/
theorem mem_halfEdges_crossingData (v) (a) : a ∈ (crossingData Y X).halfEdges v ↔
    cond a.2 ((crossingData Y X).source a.1 = v) ((crossingData Y X).target a.1 = v) := by
  have key : ∀ v e : Fin 3,
      ((e, true) ∈ (![[(0, true)], [(1, true), (2, true), (0, false), (2, false)], [(1, false)]] :
        Fin 3 → List (Fin 3 × Bool)) v ↔ (![0, 1, 1] : Fin 3 → Fin 3) e = v) ∧
      ((e, false) ∈ (![[(0, true)], [(1, true), (2, true), (0, false), (2, false)], [(1, false)]] :
        Fin 3 → List (Fin 3 × Bool)) v ↔ (![1, 2, 1] : Fin 3 → Fin 3) e = v) := by
    decide
  obtain ⟨e, b⟩ := a
  cases b
  exacts [(key v e).2, (key v e).1]

/-- The edges are paths between the vertices. -/
theorem hasPaths_crossingData : HasPaths (crossingData Y X) where
  vertex_injective := by
    intro v w h
    fin_cases v <;> fin_cases w <;>
      first | rfl | (exfalso; have := (proj_eq_iff.1 h).2; norm_num at this)
  continuousOn e := continuousOn_iff_continuous_domRestrict.2 (isPLPath_crossingData Y X e).1
  edge_zero e := by
    fin_cases e <;> simp [crossingData]
  edge_one e := by
    fin_cases e <;> simp [crossingData]
    · norm_num
    · norm_num
    · exact proj_eq_iff.2 ⟨⟨1, by simp⟩, rfl⟩
  edge_notMem e t ht := by
    rintro ⟨v, hv⟩
    obtain ⟨y, hy, hv'⟩ := exists_vertex_crossingData Y X v
    rw [hv'] at hv
    fin_cases e
    · have h : y = 2 - 3 / 2 * t := (proj_eq_iff.1 hv).2
      rcases hy with rfl | rfl | rfl <;> linarith [ht.1, ht.2]
    · have h : y = 1 / 2 - 3 / 2 * t := (proj_eq_iff.1 hv).2
      rcases hy with rfl | rfl | rfl <;> linarith [ht.1, ht.2]
    · obtain ⟨m, hm⟩ := (proj_eq_iff.1 hv).1
      replace hm : 0 - t = m := hm
      have h1 : (m : ℝ) < (0 : ℤ) := by rw [← hm]; simpa using ht.1
      have h2 : ((-1 : ℤ) : ℝ) < m := by rw [← hm]; push_cast; linarith [ht.2]
      norm_cast at h1 h2
      omega
  mem_halfEdges := mem_halfEdges_crossingData Y X

/-- A point of the square as one of the cylinder. -/
theorem patch_centre_add (a b s t : ℝ) (z : ℂ) (x : ℝ) : patch a b s t (squareCentre + x • z) =
    proj ⟨(a + b) / 2 + (b - a) * z.re * x, (s + t) / 2 + (t - s) * z.im * x⟩ := by
  rw [patch_apply]
  congr 1
  apply Complex.ext
  · simp [squareCentre]
    ring
  · simp [squareCentre]
    ring

/-- A point near the centre of the square. -/
theorem centre_add_mem {z : ℂ} {x : ℝ} (h1 : |x * z.re| ≤ 1 / 2) (h2 : |x * z.im| ≤ 1 / 2) :
    squareCentre + x • z ∈ unitSquare := by
  have h3 := abs_le.1 h1
  have h4 := abs_le.1 h2
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [squareCentre] <;> linarith [h3.1, h3.2, h4.1, h4.2]

/-- The crossing is a star. -/
theorem exists_star_one : ∃ g : ℂ → Cylinder, IsEmbeddedDisc orientation univ g ∧
    (crossingData Y X).IsStar g unitSquare (1 : Fin 3) squareCentre
      ((List.range ((crossingData Y X).halfEdges (1 : Fin 3)).length).map fun i =>
        bottomPoint ((crossingData Y X).halfEdges (1 : Fin 3)).length i) := by
  have hd : IsEmbeddedDisc orientation univ (patch (-1 / 4) (1 / 4) 0 1) :=
    isEmbeddedDisc_patch (by norm_num) (by norm_num) (by norm_num) fun _ _ _ _ => trivial
  have hc := triplewise_ccwVec_cross (u := ⟨0, 1⟩) (d := ⟨-2, 0⟩) (by norm_num [cross])
    (a := 3 / 2) (b := 3 / 2) (by norm_num) (by norm_num)
  refine (hasPaths_crossingData Y X).exists_isStar hd squareCentre_mem
        (w := [-((3 / 2 : ℝ) • ⟨0, 1⟩), -⟨-2, 0⟩, (3 / 2 : ℝ) • ⟨0, 1⟩, ⟨-2, 0⟩]) ?_ ?_
        (ε := 1 / 8) (by norm_num) ?_ ?_ hc.2 hc.1
  · have := patch_centre_add (-1 / 4) (1 / 4) 0 1 0 0
    rw [smul_zero, add_zero] at this
    rw [this]
    change proj ⟨0, 1 / 2⟩ = _
    norm_num
  · simp [crossingData]
  · intro i a z ha hz t ht
    have h1 := ht.1
    have h2 := ht.2
    have hsq : ∀ c : ℝ, |c| ≤ 2 → |t * c| ≤ 1 / 2 := fun c hc' => by
      rw [abs_mul, abs_of_nonneg h1]
      nlinarith [abs_nonneg c]
    match i with
    | 0 =>
      obtain rfl : ((1 : Fin 3), true) = a := Option.some.inj ha
      obtain rfl := Option.some.inj hz
      refine ⟨centre_add_mem (hsq _ (by norm_num)) (hsq _ (by norm_num [abs_of_pos])), ?_⟩
      rw [patch_centre_add]
      change proj ⟨0, 1 / 2 - 3 / 2 * t⟩ = _
      congr 1
      apply Complex.ext <;> simp <;> ring
    | 1 =>
      obtain rfl : ((2 : Fin 3), true) = a := Option.some.inj ha
      obtain rfl := Option.some.inj hz
      refine ⟨centre_add_mem (hsq _ (by norm_num)) (hsq _ (by norm_num)), ?_⟩
      rw [patch_centre_add]
      change proj ⟨t, 1 / 2⟩ = _
      congr 1
      apply Complex.ext
      · simp
        ring
      · simp
    | 2 =>
      obtain rfl : ((0 : Fin 3), false) = a := Option.some.inj ha
      obtain rfl := Option.some.inj hz
      refine ⟨centre_add_mem (hsq _ (by norm_num)) (hsq _ (by norm_num [abs_of_pos])), ?_⟩
      rw [patch_centre_add]
      change proj ⟨0, 2 - 3 / 2 * (1 - t)⟩ = _
      congr 1
      apply Complex.ext <;> simp <;> ring
    | 3 =>
      obtain rfl : ((2 : Fin 3), false) = a := Option.some.inj ha
      obtain rfl := Option.some.inj hz
      refine ⟨centre_add_mem (hsq _ (by norm_num)) (hsq _ (by norm_num)), ?_⟩
      rw [patch_centre_add]
      change proj ⟨1 - t, 1 / 2⟩ = _
      exact proj_eq_iff.2 ⟨⟨1, by simp; ring⟩, by simp⟩
    | i + 4 => simp at hz
  · intro z hz h0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp [Complex.ext_iff] at h0

/-- The upper end is a star. -/
theorem exists_star_zero : ∃ g : ℂ → Cylinder, IsEmbeddedDisc orientation univ g ∧
    (crossingData Y X).IsStar g unitSquare (0 : Fin 3) squareCentre
      ((List.range ((crossingData Y X).halfEdges (0 : Fin 3)).length).map fun i =>
        bottomPoint ((crossingData Y X).halfEdges (0 : Fin 3)).length i) := by
  have hd : IsEmbeddedDisc orientation univ (patch (-1 / 4) (1 / 4) 1 3) :=
    isEmbeddedDisc_patch (by norm_num) (by norm_num) (by norm_num) fun _ _ _ _ => trivial
  refine (hasPaths_crossingData Y X).exists_isStar hd squareCentre_mem (w := [⟨0, -3 / 4⟩]) ?_ ?_
    (ε := 1 / 8) (by norm_num) ?_ ?_ (List.pairwise_singleton _ _) (by simp)
  · have := patch_centre_add (-1 / 4) (1 / 4) 1 3 0 0
    rw [smul_zero, add_zero] at this
    rw [this]
    change proj ⟨0, 2⟩ = _
    norm_num
  · simp [crossingData]
  · intro i a z ha hz t ht
    match i with
    | 0 =>
      obtain rfl : ((0 : Fin 3), true) = a := Option.some.inj ha
      obtain rfl := Option.some.inj hz
      refine ⟨centre_add_mem (by simp) ?_, ?_⟩
      · rw [abs_mul, abs_of_nonneg ht.1]
        norm_num
        linarith [ht.2]
      · rw [patch_centre_add]
        change proj ⟨0, 2 - 3 / 2 * t⟩ = _
        congr 1
        apply Complex.ext <;> simp <;> ring
    | i + 1 => simp at hz
  · intro z hz h0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    subst hz
    simp [Complex.ext_iff] at h0

/-- The lower end is a star. -/
theorem exists_star_two : ∃ g : ℂ → Cylinder, IsEmbeddedDisc orientation univ g ∧
    (crossingData Y X).IsStar g unitSquare (2 : Fin 3) squareCentre
      ((List.range ((crossingData Y X).halfEdges (2 : Fin 3)).length).map fun i =>
        bottomPoint ((crossingData Y X).halfEdges (2 : Fin 3)).length i) := by
  have hd : IsEmbeddedDisc orientation univ (patch (-1 / 4) (1 / 4) (-2) 0) :=
    isEmbeddedDisc_patch (by norm_num) (by norm_num) (by norm_num) fun _ _ _ _ => trivial
  refine (hasPaths_crossingData Y X).exists_isStar hd squareCentre_mem (w := [⟨0, 3 / 4⟩]) ?_ ?_
    (ε := 1 / 8) (by norm_num) ?_ ?_ (List.pairwise_singleton _ _) (by simp)
  · have := patch_centre_add (-1 / 4) (1 / 4) (-2) 0 0 0
    rw [smul_zero, add_zero] at this
    rw [this]
    change proj ⟨0, -1⟩ = _
    norm_num
  · simp [crossingData]
  · intro i a z ha hz t ht
    match i with
    | 0 =>
      obtain rfl : ((1 : Fin 3), false) = a := Option.some.inj ha
      obtain rfl := Option.some.inj hz
      refine ⟨centre_add_mem (by simp) ?_, ?_⟩
      · rw [abs_mul, abs_of_nonneg ht.1]
        norm_num
        linarith [ht.2]
      · rw [patch_centre_add]
        change proj ⟨0, 1 / 2 - 3 / 2 * (1 - t)⟩ = _
        congr 1
        apply Complex.ext <;> simp <;> ring
    | i + 1 => simp at hz
  · intro z hz h0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    subst hz
    simp [Complex.ext_iff] at h0

/-- The coloured graph. -/
def crossingColouredGraph : ColouredGraph C orientation univ where
  toGraphData := crossingData Y X
  vertex_injective := (hasPaths_crossingData Y X).vertex_injective
  vertex_mem _ := trivial
  isPLPath := isPLPath_crossingData Y X
  edge_zero := (hasPaths_crossingData Y X).edge_zero
  edge_one := (hasPaths_crossingData Y X).edge_one
  edge_injOn e := by
    intro s hs t ht h
    fin_cases e
    · have h : 2 - 3 / 2 * s = 2 - 3 / 2 * t := (proj_eq_iff.1 h).2
      linarith
    · have h : 1 / 2 - 3 / 2 * s = 1 / 2 - 3 / 2 * t := (proj_eq_iff.1 h).2
      linarith
    · obtain ⟨m, hm⟩ := (proj_eq_iff.1 h).1
      replace hm : s - t = m := hm
      have h1 : (m : ℝ) < (1 : ℤ) := by rw [← hm]; push_cast; linarith [hs.2, ht.1]
      have h2 : ((-1 : ℤ) : ℝ) < m := by rw [← hm]; push_cast; linarith [hs.1, ht.2]
      norm_cast at h1 h2
      obtain rfl : m = 0 := by omega
      push_cast at hm
      linarith
  edge_mem e t ht := ⟨trivial, (hasPaths_crossingData Y X).edge_notMem e t ht⟩
  edge_disjoint e e' hne t ht t' ht' h := by
    have hh : ∀ e t, ((crossingData Y X).edge e t).2 =
        (![2 - 3 / 2 * t, 1 / 2 - 3 / 2 * t, 1 / 2] : Fin 3 → ℝ) e := by
      intro e t
      fin_cases e <;> rfl
    have h := congrArg Prod.snd h
    rw [hh, hh] at h
    have key : ∀ e e' : Fin 3, e ≠ e' → (![2 - 3 / 2 * t, 1 / 2 - 3 / 2 * t, 1 / 2] : Fin 3 → ℝ) e ≠
        (![2 - 3 / 2 * t', 1 / 2 - 3 / 2 * t', 1 / 2] : Fin 3 → ℝ) e' := by
      intro e e' hne h
      fin_cases e <;> fin_cases e' <;> simp at h hne <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
    exact key e e' hne h
  nodup_halfEdges v := by
    have key : ∀ v : Fin 3,
      ((![[(0, true)], [(1, true), (2, true), (0, false), (2, false)], [(1, false)]] :
        Fin 3 → List (Fin 3 × Bool)) v).Nodup := by decide
    exact key v
  mem_halfEdges := mem_halfEdges_crossingData Y X
  star v := match v with
    | ⟨0, _⟩ => exists_star_zero Y X
    | ⟨1, _⟩ => exists_star_one Y X
    | ⟨2, _⟩ => exists_star_two Y X

/-- Near the boundary of the annulus there is only the strand. -/
theorem crossingData_agree : ∃ K ⊆ {x : Cylinder | x.2 ∈ Ioo (0 : ℝ) 1}, IsCompact K ∧
    (crossingData Y X).AgreeOutside (strands (annulusLegs
      (onePoint ((DrinfeldCenter.forget C).obj Y))
      (onePoint ((DrinfeldCenter.forget C).obj Y)))) K := by
  have hin : ∀ x y : ℝ, proj ⟨x, y⟩ ∈ {x : Cylinder | x.2 ∈ Icc (1 / 4 : ℝ) (3 / 4)} ↔
      y ∈ Icc (1 / 4 : ℝ) (3 / 4) := fun x y => Iff.rfl
  set P := (DrinfeldCenter.forget C).obj Y with hP
  have h0 : ∀ t, (vertical 2 (3 / 4) (0, P)).1 t = proj ⟨0, 2 - 5 / 4 * t⟩ := fun t => by
    change proj _ = _
    congr 1
    apply Complex.ext
    · simp [AffineMap.lineMap_apply]
    · simp [AffineMap.lineMap_apply]
      ring
  have h1 : ∀ t, (vertical (1 / 4) (-1) (0, P)).1 t = proj ⟨0, 1 / 4 - 5 / 4 * t⟩ := fun t => by
    change proj _ = _
    congr 1
    apply Complex.ext
    · simp [AffineMap.lineMap_apply]
    · simp [AffineMap.lineMap_apply]
      ring
  refine ⟨{x | x.2 ∈ Icc (1 / 4) (3 / 4)}, fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    isCompact_annulus _ _, occursOutside_of_affine ?_ ?_, occursOutside_of_affine ?_ ?_⟩
  · intro e a b ha hab hb hn
    fin_cases e
    · have hb' : 2 - 3 / 2 * b ∉ Icc (1 / 4 : ℝ) (3 / 4) := hn b ⟨hab.le, le_rfl⟩
      have hb' : b < 5 / 6 := by
        by_contra h
        exact hb' ⟨by linarith, by linarith⟩
      refine ⟨(0 : Fin 2), 0, 6 / 5, by norm_num, by linarith, by linarith, rfl, fun t ht => ?_⟩
      refine (h0 _).trans ?_
      change _ = proj ⟨0, 2 - 3 / 2 * t⟩
      congr 2
      ring
    · have ha' : 1 / 2 - 3 / 2 * a ∉ Icc (1 / 4 : ℝ) (3 / 4) := hn a ⟨le_rfl, hab.le⟩
      have ha' : 1 / 6 < a := by
        by_contra h
        exact ha' ⟨by linarith, by linarith⟩
      refine ⟨(1 : Fin 2), -1 / 5, 6 / 5, by norm_num, by linarith, by linarith, rfl,
        fun t ht => ?_⟩
      refine (h1 _).trans ?_
      change _ = proj ⟨0, 1 / 2 - 3 / 2 * t⟩
      congr 2
      ring
    · exact absurd ((hin _ _).2 (by norm_num)) (hn a ⟨le_rfl, hab.le⟩)
  · intro v hv
    fin_cases v
    · refine ⟨(0 : Fin 4), ?_, rfl, Limits.zero_comp, ?_⟩
      · refine (h0 _).trans ?_
        change _ = proj ⟨0, 2⟩
        congr 2
        ring
      · intro i a hi
        match i with
        | 0 =>
          obtain rfl : ((0 : Fin 3), true) = a := Option.some.inj hi
          refine ⟨((0 : Fin 2), true), rfl, 6 / 5, by norm_num, fun t ht _ => ?_⟩
          refine (h0 (6 / 5 * t)).trans ?_
          change _ = proj ⟨0, 2 - 3 / 2 * t⟩
          congr 2
          ring
        | i + 1 => exact nomatch (show (none : Option (Fin 3 × Bool)) = some a from hi)
    · exact absurd ((hin _ _).2 (by norm_num)) hv
    · refine ⟨(3 : Fin 4), ?_, rfl, Limits.zero_comp, ?_⟩
      · refine (h1 _).trans ?_
        change _ = proj ⟨0, -1⟩
        congr 2
        ring
      · intro i a hi
        match i with
        | 0 =>
          obtain rfl : ((1 : Fin 3), false) = a := Option.some.inj hi
          refine ⟨((1 : Fin 2), false), rfl, 6 / 5, by norm_num, fun t ht _ => ?_⟩
          refine (h1 (1 - 6 / 5 * t)).trans ?_
          change _ = proj ⟨0, 1 / 2 - 3 / 2 * (1 - t)⟩
          congr 2
          ring
        | i + 1 => exact nomatch (show (none : Option (Fin 3 × Bool)) = some a from hi)
  · intro e a b ha hab hb hn
    match e with
    | ⟨0, _⟩ =>
      refine ⟨(0 : Fin 3), 0, 5 / 6, by norm_num, by linarith, by linarith, rfl, fun t ht => ?_⟩
      refine Eq.trans ?_ (h0 t).symm
      change proj ⟨0, 2 - 3 / 2 * (0 + 5 / 6 * t)⟩ = _
      congr 2
      ring
    | ⟨1, _⟩ =>
      refine ⟨(1 : Fin 3), 1 / 6, 5 / 6, by norm_num, by linarith, by linarith, rfl, fun t ht => ?_⟩
      refine Eq.trans ?_ (h1 t).symm
      change proj ⟨0, 1 / 2 - 3 / 2 * (1 / 6 + 5 / 6 * t)⟩ = _
      congr 2
      ring
  · intro v hv
    match v with
    | ⟨0, _⟩ =>
      refine ⟨(0 : Fin 3), ?_, rfl, Limits.zero_comp, ?_⟩
      · refine Eq.trans ?_ (h0 0).symm
        change proj ⟨0, 2⟩ = _
        congr 2
        ring
      · intro i a hi
        match i with
        | 0 =>
          obtain rfl : ((0 : Fin 2), true) = a := Option.some.inj hi
          refine ⟨((0 : Fin 3), true), rfl, 5 / 6, by norm_num, fun t ht _ => ?_⟩
          refine Eq.trans ?_ (h0 t).symm
          change proj ⟨0, 2 - 3 / 2 * (5 / 6 * t)⟩ = _
          congr 2
          ring
        | i + 1 => exact nomatch (show (none : Option (Fin 2 × Bool)) = some a from hi)
    | ⟨1, _⟩ =>
      refine absurd ?_ (show (vertical (1 / 4) (-1) (0, P)).1 0 ∉ _ from hv)
      rw [h1]
      exact (hin _ _).2 (by norm_num)
    | ⟨2, _⟩ =>
      refine absurd ?_ (show (vertical 2 (3 / 4) (0, P)).1 1 ∉ _ from hv)
      rw [h0]
      exact (hin _ _).2 (by norm_num)
    | ⟨3, _⟩ =>
      refine ⟨(2 : Fin 3), ?_, rfl, Limits.zero_comp, ?_⟩
      · refine Eq.trans ?_ (h1 1).symm
        change proj ⟨0, -1⟩ = _
        congr 2
        ring
      · intro i a hi
        match i with
        | 0 =>
          obtain rfl : ((1 : Fin 2), false) = a := Option.some.inj hi
          refine ⟨((1 : Fin 3), false), rfl, 5 / 6, by norm_num, fun t ht _ => ?_⟩
          refine Eq.trans ?_ (h1 (1 - t)).symm
          change proj ⟨0, 1 / 2 - 3 / 2 * (1 - 5 / 6 * t)⟩ = _
          congr 2
          ring
        | i + 1 => exact nomatch (show (none : Option (Fin 2 × Bool)) = some a from hi)

/-- The graph on the annulus. -/
def crossingGraph : AnnulusGraph (onePoint ((DrinfeldCenter.forget C).obj Y))
    (onePoint ((DrinfeldCenter.forget C).obj Y)) where
  toColouredGraph := crossingColouredGraph Y X
  agree := crossingData_agree Y X

end Published5.StringNet
