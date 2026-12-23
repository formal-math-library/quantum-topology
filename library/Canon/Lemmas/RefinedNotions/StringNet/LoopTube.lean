import Canon.Lemmas.BordismPresentation.StringNet.Marked.CrossData
import Canon.Lemmas.Published5.StringNet.CircleTube

/-!
# A loop round the annulus that crosses a vertical strand

A vertical strand through the annulus is crossed by the horizontal circle at the height `1 / 2`.

## Main definitions

* `RefinedNotions.StringNet.legValue`: one point on the circle.
* `RefinedNotions.StringNet.loopTube`: the graph.
-/

namespace RefinedNotions.StringNet

open CategoryTheory MonoidalCategory Set TensorCat
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open Published5.StringNet

universe v u

/-- The point `1 / 2` of the circle with the object `Y`. -/
noncomputable def legValue {C : Type u} (Y : C) : CircleValue C where
  points := [(1 / 2, Y)]
  pairwise := List.pairwise_singleton _ _
  mem := by norm_num

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]

/-- The data of the graph with a vertical strand coloured `Y`, which runs down, and the horizontal
circle at the height `1 / 2`, which starts where it crosses the strand, runs to the left there if
`s = true` and to the right if `s = false`, and is coloured `A`. The half-edges at the crossing are
the strand above, the circle on the left, the strand below and the circle on the right. -/
noncomputable def loopTubeData (Y A : C) (s : Bool)
    (c : 𝟙_ C ⟶ lineObj [(Y, false), (A, s), (Y, true), (A, !s)]) : GraphData C Cylinder where
  numVertices := 3
  numEdges := 3
  vertex := ![proj ⟨1 / 2, 2⟩, proj ⟨1 / 2, -1⟩, proj ⟨1 / 2, 1 / 2⟩]
  edge := ![fun t => proj ⟨1 / 2, 2 - 3 / 2 * t⟩, fun t => proj ⟨1 / 2, 1 / 2 - 3 / 2 * t⟩,
    fun t => proj ⟨1 / 2 + cond s (-t) t, 1 / 2⟩]
  source := ![0, 2, 2]
  target := ![2, 1, 2]
  colour := ![Y, Y, A]
  halfEdges := ![[(0, true)], [(1, false)], [(0, false), (2, s), (1, true), (2, !s)]]
  vertexColour
    | 0 => 0
    | 1 => 0
    | 2 => c

variable (Y A : C) (s : Bool) (c : 𝟙_ C ⟶ lineObj [(Y, false), (A, s), (Y, true), (A, !s)])

/-- The edges are piecewise linear. -/
theorem isPLPath_loopTubeData (e : Fin 3) : IsPLPath ((loopTubeData Y A s c).edge e) := by
  have h (γ : ℝ → ℂ) (z w : ℂ) (hγ : ∀ t, γ t = AffineMap.lineMap z w t) :
      IsPLPath fun t => proj (γ t) := by
    obtain rfl : γ = AffineMap.lineMap z w := funext hγ
    exact isPLPath_proj _
  fin_cases e
  · exact h _ ⟨1 / 2, 2⟩ ⟨1 / 2, 1 / 2⟩ fun t =>
      Complex.ext (by simp [lineMap_re]) (by simp [lineMap_im]; ring)
  · exact h _ ⟨1 / 2, 1 / 2⟩ ⟨1 / 2, -1⟩ fun t =>
      Complex.ext (by simp [lineMap_re]) (by simp [lineMap_im]; ring)
  · exact h _ ⟨1 / 2, 1 / 2⟩ ⟨1 / 2 + cond s (-1) 1, 1 / 2⟩ fun t =>
      Complex.ext (by cases s <;> simp [lineMap_re]) (by simp [lineMap_im])

/-- The edges are paths between their ends. -/
theorem hasPaths_loopTubeData : HasPaths (loopTubeData Y A s c) where
  vertex_injective i j h := by
    have h := congrArg Prod.snd h
    change Fin 3 at i j
    fin_cases i <;> fin_cases j <;> simp [loopTubeData, proj] at h ⊢ <;> norm_num at h
  continuousOn e := continuousOn_iff_continuous_domRestrict.2 (isPLPath_loopTubeData Y A s c e).1
  edge_zero e := by
    change Fin 3 at e
    fin_cases e <;> exact proj_eq_iff.2 ⟨⟨0, by cases s <;> simp⟩, by norm_num⟩
  edge_one e := by
    change Fin 3 at e
    fin_cases e
    · exact proj_eq_iff.2 ⟨⟨0, by simp⟩, by norm_num⟩
    · exact proj_eq_iff.2 ⟨⟨0, by simp⟩, by norm_num⟩
    · exact proj_eq_iff.2 ⟨⟨cond s (-1) 1, by cases s <;> simp⟩, rfl⟩
  edge_notMem e t ht := by
    rintro ⟨i, hi⟩
    have h1 := ht.1
    have h2 := ht.2
    change Fin 3 at e i
    fin_cases e <;> fin_cases i <;> obtain ⟨⟨m, hm⟩, h⟩ := proj_eq_iff.1 hi <;> simp at h <;>
      try linarith
    have h3 : (-1 : ℝ) < m := by cases s <;> simp at hm <;> linarith
    have h4 : (m : ℝ) < 1 := by cases s <;> simp at hm <;> linarith
    have h5 : (m : ℝ) ≠ 0 := by cases s <;> simp at hm <;> linarith
    norm_cast at h3 h4 h5
    omega
  mem_halfEdges v a := by
    have h : ∀ (s b : Bool) (v e : Fin 3), (e, b) ∈ (![[(0, true)], [(1, false)],
        [(0, false), (2, s), (1, true), (2, !s)]] : Fin 3 → List (Fin 3 × Bool)) v ↔
          (cond b ![0, 2, 2] ![2, 1, 2] : Fin 3 → Fin 3) e = v := by decide
    obtain ⟨e, _ | _⟩ := a <;> exact h s _ v e

omit [Preadditive C] in
/-- A star disc of a vertex at the angle `1 / 2`, from the directions of the half-edges. -/
theorem exists_isStar_of_directions {L : GraphData C Cylinder} (H : HasPaths L)
    {v : Fin L.numVertices} {y : ℝ} (hv : L.vertex v = proj ⟨1 / 2, y⟩) {w : List ℂ}
    (hlen : w.length = (L.halfEdges v).length)
    (hw : ∀ (i : ℕ) a z, (L.halfEdges v)[i]? = some a → w[i]? = some z →
      |z.re| ≤ 3 ∧ |z.im| ≤ 3 ∧ ∀ t, L.germ a t = proj ⟨1 / 2 + z.re / 2 * t, y + z.im / 2 * t⟩)
    (hne : ∀ z ∈ w, z ≠ 0) (hray : w.Pairwise fun z z' => ¬ SameRay ℝ z z')
    (hccw : w.Triplewise CcwVec) : ∃ h : ℂ → Cylinder, IsEmbeddedDisc orientation univ h ∧
      L.IsStar h unitSquare v squareCentre ((List.range (L.halfEdges v).length).map fun i =>
        bottomPoint (L.halfEdges v).length i) := by
  have hd : IsEmbeddedDisc orientation univ (patch (1 / 4) (3 / 4) (y - 1 / 4) (y + 1 / 4)) :=
    isEmbeddedDisc_patch (by norm_num) (by norm_num) (by linarith) fun _ _ _ _ => trivial
  have hg (z : ℂ) (t : ℝ) : patch (1 / 4) (3 / 4) (y - 1 / 4) (y + 1 / 4)
      (squareCentre + t • z) = proj ⟨1 / 2 + z.re / 2 * t, y + z.im / 2 * t⟩ := by
    rw [patch_apply]
    congr 1
    apply Complex.ext <;> simp <;> ring
  refine H.exists_isStar hd (ε := 1 / 6) (interior_unitSquare ▸ squareCentre_mem_interior)
    (hv.trans (by simpa using (hg 0 0).symm)) hlen (by norm_num) (fun i a z ha hz t ht => ?_)
    hne hray hccw
  obtain ⟨h1, h2, h3⟩ := hw i a z ha hz
  have h1 := abs_le.1 h1
  have h2 := abs_le.1 h2
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, (h3 t).trans (hg z t).symm⟩ <;> simp <;> nlinarith [ht.1, ht.2]

/-- Every vertex has a star disc. -/
theorem exists_isStar_loopTubeData (v : Fin 3) : ∃ h : ℂ → Cylinder,
    IsEmbeddedDisc orientation univ h ∧ (loopTubeData Y A s c).IsStar h unitSquare v squareCentre
      ((List.range ((loopTubeData Y A s c).halfEdges v).length).map fun i =>
        bottomPoint ((loopTubeData Y A s c).halfEdges v).length i) := by
  have H := hasPaths_loopTubeData Y A s c
  fin_cases v
  · refine exists_isStar_of_directions H (y := 2) rfl (w := [⟨0, -3⟩]) rfl (fun i a z ha hz => ?_)
      (fun z hz h => by simp [h, Complex.ext_iff] at hz) (List.pairwise_singleton _ _) (by simp)
    match i with
    | 0 =>
      obtain rfl := Option.some.inj ha
      obtain rfl := Option.some.inj hz
      exact ⟨by norm_num, by norm_num, fun t => proj_eq_iff.2 ⟨⟨0, by simp⟩, by simp; ring⟩⟩
    | i + 1 => simp at hz
  · refine exists_isStar_of_directions H (y := -1) rfl (w := [⟨0, 3⟩]) rfl (fun i a z ha hz => ?_)
      (fun z hz h => by simp [h, Complex.ext_iff] at hz) (List.pairwise_singleton _ _) (by simp)
    match i with
    | 0 =>
      obtain rfl := Option.some.inj ha
      obtain rfl := Option.some.inj hz
      exact ⟨by norm_num, by norm_num, fun t => proj_eq_iff.2 ⟨⟨0, by simp⟩, by simp; ring⟩⟩
    | i + 1 => simp at hz
  · have hc := triplewise_ccwVec_cross (u := ⟨0, -1⟩) (d := ⟨2, 0⟩) (by norm_num [cross])
      (a := 3) (b := 3) (by norm_num) (by norm_num)
    refine exists_isStar_of_directions H (y := 1 / 2) rfl
      (w := [-((3 : ℝ) • ⟨0, -1⟩), -⟨2, 0⟩, (3 : ℝ) • ⟨0, -1⟩, ⟨2, 0⟩]) rfl (fun i a z ha hz => ?_)
      (fun z hz h => by simp [h, Complex.ext_iff] at hz) hc.2 hc.1
    match i with
    | 0 =>
      obtain rfl := Option.some.inj ha
      obtain rfl := Option.some.inj hz
      exact ⟨by norm_num, by norm_num, fun t => proj_eq_iff.2 ⟨⟨0, by simp⟩, by simp; ring⟩⟩
    | 1 =>
      obtain rfl := Option.some.inj ha
      obtain rfl := Option.some.inj hz
      exact ⟨by norm_num, by norm_num, fun t => proj_eq_iff.2
        ⟨⟨cond s 0 1, by cases s <;> simp⟩, by simp⟩⟩
    | 2 =>
      obtain rfl := Option.some.inj ha
      obtain rfl := Option.some.inj hz
      exact ⟨by norm_num, by norm_num, fun t => proj_eq_iff.2 ⟨⟨0, by simp⟩, by simp; ring⟩⟩
    | 3 =>
      obtain rfl := Option.some.inj ha
      obtain rfl := Option.some.inj hz
      exact ⟨by norm_num, by norm_num, fun t => proj_eq_iff.2
        ⟨⟨cond s (-1) 0, by cases s <;> simp⟩, by simp⟩⟩
    | i + 4 => simp at hz

omit [Preadditive C] in
/-- The half-edges at two one-valent vertices. -/
theorem exists_germ_of_singleton {G G' : GraphData C Cylinder} {v : Fin G.numVertices}
    {v' : Fin G'.numVertices} {a : Fin G.numEdges × Bool} {a' : Fin G'.numEdges × Bool}
    (ha : G.halfEdges v = [a]) (ha' : G'.halfEdges v' = [a']) {r : ℝ} (hr : 0 < r)
    (h : ∀ t, G'.germ a' (r * t) = G.germ a t) (i : ℕ) (b) (hb : (G.halfEdges v)[i]? = some b) :
    ∃ b', (G'.halfEdges v')[i]? = some b' ∧
      ∃ r > 0, ∀ t ∈ Icc (0 : ℝ) 1, r * t ≤ 1 → G'.germ b' (r * t) = G.germ b t := by
  rw [ha] at hb
  rw [ha']
  match i with
  | 0 =>
    obtain rfl := Option.some.inj hb
    exact ⟨a', rfl, r, hr, fun t _ _ => h t⟩
  | i + 1 => simp at hb

/-- Near the circles the graph is the strand. -/
theorem loopTubeData_agree : (loopTubeData Y A s c).AgreeOutside
    (strands (annulusLegs (legValue Y) (legValue Y))) {x | x.2 ∈ Icc (1 / 4) (3 / 4)} := by
  have hp (z w : ℂ) (y t : ℝ) (hz : z.re = 1 / 2) (hw : w.re = 1 / 2)
      (h : z.im + t * (w.im - z.im) = y) : proj (AffineMap.lineMap z w t) = proj ⟨1 / 2, y⟩ :=
    congrArg proj (Complex.ext (by simp [lineMap_re, hz, hw]) ((lineMap_im z w t).trans h))
  refine ⟨occursOutside_of_affine (fun e a b ha hab hb hn => ?_) fun v hv => ?_,
    occursOutside_of_affine (fun e a b ha hab hb hn => ?_) fun v hv => ?_⟩
  · change Fin 3 at e
    fin_cases e
    · have h : 2 - 3 / 2 * b ∉ Icc (1 / 4 : ℝ) (3 / 4) := hn b ⟨hab.le, le_rfl⟩
      have h : b < 5 / 6 := by
        by_contra h'
        exact h ⟨by linarith, by linarith⟩
      exact ⟨(0 : Fin 2), 0, 6 / 5, by norm_num, by linarith, by linarith, rfl,
        fun t _ => hp _ _ _ _ rfl rfl (by simp; ring)⟩
    · have h : 1 / 2 - 3 / 2 * a ∉ Icc (1 / 4 : ℝ) (3 / 4) := hn a ⟨le_rfl, hab.le⟩
      have h : 1 / 6 < a := by
        by_contra h'
        exact h ⟨by linarith, by linarith⟩
      exact ⟨(1 : Fin 2), -1 / 5, 6 / 5, by norm_num, by linarith, by linarith, rfl,
        fun t _ => hp _ _ _ _ rfl rfl (by simp; ring)⟩
    · exact absurd (show (1 / 2 : ℝ) ∈ Icc (1 / 4) (3 / 4) by norm_num) (hn a ⟨le_rfl, hab.le⟩)
  · change Fin 3 at v
    fin_cases v
    · exact ⟨(0 : Fin 4), hp _ _ _ _ rfl rfl (by simp), rfl, Limits.zero_comp,
        exists_germ_of_singleton (a' := ((0 : Fin 2), true)) rfl rfl (r := 6 / 5) (by norm_num)
          fun t => hp _ _ _ _ rfl rfl (by simp; ring)⟩
    · exact ⟨(3 : Fin 4), hp _ _ _ _ rfl rfl (by simp), rfl, Limits.zero_comp,
        exists_germ_of_singleton (a' := ((1 : Fin 2), false)) rfl rfl (r := 6 / 5) (by norm_num)
          fun t => hp _ _ _ _ rfl rfl (by simp; ring)⟩
    · exact absurd (show (1 / 2 : ℝ) ∈ Icc (1 / 4) (3 / 4) by norm_num) hv
  · change Fin 2 at e
    fin_cases e
    · exact ⟨(0 : Fin 3), 0, 5 / 6, by norm_num, by linarith, by linarith, rfl,
        fun t _ => (hp _ _ _ _ rfl rfl (by simp; ring)).symm⟩
    · exact ⟨(1 : Fin 3), 1 / 6, 5 / 6, by norm_num, by linarith, by linarith, rfl,
        fun t _ => (hp _ _ _ _ rfl rfl (by simp; ring)).symm⟩
  · change Fin 4 at v
    fin_cases v
    · exact ⟨(0 : Fin 3), (hp _ _ _ _ rfl rfl (by simp)).symm, rfl, Limits.zero_comp,
        exists_germ_of_singleton (a' := ((0 : Fin 3), true)) rfl rfl (r := 5 / 6) (by norm_num)
          fun t => (hp _ _ _ _ rfl rfl (by simp; ring)).symm⟩
    · refine absurd (show (AffineMap.lineMap (⟨1 / 2, 1 / 4⟩ : ℂ) ⟨1 / 2, -1⟩ (0 : ℝ)).im ∈
        Icc (1 / 4 : ℝ) (3 / 4) by norm_num) hv
    · refine absurd (show (AffineMap.lineMap (⟨1 / 2, 2⟩ : ℂ) ⟨1 / 2, 3 / 4⟩ (1 : ℝ)).im ∈
        Icc (1 / 4 : ℝ) (3 / 4) by norm_num) hv
    · exact ⟨(1 : Fin 3), (hp _ _ _ _ rfl rfl (by simp)).symm, rfl, Limits.zero_comp,
        exists_germ_of_singleton (a' := ((1 : Fin 3), false)) rfl rfl (r := 5 / 6) (by norm_num)
          fun t => (hp _ _ _ _ rfl rfl (by simp; ring)).symm⟩

/-- The graph with a vertical strand coloured `Y` and the horizontal circle at the height `1 / 2`
coloured `A`, with the colour `c` of the crossing. -/
noncomputable def loopTube : AnnulusGraph (legValue Y) (legValue Y) where
  toGraphData := loopTubeData Y A s c
  vertex_injective := (hasPaths_loopTubeData Y A s c).vertex_injective
  vertex_mem _ := mem_univ _
  isPLPath := isPLPath_loopTubeData Y A s c
  edge_zero := (hasPaths_loopTubeData Y A s c).edge_zero
  edge_one := (hasPaths_loopTubeData Y A s c).edge_one
  edge_injOn e := by
    change Fin 3 at e
    intro t ht t' ht' h
    fin_cases e
    · have := (proj_eq_iff.1 h).2
      simp at this
      exact this
    · have := (proj_eq_iff.1 h).2
      simp at this
      exact this
    · obtain ⟨⟨m, hm⟩, -⟩ := proj_eq_iff.1 h
      have h1 := ht.1
      have h2 := ht.2
      have h1' := ht'.1
      have h2' := ht'.2
      have h3 : (-1 : ℝ) < m := by cases s <;> simp at hm <;> linarith
      have h4 : (m : ℝ) < 1 := by cases s <;> simp at hm <;> linarith
      norm_cast at h3 h4
      obtain rfl : m = 0 := by omega
      cases s <;> simp at hm <;> linarith
  edge_mem e t ht := ⟨mem_univ _, (hasPaths_loopTubeData Y A s c).edge_notMem e t ht⟩
  edge_disjoint e e' he t ht t' ht' h := by
    have h1 := ht.1
    have h2 := ht.2
    have h1' := ht'.1
    have h2' := ht'.2
    change Fin 3 at e e'
    fin_cases e <;> fin_cases e' <;> first
      | exact he rfl
      | (have := (proj_eq_iff.1 h).2; simp at this; linarith)
  nodup_halfEdges v := by
    have h : ∀ (s : Bool) (v : Fin 3), ((![[(0, true)], [(1, false)],
        [(0, false), (2, s), (1, true), (2, !s)]] : Fin 3 → List (Fin 3 × Bool)) v).Nodup := by
      decide
    exact h s v
  mem_halfEdges := (hasPaths_loopTubeData Y A s c).mem_halfEdges
  star v := by
    simpa only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.map_map,
      Function.comp_def] using exists_isStar_loopTubeData Y A s c v
  agree := ⟨_, fun x hx => ⟨lt_of_lt_of_le (by norm_num) hx.1, hx.2.trans_lt (by norm_num)⟩,
    isCompact_annulus _ _, loopTubeData_agree Y A s c⟩

end RefinedNotions.StringNet
