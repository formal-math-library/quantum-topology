import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockExterior
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockPictures

/-!
# The projected part of the level set in the round model

The tetrahedron of gauge `6 δ` about the centre of a facet is the node region of scale `δ`. Out of
these regions the tube of radius `ε` along the chord of two centres consists of the points at
which the triangle of the two facets leads and the vector on it is shorter than
`ε (3 + 5 t) / 60` at the gauge `t`. So the exterior with round tubes is the round model less its
holes, and the map onto it takes the faces and rims of a block to the node spheres and tube walls.

## Main results

* `Canon.CraneYetter.nodeGauge_nodePoint`;
* `Canon.CraneYetter.arcTube_cases`, `exists_arcTube_eq`: what a tube consists of;
* `Canon.CraneYetter.exists_exteriorMap`: the map from the projected part to the round model.
-/

open Set Metric Function

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {z : Fin 5 → ℝ} {p : Equiv.Perm (Fin 5)}

private theorem arc_data (j : Fin 10) :
    fingerFace true (arcEnd true j false).1 ≠ fingerFace true (arcEnd true j true).1 ∧
      Injective (arcTriangle j) := by
  revert j; decide

private theorem exists_arc_avoiding :
    ∀ a b : Fin 5, a ≠ b → ∃ j, ∀ i, arcTriangle j i ≠ a ∧ arcTriangle j i ≠ b := by
  decide

private theorem arc_faces : ∀ j : Fin 10, ∀ u : Fin 5, (∀ i, arcTriangle j i ≠ u) →
    fingerFace true (arcEnd true j false).1 = u ∨ fingerFace true (arcEnd true j true).1 = u := by
  decide

private theorem arc_avoiding {j : Fin 10} {a b : Fin 5} (hab : a ≠ b)
    (h : ∀ i, arcTriangle j i ≠ a ∧ arcTriangle j i ≠ b) :
    ((fingerFace true (arcEnd true j false).1 = a ∧ fingerFace true (arcEnd true j true).1 = b) ∨
      (fingerFace true (arcEnd true j false).1 = b ∧ fingerFace true (arcEnd true j true).1 = a)) ∧
    ∀ u, (∀ i, arcTriangle j i ≠ u) → u = a ∨ u = b := by
  rcases arc_faces j a fun i => (h i).1 with e | e <;>
    rcases arc_faces j b fun i => (h i).2 with e' | e'
  · exact absurd (e.symm.trans e') hab
  · exact ⟨.inl ⟨e, e'⟩, fun u hu => (arc_faces j u hu).imp (·.symm.trans e) (·.symm.trans e')⟩
  · exact ⟨.inr ⟨e', e⟩, fun u hu =>
      (arc_faces j u hu).symm.imp (·.symm.trans e) (·.symm.trans e')⟩
  · exact absurd (e.symm.trans e') hab

private theorem exists_vertex_off :
    ∀ j j' : Fin 10, j ≠ j' → ∃ i, ∀ i', arcTriangle j i' ≠ arcTriangle j' i := by
  decide

/-- The least but one coordinate, read off two coordinates. -/
private theorem ranked_three_eq {a b : Fin 5} {c : ℝ} (hab : a ≠ b) (ha : z a ≤ c) (hb : z b = c)
    (hle : ∀ u, u ≠ a → c ≤ z u) : ranked 3 z = c := by
  refine le_antisymm ((ranked_le_iff (by simp)).2 fun t ht => ?_)
    ((le_ranked_iff (by simp)).2
      ⟨Finset.univ.erase a, by simp, fun u hu => hle u (Finset.ne_of_mem_erase hu)⟩)
  by_contra h
  push Not at h
  have hsub : t ⊆ (Finset.univ.erase a).erase b := fun u hu =>
    Finset.mem_erase.2 ⟨fun e => (h u hu).ne' (e ▸ hb),
      Finset.mem_erase.2 ⟨fun e => (h u hu).not_ge (e ▸ ha), Finset.mem_univ u⟩⟩
  have := Finset.card_le_card hsub
  rw [ht, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩),
    Finset.card_erase_of_mem (Finset.mem_univ a)] at this
  simp at this

/-- The gauge in the node chart is six times the scale. -/
theorem nodeGauge_nodePoint (k : Fin 5) {x : E} (h : ∀ u, 0 ≤ nodePoint k x u) :
    nodeGauge (nodePoint k x) = 6 * nodeScale x := by
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun i => nodeCoord x i)
  have e : ranked 3 (nodePoint k x) = 1 / 4 + ⨅ i, nodeCoord x i := by
    refine ranked_three_eq (a := k) (b := k.succAbove i) (Fin.succAbove_ne k i).symm ?_ ?_ ?_
    · rw [nodePoint_self, ← hi, ← nodePoint_succAbove]
      exact h _
    · rw [nodePoint_succAbove, hi]
    · intro u hu
      obtain ⟨m, rfl⟩ := (Fin.eq_self_or_eq_succAbove k u).resolve_left hu
      rw [nodePoint_succAbove]
      linarith [ciInf_le (Set.finite_range fun i => nodeCoord x i).bddBelow m]
  rw [nodeGauge, e, nodeScale]
  ring

/-- A point of a facet in the node chart. -/
private theorem exists_nodePoint_nodeScale (hz : z ∈ stdSimplex ℝ (Fin 5)) {k : Fin 5}
    (hk : z k = 0) : ∃ x, nodePoint k x = z ∧ 6 * nodeScale x = nodeGauge z := by
  obtain ⟨x, rfl⟩ := exists_nodePoint_eq hk hz.2
  exact ⟨x, rfl, (nodeGauge_nodePoint k hz.1).symm⟩

/-- A sum over the vertices is one over a triangle and the two vertices off it. -/
private theorem sum_triangle {q : Fin 3 → Fin 5} {a b : Fin 5} (hq : Injective q) (hab : a ≠ b)
    (ha : a ∉ range q) (hb : b ∉ range q) (g : Fin 5 → ℝ) :
    ∑ u, g u = g a + (g b + (g (q 0) + g (q 1) + g (q 2))) := by
  have ha' : a ∉ insert b (Finset.univ.image q) := by simp [hab, Set.mem_range] at ha ⊢; exact ha
  have hb' : b ∉ Finset.univ.image q := by simpa using hb
  rw [← Finset.eq_univ_of_card (insert a (insert b (Finset.univ.image q))) (by
      rw [Finset.card_insert_of_notMem ha', Finset.card_insert_of_notMem hb',
        Finset.card_image_of_injective _ hq]
      simp),
    Finset.sum_insert ha', Finset.sum_insert hb', Finset.sum_image hq.injOn, Fin.sum_univ_three]

private theorem mem_range_triangle {q : Fin 3 → Fin 5} {a b u : Fin 5} (hq : Injective q)
    (hab : a ≠ b) (ha : a ∉ range q) (hb : b ∉ range q) (hua : u ≠ a) (hub : u ≠ b) :
    u ∈ range q := by
  by_contra hn
  have hsum := sum_triangle hq hab ha hb fun v => if v = u then (1 : ℝ) else 0
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, if_neg (Ne.symm hua),
    if_neg (Ne.symm hub), if_neg fun e => hn ⟨0, e⟩, if_neg fun e => hn ⟨1, e⟩,
    if_neg fun e => hn ⟨2, e⟩] at hsum
  norm_num at hsum

/-- The spread is the length of the vector on a triangle off which lie the two least values. -/
private theorem norm_triangleVector_eq (h : FaceRanking z p) {q : Fin 3 → Fin 5} {a b : Fin 5}
    (hq : Injective q) (hab : a ≠ b) (ha : a ∉ range q) (hb : b ∉ range q)
    (hza : z a = z (p 4)) (hzb : z b = z (p 3)) :
    ‖triangleVector q z‖ = √(faceSpread z) := by
  have e : ∀ g : ℝ → ℝ, g (z (q 0)) + g (z (q 1)) + g (z (q 2)) =
      g (z (p 0)) + g (z (p 1)) + g (z (p 2)) := fun g => by
    have := sum_triangle hq hab ha hb fun u => g (z u)
    rw [← Equiv.sum_comp p, Fin.sum_univ_five, hza, hzb] at this
    linarith
  have h1 := e id
  have h2 := e fun v => v ^ 2
  simp only [id_eq] at h1
  rw [Complex.norm_def, h.faceSpread_eq, Complex.normSq_apply, triangleVector]
  congr 1
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  linear_combination (3 / 2) * h2 - (1 / 2) *
    (z (q 0) + z (q 1) + z (q 2) + z (p 0) + z (p 1) + z (p 2)) * h1 +
      (1 / 4) * (z (q 1) - z (q 2)) ^ 2 * h3

/-- The shift by the vector of three coordinates centres them. -/
private theorem triangleShift_triangleVector {q : Fin 3 → Fin 5} (hq : Injective q) (r : ℝ)
    (x : Fin 5 → ℝ) (i : Fin 3) : triangleShift q (r • triangleVector q x) (q i) =
      r * (x (q i) - (x (q 0) + x (q 1) + x (q 2)) / 3) := by
  have h3 : √3 ≠ 0 := by positivity
  have h10 : q 1 ≠ q 0 := hq.ne (by decide)
  have h20 : q 2 ≠ q 0 := hq.ne (by decide)
  have h21 : q 2 ≠ q 1 := hq.ne (by decide)
  fin_cases i <;> simp [triangleShift, triangleVector, h10, h20, h21] <;> field_simp <;> ring

section

variable {γ ε : ℝ} (hγ' : γ ≤ 1 / 2) (hεγ : ε ≤ γ / 4)
include hγ' hεγ

/-- A point of a tube on the half towards its first facet. -/
private theorem tubePoint_half {q : Fin 3 → Fin 5} {a b : Fin 5} (hq : Injective q) (hab : a ≠ b)
    (ha : a ∉ range q) (hb : b ∉ range q) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2) {w : ℂ}
    (hw : ‖w‖ ≤ ε) :
    let z := tubePoint a b q (s, w)
    nodeGauge z < γ ∨ √(faceSpread z) = (3 + 5 * nodeGauge z) / 60 * ‖w‖ ∧
      triangleVector q z = ((3 + 5 * nodeGauge z) / 60) • w ∧
      ∀ i, ∀ u ∉ range q, z u ≤ z (q i) := by
  intro z
  have hD : 0 < 4 - 5 * s := by linarith
  have hw2 : ‖w‖ ≤ 1 / 2 := by linarith
  have hz : z ∈ stdSimplex ℝ (Fin 5) ∧ ∃ i, z i = 0 := tubePoint_mem hab hq ha hb (s, w)
  have hu : ∀ u, z u = (4 - 5 * s + ((1 - s) * centreDir a u + s * centreDir b u +
      triangleShift q w u)) / (5 * (4 - 5 * s)) := tubePoint_eq hab ha hb hs hw2
  have hza : z a = 0 := by
    rw [hu, triangleShift_eq_zero ha, centreDir, centreDir, if_pos rfl, if_neg hab,
      div_eq_zero_iff]
    left; ring
  have hzb : z b = (1 - 2 * s) / (4 - 5 * s) := by
    rw [hu, triangleShift_eq_zero hb, centreDir, centreDir, if_pos rfl, if_neg hab.symm]
    field_simp
    ring
  have hzq : ∀ i, z (q i) =
      (5 * (4 - 5 * s))⁻¹ * triangleShift q w (q i) + (1 - s) / (4 - 5 * s) := fun i => by
    rw [hu, centreDir, centreDir, if_neg fun e => ha ⟨i, e⟩, if_neg fun e => hb ⟨i, e⟩]
    field_simp
    ring
  have hlow : ∀ u, u ≠ a → min ((1 - 2 * s) / (4 - 5 * s))
      ((1 - s - 2 * ‖w‖ / 5) / (4 - 5 * s)) ≤ z u := fun u hua => by
    by_cases hub : u = b
    · rw [hub, hzb]
      exact min_le_left _ _
    obtain ⟨i, rfl⟩ : u ∈ range q := mem_range_triangle hq hab ha hb hua hub
    refine (min_le_right _ _).trans (le_of_sub_nonneg ?_)
    have := abs_le.1 (abs_triangleShift_le q w (q i))
    rw [hzq]
    have e : (5 * (4 - 5 * s))⁻¹ * triangleShift q w (q i) + (1 - s) / (4 - 5 * s) -
        (1 - s - 2 * ‖w‖ / 5) / (4 - 5 * s) =
        (triangleShift q w (q i) + 2 * ‖w‖) / (5 * (4 - 5 * s)) := by field_simp; ring
    rw [e]
    exact div_nonneg (by linarith) (by linarith)
  rcases lt_or_ge (5 * s) (2 * ‖w‖) with hcase | hcase
  · left
    have h3 : (1 - 2 * s - 2 * ‖w‖ / 5) / (4 - 5 * s) ≤ ranked 3 z :=
      (le_ranked_iff (by simp)).2 ⟨Finset.univ.erase a, by simp, fun u hua =>
        le_trans (le_min (div_le_div_of_nonneg_right (by linarith [norm_nonneg w]) hD.le)
          (div_le_div_of_nonneg_right (by linarith) hD.le))
          (hlow u (Finset.ne_of_mem_erase hua))⟩
    rw [nodeGauge]
    rw [div_le_iff₀ hD] at h3
    nlinarith
  · right
    have h3 : ranked 3 z = (1 - 2 * s) / (4 - 5 * s) := by
      refine ranked_three_eq hab (by rw [hza, ← hzb]; exact hz.1.1 b) hzb fun u hua => ?_
      exact le_trans (le_min le_rfl (div_le_div_of_nonneg_right (by linarith) hD.le)) (hlow u hua)
    obtain ⟨p, h⟩ := exists_faceRanking hz.1 hz.2
    have hn : (3 + 5 * nodeGauge z) / 60 = (5 * (4 - 5 * s))⁻¹ := by
      rw [nodeGauge, h3]
      field_simp
      ring
    have hv : triangleVector q z = ((3 + 5 * nodeGauge z) / 60) • w := by
      rw [hn]
      conv_rhs => rw [← (triangleVector_triangleShift hq w).1,
        ← triangleVector_smul_add _ ((1 - s) / (4 - 5 * s))]
      simp only [triangleVector, hzq]
    refine ⟨?_, hv, fun i u hu' => ?_⟩
    · rw [← norm_triangleVector_eq h hq hab ha hb (by rw [hza, h.zero])
        (by rw [hzb, ← h3]; exact h.ranked 3), hv, norm_smul, Real.norm_of_nonneg (by
          rw [hn]; positivity)]
    · have hqi : (1 - 2 * s) / (4 - 5 * s) ≤ z (q i) := by
        exact le_trans (le_min le_rfl (div_le_div_of_nonneg_right (by linarith) hD.le))
          (hlow (q i) fun e => ha ⟨i, e⟩)
      by_cases hua : u = a
      · rw [hua, hza]
        exact hz.1.1 _
      · by_contra hlt
        push Not at hlt
        rcases eq_or_ne u b with rfl | hub
        · linarith [hzb ▸ hlt]
        · exact hu' (mem_range_triangle hq hab ha hb hua hub)

/-- A point of a tube is in a node region, or its triangle leads and carries the vector. -/
theorem arcTube_cases (j : Fin 10) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {w : ℂ} (hw : ‖w‖ ≤ ε) :
    nodeGauge (arcTube j (s, w)) < γ ∨
      √(faceSpread (arcTube j (s, w))) = (3 + 5 * nodeGauge (arcTube j (s, w))) / 60 * ‖w‖ ∧
      triangleVector (arcTriangle j) (arcTube j (s, w)) =
        ((3 + 5 * nodeGauge (arcTube j (s, w))) / 60) • w ∧
      ∀ i, ∀ u ∉ range (arcTriangle j),
        arcTube j (s, w) u ≤ arcTube j (s, w) (arcTriangle j i) := by
  obtain ⟨hab, hq⟩ := arc_data j
  have hn : ∀ e, fingerFace true (arcEnd true j e).1 ∉ range (arcTriangle j) := fun e ⟨i, hi⟩ =>
    fingerFace_arcEnd true j e i hi.symm
  rcases le_total s (1 / 2) with hs' | hs'
  · exact tubePoint_half hγ' hεγ hq hab (hn false) (hn true) hs.1 hs' hw
  · rw [arcTube, ← tubePoint_swap]
    exact tubePoint_half hγ' hεγ hq hab.symm (hn true) (hn false) (by linarith [hs.2])
      (by linarith) hw

end

/-- Where a triangle leads, the point is on its tube. -/
theorem exists_arcTube_eq (h : FaceRanking z p) {j : Fin 10}
    (hj : ∀ i, arcTriangle j i ≠ p 3 ∧ arcTriangle j i ≠ p 4) (hT : 0 ≤ nodeGauge z)
    (hw : √(faceSpread z) * (60 / (3 + 5 * nodeGauge z)) ≤ 1 / 2) :
    ∃ s ∈ Icc (0 : ℝ) 1,
      z = arcTube j (s, (60 / (3 + 5 * nodeGauge z)) • triangleVector (arcTriangle j) z) ∧
      ‖(60 / (3 + 5 * nodeGauge z)) • triangleVector (arcTriangle j) z‖ =
        √(faceSpread z) * (60 / (3 + 5 * nodeGauge z)) := by
  set q := arcTriangle j with hqdef
  set T := nodeGauge z with hTdef
  set c := 60 / (3 + 5 * T) with hc
  set v := c • triangleVector q z with hv
  have hq : Injective q := (arc_data j).2
  have h43 : p 4 ≠ p 3 := p.injective.ne (by decide)
  obtain ⟨hends, hcover⟩ :=
    arc_avoiding (j := j) (a := p 4) (b := p 3) h43 fun i => ⟨(hj i).2, (hj i).1⟩
  have ha : p 4 ∉ range q := fun ⟨i, hi⟩ => (hj i).2 hi
  have hb : p 3 ∉ range q := fun ⟨i, hi⟩ => (hj i).1 hi
  have hc0 : 0 ≤ c := div_nonneg (by norm_num) (by linarith)
  have hnorm : ‖v‖ = √(faceSpread z) * c := by
    rw [hv, norm_smul, norm_triangleVector_eq h hq h43 ha hb rfl rfl,
      Real.norm_of_nonneg hc0, mul_comm]
  have hT1 : T ≤ 1 := by rw [hTdef, h.nodeGauge_eq]; linarith [h.nonneg]
  set s := 4 * T / (3 + 5 * T) with hs
  have hs0 : 0 ≤ s := div_nonneg (by linarith) (by linarith)
  have hs1 : s ≤ 1 / 2 := (div_le_iff₀ (by linarith)).2 (by linarith)
  have h3 : z (p 3) = (1 - T) / 4 := by linarith [h.nodeGauge_eq]
  have hsum := sum_triangle hq h43 ha hb z
  rw [h.mem.1.2, h.zero, h3] at hsum
  have hD : 4 - 5 * s = 12 / (3 + 5 * T) := by
    rw [hs]
    field_simp
    ring
  have key : z = tubePoint (p 4) (p 3) q (s, v) := by
    funext u
    rw [tubePoint_eq h43 ha hb hs1 (hnorm ▸ hw) u, hD]
    by_cases hu : u ∈ range q
    · obtain ⟨i, rfl⟩ := hu
      rw [centreDir, centreDir, if_neg (hj i).2, if_neg (hj i).1,
        triangleShift_triangleVector hq,
        show z (q 0) + z (q 1) + z (q 2) = (3 + T) / 4 by linarith, hc, hs]
      field_simp
      ring
    · rw [triangleShift_eq_zero hu]
      rcases hcover u fun i e => hu ⟨i, e⟩ with rfl | rfl
      · rw [centreDir, centreDir, if_pos rfl, if_neg h43, h.zero, hs]
        field_simp
        ring
      · rw [centreDir, centreDir, if_neg h43.symm, if_pos rfl, h3, hs]
        field_simp
        ring
  rcases hends with ⟨e0, e1⟩ | ⟨e0, e1⟩
  · exact ⟨s, ⟨hs0, by linarith⟩, by rw [arcTube, e0, e1]; exact key, hnorm⟩
  · exact ⟨1 - s, ⟨by linarith, by linarith⟩,
      by rw [arcTube, e0, e1, tubePoint_swap]; exact key, hnorm⟩

/-- Where the drop is positive one triangle leads. -/
private theorem lead_iff (h : FaceRanking z p) (hd : 0 < drop z) (j : Fin 10) :
    (∀ u ∉ range (arcTriangle j), ∀ i, z u ≤ z (arcTriangle j i)) ↔
      ∀ i, arcTriangle j i ≠ p 3 ∧ arcTriangle j i ≠ p 4 := by
  rw [h.drop_eq] at hd
  have hlow : ∀ {u}, u = p 3 ∨ u = p 4 → z u ≤ z (p 3) := by
    rintro u (rfl | rfl)
    exacts [le_rfl, h.anti (by decide)]
  have hhigh : ∀ {u}, u ≠ p 3 → u ≠ p 4 → z (p 2) ≤ z u := fun {u} h3 h4 => by
    obtain ⟨l, rfl⟩ := p.surjective u
    have h3' : l ≠ 3 := fun e => h3 (congrArg p e)
    have h4' : l ≠ 4 := fun e => h4 (congrArg p e)
    exact h.anti (by omega)
  constructor
  · intro hlead
    obtain ⟨j', hj'⟩ := exists_arc_avoiding (p 3) (p 4) (p.injective.ne (by decide))
    rcases eq_or_ne j j' with rfl | hne
    · exact hj'
    obtain ⟨i, hi⟩ := exists_vertex_off j j' hne
    obtain ⟨i₂, hi₂⟩ := exists_vertex_off j' j hne.symm
    have hv := hlow ((arc_avoiding (p.injective.ne (by decide)) hj').2 _ hi₂)
    linarith [hlead (arcTriangle j' i) (fun ⟨l, hl⟩ => hi l hl) i₂,
      hhigh (hj' i).1 (hj' i).2]
  · intro hj u hu i
    have := hlow ((arc_avoiding (p.injective.ne (by decide)) hj).2 u fun l e => hu ⟨l, e⟩)
    linarith [hhigh (hj i).1 (hj i).2]

/-- **The projected part in the round model.** For small radii it is carried onto the boundary
less node regions and tubes, by one map on all faces, keeping the meridional angle. -/
theorem exists_exteriorMap :
    ∃ δ₀ > 0, ∀ δ ∈ Ioc 0 δ₀, ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀,
      ∃ (Ξ : (Fin 5 → ℝ) → Fin 5 → ℝ) (θ : (Fin 4 → ℝ) → E),
        ContinuousOn Ξ (blockExterior level corner) ∧ InjOn Ξ (blockExterior level corner) ∧
        Ξ '' blockExterior level corner =
          {y | y ∈ stdSimplex ℝ (Fin 5) ∧ ∃ i, y i = 0} \ roundHoles δ ε ∧
        (∀ k, ∀ y ∈ blockExterior level corner,
          y ∈ blockFaceSet true k ↔ Ξ y ∈ nodePoint (fingerFace true k) '' {x | nodeScale x = δ}) ∧
        (∀ k, ∀ y ∈ blockExterior level corner ∩ blockFaceSet true k,
          Ξ y = nodePoint (fingerFace true k) (δ • θ (y ∘ (fingerFace true k).succAbove))) ∧
        (∀ j, ∀ y ∈ blockExterior level corner,
          y ∈ blockRim j ↔ Ξ y ∈ arcTube j '' {p | p.1 ∈ Icc 0 1 ∧ ‖p.2‖ = ε}) ∧
        ∀ j, ∀ y ∈ blockExterior level corner ∩ blockRim j, ∃ s ∈ Icc (0 : ℝ) 1,
          Ξ y = arcTube j (s, (ε : ℂ) * meridian (arcTriangle j) y) := by
  refine ⟨1 / 36, by norm_num, fun δ hδ => ⟨3 / 2 * δ, by linarith [hδ.1], fun ε hε => ?_⟩⟩
  obtain ⟨hδ0, hδ1⟩ := hδ
  obtain ⟨hε0, hεδ⟩ := hε
  have hγ : 0 < 6 * δ := by linarith
  have hγ' : 6 * δ ≤ 1 / 2 := by linarith
  have hεγ : ε ≤ 6 * δ / 4 := by linarith
  have hbij := bijOn_roundMap hγ hγ' hε0 hεγ
  set Ξ := roundMap (6 * δ) ε with hΞ
  -- a point on the wall over a leading triangle
  have hwall : ∀ {z : Fin 5 → ℝ} {p : Equiv.Perm (Fin 5)} {j : Fin 10}, FaceRanking z p →
      (∀ i, arcTriangle j i ≠ p 3 ∧ arcTriangle j i ≠ p 4) → 6 * δ ≤ nodeGauge z →
      √(faceSpread z) ≤ ε * (3 + 5 * nodeGauge z) / 60 → ∃ s ∈ Icc (0 : ℝ) 1,
      z = arcTube j (s, (60 / (3 + 5 * nodeGauge z)) • triangleVector (arcTriangle j) z) ∧
      ‖(60 / (3 + 5 * nodeGauge z)) • triangleVector (arcTriangle j) z‖ =
        √(faceSpread z) * (60 / (3 + 5 * nodeGauge z)) := fun {z p j} h hj hT hs => by
    refine exists_arcTube_eq h hj (hγ.le.trans hT) ?_
    calc √(faceSpread z) * (60 / (3 + 5 * nodeGauge z))
        ≤ ε * (3 + 5 * nodeGauge z) / 60 * (60 / (3 + 5 * nodeGauge z)) :=
          mul_le_mul_of_nonneg_right hs (div_nonneg (by norm_num) (by linarith))
      _ = ε := by field_simp [(by linarith : 3 + 5 * nodeGauge z ≠ 0)]
      _ ≤ 1 / 2 := by linarith
  have hrimdrop : ∀ {y : Fin 5 → ℝ}, y ∈ blockExterior level corner →
      level * drop y = corner * height y → 0 < drop y := fun {y} hy e => by
    have : 0 < height y := level_pos.trans_le hy.2.2.1
    norm_num [level, corner] at e
    linarith
  -- the exterior is the round model less the holes
  have hset : roundExterior (6 * δ) ε =
      {y | y ∈ stdSimplex ℝ (Fin 5) ∧ ∃ i, y i = 0} \ roundHoles δ ε := by
    ext z
    constructor
    · rintro ⟨hs, h0, hT, hr⟩
      refine ⟨⟨hs, h0⟩, ?_⟩
      rintro (hz | hz)
      · obtain ⟨k, x, hx, rfl⟩ := mem_iUnion.1 hz
        rw [nodeGauge_nodePoint _ hs.1] at hT
        linarith [mem_ofPred.1 hx]
      · obtain ⟨j, ⟨s, w⟩, ⟨hs', hw⟩, rfl⟩ := mem_iUnion.1 hz
        rcases arcTube_cases hγ' hεγ j hs' hw.le with hc | ⟨hc, -⟩
        · linarith
        · rw [hc] at hr
          nlinarith
    · rintro ⟨⟨hs, h0⟩, hn⟩
      have hT : 6 * δ ≤ nodeGauge z := by
        by_contra hlt
        obtain ⟨k, hk⟩ := h0
        obtain ⟨k, rfl⟩ := (fingerFace_bijective true).surjective k
        obtain ⟨x, hx, hxs⟩ := exists_nodePoint_nodeScale hs hk
        exact hn (.inl (mem_iUnion.2 ⟨k, x, show nodeScale x < δ by linarith, hx⟩))
      refine ⟨hs, h0, hT, ?_⟩
      by_contra hlt
      push Not at hlt
      obtain ⟨p, h⟩ := exists_faceRanking hs h0
      obtain ⟨j, hj⟩ := exists_arc_avoiding (p 3) (p 4) (p.injective.ne (by decide))
      obtain ⟨s, hs', hzs, hn'⟩ := hwall h hj hT hlt.le
      refine hn (.inr (mem_iUnion.2 ⟨j, _, ⟨hs', ?_⟩, hzs.symm⟩))
      rw [hn', mul_div_assoc', div_lt_iff₀ (by linarith)]
      linarith
  -- a rim
  have hrim : ∀ j, ∀ y ∈ blockExterior level corner,
      (y ∈ blockRim j ↔ Ξ y ∈ arcTube j '' {p | p.1 ∈ Icc 0 1 ∧ ‖p.2‖ = ε}) ∧
      (y ∈ blockRim j → ∃ s ∈ Icc (0 : ℝ) 1,
        Ξ y = arcTube j (s, (ε : ℂ) * meridian (arcTriangle j) y)) := by
    intro j y hy
    obtain ⟨p, h⟩ := exists_faceRanking hy.1 hy.2.1
    obtain ⟨hz, -, hT, hT1, hR, hm, hH, -⟩ := h.roundMap_spec hγ hγ' hε0 hεγ hy
    rw [← hΞ] at hz hT hT1 hR hm hH
    have hto : y ∈ blockRim j → ∃ s ∈ Icc (0 : ℝ) 1,
        Ξ y = arcTube j (s, (ε : ℂ) * meridian (arcTriangle j) y) := by
      rintro ⟨hd, hlead⟩
      have hj := (lead_iff h (hrimdrop hy hd) j).1 hlead
      have hs := (drop_eq_iff hγ hγ' hε0 hεγ hy).1 hd
      rw [← hΞ] at hs
      obtain ⟨s, hs', hzs, hn⟩ := hwall hz hj hT hs.le
      refine ⟨s, hs', hzs.trans ?_⟩
      congr 2
      set c := 60 / (3 + 5 * nodeGauge (Ξ y))
      have hc : √(faceSpread (Ξ y)) * c = ε := by
        simp only [hs, c]
        field_simp [(by linarith : 3 + 5 * nodeGauge (Ξ y) ≠ 0)]
      have hc0 : 0 < c := div_pos (by norm_num) (by linarith)
      have hne : triangleVector (arcTriangle j) (Ξ y) ≠ 0 := fun e => by
        rw [e, smul_zero, norm_zero, hc] at hn
        linarith
      obtain ⟨r, hr, e⟩ : ∃ r : ℝ, 0 < r ∧ triangleVector (arcTriangle j) (Ξ y) =
          r • triangleVector (arcTriangle j) y :=
        h.triangleVector_roundMap hγ hγ' hε0 hεγ hy fun i => by
          obtain ⟨l, hl⟩ := p.surjective (arcTriangle j i)
          rw [← hl]
          have h3' : l ≠ 3 := fun e => (hj i).1 (e ▸ hl.symm)
          have h4' : l ≠ 4 := fun e => (hj i).2 (e ▸ hl.symm)
          exact h.anti (by omega)
      have hm' : meridian (arcTriangle j) y = meridian (arcTriangle j) (Ξ y) := by
        rw [meridian, meridian, e, Complex.real_smul, Complex.arg_real_mul _ hr]
      rw [norm_smul, hc, Real.norm_of_nonneg hc0.le] at hn
      rw [hm', coe_meridian hne, Complex.real_smul, ← hn, Complex.ofReal_mul]
      field_simp [Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne)]
    refine ⟨⟨fun hyr => ?_, ?_⟩, hto⟩
    · obtain ⟨s, hs, e⟩ := hto hyr
      exact ⟨_, ⟨hs, by rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hε0.le]⟩, e.symm⟩
    · rintro ⟨⟨s, w⟩, ⟨hs, hw⟩, e⟩
      rcases arcTube_cases hγ' hεγ j hs (le_of_eq hw) with hc | ⟨hc, -, hlead⟩
      · rw [e] at hc
        linarith
      rw [e] at hlead hc
      have hd : level * drop y = corner * height y :=
        (drop_eq_iff hγ hγ' hε0 hεγ hy).2 (by rw [← hΞ, hc, show ‖w‖ = ε from hw]; ring)
      have hdy := hrimdrop hy hd
      refine ⟨hd, (lead_iff h hdy j).2 ((lead_iff hz ?_ j).1 fun u hu i => hlead i u hu)⟩
      obtain ⟨hT0, hh, hm0, -⟩ := h.exterior_bounds hy
      have hpos : 0 < faceThird (Ξ y) := by
        rw [hm]
        have hτ := (tubeShare_bounds hε0 hεγ hT hT1).2
        refine mul_pos (mul_pos (by norm_num) (div_pos hdy hT0)) ?_
        rw [sub_pos, div_lt_one (by linarith [h.half_le_rimLength hh])]
        linarith [h.half_le_rimLength hh]
      exact ((div_pos_iff_of_pos_right (hγ.trans_le hT)).1 hpos)
  refine ⟨Ξ, fun f => δ⁻¹ • nodeVector fun m =>
      Ξ ((0 : Fin 5).insertNth 0 f) ((0 : Fin 5).succAbove m),
    continuousOn_roundMap hγ hγ' hε0 hεγ, hbij.injOn, hbij.image_eq.trans hset,
    fun k y hy => ?_, fun k y hy => ?_, fun j y hy => (hrim j y hy).1,
    fun j y hy => (hrim j y hy.1).2 hy.2⟩
  · have hz : Ξ y ∈ roundExterior (6 * δ) ε := hbij.mapsTo hy
    rw [blockFaceSet, mem_ofPred, ← roundMap_eq_zero_iff hγ hγ' hε0 hεγ hy,
      height_eq_level_iff hγ hγ' hε0 hεγ hy, ← hΞ]
    constructor
    · rintro ⟨hk, hT⟩
      obtain ⟨x, hx, hxs⟩ := exists_nodePoint_nodeScale hz.1 hk
      exact ⟨x, show nodeScale x = δ by linarith, hx⟩
    · rintro ⟨x, hx, e⟩
      have hs : ∀ u, 0 ≤ nodePoint (fingerFace true k) x u := fun u => e ▸ hz.1.1 u
      rw [← e]
      exact ⟨nodePoint_self _ _, by rw [nodeGauge_nodePoint _ hs, mem_ofPred.1 hx]⟩
  · obtain ⟨hy, hk, -⟩ := hy
    set c := fingerFace true k with hc
    let σ : Equiv.Perm (Fin 5) := (finSuccEquiv' 0).trans (finSuccEquiv' c).symm
    have hσ : ∀ m, σ ((0 : Fin 5).succAbove m) = c.succAbove m := fun m => by
      rw [Equiv.trans_apply, finSuccEquiv'_succAbove, finSuccEquiv'_symm_some]
    have hσy : (0 : Fin 5).insertNth 0 (y ∘ c.succAbove) = y ∘ σ := funext fun u => by
      rcases Fin.eq_self_or_eq_succAbove 0 u with rfl | ⟨m, rfl⟩
      · simp [σ, finSuccEquiv'_at, hk]
      · rw [Fin.insertNth_apply_succAbove, Function.comp_apply, Function.comp_apply, hσ]
    obtain ⟨x, hx⟩ := exists_nodePoint_eq
      ((roundMap_eq_zero_iff hγ hγ' hε0 hεγ hy).2 hk) (hbij.mapsTo hy).1.2
    rw [smul_inv_smul₀ hδ0.ne', hσy, hΞ, roundMap_comp]
    simp only [Function.comp_apply, hσ]
    rw [← hx]
    congr 1
    simp only [nodePoint_succAbove]
    ext i
    fin_cases i <;> simp [nodeVector, nodeCoord] <;> ring

end Canon.CraneYetter

end
