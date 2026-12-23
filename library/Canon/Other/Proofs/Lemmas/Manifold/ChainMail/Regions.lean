import Canon.Other.Proofs.Lemmas.Manifold.ClosedSimplex
import Canon.Other.Proofs.Lemmas.Manifold.OrderedComplex
import Canon.Other.Proofs.Manifold.Triangulation.Oriented

/-!
# The regions of a triangulated three-manifold behind its chain mail

In the barycentric coordinates of a point, listed as `a₁ ≥ a₂ ≥ a₃ ≥ a₄`, the height is
`a₁ + a₂ - 2a₃`: it is `0` on the dual graph and largest on the edges. The sublevel set of height
`2/3` is the dual handlebody, around which lie the cells of the edges and of the vertices; inside
it lie the cells of the tetrahedra. Two families of rings lie on level surfaces of the height: one
round the middle of each edge at height `1/2`, and one in each triangle at height `3/5`, a meridian
of the tube of the dual edge.

## Main definitions

* `Canon.ChainMail.lowSet`, `highSet`, `levelSet`: the sets cut out by the height;
* `Canon.ChainMail.vertexCell`, `tetCell`: the balls at the vertices and at the centres;
* `Canon.ChainMail.edgeRing`, `triangleRing`: the rings;
* `Canon.ChainMail.band`, `handle`: the band round each ring in its surface, and the handle beyond
  it.

## Main results

* `Canon.ChainMail.highSet_eq_union`: above height `1/2` lie the cells of the vertices and the
  handles of the edges;
* `Canon.ChainMail.lowSet_eq_union`: below a height under `1` lie the parts deep inside the
  tetrahedra and the parts beside the triangles.
-/

open Set

noncomputable section

namespace Canon.ChainMail

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]

/-- The realisation of the complex. -/
abbrev Space (T : OrientedSingularManifold V) : Type u :=
  ↥(geometricRealization T.toAbstractSimplicialComplex)

variable (T : OrientedSingularManifold V)

/-- The height is at most `c`: for every two vertices a third one makes up for their coordinates
up to `c`. -/
def lowSet (c : ℝ) : Set (Space T) :=
  {x | ∀ v w, v ≠ w → ∃ u, u ≠ v ∧ u ≠ w ∧ x.1 v + x.1 w ≤ c + 2 * x.1 u}

/-- The height is at least `c`: two vertices outweigh all others by `c`. -/
def highSet (c : ℝ) : Set (Space T) :=
  {x | ∃ v w, v ≠ w ∧ ∀ u, u ≠ v → u ≠ w → c + 2 * x.1 u ≤ x.1 v + x.1 w}

/-- The surface of height `c`. -/
def levelSet (c : ℝ) : Set (Space T) := lowSet T c ∩ highSet T c

/-- The cell of a vertex: at height at least `1/2`, its coordinate leads all others by `1/4`. -/
def vertexCell (v : V) : Set (Space T) :=
  highSet T (1 / 2) ∩ {x | ∀ w, w ≠ v → x.1 w + 1 / 4 ≤ x.1 v}

/-- The cell of a tetrahedron: at height at most `2/5`, each of its four coordinates is at least
`3/32`. It lies below the cells of the vertices. -/
def tetCell (t : T.Simplex 3) : Set (Space T) :=
  lowSet T (2 / 5) ∩ {x | ∀ i, 3 / 32 ≤ x.1 (t i)}

/-- The ring round the middle of an edge: its two coordinates are equal and the largest of the
others is `1/4` less. -/
def edgeRing (e : T.Simplex 1) : Set (Space T) :=
  {x | x.1 (e 0) = x.1 (e 1) ∧ (∀ u, u ≠ e 0 → u ≠ e 1 → x.1 u + 1 / 4 ≤ x.1 (e 0)) ∧
    ∃ u, u ≠ e 0 ∧ u ≠ e 1 ∧ x.1 u + 1 / 4 = x.1 (e 0)}

/-- The ring in a triangle: the points of the triangle whose least coordinate there is `2/15`. -/
def triangleRing (s : T.Simplex 2) : Set (Space T) :=
  {x | (∀ u, u ∉ s.vertices → x.1 u = 0) ∧ (∀ i, 2 / 15 ≤ x.1 (s i)) ∧ ∃ i, x.1 (s i) = 2 / 15}

/-- The height on which the ring of an edge or of a triangle lies. -/
def ringHeight : T.Simplex 1 ⊕ T.Simplex 2 → ℝ := Sum.elim (fun _ => 1 / 2) fun _ => 3 / 5

/-- The rings. -/
def ring : T.Simplex 1 ⊕ T.Simplex 2 → Set (Space T) := Sum.elim (edgeRing T) (triangleRing T)

/-- The points that lie beside an edge: its two coordinates are the largest two and differ by at
most `1/4`. -/
def edgeSide (e : T.Simplex 1) : Set (Space T) :=
  {x | |x.1 (e 0) - x.1 (e 1)| ≤ 1 / 4 ∧ ∀ u, u ≠ e 0 → u ≠ e 1 → ∀ i, x.1 u ≤ x.1 (e i)}

/-- The points within `δ` beside a triangle: the coordinate outside it is the least and at most
`δ`. -/
def triangleSide (δ : ℝ) (s : T.Simplex 2) : Set (Space T) :=
  {x | ∀ u, u ∉ s.vertices → x.1 u ≤ δ ∧ ∀ i, x.1 u ≤ x.1 (s i)}

/-- The band round a ring in the surface of its height. -/
def band : T.Simplex 1 ⊕ T.Simplex 2 → Set (Space T) :=
  Sum.elim (fun e => levelSet T (1 / 2) ∩ edgeSide T e)
    fun s => levelSet T (3 / 5) ∩ triangleSide T (1 / 16) s

/-- The handle of an edge, above height `1/2`, and of a triangle, below height `3/5`. -/
def handle : T.Simplex 1 ⊕ T.Simplex 2 → Set (Space T) :=
  Sum.elim (fun e => highSet T (1 / 2) ∩ edgeSide T e)
    fun s => lowSet T (3 / 5) ∩ triangleSide T (1 / 16) s

variable {T}

theorem continuous_coord (v : V) : Continuous fun x : Space T => x.1 v :=
  (continuous_apply v).comp continuous_subtype_val

theorem coord_nonneg (x : Space T) (v : V) : 0 ≤ x.1 v := by
  obtain ⟨s, -, hx⟩ := mem_iUnion₂.1 x.2
  exact hx.1.1 v

theorem sum_coord (x : Space T) : ∑ v, x.1 v = 1 := by
  obtain ⟨s, -, hx⟩ := mem_iUnion₂.1 x.2
  exact hx.1.2

instance : CompactSpace (Space T) :=
  isCompact_iff_compactSpace.1 ((toFinite _).isCompact_biUnion fun s _ =>
    (isCompact_stdSimplex ℝ V).of_isClosed_subset (isClosed_closedSimplex s) fun _ h => h.1)

theorem coord_add_le {v w : V} (h : v ≠ w) (x : Space T) : x.1 v + x.1 w ≤ 1 := by
  rw [← sum_coord x, ← Finset.sum_pair (f := x.1) h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun u _ _ => coord_nonneg x u

theorem coord_add_add_le {u v w : V} (h : v ≠ w) (hv : u ≠ v) (hw : u ≠ w) (x : Space T) :
    x.1 v + x.1 w + x.1 u ≤ 1 := by
  have : ∑ y ∈ {u, v, w}, x.1 y ≤ 1 := sum_coord x ▸
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => coord_nonneg x y
  rw [Finset.sum_insert (by simp [hv, hw]), Finset.sum_pair h] at this
  linarith

theorem isClosed_lowSet (c : ℝ) : IsClosed (lowSet T c) := by
  have : lowSet T c = ⋂ (v) (w) (_ : v ≠ w), ⋃ u ∈ {u | u ≠ v ∧ u ≠ w},
      {x : Space T | x.1 v + x.1 w ≤ c + 2 * x.1 u} := by
    ext x; simp [lowSet, and_assoc]
  rw [this]
  exact isClosed_iInter fun v => isClosed_iInter fun w => isClosed_iInter fun _ =>
    (toFinite _).isClosed_biUnion fun u _ => isClosed_le
      ((continuous_coord v).add (continuous_coord w))
      (continuous_const.add ((continuous_coord u).const_mul 2))

theorem isClosed_highSet (c : ℝ) : IsClosed (highSet T c) := by
  have : highSet T c = ⋃ p ∈ {p : V × V | p.1 ≠ p.2}, ⋂ (u) (_ : u ≠ p.1) (_ : u ≠ p.2),
      {x : Space T | c + 2 * x.1 u ≤ x.1 p.1 + x.1 p.2} := by
    ext x; simp [highSet]
  rw [this]
  exact (toFinite _).isClosed_biUnion fun p _ => isClosed_iInter fun u => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_le (continuous_const.add ((continuous_coord u).const_mul 2))
      ((continuous_coord p.1).add (continuous_coord p.2))

theorem isClosed_vertexCell (v : V) : IsClosed (vertexCell T v) := by
  refine (isClosed_highSet _).inter ?_
  simp only [ofPred_forall]
  exact isClosed_iInter fun w => isClosed_iInter fun _ =>
    isClosed_le ((continuous_coord w).add continuous_const) (continuous_coord v)

theorem isClosed_tetCell (t : T.Simplex 3) : IsClosed (tetCell T t) := by
  refine (isClosed_lowSet _).inter ?_
  simp only [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_coord _)

theorem lowSet_mono {c d : ℝ} (h : c ≤ d) : lowSet T c ⊆ lowSet T d := fun x hx v w hvw => by
  obtain ⟨u, hu₁, hu₂, hle⟩ := hx v w hvw
  exact ⟨u, hu₁, hu₂, hle.trans (by linarith)⟩

/-- Outside the sublevel set the height is at least the level. -/
theorem lowSet_union_highSet (c : ℝ) : lowSet T c ∪ highSet T c = univ := by
  refine eq_univ_of_forall fun x => ?_
  by_cases h : x ∈ lowSet T c
  · exact Or.inl h
  · simp only [lowSet, mem_ofPred_eq, not_forall, not_exists, not_and, not_le] at h
    obtain ⟨v, w, hvw, h⟩ := h
    exact Or.inr ⟨v, w, hvw, fun u hu₁ hu₂ => (h u hu₁ hu₂).le⟩

/-- The cells of two vertices are disjoint. -/
theorem disjoint_vertexCell {v w : V} (h : v ≠ w) :
    Disjoint (vertexCell T v) (vertexCell T w) :=
  disjoint_left.2 fun x hv hw => by
    have := hv.2 w h.symm
    have := hw.2 v h
    linarith

/-- A simplex has a vertex outside any set with fewer vertices. -/
theorem exists_notMem {n : ℕ} (t : T.Simplex n) {B : Finset V} (hB : B.card ≤ n) :
    ∃ i, t i ∉ B := by
  by_contra h
  push Not at h
  have := Finset.card_le_card (s := t.vertices) (t := B) fun y hy => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    exact h i
  rw [OrderedSimplicialComplex.Simplex.card_vertices] at this
  omega

/-- Where the four coordinates of a tetrahedron are at least `1/6` the height is at most `1/3`. -/
theorem mem_lowSet_of_le (t : T.Simplex 3) {x : Space T} (hx : ∀ i, 1 / 6 ≤ x.1 (t i)) :
    x ∈ lowSet T (1 / 3) := by
  intro v w hvw
  obtain ⟨i, hi⟩ := exists_notMem t (B := {v, w}) (Finset.card_le_two.trans (by norm_num))
  obtain ⟨k, hk⟩ := exists_notMem t (B := {v, w, t i}) Finset.card_le_three
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi hk
  refine ⟨t i, hi.1, hi.2, ?_⟩
  have : ∑ y ∈ {t k, t i, v, w}, x.1 y ≤ 1 := sum_coord x ▸
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ => coord_nonneg x u
  rw [Finset.sum_insert (by simp [hk.1, hk.2.1, hk.2.2]), Finset.sum_insert (by simp [hi.1, hi.2]),
    Finset.sum_pair hvw] at this
  linarith [hx i, hx k]

/-- The ring of an edge lies on the surface of height `1/2`. -/
theorem edgeRing_subset_levelSet (e : T.Simplex 1) : edgeRing T e ⊆ levelSet T (1 / 2) := by
  rintro x ⟨he, hle, u, hu₀, hu₁, hu⟩
  have hne : e 0 ≠ e 1 := fun h => zero_ne_one (e.injective h)
  refine ⟨fun v w hvw => ?_, e 0, e 1, hne, fun y hy₀ hy₁ => ?_⟩
  · have key : ∀ y, x.1 y ≤ x.1 (e 0) := fun y => by
      rcases eq_or_ne y (e 0) with rfl | h₀
      · exact le_rfl
      rcases eq_or_ne y (e 1) with rfl | h₁
      · exact he.ge
      linarith [hle y h₀ h₁]
    by_cases hv : u = v
    · subst hv
      rcases eq_or_ne (e 0) w with h | h
      · exact ⟨e 1, hu₁.symm, fun h' => hne (h.trans h'.symm),
          by linarith [key w]⟩
      · exact ⟨e 0, hu₀.symm, h, by linarith [key w]⟩
    by_cases hw : u = w
    · subst hw
      rcases eq_or_ne (e 0) v with h | h
      · exact ⟨e 1, fun h' => hne (h.trans h'.symm), hu₁.symm,
          by linarith [key v]⟩
      · exact ⟨e 0, h, hu₀.symm, by linarith [key v]⟩
    exact ⟨u, hv, hw, by linarith [key v, key w]⟩
  · linarith [hle y hy₀ hy₁]

/-- The ring of a triangle lies on the surface of height `3/5`. -/
theorem triangleRing_subset_levelSet (s : T.Simplex 2) :
    triangleRing T s ⊆ levelSet T (3 / 5) := by
  rintro x ⟨h0, hle, i, hi⟩
  have third : ∀ v w : V, ∃ j, s j ≠ v ∧ s j ≠ w := fun v w => by
    obtain ⟨j, hj⟩ := exists_notMem s (B := {v, w}) Finset.card_le_two
    exact ⟨j, by simpa using hj⟩
  refine ⟨fun v w hvw => ?_, ?_⟩
  · obtain ⟨j, hv, hw⟩ := third v w
    refine ⟨s j, hv, hw, ?_⟩
    have := coord_add_add_le hvw hv hw x
    linarith [hle j]
  · obtain ⟨a, b, hab, hia, hib, hj⟩ : ∃ a b : Fin 3, a ≠ b ∧ i ≠ a ∧ i ≠ b ∧
        ∀ j : Fin 3, j = a ∨ j = b ∨ j = i := by
      clear hi; revert i; decide
    refine ⟨s a, s b, fun h => hab (s.injective h), fun u hua hub => ?_⟩
    have h3 : ∀ f : Fin 3 → ℝ, ∑ j, f j = f a + (f b + f i) := fun f => by
      have h : ({a, b, i} : Finset (Fin 3)) = Finset.univ :=
        Finset.eq_univ_of_forall fun j => by simpa using hj j
      rw [← h, Finset.sum_insert (by simp [hab, hia.symm]), Finset.sum_pair hib.symm]
    have hsum : x.1 (s a) + (x.1 (s b) + x.1 (s i)) = 1 := by
      rw [← sum_coord x, ← h3 fun j => x.1 (s j),
        ← Finset.sum_subset (Finset.subset_univ s.vertices) fun v _ hv => h0 v hv]
      exact (Finset.sum_image fun i _ j _ e => s.injective e).symm
    by_cases hu : u ∈ s.vertices
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
      rcases hj j with rfl | rfl | rfl
      · exact absurd rfl hua
      · exact absurd rfl hub
      · linarith
    · linarith [h0 u hu]

/-- A point has a vertex set on which its coordinates are positive and which is a simplex. -/
theorem exists_support (x : Space T) :
    ∃ s ∈ T.faces, ∀ u, u ∈ s ↔ 0 < x.1 u := by
  classical
  obtain ⟨s, hs, hx⟩ := mem_iUnion₂.1 x.2
  refine ⟨s.filter fun u => 0 < x.1 u, (T.isRelLowerSet_faces hs).2 (Finset.filter_subset _ _) ?_,
    fun u => ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2
      ⟨by by_contra hu; exact h.ne' (hx.2 u hu), h⟩⟩⟩
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
  have h0 : ∑ u, x.1 u = 0 := Finset.sum_eq_zero fun u _ => le_antisymm (by
    by_cases hu : u ∈ s
    · exact not_lt.1 (h hu)
    · exact (hx.2 u hu).le) (coord_nonneg x u)
  rw [sum_coord] at h0
  exact one_ne_zero h0

/-- Above height `1/2` lie the cells of the vertices and the handles of the edges. -/
theorem highSet_eq_union :
    highSet T (1 / 2) = (⋃ v, vertexCell T v) ∪ ⋃ e, handle T (Sum.inl e) := by
  refine Subset.antisymm ?_ (union_subset (iUnion_subset fun v => inter_subset_left)
    (iUnion_subset fun e => inter_subset_left))
  intro x hx
  obtain ⟨v, w, hvw, h⟩ := hx
  have lead : ∀ a b, a ≠ b → (∀ u, u ≠ a → u ≠ b → 1 / 2 + 2 * x.1 u ≤ x.1 a + x.1 b) →
      x.1 b + 1 / 4 ≤ x.1 a → x ∈ vertexCell T a := fun a b hab hu hba =>
    ⟨⟨a, b, hab, hu⟩, fun u hua => by
      rcases eq_or_ne u b with rfl | hub
      · exact hba
      · linarith [hu u hua hub]⟩
  have h' : ∀ u, u ≠ w → u ≠ v → 1 / 2 + 2 * x.1 u ≤ x.1 w + x.1 v :=
    fun u h₁ h₂ => by linarith [h u h₂ h₁]
  rcases le_total (1 / 4) |x.1 v - x.1 w| with hb | hb
  · rcases le_abs.1 hb with hb | hb
    · exact Or.inl (mem_iUnion.2 ⟨v, lead v w hvw h (by linarith)⟩)
    · exact Or.inl (mem_iUnion.2 ⟨w, lead w v hvw.symm h' (by linarith)⟩)
  obtain ⟨hb₁, hb₂⟩ := abs_le.1 hb
  rcases (coord_nonneg x v).eq_or_lt with hv | hv
  · exact Or.inl (mem_iUnion.2 ⟨w, lead w v hvw.symm h' (by
      obtain ⟨s, hs, hu⟩ := exists_support x
      by_contra hc
      obtain ⟨u, hu₁⟩ := (T.isRelLowerSet_faces hs).1
      have := (hu u).1 hu₁
      have := sum_coord x
      have hall : ∀ y, y ≠ v → y ≠ w → x.1 y ≤ 0 := fun y h₁ h₂ => by linarith [h y h₁ h₂]
      have hz : ∑ y, x.1 y = x.1 v + x.1 w := by
        rw [← Finset.sum_pair hvw]
        exact (Finset.sum_subset (Finset.subset_univ _) fun y _ hy => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
          exact le_antisymm (hall y hy.1 hy.2) (coord_nonneg x y)).symm
      linarith)⟩)
  rcases (coord_nonneg x w).eq_or_lt with hw | hw
  · exact Or.inl (mem_iUnion.2 ⟨v, lead v w hvw h (by
      by_contra hc
      have hall : ∀ y, y ≠ v → y ≠ w → x.1 y ≤ 0 := fun y h₁ h₂ => by linarith [h y h₁ h₂]
      have hz : ∑ y, x.1 y = x.1 v + x.1 w := by
        rw [← Finset.sum_pair hvw]
        exact (Finset.sum_subset (Finset.subset_univ _) fun y _ hy => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
          exact le_antisymm (hall y hy.1 hy.2) (coord_nonneg x y)).symm
      linarith [sum_coord x])⟩)
  obtain ⟨s, hs, hu⟩ := exists_support x
  have hvs : ({v, w} : Finset V) ⊆ s := fun y hy => (hu y).2 (by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption)
  obtain ⟨e, he⟩ := T.toOrderedSimplicialComplex.exists_simplex (n := 1)
    ((T.isRelLowerSet_faces hs).2 hvs (Finset.insert_nonempty _ _)) (Finset.card_pair hvw)
  have hm : ∀ i, e i = v ∨ e i = w := fun i => by
    have : e i ∈ e.vertices := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    simpa [he] using this
  have hne : e 0 ≠ e 1 := fun hc => zero_ne_one (e.injective hc)
  refine Or.inr (mem_iUnion.2 ⟨e, ⟨v, w, hvw, h⟩, ?_, fun u h₀ h₁ i => ?_⟩)
  · rcases hm 0 with h0 | h0 <;> rcases hm 1 with h1 | h1 <;> rw [h0, h1] at hne ⊢
    all_goals first | exact absurd rfl hne | exact hb | exact abs_sub_comm (x.1 v) _ ▸ hb
  · have hu' : u ≠ v ∧ u ≠ w := by
      rcases hm 0 with h0 | h0 <;> rcases hm 1 with h1 | h1 <;> rw [h0, h1] at hne <;>
        rw [h0] at h₀ <;> rw [h1] at h₁
      all_goals first | exact absurd rfl hne | exact ⟨h₀, h₁⟩ | exact ⟨h₁, h₀⟩
    rcases hm i with hi | hi <;> rw [hi] <;> linarith [h u hu'.1 hu'.2]

/-- The cell of a tetrahedron lies below the cells of the vertices. -/
theorem disjoint_vertexCell_tetCell (v : V) (t : T.Simplex 3) :
    Disjoint (vertexCell T v) (tetCell T t) :=
  disjoint_left.2 fun x ⟨⟨a, b, hab, h⟩, _⟩ ⟨hl, _⟩ => by
    obtain ⟨u, hu₁, hu₂, hle⟩ := hl a b hab
    linarith [h u hu₁ hu₂]

/-- The cells of two tetrahedra are disjoint. -/
theorem disjoint_tetCell {t t' : T.Simplex 3} (h : t ≠ t') :
    Disjoint (tetCell T t) (tetCell T t') :=
  disjoint_left.2 fun x ⟨_, hx⟩ ⟨_, hx'⟩ => h <| by
    obtain ⟨s, hs, hu⟩ := exists_support x
    have hv : ∀ r : T.Simplex 3, (∀ i, 3 / 32 ≤ x.1 (r i)) → r.vertices = s := fun r hr =>
      Finset.eq_of_subset_of_card_le (fun u hur => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hur
        exact (hu _).2 ((by norm_num : (0 : ℝ) < 3 / 32).trans_le (hr i)))
        ((T.isSingularManifold.card_le s hs).trans r.card_vertices.ge)
    exact OrderedSimplicialComplex.Simplex.eq_of_vertices_eq ((hv t hx).trans (hv t' hx').symm)

/-- Below a height under `1` lie the points deep inside the tetrahedra and those beside the
triangles. -/
theorem lowSet_eq_union [Nontrivial V] {c δ : ℝ} (hc1 : c < 1) (hδ : 0 ≤ δ) :
    lowSet T c = (⋃ t : T.Simplex 3, lowSet T c ∩ {x | ∀ i, δ ≤ x.1 (t i)}) ∪
      ⋃ s, lowSet T c ∩ triangleSide T δ s := by
  refine Subset.antisymm ?_ (union_subset (iUnion_subset fun t => inter_subset_left)
    (iUnion_subset fun s => inter_subset_left))
  intro x hx
  obtain ⟨s, hs, hu⟩ := exists_support x
  have h4 := T.isSingularManifold.card_le s hs
  have hsum : ∑ u ∈ s, x.1 u = 1 := sum_coord x ▸ Finset.sum_subset (Finset.subset_univ _)
    fun u _ h => le_antisymm (not_lt.1 fun hc => h ((hu u).2 hc)) (coord_nonneg x u)
  have h3 : 3 ≤ s.card := by
    by_contra hc
    obtain ⟨a, ha⟩ := (T.isRelLowerSet_faces hs).1
    rcases (show s.card = 1 ∨ s.card = 2 by have := Finset.card_pos.2 ⟨a, ha⟩; omega) with h | h
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h
      obtain ⟨w, hwv⟩ := exists_ne v
      obtain ⟨u, h1, -, h3⟩ := hx v w hwv.symm
      have : x.1 u = 0 := le_antisymm (not_lt.1 fun hc =>
        h1 (Finset.mem_singleton.1 ((hu u).2 hc))) (coord_nonneg x u)
      rw [Finset.sum_singleton] at hsum
      linarith [coord_nonneg x w]
    · obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.1 h
      obtain ⟨u, h1, h2, h3⟩ := hx v w hvw
      have : x.1 u = 0 := le_antisymm (not_lt.1 fun hc => by
        simpa [h1, h2] using (hu u).2 hc) (coord_nonneg x u)
      rw [Finset.sum_pair hvw] at hsum
      linarith
  rcases (show s.card = 2 + 1 ∨ s.card = 3 + 1 by omega) with hc | hc
  · obtain ⟨t, ht⟩ := T.toOrderedSimplicialComplex.exists_simplex hs hc
    refine Or.inr (mem_iUnion.2 ⟨t, hx, fun u hut => ?_⟩)
    have : x.1 u = 0 := le_antisymm (not_lt.1 fun hc => hut (ht ▸ (hu u).2 hc)) (coord_nonneg x u)
    exact ⟨this ▸ hδ, fun i => this ▸ coord_nonneg x _⟩
  · obtain ⟨t, ht⟩ := T.toOrderedSimplicialComplex.exists_simplex hs hc
    by_cases hb : ∀ i, δ ≤ x.1 (t i)
    · exact Or.inl (mem_iUnion.2 ⟨t, hx, hb⟩)
    push Not at hb
    obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ (fun i => x.1 (t i))
      Finset.univ_nonempty
    refine Or.inr (mem_iUnion.2 ⟨t.face j, hx, fun u hut => ?_⟩)
    obtain ⟨i, hi⟩ := hb
    have hj' : ∀ l, x.1 (t j) ≤ x.1 (t l) := fun l => hj l (Finset.mem_univ _)
    rw [OrderedSimplicialComplex.Simplex.vertices_face, Finset.mem_erase, not_and, ht] at hut
    rcases eq_or_ne u (t j) with rfl | hne
    · exact ⟨((hj' i).trans hi.le), fun l => hj' _⟩
    · have : x.1 u = 0 :=
        le_antisymm (not_lt.1 fun hc => hut hne ((hu u).2 hc)) (coord_nonneg x u)
      exact ⟨this ▸ hδ, fun l => this ▸ coord_nonneg x _⟩

end Canon.ChainMail

end
