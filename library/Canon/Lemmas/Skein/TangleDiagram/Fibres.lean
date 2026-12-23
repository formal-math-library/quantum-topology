/-
The fibres of a tangle in diagram position over the points of the surface.
-/
import Canon.Skein.TangleDiagram
import Canon.Lemmas.Skein.TanglePieceCount
import Canon.Lemmas.Skein.TangleEnds

/-!
# Fibres of a tangle in diagram position

Let the bands `c i` and `a j` stand in diagram position in the thickened surface `S × ℝ`
(`Skein.IsDiagramPosition`).  Over a point `z` of the surface the tangle is a union of vertical
segments, one for every point of the cores with the shadow `z`, and these segments are pairwise
disjoint.  So the double points of the diagram, defined through the set of points of the tangle
(`Skein.StatedTangle.doublePoints`), are the points of the surface that are the shadow of two
different points of the cores; there are finitely many of them, none on the boundary.  The
boundary points of the diagram are the shadows of the ends of the rectangles, and they are
pairwise different, so that a diagram with `m` arcs has `2 m` boundary points.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {X : Set S} {L : Type*}
  {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- The heights of the points of the band with index `κ` on its cross-section at the parameter
`t`: the vertical segment of the band over the point of its core with this parameter, when the
band stands vertically. -/
def coreFibre (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) (κ : Fin n ⊕ Fin m)
    (t : ℝ) : Set ℝ :=
  (fun s => (Sum.elim c a κ (t, s)).2) '' Icc (-1 : ℝ) 1

omit [TopologicalSpace S] [ChartedSpace H S] in
/-- The shadow of the core of the annulus `c i`. -/
@[simp] theorem coreShadow_inl (i : Fin n) (t : ℝ) :
    coreShadow c a (Sum.inl i) t = (c i (t, 0)).1 := rfl

omit [TopologicalSpace S] [ChartedSpace H S] in
/-- The shadow of the core of the rectangle `a j`. -/
@[simp] theorem coreShadow_inr (j : Fin m) (t : ℝ) :
    coreShadow c a (Sum.inr j) t = (a j (t, 0)).1 := rfl

/-- The parameters of the core of an annulus. -/
@[simp] theorem coreDomain_inl (i : Fin n) : coreDomain n m (Sum.inl i) = Ico 0 1 := rfl

/-- The parameters of the core of a rectangle. -/
@[simp] theorem coreDomain_inr (j : Fin m) : coreDomain n m (Sum.inr j) = Icc 0 1 := rfl

/-- The parameters of the cores lie in `[0, 1]`. -/
theorem coreDomain_subset (κ : Fin n ⊕ Fin m) : coreDomain n m κ ⊆ Icc 0 1 := by
  cases κ with
  | inl i => exact Ico_subset_Icc_self
  | inr j => exact subset_rfl

namespace IsDiagramPosition

/-- A point of the thickened surface lies on a tangle in diagram position exactly when it lies
on the vertical segment of a band over a point of its core. -/
theorem mem_bandSystemSet_iff (h : IsDiagramPosition I X c a) {z : S} {y : ℝ} :
    (z, y) ∈ bandSystemSet c a ↔
      ∃ κ, ∃ t ∈ coreDomain n m κ, coreShadow c a κ t = z ∧ y ∈ coreFibre c a κ t := by
  constructor
  · rintro (⟨i, s, t, ht, e⟩ | hp)
    · have hper : c i (Int.fract s, t) = c i (s, t) := by
        have := h.1.1.1.apply_add_int i (Int.fract s) t ⌊s⌋
        rw [Int.fract_add_floor] at this
        exact this.symm
      have ht' : t ∈ Icc (-1 : ℝ) 1 := abs_le.1 ht
      refine ⟨Sum.inl i, Int.fract s, ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, ?_,
        t, ht', ?_⟩
      · rw [coreShadow_inl, ← h.2.1 i _ t ht', hper, e]
      · simp only [Sum.elim_inl]
        rw [hper, e]
    · obtain ⟨j, p, hp, e⟩ := mem_iUnion.1 hp
      refine ⟨Sum.inr j, p.1, hp.1, ?_, p.2, hp.2, ?_⟩
      · rw [coreShadow_inr, ← h.2.2.1 j p hp, e]
      · simp only [Sum.elim_inr]
        rw [e]
  · rintro ⟨κ, t, ht, hz, s, hs, hy⟩
    cases κ with
    | inl i =>
      refine Or.inl ⟨i, t, s, abs_le.2 hs, Prod.ext ?_ hy⟩
      rw [h.2.1 i t s hs]
      exact hz
    | inr j =>
      have hp : (t, s) ∈ bandRect := ⟨ht, hs⟩
      refine Or.inr (mem_iUnion.2 ⟨j, (t, s), hp, Prod.ext ?_ hy⟩)
      rw [h.2.2.1 j (t, s) hp]
      exact hz

/-- The band with index `κ` is continuous along its cross-section at a parameter of its core. -/
theorem continuousOn_crossSection (h : IsDiagramPosition I X c a) (κ : Fin n ⊕ Fin m) {t : ℝ}
    (ht : t ∈ coreDomain n m κ) :
    ContinuousOn (fun s => (Sum.elim c a κ (t, s)).2) (Icc (-1 : ℝ) 1) := by
  cases κ with
  | inl i =>
    have : Continuous fun s : ℝ => (c i (t, s)).2 :=
      continuous_snd.comp ((h.1.1.1.continuous i).comp (by fun_prop))
    exact this.continuousOn
  | inr j =>
    have h1 : ContinuousOn (fun s : ℝ => a j (t, s)) (Icc (-1 : ℝ) 1) :=
      (h.1.1.2.1 j).continuousOn.comp (by fun_prop) fun s hs => ⟨ht, hs⟩
    exact continuous_snd.comp_continuousOn h1

/-- The vertical segment of a band over a point of its core is an interval. -/
theorem ordConnected_coreFibre (h : IsDiagramPosition I X c a) (κ : Fin n ⊕ Fin m) {t : ℝ}
    (ht : t ∈ coreDomain n m κ) : (coreFibre c a κ t).OrdConnected :=
  (isPreconnected_Icc.image _ (h.continuousOn_crossSection κ ht)).ordConnected

/-- The vertical segment of a band over a point of its core is closed. -/
theorem isClosed_coreFibre (h : IsDiagramPosition I X c a) (κ : Fin n ⊕ Fin m) {t : ℝ}
    (ht : t ∈ coreDomain n m κ) : IsClosed (coreFibre c a κ t) :=
  (isCompact_Icc.image_of_continuousOn (h.continuousOn_crossSection κ ht)).isClosed

omit [TopologicalSpace S] [ChartedSpace H S] in
/-- The vertical segment of a band over a point of its core contains the height of the core. -/
theorem core_mem_coreFibre (κ : Fin n ⊕ Fin m) (t : ℝ) :
    (Sum.elim c a κ (t, 0)).2 ∈ coreFibre c a κ t :=
  ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩

/-- The vertical segments of a tangle in diagram position over two different points of the cores
with the same shadow are disjoint. -/
theorem disjoint_coreFibre (h : IsDiagramPosition I X c a) {κ κ' : Fin n ⊕ Fin m} {t t' : ℝ}
    (ht : t ∈ coreDomain n m κ) (ht' : t' ∈ coreDomain n m κ') (hne : (κ, t) ≠ (κ', t'))
    (heq : coreShadow c a κ t = coreShadow c a κ' t') :
    Disjoint (coreFibre c a κ t) (coreFibre c a κ' t') := by
  rw [Set.disjoint_left]
  rintro y ⟨s, hs, hy⟩ ⟨s', hs', hy'⟩
  apply hne
  cases κ with
  | inl i =>
    cases κ' with
    | inl i' =>
      have e : c i (t, s) = c i' (t', s') := by
        refine Prod.ext ?_ (hy.trans hy'.symm)
        rw [h.2.1 i t s hs, h.2.1 i' t' s' hs']
        exact heq
      obtain ⟨rfl, -, k, hk⟩ := h.1.1.1.2.2.2.1 i i' t s t' s' (abs_le.2 hs) (abs_le.2 hs') e
      have hk0 : k = 0 := by
        have h1 : (k : ℝ) < 1 := by linarith [ht.1, ht'.2]
        have h2 : (-1 : ℝ) < k := by linarith [ht.2, ht'.1]
        have h3 : k < 1 := by exact_mod_cast h1
        have h4 : -1 < k := by exact_mod_cast h2
        omega
      rw [hk0] at hk
      simp only [Int.cast_zero, add_zero] at hk
      rw [hk]
    | inr j' =>
      exfalso
      have e : c i (t, s) = a j' (t', s') := by
        refine Prod.ext ?_ (hy.trans hy'.symm)
        rw [h.2.1 i t s hs, h.2.2.1 j' (t', s') ⟨ht', hs'⟩]
        exact heq
      exact Set.disjoint_left.1 h.1.1.2.2.2.2.2 ⟨i, t, s, abs_le.2 hs, rfl⟩
        (mem_iUnion.2 ⟨j', (t', s'), ⟨ht', hs'⟩, e.symm⟩)
  | inr j =>
    cases κ' with
    | inl i' =>
      exfalso
      have e : a j (t, s) = c i' (t', s') := by
        refine Prod.ext ?_ (hy.trans hy'.symm)
        rw [h.2.1 i' t' s' hs', h.2.2.1 j (t, s) ⟨ht, hs⟩]
        exact heq
      exact Set.disjoint_left.1 h.1.1.2.2.2.2.2 ⟨i', t', s', abs_le.2 hs', rfl⟩
        (mem_iUnion.2 ⟨j, (t, s), ⟨ht, hs⟩, e⟩)
    | inr j' =>
      have e : a j (t, s) = a j' (t', s') := by
        refine Prod.ext ?_ (hy.trans hy'.symm)
        rw [h.2.2.1 j (t, s) ⟨ht, hs⟩, h.2.2.1 j' (t', s') ⟨ht', hs'⟩]
        exact heq
      obtain ⟨rfl, hp⟩ := h.1.1.2.2.2.1 j j' (t, s) ⟨ht, hs⟩ (t', s') ⟨ht', hs'⟩ e
      have ht : t = t' := (Prod.ext_iff.1 hp).1
      rw [ht]

end IsDiagramPosition

/-- The double points of the shadows of the cores of the bands `c i` and `a j`: the points of
the surface that are the shadow of two different points of the cores. -/
def coreDoublePoints (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) : Set S :=
  {z | ∃ κ κ', ∃ t ∈ coreDomain n m κ, ∃ t' ∈ coreDomain n m κ',
    (κ, t) ≠ (κ', t') ∧ coreShadow c a κ t = z ∧ coreShadow c a κ' t' = z}

namespace IsDiagramPosition

/-- The shadows of the cores of a tangle in diagram position have finitely many double
points. -/
theorem finite_coreDoublePoints (h : IsDiagramPosition I X c a) :
    (coreDoublePoints c a).Finite :=
  h.2.2.2.2.1

/-- Between the heights of the cores of two different points of the cores of a tangle in
diagram position with the same shadow `z` there is a height at which the point over `z` is not
on the tangle. -/
theorem exists_not_mem_between (h : IsDiagramPosition I X c a) {κ κ' : Fin n ⊕ Fin m}
    {t t' : ℝ} (ht : t ∈ coreDomain n m κ) (ht' : t' ∈ coreDomain n m κ')
    (hne : (κ, t) ≠ (κ', t')) (heq : coreShadow c a κ t = coreShadow c a κ' t')
    (hlt : (Sum.elim c a κ (t, 0)).2 < (Sum.elim c a κ' (t', 0)).2) :
    ∃ y, (Sum.elim c a κ (t, 0)).2 < y ∧ y < (Sum.elim c a κ' (t', 0)).2 ∧
      (coreShadow c a κ t, y) ∉ bandSystemSet c a := by
  set y₁ := (Sum.elim c a κ (t, 0)).2
  set y₂ := (Sum.elim c a κ' (t', 0)).2
  have hy₁ : y₁ ∈ coreFibre c a κ t := core_mem_coreFibre κ t
  have hy₂ : y₂ ∈ coreFibre c a κ' t' := core_mem_coreFibre κ' t'
  have hdisj := h.disjoint_coreFibre ht ht' hne heq
  have hthird := (h.2.2.2.2.2 κ κ' t ht t' ht' hne heq).2.2
  by_contra hcon
  push Not at hcon
  have hsub : Icc y₁ y₂ ⊆ coreFibre c a κ t ∪ coreFibre c a κ' t' := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with e | hlt1
    · exact Or.inl (e ▸ hy₁)
    rcases eq_or_lt_of_le hy.2 with e | hlt2
    · exact Or.inr (e ▸ hy₂)
    obtain ⟨κ'', t'', ht'', hz'', hy''⟩ := h.mem_bandSystemSet_iff.1 (hcon y hlt1 hlt2)
    rcases hthird κ'' t'' ht'' hz'' with e | e
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
      exact Or.inl hy''
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
      exact Or.inr hy''
  obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1 isPreconnected_Icc _ _
    (h.isClosed_coreFibre κ ht) (h.isClosed_coreFibre κ' ht') hsub
    ⟨y₁, ⟨le_rfl, hlt.le⟩, hy₁⟩ ⟨y₂, ⟨hlt.le, le_rfl⟩, hy₂⟩
  exact Set.disjoint_left.1 hdisj hy hy'

/-- **Double points of a tangle in diagram position.**  The points of the surface over which
two strands of the tangle pass, one above the other, are the double points of the shadows of the
cores. -/
theorem doublePoints_eq (h : IsDiagramPosition I X c a) {T : StatedTangle I X L}
    (hT : T.1.1 = bandSystemSet c a) : T.doublePoints = coreDoublePoints c a := by
  ext z
  constructor
  · rintro ⟨y₁, y, y₂, h1, h2, m1, nm, m2⟩
    rw [hT] at m1 nm m2
    obtain ⟨κ, t, ht, hz, hy1⟩ := h.mem_bandSystemSet_iff.1 m1
    obtain ⟨κ', t', ht', hz', hy2⟩ := h.mem_bandSystemSet_iff.1 m2
    refine ⟨κ, κ', t, ht, t', ht', fun e => nm ?_, hz, hz'⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    exact h.mem_bandSystemSet_iff.2 ⟨κ, t, ht, hz,
      (h.ordConnected_coreFibre κ ht).out hy1 hy2 ⟨h1.le, h2.le⟩⟩
  · rintro ⟨κ, κ', t, ht, t', ht', hne, hz, hz'⟩
    have heq : coreShadow c a κ t = coreShadow c a κ' t' := hz.trans hz'.symm
    have hm : (z, (Sum.elim c a κ (t, 0)).2) ∈ T.1.1 := by
      rw [hT]
      exact h.mem_bandSystemSet_iff.2 ⟨κ, t, ht, hz, core_mem_coreFibre κ t⟩
    have hm' : (z, (Sum.elim c a κ' (t', 0)).2) ∈ T.1.1 := by
      rw [hT]
      exact h.mem_bandSystemSet_iff.2 ⟨κ', t', ht', hz', core_mem_coreFibre κ' t'⟩
    have hney : (Sum.elim c a κ (t, 0)).2 ≠ (Sum.elim c a κ' (t', 0)).2 := fun e =>
      Set.disjoint_left.1 (h.disjoint_coreFibre ht ht' hne heq) (core_mem_coreFibre κ t)
        (e ▸ core_mem_coreFibre κ' t')
    rcases lt_or_gt_of_ne hney with hlt | hlt
    · obtain ⟨y, h1, h2, hy⟩ := h.exists_not_mem_between ht ht' hne heq hlt
      rw [hz, ← hT] at hy
      exact ⟨_, y, _, h1, h2, hm, hy, hm'⟩
    · obtain ⟨y, h1, h2, hy⟩ := h.exists_not_mem_between ht' ht (Ne.symm hne) heq.symm hlt
      rw [hz', ← hT] at hy
      exact ⟨_, y, _, h1, h2, hm', hy, hm⟩

/-- A double point of the shadows of the cores of a tangle in diagram position is not on the
boundary of the surface. -/
theorem notMem_boundary_of_mem_coreDoublePoints (h : IsDiagramPosition I X c a) {z : S}
    (hz : z ∈ coreDoublePoints c a) : z ∉ I.boundary S := by
  obtain ⟨κ, κ', t, ht, t', ht', hne, hz, hz'⟩ := hz
  rw [← hz]
  exact (h.2.2.2.2.2 κ κ' t ht t' ht' hne (hz.trans hz'.symm)).1

/-- The shadows of two different ends of a tangle in diagram position are different points of
the surface. -/
theorem injective_endShadow (h : IsDiagramPosition I X c a) :
    Function.Injective fun e : Fin m × Bool => (a e.1 (endParam e.2, 0)).1 := by
  intro e e' hee
  by_contra hne
  have hmem : ∀ b : Bool, endParam b ∈ Icc (0 : ℝ) 1 := by
    intro b
    cases b
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hne' : ((Sum.inr e.1 : Fin n ⊕ Fin m), endParam e.2) ≠ (Sum.inr e'.1, endParam e'.2) := by
    intro h'
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
    exact hne (Prod.ext (Sum.inr_injective h1) (endParam_injective h2))
  have hb := (h.2.2.2.2.2 (Sum.inr e.1) (Sum.inr e'.1) (endParam e.2) (hmem e.2)
    (endParam e'.2) (hmem e'.2) hne' hee).1
  apply hb
  have h1 := (h.1.1.2.2.2.2.1 e.1 (endParam e.2, 0)
    (endParam_mem_bandRect e.2 ⟨by norm_num, by norm_num⟩)).2
    (by simpa using endParam_mem e.2)
  rw [ModelWithCorners.boundary_of_boundaryless_right] at h1
  exact h1.1

end IsDiagramPosition

/-- The boundary points of the projection of a boundary tangle are the shadows of the ends of its
rectangles. -/
theorem IsTangleParam.fst_image_inter_boundary (h : IsTangleParam I X c a) :
    Prod.fst '' bandSystemSet c a ∩ I.boundary S =
      range fun e : Fin m × Bool => (a e.1 (endParam e.2, 0)).1 := by
  ext z
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hb⟩
    have hpb : p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
      rw [ModelWithCorners.boundary_of_boundaryless_right]
      exact ⟨hb, mem_univ _⟩
    obtain ⟨j, t, ht, s, hs, rfl⟩ := h.exists_end_of_mem_boundary hp hpb
    rcases ht with rfl | ht
    · exact ⟨(j, false), ((h.2.1 j 0 (Or.inl rfl) s hs).2).symm⟩
    · rw [mem_singleton_iff] at ht
      subst ht
      exact ⟨(j, true), ((h.2.1 j 1 (Or.inr rfl) s hs).2).symm⟩
  · rintro ⟨e, rfl⟩
    have hrect : (endParam e.2, (0 : ℝ)) ∈ bandRect :=
      endParam_mem_bandRect e.2 ⟨by norm_num, by norm_num⟩
    refine ⟨⟨_, Or.inr (mem_iUnion.2 ⟨e.1, _, hrect, rfl⟩), rfl⟩, ?_⟩
    have h1 := (h.1.2.2.2.2.1 e.1 (endParam e.2, 0) hrect).2
      (by simpa using endParam_mem e.2)
    rw [ModelWithCorners.boundary_of_boundaryless_right] at h1
    exact h1.1

/-- A tangle in diagram position with `m` arcs has `2 m` boundary points. -/
theorem IsDiagramPosition.ncard_boundaryPoints (h : IsDiagramPosition I X c a) :
    (Prod.fst '' bandSystemSet c a ∩ I.boundary S).ncard = 2 * m := by
  rw [h.1.fst_image_inter_boundary, ← image_univ, ncard_image_of_injective _ h.injective_endShadow,
    ncard_univ, Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool,
    mul_comm]

variable {T : StatedTangle I X L}

/-- A tangle in diagram position has finitely many double points. -/
theorem StatedTangle.IsInDiagramPosition.finite_doublePoints (hT : T.IsInDiagramPosition) :
    T.doublePoints.Finite := by
  obtain ⟨n, m, c, a, σ, h, e⟩ := hT
  rw [h.doublePoints_eq (congrArg Prod.fst e)]
  exact h.finite_coreDoublePoints

/-- No double point of a tangle in diagram position lies on the boundary of the surface. -/
theorem StatedTangle.IsInDiagramPosition.notMem_boundary_of_mem_doublePoints
    (hT : T.IsInDiagramPosition) {z : S} (hz : z ∈ T.doublePoints) : z ∉ I.boundary S := by
  obtain ⟨n, m, c, a, σ, h, e⟩ := hT
  rw [h.doublePoints_eq (congrArg Prod.fst e)] at hz
  exact h.notMem_boundary_of_mem_coreDoublePoints hz

end Skein
