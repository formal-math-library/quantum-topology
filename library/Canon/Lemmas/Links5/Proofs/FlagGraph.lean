/-
Graphs made of edges of a surface of flags.
-/
import Canon.Lemmas.Links5.Proofs.FlagSphere
import Canon.Lemmas.NormalSurfaces.Knottedness.Bordered
import Canon.Models.Published5.PatternArcs

/-!
# Graphs in surfaces of flags

Some edges of a surface given by its flags form a graph in its space. The graph has valence two at
the inner points of its edges, and its valence at a vertex is the number of edges that begin there.

## Main definitions

* `Links5.edgeSet`: the union of the closed edges of some flags.
* `Links5.edgeArc`: the edge of a flag, run through from the vertex of the flag.

## Main results

* `Links5.hasValence_edgeArc`, `Links5.hasValence_vertex`: the valences of a graph.
-/

open Set Topology Published5

namespace Links5

section Valence

variable {S : Type*} [TopologicalSpace S]

/-- The arcs that leave a point may be numbered by any finite type. -/
theorem hasValence_card {ι : Type*} [Finite ι] {n : ℕ} (hn : Nat.card ι = n) {P U : Set S} {x : S}
    {γ : ι → unitInterval → S} (hγ : ∀ i, IsEmbedding (γ i) ∧ γ i 0 = x)
    (hd : ∀ i j, i ≠ j → range (γ i) ∩ range (γ j) = {x}) (hU : IsOpen U) (hx : x ∈ U)
    (hP : P ∩ U = (⋃ i, range (γ i)) ∩ U) : HasValence P x n := by
  subst hn
  let e := Finite.equivFin ι
  refine ⟨fun i => γ (e.symm i), U, fun i => hγ _, fun i j h => hd _ _ (e.symm.injective.ne h), hU,
    hx, ?_⟩
  rw [hP, e.symm.surjective.iUnion_comp fun i => range (γ i)]

end Valence

variable {Φ : Type*} {s : Fin 3 → Equiv.Perm Φ}

/-- The changes of the cells of a surface are involutions. -/
theorem changes_changes {r₀ r₁ r₂ : Equiv.Perm Φ}
    (h : NormalSurfaces.Knottedness.IsBorderedSurface r₀ r₁ r₂) (i : Fin 3) (x : Φ) :
    ![r₀, r₁, r₂] i (![r₀, r₁, r₂] i x) = x := by
  fin_cases i
  exacts [h.invol₀ x, h.invol₁ x, h.invol₂ x]

/-- The union of the closed edges of the flags in `G`. -/
def edgeSet (s : Fin 3 → Equiv.Perm Φ) (G : Set Φ) : Set (FlagSpace s) :=
  {p | ∃ x ∈ G, ∃ z, z.1 2 = 0 ∧ FlagSpace.point s x z = p}

/-- Finitely many edges have a compact union. -/
theorem isCompact_edgeSet [Finite Φ] (G : Set Φ) : IsCompact (edgeSet s G) := by
  have h : edgeSet s G = ⋃ x ∈ G, FlagSpace.point s x '' {z | z.1 2 = 0} := by
    ext p
    simp [edgeSet]
  rw [h]
  refine (Set.toFinite G).isCompact_biUnion fun x _ => ?_
  exact (isClosed_eq ((continuous_apply 2).comp continuous_subtype_val)
    continuous_const).isCompact.image (FlagSpace.continuous_point x)

/-- The edge of a flag, from the vertex of the flag at time `0` to the other one at time `2`. -/
noncomputable def edgeArc (s : Fin 3 → Equiv.Perm Φ) (x : Φ) (t : ℝ) : FlagSpace s :=
  if t ≤ 1 then .point s x (sidePoint 0 t) else .point s (s 0 x) (sidePoint 0 (2 - t))

/-- The edge is continuous. -/
theorem continuous_edgeArc (x : Φ) : Continuous (edgeArc s x) := by
  refine Continuous.if_le ((FlagSpace.continuous_point x).comp (continuous_sidePoint 0))
    ((FlagSpace.continuous_point (s 0 x)).comp ((continuous_sidePoint 0).comp
      (continuous_const.sub continuous_id))) continuous_id continuous_const ?_
  rintro t (rfl : t = 1)
  refine (FlagSpace.point_step (i := 0) ?_ x).symm.trans (by norm_num)
  rw [sidePoint_apply _ (right_mem_Icc.2 zero_le_one)]
  norm_num

/-- Points of the sides are determined by their time. -/
theorem sidePoint_inj {l : Fin 3} {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (e : sidePoint l t = sidePoint l u) : u = t := by
  have e := congrFun (congrArg Subtype.val e) (l + 1)
  rw [sidePoint_apply _ ht, sidePoint_apply _ hu] at e
  simpa using e.symm

/-- A point of an edge is a point of the side of a triangle. -/
theorem eq_sidePoint {z : stdSimplex ℝ (Fin 3)} (hz : z.1 2 = 0) : z = sidePoint 0 (z.1 1) := by
  have h := z.2.2
  rw [Fin.sum_univ_three, hz, add_zero] at h
  have h0 := z.2.1 0
  have h1 := z.2.1 1
  ext i
  show z.1 i = (sidePoint 0 (z.1 1)).1 i
  rw [sidePoint_apply _ ⟨h1, by linarith⟩]
  fin_cases i
  · exact eq_sub_of_add_eq h
  · rfl
  · exact hz

variable (hs : ∀ i x, s i (s i x) = x) (hc : ∀ x, s 0 (s 2 x) = s 2 (s 0 x))
include hs hc

/-- The flags of a point of an edge that is not a vertex. -/
theorem eq_or_eq_of_point_eq {x y : Φ} {a b : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (e : FlagSpace.point s x (sidePoint 0 a) = FlagSpace.point s y (sidePoint 0 b)) :
    b = a ∧ (y = x ∨ y = s 2 x ∨ a = 1 ∧ (y = s 0 x ∨ y = s 2 (s 0 x))) := by
  obtain ⟨e, h⟩ := FlagSpace.point_eq_point_iff.1 e
  obtain rfl := sidePoint_inj (Ioc_subset_Icc_self ha) hb e
  refine ⟨rfl, ?_⟩
  have hz : ∀ i, (sidePoint 0 b).1 i = if i = 0 then 1 - b else if i = 1 then b else 0 :=
    sidePoint_apply 0 (Ioc_subset_Icc_self ha)
  by_cases h1 : b = 1
  · have key := h.apply_eq (f := fun x => ({x, s 2 x, s 0 x, s 2 (s 0 x)} : Set Φ))
      fun i hi x => by
        rw [hz] at hi
        fin_cases i
        · ext y
          simp only [Fin.mk_zero, hs, mem_insert_iff, mem_singleton_iff]
          tauto
        · exact absurd hi (by simpa using ha.1.ne')
        · ext y
          simp only [Fin.reduceFinMk, hs, hc, mem_insert_iff, mem_singleton_iff]
          tauto
    have : y ∈ ({x, s 2 x, s 0 x, s 2 (s 0 x)} : Set Φ) := key ▸ mem_insert y _
    simpa [h1] using this
  · refine (h.eq_or_eq_of_forall_ne (i := 2) (hs 2) fun j hj => ?_).imp id .inl
    rw [hz]
    fin_cases j
    · simpa using sub_ne_zero.2 (Ne.symm h1)
    · simpa using ha.1.ne'
    · exact absurd rfl hj

/-- Edges that meet at an inner point are one edge. -/
theorem edgeArc_eq_edgeArc {x y : Φ} {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 2) (hb : b ∈ Icc (0 : ℝ) 2)
    (e : edgeArc s x a = edgeArc s y b) :
    (y = x ∨ y = s 2 x) ∧ b = a ∨ (y = s 0 x ∨ y = s 2 (s 0 x)) ∧ b = 2 - a := by
  have h0 : ∀ u v, s 0 u = v → u = s 0 v := fun u v h => by rw [← h, hs]
  rw [edgeArc, edgeArc] at e
  split_ifs at e with h1 h2 h2
  · obtain ⟨rfl, h | h | ⟨rfl, h⟩⟩ :=
      eq_or_eq_of_point_eq hs hc ⟨ha.1, h1⟩ ⟨hb.1, h2⟩ e
    · exact .inl ⟨.inl h, rfl⟩
    · exact .inl ⟨.inr h, rfl⟩
    · exact .inr ⟨h, by norm_num⟩
  · rw [not_le] at h2
    obtain ⟨hab, h | h | ⟨rfl, h⟩⟩ :=
      eq_or_eq_of_point_eq hs hc ⟨ha.1, h1⟩ ⟨by linarith [hb.2], by linarith⟩ e
    · exact .inr ⟨.inl (h0 _ _ h), by linarith⟩
    · exact .inr ⟨.inr ((h0 _ _ h).trans (hc x)), by linarith⟩
    · linarith
  · rw [not_le] at h1
    obtain ⟨hab, h | h | ⟨h', h⟩⟩ :=
      eq_or_eq_of_point_eq hs hc ⟨by linarith [ha.2], by linarith⟩ ⟨hb.1, h2⟩ e
    · exact .inr ⟨.inl h, by linarith⟩
    · exact .inr ⟨.inr h, by linarith⟩
    · linarith
  · rw [not_le] at h1 h2
    obtain ⟨hab, h | h | ⟨h', h⟩⟩ :=
      eq_or_eq_of_point_eq hs hc ⟨by linarith [ha.2], by linarith⟩
        ⟨by linarith [hb.2], by linarith⟩ e
    · exact .inl ⟨.inl ((s 0).injective h), by linarith⟩
    · exact .inl ⟨.inr ((s 0).injective (h.trans (hc x).symm)), by linarith⟩
    · linarith

omit hs hc in
/-- A point of the edge of a flag. -/
theorem exists_edgeArc_eq {x : Φ} {z : stdSimplex ℝ (Fin 3)} (hz : z.1 2 = 0) :
    z.1 1 ∈ Icc (0 : ℝ) 1 ∧ FlagSpace.point s x z = edgeArc s x (z.1 1) := by
  have h := z.2.2
  rw [Fin.sum_univ_three, hz, add_zero] at h
  have h0 := z.2.1 0
  have h1 : z.1 1 ∈ Icc (0 : ℝ) 1 := ⟨z.2.1 1, by linarith⟩
  exact ⟨h1, by rw [edgeArc, if_pos h1.2, ← eq_sidePoint hz]⟩

omit hs in
/-- The edge seen from the polygon beside it. -/
theorem edgeArc_step_two (x : Φ) (t : ℝ) : edgeArc s (s 2 x) t = edgeArc s x t := by
  have hz : ∀ t : ℝ, (sidePoint 0 t).1 2 = 0 := fun t => by simp [sidePoint]
  rw [edgeArc, edgeArc, hc]
  split_ifs
  exacts [FlagSpace.point_step (hz _) x, FlagSpace.point_step (hz _) (s 0 x)]

omit hc in
/-- The edge run through backwards. -/
theorem edgeArc_step_zero (x : Φ) (t : ℝ) : edgeArc s (s 0 x) t = edgeArc s x (2 - t) := by
  rw [edgeArc, edgeArc, hs, sub_sub_cancel]
  split_ifs with h1 h2 h2
  · obtain rfl : t = 1 := by linarith
    norm_num
    refine FlagSpace.point_step (i := 0) ?_ x
    rw [sidePoint_apply _ (right_mem_Icc.2 zero_le_one)]
    norm_num
  · rfl
  · rfl
  · linarith

omit hs hc in
/-- The edge of a flag of a graph lies in the graph. -/
theorem edgeArc_mem_edgeSet {G : Set Φ} {x : Φ} (hx : x ∈ G) (hx0 : s 0 x ∈ G) (t : ℝ) :
    edgeArc s x t ∈ edgeSet s G := by
  have hz : ∀ t : ℝ, (sidePoint 0 t).1 2 = 0 := fun t => by simp [sidePoint]
  rw [edgeArc]
  split_ifs
  exacts [⟨x, hx, _, hz _, rfl⟩, ⟨s 0 x, hx0, _, hz _, rfl⟩]

variable (hne : ∀ x, s 0 x ≠ x) (hne' : ∀ x, s 0 x ≠ s 2 x)
include hne hne'

/-- An edge does not return to an inner point. -/
theorem eq_of_edgeArc_eq {x : Φ} {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 2) (hb : b ∈ Icc (0 : ℝ) 2)
    (e : edgeArc s x a = edgeArc s x b) : b = a := by
  obtain ⟨-, h⟩ | ⟨h | h, -⟩ := edgeArc_eq_edgeArc hs hc ha hb e
  · exact h
  · exact absurd h.symm (hne x)
  · exact absurd ((congrArg (s 2) h).trans (hs 2 _)).symm (hne' x)

/-- Part of an edge inside it is an arc. -/
theorem isEmbedding_edgeArc {x : Φ} {a b : ℝ} (hab : a ≠ b)
    (h : ∀ t : unitInterval, a + t * (b - a) ∈ Icc (0 : ℝ) 2)
    (h' : ∀ t : unitInterval, t ≠ 0 → a + t * (b - a) ∈ Ioo (0 : ℝ) 2) :
    IsEmbedding fun t : unitInterval => edgeArc s x (a + t * (b - a)) := by
  refine Continuous.isClosedEmbedding ((continuous_edgeArc x).comp (by fun_prop))
    (fun t u e => ?_) |>.isEmbedding
  have key : ∀ {t u : ℝ}, a + t * (b - a) = a + u * (b - a) → t = u := fun e =>
    mul_right_cancel₀ (sub_ne_zero.2 hab.symm) (add_left_cancel e)
  by_cases ht : t = 0
  · by_cases hu : u = 0
    · rw [ht, hu]
    · exact Subtype.ext (key (eq_of_edgeArc_eq hs hc hne hne' (h' u hu) (h t) e.symm))
  · exact Subtype.ext (key (eq_of_edgeArc_eq hs hc hne hne' (h' t ht) (h u) e).symm)

/-- **A graph has valence two at the inner points of its edges.** -/
theorem hasValence_edgeArc [Finite Φ] {G : Set Φ} (hG : ∀ x ∈ G, s 0 x ∈ G) {x : Φ} (hx : x ∈ G)
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 2) : HasValence (edgeSet s G) (edgeArc s x a) 2 := by
  obtain ⟨ha0, ha2⟩ := ha
  let b : Bool → ℝ := fun c => if c then a / 2 else (a + 2) / 2
  have hb : ∀ c, b c ≠ a ∧ ∀ t : unitInterval, a + t * (b c - a) ∈ Ioo (0 : ℝ) 2 := fun c => by
    have h0 := fun t : unitInterval => t.2.1
    have h1 := fun t : unitInterval => t.2.2
    cases c
    · refine ⟨by show (a + 2) / 2 ≠ a; linarith, fun t => ?_⟩
      show a + t * ((a + 2) / 2 - a) ∈ Ioo (0 : ℝ) 2
      constructor <;> nlinarith [h0 t, h1 t]
    · refine ⟨by show a / 2 ≠ a; linarith, fun t => ?_⟩
      show a + t * (a / 2 - a) ∈ Ioo (0 : ℝ) 2
      constructor <;> nlinarith [h0 t, h1 t]
  let E : Set Φ := {x, s 2 x, s 0 x, s 2 (s 0 x)}
  let F := edgeSet s (G \ E) ∪ edgeArc s x '' (Icc 0 (a / 2) ∪ Icc ((a + 2) / 2) 2)
  have hF : IsClosed F := ((isCompact_edgeSet _).union ((isCompact_Icc.union isCompact_Icc).image
    (continuous_edgeArc x))).isClosed
  refine hasValence_card (by simp) (γ := fun c t => edgeArc s x (a + t * (b c - a))) (U := Fᶜ)
    (fun c => ⟨isEmbedding_edgeArc hs hc hne hne' (hb c).1.symm
      (fun t => Ioo_subset_Icc_self ((hb c).2 t)) fun t _ => (hb c).2 t, by simp⟩)
    (fun c d hcd => ?_) hF.isOpen_compl ?_ ?_
  · refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨0, by simp⟩, 0, by simp⟩)
    rintro _ ⟨⟨t, rfl⟩, u, e⟩
    have e := eq_of_edgeArc_eq hs hc hne hne' ((hb d).2 u) (Ioo_subset_Icc_self ((hb c).2 t)) e
    have ht : (t : ℝ) = 0 := by
      have h0 := t.2.1
      have h1 := u.2.1
      revert e
      cases c <;> cases d <;> simp only [b, if_true, if_false, Bool.false_eq_true] <;> intro e
      · exact absurd rfl hcd
      · nlinarith
      · nlinarith
      · exact absurd rfl hcd
    simp [ht]
  · rintro (⟨y, ⟨-, hy⟩, z, hz, e⟩ | ⟨c, hc', e⟩)
    · obtain ⟨hz1, e'⟩ := exists_edgeArc_eq (s := s) (x := y) hz
      refine hy ?_
      obtain ⟨h | h, -⟩ | ⟨h | h, -⟩ := edgeArc_eq_edgeArc hs hc ⟨ha0, ha2⟩
        ⟨hz1.1, hz1.2.trans one_le_two⟩ (e.symm.trans e') <;> simp [E, h]
    · have e := eq_of_edgeArc_eq hs hc hne hne' ⟨ha0, ha2⟩
        (hc'.elim (fun h => ⟨h.1, by linarith [h.2]⟩) fun h => ⟨by linarith [h.1], h.2⟩) e.symm
      subst e
      rcases hc' with h | h
      · linarith [h.2]
      · linarith [h.1]
  · ext p
    refine and_congr_left fun hpF => ⟨?_, fun hp => ?_⟩
    · rintro ⟨y, hy, z, hz, e⟩
      obtain ⟨hz1, e'⟩ := exists_edgeArc_eq (s := s) (x := y) hz
      obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Icc (0 : ℝ) 2, edgeArc s x t = p := by
        have hyE : y ∈ E := by
          by_contra hyE
          exact hpF (.inl ⟨y, ⟨hy, hyE⟩, z, hz, e⟩)
        have h1 : z.1 1 ∈ Icc (0 : ℝ) 2 := ⟨hz1.1, hz1.2.trans one_le_two⟩
        have h2 : 2 - z.1 1 ∈ Icc (0 : ℝ) 2 := ⟨by linarith [h1.2], by linarith [h1.1]⟩
        rw [← e, e']
        rcases hyE with rfl | rfl | rfl | rfl
        · exact ⟨_, h1, rfl⟩
        · exact ⟨_, h1, (edgeArc_step_two hc x _).symm⟩
        · exact ⟨_, h2, (edgeArc_step_zero hs x _).symm⟩
        · exact ⟨_, h2, (edgeArc_step_two hc _ _ |>.trans (edgeArc_step_zero hs x _)).symm⟩
      have h1 : a / 2 < t := not_le.1 fun h => hpF (.inr ⟨t, .inl ⟨ht.1, h⟩, rfl⟩)
      have h2 : t < (a + 2) / 2 := not_le.1 fun h => hpF (.inr ⟨t, .inr ⟨h, ht.2⟩, rfl⟩)
      by_cases hta : t ≤ a
      · refine mem_iUnion.2 ⟨true, ⟨(a - t) / (a / 2), by apply div_nonneg <;> linarith,
          (div_le_one (by linarith)).2 (by linarith)⟩, congrArg (edgeArc s x) ?_⟩
        show a + (a - t) / (a / 2) * (a / 2 - a) = t
        field_simp
        ring
      · have h3 : 2 - a ≠ 0 := by linarith
        refine mem_iUnion.2 ⟨false, ⟨(t - a) / ((2 - a) / 2), by apply div_nonneg <;> linarith,
          (div_le_one (by linarith)).2 (by linarith)⟩, congrArg (edgeArc s x) ?_⟩
        show a + (t - a) / ((2 - a) / 2) * ((a + 2) / 2 - a) = t
        field_simp
        ring
    · obtain ⟨c, t, rfl⟩ := mem_iUnion.1 hp
      exact edgeArc_mem_edgeSet hx (hG x hx) _

/-- **The valence of a graph at a vertex** is the number of its edges that begin there. -/
theorem hasValence_vertex [Finite Φ] {G : Set Φ} (hG : ∀ x ∈ G, s 0 x ∈ G) {x : Φ} {ι : Type*}
    [Finite ι] {n : ℕ} (hn : Nat.card ι = n) {f : ι → Φ} (hfG : ∀ i, f i ∈ G)
    (hf : ∀ i, SharesCells s (sidePoint 0 0).1 x (f i))
    (hinj : ∀ i j, f i = f j ∨ f i = s 2 (f j) → i = j)
    (hsurj : ∀ y ∈ G, SharesCells s (sidePoint 0 0).1 x y → ∃ i, y = f i ∨ y = s 2 (f i)) :
    HasValence (edgeSet s G) (.point s x (sidePoint 0 0)) n := by
  have h00 : (sidePoint 0 0).1 0 = 1 := by
    rw [sidePoint_apply _ (left_mem_Icc.2 zero_le_one)]
    norm_num
  have hx0 : ∀ i, edgeArc s (f i) 0 = .point s x (sidePoint 0 0) := fun i => by
    rw [edgeArc, if_pos zero_le_one]
    exact (FlagSpace.point_eq_point_iff.2 ⟨rfl, hf i⟩).symm
  have ht : ∀ t : unitInterval, (0 : ℝ) + t * (1 / 2 - 0) ∈ Icc (0 : ℝ) (1 / 2) := fun t =>
    ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  have ht' : ∀ t : unitInterval, t ≠ 0 → (0 : ℝ) + t * (1 / 2 - 0) ∈ Ioo (0 : ℝ) 2 := fun t h =>
    ⟨by linarith [unitInterval.pos_iff_ne_zero.2 h, show (0 : ℝ) < t from
      unitInterval.pos_iff_ne_zero.2 h], by linarith [t.2.2]⟩
  let N := edgeSet s (G \ {y | SharesCells s (sidePoint 0 0).1 x y})
  refine hasValence_card hn (γ := fun i t => edgeArc s (f i) (0 + t * (1 / 2 - 0)))
    (U := {p | 1 / 2 < (FlagSpace.coord p).1 0} ∩ Nᶜ)
    (fun i => ⟨isEmbedding_edgeArc hs hc hne hne' (by norm_num)
      (fun t => ⟨(ht t).1, by linarith [(ht t).2]⟩) ht', by simp [hx0]⟩)
    (fun i j hij => ?_) (.inter ?_ (isCompact_edgeSet _).isClosed.isOpen_compl) ⟨?_, ?_⟩ ?_
  · refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨0, by simp [hx0]⟩, 0, by simp [hx0]⟩)
    rintro _ ⟨⟨t, rfl⟩, u, e⟩
    by_cases hu : u = 0
    · rw [← e, hu]
      simp [hx0]
    · obtain ⟨h, -⟩ | ⟨-, h⟩ := edgeArc_eq_edgeArc hs hc (ht' u hu)
        ⟨(ht t).1, by linarith [(ht t).2]⟩ e
      · exact absurd (hinj i j h) hij
      · linarith [(ht t).2, (ht u).2]
  · exact isOpen_lt continuous_const
      ((continuous_apply 0).comp (continuous_subtype_val.comp FlagSpace.continuous_coord))
  · show 1 / 2 < (sidePoint 0 0).1 0
    rw [h00]
    norm_num
  · rintro ⟨y, ⟨-, hy⟩, z, hz, e⟩
    obtain ⟨e, h⟩ := FlagSpace.point_eq_point_iff.1 e
    exact hy (e ▸ h.symm)
  · ext p
    refine and_congr_left fun ⟨hp, hpN⟩ => ⟨?_, fun hp => ?_⟩
    · rintro ⟨y, hy, z, hz, rfl⟩
      obtain ⟨hz1, e⟩ := exists_edgeArc_eq (s := s) (x := y) hz
      have hxy : SharesCells s (sidePoint 0 0).1 x y := by
        by_contra h
        exact hpN ⟨y, ⟨hy, h⟩, z, hz, rfl⟩
      have hsum := z.2.2
      rw [Fin.sum_univ_three, hz] at hsum
      have hp : 1 / 2 < z.1 0 := hp
      obtain ⟨i, hi⟩ := hsurj y hy hxy
      refine mem_iUnion.2 ⟨i, ⟨2 * z.1 1, by linarith [hz1.1], by linarith⟩, ?_⟩
      have e' : edgeArc s y (z.1 1) = edgeArc s (f i) (z.1 1) := by
        rcases hi with rfl | rfl
        exacts [rfl, edgeArc_step_two hc _ _]
      rw [e, e']
      exact congrArg (edgeArc s (f i)) (by ring)
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
      exact edgeArc_mem_edgeSet (hfG i) (hG _ (hfG i)) _

end Links5
