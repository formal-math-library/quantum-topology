/-
The map of a framed flow category to a homotopy colimit.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.ConeCell
import Canon.Lemmas.StatementNotions.KhovanovFlow.Realization.Embed
import Canon.Lemmas.StatementNotions.KhovanovFlow.Realization.Extension

/-!
# The map of the space of a framed flow category to a homotopy colimit

The cells of a homotopy colimit over the cube are embedded in the cells of a framed flow category.
The space of the framed flow category is mapped to the homotopy colimit by the inverses of these
embeddings; the rest of every cell goes to the base point.

## Main definitions

* `StatementNotions.KhovanovFlow.cellPoint`: the embedding of a cell.
* `StatementNotions.KhovanovFlow.IsCellMap`: maps of the cells of a homotopy colimit to a space that
  fit together by the little boxes of the framing.

## Main results

* `StatementNotions.KhovanovFlow.exists_comparison`: the map.
-/

universe u

open CategoryTheory Bicategory Burnside Topology BoxMap

namespace StatementNotions.KhovanovFlow

variable {n N b : ℕ} {d e : Fin N → ℕ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{u}}

/-- The cells of a homotopy colimit over the cube. -/
abbrev CellData (K : ℕ) (u : Cube n) : Type :=
  Cone u (Fin K → unitInterval)

/-- The cells of a homotopy colimit over the cube, with a point of a wedge of spheres in the last
place. -/
abbrev WedgeData (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n))
    Burnside.FiniteSet.{u}) (K : ℕ) (u : Cube n) : Type u :=
  Cone u (Wedge (F.obj ⟨u⟩).carrier K)

/-- The coordinates of a point of the cube. -/
noncomputable def coordinates (t : Fin (sphereDimension b d e) → unitInterval)
    (j : SphereCoordinate b d e) : ℝ :=
  t (Fintype.equivFin _ j)

theorem continuous_coordinates : Continuous (coordinates (b := b) (d := d) (e := e)) :=
  continuous_pi fun _ => continuous_subtype_val.comp (continuous_apply _)

theorem coordinates_injective : Function.Injective (coordinates (b := b) (d := d) (e := e)) := by
  intro t t' h
  funext j
  obtain ⟨j, rfl⟩ := (Fintype.equivFin (SphereCoordinate b d e)).surjective j
  exact Subtype.ext (congrFun h j)

variable {J : FlowFraming (CubeFlowCategory n) (FlowCategory.level b) d}
  {κ : Shift (FlowCategory F) (FlowCategory.level b) e}
  (T : ((J.pullback F).extend κ).Thickening) (T' : J.Thickening) (hr : T'.radius = T.radius)
  (hb : T'.bound = T.bound)

include hr hb in
theorem embed_coordinates_mem_cell (x : FlowCategory F)
    (k : CellData (sphereDimension b d e) x.vertex) :
    embed J T.radius T.bound k.1.1 k.2.1 (coordinates k.2.2) ∈ T.cell (x.level b) := by
  have h := embed_mem_cell T' k.1.1.2 (fun h => congrArg Subtype.val (k.1.2 h)) k.2.1
    (t := coordinates k.2.2) fun j => (k.2.2 _).2
  rwa [hr, hb] at h

/-- The point of a cell. -/
noncomputable def cellPoint (x : FlowCategory F)
    (k : CellData (sphereDimension b d e) x.vertex) : T.cell (x.level b) :=
  ⟨_, embed_coordinates_mem_cell T T' hr hb x k⟩

theorem continuous_cellPoint (x : FlowCategory F) : Continuous (cellPoint T T' hr hb x) := by
  refine Continuous.subtype_mk ?_ _
  exact (continuous_embed (J := J) T.radius T.bound).comp
    ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).prodMk
      ((continuous_fst.comp continuous_snd).prodMk
        (continuous_coordinates.comp (continuous_snd.comp continuous_snd))))

theorem injective_cellPoint (x : FlowCategory F) :
    Function.Injective (cellPoint T T' hr hb x) := by
  intro k k' h
  have h₁ := congrArg Subtype.val h
  change embed J T.radius T.bound _ _ _ = embed J T.radius T.bound _ _ _ at h₁
  rw [← hr, ← hb] at h₁
  obtain ⟨h₂, h₃, h₄⟩ := embed_injective T' (J.level_le ⟨x.vertex, PUnit.unit⟩)
    (fun h => by rw [k.1.2 h, k'.1.2 h]) (fun j => (k.2.2 _).2) (fun j => (k'.2.2 _).2) h₁
  exact Prod.ext (Subtype.ext (Subtype.ext h₂)) (Prod.ext h₃ (coordinates_injective h₄))

theorem range_cellPoint_mem_nhds (x : FlowCategory F)
    (k : CellData (sphereDimension b d e) x.vertex)
    (hk : ∀ j, k.2.2 j ≠ 0 ∧ k.2.2 j ≠ 1) :
    Set.range (cellPoint T T' hr hb x) ∈ 𝓝 (cellPoint T T' hr hb x k) := by
  have h := eventually_exists_embed_eq T' (s := k.1.1) (p := k.2.1) (t := coordinates k.2.2)
    fun l => ?_
  · rw [hr, hb] at h
    rw [nhds_subtype_eq_comap]
    refine Filter.mem_comap.2 ⟨_, h, fun a ha => ?_⟩
    obtain ⟨s, hs, hs0, p, t, ht, h₁⟩ := ha a.2
    refine ⟨⟨⟨⟨s, hs⟩, fun hu => Subtype.ext (hs0 hu)⟩, p, fun j =>
      ⟨t ((Fintype.equivFin _).symm j), ht _⟩⟩, Subtype.ext (Eq.trans ?_ h₁)⟩
    refine congrArg (embed J T.radius T.bound s p) (funext fun j => ?_)
    exact congrArg t (Equiv.symm_apply_apply _ j)
  · obtain ⟨h0, h1⟩ := hk (Fintype.equivFin _ (.inr (.inl l)))
    have h₀ := unitInterval.pos_iff_ne_zero.2 h0
    have h₁ := unitInterval.lt_one_iff_ne_one.2 h1
    rw [coefficient, abs_mul, abs_of_pos T'.radius_pos]
    refine mul_lt_of_lt_one_right T'.radius_pos (abs_lt.2 ⟨?_, ?_⟩)
    · have h₂ : (0 : ℝ) < coordinates k.2.2 (.inr (.inl l)) := h₀
      linarith
    · have h₂ : coordinates k.2.2 (.inr (.inl l)) < (1 : ℝ) := h₁
      linarith

/-- Maps of the cells over the vertices of the cube to a space that fit together by the little boxes
of the framing. -/
structure IsCellMap {Y : PointedTopCat.{u}}
    (Q : ∀ u : Cube n, WedgeData F (sphereDimension b d e) u → Y.right) : Prop where
  continuous : ∀ u, Continuous (Q u)
  base : ∀ u s p, Q u (s, p, Wedge.base) = Y.pt
  one : ∀ u s p z, s.1 = 1 → Q u (s, p, z) = Y.pt
  glue : ∀ ⦃u v : Cube n⦄ (f : u ⟶ v), v.weight < u.weight →
    ∀ (p : permutohedron (dropped u v)) (q : permutohedron (dropped v (bottom n)))
      (c : permutohedron (dropped u (bottom n))),
      c.1 = StatementNotions.glue (dropped u v) (dropped v (bottom n)) p q → ∀ s s', s.1 = s'.1 →
        ∀ z, Q u (s, c, z) =
          Q v (s', q, induced (F.map f.toLoc).source (F.map f.toLoc).target (boxes T f p) z)

variable {Y : PointedTopCat.{u}}
  {Q : ∀ u : Cube n, WedgeData F (sphereDimension b d e) u → Y.right}

/-- The map of the cell of an object. -/
def cellValue (Q : ∀ u : Cube n, WedgeData F (sphereDimension b d e) u → Y.right)
    (x : FlowCategory F) (k : CellData (sphereDimension b d e) x.vertex) : Y.right :=
  Q x.vertex (k.1, k.2.1, Wedge.mk x.element k.2.2)

/-- A point of a cell over a facet, in terms of the point of a lower cell. -/
theorem cellPoint_apply {x y : FlowCategory F} (m : x ⟶ y)
    (hxy : y.vertex.weight < x.vertex.weight)
    (k : CellData (sphereDimension b d e) x.vertex)
    (k' : CellData (sphereDimension b d e) y.vertex) (hs : k.1.1 = k'.1.1)
    (hc : k.2.1.1 = glue (dropped x.vertex y.vertex) (dropped y.vertex (bottom n)) m.2 k'.2.1)
    (ht : ∀ j, coordinates k.2.2 j = place T.radius T.bound (κ.shift m) (b + y.vertex.weight)
      (b + x.vertex.weight) j (coordinates k'.2.2 j)) (j : FlowCoordinate fun i => d i + e i) :
    (cellPoint T T' hr hb x k).1 j = if y.level b ≤ j.level ∧ j.level < x.level b then
      ((J.pullback F).extend κ).tube m (fun l => (cellPoint T T' hr hb y k').1 (.inr l)) j else
        (cellPoint T T' hr hb y k').1 j := by
  change embed J T.radius T.bound k.1.1 k.2.1 (coordinates k.2.2) j = _
  rw [funext ht, hs, embed_glue m hxy T.bound_pos.ne'
    (fun h => congrArg Subtype.val (k'.1.2 h)) hc (coordinates k'.2.2) j]
  rfl

/-- A point of a cell at which a coordinate `rᵢ` with `i ≥ b` is zero lies over a facet. -/
theorem exists_eq_glue (x : FlowCategory F)
    (k : CellData (sphereDimension b d e) x.vertex) {i : Fin N} (hi : b ≤ i)
    (hi' : (i : ℕ) < b + x.vertex.weight) (h0 : (cellPoint T T' hr hb x k).1 (.inl i) = 0) :
    ∃ (v : Cube n) (_ : x.vertex ⟶ v) (p : permutohedron (dropped x.vertex v))
      (q : permutohedron (dropped v (bottom n))), b + v.weight = i ∧
        k.2.1.1 = glue (dropped x.vertex v) (dropped v (bottom n)) p q ∧
          (v = bottom n → k.1.1 = 0) := by
  change embed J T.radius T.bound k.1.1 k.2.1 (coordinates k.2.2) _ = 0 at h0
  rcases hi.eq_or_lt with hi | hi
  · rw [embed_inl_of_eq hi.symm] at h0
    refine ⟨bottom n, toBottom _, k.2.1, ⟨0, ?_⟩, ?_, ?_, fun _ => ?_⟩
    · rw [dropped_self]
      exact zero_mem_permutohedron_empty
    · rw [weight_bottom, add_zero, hi]
    · exact (glue_empty_right k.2.1.2).symm.trans
        (congrArg (fun S => glue _ S k.2.1.1 0) (dropped_self _).symm)
    · exact Subtype.ext ((mul_eq_zero.1 h0).resolve_left T.bound_pos.ne')
  · rw [embed_inl_of_gt hi, ← hr] at h0
    have h₁ := (T'.tube_nonneg _ _ (level_bottom_lt hi.le hi')
      (abs_coefficient_le T'.radius_pos fun j => (k.2.2 _).2) i).2 h0
    obtain ⟨z, h, h', hz, h₂⟩ := (J.immersion_eq_zero_iff (cubeHom (toBottom x.vertex) k.2.1) i (by
      rw [FlowCategory.level, weight_bottom]
      exact hi) hi').1 h₁
    refine ⟨z.vertex, h.1.1, h.2, h'.2, hz, ?_, fun hv => ?_⟩
    · exact (congrArg (fun m => m.2.1) h₂).symm
    · rw [FlowCategory.level, hv, weight_bottom] at hz
      omega

/-- A point of a little box in terms of its coordinates in the little box. -/
theorem coordinates_eq_place {u v : Cube n} (f : u ⟶ v) (p : permutohedron (dropped u v))
    (a : (F.map f.toLoc).carrier) {t : Fin (sphereDimension b d e) → unitInterval}
    (ht : ∀ j, (boxes T f p).lower a j ≤ t j ∧ (t j : ℝ) ≤ (boxes T f p).upper a j)
    (j : SphereCoordinate b d e) : coordinates t j =
      place T.radius T.bound (κ.shift (sheetHom f a p)) (b + v.weight) (b + u.weight) j
        (coordinates (rescale ((boxes T f p).lower a, (boxes T f p).upper a) t) j) := by
  have h := (boxes T f p).lower_lt_upper a (Fintype.equivFin _ j)
  have hl : ∀ r : ℝ, place T.radius T.bound (κ.shift (sheetHom f a p)) (b + v.weight)
      (b + u.weight) ((Fintype.equivFin _).symm (Fintype.equivFin _ j)) r =
      place T.radius T.bound (κ.shift (sheetHom f a p)) (b + v.weight) (b + u.weight) j r :=
    fun r => congrArg (fun j => place _ _ _ _ _ j r) (Equiv.symm_apply_apply _ j)
  rw [place_eq, ← hl, ← hl]
  change _ = (boxes T f p).lower a _ + ((boxes T f p).upper a _ - (boxes T f p).lower a _) * _
  rw [coordinates, coordinates, coe_rescale_of_mem _ _ _ h (ht _).1 (ht _).2,
    mul_div_cancel₀ _ (sub_pos.2 h).ne']
  ring

/-- A point of a cell at which a coordinate `rᵢ` with `i ≥ b` is zero is glued to a point of a cell
of level `i`, unless its value is the base point. -/
theorem exists_glues_cellPoint (hQ : IsCellMap T Q) (x : FlowCategory F)
    (k : CellData (sphereDimension b d e) x.vertex) (hk : cellValue Q x k ≠ Y.pt)
    {i : Fin N} (hi : b ≤ i) (hi' : (i : ℕ) < b + x.vertex.weight)
    (h0 : (cellPoint T T' hr hb x k).1 (.inl i) = 0) :
    ∃ (y : FlowCategory F) (k' : CellData (sphereDimension b d e) y.vertex),
      y.level b = i ∧ T.Glues (cellPoint T T' hr hb x k) (cellPoint T T' hr hb y k') := by
  obtain ⟨v, f, p, q, hv, hc, hs⟩ := exists_eq_glue T T' hr hb x k hi hi' h0
  have hvx : v.weight < x.vertex.weight := by omega
  have h₁ := hQ.glue f hvx p q k.2.1 hc k.1 ⟨k.1.1, hs⟩ rfl (Wedge.mk x.element k.2.2)
  obtain ⟨a, ha, hat⟩ : ∃ a, (F.map f.toLoc).source a = x.element ∧
      ∀ j, (boxes T f p).lower a j < k.2.2 j ∧ (k.2.2 j : ℝ) < (boxes T f p).upper a j := by
    by_contra hcon
    refine hk (h₁.trans ?_)
    rw [induced_mk_of_forall_not]
    · exact hQ.base _ _ _
    · exact fun a ha hat => hcon ⟨a, ha, hat⟩
  let m : x ⟶ (⟨v, (F.map f.toLoc).target a⟩ : FlowCategory F) := (⟨f, a, ha, rfl⟩, p)
  refine ⟨⟨v, (F.map f.toLoc).target a⟩, (⟨k.1.1, hs⟩, q,
    rescale ((boxes T f p).lower a, (boxes T f p).upper a) k.2.2), hv,
    Nat.add_lt_add_left hvx b, m, cellPoint_apply T T' hr hb m hvx _ _ rfl hc fun j => ?_⟩
  rw [shift_eq_shift_sheetHom κ m]
  exact coordinates_eq_place T f p a (fun j => ⟨(hat j).1.le, (hat j).2.le⟩) j

instance compactSpace_height (u : Cube n) :
    CompactSpace {s : unitInterval // u = bottom n → s = 0} := by
  refine isCompact_iff_compactSpace.1 (IsClosed.isCompact ?_)
  by_cases hu : u = bottom n
  · simp only [hu, forall_const]
    exact isClosed_singleton
  · simp only [hu, false_imp_iff]
    exact isClosed_univ

instance compactSpace_permutohedron (S : Finset (Fin n)) : CompactSpace (permutohedron S) :=
  isCompact_iff_compactSpace.1 (isCompact_permutohedron S)

theorem IsCellMap.mem_Ioo (hQ : IsCellMap T Q) {x : FlowCategory F}
    {k : CellData (sphereDimension b d e) x.vertex} (hk : cellValue Q x k ≠ Y.pt) :
    k.1.1 ≠ 1 ∧ ∀ j, k.2.2 j ≠ 0 ∧ k.2.2 j ≠ 1 := by
  refine ⟨fun h => hk (hQ.one _ _ _ _ h), fun j => ?_⟩
  by_contra hj
  refine hk ?_
  rw [cellValue, Wedge.mk_eq_base _ ⟨j, by tauto⟩]
  exact hQ.base _ _ _

/-- The map of the cell of an object: the value of a point outside the image of `cellPoint` is the
base point. -/
theorem exists_cellMap (hQ : IsCellMap T Q) (x : FlowCategory F) :
    ∃ f : C(T.cell (x.level b), Y.right),
      (∀ k, f (cellPoint T T' hr hb x k) = cellValue Q x k) ∧
        ∀ a ∉ Set.range (cellPoint T T' hr hb x), f a = Y.pt := by
  refine exists_extension_const (continuous_cellPoint T T' hr hb x)
    (injective_cellPoint T T' hr hb x) ?_ fun k hk => ?_
  · exact (hQ.continuous x.vertex).comp (continuous_fst.prodMk
      ((continuous_fst.comp continuous_snd).prodMk
        ((Wedge.continuous_mk x.element).comp (continuous_snd.comp continuous_snd))))
  · exact range_cellPoint_mem_nhds T T' hr hb x k (hQ.mem_Ioo T hk).2

/-- The point with given coordinates in a little box. -/
theorem rescale_place {u v : Cube n} (f : u ⟶ v) (p : permutohedron (dropped u v))
    (a : (F.map f.toLoc).carrier) {t t' : Fin (sphereDimension b d e) → unitInterval}
    (ht : ∀ j, coordinates t j = place T.radius T.bound (κ.shift (sheetHom f a p)) (b + v.weight)
      (b + u.weight) j (coordinates t' j)) :
    (∀ j, (boxes T f p).lower a j ≤ t j ∧ (t j : ℝ) ≤ (boxes T f p).upper a j) ∧
      rescale ((boxes T f p).lower a, (boxes T f p).upper a) t = t' := by
  have key : ∀ j, (t j : ℝ) = (boxes T f p).lower a j +
      ((boxes T f p).upper a j - (boxes T f p).lower a j) * t' j := fun j => by
    have h := ht ((Fintype.equivFin _).symm j)
    rw [place_eq, coordinates, coordinates, Equiv.apply_symm_apply] at h
    exact h
  have hmem : ∀ j, (boxes T f p).lower a j ≤ t j ∧ (t j : ℝ) ≤ (boxes T f p).upper a j :=
    fun j => by
      have h := sub_pos.2 ((boxes T f p).lower_lt_upper a j)
      have h₁ := mul_nonneg h.le (t' j).2.1
      have h₂ := mul_le_of_le_one_right h.le (t' j).2.2
      rw [key]
      constructor <;> linarith
  refine ⟨hmem, funext fun j => Subtype.ext ?_⟩
  have h := (boxes T f p).lower_lt_upper a j
  rw [coe_rescale_of_mem _ _ _ h (hmem j).1 (hmem j).2, key, add_sub_cancel_left,
    mul_div_cancel_left₀ _ (sub_pos.2 h).ne']

/-- The maps of the cells agree at points that are glued. -/
theorem eq_of_glues (hQ : IsCellMap T Q) {f : ∀ x : FlowCategory F, T.cell (x.level b) → Y.right}
    (hf : ∀ x, (∀ k, f x (cellPoint T T' hr hb x k) = cellValue Q x k) ∧
      ∀ a ∉ Set.range (cellPoint T T' hr hb x), f x a = Y.pt) {x y : FlowCategory F}
    {a : T.cell (x.level b)} {a' : T.cell (y.level b)} (h : T.Glues a a') : f x a = f y a' := by
  by_cases ha' : a' ∈ Set.range (cellPoint T T' hr hb y)
  · obtain ⟨k', rfl⟩ := ha'
    obtain ⟨hyx, m, hm⟩ := h
    have hyx : y.vertex.weight < x.vertex.weight := Nat.lt_of_add_lt_add_left hyx
    obtain ⟨c, hc⟩ : ∃ c : permutohedron (dropped x.vertex (bottom n)),
        c.1 = glue (dropped x.vertex y.vertex) (dropped y.vertex (bottom n)) m.2 k'.2.1 :=
      ⟨⟨_, dropped_union_dropped m.1.1 (toBottom y.vertex) ▸
        glue_mem_permutohedron (disjoint_dropped _ _ _) m.2.2 k'.2.1.2⟩, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t : Fin (sphereDimension b d e) → unitInterval,
        ∀ j, coordinates t j = place T.radius T.bound (κ.shift m) (b + y.vertex.weight)
          (b + x.vertex.weight) j (coordinates k'.2.2 j) :=
      ⟨fun j => ⟨_, place_mem T.bound_pos (fun _ hl _ => abs_shift_add_lt T m hl)
        ((Fintype.equivFin _).symm j) (k'.2.2 j).2 T.radius_pos⟩, fun j => by
          rw [coordinates, coordinates, Equiv.symm_apply_apply]
          rfl⟩
    have hx : x.vertex = bottom n → k'.1.1 = 0 := fun h => by
      rw [h, weight_bottom] at hyx
      exact absurd hyx (Nat.not_lt_zero _)
    obtain rfl : cellPoint T T' hr hb x (⟨k'.1.1, hx⟩, c, t) = a := Subtype.ext (by
      ext j
      rw [hm j, cellPoint_apply T T' hr hb m hyx _ _ rfl hc ht])
    rw [(hf x).1, (hf y).1, cellValue, cellValue,
      hQ.glue m.1.1 hyx m.2 k'.2.1 c hc _ k'.1 rfl]
    rw [shift_eq_shift_sheetHom κ m] at ht
    obtain ⟨h₁, h₂⟩ := rescale_place T m.1.1 m.2 m.1.2.1 ht
    have h₃ := induced_mk_of_mem_Icc _ (F.map m.1.1.toLoc).target (boxes T m.1.1 m.2) m.1.2.1 t h₁
    rw [h₂, m.1.2.2.1, m.1.2.2.2] at h₃
    exact congrArg (fun z => Q y.vertex (k'.1, k'.2.1, z)) h₃
  · rw [(hf y).2 a' ha']
    by_contra hne
    by_cases ha : a ∈ Set.range (cellPoint T T' hr hb x)
    · obtain ⟨k, rfl⟩ := ha
      rw [(hf x).1] at hne
      obtain ⟨hyx, m, hm⟩ := id h
      obtain ⟨i, hi⟩ : ∃ i : Fin N, (i : ℕ) = y.level b :=
        ⟨⟨y.level b, hyx.trans_le (J.level_le ⟨x.vertex, PUnit.unit⟩)⟩, rfl⟩
      have h0 := hm (.inl i)
      rw [if_pos ⟨hi.ge, hi.trans_lt hyx⟩, (((J.pullback F).extend κ).isBetween_tube m _).1 i
        fun h => h.1.ne' hi] at h0
      obtain ⟨z, k', hz, h'⟩ := exists_glues_cellPoint T T' hr hb hQ x k hne
        ((Nat.le_add_right b _).trans_eq hi.symm) (hi.trans_lt hyx) h0
      cases h.eq h' (hi.symm.trans hz.symm)
      exact ha' ⟨k', rfl⟩
    · exact hne ((hf x).2 a ha)

/-- The map of a cell has the value of the base point at the points of the boundary that are glued
to nothing. -/
theorem eq_pt_of_forall_not_glues (hQ : IsCellMap T Q)
    {f : ∀ x : FlowCategory F, T.cell (x.level b) → Y.right}
    (hf : ∀ x, (∀ k, f x (cellPoint T T' hr hb x k) = cellValue Q x k) ∧
      ∀ a ∉ Set.range (cellPoint T T' hr hb x), f x a = Y.pt) {x : FlowCategory F}
    {a : T.cell (x.level b)} (ha : a.1 ∉ T.interior (x.level b))
    (h : ∀ (y : FlowCategory F) (a' : T.cell (y.level b)), ¬ T.Glues a a') : f x a = Y.pt := by
  by_contra hne
  by_cases haE : a ∈ Set.range (cellPoint T T' hr hb x)
  · obtain ⟨k, rfl⟩ := haE
    rw [(hf x).1] at hne
    obtain ⟨h₁, h₂⟩ := hQ.mem_Ioo T hne
    refine ha ?_
    have h₃ := embed_mem_interior T' (s := k.1.1) (t := coordinates k.2.2)
      ⟨k.1.1.2.1, unitInterval.lt_one_iff_ne_one.2 h₁⟩ (fun h => congrArg Subtype.val (k.1.2 h))
      k.2.1 (fun j => ⟨unitInterval.pos_iff_ne_zero.2 (h₂ _).1,
        unitInterval.lt_one_iff_ne_one.2 (h₂ _).2⟩) fun i hi hi' h0 => by
          rw [hr, hb] at h0
          obtain ⟨y, k', -, hk'⟩ := exists_glues_cellPoint T T' hr hb hQ x k hne hi hi' h0
          exact h y _ hk'
    rwa [hr, hb] at h₃
  · exact hne ((hf x).2 a haE)

/-- **The map of the space of a framed flow category to a homotopy colimit.** -/
theorem exists_comparison (hQ : IsCellMap T Q) :
    ∃ f : T.realization ⟶ Y, ∀ x : FlowCategory F,
      (∀ k, f.right.hom (T.point x (cellPoint T T' hr hb x k)) = cellValue Q x k) ∧
        ∀ a ∉ Set.range (cellPoint T T' hr hb x), f.right.hom (T.point x a) = Y.pt := by
  choose f hf using exists_cellMap T T' hr hb hQ
  have hrel : ∀ c c' : T.Cells, T.Rel c c' →
      (Sum.elim (fun _ => Y.pt) fun z => f z.1 z.2 : T.Cells → Y.right) c =
        Sum.elim (fun _ => Y.pt) (fun z => f z.1 z.2) c' := by
    rintro c c' (⟨x, y, a, a', h, rfl, rfl⟩ | ⟨x, a, ha, h, rfl, rfl⟩)
    · exact eq_of_glues T T' hr hb hQ hf h
    · exact eq_pt_of_forall_not_glues T T' hr hb hQ hf ha h
  exact ⟨Under.homMk (TopCat.ofHom ⟨Quot.lift _ hrel, continuous_quot_lift _
    (continuous_const.sumElim (continuous_sigma fun x => (f x).continuous))⟩) (by
      ext ⟨⟩
      rfl), hf⟩

end StatementNotions.KhovanovFlow
