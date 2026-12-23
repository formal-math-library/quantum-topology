import Canon.Lemmas.Topology.CubeComplex.CATZero.SquareGraph
import Canon.Lemmas.Topology.CubeComplex.HyperplaneBundle.TwoSided

/-!
# Special cube complexes by their immersed hyperplanes

A cube complex is special when its hyperplanes, as spaces immersed into it, are two-sided and
embedded, do not directly osculate themselves and do not inter-osculate.  The conditions on the
edges of the squares in `CubeComplex.IsSpecial` say the same.

## Main result

* `CubeComplex.isSpecial_iff_hyperplaneBundle`
-/

universe u v

open Function Set Topology

noncomputable section

namespace CubeComplex

variable {X : Type u} [TopologicalSpace X] {K : CubeComplex X}

/-- The point of the cube lies in the quarter of the corner `c`. -/
def IsNearCorner {n : ℕ} (c : Fin n → Bool) (x : Cube n) : Prop :=
  ∀ j, |(x j : ℝ) - endPoint (c j)| < 1 / 2

theorem IsNearCorner.eq {n : ℕ} {c c' : Fin n → Bool} {x : Cube n} (h : IsNearCorner c x)
    (h' : IsNearCorner c' x) : c = c' := by
  funext j
  have h1 := abs_lt.1 (h j)
  have h2 := abs_lt.1 (h' j)
  revert h1 h2
  cases c j <;> cases c' j <;> simp [endPoint] <;> intros <;> linarith

theorem isOpen_isNearCorner {n : ℕ} (c : Fin n → Bool) :
    IsOpen {x : Cube n | IsNearCorner c x} := by
  simp only [IsNearCorner, ofPred_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_lt
    ((continuous_subtype_val.comp (continuous_apply j)).sub continuous_const).abs continuous_const

/-- The marked point lies near the start of the oriented edge `a`. -/
def MarkedPoint.IsNear (a : K.End) (p : K.MarkedPoint) : Prop :=
  ∃ c, IsNearCorner c p.2 ∧ K.side p.1.2.1 c p.1.2.2 = a

theorem IsMarkedFace.isNear_iff {a : K.End} {p q : K.MarkedPoint} (h : K.IsMarkedFace p q) :
    p.IsNear a ↔ q.IsNear a := by
  refine h.elim (M := fun p q => p.IsNear a ↔ q.IsNear a) fun {m n e φ e'} i y h1 => ?_
  have key : ∀ c' : Fin m → Bool, IsNearCorner (φ.applyCorner c') (φ.apply y) ↔
      IsNearCorner c' y := fun c' => by
    have hk : ∀ k, |(φ.apply y (φ.free k) : ℝ) - endPoint (φ.applyCorner c' (φ.free k))| =
        |(y k : ℝ) - endPoint (c' k)| := fun k => by
      rw [φ.apply_free, φ.applyCorner_free, ← turn_endPoint, abs_turn_sub]
    refine ⟨fun h k => hk k ▸ h (φ.free k), fun h j => ?_⟩
    by_cases hj : j ∈ range φ.free
    · obtain ⟨k, rfl⟩ := hj
      exact hk k ▸ h k
    · rw [φ.apply_fixed _ hj, φ.applyCorner_fixed _ hj]
      norm_num
  refine ⟨fun ⟨c, hc, ha⟩ => ?_, fun ⟨c', hc', ha⟩ => ⟨φ.applyCorner c', (key c').2 hc',
    (h1.side_eq c' i).trans ha⟩⟩
  have hcc : φ.applyCorner (fun k => xor (φ.flip k) (c (φ.free k))) = c := by
    funext j
    by_cases hj : j ∈ range φ.free
    · obtain ⟨k, rfl⟩ := hj
      simp
    · rw [φ.applyCorner_fixed _ hj]
      have h2 : |(φ.apply y j : ℝ) - endPoint (c j)| < 1 / 2 := hc j
      rw [φ.apply_fixed _ hj] at h2
      revert h2
      cases φ.value j <;> cases c j <;> simp [endPoint] <;> norm_num
  refine ⟨_, (key _).1 (hcc.symm ▸ hc), (h1.side_eq _ i).symm.trans ?_⟩
  rw [hcc]
  exact ha

namespace IsHyperplaneBundle

variable {N : Type v} [TopologicalSpace N] {ψ : K.MarkedPoint → N} (h : IsHyperplaneBundle ψ)

include h

theorem mem_boundary_iff {p : K.MarkedPoint} :
    ψ p ∈ boundary ψ ↔ p.height = 0 ∨ p.height = 1 :=
  h.mem_image_iff fun p q hpq => by
    obtain ⟨b, hb, -⟩ := hpq.exists_turn
    rw [← MarkedPoint.exists_height_eq_iff, ← MarkedPoint.exists_height_eq_iff]
    exact ⟨fun ⟨c, hc⟩ => ⟨xor b c, by rw [← turn_endPoint, ← hc, hb, turn_turn]⟩,
      fun ⟨c, hc⟩ => ⟨xor b c, by rw [hb, hc, turn_endPoint]⟩⟩

theorem isClosed_image_half : IsClosed (ψ '' {p | p.height = half}) :=
  h.isClosed_image (fun p q hpq => by
    obtain ⟨b, hb, -⟩ := hpq.exists_turn
    exact ⟨fun hp => by rw [← turn_turn b q.height, ← hb, hp, turn_half],
      fun hq => by rw [hb, hq, turn_half]⟩) fun c =>
    isClosed_eq (continuous_apply c.2.2) continuous_const

theorem not_mem_boundary_of_height {p : K.MarkedPoint} (hp : p.height = half) :
    ψ p ∉ boundary ψ := by
  rw [h.mem_boundary_iff, hp]
  norm_num [half, Subtype.ext_iff]

/-- A point off the boundary is an interior point of a cube. -/
theorem exists_isInterior {z : N} (hz : z ∉ boundary ψ) :
    ∃ (n : ℕ) (e : K.cell n) (i : Fin n) (x : Cube n), IsInterior x ∧ ψ ⟨⟨n, e, i⟩, x⟩ = z := by
  obtain ⟨p, rfl⟩ := h.isQuotientMap.surjective z
  obtain ⟨q, -, hpq, hq⟩ := exists_isReduced p
  rw [h.eq_of_isMarkedFace hpq, h.mem_boundary_iff, not_or] at hz
  refine ⟨_, _, _, _, fun j => ?_, (h.eq_of_isMarkedFace hpq).symm⟩
  by_cases hj : j = q.1.2.2
  · subst hj
    exact ⟨unitInterval.pos_iff_ne_zero.2 hz.1, unitInterval.lt_one_iff_ne_one.2 hz.2⟩
  · exact hq j hj

/-- The vertices of the bundle are the starts of the oriented edges. -/
theorem image_vertices :
    ψ '' {p | ∀ j, p.2 j = 0 ∨ p.2 j = 1} = range fun a : K.End => ψ a.point := by
  ext z
  constructor
  · rintro ⟨⟨⟨n, e, i⟩, x⟩, hx, rfl⟩
    have hx' : ∀ j, ∃ b, endPoint b = x j := fun j =>
      (hx j).elim (fun hj => ⟨false, hj.symm⟩) fun hj => ⟨true, hj.symm⟩
    choose c hc using hx'
    obtain rfl : corner c = x := funext hc
    exact ⟨_, (h.eq_of_isMarkedFace (isMarkedFace_corner e c i)).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a.point, fun _ => (MarkedPoint.exists_height_eq_iff (p := a.point)).1 ⟨a.2, rfl⟩, rfl⟩

theorem injective_point : Injective fun a : K.End => ψ a.point := fun a b hab => by
  have hr : ∀ a : K.End, K.IsReduced a.point := fun a j hj =>
    (hj (Subsingleton.elim (α := Fin 1) _ _)).elim
  have := h.eq_of_isReduced (hr a) (hr b) hab
  have h1 : a.1 = b.1 := by
    simpa [End.point] using congrArg (fun p : K.MarkedPoint => p.1) this
  exact Prod.ext h1 (StandardCube.endPoint_injective (congrArg MarkedPoint.height this))

/-- The points near the start of an oriented edge are a neighbourhood of it. -/
theorem image_isNear_mem_nhds (a : K.End) : ψ '' {p | p.IsNear a} ∈ 𝓝 (ψ a.point) := by
  refine (h.isOpen_image (fun _ _ hf => hf.isNear_iff) fun c => ?_).mem_nhds
    ⟨a.point, ⟨fun _ => a.2, fun j => ?_, side_self a⟩, rfl⟩
  · simp only [MarkedPoint.IsNear, ofPred_exists]
    exact isOpen_iUnion fun d => (isOpen_isNearCorner d).inter isOpen_const
  · simp [End.point]

variable {ι : N → X} (hι : ∀ p : K.MarkedPoint, ι (ψ p) = K.map p.1.2.1 p.2)

include hι

/-- Two points off the boundary with one image are a point of a cube with two marked
coordinates. -/
theorem exists_eq_of_eq {z w : N} (hz : z ∉ boundary ψ) (hw : w ∉ boundary ψ) (hzw : ι z = ι w) :
    ∃ (n : ℕ) (e : K.cell n) (i j : Fin n) (x : Cube n), IsInterior x ∧
      ψ ⟨⟨n, e, i⟩, x⟩ = z ∧ ψ ⟨⟨n, e, j⟩, x⟩ = w := by
  obtain ⟨n, e, i, x, hx, rfl⟩ := h.exists_isInterior hz
  obtain ⟨m, e', j, y, hy, rfl⟩ := h.exists_isInterior hw
  rw [hι, hι] at hzw
  have := K.eq_of_interior_eq hx hy hzw
  simp only [Sigma.mk.injEq] at this
  obtain ⟨rfl, this⟩ := this
  simp only [heq_eq_eq, Prod.mk.injEq] at this
  obtain ⟨rfl, rfl⟩ := this
  exact ⟨n, e, i, j, x, hx, rfl, rfl⟩

/-- Near the starts of two edges that are not adjacent the immersion has no double points. -/
theorem exists_injOn (hK : K.IsNonpositivelyCurved) {a b : K.End} (hne : a ≠ b)
    (hab : ¬K.Adjacent a b) : ∃ U ∈ 𝓝 (ψ a.point), ∃ V ∈ 𝓝 (ψ b.point), Disjoint U V ∧
      InjOn ι ((U ∪ V) \ boundary ψ) := by
  have hmem : ∀ {a : K.End} {p : K.MarkedPoint}, ψ p ∈ ψ '' {p | p.IsNear a} ↔ p.IsNear a :=
    h.mem_image_iff fun _ _ hf => hf.isNear_iff
  refine ⟨_, h.image_isNear_mem_nhds a, _, h.image_isNear_mem_nhds b, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨p, ⟨c, hc, rfl⟩, rfl⟩ hb
    obtain ⟨c', hc', rfl⟩ := hmem.1 hb
    exact hne (hc.eq hc' ▸ rfl)
  · rintro z ⟨hz, hz'⟩ w ⟨hw, hw'⟩ hzw
    obtain ⟨n, e, i, j, x, hx, rfl, rfl⟩ := h.exists_eq_of_eq hι hz' hw' hzw
    simp only [mem_union, hmem] at hz hw
    obtain ⟨c, hc, hci⟩ : ∃ c, IsNearCorner c x ∧ (K.side e c i = a ∨ K.side e c i = b) :=
      hz.elim (fun ⟨c, hc, h⟩ => ⟨c, hc, Or.inl h⟩) fun ⟨c, hc, h⟩ => ⟨c, hc, Or.inr h⟩
    obtain ⟨c', hc', hcj⟩ : ∃ c, IsNearCorner c x ∧ (K.side e c j = a ∨ K.side e c j = b) :=
      hw.elim (fun ⟨c, hc, h⟩ => ⟨c, hc, Or.inl h⟩) fun ⟨c, hc, h⟩ => ⟨c, hc, Or.inr h⟩
    obtain rfl := hc.eq hc'
    by_contra hij
    have hadj := Labelling.adjacent_side hK e c fun h : i = j => hij (by rw [h])
    rcases hci with hi | hi <;> rcases hcj with hj | hj <;> rw [hi, hj] at hadj
    · exact hadj.1 rfl
    · exact hab hadj
    · exact hab hadj.symm
    · exact hadj.1 rfl

/-- Near the starts of two adjacent edges the immersion has double points. -/
theorem not_injOn {a b : K.End} (hab : K.Adjacent a b) {U V : Set N} (hU : U ∈ 𝓝 (ψ a.point))
    (hV : V ∈ 𝓝 (ψ b.point)) (hUV : Disjoint U V) : ¬InjOn ι ((U ∪ V) \ boundary ψ) := by
  intro hinj
  obtain ⟨e, c, i, j, hij, rfl, rfl⟩ := hab.exists_sides
  rw [← h.eq_of_isMarkedFace (isMarkedFace_corner e c _)] at hU hV
  -- the diagonal of the square that starts at the corner
  let x : unitInterval → Cube 2 := fun t k => turn (c k) t
  have hx : Continuous x := continuous_pi fun k => continuous_turn _
  have hx0 : x 0 = corner c := funext fun k => by
    change turn (c k) (endPoint false) = endPoint (c k)
    rw [turn_endPoint, Bool.xor_false]
  have hb : ∀ k t, 0 < t → t < 1 → ψ ⟨⟨2, e, k⟩, x t⟩ ∉ boundary ψ := fun k t h0 h1 => by
    rw [h.mem_boundary_iff, not_or]
    have := turn_mem_Ioo (c k) (t := t) ⟨h0, h1⟩
    exact ⟨unitInterval.pos_iff_ne_zero.1 this.1, unitInterval.lt_one_iff_ne_one.1 this.2⟩
  have hγ : ∀ k, Filter.Tendsto (fun t => ψ ⟨⟨2, e, k⟩, x t⟩) (𝓝[>] 0)
      (𝓝 (ψ ⟨⟨2, e, k⟩, corner c⟩)) := fun k =>
    hx0 ▸ (((h.continuous_mk ⟨2, e, k⟩).comp hx).tendsto 0).mono_left nhdsWithin_le_nhds
  have : (𝓝[>] (0 : unitInterval)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
  have h01 : ∀ᶠ t in 𝓝[>] (0 : unitInterval), 0 < t ∧ t < 1 :=
    Filter.Eventually.and self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
  obtain ⟨t, htU, htV, h0, h1⟩ := (((hγ i).eventually_mem hU).and
    (((hγ j).eventually_mem hV).and h01)).exists
  refine Set.disjoint_left.1 hUV htU ?_
  rw [hinj ⟨Or.inl htU, hb i t h0 h1⟩ ⟨Or.inr htV, hb j t h0 h1⟩ (by rw [hι, hι])]
  exact htV

/-- The hyperplanes of two adjacent edges have a double point. -/
theorem exists_ne_of_adjacent {a b : K.End} (hab : K.Adjacent a b) :
    ∃ p q : K.MarkedPoint, p.height = half ∧ q.height = half ∧
      ψ p ∈ connectedComponent (ψ a.point) ∧ ψ q ∈ connectedComponent (ψ b.point) ∧ ψ p ≠ ψ q ∧
        ι (ψ p) = ι (ψ q) := by
  obtain ⟨e, c, i, j, hij, rfl, rfl⟩ := hab.exists_sides
  refine ⟨⟨⟨2, e, i⟩, fun _ => half⟩, ⟨⟨2, e, j⟩, fun _ => half⟩, rfl, rfl, ?_, ?_,
    fun hne => hij ?_, by rw [hι, hι]⟩
  · rw [← h.connectedComponent_eq_point e i _ c]
    exact mem_connectedComponent
  · rw [← h.connectedComponent_eq_point e j _ c]
    exact mem_connectedComponent
  · have hr : ∀ k, K.IsReduced ⟨⟨2, e, k⟩, fun _ => half⟩ := fun k _ _ => by norm_num [half]
    simpa using h.eq_of_isReduced (hr i) (hr j) hne

/-- A double point of the hyperplanes comes from two adjacent edges. -/
theorem exists_adjacent_of_ne (hK : K.IsNonpositivelyCurved) {p q : K.MarkedPoint}
    (hp : p.height = half) (hq : q.height = half) (hne : ψ p ≠ ψ q) (hpq : ι (ψ p) = ι (ψ q)) :
    ∃ a b, K.Adjacent a b ∧ connectedComponent (ψ a.point) = connectedComponent (ψ p) ∧
      connectedComponent (ψ b.point) = connectedComponent (ψ q) := by
  obtain ⟨n, e, i, j, x, -, hi, hj⟩ := h.exists_eq_of_eq hι (h.not_mem_boundary_of_height hp)
    (h.not_mem_boundary_of_height hq) hpq
  refine ⟨_, _, Labelling.adjacent_side hK e (fun _ => false) (i := i) (j := j) ?_, ?_, ?_⟩
  · rintro rfl
    exact hne (hi.symm.trans hj)
  · rw [← hi, ← h.connectedComponent_eq_point]
  · rw [← hj, ← h.connectedComponent_eq_point]

/-- The immersion is an embedding of a closed set off the boundary when it is injective there. -/
theorem isEmbedding_domRestrict_iff {S : Set N} (hS : IsClosed S)
    (hSB : ∀ z ∈ S, z ∉ boundary ψ) : IsEmbedding (S.domRestrict ι) ↔ InjOn ι S := by
  refine ⟨fun hi => injOn_iff_injective.2 hi.injective, fun hi => ?_⟩
  have hc : Continuous ι := h.isQuotientMap.continuous_iff.2 (continuous_sigma fun c =>
    (K.map c.2.1).continuous.congr fun x => (hι ⟨c, x⟩).symm)
  refine (IsClosedEmbedding.of_continuous_injective_isClosedMap (hc.comp continuous_subtype_val)
    (injOn_iff_injective.1 hi) fun D hD => ?_).isEmbedding
  rw [image_comp]
  refine K.isClosed_of_preimage _ fun n e => ?_
  set C : Set N := Subtype.val '' D
  have hC : IsClosed C := hS.isClosedMap_subtype_val _ hD
  have : K.map e ⁻¹' (ι '' C) = ⋃ i, {x | ψ ⟨⟨n, e, i⟩, x⟩ ∈ C} := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨z, hz, hzx⟩
      obtain ⟨m, e', j, y, hy, rfl⟩ := h.exists_isInterior
        (hSB z (Subtype.coe_image_subset S D hz))
      obtain ⟨k, φ, e'', w, hw, rfl, hφ⟩ := K.exists_rep e x
      have := K.eq_of_interior_eq hw hy ((hφ w).symm.trans (hzx.symm.trans (hι _)))
      simp only [Sigma.mk.injEq] at this
      obtain ⟨rfl, this⟩ := this
      simp only [heq_eq_eq, Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      refine ⟨φ.free j, ?_⟩
      change ψ _ ∈ C
      rwa [h.eq_of_isMarkedFace (q := ⟨⟨k, e'', j⟩, w⟩) ⟨φ, hφ, rfl, rfl⟩]
    · rintro ⟨i, hi⟩
      exact ⟨_, hi, hι _⟩
  rw [this]
  exact isClosed_iUnion_of_finite fun i => hC.preimage (h.continuous_mk ⟨n, e, i⟩)

end IsHyperplaneBundle

/-- **Special cube complexes by their hyperplanes as immersed subspaces.**  A cube with a marked
coordinate `c.2.2` contains the midcube where this coordinate is `1 / 2`.  The relation `r` glues
these cubes along the facets that meet the midcubes.  Their quotient `N = Quot r` is the interval
bundle over the hyperplanes, with the immersion `ι` into `X`; the hyperplanes form the subspace `Y`,
the boundary of the bundle is `B`, its vertices are `V`, and the single hyperplanes are the parts of
`Y` in the components of `N`.  The complex is special exactly when it is nonpositively curved and
1. `N` is a product bundle over `Y`: all hyperplanes are two-sided;
2. `ι` is injective on each hyperplane: no hyperplane intersects itself;
3. no hyperplane directly osculates itself: there are no distinct vertices in one component of `B`
   with one image and with neighbourhoods on which `ι` is injective off the boundary;
4. no two distinct hyperplanes inter-osculate, that is, meet and also have such a pair of vertices,
   one on each side. -/
theorem isSpecial_iff_hyperplaneBundle
    {r : (Σ c : (Σ n, K.cell n × Fin n), Cube c.1) → (Σ c : (Σ n, K.cell n × Fin n), Cube c.1) →
      Prop}
    (hr : ∀ p q, r p q ↔ ∃ (n : ℕ) (e : K.cell (n + 1)) (j : Fin (n + 1)) (b : Bool)
      (e' : K.cell n) (σ : CubeIsometry n),
        (∀ x, K.map e (faceInclusion j b x) = K.map e' (σ.apply x)) ∧ ∃ i x,
          p = ⟨⟨n + 1, e, j.succAbove (σ.perm i)⟩, faceInclusion j b x⟩ ∧
          q = ⟨⟨n, e', i⟩, σ.apply x⟩)
    {ι : Quot r → X} (hι : ∀ c x, ι (Quot.mk r ⟨c, x⟩) = K.map c.2.1 x)
    {Y B V : Set (Quot r)} (hY : Y = Quot.mk r '' {p | (p.2 p.1.2.2 : ℝ) = 1 / 2})
    (hB : B = Quot.mk r '' {p | p.2 p.1.2.2 = 0 ∨ p.2 p.1.2.2 = 1})
    (hV : V = Quot.mk r '' {p | ∀ j, p.2 j = 0 ∨ p.2 j = 1}) :
    K.IsSpecial ↔ K.IsNonpositivelyCurved ∧
      (∃ h : Quot r ≃ₜ Y × unitInterval, ∀ c x y, (∀ j ≠ c.2.2, x j = y j) →
        (y c.2.2 : ℝ) = 1 / 2 → (h (Quot.mk r ⟨c, x⟩)).1 = Quot.mk r ⟨c, y⟩) ∧
      (∀ z, InjOn ι (Y ∩ connectedComponent z)) ∧
      (¬∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧ y ∈ connectedComponentIn B x ∧ ι x = ι y ∧
        ∃ U ∈ 𝓝 x, ∃ W ∈ 𝓝 y, Disjoint U W ∧ InjOn ι ((U ∪ W) \ B)) ∧
      ¬∃ x ∈ V, ∃ y ∈ V, y ∉ connectedComponent x ∧
        ¬IsEmbedding ((Y ∩ (connectedComponent x ∪ connectedComponent y)).domRestrict ι) ∧
        ι x = ι y ∧ ∃ U ∈ 𝓝 x, ∃ W ∈ 𝓝 y, Disjoint U W ∧ InjOn ι ((U ∪ W) \ B) := by
  obtain rfl : r = K.IsGlued := funext fun p => funext fun q => propext (hr p q)
  replace hι : ∀ p, ι (Quot.mk _ p) = K.map p.1.2.1 p.2 := fun p => hι p.1 p.2
  generalize hψ : Quot.mk K.IsGlued = ψ at *
  have h : IsHyperplaneBundle ψ := ⟨hψ ▸ isQuotientMap_quot_mk, fun p q => hψ ▸ Quot.eq⟩
  have hhalf : ∀ {t : unitInterval}, (t : ℝ) = 1 / 2 ↔ t = half :=
    ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  obtain rfl : Y = ψ '' {p : K.MarkedPoint | p.height = half} := by
    rw [hY]
    exact congrArg (ψ '' ·) (Set.ext fun p => hhalf)
  change B = IsHyperplaneBundle.boundary ψ at hB
  subst hB
  rw [h.image_vertices] at hV
  subst hV
  simp only [exists_range_iff]
  refine and_congr_right fun hK => and_congr ⟨fun h2 => ?_, fun ⟨e, he⟩ => ?_⟩ ?_
  · obtain ⟨e, he⟩ := h.exists_homeomorph h2
    refine ⟨e, fun c x y hxy hy => (he _).trans (congrArg ψ ?_)⟩
    exact congrArg (Sigma.mk c) (update_eq_iff.2 ⟨(hhalf.1 hy).symm, hxy⟩)
  · exact h.hyperplanesTwoSided e fun p => he p.1 p.2 _ (fun j hj => (update_of_ne hj _ _).symm)
      (hhalf.2 (p.height_move half))
  have hSI : ¬K.HasSelfIntersection ↔
      ∀ z, InjOn ι (ψ '' {p : K.MarkedPoint | p.height = half} ∩ connectedComponent z) := by
    constructor
    · rintro hn z _ ⟨⟨p, hp, rfl⟩, hpz⟩ _ ⟨⟨q, hq, rfl⟩, hqz⟩ hpq
      by_contra hne
      obtain ⟨a, b, hab, ha, hb⟩ := h.exists_adjacent_of_ne hι hK hp hq hne hpq
      refine hn ⟨a, b, hab, h.mem_connectedComponent_iff.1 ?_⟩
      rw [ha, ← connectedComponent_eq hpz, connectedComponent_eq hqz, ← hb]
      exact mem_connectedComponent
    · rintro hi ⟨a, b, hab, hs⟩
      obtain ⟨p, q, hp, hq, hpa, hqb, hne, hpq⟩ := h.exists_ne_of_adjacent hι hab
      rw [← connectedComponent_eq (h.mem_connectedComponent_iff.2 hs)] at hqb
      exact hne (hi _ ⟨⟨p, hp, rfl⟩, hpa⟩ ⟨⟨q, hq, rfl⟩, hqb⟩ hpq)
  rw [hSI]
  refine and_congr_right fun hinj => and_congr (not_congr ⟨?_, ?_⟩) (not_congr ⟨?_, ?_⟩)
  · rintro ⟨a, b, hab, ho, hp, hadj⟩
    exact ⟨a, b, h.injective_point.ne hab, h.mem_connectedComponentIn_iff.2 hp,
      (hι a.point).trans (ho.trans (hι b.point).symm), h.exists_injOn hι hK hab hadj⟩
  · rintro ⟨a, b, hab, hp, ho, U, hU, W, hW, hUW, hi⟩
    exact ⟨a, b, fun h' => hab (h' ▸ rfl), (hι a.point).symm.trans (ho.trans (hι b.point)),
      h.mem_connectedComponentIn_iff.1 hp, fun hadj => h.not_injOn hι hadj hU hW hUW hi⟩
  · rintro ⟨a, b, a', b', hab, ⟨hadj, ha, hb⟩, ho, hn⟩
    refine ⟨a, b, fun h' => hab (h.mem_connectedComponent_iff.1 h'), fun he => ?_,
      (hι a.point).trans (ho.trans (hι b.point).symm),
      h.exists_injOn hι hK (fun h' => hab (h' ▸ Or.inl (.refl _))) hn⟩
    obtain ⟨p, q, hp, hq, hpa, hqb, hne, hpq⟩ := h.exists_ne_of_adjacent hι hadj
    rw [← connectedComponent_eq (h.mem_connectedComponent_iff.2 ha)] at hpa
    rw [← connectedComponent_eq (h.mem_connectedComponent_iff.2 hb)] at hqb
    exact hne (injOn_iff_injective.2 he.injective ⟨⟨p, hp, rfl⟩, Or.inl hpa⟩
      ⟨⟨q, hq, rfl⟩, Or.inr hqb⟩ hpq)
  · rintro ⟨a, b, hab, he, ho, U, hU, W, hW, hUW, hi⟩
    rw [h.isEmbedding_domRestrict_iff hι (h.isClosed_image_half.inter
      (isClosed_connectedComponent.union isClosed_connectedComponent))
      fun z ⟨⟨p, hp, hz⟩, _⟩ => hz ▸ h.not_mem_boundary_of_height hp] at he
    simp only [InjOn, not_forall] at he
    obtain ⟨_, ⟨⟨p, hp, rfl⟩, hpab⟩, _, ⟨⟨q, hq, rfl⟩, hqab⟩, hpq, hne⟩ := he
    obtain ⟨a', b', hadj, ha', hb'⟩ := h.exists_adjacent_of_ne hι hK hp hq hne hpq
    have hs : ∀ {c c' : K.End} {z}, connectedComponent (ψ c'.point) = connectedComponent z →
        z ∈ connectedComponent (ψ c.point) → K.SameHyperplane c c' := fun {c c' z} hc hz =>
      h.mem_connectedComponent_iff.1 (connectedComponent_eq hz ▸ hc ▸ mem_connectedComponent)
    have ho' := (hι a.point).symm.trans (ho.trans (hι b.point))
    have hab' := fun h' => hab (h.mem_connectedComponent_iff.2 h')
    have hn := fun hadj => h.not_injOn hι hadj hU hW hUW hi
    rcases hpab with hpa | hpb <;> rcases hqab with hqa | hqb
    · exact (hne (hinj _ ⟨⟨p, hp, rfl⟩, hpa⟩ ⟨⟨q, hq, rfl⟩, hqa⟩ hpq)).elim
    · exact ⟨a, b, a', b', hab', ⟨hadj, hs ha' hpa, hs hb' hqb⟩, ho', hn⟩
    · exact ⟨a, b, b', a', hab', ⟨hadj.symm, hs hb' hqa, hs ha' hpb⟩, ho', hn⟩
    · exact (hne (hinj _ ⟨⟨p, hp, rfl⟩, hpb⟩ ⟨⟨q, hq, rfl⟩, hqb⟩ hpq)).elim

end CubeComplex
