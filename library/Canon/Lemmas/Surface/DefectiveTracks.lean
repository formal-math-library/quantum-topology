import Canon.Lemmas.Surface.AxisTrack

/-!
# Graphs with one local defect on punctured planes

Two closed graphs in punctured planes, each of which fails one local condition of a train track
and keeps the other conditions.

* The cross: the two axes in the plane without `(±1, 0)` and `(±2, 0)`.  The branches at the
  origin are not tangent to one line.  Each of the four quadrants doubles to the plane without
  two points.
* The horn: the graph of `x ↦ √|x| - 1` in the plane without `(±1, 0)`.  Its tip `(0, -1)` is a
  dead end: two tangent arcs leave it in one direction.  The region below the horn doubles to
  the plane without two points and the one above, where the tip is a cusp, to the plane without
  three points.

## Main results

* `DefectiveTrack.Cross.exists_arcs`, `DefectiveTrack.Cross.eulerCharacteristic_component_neg`
* `DefectiveTrack.Horn.exists_arcs`, `DefectiveTrack.Horn.eulerCharacteristic_component_neg`
-/

open Filter Set Topology

noncomputable section

namespace DefectiveTrack

open AxisTrack Surface.TrackDouble

theorem continuous_coord {A : Finset ℝ} (i : Fin 2) :
    Continuous fun x : punctured A => (x : Plane) i :=
  (EuclideanSpace.proj i).continuous.comp continuous_subtype_val

theorem startsIn_of_forall {A : Finset ℝ} {R : Set (punctured A)} {x : punctured A} {v : Plane}
    (h : ∀ t : ℝ, 0 < t → ∀ y : punctured A, (y : Plane) = x + t • v → y ∈ R) :
    StartsIn (x, v) R := by
  filter_upwards [eventually_mem x v, self_mem_nhdsWithin] with t hm ht
  rw [coe_ray x v t hm]
  exact h t ht _ rfl

/-- A component of the complement is recognised as a preconnected open piece that has an open
complement there. -/
theorem component_eq {S : Type*} [TopologicalSpace S] {K R R' : Set S} (hR : IsOpen R)
    (hR' : IsOpen R') (hd : Disjoint R R') (hc : IsPreconnected R) (hsub : R ⊆ Kᶜ)
    (hcov : Kᶜ ⊆ R ∪ R') {x : S} (hx : x ∈ R) : connectedComponentIn Kᶜ x = R :=
  Subset.antisymm
    (isPreconnected_connectedComponentIn.subset_left_of_subset_union hR hR' hd
      ((connectedComponentIn_subset _ _).trans hcov)
      ⟨x, mem_connectedComponentIn (hsub hx), hx⟩)
    (hc.subset_connectedComponentIn hx hsub)

theorem convex_upper : Convex ℝ {q : Plane | 0 < q 1} :=
  convex_halfSpace_gt (f := fun q : Plane => q 1) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0

section Straighten

variable {A : Finset ℝ} {K R Y : Set (punctured A)} (Φ : Plane ≃ₜ Plane)
  (hR : ∀ x : punctured A, x ∈ R ↔ 0 < (Φ x) 1)

include hR in
theorem isPreconnected_of_straighten (hmem : ∀ q : Plane, 0 < q 1 → Φ.symm q ∈ punctured A) :
    IsPreconnected R := by
  refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
  have h : (Subtype.val : punctured A → Plane) '' R = Φ.symm '' {q : Plane | 0 < q 1} := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Φ x, (hR x).1 hx, Φ.symm_apply_apply _⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨Φ.symm p, hmem p hp⟩, (hR _).2 (by simpa using hp), rfl⟩
  exact h.symm ▸ (convex_upper.isPreconnected.image _ Φ.symm.continuous.continuousOn)

include hR in
theorem foot_nonneg (p : CutPoint K R) : 0 ≤ (Φ p.1.1) 1 := by
  have hcl : IsClosed {x : punctured A | 0 ≤ (Φ x) 1} :=
    isClosed_le continuous_const ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp
      (Φ.continuous.comp continuous_subtype_val))
  exact hcl.mem_of_tendsto (tendsto_ray_nhds p.1)
    (p.2.1.mono fun _ h => le_of_lt ((hR _).1 h))

include hR in
/-- The double of a region that straightens to the upper half-plane. -/
theorem eulerCharacteristic_double_of_straighten {T : Set Plane}
    (hT : {q : Plane | q 1 ≠ 0} ⊆ T)
    (hYT : ∀ x : punctured A, x ∈ Y → Φ x ∈ T ∩ {q | 0 ≤ q 1})
    (hTY : ∀ q ∈ T ∩ {q : Plane | 0 ≤ q 1}, ∃ x : punctured A, x ∈ Y ∧ (x : Plane) = Φ.symm q)
    (hK : ∀ x ∈ Y, x ∈ K ↔ (Φ x) 1 = 0) (hfoot : ∀ p : CutPoint K R, p.1.1 ∈ Y)
    (hside : ∀ x : Y, ∃ v, StartsIn ((x : punctured A), v) R ∧
      ((x : punctured A) ∈ R ∨ (x : punctured A) ∈ K ∧ IsTransverse K x v)) :
    AlgebraicTopology.eulerCharacteristic (Double K R) =
      AlgebraicTopology.eulerCharacteristic T := by
  have hmem (q : ↥(T ∩ {q : Plane | 0 ≤ q 1})) : Φ.symm q.1 ∈ punctured A := by
    obtain ⟨x, -, hx⟩ := hTY _ q.2
    exact hx ▸ x.2
  have hmemY (q : ↥(T ∩ {q : Plane | 0 ≤ q 1})) :
      (⟨Φ.symm q.1, hmem q⟩ : punctured A) ∈ Y := by
    obtain ⟨x, hxY, hx⟩ := hTY _ q.2
    obtain rfl : x = ⟨Φ.symm q.1, hmem q⟩ := Subtype.ext hx
    exact hxY
  let e : Y ≃ₜ ↥(T ∩ {q : Plane | 0 ≤ q 1}) :=
    { toFun := fun x => ⟨Φ x.1, hYT x.1 x.2⟩
      invFun := fun q => ⟨⟨Φ.symm q.1, hmem q⟩, hmemY q⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (Φ.symm_apply_apply _))
      right_inv := fun q => Subtype.ext (Φ.apply_symm_apply _)
      continuous_toFun := by exact
        (Φ.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := by exact
        ((Φ.symm.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
  exact AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph (doubleHomeomorphOfModel
    (τ := K) (R := R) (Y := Y)
    (fun x _ W hW => exists_isPreconnected_inter (Φ := Φ) (Ψ := Φ.symm) isOpen_univ
      Φ.continuous.continuousOn Φ.symm.continuous convex_upper
      (fun q _ => Φ.symm_apply_apply q) (fun q _ => Φ.apply_symm_apply q)
      (fun y _ => hR y) trivial hW)
    hfoot hside hT e fun x => hK x.1 x.2)

end Straighten

/-! ### The cross -/

namespace Cross

/-- The removed points of the horizontal axis. -/
abbrev removed : Finset ℝ := {-2, -1, 1, 2}

/-- The punctured plane. -/
abbrev space : TopologicalSpace.Opens Plane := punctured removed

/-- The two axes. -/
def carrier : Set space := {x | (x : Plane) 0 = 0 ∨ (x : Plane) 1 = 0}

theorem mem_space {q : Plane}
    (h : q 1 ≠ 0 ∨ (q 0 ≠ -2 ∧ q 0 ≠ -1 ∧ q 0 ≠ 1 ∧ q 0 ≠ 2)) : q ∈ space := by
  rintro ⟨a, ha, rfl⟩
  simp [pt] at h
  simp at ha
  rcases ha with rfl | rfl | rfl | rfl <;> simp_all

theorem ne_of_mem {x : space} (h : (x : Plane) 1 = 0) :
    (x : Plane) 0 ≠ -2 ∧ (x : Plane) 0 ≠ -1 ∧ (x : Plane) 0 ≠ 1 ∧ (x : Plane) 0 ≠ 2 := by
  have key (a : ℝ) (ha : a ∈ removed) : (x : Plane) 0 ≠ a := fun e =>
    x.2 ⟨a, ha, by ext i; fin_cases i <;> simp [pt, e, h]⟩
  exact ⟨key _ (by simp), key _ (by simp), key _ (by simp), key _ (by simp)⟩

theorem isClosed_carrier : IsClosed carrier :=
  (isClosed_eq (continuous_coord 0) continuous_const).union
    (isClosed_eq (continuous_coord 1) continuous_const)

/-- The crossing point. -/
def origin : space := ⟨pt 0, mem_space (Or.inr (by simp [pt]))⟩

/-- Near the origin four segments leave, near other points two.  Arcs in opposite directions
exist at every point. -/
theorem exists_arcs {x : space} (hx : x ∈ carrier) : ∃ (U : Set space) (n : ℕ)
    (c : Fin n → ℝ → Plane),
      IsOpen U ∧ x ∈ U ∧ U ⊆ (chartAt Plane x).source ∧ U ∩ {origin} ⊆ {x} ∧
      chartAt Plane x '' (carrier ∩ U) = insert (chartAt Plane x x) (⋃ i, c i '' Ioo 0 1) ∧
      (∀ i, c i 0 = chartAt Plane x x ∧ ContDiff ℝ 1 (c i) ∧ (∀ t, deriv (c i) t ≠ 0) ∧
        InjOn (c i) (Icc 0 1)) ∧
      Pairwise (fun i j => Disjoint (c i '' Ioo 0 1) (c j '' Ioo 0 1)) ∧
      (∃ i j, SameRay ℝ (deriv (c i) 0) (-deriv (c j) 0)) ∧
      (x ≠ origin → n = 2) := by
  have hseg (p d : Plane) (t : ℝ) : deriv (fun s : ℝ => p + s • d) t = d := by
    simpa using (((hasDerivAt_id t).smul_const d).const_add p).deriv
  by_cases h0 : (x : Plane) 0 = 0
  · by_cases h1 : (x : Plane) 1 = 0
    · obtain rfl : x = origin := Subtype.ext (by ext i; fin_cases i <;> simp [origin, pt, h0, h1])
      let d : Fin 4 → Plane := ![!₂[1 / 2, 0], !₂[-(1 / 2), 0], !₂[0, 1 / 2], !₂[0, -(1 / 2)]]
      have hd (i : Fin 4) : d i ≠ 0 := fun e => by
        have e0 := congrArg (fun q : Plane => q 0) e
        have e1 := congrArg (fun q : Plane => q 1) e
        fin_cases i <;> simp [d] at e0 e1
      refine ⟨{y | |(y : Plane) 0| < 1 / 2 ∧ |(y : Plane) 1| < 1 / 2}, 4,
        fun i t => pt 0 + t • d i,
        (isOpen_lt (continuous_coord 0).abs continuous_const).inter
          (isOpen_lt (continuous_coord 1).abs continuous_const),
        by simp [origin, pt], by rw [chartAt_source]; exact subset_univ _, inter_subset_right,
        ?_, fun i => ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨0, 1, ?_⟩, fun h => (h rfl).elim⟩
      · ext q
        constructor
        · rintro ⟨y, ⟨hy, hy0, hy1⟩, rfl⟩
          rw [chartAt_apply, chartAt_apply]
          rw [abs_lt] at hy0 hy1
          rcases hy with hy | hy
          · rcases lt_trichotomy ((y : Plane) 1) 0 with h | h | h
            · refine mem_insert_of_mem _ (mem_iUnion.2 ⟨3, -2 * (y : Plane) 1,
                ⟨by linarith, by linarith⟩, ?_⟩)
              ext j; fin_cases j <;> simp [d, pt, hy]; ring
            · refine mem_insert_iff.2 (Or.inl ?_)
              ext j; fin_cases j <;> simp [origin, pt, hy, h]
            · refine mem_insert_of_mem _ (mem_iUnion.2 ⟨2, 2 * (y : Plane) 1,
                ⟨by linarith, by linarith⟩, ?_⟩)
              ext j; fin_cases j <;> simp [d, pt, hy]; ring
          · rcases lt_trichotomy ((y : Plane) 0) 0 with h | h | h
            · refine mem_insert_of_mem _ (mem_iUnion.2 ⟨1, -2 * (y : Plane) 0,
                ⟨by linarith, by linarith⟩, ?_⟩)
              ext j; fin_cases j <;> simp [d, pt, hy]; ring
            · refine mem_insert_iff.2 (Or.inl ?_)
              ext j; fin_cases j <;> simp [origin, pt, hy, h]
            · refine mem_insert_of_mem _ (mem_iUnion.2 ⟨0, 2 * (y : Plane) 0,
                ⟨by linarith, by linarith⟩, ?_⟩)
              ext j; fin_cases j <;> simp [d, pt, hy]; ring
        · intro hq
          rw [chartAt_apply] at hq
          rcases mem_insert_iff.1 hq with rfl | hq
          · exact ⟨origin, ⟨Or.inl (by simp [origin, pt]), by simp [origin, pt]⟩, rfl⟩
          · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hq
            have hb : |(pt 0 + t • d i) 0| < 1 / 2 ∧ |(pt 0 + t • d i) 1| < 1 / 2 := by
              fin_cases i <;> simp [d, pt, abs_mul, abs_of_pos ht.1] <;> linarith [ht.2]
            refine ⟨⟨pt 0 + t • d i, mem_space (Or.inr ?_)⟩, ⟨?_, hb⟩, rfl⟩
            · obtain ⟨hb0, -⟩ := hb
              rw [abs_lt] at hb0
              refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;> linarith
            · fin_cases i
              · exact Or.inr (by simp [d, pt])
              · exact Or.inr (by simp [d, pt])
              · exact Or.inl (by simp [d, pt])
              · exact Or.inl (by simp [d, pt])
      · simp [chartAt_apply, origin]
      · exact contDiff_const.add (contDiff_id.smul contDiff_const)
      · intro t; rw [hseg]; exact hd i
      · intro t _ t' _ h
        exact smul_left_injective ℝ (hd i) (add_left_cancel h)
      · intro i j hij
        refine Set.disjoint_left.2 ?_
        rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', h⟩
        have e0 := congrArg (fun q : Plane => q 0) h
        have e1 := congrArg (fun q : Plane => q 1) h
        fin_cases i <;> fin_cases j <;> simp [d, pt] at e0 e1 hij <;> linarith [ht.1, ht'.1]
      · rw [hseg, hseg]
        rw [show -d 1 = d 0 by ext j; fin_cases j <;> simp [d]]
    · -- a point of the vertical axis
      have hr : 0 < |(x : Plane) 1| := abs_pos.2 h1
      let d : Fin 2 → Plane := ![!₂[0, |(x : Plane) 1|], !₂[0, -|(x : Plane) 1|]]
      have hd (i : Fin 2) : d i ≠ 0 := fun e => by
        have e1 := congrArg (fun q : Plane => q 1) e
        fin_cases i <;> simp [d] at e1 <;> exact h1 e1
      refine ⟨{y | |(y : Plane) 1 - (x : Plane) 1| < |(x : Plane) 1|}, 2,
        fun i t => (x : Plane) + t • d i,
        isOpen_lt ((continuous_coord 1).sub continuous_const).abs continuous_const,
        by simp [hr], by rw [chartAt_source]; exact subset_univ _, ?_,
        ?_, fun i => ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨0, 1, ?_⟩, fun _ => rfl⟩
      · rintro y ⟨hy, rfl⟩
        simp [origin, pt] at hy
      · ext q
        constructor
        · rintro ⟨y, ⟨hy, hy1⟩, rfl⟩
          rw [chartAt_apply, chartAt_apply]
          have hy1' : |(y : Plane) 1 - (x : Plane) 1| < |(x : Plane) 1| := hy1
          have hy0 : (y : Plane) 0 = 0 := hy.resolve_right fun e => by
            rw [e, zero_sub, abs_neg] at hy1'
            exact lt_irrefl _ hy1'
          rcases lt_trichotomy ((y : Plane) 1) ((x : Plane) 1) with h | h | h
          · refine mem_insert_of_mem _ (mem_iUnion.2
              ⟨1, ((x : Plane) 1 - (y : Plane) 1) / |(x : Plane) 1|, ?_, ?_⟩)
            · rw [abs_of_neg (sub_neg.2 h)] at hy1'
              exact ⟨div_pos (by linarith) hr, by rw [div_lt_one hr]; linarith⟩
            · ext j; fin_cases j <;> simp [d, h0, hy0]; field_simp; ring
          · refine mem_insert_iff.2 (Or.inl ?_)
            ext j; fin_cases j <;> simp [h0, hy0, h]
          · refine mem_insert_of_mem _ (mem_iUnion.2
              ⟨0, ((y : Plane) 1 - (x : Plane) 1) / |(x : Plane) 1|, ?_, ?_⟩)
            · rw [abs_of_pos (sub_pos.2 h)] at hy1'
              exact ⟨div_pos (by linarith) hr, by rw [div_lt_one hr]; linarith⟩
            · ext j; fin_cases j <;> simp [d, h0, hy0]; field_simp; ring
        · intro hq
          rw [chartAt_apply] at hq
          rcases mem_insert_iff.1 hq with rfl | hq
          · exact ⟨x, ⟨hx, by simp [hr]⟩, rfl⟩
          · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hq
            have hb : |((x : Plane) + t • d i) 1 - (x : Plane) 1| < |(x : Plane) 1| := by
              fin_cases i <;> simp [d, abs_mul, abs_of_pos ht.1] <;> nlinarith [ht.2]
            refine ⟨⟨(x : Plane) + t • d i, mem_space (Or.inl fun e => ?_)⟩, ⟨?_, hb⟩, rfl⟩
            · rw [e, zero_sub, abs_neg] at hb
              exact lt_irrefl _ hb
            · refine Or.inl ?_
              fin_cases i <;> simp [d, h0]
      · simp [chartAt_apply]
      · exact contDiff_const.add (contDiff_id.smul contDiff_const)
      · intro t; rw [hseg]; exact hd i
      · intro t _ t' _ h
        exact smul_left_injective ℝ (hd i) (add_left_cancel h)
      · intro i j hij
        refine Set.disjoint_left.2 ?_
        rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', h⟩
        have e1 := congrArg (fun q : Plane => q 1) h
        fin_cases i <;> fin_cases j <;> simp [d] at e1 hij <;> nlinarith [ht.1, ht'.1]
      · rw [hseg, hseg]
        rw [show -d 1 = d 0 by ext j; fin_cases j <;> simp [d]]
  · -- a point of the horizontal axis
    have h1 : (x : Plane) 1 = 0 := hx.resolve_left h0
    obtain ⟨U, c, g1, g2, g3, g4, g5, g6, g7, g8⟩ := exists_arcs_of_graph (K := carrier)
      (g := fun _ => 0) contDiff_const
      ((isOpen_ne_fun (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).inter
        space.isOpen : IsOpen ({q : Plane | q 0 ≠ 0} ∩ (space : Set Plane)))
      inter_subset_right
      (fun y hy => ⟨fun h => h.resolve_left hy.1, Or.inr⟩) (x := x) ⟨h0, x.2⟩ hx
    refine ⟨U, 2, c, g1, g2, g3, ?_, g5,
      fun i => ⟨(g6 i).1, (g6 i).2.1, (g6 i).2.2.1, (g6 i).2.2.2.1⟩, g7, g8, fun _ => rfl⟩
    rintro y ⟨hy, rfl⟩
    exact absurd (show (origin : Plane) 0 = 0 by simp [origin, pt]) (g4 hy).1

/-- The coordinates that straighten the quadrant with signs `ρ`, `σ` to the upper half-plane. -/
def straighten (ρ σ : ℝ) (hρ : ρ * ρ = 1) (hσ : σ * σ = 1) : Plane ≃ₜ Plane where
  toFun q := !₂[σ * q 1 - ρ * q 0, min (σ * q 1) (ρ * q 0)]
  invFun q := !₂[ρ * (q 1 + max (-q 0) 0), σ * (q 1 + max (q 0) 0)]
  left_inv q := by
    have h0 : ρ * (ρ * q 0) = q 0 := by rw [← mul_assoc, hρ, one_mul]
    have h1 : σ * (σ * q 1) = q 1 := by rw [← mul_assoc, hσ, one_mul]
    ext i
    rcases le_total (σ * q 1) (ρ * q 0) with h | h <;> fin_cases i <;>
      simp [h, sub_nonneg.2, sub_nonpos.2, h0, h1]
  right_inv q := by
    have h0 (a : ℝ) : ρ * (ρ * a) = a := by rw [← mul_assoc, hρ, one_mul]
    have h1 (a : ℝ) : σ * (σ * a) = a := by rw [← mul_assoc, hσ, one_mul]
    ext i
    rcases le_total (q 0) 0 with h | h <;> fin_cases i <;>
      simp [h, h0, h1]
  continuous_toFun := continuous_vec₂
    ((continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous).sub
      (continuous_const.mul (EuclideanSpace.proj (0 : Fin 2)).continuous))
    ((continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous).min
      (continuous_const.mul (EuclideanSpace.proj (0 : Fin 2)).continuous))
  continuous_invFun := continuous_vec₂
    (continuous_const.mul ((EuclideanSpace.proj (1 : Fin 2)).continuous.add
      ((EuclideanSpace.proj (0 : Fin 2)).continuous.neg.max continuous_const)))
    (continuous_const.mul ((EuclideanSpace.proj (1 : Fin 2)).continuous.add
      ((EuclideanSpace.proj (0 : Fin 2)).continuous.max continuous_const)))

/-- The open quadrant with the signs `ρ`, `σ`. -/
def quadrant (ρ σ : ℝ) : Set space := {x | 0 < ρ * (x : Plane) 0 ∧ 0 < σ * (x : Plane) 1}

theorem isOpen_quadrant (ρ σ : ℝ) : IsOpen (quadrant ρ σ) :=
  (isOpen_lt continuous_const (continuous_const.mul (continuous_coord 0))).inter
    (isOpen_lt continuous_const (continuous_const.mul (continuous_coord 1)))

theorem mem_quadrant_iff {ρ σ : ℝ} (hρ : ρ * ρ = 1) (hσ : σ * σ = 1) (x : space) :
    x ∈ quadrant ρ σ ↔ 0 < (straighten ρ σ hρ hσ x) 1 := by
  simp [quadrant, straighten, and_comm]

theorem abs_eq_one {ρ : ℝ} (hρ : ρ * ρ = 1) : ρ = 1 ∨ ρ = -1 := mul_self_eq_one_iff.1 hρ

theorem symm_mem_space {ρ σ : ℝ} (hρ : ρ * ρ = 1) (hσ : σ * σ = 1) {q : Plane} (hq : 0 ≤ q 1)
    (h : q 1 ≠ 0 ∨ (q 0 ≠ -2 ∧ q 0 ≠ -1)) : (straighten ρ σ hρ hσ).symm q ∈ space := by
  by_cases hz : ((straighten ρ σ hρ hσ).symm q) 1 = 0
  · refine mem_space (Or.inr ?_)
    have hz' : q 1 + max (q 0) 0 = 0 := by
      rcases abs_eq_one hσ with rfl | rfl <;> simp [straighten] at hz <;> linarith
    have hw : q 1 = 0 := by linarith [le_max_right (q 0) 0]
    have hu : q 0 ≤ 0 := by linarith [le_max_left (q 0) 0]
    obtain ⟨h2, h1⟩ := h.resolve_left fun e => e hw
    rcases abs_eq_one hρ with rfl | rfl <;>
      simp [straighten, hw, max_eq_left (neg_nonneg.2 hu)] <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;>
        first
          | linarith
          | exact h1 (by linarith)
          | exact h2 (by linarith)
  · exact mem_space (Or.inl hz)

theorem eulerCharacteristic_quadrant {ρ σ : ℝ} (hρ : ρ * ρ = 1) (hσ : σ * σ = 1) :
    AlgebraicTopology.eulerCharacteristic (Double carrier (quadrant ρ σ)) = -1 := by
  rw [eulerCharacteristic_double_of_straighten (straighten ρ σ hρ hσ) (mem_quadrant_iff hρ hσ)
    (Y := {x : space | 0 ≤ ρ * (x : Plane) 0 ∧ 0 ≤ σ * (x : Plane) 1})
    (T := {q : Plane | q 1 ≠ 0 ∨ (q 0 ≠ -2 ∧ q 0 ≠ -1)}) (fun q h => Or.inl h)]
  · exact eulerCharacteristic_twicePunctured (by norm_num) fun _ => Iff.rfl
  · intro x hx
    refine ⟨?_, by simpa [straighten, and_comm] using hx⟩
    by_cases h : (straighten ρ σ hρ hσ x) 1 = 0
    · refine Or.inr ⟨fun e => ?_, fun e => ?_⟩ <;>
      · have hb := (straighten ρ σ hρ hσ).symm_apply_apply (x : Plane)
        have h1 := congrArg (fun p : Plane => p 1) hb
        have h0 := congrArg (fun p : Plane => p 0) hb
        simp only [straighten, Homeomorph.homeomorph_mk_coe_symm] at h0 h1
        simp [straighten] at h e
        simp [h, e] at h0 h1
        obtain ⟨n1, n2, n3, n4⟩ := ne_of_mem (x := x) h1.symm
        rcases abs_eq_one hρ with rfl | rfl <;>
          first
            | exact n1 (by linarith)
            | exact n2 (by linarith)
            | exact n3 (by linarith)
            | exact n4 (by linarith)
    · exact Or.inl h
  · rintro q ⟨hq, hq1⟩
    refine ⟨⟨_, symm_mem_space hρ hσ hq1 hq⟩, ?_, rfl⟩
    have hq1' : 0 ≤ q 1 := hq1
    have hr : ρ * (ρ * (q 1 + max (-q 0) 0)) = q 1 + max (-q 0) 0 := by
      rw [← mul_assoc, hρ, one_mul]
    have hs : σ * (σ * (q 1 + max (q 0) 0)) = q 1 + max (q 0) 0 := by
      rw [← mul_assoc, hσ, one_mul]
    constructor
    · simp [straighten, hr]; positivity
    · simp [straighten, hs]; positivity
  · intro x hx
    have hr : ρ ≠ 0 := left_ne_zero_of_mul (hρ ▸ one_ne_zero)
    have hs : σ ≠ 0 := left_ne_zero_of_mul (hσ ▸ one_ne_zero)
    obtain ⟨ha, hb⟩ := hx
    constructor
    · rintro (h | h) <;> simp [straighten, h, ha, hb]
    · intro h
      simp only [straighten, Homeomorph.homeomorph_mk_coe] at h
      simp at h
      rcases le_total (σ * (x : Plane) 1) (ρ * (x : Plane) 0) with h' | h'
      · rw [min_eq_left h'] at h
        exact Or.inr ((mul_eq_zero.1 h).resolve_left hs)
      · rw [min_eq_right h'] at h
        exact Or.inl ((mul_eq_zero.1 h).resolve_left hr)
  · intro p
    have := foot_nonneg (straighten ρ σ hρ hσ) (mem_quadrant_iff hρ hσ) p
    simpa [straighten, and_comm] using this
  · rintro ⟨x, ha, hb⟩
    refine ⟨!₂[ρ, σ], startsIn_of_forall fun t ht y hy => ⟨?_, ?_⟩, ?_⟩
    · rw [hy]
      simp [mul_add, mul_left_comm ρ t, hρ]
      linarith
    · rw [hy]
      simp [mul_add, mul_left_comm σ t, hσ]
      linarith
    · by_cases hin : x ∈ quadrant ρ σ
      · exact Or.inl hin
      refine Or.inr ⟨?_, ?_⟩
      · by_contra hK
        refine hin ⟨lt_of_le_of_ne ha (Ne.symm (mul_ne_zero ?_ fun e => hK (Or.inl e))),
          lt_of_le_of_ne hb (Ne.symm (mul_ne_zero ?_ fun e => hK (Or.inr e)))⟩
        · exact left_ne_zero_of_mul (hρ ▸ one_ne_zero)
        · exact left_ne_zero_of_mul (hσ ▸ one_ne_zero)
      · let m : ℝ → ℝ := fun z => if z = 0 then 1 else |z|
        have hm (z : ℝ) : 0 < m z := by by_cases h : z = 0 <;> simp [m, h]
        refine isTransverse_of_forall
          (ε := min (1 / 2) (min (m ((x : Plane) 0) / 4) (m ((x : Plane) 1) / 4)))
          (lt_min (by norm_num) (lt_min (by have := hm ((x : Plane) 0); positivity)
            (by have := hm ((x : Plane) 1); positivity))) fun t ht htε w hw y hy e => ?_
        simp only [lt_min_iff] at htε hw
        have hno (i : Fin 2) (s : ℝ) (hs : |s| = 1) (hws : |w i - s| < 1 / 2)
            (hti : |t| < m ((x : Plane) i) / 4) : (x : Plane) i + t * w i ≠ 0 := by
          rw [abs_lt] at hws
          have hwi : 1 / 2 < |w i| ∧ |w i| < 3 / 2 := by
            rcases (abs_eq zero_le_one).1 hs with rfl | rfl
            · rw [abs_of_pos (by linarith)]; constructor <;> linarith
            · rw [abs_of_neg (by linarith)]; constructor <;> linarith
          intro e0
          by_cases hxi : (x : Plane) i = 0
          · rw [hxi, zero_add, mul_eq_zero] at e0
            rcases e0 with e0 | e0
            · exact ht e0
            · rw [e0, abs_zero] at hwi; linarith [hwi.1]
          · have habs : |(x : Plane) i| = |t| * |w i| := by
              rw [← abs_mul, eq_neg_of_add_eq_zero_left e0, abs_neg]
            simp [m, hxi] at hti
            nlinarith [abs_nonneg t, abs_nonneg (w i)]
        have hd (i : Fin 2) : |w i - (!₂[ρ, σ] : Plane) i| < 1 / 2 := by
          have := PiLp.norm_apply_le (w - (!₂[ρ, σ] : Plane)) i
          rw [dist_eq_norm] at hw
          simp only [PiLp.sub_apply, Real.norm_eq_abs] at this
          linarith [hw.1]
        rcases hy with hy | hy <;> rw [e] at hy <;> simp at hy
        · exact hno 0 ρ (by rcases abs_eq_one hρ with rfl | rfl <;> simp)
            (by simpa using hd 0) htε.2.1 hy
        · exact hno 1 σ (by rcases abs_eq_one hσ with rfl | rfl <;> simp)
            (by simpa using hd 1) htε.2.2 hy

theorem exists_quadrant {x : space} (hx : x ∉ carrier) :
    ∃ ρ σ : ℝ, ρ * ρ = 1 ∧ σ * σ = 1 ∧ x ∈ quadrant ρ σ := by
  simp only [carrier, mem_ofPred_eq, not_or] at hx
  rcases lt_or_gt_of_ne hx.1 with h | h <;> rcases lt_or_gt_of_ne hx.2 with h' | h'
  · exact ⟨-1, -1, by norm_num, by norm_num, by simp [quadrant, h, h']⟩
  · exact ⟨-1, 1, by norm_num, by norm_num, by simp [quadrant, h, h']⟩
  · exact ⟨1, -1, by norm_num, by norm_num, by simp [quadrant, h, h']⟩
  · exact ⟨1, 1, by norm_num, by norm_num, by simp [quadrant, h, h']⟩

/-- The double of every component of the complement has negative Euler characteristic. -/
theorem eulerCharacteristic_component_neg {x : space} (hx : x ∉ carrier) :
    AlgebraicTopology.eulerCharacteristic
      (Double carrier (connectedComponentIn carrierᶜ x)) < 0 := by
  obtain ⟨ρ, σ, hρ, hσ, hxq⟩ := exists_quadrant hx
  rw [component_eq (isOpen_quadrant ρ σ)
    (((isOpen_quadrant (-ρ) σ).union (isOpen_quadrant ρ (-σ))).union (isOpen_quadrant (-ρ) (-σ)))
    ?_ (isPreconnected_of_straighten _ (mem_quadrant_iff hρ hσ)
      fun q hq => symm_mem_space hρ hσ hq.le (Or.inl hq.ne'))
    ?_ ?_ hxq, eulerCharacteristic_quadrant hρ hσ]
  · norm_num
  · refine Set.disjoint_left.2 fun y hy hy' => ?_
    simp [quadrant] at hy hy'
    rcases hy' with (h | h) | h <;> linarith [hy.1, hy.2, h.1, h.2]
  · rintro y ⟨h0, h1⟩ (h | h)
    · simp [h] at h0
    · simp [h] at h1
  · intro y hy
    obtain ⟨ρ', σ', hρ', hσ', hy'⟩ := exists_quadrant hy
    rcases abs_eq_one hρ with rfl | rfl <;> rcases abs_eq_one hσ with rfl | rfl <;>
      rcases abs_eq_one hρ' with rfl | rfl <;> rcases abs_eq_one hσ' with rfl | rfl <;>
        simp_all [quadrant]

end Cross

/-! ### The horn -/

namespace Horn

/-- The removed points of the horizontal axis. -/
abbrev removed : Finset ℝ := {-1, 1}

/-- The punctured plane. -/
abbrev space : TopologicalSpace.Opens Plane := punctured removed

/-- The horn is the graph of this function. -/
def height (a : ℝ) : ℝ := √|a| - 1

theorem continuous_height : Continuous height :=
  (Real.continuous_sqrt.comp continuous_abs).sub continuous_const

/-- The horn. -/
def carrier : Set space := {x | (x : Plane) 1 = height ((x : Plane) 0)}

theorem mem_space {q : Plane} (h : q 1 ≠ 0 ∨ (q 0 ≠ -1 ∧ q 0 ≠ 1)) : q ∈ space := by
  rintro ⟨a, ha, rfl⟩
  simp [pt] at h
  simp at ha
  rcases ha with rfl | rfl <;> simp_all

theorem ne_of_mem {x : space} (h : (x : Plane) 1 = 0) :
    (x : Plane) 0 ≠ -1 ∧ (x : Plane) 0 ≠ 1 := by
  have key (a : ℝ) (ha : a ∈ removed) : (x : Plane) 0 ≠ a := fun e =>
    x.2 ⟨a, ha, by ext i; fin_cases i <;> simp [pt, e, h]⟩
  exact ⟨key _ (by simp), key _ (by simp)⟩

theorem isClosed_carrier : IsClosed carrier :=
  isClosed_eq (continuous_coord 1) (continuous_height.comp (continuous_coord 0))

/-- The tip. -/
def tip : space := ⟨!₂[0, -1], mem_space (Or.inl (by simp))⟩

theorem sq_of_mem {a b : ℝ} (h : b = height a) : 0 ≤ b + 1 ∧ |a| = (b + 1) ^ 2 := by
  have : b + 1 = √|a| := by rw [h, height]; ring
  exact ⟨this ▸ Real.sqrt_nonneg _, by rw [this, Real.sq_sqrt (abs_nonneg a)]⟩

theorem height_of_sq {a b : ℝ} (hb : 0 ≤ b + 1) (h : |a| = (b + 1) ^ 2) : b = height a := by
  rw [height, h, Real.sqrt_sq hb]; ring

/-- At the tip two tangent arcs leave in one direction, at other points the horn is a `C¹` curve. -/
theorem exists_arcs {x : space} (hx : x ∈ carrier) : ∃ (U : Set space) (n : ℕ)
    (c : Fin n → ℝ → Plane) (v : Plane),
      IsOpen U ∧ x ∈ U ∧ U ⊆ (chartAt Plane x).source ∧ U ∩ {tip} ⊆ {x} ∧
      chartAt Plane x '' (carrier ∩ U) = insert (chartAt Plane x x) (⋃ i, c i '' Ioo 0 1) ∧
      (∀ i, c i 0 = chartAt Plane x x ∧ ContDiff ℝ 1 (c i) ∧ (∀ t, deriv (c i) t ≠ 0) ∧
        InjOn (c i) (Icc 0 1) ∧ ∃ a : ℝ, deriv (c i) 0 = a • v) ∧
      Pairwise (fun i j => Disjoint (c i '' Ioo 0 1) (c j '' Ioo 0 1)) ∧
      (x ≠ tip → n = 2) := by
  -- the curve `t ↦ (s (h + t δ) ^ 2, b + t δ)` has a nowhere zero vertical speed
  have hcurve (s h δ b : ℝ) (t : ℝ) :
      deriv (fun r : ℝ => (!₂[s * (h + r * δ) ^ 2, b + r * δ] : Plane)) t =
        !₂[s * (2 * (h + t * δ) * δ), δ] := by
    have h1 : HasDerivAt (fun r : ℝ => s * (h + r * δ) ^ 2) (s * (2 * (h + t * δ) * δ)) t := by
      simpa using ((((hasDerivAt_id t).mul_const δ).const_add h).pow 2).const_mul s
    have h2 : HasDerivAt (fun r : ℝ => b + r * δ) δ t := by
      simpa using ((hasDerivAt_id t).mul_const δ).const_add b
    have h3 : HasDerivAt (fun r : ℝ => ![s * (h + r * δ) ^ 2, b + r * δ])
        ![s * (2 * (h + t * δ) * δ), δ] t :=
      hasDerivAt_pi.2 fun i => by
        fin_cases i
        · simpa using h1
        · simpa using h2
    exact (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt
      t h3)).deriv
  have hsmooth (s h δ b : ℝ) :
      ContDiff ℝ 1 fun r : ℝ => (!₂[s * (h + r * δ) ^ 2, b + r * δ] : Plane) :=
    contDiff_euclidean.2 fun j => by
      fin_cases j
      · simpa using contDiff_const.mul ((contDiff_const.add (contDiff_id.mul contDiff_const)).pow 2)
      · simpa using contDiff_const.add (contDiff_id.mul contDiff_const)
  obtain ⟨hb, hsq⟩ := sq_of_mem (show (x : Plane) 1 = height ((x : Plane) 0) from hx)
  by_cases h0 : (x : Plane) 0 = 0
  · have hx1 : (x : Plane) 1 = -1 := by
      rw [h0, abs_zero] at hsq
      have : (x : Plane) 1 + 1 = 0 := by nlinarith
      linarith
    obtain rfl : x = tip := Subtype.ext (by ext i; fin_cases i <;> simp [tip, h0, hx1])
    let s : Fin 2 → ℝ := ![1, -1]
    refine ⟨{y | |(y : Plane) 1 + 1| < 1 / 2}, 2,
      fun i r => !₂[s i * (0 + r * (1 / 2)) ^ 2, -1 + r * (1 / 2)], !₂[0, 1],
      isOpen_lt ((continuous_coord 1).add continuous_const).abs continuous_const,
      by simp [tip], by rw [chartAt_source]; exact subset_univ _, inter_subset_right,
      ?_, fun i => ⟨?_, hsmooth _ _ _ _, ?_, ?_, 1 / 2, ?_⟩, ?_, fun h => (h rfl).elim⟩
    · ext q
      constructor
      · rintro ⟨y, ⟨hy, hy1⟩, rfl⟩
        rw [chartAt_apply, chartAt_apply]
        obtain ⟨hb', hsq'⟩ := sq_of_mem (show (y : Plane) 1 = height ((y : Plane) 0) from hy)
        have hy1' : |(y : Plane) 1 + 1| < 1 / 2 := hy1
        rw [abs_lt] at hy1'
        rcases eq_or_lt_of_le hb' with hz | hz
        · refine mem_insert_iff.2 (Or.inl ?_)
          rw [← hz] at hsq'
          simp at hsq'
          ext j; fin_cases j <;> simp [tip, hsq']; linarith
        · have ht : 2 * ((y : Plane) 1 + 1) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
          rcases le_total 0 ((y : Plane) 0) with hs | hs
          · rw [abs_of_nonneg hs] at hsq'
            refine mem_insert_of_mem _ (mem_iUnion.2 ⟨0, _, ht, ?_⟩)
            ext j; fin_cases j <;> simp [s, hsq'] <;> ring
          · rw [abs_of_nonpos hs] at hsq'
            refine mem_insert_of_mem _ (mem_iUnion.2 ⟨1, _, ht, ?_⟩)
            ext j; fin_cases j <;> simp [s] <;> linarith
      · intro hq
        rw [chartAt_apply] at hq
        rcases mem_insert_iff.1 hq with rfl | hq
        · exact ⟨tip, ⟨hx, by simp [tip]⟩, rfl⟩
        · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hq
          refine ⟨⟨_, mem_space (Or.inl ?_)⟩, ⟨?_, ?_⟩, rfl⟩
          · simp; linarith [ht.2]
          · refine height_of_sq (by simp; linarith [ht.1]) ?_
            fin_cases i <;> simp [s, abs_mul, mul_pow, sq_abs]
          · simp [abs_of_pos ht.1]; linarith [ht.2]
    · ext j; fin_cases j <;> simp [chartAt_apply, tip]
    · intro t h
      rw [hcurve] at h
      simpa using congrArg (fun q : Plane => q 1) h
    · intro t _ t' _ h
      simpa using congrArg (fun q : Plane => q 1) h
    · rw [hcurve]
      ext j; fin_cases j <;> simp
    · intro i j hij
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', h⟩
      have e0 := congrArg (fun q : Plane => q 0) h
      fin_cases i <;> fin_cases j <;> simp [s] at e0 hij <;>
        nlinarith [pow_pos ht.1 2, pow_pos ht'.1 2]
  · have hh : 0 < (x : Plane) 1 + 1 := by
      refine lt_of_le_of_ne hb fun e => h0 ?_
      rw [← e] at hsq
      simpa using hsq
    have h1 : (x : Plane) 1 ≠ 0 := fun e => by
      obtain ⟨n1, n2⟩ := ne_of_mem e
      rw [e] at hsq
      rcases abs_choice ((x : Plane) 0) with h | h <;> rw [h] at hsq
      · exact n2 (by linarith)
      · exact n1 (by linarith)
    obtain ⟨s, hs, hs0⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * (x : Plane) 0 := by
      rcases lt_or_gt_of_ne h0 with h | h
      · exact ⟨-1, Or.inr rfl, by linarith⟩
      · exact ⟨1, Or.inl rfl, by linarith⟩
    have hx0 : (x : Plane) 0 = s * ((x : Plane) 1 + 1) ^ 2 := by
      rcases hs with rfl | rfl
      · rw [abs_of_pos (by linarith)] at hsq; linarith
      · rw [abs_of_neg (by linarith)] at hsq; linarith
    set δ := min ((x : Plane) 1 + 1) |(x : Plane) 1| with hδdef
    have hδ : 0 < δ := lt_min hh (abs_pos.2 h1)
    let e : Fin 2 → ℝ := ![δ, -δ]
    have he (i : Fin 2) : e i ≠ 0 := by fin_cases i <;> simp [e, hδ.ne']
    refine ⟨{y | |(y : Plane) 1 - (x : Plane) 1| < δ ∧ 0 < s * (y : Plane) 0}, 2,
      fun i r => !₂[s * ((x : Plane) 1 + 1 + r * e i) ^ 2, (x : Plane) 1 + r * e i],
      !₂[s * (2 * ((x : Plane) 1 + 1)), 1],
      (isOpen_lt ((continuous_coord 1).sub continuous_const).abs continuous_const).inter
        (isOpen_lt continuous_const (continuous_const.mul (continuous_coord 0))),
      ⟨by simpa using hδ, hs0⟩, by rw [chartAt_source]; exact subset_univ _, ?_,
      ?_, fun i => ⟨?_, hsmooth _ _ _ _, ?_, ?_, e i, ?_⟩, ?_, fun _ => rfl⟩
    · rintro y ⟨⟨-, hy⟩, rfl⟩
      simp [tip] at hy
    · ext q
      constructor
      · rintro ⟨y, ⟨hy, hy1, hy0⟩, rfl⟩
        rw [chartAt_apply, chartAt_apply]
        obtain ⟨hb', hsq'⟩ := sq_of_mem (show (y : Plane) 1 = height ((y : Plane) 0) from hy)
        have hy0' : 0 < s * (y : Plane) 0 := hy0
        have hy1' : |(y : Plane) 1 - (x : Plane) 1| < δ := hy1
        have hyv : (y : Plane) 0 = s * ((y : Plane) 1 + 1) ^ 2 := by
          rcases hs with rfl | rfl
          · rw [abs_of_pos (by linarith)] at hsq'; linarith
          · rw [abs_of_neg (by linarith)] at hsq'; linarith
        rcases lt_trichotomy ((y : Plane) 1) ((x : Plane) 1) with h | h | h
        · refine mem_insert_of_mem _ (mem_iUnion.2
            ⟨1, ((x : Plane) 1 - (y : Plane) 1) / δ, ?_, ?_⟩)
          · rw [abs_of_neg (sub_neg.2 h)] at hy1'
            exact ⟨div_pos (by linarith) hδ, by rw [div_lt_one hδ]; linarith⟩
          · have hv : (x : Plane) 1 + ((x : Plane) 1 - (y : Plane) 1) / δ * e 1 =
                (y : Plane) 1 := by simp [e]; field_simp; ring
            ext j; fin_cases j <;> simp [hv, hyv, add_right_comm _ (1 : ℝ)]
        · refine mem_insert_iff.2 (Or.inl ?_)
          ext j; fin_cases j <;> simp [hyv, hx0, h]
        · refine mem_insert_of_mem _ (mem_iUnion.2
            ⟨0, ((y : Plane) 1 - (x : Plane) 1) / δ, ?_, ?_⟩)
          · rw [abs_of_pos (sub_pos.2 h)] at hy1'
            exact ⟨div_pos (by linarith) hδ, by rw [div_lt_one hδ]; linarith⟩
          · have hv : (x : Plane) 1 + ((y : Plane) 1 - (x : Plane) 1) / δ * e 0 =
                (y : Plane) 1 := by simp [e]; field_simp; ring
            ext j; fin_cases j <;> simp [hv, hyv, add_right_comm _ (1 : ℝ)]
      · intro hq
        rw [chartAt_apply] at hq
        rcases mem_insert_iff.1 hq with rfl | hq
        · exact ⟨x, ⟨hx, ⟨by simpa using hδ, hs0⟩⟩, rfl⟩
        · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hq
          have hlt : |t * e i| < δ := by
            rw [abs_mul, abs_of_pos ht.1, show |e i| = δ by
              fin_cases i <;> simp [e, abs_of_pos hδ]]
            nlinarith [ht.2]
          have hpos : 0 < (x : Plane) 1 + 1 + t * e i := by
            have := min_le_left ((x : Plane) 1 + 1) |(x : Plane) 1|
            rw [abs_lt] at hlt; linarith [hlt.1]
          have hne : (x : Plane) 1 + t * e i ≠ 0 := fun h => by
            have := min_le_right ((x : Plane) 1 + 1) |(x : Plane) 1|
            rw [show t * e i = -(x : Plane) 1 by linarith, abs_neg] at hlt
            linarith
          refine ⟨⟨_, mem_space (Or.inl ?_)⟩, ⟨?_, ?_, ?_⟩, rfl⟩
          · simpa using hne
          · refine height_of_sq (by simp; linarith) ?_
            rcases hs with rfl | rfl <;> simp [add_right_comm _ (1 : ℝ)]
          · simpa using hlt
          · rcases hs with rfl | rfl <;> simp <;> positivity
    · ext j; fin_cases j <;> simp [chartAt_apply, hx0]
    · intro t h
      rw [hcurve] at h
      exact he i (by simpa using congrArg (fun q : Plane => q 1) h)
    · intro t _ t' _ h
      simpa [he i] using congrArg (fun q : Plane => q 1) h
    · rw [hcurve]
      ext j; fin_cases j <;> simp; ring
    · intro i j hij
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', h⟩
      have e1 := congrArg (fun q : Plane => q 1) h
      fin_cases i <;> fin_cases j <;> simp [e] at e1 hij <;> nlinarith [ht.1, ht'.1]

/-- The shear that straightens the side with the sign `σ` of the horn. -/
def straighten (σ : ℝ) (hσ : σ * σ = 1) : Plane ≃ₜ Plane where
  toFun q := !₂[q 0, σ * (q 1 - height (q 0))]
  invFun q := !₂[q 0, σ * q 1 + height (q 0)]
  left_inv q := by ext i; fin_cases i <;> simp [← mul_assoc, hσ]
  right_inv q := by ext i; fin_cases i <;> simp [← mul_assoc, hσ]
  continuous_toFun := continuous_vec₂ (EuclideanSpace.proj (0 : Fin 2)).continuous
    (continuous_const.mul ((EuclideanSpace.proj (1 : Fin 2)).continuous.sub
      (continuous_height.comp (EuclideanSpace.proj (0 : Fin 2)).continuous)))
  continuous_invFun := continuous_vec₂ (EuclideanSpace.proj (0 : Fin 2)).continuous
    ((continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous).add
      (continuous_height.comp (EuclideanSpace.proj (0 : Fin 2)).continuous))

/-- The side with the sign `σ` of the horn. -/
def side (σ : ℝ) : Set space := {x | 0 < σ * ((x : Plane) 1 - height ((x : Plane) 0))}

theorem mem_side_iff {σ : ℝ} (hσ : σ * σ = 1) (x : space) :
    x ∈ side σ ↔ 0 < (straighten σ hσ x) 1 := by simp [side, straighten]

theorem symm_mem_space {σ : ℝ} (hσ : σ * σ = 1) {q : Plane}
    (h : q 1 ≠ 0 ∨ (q 0 ≠ -1 ∧ q 0 ≠ 1)) : (straighten σ hσ).symm q ∈ space := by
  by_cases hu : q 0 ≠ -1 ∧ q 0 ≠ 1
  · exact mem_space (Or.inr (by simpa [straighten] using hu))
  · refine mem_space (Or.inl ?_)
    have hh : height (q 0) = 0 := by
      simp only [not_and_or, not_not] at hu
      rcases hu with h' | h' <;> simp [height, h']
    simpa [straighten, hh] using
      mul_ne_zero (left_ne_zero_of_mul (hσ ▸ one_ne_zero)) (h.resolve_right hu)

theorem abs_height_sub_le {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    |height b - height a| ≤ |b - a| / √|a| := by
  have hpos : 0 < √|a| := Real.sqrt_pos.2 (abs_pos.2 ha)
  have hb := Real.sqrt_nonneg |b|
  rw [le_div_iff₀ hpos]
  calc |height b - height a| * √|a| ≤ |height b - height a| * (√|b| + √|a|) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ = |(|b| - |a|)| := by
        rw [← abs_of_pos (show 0 < √|b| + √|a| by linarith), ← abs_mul]
        congr 1
        simp only [height]
        nlinarith [Real.sq_sqrt (abs_nonneg b), Real.sq_sqrt (abs_nonneg a)]
    _ ≤ |b - a| := abs_abs_sub_abs_le_abs_sub b a

/-- Away from the tip vertical vectors cross the horn. -/
theorem isTransverse_vertical {x : space} (hx : x ∈ carrier) (h0 : (x : Plane) 0 ≠ 0) {σ : ℝ}
    (hσ : σ * σ = 1) : IsTransverse carrier x (normalVec σ) := by
  have hpos : 0 < √|(x : Plane) 0| := Real.sqrt_pos.2 (abs_pos.2 h0)
  refine isTransverse_of_forall (ε := min (1 / 2) (√|(x : Plane) 0| / 4))
    (lt_min (by norm_num) (by linarith)) fun t ht _ w hw y hy e => ?_
  rw [lt_min_iff, dist_eq_norm] at hw
  have hy' : (y : Plane) 1 = height ((y : Plane) 0) := hy
  have hx' : (x : Plane) 1 = height ((x : Plane) 0) := hx
  rw [e] at hy'
  simp at hy'
  have hle := abs_height_sub_le h0 ((x : Plane) 0 + t * w 0)
  rw [← hy', ← hx', add_sub_cancel_left, add_sub_cancel_left, abs_mul, abs_mul,
    le_div_iff₀ hpos] at hle
  have h0' := PiLp.norm_apply_le (w - normalVec σ) 0
  have h1' := PiLp.norm_apply_le (w - normalVec σ) 1
  simp [normalVec] at h0' h1' hw
  have hw1 : 1 / 2 < |w 1| := by
    have : |σ| = 1 := by rcases Cross.abs_eq_one hσ with rfl | rfl <;> simp
    have := abs_sub_abs_le_abs_sub σ (w 1)
    rw [abs_sub_comm σ] at this
    linarith [hw.1]
  have ht' := abs_pos.2 ht
  have hle' : |w 1| * √|(x : Plane) 0| ≤ |w 0| :=
    le_of_mul_le_mul_left (by linarith) ht'
  nlinarith [hw.2]

/-- Horizontal vectors cross the horn at the tip. -/
theorem isTransverse_tip : IsTransverse carrier tip (!₂[1, 1] : Plane) := by
  refine isTransverse_of_forall (ε := 1 / 4) (by norm_num) fun t ht htε w hw y hy e => ?_
  obtain ⟨-, hsq⟩ := sq_of_mem (show (y : Plane) 1 = height ((y : Plane) 0) from hy)
  rw [e] at hsq
  simp [tip, abs_mul] at hsq
  rw [dist_eq_norm] at hw
  have h0' := PiLp.norm_apply_le (w - (!₂[1, 1] : Plane)) 0
  have h1' := PiLp.norm_apply_le (w - (!₂[1, 1] : Plane)) 1
  simp at h0' h1'
  obtain ⟨-, hw0⟩ := abs_lt.1 (lt_of_le_of_lt h0' hw)
  obtain ⟨h2, h3⟩ := abs_lt.1 (lt_of_le_of_lt h1' hw)
  obtain ⟨h4, -⟩ := abs_lt.1 (lt_of_le_of_lt h0' hw)
  rw [abs_of_pos (show 0 < w 0 by linarith)] at hsq
  have ht' := abs_pos.2 ht
  rw [mul_pow, ← sq_abs t] at hsq
  have : w 0 = |t| * w 1 ^ 2 := mul_left_cancel₀ ht'.ne' (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right htε.le (sq_nonneg (w 1))]

theorem eulerCharacteristic_below :
    AlgebraicTopology.eulerCharacteristic (Double carrier (side (-1))) = -1 := by
  have hσ : (-1 : ℝ) * -1 = 1 := by norm_num
  rw [eulerCharacteristic_double_of_straighten (straighten (-1) hσ) (mem_side_iff hσ)
    (Y := {x : space | (x : Plane) 1 ≤ height ((x : Plane) 0)})
    (T := {q : Plane | q 1 ≠ 0 ∨ (q 0 ≠ -1 ∧ q 0 ≠ 1)}) (fun q h => Or.inl h)]
  · exact eulerCharacteristic_twicePunctured (by norm_num) fun _ => Iff.rfl
  · intro x hx
    refine ⟨?_, by simpa [straighten] using hx⟩
    by_cases h : (straighten (-1) hσ x) 1 = 0
    · refine Or.inr ?_
      simp [straighten, sub_eq_zero] at h
      show (straighten (-1) hσ x) 0 ≠ -1 ∧ (straighten (-1) hσ x) 0 ≠ 1
      simp [straighten]
      constructor <;> intro e <;> have hx1 : (x : Plane) 1 = 0 := by rw [← h, e]; simp [height]
      · exact (ne_of_mem hx1).1 e
      · exact (ne_of_mem hx1).2 e
    · exact Or.inl h
  · rintro q ⟨hq, hq1⟩
    exact ⟨⟨_, symm_mem_space hσ hq⟩, by simpa [straighten] using hq1, rfl⟩
  · intro x _
    simp [carrier, straighten]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  · intro p
    have := foot_nonneg (straighten (-1) hσ) (mem_side_iff hσ) p
    simpa [straighten] using this
  · rintro ⟨x, hxY⟩
    have hxY' : (x : Plane) 1 ≤ height ((x : Plane) 0) := hxY
    by_cases hin : x ∈ side (-1)
    · refine ⟨normalVec (-1), startsIn_of_forall fun t ht y hy => ?_, Or.inl hin⟩
      show 0 < -1 * ((y : Plane) 1 - height ((y : Plane) 0))
      rw [hy]; simp [normalVec]; linarith
    have hK : x ∈ carrier := by
      simp only [side, mem_ofPred_eq, not_lt] at hin
      exact le_antisymm hxY' (by linarith)
    by_cases h0 : (x : Plane) 0 = 0
    · obtain rfl : x = tip := Subtype.ext (by
        have hx1 : (x : Plane) 1 = -1 := by
          rw [show (x : Plane) 1 = height ((x : Plane) 0) from hK, h0]; simp [height]
        ext i; fin_cases i <;> simp [tip, h0, hx1])
      refine ⟨!₂[1, 1], ?_, Or.inr ⟨hK, isTransverse_tip⟩⟩
      filter_upwards [eventually_mem tip (!₂[1, 1] : Plane), Ioo_mem_nhdsGT zero_lt_one]
        with t hm ht
      rw [coe_ray tip _ t hm]
      show 0 < -1 * ((_ : ℝ) - height _)
      simp [tip, height, abs_of_pos ht.1]
      exact ⟨ht.1.ne', ht.2⟩
    · refine ⟨normalVec (-1), startsIn_of_forall fun t ht y hy => ?_,
        Or.inr ⟨hK, isTransverse_vertical hK h0 hσ⟩⟩
      show 0 < -1 * ((y : Plane) 1 - height ((y : Plane) 0))
      rw [hy]; simp [normalVec]; linarith

/-- No vector at the tip points into the narrow side and crosses the horn. -/
theorem cutPoint_ne_tip (p : CutPoint carrier (side 1)) : p.1.1 ≠ tip := by
  intro hp
  obtain ⟨⟨x, v⟩, hstart, hor⟩ := p
  obtain rfl : x = tip := hp
  obtain ⟨-, ε, hε, htr⟩ : tip ∈ carrier ∧ IsTransverse carrier tip v :=
    hor.resolve_left fun h => by
      have h' : (0 : ℝ) < 1 * ((tip : Plane) 1 - height ((tip : Plane) 0)) := h
      simp [tip, height] at h'
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ √|t * v 0| < t * v 1 := by
    filter_upwards [hstart, eventually_mem tip v, self_mem_nhdsWithin] with t ht hm ht0
    refine ⟨ht0, ?_⟩
    rw [coe_ray tip v t hm] at ht
    have h' : (0 : ℝ) < 1 * (((tip : Plane) + t • v) 1 - height (((tip : Plane) + t • v) 0)) := ht
    simpa [tip, height] using h'
  have hv1 : 0 < v 1 := by
    obtain ⟨t, ht, h⟩ := hev.exists
    exact (pos_iff_pos_of_mul_pos ((Real.sqrt_nonneg _).trans_lt h)).1 ht
  have hv0 : v 0 = 0 := by
    by_contra hne
    have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t * v 1 ^ 2 < |v 0| := nhdsWithin_le_nhds
      (((continuous_id.mul continuous_const).tendsto' 0 0 (by simp)).eventually
        (eventually_lt_nhds (abs_pos.2 hne)))
    obtain ⟨t, ⟨ht, h⟩, hts⟩ := (hev.and hsmall).exists
    have h2 := (Real.sqrt_lt (abs_nonneg _) (by positivity)).1 h
    rw [abs_mul, abs_of_pos ht] at h2
    nlinarith [mul_lt_mul_of_pos_left hts ht]
  -- tilting `v` by `δ` meets the horn at the time `δ / v₁ ^ 2`
  obtain ⟨δ, hδ, hδε, hδt, hδ1⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ δ / v 1 ^ 2 < ε ∧
      δ / v 1 < 1 / 2 := by
    have hmem : ∀ᶠ d in 𝓝[>] (0 : ℝ), d < ε ∧ d / v 1 ^ 2 < ε ∧ d / v 1 < 1 / 2 := by
      refine nhdsWithin_le_nhds ((eventually_lt_nhds hε).and (Eventually.and ?_ ?_))
      · exact ((continuous_id.div_const _).tendsto' 0 0 (by simp)).eventually
          (eventually_lt_nhds hε)
      · exact ((continuous_id.div_const _).tendsto' 0 0 (by simp)).eventually
          (eventually_lt_nhds (by norm_num))
    obtain ⟨d, hd, hd0⟩ := (hmem.and self_mem_nhdsWithin).exists
    exact ⟨d, hd0, hd⟩
  have hT : 0 < δ / v 1 ^ 2 := by positivity
  refine htr (δ / v 1 ^ 2) hT.ne' (by rwa [abs_of_pos hT]) !₂[δ, v 1] ?_ ?_
  · rw [dist_eq_norm, show (!₂[δ, v 1] : Plane) - v = !₂[δ, 0] by
      ext i; fin_cases i <;> simp [hv0]]
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq hδ.le, hδε]
  · have hval : δ / v 1 ^ 2 * v 1 = δ / v 1 := by field_simp
    have hm : (tip : Plane) + (δ / v 1 ^ 2) • (!₂[δ, v 1] : Plane) ∈ space := by
      refine mem_space (Or.inl ?_)
      simp [tip, hval]
      linarith
    rw [coe_ray tip _ _ hm]
    refine height_of_sq ?_ ?_
    · simp [tip, hval]; positivity
    · simp [tip, hval, abs_of_pos hT, abs_of_pos hδ]
      field_simp

theorem eulerCharacteristic_above :
    AlgebraicTopology.eulerCharacteristic (Double carrier (side 1)) = -2 := by
  have hσ : (1 : ℝ) * 1 = 1 := by norm_num
  rw [eulerCharacteristic_double_of_straighten (straighten 1 hσ) (mem_side_iff hσ)
    (Y := {x : space | height ((x : Plane) 0) ≤ (x : Plane) 1 ∧ x ≠ tip})
    (T := {q : Plane | q 1 ≠ 0 ∨ (q 0 ≠ -1 ∧ q 0 ≠ 0 ∧ q 0 ≠ 1)}) (fun q h => Or.inl h)]
  · exact eulerCharacteristic_thricePunctured (by norm_num) (by norm_num) fun _ => Iff.rfl
  · rintro x ⟨hx, hne⟩
    refine ⟨?_, by simpa [straighten] using hx⟩
    by_cases h : (straighten 1 hσ x) 1 = 0
    · refine Or.inr ?_
      simp [straighten, sub_eq_zero] at h
      show (straighten 1 hσ x) 0 ≠ -1 ∧ (straighten 1 hσ x) 0 ≠ 0 ∧ (straighten 1 hσ x) 0 ≠ 1
      simp [straighten]
      refine ⟨?_, ?_, ?_⟩ <;> intro e
      · exact (ne_of_mem (by simp [h, e, height])).1 e
      · exact hne (Subtype.ext (by ext i; fin_cases i <;> simp [tip, e, h, height]))
      · exact (ne_of_mem (by simp [h, e, height])).2 e
    · exact Or.inl h
  · rintro q ⟨hq, hq1⟩
    refine ⟨⟨_, symm_mem_space hσ (hq.imp id fun h => ⟨h.1, h.2.2⟩)⟩,
      ⟨by simpa [straighten] using hq1, fun e => ?_⟩, rfl⟩
    have e' := congrArg Subtype.val e
    have e0 : q 0 = 0 := by simpa [straighten, tip] using congrArg (fun p : Plane => p 0) e'
    have e1 : q 1 = 0 := by
      simpa [straighten, tip, e0, height] using congrArg (fun p : Plane => p 1) e'
    rcases hq with h | ⟨-, h, -⟩ <;> contradiction
  · intro x _
    simp [carrier, straighten, sub_eq_zero]
  · intro p
    refine ⟨?_, cutPoint_ne_tip p⟩
    have := foot_nonneg (straighten 1 hσ) (mem_side_iff hσ) p
    simpa [straighten] using this
  · rintro ⟨x, hxY, hne⟩
    refine ⟨normalVec 1, startsIn_of_forall fun t ht y hy => ?_, ?_⟩
    · show 0 < 1 * ((y : Plane) 1 - height ((y : Plane) 0))
      rw [hy]; simp [normalVec]; linarith
    rcases eq_or_lt_of_le hxY with h | h
    · refine Or.inr ⟨h.symm, isTransverse_vertical h.symm (fun h0 => hne ?_) hσ⟩
      exact Subtype.ext (by ext i; fin_cases i <;> simp [tip, h0, ← h, height])
    · exact Or.inl (show 0 < 1 * ((x : Plane) 1 - height ((x : Plane) 0)) by linarith)

/-- The double of every component of the complement has negative Euler characteristic. -/
theorem eulerCharacteristic_component_neg {x : space} (hx : x ∉ carrier) :
    AlgebraicTopology.eulerCharacteristic
      (Double carrier (connectedComponentIn carrierᶜ x)) < 0 := by
  obtain ⟨σ, hσ, hxσ⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ x ∈ side σ := by
    rcases lt_or_gt_of_ne (show (x : Plane) 1 ≠ height ((x : Plane) 0) from hx) with h | h
    · exact ⟨-1, Or.inr rfl, show (0 : ℝ) < -1 * (_ - _) by linarith⟩
    · exact ⟨1, Or.inl rfl, show (0 : ℝ) < 1 * (_ - _) by linarith⟩
  have hσ' : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hopen (τ : ℝ) : IsOpen (side τ) := isOpen_lt continuous_const (continuous_const.mul
    ((continuous_coord 1).sub (continuous_height.comp (continuous_coord 0))))
  rw [component_eq (hopen σ) (hopen (-σ)) ?_ (isPreconnected_of_straighten _ (mem_side_iff hσ')
    fun q hq => symm_mem_space hσ' (Or.inl hq.ne')) ?_ ?_ hxσ]
  · rcases hσ with rfl | rfl
    · rw [eulerCharacteristic_above]; norm_num
    · rw [eulerCharacteristic_below]; norm_num
  · refine Set.disjoint_left.2 fun y hy hy' => ?_
    simp [side] at hy hy'
    linarith
  · intro y hy hy'
    simp [side, show (y : Plane) 1 = height ((y : Plane) 0) from hy'] at hy
  · intro y hy
    have hy' : (y : Plane) 1 ≠ height ((y : Plane) 0) := hy
    rcases hσ with rfl | rfl <;> simp [side] <;>
      first | exact hy' | exact fun e => hy' e.symm

end Horn

end DefectiveTrack
