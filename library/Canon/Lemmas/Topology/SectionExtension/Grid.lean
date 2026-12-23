import Canon.Topology.Category.DeltaGenerated.Quillen.Compression

/-!
# Lifts of a cube with given values on a part

Let `π : W → M` be a map with fillers for the boundaries of the cubes of dimension at most `d`, and
let `e : I^d → M`. A lift of `e` on a closed part `D` of the cube is changed and extended to a lift
on the whole cube which keeps its values away from the frontier of `D`. The lift is built cell by
cell over a fine grid.

## Main definitions

* `SectionExtension.HasCubeLiftsAt p n`: the map `p` has fillers for `∂Iⁿ → Iⁿ`.

## Main results

* `SectionExtension.exists_lift_cube`: the lift.
-/

open Set Topology DeltaGeneratedQuillen
open scoped unitInterval

namespace SectionExtension

variable {W M : Type*} [TopologicalSpace W] [TopologicalSpace M]

/-- Every square from `∂Iⁿ → Iⁿ` to `p` has a filler, for one dimension `n`. -/
def HasCubeLiftsAt (p : C(W, M)) (n : ℕ) : Prop :=
  ∀ (f : C(Cube.boundary (Fin n), W)) (F : C(I^(Fin n), M)),
    (∀ b : Cube.boundary (Fin n), F b = p (f b)) →
      ∃ L : C(I^(Fin n), W), (∀ b : Cube.boundary (Fin n), L b = f b) ∧ p.comp L = F

/-- Fillers in every dimension are fillers in each dimension. -/
theorem hasCubeLifts_iff (p : C(W, M)) : HasCubeLifts p ↔ ∀ n, HasCubeLiftsAt p n := Iff.rfl

/-- Fillers for the boundary of the cube with another set of coordinates. -/
theorem HasCubeLiftsAt.exists_filler {N : Type*} [Fintype N] {p : C(W, M)}
    (h : HasCubeLiftsAt p (Fintype.card N)) (f : C(Cube.boundary N, W)) (F : C(I^N, M))
    (hf : ∀ b : Cube.boundary N, F b = p (f b)) :
    ∃ L : C(I^N, W), (∀ b : Cube.boundary N, L b = f b) ∧ p.comp L = F := by
  let ε := Fintype.equivFin N
  let u : C(I^(Fin (Fintype.card N)), I^N) := ⟨fun y i => y (ε i), by fun_prop⟩
  let v : C(I^N, I^(Fin (Fintype.card N))) := ⟨fun y i => y (ε.symm i), by fun_prop⟩
  have huv : ∀ y, u (v y) = y := fun y => funext fun i => congrArg y (ε.symm_apply_apply i)
  have hu : ∀ y, y ∈ Cube.boundary (Fin (Fintype.card N)) → u y ∈ Cube.boundary N := by
    rintro y ⟨i, hi⟩
    refine ⟨ε.symm i, ?_⟩
    change y (ε (ε.symm i)) = 0 ∨ y (ε (ε.symm i)) = 1
    rwa [ε.apply_symm_apply]
  have hv : ∀ y, y ∈ Cube.boundary N → v y ∈ Cube.boundary (Fin (Fintype.card N)) := by
    rintro y ⟨i, hi⟩
    refine ⟨ε i, ?_⟩
    change y (ε.symm (ε i)) = 0 ∨ y (ε.symm (ε i)) = 1
    rwa [ε.symm_apply_apply]
  obtain ⟨L, hL, hpL⟩ := h (f.comp ⟨fun b => ⟨u b, hu b b.2⟩, by fun_prop⟩) (F.comp u)
    fun b => hf ⟨u b, hu b b.2⟩
  refine ⟨L.comp v, fun b => ?_, ?_⟩
  · refine (hL ⟨v b, hv b b.2⟩).trans (congrArg f (Subtype.ext (huv b)))
  · ext y
    exact (DFunLike.congr_fun hpL (v y)).trans (congrArg F (huv y))

variable {d : ℕ}

/-- The closed cell of the grid of mesh `1 / m` that carries a point `y` of the cube, as an
interval of integer vectors: the integer parts of `m y` from below and from above. Cells are
ordered by inclusion. -/
noncomputable def carrier (m : ℕ) (y : I^(Fin d)) : (Fin d → ℕ)ᵒᵈ × (Fin d → ℕ) :=
  (OrderDual.toDual fun i => ⌊m * (y i : ℝ)⌋₊, fun i => ⌈m * (y i : ℝ)⌉₊)

/-- The closed cell of the grid with given corners. -/
def cell (m : ℕ) (c : (Fin d → ℕ)ᵒᵈ × (Fin d → ℕ)) : Set (I^(Fin d)) := {y | carrier m y ≤ c}

/-- A cell by the inequalities between the coordinates and its corners. -/
theorem mem_cell_iff {m : ℕ} {c : (Fin d → ℕ)ᵒᵈ × (Fin d → ℕ)} {y : I^(Fin d)} :
    y ∈ cell m c ↔ ∀ i, (OrderDual.ofDual c.1 i : ℝ) ≤ m * (y i : ℝ) ∧ m * (y i : ℝ) ≤ c.2 i := by
  rw [forall_and]
  refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun i => Nat.ceil_le)
  exact Nat.le_floor_iff (mul_nonneg m.cast_nonneg (y i).2.1)

/-- The cells are closed. -/
theorem isClosed_cell (m : ℕ) (c : (Fin d → ℕ)ᵒᵈ × (Fin d → ℕ)) : IsClosed (cell m c) := by
  have : cell m c = ⋂ i, {y : I^(Fin d) | (OrderDual.ofDual c.1 i : ℝ) ≤ m * (y i : ℝ)} ∩
      {y : I^(Fin d) | m * (y i : ℝ) ≤ c.2 i} := by
    ext y
    rw [mem_iInter]
    exact mem_cell_iff
  rw [this]
  refine isClosed_iInter fun i => ?_
  have h : Continuous fun y : I^(Fin d) => m * (y i : ℝ) := by fun_prop
  exact (isClosed_le continuous_const h).inter (isClosed_le h continuous_const)

/-- A lift on a closed part of the cube that meets a cell exactly in the boundary of the cell
extends over the cell. -/
theorem exists_extension_cell {π : C(W, M)} (hπ : ∀ n ≤ d, HasCubeLiftsAt π n)
    (e : C(I^(Fin d), M)) {m : ℕ} (hm : 0 < m) (y₀ : I^(Fin d)) {A : Set (I^(Fin d))}
    (hA : IsClosed A) (hAc : ∀ y ∈ cell m (carrier m y₀), y ∈ A ↔ carrier m y ≠ carrier m y₀)
    {s : (I^(Fin d)) → W} (hs : ContinuousOn s A) (hπs : ∀ y ∈ A, π (s y) = e y) :
    ∃ s' : (I^(Fin d)) → W, ContinuousOn s' (A ∪ cell m (carrier m y₀)) ∧
      (∀ y ∈ A ∪ cell m (carrier m y₀), π (s' y) = e y) ∧ EqOn s' s A := by
  classical
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  let f : Fin d → ℕ := fun i => ⌊m * (y₀ i : ℝ)⌋₊
  let g : Fin d → ℕ := fun i => ⌈m * (y₀ i : ℝ)⌉₊
  have hfg : ∀ i, f i ≤ g i := fun i => Nat.floor_le_ceil _
  have hgf : ∀ i, g i ≤ f i + 1 := fun i => Nat.ceil_le_floor_add_one _
  have hgm : ∀ i, g i ≤ m := fun i => Nat.ceil_le.2 (mul_le_of_le_one_right hm'.le (y₀ i).2.2)
  let N : Type := {i : Fin d // f i < g i}
  have hN : Fintype.card N ≤ d := (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin d)
  have hg1 : ∀ i : N, (g i : ℝ) = f i + 1 := fun i => by
    exact_mod_cast le_antisymm (hgf i) i.2
  -- the parametrization of the cell and its coordinates
  let P : C(I^N, I^(Fin d)) := ⟨fun v i => projIcc 0 1 zero_le_one
    (((f i : ℝ) + if h : f i < g i then (v ⟨i, h⟩ : ℝ) else 0) / m), by
      refine continuous_pi fun i => continuous_projIcc.comp ?_
      by_cases h : f i < g i
      · simp only [h, dif_pos]
        fun_prop
      · simp only [h, dif_neg, not_false_eq_true]
        fun_prop⟩
  let R : C(I^(Fin d), I^N) := ⟨fun y i => projIcc 0 1 zero_le_one (m * (y i : ℝ) - f i), by
    refine continuous_pi fun i => continuous_projIcc.comp ?_
    fun_prop⟩
  have hPv : ∀ v i, m * (P v i : ℝ) = f i + if h : f i < g i then (v ⟨i, h⟩ : ℝ) else 0 := by
    intro v i
    have h0 : ((f i : ℝ) + if h : f i < g i then (v ⟨i, h⟩ : ℝ) else 0) / m ∈ Icc (0 : ℝ) 1 := by
      rw [mem_Icc, div_le_one hm']
      by_cases h : f i < g i
      · have h1 := (v ⟨i, h⟩).2
        have h2 : ((g i : ℕ) : ℝ) ≤ m := Nat.cast_le.2 (hgm i)
        have h3 := hg1 ⟨i, h⟩
        simp only [h, dif_pos]
        exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) h1.1) hm'.le, by linarith [h1.2]⟩
      · simp only [h, dif_neg, not_false_eq_true, add_zero]
        exact ⟨div_nonneg (Nat.cast_nonneg _) hm'.le, Nat.cast_le.2 ((hfg i).trans (hgm i))⟩
    have h1 : (P v i : ℝ) = ((f i : ℝ) + if h : f i < g i then (v ⟨i, h⟩ : ℝ) else 0) / m :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one h0)
    rw [h1, mul_div_cancel₀ _ hm'.ne']
  have hR : ∀ y ∈ cell m (carrier m y₀), ∀ i : N, (R y i : ℝ) = m * (y i : ℝ) - f i := by
    intro y hy i
    have h := mem_cell_iff.1 hy i
    have h0 : m * (y i : ℝ) - f i ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.2 h.1, by linarith [h.2, hg1 i, show m * (y i : ℝ) ≤ g i from h.2]⟩
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one h0)
  have hPR : ∀ y ∈ cell m (carrier m y₀), P (R y) = y := by
    intro y hy
    refine funext fun i => Subtype.ext (mul_left_cancel₀ hm'.ne' ?_)
    rw [hPv]
    by_cases h : f i < g i
    · rw [dif_pos h, hR y hy ⟨i, h⟩]
      ring
    · rw [dif_neg h, add_zero]
      have h1 := mem_cell_iff.1 hy i
      have h2 : f i = g i := le_antisymm (hfg i) (not_lt.1 h)
      refine le_antisymm h1.1 (h1.2.trans_eq ?_)
      exact_mod_cast h2.symm
  -- the boundary of the parameter cube is the part of the cell in `A`
  have hPA : ∀ v ∈ Cube.boundary N, P v ∈ A := by
    rintro v ⟨i, hi⟩
    have hc : P v ∈ cell m (carrier m y₀) := mem_cell_iff.2 fun j => by
      rw [hPv]
      change (f j : ℝ) ≤ _ ∧ _ ≤ (g j : ℝ)
      split_ifs with h
      · have h1 := (v ⟨j, h⟩).2
        have h2 := hg1 ⟨j, h⟩
        exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
      · rw [add_zero]
        exact ⟨le_rfl, Nat.cast_le.2 (hfg j)⟩
    refine (hAc _ hc).2 fun heq => i.2.ne ?_
    have h1 : ⌊m * (P v i : ℝ)⌋₊ = f i :=
      congrFun (congrArg OrderDual.ofDual (congrArg Prod.fst heq)) i.1
    have h2 : ⌈m * (P v i : ℝ)⌉₊ = g i := congrFun (congrArg Prod.snd heq) i.1
    rw [← h1, ← h2, hPv, dif_pos i.2]
    rcases hi with hi | hi
    · rw [show (v ⟨i.1, i.2⟩ : ℝ) = 0 from congrArg Subtype.val hi, add_zero, Nat.floor_natCast,
        Nat.ceil_natCast]
    · rw [show (v ⟨i.1, i.2⟩ : ℝ) = 1 from congrArg Subtype.val hi, ← Nat.cast_succ,
        Nat.floor_natCast, Nat.ceil_natCast]
  have hRA : ∀ y ∈ cell m (carrier m y₀), y ∈ A → R y ∈ Cube.boundary N := by
    intro y hy hyA
    by_contra hb
    refine (hAc y hy).1 hyA ?_
    have hb' : ∀ i, ⌊m * (y i : ℝ)⌋₊ = f i ∧ ⌈m * (y i : ℝ)⌉₊ = g i := by
      intro i
      have h := mem_cell_iff.1 hy i
      change (f i : ℝ) ≤ _ ∧ _ ≤ (g i : ℝ) at h
      by_cases hi : f i < g i
      · have h1 : m * (y i : ℝ) ≠ f i := fun h1 => hb ⟨⟨i, hi⟩, Or.inl (Subtype.ext (by
          rw [hR y hy ⟨i, hi⟩, h1, sub_self]
          rfl))⟩
        have h2 : m * (y i : ℝ) ≠ g i := fun h2 => hb ⟨⟨i, hi⟩, Or.inr (Subtype.ext (by
          rw [hR y hy ⟨i, hi⟩, h2, hg1 ⟨i, hi⟩, add_sub_cancel_left]
          rfl))⟩
        have h3 := hg1 ⟨i, hi⟩
        have h4 : m * (y i : ℝ) < f i + 1 := h3 ▸ lt_of_le_of_ne h.2 h2
        refine ⟨(Nat.floor_eq_iff ((Nat.cast_nonneg _).trans h.1)).2 ⟨h.1, h4⟩, ?_⟩
        exact le_antisymm (Nat.ceil_le.2 h.2)
          ((hgf i).trans (Nat.succ_le_of_lt (Nat.lt_ceil.2 (lt_of_le_of_ne h.1 h1.symm))))
      · have h1 : f i = g i := le_antisymm (hfg i) (not_lt.1 hi)
        have h2 : m * (y i : ℝ) = f i := le_antisymm (h1 ▸ h.2) h.1
        rw [h2, Nat.floor_natCast, Nat.ceil_natCast]
        exact ⟨rfl, h1⟩
    exact Prod.ext (congrArg OrderDual.toDual (funext fun i => (hb' i).1))
      (funext fun i => (hb' i).2)
  obtain ⟨L, hL, hpL⟩ := (hπ _ hN).exists_filler
    ⟨fun v : Cube.boundary N => s (P v), hs.comp_continuous (by fun_prop) fun v => hPA v v.2⟩
    (e.comp P) fun v => (hπs _ (hPA v v.2)).symm
  have hLR : ∀ y ∈ cell m (carrier m y₀), y ∈ A → L (R y) = s y := fun y hy hyA =>
    (hL ⟨R y, hRA y hy hyA⟩).trans (congrArg s (hPR y hy))
  refine ⟨fun y => if y ∈ cell m (carrier m y₀) then L (R y) else s y, ?_, ?_, ?_⟩
  · refine ContinuousOn.union_of_isClosed (hs.congr fun y hy => ?_)
      ((L.continuous.comp R.continuous).continuousOn.congr fun y hy => if_pos hy) hA
      (isClosed_cell m _)
    split_ifs with h
    · exact hLR y h hy
    · rfl
  · intro y hy
    by_cases h : y ∈ cell m (carrier m y₀)
    · simp only [h, if_true]
      exact (DFunLike.congr_fun hpL (R y)).trans (congrArg e (hPR y h))
    · simp only [h, if_false]
      exact hπs y (hy.resolve_right h)
  · intro y hy
    by_cases h : y ∈ cell m (carrier m y₀)
    · exact (if_pos h).trans (hLR y h hy)
    · exact if_neg h

/-- The grid has finitely many cells. -/
theorem finite_range_carrier (m : ℕ) : (range (carrier (d := d) m)).Finite := by
  have h : {f : Fin d → ℕ | ∀ i, f i ∈ Iic m}.Finite := Set.Finite.pi' fun _ => finite_Iic m
  refine ((h.image OrderDual.toDual).prod h).subset ?_
  rintro _ ⟨y, rfl⟩
  have hy : ∀ i, m * (y i : ℝ) ≤ m := fun i => mul_le_of_le_one_right m.cast_nonneg (y i).2.2
  exact ⟨⟨_, fun i => Nat.floor_le_of_le (hy i), rfl⟩, fun i => Nat.ceil_le.2 (hy i)⟩

/-- **A lift of a cube with given values on a part.** Let `π` have fillers for the boundaries of
cubes of dimension at most `d`. For a lift `s` over a part `D` of the cube `I^d` and `δ > 0` there
is a lift over the whole cube with the values of `s` at every point `y` for which `D` has all points
at distance at most `δ` from `y`; at a point `y` of the boundary those of the boundary suffice. -/
theorem exists_lift_cube {π : C(W, M)} (hπ : ∀ n ≤ d, HasCubeLiftsAt π n) (e : C(I^(Fin d), M))
    {D : Set (I^(Fin d))} {s : (I^(Fin d)) → W} (hs : ContinuousOn s D)
    (hπs : ∀ y ∈ D, π (s y) = e y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : C(I^(Fin d), W), π.comp g = e ∧ ∀ y : I^(Fin d),
      (∀ z, dist z y ≤ δ → (y ∈ Cube.boundary (Fin d) → z ∈ Cube.boundary (Fin d)) → z ∈ D) →
        g y = s y := by
  classical
  obtain ⟨m, hm⟩ := exists_nat_gt δ⁻¹
  have hm' : (0 : ℝ) < m := (inv_pos.2 hδ).trans hm
  let L₀ : Set (I^(Fin d)) := {y | cell m (carrier m y) ⊆ D}
  have hL₀D : L₀ ⊆ D := fun y hy => hy (le_refl (carrier m y))
  have hL₀c : ∀ y ∈ L₀, cell m (carrier m y) ⊆ L₀ := fun y hy z hz w hw =>
    hy (show carrier m w ≤ carrier m y from le_trans hw hz)
  have hL₀ : IsClosed L₀ := by
    have h : L₀ = ⋃ c ∈ carrier m '' L₀, cell m c := by
      ext y
      simp only [mem_iUnion, exists_prop]
      constructor
      · exact fun hy => ⟨_, mem_image_of_mem _ hy, le_refl (carrier m y)⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, hy⟩
        exact hL₀c z hz hy
    rw [h]
    exact ((finite_range_carrier m).subset (image_subset_range _ _)).isClosed_biUnion
      fun c _ => isClosed_cell m c
  have key : ∀ (k : ℕ) (C : Finset ((Fin d → ℕ)ᵒᵈ × (Fin d → ℕ))), C.card = k →
      (∀ c ∈ C, ∃ y₀, carrier m y₀ = c) → (∀ c ∈ C, ∀ y ∈ cell m c, carrier m y ∈ C) →
      ∃ s' : (I^(Fin d)) → W, ContinuousOn s' (L₀ ∪ ⋃ c ∈ C, cell m c) ∧
        (∀ y ∈ L₀ ∪ ⋃ c ∈ C, cell m c, π (s' y) = e y) ∧ EqOn s' s L₀ := by
    intro k
    induction k with
    | zero =>
      intro C hC _ _
      obtain rfl := Finset.card_eq_zero.1 hC
      refine ⟨s, ?_, ?_, fun _ _ => rfl⟩
      · simpa using hs.mono hL₀D
      · simpa using fun y hy => hπs y (hL₀D hy)
    | succ k ih =>
      intro C hC hr hl
      obtain ⟨c, hc⟩ := C.exists_maximal (Finset.card_pos.1 (hC ▸ k.succ_pos))
      obtain ⟨y₀, rfl⟩ := hr c hc.1
      have hmax : ∀ c' ∈ C.erase (carrier m y₀), ¬ carrier m y₀ ≤ c' := fun c' hc' hle =>
        (Finset.mem_erase.1 hc').1 (le_antisymm (hc.2 (Finset.mem_erase.1 hc').2 hle) hle)
      obtain ⟨s', hs', hπs', hss'⟩ := ih (C.erase (carrier m y₀))
        (by rw [Finset.card_erase_of_mem hc.1, hC, Nat.add_sub_cancel])
        (fun c' hc' => hr c' (Finset.mem_erase.1 hc').2)
        fun c' hc' y hy => Finset.mem_erase.2
          ⟨fun h => hmax c' hc' (h ▸ hy), hl c' (Finset.mem_erase.1 hc').2 y hy⟩
      have hU : L₀ ∪ ⋃ c ∈ C, cell m c =
          (L₀ ∪ ⋃ c ∈ C.erase (carrier m y₀), cell m c) ∪ cell m (carrier m y₀) := by
        conv_lhs => rw [← Finset.insert_erase hc.1, Finset.set_biUnion_insert]
        rw [union_assoc, union_comm (cell m _)]
      rw [hU]
      by_cases hD : cell m (carrier m y₀) ⊆ D
      · rw [union_eq_self_of_subset_right ((hL₀c y₀ hD).trans subset_union_left)]
        exact ⟨s', hs', hπs', hss'⟩
      · obtain ⟨s'', h1, h2, h3⟩ := exists_extension_cell hπ e (Nat.cast_pos.1 hm') y₀
          (hL₀.union (isClosed_biUnion_finset fun c _ => isClosed_cell m c)) (fun y hy => by
            constructor
            · rintro (h | h) heq
              · exact hD (heq ▸ h)
              · obtain ⟨c', hc', hy'⟩ := mem_iUnion₂.1 h
                exact hmax c' hc' (heq ▸ hy')
            · exact fun hne => Or.inr (mem_iUnion₂.2
                ⟨carrier m y, Finset.mem_erase.2 ⟨hne, hl _ hc.1 y hy⟩, le_refl (carrier m y)⟩))
          hs' hπs'
        exact ⟨s'', h1, h2, fun y hy => (h3 (Or.inl hy)).trans (hss' hy)⟩
  obtain ⟨g, h1, h2, h3⟩ := key _ (finite_range_carrier m).toFinset rfl
    (fun c hc => (finite_range_carrier m).mem_toFinset.1 hc)
    fun c _ y _ => (finite_range_carrier m).mem_toFinset.2 ⟨y, rfl⟩
  have huniv : L₀ ∪ ⋃ c ∈ (finite_range_carrier (d := d) m).toFinset, cell m c = univ :=
    eq_univ_of_forall fun y => Or.inr (mem_iUnion₂.2
      ⟨carrier m y, (finite_range_carrier m).mem_toFinset.2 ⟨y, rfl⟩, le_refl (carrier m y)⟩)
  rw [huniv] at h1 h2
  refine ⟨⟨g, continuousOn_univ.1 h1⟩, ContinuousMap.ext fun y => h2 y (mem_univ y), fun y hy =>
    h3 fun z hz => hy z ?_ ?_⟩
  · refine (dist_pi_le_iff hδ.le).2 fun i => ?_
    have h := mem_cell_iff.1 hz i
    change ((⌊m * (y i : ℝ)⌋₊ : ℕ) : ℝ) ≤ _ ∧ _ ≤ ((⌈m * (y i : ℝ)⌉₊ : ℕ) : ℝ) at h
    have h4 := Nat.lt_floor_add_one (m * (y i : ℝ))
    have h5 := Nat.ceil_lt_add_one (mul_nonneg hm'.le (y i).2.1)
    have h6 : m * |(z i : ℝ) - y i| ≤ 1 := by
      rw [← abs_of_pos hm', ← abs_mul, abs_le, mul_sub]
      constructor <;> linarith [h.1, h.2]
    have h7 : 1 ≤ m * δ := by
      rw [← inv_mul_cancel₀ hδ.ne']
      exact mul_le_mul_of_nonneg_right hm.le hδ.le
    exact le_of_mul_le_mul_left (h6.trans h7) hm'
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    have h := mem_cell_iff.1 hz i
    change ((⌊m * (y i : ℝ)⌋₊ : ℕ) : ℝ) ≤ _ ∧ _ ≤ ((⌈m * (y i : ℝ)⌉₊ : ℕ) : ℝ) at h
    rcases hi with hi | hi
    · left
      have h0 : (y i : ℝ) = 0 := congrArg Subtype.val hi
      rw [h0, mul_zero, Nat.ceil_zero, Nat.cast_zero] at h
      exact Subtype.ext (le_antisymm (nonpos_of_mul_nonpos_right h.2 hm') (z i).2.1)
    · right
      have h0 : (y i : ℝ) = 1 := congrArg Subtype.val hi
      rw [h0, mul_one, Nat.floor_natCast] at h
      exact Subtype.ext (le_antisymm (z i).2.2 (le_of_mul_le_mul_left (by simpa using h.1) hm'))

end SectionExtension
