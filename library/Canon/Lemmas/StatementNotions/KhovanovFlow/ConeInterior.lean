/-
The interiors of the cells over the cube are convex open sets.
-/
import Canon.Lemmas.Burnside.CubeConstantVanishing
import Canon.Lemmas.StatementNotions.KhovanovFlow.ConeCellular
import Canon.Lemmas.StatementNotions.KhovanovFlow.Dropped
import Canon.Lemmas.StatementNotions.KhovanovFlow.PermutohedronFaces

/-!
# The interiors of the cells over the cube

The cell of a vertex `u` of the cube is the product of `[0, 1]`, of a permutohedron and of a cube.
Its interior is a convex open set of a vector space.

## Main definitions

* `StatementNotions.KhovanovFlow.ConeDirection u K`: the vector space.
* `StatementNotions.KhovanovFlow.coneInterior u K`: the convex open set.
* `StatementNotions.KhovanovFlow.coneChart u K`: its map to the cell.

## Main results

* `StatementNotions.KhovanovFlow.finrank_coneDirection`: the dimension of the cell.
* `StatementNotions.KhovanovFlow.isOpenEmbedding_coneChart`,
  `StatementNotions.KhovanovFlow.range_coneChart`: the map is an open embedding onto the interior.
-/

open Burnside Module Set Topology

namespace StatementNotions.KhovanovFlow

/-- A continuous map `k` of an open set `U` that has a continuous injective inverse `g` defined on a
whole space is an open embedding, and its image is the preimage of `U` under `g`. -/
theorem isOpenEmbedding_of_inverse {X W : Type*} [TopologicalSpace X] [TopologicalSpace W]
    {U : Set W} (hU : IsOpen U) {g : X → W} (hg : Continuous g) (hgi : Function.Injective g)
    {k : U → X} (hk : Continuous k) (hgk : ∀ y, g (k y) = y) :
    IsOpenEmbedding k ∧ range k = g ⁻¹' U := by
  have h : range k = g ⁻¹' U := by
    ext a
    constructor
    · rintro ⟨y, rfl⟩
      rw [mem_preimage, hgk]
      exact y.2
    · exact fun ha => ⟨⟨g a, ha⟩, hgi (hgk _)⟩
  refine ⟨⟨IsEmbedding.of_comp hk hg ?_, h ▸ hU.preimage hg⟩, h⟩
  have h1 : g ∘ k = Subtype.val := funext hgk
  rw [h1]
  exact IsEmbedding.subtypeVal

/-- The numbers that are zero if `q` holds: a line or a point. -/
def heights (q : Prop) : Submodule ℝ ℝ where
  carrier := {s | q → s = 0}
  add_mem' ha hb h := by rw [ha h, hb h, add_zero]
  zero_mem' _ := rfl
  smul_mem' c s hs h := by rw [hs h, smul_zero]

variable {n : ℕ}

/-- The vector space of the directions of the cell of a vertex `u`. -/
abbrev ConeDirection (u : Cube n) (K : ℕ) : Type :=
  heights (u = bottom n) × tangent (dropped u (bottom n)) × (Fin K → ℝ)

/-- The number of coordinates that drop from `u` to `(0, …, 0)` is the weight of `u`. -/
theorem card_dropped_bottom (u : Cube n) : (dropped u (bottom n)).card = u.weight := by
  have h := FlowCategory.card_dropped_add_weight (toBottom u)
  have h0 : (bottom n).weight = 0 := by simp [Cube.weight]
  rwa [h0, add_zero] at h

/-- The dimension of the cell of a vertex `u`. -/
theorem finrank_coneDirection (u : Cube n) (K : ℕ) :
    finrank ℝ (ConeDirection u K) = u.weight + K := by
  rw [finrank_prod, finrank_prod, finrank_fin_fun, ← add_assoc]
  congr 1
  have h := card_dropped_bottom u
  by_cases hu : u = bottom n
  · subst hu
    have h1 : heights (bottom n = bottom n) = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun s hs => hs rfl
    have h2 : tangent (dropped (bottom n) (bottom n)) = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun τ hτ => funext fun i => hτ.1 i ?_
      rw [dropped_self]
      exact Finset.notMem_empty i
    have h3 : (bottom n).weight = 0 := by simp [Cube.weight]
    rw [h1, h2, finrank_bot, finrank_bot, h3]
  · have h1 : heights (u = bottom n) = ⊤ := by
      refine (Submodule.eq_top_iff').2 fun s h => absurd h hu
    have h2 : (dropped u (bottom n)).Nonempty := by
      refine Finset.card_pos.1 (h ▸ Nat.pos_of_ne_zero fun h0 => hu ?_)
      exact Cube.eq_zero_of_weight_eq_zero h0
    rw [h1, finrank_top, finrank_self, ← h, ← finrank_tangent h2, add_comm]

/-- The interior of the cell of a vertex `u`, moved so that the centre of the permutohedron lies at
the origin. -/
def coneInterior (u : Cube n) (K : ℕ) : Set (ConeDirection u K) :=
  {w | (u ≠ bottom n → 0 < (w.1 : ℝ) ∧ (w.1 : ℝ) < 1) ∧
    (∀ T ⊂ dropped u (bottom n), T.Nonempty →
      0 < slack (faceCenter (dropped u (bottom n)) ∅ + (w.2.1 : Fin n → ℝ)) T) ∧
    ∀ j, 0 < w.2.2 j ∧ w.2.2 j < 1}

/-- The interior is open. -/
theorem isOpen_coneInterior (u : Cube n) (K : ℕ) : IsOpen (coneInterior u K) := by
  have key : ∀ {f : ConeDirection u K → ℝ}, Continuous f → IsOpen {w | 0 < f w ∧ f w < 1} :=
    fun hf => (isOpen_lt continuous_const hf).inter (isOpen_lt hf continuous_const)
  have h1 : IsOpen {w : ConeDirection u K | u ≠ bottom n → 0 < (w.1 : ℝ) ∧ (w.1 : ℝ) < 1} := by
    by_cases hu : u = bottom n
    · simp [hu]
    · simp only [ne_eq, hu, not_false_eq_true, forall_const]
      exact key (f := fun w => (w.1 : ℝ)) (by fun_prop)
  have h2 : IsOpen {w : ConeDirection u K | ∀ T ⊂ dropped u (bottom n), T.Nonempty →
      0 < slack (faceCenter (dropped u (bottom n)) ∅ + (w.2.1 : Fin n → ℝ)) T} := by
    simp only [ofPred_forall]
    refine isOpen_iInter_of_finite fun T => isOpen_iInter_of_finite fun _ =>
      isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const ?_
    exact continuous_slack.comp (by fun_prop)
  have h3 : IsOpen {w : ConeDirection u K | ∀ j, 0 < w.2.2 j ∧ w.2.2 j < 1} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun j => key (f := fun w => w.2.2 j) (by fun_prop)
  exact h1.inter (h2.inter h3)

/-- The interior is convex. -/
theorem convex_coneInterior (u : Cube n) (K : ℕ) : Convex ℝ (coneInterior u K) := by
  have key : ∀ {x y a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → 0 < x ∧ x < 1 → 0 < y ∧ y < 1 →
      0 < a * x + b * y ∧ a * x + b * y < 1 := fun {x y a b} ha hb hab hx hy =>
    convex_Ioo (𝕜 := ℝ) 0 1 hx hy ha hb hab
  intro w hw w' hw' a b ha hb hab
  refine ⟨fun hu => key ha hb hab (hw.1 hu) (hw'.1 hu), fun T hT hT0 => ?_, fun j =>
    key ha hb hab (hw.2.2 j) (hw'.2.2 j)⟩
  have h : faceCenter (dropped u (bottom n)) ∅ + ((a • w + b • w').2.1 : Fin n → ℝ) =
      a • (faceCenter (dropped u (bottom n)) ∅ + (w.2.1 : Fin n → ℝ)) +
        b • (faceCenter (dropped u (bottom n)) ∅ + (w'.2.1 : Fin n → ℝ)) := by
    have h1 : faceCenter (dropped u (bottom n)) ∅ =
        (a + b) • faceCenter (dropped u (bottom n)) ∅ := by
      rw [hab, one_smul]
    have h2 : ((a • w + b • w').2.1 : Fin n → ℝ) = a • (w.2.1 : Fin n → ℝ) + b • w'.2.1 := rfl
    rw [h2]
    nth_rw 1 [h1]
    module
  rw [h, slack_combo hab]
  exact convex_Ioi (𝕜 := ℝ) (0 : ℝ) (hw.2.1 T hT hT0) (hw'.2.1 T hT hT0) ha hb hab

/-- A point of the interior gives a point of the permutohedron. -/
theorem add_mem_permutohedron {u : Cube n} {K : ℕ} {w : ConeDirection u K}
    (hw : w ∈ coneInterior u K) :
    faceCenter (dropped u (bottom n)) ∅ + (w.2.1 : Fin n → ℝ) ∈
      permutohedron (dropped u (bottom n)) := by
  have hc := faceCenter_mem (Finset.empty_subset (dropped u (bottom n)))
  refine mem_permutohedron_iff.2 ⟨fun i hi => ?_, ?_, fun T hT => ?_⟩
  · rw [Pi.add_apply, hc.1 i hi, w.2.1.2.1 i hi, add_zero]
  · rw [slack_add, slack_self hc, w.2.1.2.2, add_zero]
  · rcases T.eq_empty_or_nonempty with rfl | hT0
    · rw [slack_empty]
    · rcases hT.eq_or_ssubset with rfl | hT'
      · rw [slack_add, slack_self hc, w.2.1.2.2, add_zero]
      · exact (hw.2.1 T hT' hT0).le

/-- The map of the interior to the cell. -/
noncomputable def coneChart (u : Cube n) (K : ℕ) (w : coneInterior u K) :
    Cone u (Fin K → unitInterval) :=
  (⟨⟨w.1.1, by
      by_cases hu : u = bottom n
      · rw [w.1.1.2 hu]
        exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨(w.2.1 hu).1.le, (w.2.1 hu).2.le⟩⟩, fun hu => Subtype.ext (w.1.1.2 hu)⟩,
    ⟨_, add_mem_permutohedron w.2⟩, fun j => ⟨w.1.2.2 j, (w.2.2.2 j).1.le, (w.2.2.2 j).2.le⟩)

/-- The map of the cell to the vector space. -/
noncomputable def coneVector (u : Cube n) (K : ℕ) (k : Cone u (Fin K → unitInterval)) :
    ConeDirection u K :=
  (⟨k.1.1, fun hu => congrArg Subtype.val (k.1.2 hu)⟩,
    ⟨k.2.1 - faceCenter (dropped u (bottom n)) ∅,
      sub_mem_tangent k.2.1.2 (faceCenter_mem (Finset.empty_subset _))⟩, fun j => k.2.2 j)

theorem isOpenEmbedding_and_range_coneChart (u : Cube n) (K : ℕ) :
    IsOpenEmbedding (coneChart u K) ∧
      range (coneChart u K) = coneVector u K ⁻¹' coneInterior u K := by
  refine isOpenEmbedding_of_inverse (isOpen_coneInterior u K) ?_ ?_ ?_ ?_
  · unfold coneVector
    fun_prop
  · intro k k' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨h2, h3⟩ := Prod.mk.inj h2
    have h4 : (k.1.1 : ℝ) = k'.1.1 := congrArg (fun s : heights (u = bottom n) => (s : ℝ)) h1
    exact Prod.ext (Subtype.ext (Subtype.ext h4)) (Prod.ext
      (Subtype.ext (sub_left_injective (congrArg Subtype.val h2))) (funext fun j =>
        Subtype.ext (congrFun h3 j)))
  · unfold coneChart
    fun_prop
  · intro w
    refine Prod.ext rfl (Prod.ext (Subtype.ext ?_) rfl)
    exact add_sub_cancel_left _ _

/-- The map is an open embedding. -/
theorem isOpenEmbedding_coneChart (u : Cube n) (K : ℕ) : IsOpenEmbedding (coneChart u K) :=
  (isOpenEmbedding_and_range_coneChart u K).1

/-- The image of the map is the interior of the cell. -/
theorem range_coneChart (u : Cube n) (K : ℕ) :
    range (coneChart u K) = (coneBoundary u {b | ∃ j, b j = 0 ∨ b j = 1})ᶜ := by
  rw [(isOpenEmbedding_and_range_coneChart u K).2]
  ext k
  have hI : ∀ t : unitInterval, 0 < (t : ℝ) ∧ (t : ℝ) < 1 ↔ ¬ (t = 0 ∨ t = 1) := by
    intro t
    rw [not_or, unitInterval.coe_pos, unitInterval.coe_lt_one, unitInterval.pos_iff_ne_zero,
      unitInterval.lt_one_iff_ne_one]
  have hc : faceCenter (dropped u (bottom n)) ∅ + ((coneVector u K k).2.1 : Fin n → ℝ) = k.2.1 :=
    add_sub_cancel _ _
  simp only [mem_preimage, coneInterior, mem_ofPred_eq, hc, coneBoundary, mem_compl_iff, not_or]
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [not_and]
    exact forall_congr' fun _ => hI k.1.1
  · push Not
    refine forall_congr' fun T => forall_congr' fun hT => forall_congr' fun hT0 => ?_
    exact (slack_nonneg k.2.1.2 hT.subset).lt_iff_ne.trans ne_comm
  · rw [not_exists]
    exact forall_congr' fun j => hI (k.2.2 j)

end StatementNotions.KhovanovFlow
