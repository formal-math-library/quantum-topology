/-
Two parallel morphisms with opposite frames.
-/
import Canon.Lemmas.BoxMap.WedgeSuspension
import Canon.Lemmas.Burnside.CubeArrowFunctor
import Canon.Lemmas.Burnside.PointFunctor
import Canon.Lemmas.Burnside.RealizationOne
import Canon.Lemmas.RelativeCohomology.BundleHomeomorph
import Canon.Lemmas.StatementNotions.FlowCategory.Laws
import Canon.Lemmas.StatementNotions.KhovanovFlow.PermutohedronSpan
import Canon.Lemmas.Topology.FormalSuspension
import Canon.StatementNotions.FlowRealization

/-!
# Two parallel morphisms with opposite frames

Let a diagram on the cube of dimension one have one element at each end and two morphisms between
them. The two morphisms can be framed in such a way that their frames are opposite. Then the upper
cell of the space of Cohen, Jones and Segal is attached with the degree zero, so that the lower cell
gives a class of degree zero.

The framings of the flow category of the diagram that come from the cube are not of this kind.
-/

namespace StatementNotions.OppositeFrames

open CategoryTheory Burnside Topology FlowCategory

variable {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube 1)) FiniteSet.{0}}

/-- The unit vector of the one coordinate that is not one of the `rᵢ`. -/
noncomputable def e : FlowSpace fun _ : Fin 1 => 1 :=
  EuclideanSpace.single (.inr ⟨0, 0⟩) 1

theorem e_inl (i : Fin 1) : e (.inl i) = 0 := by
  simp [e]

theorem e_inr (k : Σ _ : Fin 1, Fin 1) : e (.inr k) = 1 := by
  obtain ⟨i, j⟩ := k
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  simp [e]

theorem e_ne_zero : e ≠ 0 := fun h => one_ne_zero ((e_inr ⟨0, 0⟩).symm.trans (by rw [h]; rfl))

/-- The number of ones of the vertex of an object. -/
def ones (x : FlowCategory F) : ℕ :=
  x.vertex.weight

theorem ones_le (x : FlowCategory F) : ones x ≤ 1 :=
  x.vertex.weight_le

/-- A morphism is an identity or goes from the vertex with a one to the other vertex. -/
theorem eq_id_or_ones_eq {x y : FlowCategory F} (f : x ⟶ y) :
    (⟨y, f⟩ : Σ y : FlowCategory F, x ⟶ y) = ⟨x, 𝟙 x⟩ ∨
      ones x = 1 ∧ ones y = 0 :=
  (eq_id_or_weight_lt f).imp_right fun h => by
    have := ones_le x
    change ones y < ones x at h
    omega

theorem vectorSpan_eq_bot (S : Finset (Fin 1)) : vectorSpan ℝ (permutohedron S) = ⊥ := by
  rw [KhovanovFlow.vectorSpan_permutohedron, eq_bot_iff]
  intro τ hτ
  refine funext fun i => ?_
  obtain rfl : i = 0 := Subsingleton.elim _ _
  by_cases hi : 0 ∈ S
  · have h := hτ.2
    rwa [Finset.eq_singleton_iff_unique_mem.2 ⟨hi, fun _ _ => Subsingleton.elim _ _⟩,
      Finset.sum_singleton] at h
  · exact hτ.1 0 hi

instance (S : Finset (Fin 1)) : Subsingleton (permutohedron S) :=
  ⟨fun p q => Subtype.ext (sub_eq_zero.1 ((Submodule.mem_bot ℝ).1
    (vectorSpan_eq_bot S ▸ vsub_mem_vectorSpan ℝ p.2 q.2)))⟩

/-- The points of the morphisms that are given by numbers. -/
noncomputable def points (r : ∀ ⦃x y : FlowCategory F⦄, x.Sheet y → ℝ) ⦃x y : FlowCategory F⦄
    (f : x ⟶ y) : FlowSpace fun _ : Fin 1 => 1 :=
  r f.1 • e

/-- The frames of the morphisms that are given by numbers. -/
noncomputable def frames (r : ∀ ⦃x y : FlowCategory F⦄, x.Sheet y → ℝ) ⦃x y : FlowCategory F⦄
    (f : x ⟶ y) (_ : Σ _ : Fin 1, Fin 1) : FlowSpace fun _ : Fin 1 => 1 :=
  points r f

theorem points_inl (r : ∀ ⦃x y : FlowCategory F⦄, x.Sheet y → ℝ) {x y : FlowCategory F} (f : x ⟶ y)
    (i : Fin 1) : points r f (.inl i) = 0 := by
  rw [points, PiLp.smul_apply, e_inl, smul_zero]

section

variable {r : ∀ ⦃x y : FlowCategory F⦄, x.Sheet y → ℝ}
  (hr : ∀ x : FlowCategory F, r (Sheet.id x) = 0)

include hr

theorem points_comp {x y z : FlowCategory F} (f : x ⟶ y) (h : y ⟶ z) :
    points r (f ≫ h) = points r f + points r h := by
  have h0 : ∀ x : FlowCategory F, points r (𝟙 x) = 0 := fun x =>
    (congrArg (· • e) (hr x)).trans (zero_smul _ _)
  rcases eq_id_or_ones_eq f with hf | hf
  · cases hf
    rw [Category.id_comp, h0, zero_add]
  rcases eq_id_or_ones_eq h with hh | hh
  · cases hh
    rw [Category.comp_id, h0, add_zero]
  · omega

theorem points_eq_zero {x y : FlowCategory F} (f : x ⟶ y) (h : ¬ (ones y = 0 ∧ 0 < ones x)) :
    points r f = 0 := by
  rcases eq_id_or_ones_eq f with hf | hf
  · cases hf
    exact (congrArg (· • e) (hr x)).trans (zero_smul _ _)
  · omega

theorem isBetween_points {x y : FlowCategory F} (f : x ⟶ y) :
    (points r f).IsBetween (ones y) (ones x) := by
  refine ⟨fun i _ => points_inl r f i, fun k hk => ?_⟩
  rw [points_eq_zero hr f fun h => hk (by have := k.1.2; omega)]
  rfl

end

/-- The signs of the morphisms of the flow category: every object over the vertex with a one has
exactly one morphism of either sign. -/
structure IsSign (σ : ∀ ⦃x y : FlowCategory F⦄, x.Sheet y → ℝ) : Prop where
  id : ∀ x : FlowCategory F, σ (Sheet.id x) = 0
  abs_eq_one : ∀ ⦃x y : FlowCategory F⦄ (s : x.Sheet y),
    ones y < ones x → |σ s| = 1
  eq_of_eq : ∀ ⦃x y x' y' : FlowCategory F⦄ (s : x.Sheet y) (s' : x'.Sheet y'),
    ones y < ones x → ones y' < ones x' → σ s = σ s' →
      (⟨x, y, s⟩ : Σ x y : FlowCategory F, x.Sheet y) = ⟨x', y', s'⟩
  exists_eq : ∀ (x : FlowCategory F) (r : ℝ), ones x = 1 → |r| = 1 →
    ∃ (y : FlowCategory F) (s : x.Sheet y), ones y = 0 ∧ σ s = r

variable {σ : ∀ ⦃x y : FlowCategory F⦄, x.Sheet y → ℝ}

theorem flowTube_eq {x y : FlowCategory F} (f : x ⟶ y) (c : (Σ _ : Fin 1, Fin 1) → ℝ) :
    flowTube (points σ) (frames (-σ)) f c = (σ f.1 * (1 - c ⟨0, 0⟩)) • e := by
  rw [flowTube, Fintype.sum_sigma, Fin.sum_univ_one, Fin.sum_univ_one]
  change σ f.1 • e + c ⟨0, 0⟩ • -σ f.1 • e = _
  rw [smul_smul, ← add_smul]
  congr 1
  ring

theorem IsSign.abs_flowTube (h : IsSign σ) {x y : FlowCategory F} (f : x ⟶ y)
    (hxy : ones y < ones x) {c : (Σ _ : Fin 1, Fin 1) → ℝ}
    (hc : ∀ k, |c k| ≤ 1 / 2) (k : Σ _ : Fin 1, Fin 1) :
    |flowTube (points σ) (frames (-σ)) f c (.inr k)| = 1 - c ⟨0, 0⟩ := by
  rw [flowTube_eq, PiLp.smul_apply, e_inr, smul_eq_mul, mul_one, abs_mul, h.abs_eq_one _ hxy,
    one_mul, abs_of_pos (by linarith [(abs_le.1 (hc ⟨0, 0⟩)).2])]

theorem IsSign.eq_of_flowTube_eq (h : IsSign σ) {x y x' y' : FlowCategory F} (f : x ⟶ y)
    (f' : x' ⟶ y') (hxy : ones y < ones x)
    (hxy' : ones y' < ones x') {c c' : (Σ _ : Fin 1, Fin 1) → ℝ}
    (hc : ∀ k, |c k| ≤ 1 / 2) (hc' : ∀ k, |c' k| ≤ 1 / 2)
    (he : flowTube (points σ) (frames (-σ)) f c = flowTube (points σ) (frames (-σ)) f' c') :
    (⟨x, y, f⟩ : Σ x y : FlowCategory F, x ⟶ y) = ⟨x', y', f'⟩ ∧ c = c' := by
  have h1 := h.abs_flowTube f hxy hc ⟨0, 0⟩
  rw [he, h.abs_flowTube f' hxy' hc' ⟨0, 0⟩] at h1
  rw [flowTube_eq, flowTube_eq, h1] at he
  have h2 := (abs_le.1 (hc ⟨0, 0⟩)).2
  have h3 := h.eq_of_eq f.1 f'.1 hxy hxy'
    (mul_right_cancel₀ (by linarith) (smul_left_injective ℝ e_ne_zero he))
  obtain ⟨s, p⟩ := f
  obtain ⟨s', p'⟩ := f'
  cases h3
  obtain rfl : p = p' := Subsingleton.elim _ _
  refine ⟨rfl, funext fun ⟨i, j⟩ => ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  linarith

/-- The tubes around the point zero. -/
theorem flowTube_zero (r : ∀ ⦃x y : FlowCategory F⦄, x.Sheet y → ℝ) {x y : FlowCategory F}
    (f : x ⟶ y) (c : (Σ _ : Fin 1, Fin 1) → ℝ) :
    flowTube (points fun _ _ _ => 0) (frames r) f c = (c ⟨0, 0⟩ * r f.1) • e := by
  rw [flowTube, Fintype.sum_sigma, Fin.sum_univ_one, Fin.sum_univ_one, mul_smul]
  exact (congrArg (· + _) (zero_smul ℝ e)).trans (zero_add _)

/-- The points that are given by signs lie in these tubes. -/
theorem IsSign.points_eq (h : IsSign σ) {x y : FlowCategory F} (f : x ⟶ y) :
    points σ f = (σ f.1 * ((ones x : ℝ) - ones y)) • e := by
  refine congrArg (· • e) ?_
  rcases eq_id_or_ones_eq f with hf | ⟨hx, hy⟩
  · cases hf
    exact (h.id x).trans (mul_eq_zero_of_left (h.id x) _).symm
  · rw [hx, hy, Nat.cast_one, Nat.cast_zero, sub_zero, mul_one]

/-- The space of Cohen, Jones and Segal. -/
noncomputable abbrev space (σ : ∀ ⦃x y : FlowCategory F⦄, x.Sheet y → ℝ) : PointedTopCat.{0} :=
  flowRealization (ones (F := F)) (points σ) (frames (-σ)) (1 / 2) 2

/-- The coordinate of a point of the circle that belongs to a point of a cell. -/
noncomputable def height (x : FlowCategory F) (a : FlowSpace fun _ : Fin 1 => 1) : ℝ :=
  if ones x = 0 then a (.inr ⟨0, 0⟩) + 1 / 2
  else 3 / 2 - max |a (.inr ⟨0, 0⟩)| (a (.inl 0))

/-- The map of the cells to the circle. -/
noncomputable def toCircle :
    FlowCells (ones (F := F)) (1 / 2) 2 (fun _ : Fin 1 => 1) →
      BoxMap.Wedge PUnit.{1} 1
  | .inl _ => .base
  | .inr ⟨x, a⟩ => .mk PUnit.unit fun _ => Set.projIcc 0 1 zero_le_one (height x a)

theorem continuous_toCircle : Continuous (toCircle (F := F)) := by
  refine continuous_sum_dom.2 ⟨continuous_const, continuous_sigma fun x => ?_⟩
  refine (BoxMap.Wedge.continuous_mk PUnit.unit).comp (continuous_pi fun _ =>
    continuous_projIcc.comp ?_)
  unfold height
  split_ifs <;> fun_prop

theorem mk_projIcc_eq_base {r : ℝ} (h : r ≤ 0 ∨ 1 ≤ r) :
    BoxMap.Wedge.mk PUnit.unit.{1} (fun _ : Fin 1 => Set.projIcc 0 1 zero_le_one r) = .base := by
  refine (BoxMap.Wedge.mk_eq_base_iff _ _).2 ⟨0, h.imp (fun h => ?_) fun h => ?_⟩
  · exact Set.projIcc_of_le_left _ h
  · exact Set.projIcc_of_right_le _ h

theorem smul_e_mem_cell {m : ℕ} (hm : m = 0) {c : ℝ} (hc : |c| ≤ 1 / 2) :
    c • e ∈ FlowSpace.cell (fun _ : Fin 1 => 1) (1 / 2) 2 m := by
  subst hm
  intro i
  rw [if_neg (Nat.not_lt_zero _), if_neg (Nat.not_lt_zero _)]
  refine ⟨by rw [PiLp.smul_apply, e_inl, smul_zero], fun k => ?_⟩
  rwa [PiLp.smul_apply, e_inr, smul_eq_mul, mul_one]

theorem IsSign.toCircle_eq_of_rel (h : IsSign σ)
    (c c' : FlowCells (ones (F := F)) (1 / 2) 2 (fun _ : Fin 1 => 1))
    (hc : FlowRel _ (flowTube (points σ) (frames (-σ))) (1 / 2) 2 c c') :
    toCircle c = toCircle c' := by
  rcases hc with ⟨x, y, a, b, ⟨hxy, f, hf⟩, rfl, rfl⟩ | ⟨x, a, ha, hg, rfl, rfl⟩
  · have hx := ones_le x
    have hb : |b.1 (.inr ⟨0, 0⟩)| ≤ 1 / 2 := ((b.2 0).2 0).trans_eq (if_neg (by omega))
    have hf' : ∀ κ, a.1 κ = ((σ f.1 * (1 - b.1 (.inr ⟨0, 0⟩))) • e) κ := fun κ => by
      rw [← flowTube_eq f fun k => b.1 (.inr k)]
      exact (hf κ).trans (if_pos ⟨by omega, by omega⟩)
    have h1 : |a.1 (.inr ⟨0, 0⟩)| = 1 - b.1 (.inr ⟨0, 0⟩) := by
      rw [hf', PiLp.smul_apply, e_inr, smul_eq_mul, mul_one, abs_mul, h.abs_eq_one _ hxy, one_mul,
        abs_of_pos (by linarith [(abs_le.1 hb).2])]
    have h2 : height x a.1 = height y b.1 := by
      rw [height, height, if_neg (by omega), if_pos (by omega), h1, hf', PiLp.smul_apply, e_inl,
        smul_zero, max_eq_left (by linarith [(abs_le.1 hb).2])]
      ring
    exact congrArg (fun r => BoxMap.Wedge.mk PUnit.unit fun _ => Set.projIcc 0 1 zero_le_one r) h2
  · refine mk_projIcc_eq_base ?_
    by_contra hcon
    rw [not_or, not_le, not_le] at hcon
    obtain ⟨h1, h2⟩ := hcon
    have h3 := (a.2 0).1
    rw [height] at h1 h2
    split_ifs at h1 h2 with hx
    · refine ha fun i => ?_
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rw [if_neg (by omega)] at h3 ⊢
      refine ⟨h3, fun k => ?_⟩
      obtain rfl : k = 0 := Subsingleton.elim _ _
      rw [if_neg (by omega), abs_lt]
      constructor <;> linarith
    have hx' : ones x = 1 := by
      have := ones_le x
      omega
    have h4 := le_max_left |a.1 (.inr ⟨0, 0⟩)| (a.1 (.inl 0))
    have h5 := le_max_right |a.1 (.inr ⟨0, 0⟩)| (a.1 (.inl 0))
    have h0 : ((0 : Fin 1) : ℕ) < ones x := Nat.pos_of_ne_zero hx
    rw [if_pos h0] at h3
    have h6 : a.1 (.inl 0) = 0 := by
      refine le_antisymm (not_lt.1 fun h6 => ha fun i => ?_) h3.1
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rw [if_pos h0]
      refine ⟨⟨h6, by linarith⟩, fun k => ?_⟩
      obtain rfl : k = 0 := Subsingleton.elim _ _
      rw [if_pos h0]
      linarith
    rw [h6, max_eq_left (abs_nonneg _)] at h1 h2
    obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ, |r| = 1 ∧ r * |a.1 (.inr ⟨0, 0⟩)| = a.1 (.inr ⟨0, 0⟩) := by
      rcases abs_cases (a.1 (.inr ⟨0, 0⟩)) with h7 | h7
      · exact ⟨1, abs_one, by rw [h7.1, one_mul]⟩
      · exact ⟨-1, by simp, by rw [h7.1]; ring⟩
    obtain ⟨y, s, hy, rfl⟩ := h.exists_eq x r hx' hr
    have h7 := smul_e_mem_cell (c := 1 - |a.1 (.inr ⟨0, 0⟩)|) hy
      (abs_le.2 ⟨by linarith, by linarith⟩)
    let f : x ⟶ y := (s, ⟨_, KhovanovFlow.faceCenter_mem (Finset.empty_subset _)⟩)
    refine hg y ⟨_, h7⟩ ⟨by omega, f, fun κ => ?_⟩
    have h8 : σ s * (1 - ((1 - |a.1 (.inr ⟨0, 0⟩)|) • e) (.inr ⟨0, 0⟩)) = a.1 (.inr ⟨0, 0⟩) := by
      rw [PiLp.smul_apply, e_inr, smul_eq_mul, mul_one, sub_sub_cancel, hr']
    rw [if_pos ⟨by omega, by omega⟩, flowTube_eq]
    refine Eq.trans ?_ (congrArg (fun r => (r • e) κ) h8).symm
    dsimp only
    rcases κ with i | ⟨i, j⟩
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      rw [PiLp.smul_apply, h6, e_inl, smul_zero]
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rw [PiLp.smul_apply, e_inr, smul_eq_mul, mul_one]

/-- The circle that the lower cell forms is a retract. -/
theorem IsSign.exists_retraction (h : IsSign σ) {y : FlowCategory F} (hy : ones y = 0) :
    ∃ (f : C((space σ).right, BoxMap.Wedge PUnit.{1} 1))
      (g : C(BoxMap.Wedge PUnit.{1} 1, (space σ).right)),
      f (space σ).pt = .base ∧ g .base = (space σ).pt ∧ f.comp g = .id _ := by
  have hp : ∀ p : unitInterval, |(p : ℝ) - 1 / 2| ≤ 1 / 2 := fun p =>
    abs_le.2 ⟨by linarith [p.2.1], by linarith [p.2.2]⟩
  have hl : ∀ n, ¬ n < ones y := fun n => by rw [hy]; exact Nat.not_lt_zero n
  have hm : ∀ p : unitInterval,
      ((p : ℝ) - 1 / 2) • e ∈ FlowSpace.cell (fun _ : Fin 1 => 1) (1 / 2) 2 (ones y) :=
    fun p => smul_e_mem_cell hy (hp p)
  let q : (Σ _ : PUnit.{1}, Fin 1 → unitInterval) → (space σ).right := fun p =>
    flowPoint _ (points σ) (frames (-σ)) (1 / 2) 2 y ⟨_, hm (p.2 0)⟩
  have hq : ∀ p : (Σ _ : PUnit.{1}, Fin 1 → unitInterval) ⊕ PUnit.{1}, BoxMap.Wedge.Collapsed p →
      Sum.elim q (fun _ => (space σ).pt) p = (space σ).pt := by
    rintro (⟨_, p⟩ | _) hc
    · obtain ⟨j, hc⟩ := hc
      obtain rfl : j = 0 := Subsingleton.elim _ _
      refine Quot.sound (.inr ⟨y, _, fun h1 => ?_, fun z c h1 => absurd h1.1 (hl _), rfl, rfl⟩)
      have h2 : |(p 0 : ℝ) - 1 / 2| < 1 / 2 := by
        have h2 := (h1 0).2 0
        rwa [if_neg (hl _), PiLp.smul_apply, e_inr, smul_eq_mul, mul_one] at h2
      replace hc : p 0 = 0 ∨ p 0 = 1 := hc
      rcases hc with hc | hc <;> rw [hc, abs_lt] at h2 <;> norm_num at h2
    · rfl
  refine ⟨⟨Quot.lift toCircle h.toCircle_eq_of_rel, continuous_quot_lift _ continuous_toCircle⟩,
    ⟨Quot.lift _ fun p p' hc => (hq p hc.1).trans (hq p' hc.2).symm, continuous_quot_lift _
      (Continuous.sumElim ?_ continuous_const)⟩, rfl, rfl, ContinuousMap.ext fun z => ?_⟩
  · exact continuous_sigma fun _ => continuous_quot_mk.comp (continuous_inr.comp
      (continuous_sigmaMk.comp (Continuous.subtype_mk (by fun_prop) _)))
  · induction z using BoxMap.Wedge.ind with
    | hbase => rfl
    | hmk x p =>
      refine congrArg (BoxMap.Wedge.mk PUnit.unit) (funext fun j => ?_)
      obtain rfl : j = 0 := Subsingleton.elim _ _
      have h1 : height y (((p 0 : ℝ) - 1 / 2) • e) = p 0 := by
        rw [height, if_pos hy, PiLp.smul_apply, e_inr, smul_eq_mul, mul_one, sub_add_cancel]
      exact (congrArg (Set.projIcc 0 1 zero_le_one) h1).trans (Set.projIcc_val _ _)

/-- The upper cell is attached with the degree zero, so the lower cell gives a class of degree
zero. -/
theorem IsSign.not_subsingleton (h : IsSign σ) {y : FlowCategory F} (hy : ones y = 0) :
    ¬ Subsingleton (FormalSuspension.reducedCohomology ℤ ℤ ⟨space σ, -1⟩ 0) := by
  intro hs
  obtain ⟨f, g, hf, hg, hfg⟩ := h.exists_retraction hy
  have h1 := (FormalSuspension.reducedCohomologyEquiv ℤ ℤ ⟨space σ, -1⟩ (k := 1) (i := 0)
      (by norm_num)).symm.toEquiv.subsingleton
  obtain ⟨e⟩ := BoxMap.Wedge.nonempty_relativeCohomology_linearEquiv_of_unique ℤ ℤ PUnit.{1} 1
  have h2 := fun c => AlgebraicTopology.relativeCohomology.map_map_of_comp_eq_id ℤ ℤ 1 f g
    (S := {(space σ).pt}) (T := {(BoxMap.Wedge.base : BoxMap.Wedge PUnit.{1} 1)})
    (by simpa using hf) (by simpa using hg) hfg c
  exact zero_ne_one (e.symm.injective ((h2 (e.symm 0)).symm.trans
    ((congrArg _ (Subsingleton.elim _ _)).trans (h2 (e.symm 1)))))

theorem exists_sign {α : Type} (h : Nat.card α = 2) :
    ∃ τ : α → ℝ, (∀ a, |τ a| = 1) ∧ Function.Injective τ ∧ ∀ r, |r| = 1 → ∃ a, τ a = r := by
  have : Finite α := Nat.finite_of_card_ne_zero (by omega)
  let ε := Finite.equivFinOfCardEq h
  refine ⟨fun a => if ε a = 0 then 1 else -1, fun a => ?_, fun a a' h => ?_, fun r hr => ?_⟩
  · dsimp only
    split_ifs <;> simp
  · refine ε.injective ?_
    dsimp only at h
    generalize ε a = i at h
    generalize ε a' = j at h
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h
  · rcases (abs_eq zero_le_one).1 hr with rfl | rfl
    · exact ⟨ε.symm 0, by simp⟩
    · exact ⟨ε.symm 1, by simp⟩

theorem exists_isSign (hF : ∀ v : Cube 1, Nat.card (F.obj ⟨v⟩).carrier = 1)
    (hF' : ∀ {u v : Cube 1} (f : u ⟶ v),
      v.weight < u.weight → Nat.card (F.map f.toLoc).carrier = 2) :
    ∃ σ : ∀ ⦃x y : FlowCategory F⦄, x.Sheet y → ℝ, IsSign σ := by
  have h0 : ∀ {u v : Cube 1} (f : u ⟶ v), ∃ τ : (F.map f.toLoc).carrier → ℝ, (∀ a, |τ a| = 1) ∧
      (v.weight < u.weight → Function.Injective τ ∧ ∀ r, |r| = 1 → ∃ a, τ a = r) := by
    intro u v f
    by_cases h : v.weight < u.weight
    · obtain ⟨τ, h1, h2⟩ := exists_sign (hF' f h)
      exact ⟨τ, h1, fun _ => h2⟩
    · exact ⟨fun _ => 1, fun _ => abs_one, fun h' => absurd h' h⟩
  choose τ h1 h2 using @h0
  have hw : ((⟨fun _ => true⟩ : Cube 1).weight = 1) ∧ (⟨fun _ => false⟩ : Cube 1).weight = 0 := by
    decide
  have key : ∀ {u v : Cube 1},
      v.weight < u.weight → u = ⟨fun _ => true⟩ ∧ v = ⟨fun _ => false⟩ := by
    intro u v h
    rcases CubePlus.eq_or_eq_of_cube_one u with rfl | rfl <;>
      rcases CubePlus.eq_or_eq_of_cube_one v with rfl | rfl <;> simp [hw] at h ⊢
  have hs : ∀ v : Cube 1, Subsingleton (F.obj ⟨v⟩).carrier := fun v =>
    (Nat.card_eq_one_iff_unique.1 (hF v)).1
  refine ⟨fun x y s => ((x.vertex.weight : ℝ) - y.vertex.weight) * τ s.1 s.2.1, fun x => ?_,
    fun x y s h => ?_, fun x y x' y' s s' h h' he => ?_, fun x r hx hr => ?_⟩
  · rw [sub_self, zero_mul]
  · obtain ⟨hx, hy⟩ := key h
    rw [abs_mul, h1, hx, hy, hw.1, hw.2]
    norm_num
  · obtain ⟨u, a⟩ := x
    obtain ⟨v, b⟩ := y
    obtain ⟨u', a'⟩ := x'
    obtain ⟨v', b'⟩ := y'
    obtain ⟨rfl, rfl⟩ := key h
    obtain ⟨rfl, rfl⟩ := key h'
    obtain rfl : a = a' := Subsingleton.elim _ _
    obtain rfl : b = b' := Subsingleton.elim _ _
    obtain ⟨⟨⟨f⟩⟩, t, ht⟩ := s
    obtain ⟨⟨⟨f'⟩⟩, t', ht'⟩ := s'
    have h3 : ((⟨fun _ => true⟩ : Cube 1).weight : ℝ) - (⟨fun _ => false⟩ : Cube 1).weight = 1 := by
      rw [hw.1, hw.2]
      norm_num
    obtain rfl : t = t' := (h2 _ h).1 (mul_left_cancel₀ (h3 ▸ one_ne_zero) he)
    rfl
  · obtain ⟨u, a⟩ := x
    obtain rfl : u = ⟨fun _ => true⟩ := (CubePlus.eq_or_eq_of_cube_one u).resolve_right fun h => by
      have h3 := hw.2
      rw [← h] at h3
      exact zero_ne_one (h3.symm.trans hx)
    obtain ⟨b⟩ := (Nat.card_eq_one_iff_unique.1 (hF ⟨fun _ => false⟩)).2
    let f : (⟨fun _ => true⟩ : Cube 1) ⟶ ⟨fun _ => false⟩ := ⟨⟨fun _ => Bool.false_le _⟩⟩
    obtain ⟨t, ht⟩ := (h2 f (by rw [hw.1, hw.2]; exact zero_lt_one)).2 r hr
    refine ⟨⟨_, b⟩, ⟨f, t, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, hw.2, ?_⟩
    change (((⟨fun _ => true⟩ : Cube 1).weight : ℝ) - (⟨fun _ => false⟩ : Cube 1).weight) *
      τ f t = r
    rw [ht, hw.1, hw.2]
    norm_num

/-- The diagram with one element at each end and two morphisms between them. -/
noncomputable def twoArrows : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube 1)) FiniteSet.{0} :=
  cubeArrowFunctor (⟨Fin 2, inferInstance, fun _ => PUnit.unit, fun _ => PUnit.unit⟩ :
    Correspondence onePoint.{0} onePoint.{0})

theorem exists_isSign_twoArrows :
    ∃ σ : ∀ ⦃x y : FlowCategory twoArrows⦄, x.Sheet y → ℝ, IsSign σ := by
  refine exists_isSign (fun v => ?_) fun {u v} f hf => ?_
  · rcases CubePlus.eq_or_eq_of_cube_one v with rfl | rfl <;> exact Nat.card_unique (α := PUnit)
  · rcases CubePlus.eq_or_eq_of_cube_one u with rfl | rfl <;>
      rcases CubePlus.eq_or_eq_of_cube_one v with rfl | rfl
    · exact absurd hf (lt_irrefl _)
    · rw [twoArrows, cubeArrowFunctor_map]
      exact Nat.card_fin 2
    · exact absurd hf (by decide)
    · exact absurd hf (lt_irrefl _)

/-- There is a morphism from the upper object to the lower one. -/
theorem card_hom_ne_zero (a : (twoArrows.obj ⟨⟨fun _ => true⟩⟩).carrier)
    (b : (twoArrows.obj ⟨⟨fun _ => false⟩⟩).carrier) :
    Nat.card ((mk ⟨fun _ => true⟩ a : FlowCategory twoArrows) ⟶ mk ⟨fun _ => false⟩ b) ≠ 0 := by
  obtain ⟨σ, h⟩ := exists_isSign_twoArrows
  obtain ⟨⟨v, b⟩, s, hv, -⟩ := h.exists_eq (mk ⟨fun _ => true⟩ a) 1
    (by decide : (⟨fun _ => true⟩ : Cube 1).weight = 1) abs_one
  obtain rfl : v = ⟨fun _ => false⟩ := (CubePlus.eq_or_eq_of_cube_one v).resolve_left fun h => by
    subst h
    exact absurd (show (⟨fun _ => true⟩ : Cube 1).weight = 0 from hv) (by decide)
  exact Nat.card_ne_zero.2 ⟨⟨(s, ⟨_, KhovanovFlow.faceCenter_mem (Finset.empty_subset _)⟩)⟩,
    inferInstanceAs (Finite (Sheet _ _ × permutohedron _))⟩

/-- Morphisms of the cube flow category between objects of the same two levels are equal. -/
theorem sigma_eq {x y x' y' : CubeFlowCategory.{0} 1} (f : x ⟶ y) (f' : x' ⟶ y')
    (hx : ones x = ones x') (hy : ones y = ones y') :
    (⟨x, y, f⟩ : Σ x y : CubeFlowCategory.{0} 1, x ⟶ y) = ⟨x', y', f'⟩ := by
  have key : ∀ u v : Cube 1, u.weight = v.weight → u = v := fun u v h => by
    rcases CubePlus.eq_or_eq_of_cube_one u with rfl | rfl <;>
      rcases CubePlus.eq_or_eq_of_cube_one v with rfl | rfl
    exacts [rfl, absurd h (by decide), absurd h (by decide), rfl]
  obtain ⟨u, a⟩ := x
  obtain ⟨v, b⟩ := y
  obtain ⟨u', a'⟩ := x'
  obtain ⟨v', b'⟩ := y'
  obtain ⟨s, p⟩ := f
  obtain ⟨s', p'⟩ := f'
  obtain rfl := key u u' hx
  obtain rfl := key v v' hy
  obtain rfl : s = s' := (subsingleton_sheet (n := 1) ⟨u, a⟩ ⟨v, b⟩).elim s s'
  obtain rfl : p = p' := Subsingleton.elim _ _
  rfl

end StatementNotions.OppositeFrames
