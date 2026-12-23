import Canon.Lemmas.Links3.Proofs.Tangle.GenericJoined
import Canon.Lemmas.Links3.Proofs.Tangle.SlabOfBox
import Canon.Lemmas.Links3.Proofs.Tangle.VerticalFamily
import Canon.Lemmas.Tangle.DepthDiagram
import Canon.Lemmas.Tangle.GraphDiagram
import Canon.Lemmas.Tangle.RigidCollar
import Canon.Lemmas.Tangle.Ribbon.WordReverse
import Canon.Lemmas.Tangle.WidenBox
import Canon.Other.Proofs.Lemmas.Knot.TangleReidemeister.Endpoints

/-!
# Isotopies of plane diagrams in the slab and in a box

The proofs compare plane diagrams of tangles in the slab `ℝ² × [0, 1]` by
`Canon.Tangle.IsDiagramIsotopic`: a continuous family of generic projections joins them, and all
its members are vertical near the end points.  The official relation `TangleB.DiagramIsotopic` asks
for a smooth family of tangles in generic position in one box, without a condition near the end
points.  The two relations agree.

## Main results

* `Published3.Links.Slab.isDiagramIsotopic_iff`: the two relations.
-/

noncomputable section

open Set Filter Topology TangleB
open scoped ContDiff

namespace Published3.Links.Slab

variable {n m k l a c : ℕ} {R : ℝ} {T T' : Canon.Tangle n m}

/-! ### Numbering -/

/-- The tangle `S` in the box with other numbers for its arcs and circles. -/
def renumber (S : TangleB k l) (e : Fin a ≃ Fin k) (f : Fin c ≃ Fin l) : TangleB a c where
  width := S.width
  height := S.height
  width_pos := S.width_pos
  height_pos := S.height_pos
  arc i := S.arc (e i)
  circle j := S.circle (f j)
  arc_contDiff i := S.arc_contDiff (e i)
  circle_contDiff j := S.circle_contDiff (f j)
  circle_periodic j := S.circle_periodic (f j)
  arc_deriv_ne_zero i := S.arc_deriv_ne_zero (e i)
  circle_deriv_ne_zero j := S.circle_deriv_ne_zero (f j)
  arc_injective i i' t ht t' ht' h := by
    obtain ⟨h1, h2⟩ := S.arc_injective _ _ t ht t' ht' h
    exact ⟨e.injective h1, h2⟩
  circle_injective j j' t ht t' ht' h := by
    obtain ⟨h1, h2⟩ := S.circle_injective _ _ t ht t' ht' h
    exact ⟨f.injective h1, h2⟩
  arc_ne_circle i j := S.arc_ne_circle (e i) (f j)
  arc_mem_openBox i := S.arc_mem_openBox (e i)
  circle_mem_openBox j := S.circle_mem_openBox (f j)
  arc_zero_mem i := S.arc_zero_mem (e i)
  arc_one_mem i := S.arc_one_mem (e i)

/-- The numbers do not change the points of the tangle. -/
theorem carrier_renumber (S : TangleB k l) (e : Fin a ≃ Fin k) (f : Fin c ≃ Fin l) :
    (renumber S e f).carrier = S.carrier :=
  congrArg₂ (· ∪ ·) (e.surjective.iUnion_comp fun i => S.arc i '' Icc 0 1)
    (f.surjective.iUnion_comp fun j => range (S.circle j))

/-- The numbers do not change the points with their velocities. -/
theorem jets_renumber (S : TangleB k l) (e : Fin a ≃ Fin k) (f : Fin c ≃ Fin l) :
    (renumber S e f).jets = S.jets := by
  ext j
  exact or_congr (e.surjective.exists (p := fun i => ∃ t ∈ Icc (0 : ℝ) 1,
    j = (S.arc i t, deriv (S.arc i) t))).symm
    (f.surjective.exists (p := fun i => ∃ t, j = (S.circle i t, deriv (S.circle i) t))).symm

/-- The numbers do not matter for generic projections. -/
theorem hasGenericProjection_renumber_iff {S : TangleB k l} (e : Fin a ≃ Fin k)
    (f : Fin c ≃ Fin l) : (renumber S e f).HasGenericProjection ↔ S.HasGenericProjection := by
  rw [HasGenericProjection, HasGenericProjection, jets_renumber, carrier_renumber]

/-! ### From the box to the slab -/

/-- Near its end points an arc of a tangle in the slab has vertical velocities. -/
theorem exists_deriv_arc_eq_zero (T : Canon.Tangle n m) (i : Fin T.numArcs) (b : Fin 2) :
    ∃ ε > 0, ∀ t ∈ Icc (0 : ℝ) 1, |t - ((b : ℕ) : ℝ)| < ε →
      deriv (T.arc i) t 0 = 0 ∧ deriv (T.arc i) t 1 = 0 := by
  obtain ⟨ε, hε, hv⟩ := T.vertical_near_endpoint i b
  refine ⟨ε, hε, fun t ht hd => ?_⟩
  have key (j : Fin 3) (hj : ∀ u ∈ Icc (0 : ℝ) 1, |u - ((b : ℕ) : ℝ)| < ε →
      T.arc i u j = T.arc i ((b : ℕ) : ℝ) j) : deriv (T.arc i) t j = 0 := by
    have h1 : HasDerivAt (fun u => T.arc i u j) (deriv (T.arc i) t j) t :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t
        ((T.contDiff_arc i).differentiable (by simp) t).hasDerivAt
    refine (uniqueDiffOn_Icc_zero_one t ht).eq_deriv _ h1.hasDerivWithinAt
      ((hasDerivWithinAt_const t _ (T.arc i ((b : ℕ) : ℝ) j)).congr_of_eventuallyEq ?_ (hj t ht hd))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((continuous_id.sub continuous_const).abs.continuousAt.eventually (gt_mem_nhds hd))]
      with u hu hu' using hj u hu hu'
  exact ⟨key 0 fun u hu hd => (hv u hu hd).1, key 1 fun u hu hd => (hv u hu hd).2⟩

/-- The arcs of a tangle in the slab are vertical near their end points in the box. -/
theorem hasVerticalEnds_toBox (h : IsBound T R) : (toBox h).HasVerticalEnds := by
  intro i
  obtain ⟨ε₀, hε₀, h0⟩ := exists_deriv_arc_eq_zero T i 0
  obtain ⟨ε₁, hε₁, h1⟩ := exists_deriv_arc_eq_zero T i 1
  have key {t : ℝ} (ht : deriv (T.arc i) t 0 = 0 ∧ deriv (T.arc i) t 1 = 0) :
      (deriv ((toBox h).arc i) t).1 = 0 ∧ (deriv ((toBox h).arc i) t).2.1 = 0 := by
    have e := toBox_deriv h (Sum.inl i) t
    change deriv ((toBox h).arc i) t = _ at e
    rw [e]
    exact ⟨ht.1, by simp [show deriv (T.curve (Sum.inl i)) t 1 = 0 from ht.2]⟩
  have hm : 0 < min (min ε₀ ε₁) 1 := lt_min (lt_min hε₀ hε₁) one_pos
  have hm0 : min (min ε₀ ε₁) 1 ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hm1 : min (min ε₀ ε₁) 1 ≤ ε₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hm2 : min (min ε₀ ε₁) 1 ≤ 1 := min_le_right _ _
  refine ⟨min (min ε₀ ε₁) 1 / 2, half_pos hm, fun t ht => key ?_⟩
  rcases ht with ht | ht
  · refine h0 t ⟨ht.1, by linarith [ht.2]⟩ ?_
    rw [Fin.val_zero, Nat.cast_zero, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2]
  · refine h1 t ⟨by linarith [ht.1], ht.2⟩ ?_
    rw [Fin.val_one, Nat.cast_one, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]
    linarith [ht.1]

/-- The numbers do not matter for vertical ends. -/
theorem hasVerticalEnds_renumber {S : TangleB k l} (hS : S.HasVerticalEnds) (e : Fin a ≃ Fin k)
    (f : Fin c ≃ Fin l) : (renumber S e f).HasVerticalEnds := fun i => hS (e i)

/-- Tangles in one box with the same points have vertical ends together. -/
theorem hasVerticalEnds_of_carrier_eq {S S' : TangleB k l} (hw : S.width = S'.width)
    (hh : S.height = S'.height) (hc : S.carrier = S'.carrier) (hS : S.HasVerticalEnds) :
    S'.HasVerticalEnds := by
  obtain ⟨s, r, h⟩ := exists_isReparam_reverse_of_carrier_eq hw hh hc
  exact h.hasVerticalEnds (hS.reverse s r)

/-- The tangle in the slab of a tangle in the box with the points of `T` has the points of `T`. -/
theorem image_ofBox (h : IsBound T R) {S : TangleB k l} (hw : S.width = 2 * R) (hh : S.height = 1)
    (hv : S.HasVerticalEnds) (hS : HasStandardEnds n m R S) (hc : S.carrier = (toBox h).carrier) :
    (ofBox h.1 hh hv hS).image = T.image := by
  refine (boxMap_injective h.1).image_injective ?_
  rw [← toBox_carrier h, ← toBox_carrier (isBound_ofBox h.1 hw hh hv hS)]
  exact (congrArg carrier (toBox_ofBox h.1 hw hh hv hS)).trans hc

/-- Tangles in the slab with isotopic plane diagrams in a box have isotopic plane diagrams. -/
theorem isDiagramIsotopic_of_diagramIsotopic (h : IsBound T R) (h' : IsBound T' R)
    {e : Fin T.numArcs ≃ Fin T'.numArcs} {f : Fin T.numCircles ≃ Fin T'.numCircles}
    (H : (toBox h).DiagramIsotopic (renumber (toBox h') e f)) : T.IsDiagramIsotopic T' := by
  obtain ⟨-, -, F, hF, hE, hg, hw0, hh0, hc0, hc1⟩ := H
  have hw : ∀ s, (F s).width = 2 * R := fun s => (hF.1 s).trans hw0
  have hh : ∀ s, (F s).height = 1 := fun s => (hF.2.1 s).trans hh0
  obtain ⟨G, hG, hGE, hGg, hGv, hGs⟩ := exists_vertical_family hF hE (fun s _ => hg s)
    (hasVerticalEnds_of_carrier_eq hw0.symm hh0.symm hc0.symm (hasVerticalEnds_toBox h))
    (hasVerticalEnds_of_carrier_eq (hw 1).symm (hh 1).symm hc1.symm
      (hasVerticalEnds_renumber (hasVerticalEnds_toBox h') e f))
  obtain ⟨hGw0, hGh0, hGc0⟩ := hGs 0 (Or.inl rfl)
  have hGw : ∀ s, (G s).width = 2 * R := fun s => (hG.1 s).trans (hGw0.trans hw0)
  have hGh : ∀ s, (G s).height = 1 := fun s => (hG.2.1 s).trans (hGh0.trans hh0)
  have hGc1 : (G 1).carrier = (toBox h').carrier := by
    rw [(hGs 1 (Or.inr rfl)).2.2, hc1, carrier_renumber]
  have hends : ∀ s, HasStandardEnds n m R (G s) := by
    intro s
    have e1 : (G s).endPoint = (G 0).endPoint := by
      funext ⟨i, b⟩
      cases b
      exacts [(hGE s i).1, (hGE s i).2]
    refine .trans ?_ (hasStandardEnds_toBox h)
    rw [e1]
    exact range_endPoint_congr (hGh 0) (hGc0.trans hc0)
  refine ⟨fun s => ofBox h.1 (hGh s) (hGv s) (hends s), T.numArcs, T.numCircles,
    fun _ => Equiv.refl _, fun _ => Equiv.refl _, fun i => ?_, fun j => ?_, fun s _ => ?_,
    image_ofBox h (hGw 0) _ _ _ (hGc0.trans hc0), image_ofBox h' (hGw 1) _ _ _ hGc1⟩
  · exact (Canon.continuous_prodMk_deriv (contDiff_slabMap.comp (hG.2.2.1 i))).continuousOn
  · exact (Canon.continuous_prodMk_deriv (contDiff_slabMap.comp (hG.2.2.2 j))).continuousOn
  · rw [isGeneric_iff (isBound_ofBox h.1 (hGw s) (hGh s) (hGv s) (hends s)),
      toBox_ofBox h.1 (hGw s)]
    exact hGg s

/-! ### Isotopy of plane diagrams as a relation -/

section Relation

variable {S S' S'' : TangleB k l}

/-- Isotopy of plane diagrams is symmetric. -/
theorem diagramIsotopic_symm (h : S.DiagramIsotopic S') : S'.DiagramIsotopic S := by
  obtain ⟨hw, hh, F, hF, hE, hg, hw0, hh0, hc0, hc1⟩ := h
  refine ⟨hw.symm, hh.symm, fun s => F (1 - s), hF.comp (contDiff_const.sub contDiff_id),
    hE.comp _, fun s => hg _, ?_⟩
  simp only [sub_zero, sub_self]
  exact ⟨(hF.1 1).trans (hw0.trans hw), (hF.2.1 1).trans (hh0.trans hh), hc1, hc0⟩

/-- Isotopy of plane diagrams only depends on the points of the first tangle. -/
theorem diagramIsotopic_congr_left (hw : S.width = S'.width) (hh : S.height = S'.height)
    (hc : S.carrier = S'.carrier) (h : S.DiagramIsotopic S'') : S'.DiagramIsotopic S'' := by
  obtain ⟨hw', hh', F, hF, hE, hg, hw0, hh0, hc0, hc1⟩ := h
  exact ⟨hw.symm.trans hw', hh.symm.trans hh', F, hF, hE, hg, hw0.trans hw, hh0.trans hh,
    hc0.trans hc, hc1⟩

/-- Isotopy of plane diagrams only depends on the points of the second tangle. -/
theorem diagramIsotopic_congr_right (hw : S'.width = S''.width)
    (hh : S'.height = S''.height) (hc : S'.carrier = S''.carrier) (h : S.DiagramIsotopic S') :
    S.DiagramIsotopic S'' :=
  diagramIsotopic_symm (diagramIsotopic_congr_left hw hh hc (diagramIsotopic_symm h))

/-- Isotopy of plane diagrams does not depend on the numbers of the components. -/
theorem diagramIsotopic_renumber (e : Fin a ≃ Fin k) (f : Fin c ≃ Fin l)
    (h : S.DiagramIsotopic S') : (renumber S e f).DiagramIsotopic (renumber S' e f) := by
  obtain ⟨hw, hh, F, hF, hE, hg, hw0, hh0, hc0, hc1⟩ := h
  refine ⟨hw, hh, fun s => renumber (F s) e f,
    ⟨hF.1, hF.2.1, fun i => hF.2.2.1 (e i), fun j => hF.2.2.2 (f j)⟩, fun s i => hE s (e i),
    fun s => (hasGenericProjection_renumber_iff e f).2 (hg s), hw0, hh0, ?_, ?_⟩
  · rw [carrier_renumber, carrier_renumber, hc0]
  · rw [carrier_renumber, carrier_renumber, hc1]

/-- Isotopy of plane diagrams is transitive. -/
theorem diagramIsotopic_trans (h : S.DiagramIsotopic S') (h' : S'.DiagramIsotopic S'') :
    S.DiagramIsotopic S'' := by
  obtain ⟨D, hw, hh, hc, hD⟩ := diagramIsotopic_iff_exists_genericJoined.1 h
  obtain ⟨D', hw', hh', hc', hD'⟩ := diagramIsotopic_iff_exists_genericJoined.1
    (diagramIsotopic_congr_left hw.symm hh.symm hc.symm h')
  exact diagramIsotopic_iff_exists_genericJoined.2 ⟨D', hw', hh', hc', hD.trans hD'⟩

end Relation

/-! ### From the slab to the box -/

private theorem tendsto_segment {Z E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Filter Z} {A B : Z → E} {u : Z → ℝ} {x : E} (hA : Tendsto A L (𝓝 x))
    (hB : Tendsto B L (𝓝 x)) (hu : ∀ᶠ z in L, u z ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun z => (1 - u z) • A z + u z • B z) L (𝓝 x) := by
  have h0 : Tendsto (fun z => u z • (B z - A z)) L (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun z => ‖B z - A z‖) ?_ (by simpa using (hB.sub hA).norm)
    filter_upwards [hu] with z hz
    rw [norm_smul, Real.norm_of_nonneg hz.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hz.2
  have h := hA.add h0
  rw [add_zero] at h
  exact h.congr fun z => by module

/-- A point of a finite set that tends to a point of this set is eventually that point. -/
private theorem eventually_eq_of_finite {Z X : Type*} [TopologicalSpace X] [T1Space X]
    {L : Filter Z} {K : Set X} (hK : K.Finite) {A : Z → X} {x : X} (hA : Tendsto A L (𝓝 x))
    (hAK : ∀ᶠ z in L, A z ∈ K) : ∀ᶠ z in L, A z = x := by
  have hx : (K \ {x})ᶜ ∈ 𝓝 x := (hK.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [hA.eventually hx, hAK] with z hz hzK
  by_contra hne
  exact hz ⟨hzK, hne⟩

section Family

variable {F : ℝ → Canon.Tangle n m} {ea : ∀ s, Fin a ≃ Fin (F s).numArcs}
  {ec : ∀ s, Fin c ≃ Fin (F s).numCircles}

/-- The component of the tangle `F s` that belongs to a component of the tangle `F σ`. -/
private def follow (ea : ∀ s, Fin a ≃ Fin (F s).numArcs) (ec : ∀ s, Fin c ≃ Fin (F s).numCircles)
    (σ s : ℝ) : (F σ).Component ≃ (F s).Component :=
  ((ea σ).symm.trans (ea s)).sumCongr ((ec σ).symm.trans (ec s))

/-- The curves on the way from the tangle `F σ` to the tangle `F s`. -/
private def segment (ea : ∀ s, Fin a ≃ Fin (F s).numArcs)
    (ec : ∀ s, Fin c ≃ Fin (F s).numCircles) (σ : ℝ) (z : ℝ × ℝ) (x : (F σ).Component) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 - z.2) • (F σ).curve x t + z.2 • (F z.1).curve (follow ea ec σ z.1 x) t

variable (ha : ∀ i, ContinuousOn (fun p : ℝ × ℝ =>
    ((F p.1).arc (ea p.1 i) p.2, deriv ((F p.1).arc (ea p.1 i)) p.2)) (univ ×ˢ Icc 0 1))
  (hc : ∀ j, Continuous fun p : ℝ × ℝ =>
    ((F p.1).circle (ec p.1 j) p.2, deriv ((F p.1).circle (ec p.1 j)) p.2)) (σ : ℝ)
include ha hc

private theorem tendsto_follow (x : (F σ).Component) {t : ℝ} (ht : t ∈ (F σ).paramSet x) :
    Tendsto (fun p : ℝ × ℝ => ((F p.1).curve (follow ea ec σ p.1 x) p.2,
      deriv ((F p.1).curve (follow ea ec σ p.1 x)) p.2)) (𝓝 σ ×ˢ 𝓝[(F σ).paramSet x] t)
      (𝓝 ((F σ).curve x t, deriv ((F σ).curve x) t)) := by
  rcases x with i | j
  · have h := ha ((ea σ).symm i) (σ, t) ⟨mem_univ _, ht⟩
    rw [ContinuousWithinAt, nhdsWithin_prod_eq, nhdsWithin_univ, Equiv.apply_symm_apply] at h
    exact h
  · have h := (hc ((ec σ).symm j)).tendsto (σ, t)
    rw [nhds_prod_eq, Equiv.apply_symm_apply] at h
    exact h.mono_left (prod_mono le_rfl nhdsWithin_le_nhds)

private theorem tendsToCurves_segment :
    (F σ).TendsToCurves (segment ea ec σ) (𝓝 σ ×ˢ 𝓟 (Icc 0 1)) (F σ).curve := by
  intro x t ht
  have hπ : Tendsto (fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.2))
      ((𝓝 σ ×ˢ 𝓟 (Icc 0 1)) ×ˢ 𝓝[(F σ).paramSet x] t) (𝓝 σ ×ˢ 𝓝[(F σ).paramSet x] t) :=
    (tendsto_fst.comp tendsto_fst).prodMk tendsto_snd
  have hB : Tendsto (fun p : (ℝ × ℝ) × ℝ => ((F σ).curve x p.2, deriv ((F σ).curve x) p.2))
      ((𝓝 σ ×ˢ 𝓟 (Icc 0 1)) ×ˢ 𝓝[(F σ).paramSet x] t)
      (𝓝 ((F σ).curve x t, deriv ((F σ).curve x) t)) :=
    ((((F σ).contDiff_curve x).continuous.prodMk
      (((F σ).contDiff_curve x).continuous_deriv (by simp))).tendsto t).comp
        (tendsto_snd.mono_right nhdsWithin_le_nhds)
  refine (tendsto_segment hB ((tendsto_follow ha hc σ x ht).comp hπ) (u := fun p => p.1.2)
    ?_).congr fun p => ?_
  · exact (tendsto_snd.comp tendsto_fst).eventually (mem_principal_self (Icc (0 : ℝ) 1))
  · have hd := deriv_combo (A := (F σ).curve x) (B := (F p.1.1).curve (follow ea ec σ p.1.1 x))
      p.1.2 p.2 (((F σ).contDiff_curve x).differentiable (by simp) p.2)
      (((F p.1.1).contDiff_curve _).differentiable (by simp) p.2)
    exact Prod.ext rfl hd.symm

/-- The end points of the tangles do not move. -/
private theorem eventually_follow_endpoint : ∀ᶠ s in 𝓝 σ, ∀ i (b : Fin 2),
    (F s).curve (follow ea ec σ s (Sum.inl i)) ((b : ℕ) : ℝ) = (F σ).arc i ((b : ℕ) : ℝ) := by
  refine eventually_all.2 fun i => eventually_all.2 fun b => ?_
  have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
  have h := (tendsto_follow ha hc σ (Sum.inl i) (t := ((b : ℕ) : ℝ)) hb).fst_nhds.comp
    (tendsto_id.prodMk (tendsto_const_pure.mono_right (pure_le_nhdsWithin hb)))
  refine eventually_eq_of_finite (finite_range (Canon.tangleBoundaryPoint (n := n) (m := m))) h
    (Eventually.of_forall fun s => ?_)
  exact ⟨_, ((F s).arc_endpoint _ b).symm⟩

/-- Near the time `σ` the curves on the way to the other tangles form tangles with generic
projections. -/
private theorem eventually_segment (hg : (F σ).IsGeneric) : ∀ᶠ s in 𝓝 σ, ∀ u ∈ Icc (0 : ℝ) 1,
    (F σ).Admits (segment ea ec σ (s, u)) ∧
      (F σ).IsGenericOff (segment ea ec σ (s, u)) fun _ => ∅ := by
  have hl := tendsToCurves_segment ha hc σ
  have hs : ∀ z x, ContDiff ℝ ∞ (segment ea ec σ z x) := fun z x =>
    (((F σ).contDiff_curve x).const_smul _).add (((F z.1).contDiff_curve _).const_smul _)
  have hd : ∀ᶠ z in 𝓝 σ ×ˢ 𝓟 (Icc (0 : ℝ) 1), ∀ x, Differentiable ℝ (segment ea ec σ z x) :=
    Eventually.of_forall fun z x => (hs z x).differentiable (by simp)
  have hper : ∀ᶠ z in 𝓝 σ ×ˢ 𝓟 (Icc (0 : ℝ) 1), ∀ j,
      Function.Periodic (segment ea ec σ z (Sum.inr j)) 1 :=
    Eventually.of_forall fun z j t => congrArg₂ (fun p q => (1 - z.2) • p + z.2 • q)
      ((F σ).periodic_circle j t) ((F z.1).periodic_circle _ t)
  have h1 := hl.eventually_admits (F σ).admits_curve hd hper (Eventually.of_forall hs) ?_ ?_
  · have h2 := hl.eventually_isGenericOff (F σ).admits_curve hd hper (fun _ => isOpen_empty)
      (Canon.Tangle.isGeneric_iff_isGenericOff.1 hg)
    exact (eventually_prod_principal_iff.1 (h1.and h2)).mono fun s h u hu => h u hu
  · filter_upwards [(eventually_follow_endpoint ha hc σ).prod_inl _] with z hz i b
    rw [← (F σ).arc_endpoint, segment, hz i b]
    exact Convex.combo_self (sub_add_cancel 1 z.2) _
  · refine Eventually.of_forall fun z i b => ?_
    obtain ⟨ε, hε, h⟩ := (F σ).vertical_near_endpoint i b
    obtain ⟨ε', hε', h'⟩ := (F z.1).vertical_near_endpoint (ea z.1 ((ea σ).symm i)) b
    refine ⟨min ε ε', lt_min hε hε', fun t ht hd => ?_⟩
    obtain ⟨e0, e1⟩ := h t ht (hd.trans_le (min_le_left _ _))
    obtain ⟨e0', e1'⟩ := h' t ht (hd.trans_le (min_le_right _ _))
    exact ⟨congrArg₂ (fun p q => (1 - z.2) * p + z.2 * q) e0 e0',
      congrArg₂ (fun p q => (1 - z.2) * p + z.2 * q) e1 e1'⟩

omit ha hc in
private theorem isBound_segment (hb : ∀ s, IsBound (F s) R) {s u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (h : (F σ).Admits (segment ea ec σ (s, u))) :
    IsBound ((F σ).withCurves _ h) R := by
  refine ⟨(hb σ).1, fun p hp => ?_⟩
  rw [Canon.Tangle.image_withCurves] at hp
  obtain ⟨x, t, ht, rfl⟩ := mem_iUnion.1 hp
  have hm (r : ℝ) (y : (F r).Component) : (F r).curve y t ∈ (F r).image := by
    rw [Canon.Tangle.image_eq_iUnion_Icc]
    exact mem_iUnion.2 ⟨y, t, ht, rfl⟩
  obtain ⟨h0, h1⟩ := (hb σ).2 _ (hm σ x)
  obtain ⟨h0', h1'⟩ := (hb s).2 _ (hm s (follow ea ec σ s x))
  have key {p q : ℝ} (hp : |p| < R) (hq : |q| < R) : |(1 - u) * p + u * q| < R :=
    abs_lt.2 ((convex_Ioo (-R) R) (abs_lt.1 hp) (abs_lt.1 hq) (sub_nonneg.2 hu.2) hu.1
      (sub_add_cancel 1 u))
  exact ⟨key h0 h0', key h1 h1'⟩

private theorem eventually_diagramIsotopic (hb : ∀ s, IsBound (F s) R)
    (hg : ∀ s, (F s).IsGeneric) : ∀ᶠ s in 𝓝 σ,
      (renumber (toBox (hb σ)) (ea σ) (ec σ)).DiagramIsotopic
        (renumber (toBox (hb s)) (ea s) (ec s)) := by
  filter_upwards [eventually_segment ha hc σ (hg σ)] with s hs
  have hρ : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hbu : ∀ u, IsBound ((F σ).withCurves _ (hs _ (hρ u)).1) R := fun u =>
    isBound_segment σ hb (hρ u) _
  have hsm : ∀ x, ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      boxMap R (segment ea ec σ (s, Real.smoothTransition p.1) x p.2) := by
    intro x
    have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    have hB : ContDiff ℝ ∞ fun p : ℝ × ℝ => (F s).curve (follow ea ec σ s x) p.2 :=
      ((F s).contDiff_curve _).comp contDiff_snd
    exact contDiff_boxMap.comp (((contDiff_const.sub hu).smul
      (((F σ).contDiff_curve x).comp contDiff_snd)).add (hu.smul hB))
  have hend : ∀ (i : Fin (F σ).numArcs) (b : Fin 2) (u v : ℝ),
      (toBox (hbu u)).arc i ((b : ℕ) : ℝ) = (toBox (hbu v)).arc i ((b : ℕ) : ℝ) := fun i b u v =>
    congrArg (boxMap R) (((hs _ (hρ u)).1.arc_endpoint i b).trans
      ((hs _ (hρ v)).1.arc_endpoint i b).symm)
  have hend0 := fun i => hend i 0
  have hend1 := fun i => hend i 1
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one] at hend0 hend1
  refine ⟨rfl, rfl, fun u => renumber (toBox (hbu u)) (ea σ) (ec σ),
    ⟨fun _ => rfl, fun _ => rfl, fun i => hsm (Sum.inl (ea σ i)), fun j => hsm (Sum.inr (ec σ j))⟩,
    fun u i => ⟨hend0 (ea σ i) u 0, hend1 (ea σ i) u 0⟩, fun u => ?_, rfl, rfl, ?_, ?_⟩
  · exact (hasGenericProjection_renumber_iff (S := toBox (hbu u)) (ea σ) (ec σ)).2
      ((isGeneric_iff (hbu u)).1 ((Canon.Tangle.isGeneric_withCurves_iff _).2 (hs _ (hρ u)).2))
  · have e (x) : segment ea ec σ (s, 0) x = (F σ).curve x := funext fun t => by simp [segment]
    refine (carrier_renumber (toBox (hbu 0)) _ _).trans (.trans ?_ (carrier_renumber _ _ _).symm)
    rw [toBox_carrier, toBox_carrier, Canon.Tangle.image_withCurves,
      Canon.Tangle.image_eq_iUnion_Icc]
    simp only [Real.smoothTransition.zero, e]
  · have e (x) : segment ea ec σ (s, 1) x = (F s).curve (follow ea ec σ s x) :=
      funext fun t => by simp [segment]
    refine (carrier_renumber (toBox (hbu 1)) _ _).trans (.trans ?_ (carrier_renumber _ _ _).symm)
    rw [toBox_carrier, toBox_carrier, Canon.Tangle.image_withCurves,
      Canon.Tangle.image_eq_iUnion_Icc]
    simp only [Real.smoothTransition.one, e]
    exact congrArg (boxMap R '' ·)
      ((follow ea ec σ s).surjective.iUnion_comp fun x => (F s).curve x '' Icc 0 1)

private theorem diagramIsotopic_of_family (hb : ∀ s, IsBound (F s) R) (hg : ∀ s, (F s).IsGeneric)
    (s : ℝ) : (renumber (toBox (hb σ)) (ea σ) (ec σ)).DiagramIsotopic
      (renumber (toBox (hb s)) (ea s) (ec s)) := by
  let P (s s' : ℝ) : Prop := (renumber (toBox (hb s)) (ea s) (ec s)).DiagramIsotopic
    (renumber (toBox (hb s')) (ea s') (ec s'))
  have : Std.Symm P := ⟨fun _ _ => diagramIsotopic_symm⟩
  exact PreconnectedSpace.induction₂ P (fun σ => eventually_diagramIsotopic ha hc σ hb hg)
    ⟨fun _ _ _ => diagramIsotopic_trans⟩ σ s

end Family

/-- A continuous family of tangles in the slab has a common bound. -/
private theorem eventually_isBound {F : ℝ → Canon.Tangle n m}
    {ea : ∀ s, Fin a ≃ Fin (F s).numArcs} {ec : ∀ s, Fin c ≃ Fin (F s).numCircles}
    (ha : ∀ i, ContinuousOn (fun p : ℝ × ℝ => (F p.1).arc (ea p.1 i) p.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hc : ∀ j, ContinuousOn (fun p : ℝ × ℝ => (F p.1).circle (ec p.1 j) p.2)
      (Icc 0 1 ×ˢ univ)) : ∀ᶠ R in atTop, ∀ s ∈ Icc (0 : ℝ) 1, IsBound (F s) R := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have h1 : ∀ᶠ R in atTop, ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ‖(F p.1).arc (ea p.1 i) p.2‖ < R := eventually_all.2 fun i => by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (ha i)
    exact (eventually_gt_atTop C).mono fun R hR p hp => (hC p hp).trans_lt hR
  have h2 : ∀ᶠ R in atTop, ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ‖(F p.1).circle (ec p.1 j) p.2‖ < R := eventually_all.2 fun j => by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
      ((hc j).mono (prod_mono_right (subset_univ _)))
    exact (eventually_gt_atTop C).mono fun R hR p hp => (hC p hp).trans_lt hR
  filter_upwards [h1, h2, eventually_gt_atTop 0] with R h1 h2 hR s hs
  refine ⟨hR, fun p hp => ?_⟩
  have hp' : ‖p‖ < R := by
    rw [Canon.Tangle.image_eq_iUnion_Icc] at hp
    obtain ⟨i | j, t, ht, rfl⟩ := mem_iUnion.1 hp
    · simpa [Canon.Tangle.curve] using h1 ((ea s).symm i) (s, t) ⟨hs, ht⟩
    · simpa [Canon.Tangle.curve] using h2 ((ec s).symm j) (s, t) ⟨hs, ht⟩
  exact ⟨(PiLp.norm_apply_le p 0).trans_lt hp', (PiLp.norm_apply_le p 1).trans_lt hp'⟩

/-- Two tangles in the slab with the same points have as many arcs and as many circles. -/
theorem exists_numbering (h : T.image = T'.image) :
    Nonempty (Fin T.numArcs ≃ Fin T'.numArcs) ∧
      Nonempty (Fin T.numCircles ≃ Fin T'.numCircles) := by
  obtain ⟨e, f, -⟩ := Canon.Tangle.exists_match (T := T) (T' := T') .refl (fun _ _ _ => rfl)
    (by simp [Canon.AmbientIsotopy.refl, h])
  exact ⟨⟨e⟩, ⟨f⟩⟩

/-- Tangles in the slab with isotopic plane diagrams have isotopic plane diagrams in every wide
box. -/
private theorem eventually_exists_diagramIsotopic (H : T.IsDiagramIsotopic T') :
    ∀ᶠ R in atTop, ∀ (h : IsBound T R) (h' : IsBound T' R),
      ∃ (e : Fin T.numArcs ≃ Fin T'.numArcs) (f : Fin T.numCircles ≃ Fin T'.numCircles),
        (toBox h).DiagramIsotopic (renumber (toBox h') e f) := by
  obtain ⟨F, a, c, ea, ec, ha, hc, hg, h0, h1⟩ := H
  filter_upwards [eventually_isBound (fun i => (ha i).fst) (fun j => (hc j).fst)] with R hb h h'
  -- the family stands still outside the unit interval
  let ρ : ℝ → ℝ := fun s => projIcc 0 1 zero_le_one s
  have hρ : ∀ s, ρ s ∈ Icc (0 : ℝ) 1 := fun s => (projIcc 0 1 zero_le_one s).2
  have hρc : Continuous ρ := continuous_subtype_val.comp continuous_projIcc
  have hρc' : Continuous fun p : ℝ × ℝ => (ρ p.1, p.2) :=
    (hρc.comp continuous_fst).prodMk continuous_snd
  have key := diagramIsotopic_of_family (F := fun s => F (ρ s)) (ea := fun s => ea (ρ s))
    (ec := fun s => ec (ρ s)) (R := R)
    (fun i => (ha i).comp hρc'.continuousOn fun p hp => ⟨hρ p.1, hp.2⟩)
    (fun j => continuousOn_univ.1 ((hc j).comp hρc'.continuousOn fun p _ => ⟨hρ p.1, mem_univ _⟩))
    0 (fun s => hb _ (hρ s)) (fun s => hg _ (hρ s)) 1
  have e0 : (F (ρ 0)).image = T.image := by simp only [ρ, projIcc_left, h0]
  have e1 : (F (ρ 1)).image = T'.image := by simp only [ρ, projIcc_right, h1]
  obtain ⟨⟨e⟩, ⟨f⟩⟩ := exists_numbering e0.symm
  obtain ⟨⟨e'⟩, ⟨f'⟩⟩ := exists_numbering e1
  refine ⟨(e.trans (ea (ρ 0)).symm).trans ((ea (ρ 1)).trans e'),
    (f.trans (ec (ρ 0)).symm).trans ((ec (ρ 1)).trans f'), ?_⟩
  refine diagramIsotopic_congr_left ?_ ?_ ?_ (diagramIsotopic_congr_right ?_ ?_ ?_
    (diagramIsotopic_renumber (e.trans (ea (ρ 0)).symm) (f.trans (ec (ρ 0)).symm) key))
  · rfl
  · rfl
  · rw [carrier_renumber, carrier_renumber, toBox_carrier, toBox_carrier, e0]
  · rfl
  · rfl
  · rw [carrier_renumber, carrier_renumber, carrier_renumber, toBox_carrier, toBox_carrier, e1]

/-! ### The size of the box -/

/-- A change of the width of the box that moves everything but the neighbourhoods of the two sides
by `-d`. -/
private theorem exists_narrowing {d δ : ℝ} (hd : 0 ≤ d) (hδ : 0 < δ) (hδR : δ ≤ 2 * R) :
    ∃ g : ℝ → ℝ, IsIncrDiffeo g ∧ g 0 = 0 ∧ g (2 * (R + d)) = 2 * R ∧
      ∀ x, δ ≤ x → x ≤ 2 * R - δ → g (x + d) = x := by
  obtain ⟨g₁, h₁, h₁a, h₁b⟩ := isIncrDiffeo_id.exists_glue (isIncrDiffeo_add_const (-d))
    (a := δ / 2) (b := d + δ) (by linarith) (by linarith)
  obtain ⟨g₂, h₂, h₂a, h₂b⟩ := isIncrDiffeo_id.exists_glue (isIncrDiffeo_add_const (-d))
    (a := 2 * R - δ) (b := 2 * R + d - δ / 2) (by linarith) (by linarith)
  refine ⟨fun x => g₂ (g₁ x), h₂.comp h₁, ?_, ?_, fun x hx hx' => ?_⟩ <;> dsimp only
  · rw [h₁a 0 (by linarith), h₂a 0 (by linarith)]
  · rw [h₁b _ (by linarith), h₂b _ (by linarith)]
    ring
  · rw [h₁b _ (by linarith), add_neg_cancel_right, h₂a _ hx']

private theorem diagramIsotopic_toBox_rescale {R₀ : ℝ} (h : IsBound T R) (h₀ : IsBound T R₀)
    (hT : T.IsGeneric) {g : ℝ → ℝ} (hg : IsIncrDiffeo g) (hg0 : g 0 = 0)
    (hgw : g (2 * R₀) = 2 * R) (hgT : ∀ p ∈ T.image, g (p 0 + R₀) = p 0 + R) :
    (toBox h).DiagramIsotopic ((toBox h₀).rescale g (fun t => t) hg isIncrDiffeo_id hg0 rfl) := by
  have hy (p q : EuclideanSpace ℝ (Fin 3)) : p 1 / R < q 1 / R ↔ p 1 / R₀ < q 1 / R₀ := by
    rw [div_lt_div_iff_of_pos_right h.1, div_lt_div_iff_of_pos_right h₀.1]
  exact diagramIsotopic_of_proj_eq ((isGeneric_iff h).1 hT) hgw.symm rfl
    (fun i t ht => Prod.ext (hgT _ (arc_mem_image T i ht)) rfl)
    (fun j t => Prod.ext (hgT _ (circle_mem_image T j t)) rfl)
    (fun i i' t _ t' _ _ => hy _ _) (fun j j' t t' _ => hy _ _) (fun i j t _ t' _ => hy _ _)

/-- Plane diagrams that are isotopic in a large box are isotopic in a smaller one. -/
private theorem diagramIsotopic_of_le {R₀ : ℝ} (hR : R ≤ R₀) (h : IsBound T R) (h' : IsBound T' R)
    {e : Fin T.numArcs ≃ Fin T'.numArcs} {f : Fin T.numCircles ≃ Fin T'.numCircles}
    (H : (toBox (h.mono hR)).DiagramIsotopic (renumber (toBox (h'.mono hR)) e f)) :
    (toBox h).DiagramIsotopic (renumber (toBox h') e f) := by
  obtain ⟨δ, hδ, hδw, hm⟩ := (toBox h).exists_margin
  obtain ⟨δ', hδ', hδw', hm'⟩ := (toBox h').exists_margin
  obtain ⟨g, hg, hg0, hgw, hgm⟩ := exists_narrowing (R := R) (sub_nonneg.2 hR) (lt_min hδ hδ')
    ((min_le_left δ δ').trans hδw)
  rw [add_sub_cancel] at hgw
  have hT := (isGeneric_iff (h.mono hR)).2 H.hasGenericProjection_left
  have hT' := (isGeneric_iff (h'.mono hR)).2
    ((hasGenericProjection_renumber_iff e f).1 H.hasGenericProjection_right)
  have hgT : ∀ p ∈ T.image, g (p 0 + R₀) = p 0 + R := by
    intro p hp
    have hp' := hm _ (toBox_carrier h ▸ mem_image_of_mem _ hp)
    have e := hgm (p 0 + R) ((min_le_left _ _).trans hp'.1)
      (hp'.2.trans (sub_le_sub_left (min_le_left _ _) _))
    rwa [add_assoc, add_sub_cancel] at e
  have hgT' : ∀ p ∈ T'.image, g (p 0 + R₀) = p 0 + R := by
    intro p hp
    have hp' := hm' _ (toBox_carrier h' ▸ mem_image_of_mem _ hp)
    have e := hgm (p 0 + R) ((min_le_right _ _).trans hp'.1)
      (hp'.2.trans (sub_le_sub_left (min_le_right _ _) _))
    rwa [add_assoc, add_sub_cancel] at e
  exact diagramIsotopic_trans (diagramIsotopic_toBox_rescale h (h.mono hR) hT hg hg0 hgw hgT)
    (diagramIsotopic_trans (H.rescale hg isIncrDiffeo_id hg0 rfl)
      (diagramIsotopic_symm (diagramIsotopic_renumber e f
        (diagramIsotopic_toBox_rescale h' (h'.mono hR) hT' hg hg0 hgw hgT'))))

/-- **Isotopy of plane diagrams.**  Two tangles in the slab have isotopic plane diagrams exactly
when they have isotopic plane diagrams, after a change of the numbers of their components, in a box
that contains both. -/
theorem isDiagramIsotopic_iff (h : IsBound T R) (h' : IsBound T' R) :
    T.IsDiagramIsotopic T' ↔
      ∃ (e : Fin T.numArcs ≃ Fin T'.numArcs) (f : Fin T.numCircles ≃ Fin T'.numCircles),
        (toBox h).DiagramIsotopic (renumber (toBox h') e f) := by
  refine ⟨fun H => ?_, fun ⟨e, f, H⟩ => isDiagramIsotopic_of_diagramIsotopic h h' H⟩
  obtain ⟨R₀, hR₀, hR⟩ :=
    ((eventually_exists_diagramIsotopic H).and (eventually_ge_atTop R)).exists
  obtain ⟨e, f, H'⟩ := hR₀ (h.mono hR) (h'.mono hR)
  exact ⟨e, f, diagramIsotopic_of_le hR h h' H'⟩

end Published3.Links.Slab
