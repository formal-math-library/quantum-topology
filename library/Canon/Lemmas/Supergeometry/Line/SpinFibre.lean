import Canon.Lemmas.FurtherTheory.StolzTeichner.FibreTransport
import Canon.Lemmas.Supergeometry.Line.BordismEnds
import Canon.Lemmas.Supergeometry.Line.Ends
import Canon.Lemmas.Supergeometry.Line.SpinCover

/-!
# The time on the fibres of the spin double cover

The fibres of the spin double cover of a family of super Euclidean lines are manifolds of dimension
one with a time.

## Main definitions

* `Supermanifold.LineFamily.timeAtlas`: the time on a fibre.
* `Supermanifold.LineFamily.spinIncl`: the fibres of the double cover of a part of the family.

## Main results

* `TimeAtlas.exists_other_end`: a component of a compact set that has an end has exactly two.
-/

open TopologicalSpace Set Filter Topology

noncomputable section

namespace TimeAtlas

variable {X E : Type*} [TopologicalSpace X] {A : TimeAtlas X} {K : Set X}

/-- A point near which the set contains the future is not a stop. -/
theorem not_isStop {c : OpenPartialHomeomorph X ℝ} (hc : c ∈ A.charts) {y : X} (hy : y ∈ c.source)
    (h : ∀ᶠ z in 𝓝 y, c y ≤ c z → z ∈ K) : ¬ A.IsStop K y := by
  rintro ⟨-, c', hc', hy', h'⟩
  have hf := frequently_gt_nhds (c y)
  rw [← c.map_nhds_eq hy, frequently_map] at hf
  obtain ⟨z, hz, h₁, h₂, h₃⟩ := (hf.and_eventually (h.and (h'.and
    (A.eventually_sub_eq c hc c' hc' y ⟨hy, hy'⟩)))).exists
  linarith [h₂ (h₁ hz.le)]

/-- A point near which the set contains the past is not a start. -/
theorem not_isStart {c : OpenPartialHomeomorph X ℝ} (hc : c ∈ A.charts) {y : X} (hy : y ∈ c.source)
    (h : ∀ᶠ z in 𝓝 y, c z ≤ c y → z ∈ K) : ¬ A.IsStart K y := by
  rintro ⟨-, c', hc', hy', h'⟩
  have hf := frequently_lt_nhds (c y)
  rw [← c.map_nhds_eq hy, frequently_map] at hf
  obtain ⟨z, hz, h₁, h₂, h₃⟩ := (hf.and_eventually (h.and (h'.and
    (A.eventually_sub_eq c hc c' hc' y ⟨hy, hy'⟩)))).exists
  linarith [h₂ (h₁ hz.le)]

/-- Let the ends `x e` of a compact set, at which it lies in the direction `τ e`, be all the points
near which it does not contain both the future and the past.  Then a component with an end has
exactly two, and these have opposite directions. -/
theorem exists_other_end [T2Space X] {x : E → X} {τ : E → ℤˣ} (hK : IsCompact K)
    (hx : ∀ e, x e ∈ K) (h₁ : ∀ e, ∃ c ∈ A.charts, x e ∈ c.source ∧ ∀ᶠ z in 𝓝 (x e), z ∈ K →
      0 ≤ (τ e : ℤ) * (c z - c (x e)))
    (h₂ : ∀ y ∈ K, ∀ ε : ℤˣ, (∀ e, x e = y → τ e = ε) → ∃ c ∈ A.charts, y ∈ c.source ∧
      ∀ᶠ z in 𝓝 y, 0 ≤ (ε : ℤ) * (c z - c y) → z ∈ K)
    (h₃ : ∀ e e', x e = x e' → τ e = τ e' → e = e') (e : E) :
    (∀ e', x e' ∈ connectedComponentIn K (x e) → e' = e ∨ τ e' = -τ e) ∧
      ∃ e', x e' ∈ connectedComponentIn K (x e) ∧ τ e' = -τ e := by
  have hu : ∀ {u v : ℤˣ}, u ≠ -v → u = v := fun {u v} h => by
    by_contra hn
    exact h (Int.units_ne_iff_eq_neg.1 hn)
  have hstart : ∀ {e}, τ e = 1 → A.IsStart K (x e) := fun {e} he => by
    obtain ⟨c, hc, hs, h⟩ := h₁ e
    exact ⟨hx _, c, hc, hs, by simpa [he] using h⟩
  have hstop : ∀ {e}, τ e = -1 → A.IsStop K (x e) := fun {e} he => by
    obtain ⟨c, hc, hs, h⟩ := h₁ e
    exact ⟨hx _, c, hc, hs, by simpa [he] using h⟩
  have hfuture : ∀ y ∈ K, (∃ e, x e = y ∧ τ e = -1) ∨
      ∃ c ∈ A.charts, y ∈ c.source ∧ ∀ᶠ z in 𝓝 y, c y ≤ c z → z ∈ K := fun y hy => by
    refine or_iff_not_imp_left.2 fun hn => ?_
    simpa using h₂ y hy 1 fun e he => hu fun h => hn ⟨e, he, h⟩
  have hpast : ∀ y ∈ K, (∃ e, x e = y ∧ τ e = 1) ∨
      ∃ c ∈ A.charts, y ∈ c.source ∧ ∀ᶠ z in 𝓝 y, c z ≤ c y → z ∈ K := fun y hy => by
    refine or_iff_not_imp_left.2 fun hn => ?_
    simpa using h₂ y hy (-1) fun e he => hu fun h => hn ⟨e, he, by rwa [neg_neg] at h⟩
  rcases Int.units_eq_one_or (τ e) with he | he
  · obtain ⟨⟨z, ⟨hz, hzs⟩, -⟩, h⟩ := A.existsUnique_isStop hK (fun y hy => (hfuture y hy).imp_left
      fun ⟨e, he, h⟩ => he ▸ hstop h) (hstart he)
    refine ⟨fun e' he' => ?_, ?_⟩
    · refine or_iff_not_imp_right.2 fun hn => ?_
      have h' := hu hn
      exact h₃ _ _ (h _ he' (hstart (h'.trans he))) h'
    · obtain ⟨e', rfl, h'⟩ := (hfuture z (connectedComponentIn_subset _ _ hz)).resolve_right
        fun ⟨c, hc, hs, h⟩ => not_isStop hc hs h hzs
      exact ⟨e', hz, h'.trans (congrArg _ he.symm)⟩
  · obtain ⟨⟨z, ⟨hz, hzs⟩, -⟩, h⟩ := A.existsUnique_isStart hK (fun y hy => (hpast y hy).imp_left
      fun ⟨e, he, h⟩ => he ▸ hstart h) (hstop he)
    refine ⟨fun e' he' => ?_, ?_⟩
    · refine or_iff_not_imp_right.2 fun hn => ?_
      have h' := hu hn
      exact h₃ _ _ (h _ he' (hstop (h'.trans he))) h'
    · obtain ⟨e', rfl, h'⟩ := (hpast z (connectedComponentIn_subset _ _ hz)).resolve_right
        fun ⟨c, hc, hs, h⟩ => not_isStart hc hs h hzs
      exact ⟨e', hz, by rw [h', he, neg_neg]⟩

end TimeAtlas

theorem Topology.IsInducing.connectedComponents_mk_eq_iff {X F : Type*} [TopologicalSpace X]
    [TopologicalSpace F] {j : F → X} (hj : IsInducing j) {a b : F} :
    ConnectedComponents.mk b = ConnectedComponents.mk a ↔
      j b ∈ connectedComponentIn (range j) (j a) := by
  refine ⟨fun h => ?_, fun h => ConnectedComponents.coe_eq_coe'.2 ?_⟩
  · exact (isPreconnected_connectedComponent.image j hj.continuous.continuousOn
      |>.subset_connectedComponentIn ⟨a, mem_connectedComponent, rfl⟩ (image_subset_range _ _))
      ⟨b, ConnectedComponents.coe_eq_coe'.1 h, rfl⟩
  · have hp : IsPreconnected (j ⁻¹' connectedComponentIn (range j) (j a)) := by
      rw [← hj.isPreconnected_image, image_preimage_eq_of_subset (connectedComponentIn_subset _ _)]
      exact isPreconnected_connectedComponentIn
    exact hp.subset_connectedComponent (mem_connectedComponentIn ⟨a, rfl⟩) h

namespace Supermanifold

namespace LineFamily

variable {S : Supermanifold.{0}} (Y : LineFamily S)

/-- The parameter of a point of the spin double cover. -/
def spinProj (A : Set Y.total.space) (a : Y.Spin A) : S.space := Y.proj a.point

theorem isOpenMap_spin : IsOpenMap fun a : Y.Spin univ => a.point.1 :=
  isOpen_univ.isOpenMap_subtype_val.comp Spin.isCoveringMap_point.isOpenMap

theorem continuous_spin : Continuous fun a : Y.Spin univ => a.point.1 :=
  continuous_subtype_val.comp Spin.continuous_point

/-- The time of a chart is a coordinate on each sheet of a fibre of the spin double cover. -/
theorem exists_spinChart {s : S.space} (a : Y.spinProj univ ⁻¹' {s}) (c : Y.atlas)
    (h : a.1.point.1 ∈ c.1.domain) : ∃ e : OpenPartialHomeomorph (Y.spinProj univ ⁻¹' {s}) ℝ,
      a ∈ e.source ∧ ∀ b ∈ e.source, b.1.point.1 ∈ c.1.domain ∧ e b = c.1.time b.1.point.1 := by
  let V : Set (Y.Spin univ) := {b | b.point.1 ∈ c.1.domain ∧ b.sheet c = a.1.sheet c}
  have hV : IsOpen V := isOpen_iff_mem_nhds.2 fun b hb => by
    filter_upwards [(c.1.domain.2.preimage Y.continuous_spin).mem_nhds hb.1,
      (Spin.continuousAt_sheet hb.1).eventually (isOpen_discrete {a.1.sheet c} |>.mem_nhds hb.2)]
      with b h₁ h₂ using ⟨h₁, h₂⟩
  let U : Set (Y.spinProj univ ⁻¹' {s}) := Subtype.val ⁻¹' V
  let f (b : Y.spinProj univ ⁻¹' {s}) : ℝ := c.1.time b.1.point.1
  have hp {b : Y.spinProj univ ⁻¹' {s}} (hb : b ∈ U) :
      c.1.position Y.proj ⟨b.1.point.1, hb.1⟩ = (s, f b) :=
    Prod.ext b.2 (c.1.time_eq Y.proj hb.1).symm
  have hf : InjOn f U := fun b hb b' hb' e => by
    have h := (Y.isOpenEmbedding c.1 c.2).1.injective ((hp hb).trans (e ▸ (hp hb').symm))
    exact Subtype.ext (Spin.ext_sheet c (Subtype.ext (Subtype.mk.inj h)) (hb.2.trans hb'.2.symm))
  have : Nonempty (Y.spinProj univ ⁻¹' {s}) := ⟨a⟩
  refine ⟨.ofContinuousOpenRestrict hf.toPartialEquiv (fun b hb => ?_) (.of_nhds_le ?_)
    (hV.preimage continuous_subtype_val), ⟨h, rfl⟩, fun b hb => ⟨hb.1, rfl⟩⟩
  · exact (ContinuousAt.comp (g := c.1.time) (f := fun b : Y.spinProj univ ⁻¹' {s} => b.1.point.1)
      (c.1.continuousAt_time hb.1)
      (Y.continuous_spin.comp continuous_subtype_val).continuousAt).continuousWithinAt
  · rintro ⟨b, hb⟩ N hN
    obtain ⟨M, hM, hMN⟩ := (mem_nhds_subtype _ _ _).1 (mem_map.1 hN)
    obtain ⟨M', hM', hMM'⟩ := (mem_nhds_subtype _ _ _).1 hM
    have h₁ := (Y.isOpenEmbedding c.1 c.2).1.isOpenMap.image_mem_nhds (x := ⟨b.1.point.1, hb.1⟩)
      (continuous_subtype_val.continuousAt.preimage_mem_nhds
        (Y.isOpenMap_spin.image_mem_nhds (inter_mem hM' (hV.mem_nhds hb))))
    rw [hp hb] at h₁
    have h₂ : ContinuousAt (fun w => (s, w)) (f b) := by fun_prop
    refine mem_of_superset (h₂.preimage_mem_nhds h₁) ?_
    rintro w ⟨⟨_, hq⟩, ⟨b', ⟨hb', hbV⟩, rfl⟩, e⟩
    have h₃ : b' ∈ Y.spinProj univ ⁻¹' {s} := congrArg Prod.fst e
    have h₄ := hMN (show (⟨⟨b', h₃⟩, hbV⟩ : U) ∈ _ from hMM' hb')
    exact (congrArg (· ∈ N) ((c.1.time_eq Y.proj hq).trans (congrArg Prod.snd e))).mp h₄

/-- The fibre of the spin double cover over a parameter, with the times of the charts. -/
def timeAtlas (s : S.space) : TimeAtlas (Y.spinProj univ ⁻¹' {s}) where
  charts := {e | ∃ c ∈ Y.atlas, ∀ b ∈ e.source,
    b.1.point.1 ∈ c.domain ∧ e b = c.time b.1.point.1}
  exists_mem a := by
    obtain ⟨c, hc⟩ := a.1.exists_chart
    obtain ⟨e, ha, he⟩ := Y.exists_spinChart a c hc
    exact ⟨e, ⟨c.1, c.2, he⟩, ha⟩
  eventually_sub_eq := by
    rintro e ⟨c, hc, he⟩ e' ⟨c', hc', he'⟩ a ⟨ha, ha'⟩
    filter_upwards [(Y.continuous_spin.comp continuous_subtype_val).continuousAt.eventually
      (Y.eventually_time_eq hc hc' (he a ha).1 (he' a ha').1), e.open_source.mem_nhds ha,
      e'.open_source.mem_nhds ha'] with b hb h₁ h₂
    rw [(he b h₁).2, (he' b h₂).2, (he a ha).2, (he' a ha').2]
    have := hb (b.2.trans a.2.symm)
    simp only [Function.comp_apply] at this
    linarith

variable {Y} {A : Set Y.total.space}

theorem isIsometricGerm_ofSubset {A' : Set Y.total.space} (h : A ⊆ A') :
    IsIsometricGerm (.id S) Y Y (Germ.ofSubset h) :=
  ⟨_, rfl, Y.isIsometry_id⟩

/-- The fibre of the spin double cover of a part of a family, as a part of the fibre of the whole
double cover. -/
def spinIncl (A : Set Y.total.space) (s : S.space) (a : Y.spinProj A ⁻¹' {s}) :
    Y.spinProj univ ⁻¹' {s} :=
  ⟨Spin.map (isIsometricGerm_ofSubset (subset_univ A)) a.1, a.2⟩

theorem isEmbedding_spinIncl (hA : IsClosed A) (s : S.space) : IsEmbedding (spinIncl A s) := by
  have h₁ : IsProperMap (Germ.ofSubset (subset_univ A)).toFun :=
    isProperMap_of_comp_of_t2 (Germ.continuous_toFun _) continuous_subtype_val
      hA.isClosedEmbedding_subtypeVal.isProperMap
  have h₂ := Spin.isProperMap_map (isIsometricGerm_ofSubset (subset_univ A)) h₁
  have h₃ := Spin.injective_map (isIsometricGerm_ofSubset (subset_univ A)) fun x y e =>
    Subtype.ext (congrArg Subtype.val e :)
  exact .of_comp ((h₂.continuous.comp continuous_subtype_val).subtype_mk _) continuous_subtype_val
    ((IsClosedEmbedding.of_continuous_injective_isClosedMap h₂.continuous h₃
      h₂.isClosedMap).isEmbedding.comp .subtypeVal)

theorem mem_range_spinIncl {s : S.space} {a : Y.spinProj univ ⁻¹' {s}} :
    a ∈ range (spinIncl A s) ↔ a.1.point.1 ∈ A := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨a, rfl⟩
    exact a.1.point.2
  · obtain ⟨b, hb, e⟩ := Spin.exists_map_eq (isIsometricGerm_ofSubset (subset_univ A))
      (y := ⟨_, h⟩) (a := a.1) rfl
    exact ⟨⟨b, (congrArg (fun y : A => Y.proj y) hb).trans a.2⟩, Subtype.ext e⟩

end LineFamily

end Supermanifold

end
