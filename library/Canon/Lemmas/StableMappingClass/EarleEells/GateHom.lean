/-
Maps of gate surfaces and their coverings.
-/
import Canon.Lemmas.StableMappingClass.EarleEells.GateData
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Maps of gate surfaces

A map of sheets and gates which respects the sheets, the pairing and the constants of the
identifications, and enlarges the intervals, gives a local diffeomorphism of gate surfaces. It is
injective when the map of sheets is. It is a covering map when it keeps the intervals
and, over each gate of a sheet, every sheet over that sheet has a gate.

## Main definitions and results

* `StableMappingClass.EarleEells.GateData.Hom`: maps of gate data.
* `StableMappingClass.EarleEells.GateData.Hom.isLocalDiffeomorph_toFun`.
* `StableMappingClass.EarleEells.GateData.Hom.injective_toFun`.
* `StableMappingClass.EarleEells.GateData.Hom.isCoveringMap_toFun`.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.EarleEells.GateData

/-- A map of gate data. -/
structure Hom (D D' : GateData) where
  /-- The map of sheets. -/
  onSheet : D.Sheet → D'.Sheet
  /-- The map of gates. -/
  onGate : D.Gate → D'.Gate
  /-- Gates go to gates of the image sheet. -/
  sheet_onGate : ∀ g, D'.sheet (onGate g) = onSheet (D.sheet g)
  /-- The pairing is respected. -/
  mate_onGate : ∀ g, D'.mate (onGate g) = onGate (D.mate g)
  /-- Intervals are enlarged. -/
  interval_subset : ∀ g, D.interval g ⊆ D'.interval (onGate g)
  /-- The identifications are the same. -/
  shift_onGate : ∀ g, D'.shift (onGate g) = D.shift g

namespace Hom

variable {D D' : GateData} (F : Hom D D')

/-- The map of indices of charts. -/
def index : D.Sheet ⊕ D.Gate → D'.Sheet ⊕ D'.Gate := Sum.map F.onSheet F.onGate

/-- The map of surfaces. -/
def toFun (p : D.Point) : D'.Point :=
  Sum.elim (fun q => D'.sheetPoint (F.onSheet q.1) q.2)
    (fun s => D'.linePoint (F.onGate s.2.choose) s.2.choose_spec.choose) p.val

/-- The map on a point of a sheet. -/
theorem toFun_sheetPoint {j : D.Sheet} {z : ℂ} (hz : 0 < z.im) :
    F.toFun (D.sheetPoint j z) = D'.sheetPoint (F.onSheet j) z := by
  simp [toFun, sheetPoint, hz]

/-- The map on a point of a gate. -/
theorem toFun_linePoint {g : D.Gate} {x : ℝ} (hx : x ∈ D.interval g) :
    F.toFun (D.linePoint g x) = D'.linePoint (F.onGate g) x := by
  have key : ∀ (s : Sym2 (D.Gate × ℝ)) (hs : D.IsLine s), s = s((g, x), (D.mate g, D.shift g - x)) →
      D'.linePoint (F.onGate hs.choose) hs.choose_spec.choose = D'.linePoint (F.onGate g) x := by
    intro s hs e
    obtain ⟨hx', e'⟩ := hs.choose_spec.choose_spec
    set g' := hs.choose
    set x' := hs.choose_spec.choose
    have e'' := Sym2.eq_iff.1 (e.symm.trans e')
    rcases e'' with ⟨h1, -⟩ | ⟨h1, h2⟩
    · rw [Prod.mk.injEq] at h1
      rw [h1.1, h1.2]
    · rw [Prod.mk.injEq] at h2
      rw [← h2.1, ← h2.2, ← F.mate_onGate, ← F.shift_onGate,
        D'.linePoint_mate (F.interval_subset g hx)]
  unfold toFun
  rw [linePoint, dif_pos hx]
  exact key _ _ rfl

/-- The domains of the parametrisations are enlarged. -/
theorem dom_subset : ∀ i, D.dom i ⊆ D'.dom (F.index i)
  | Sum.inl _ => fun _ h => h
  | Sum.inr g => fun _ h => F.interval_subset g h

/-- The map in parametrisations is the identity. -/
theorem toFun_param : ∀ {i : D.Sheet ⊕ D.Gate} {z : ℂ}, z ∈ D.dom i →
    F.toFun (D.param i z) = D'.param (F.index i) z := by
  rintro (j | g) z hz
  · exact F.toFun_sheetPoint hz
  change F.toFun (D.gateMap g z) = D'.gateMap (F.onGate g) z
  rcases lt_trichotomy z.im 0 with h | h | h
  · rw [gateMap_of_neg D h, F.toFun_sheetPoint (by simpa using h), gateMap_of_neg D' h,
      ← F.sheet_onGate, ← F.mate_onGate, F.shift_onGate]
  · rw [gateMap_of_zero D h, gateMap_of_zero D' h, F.toFun_linePoint hz]
  · rw [gateMap_of_pos D h, gateMap_of_pos D' h, F.toFun_sheetPoint h, F.sheet_onGate]

/-- The map is a local diffeomorphism. -/
theorem isLocalDiffeomorph_toFun : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F.toFun := by
  intro p
  obtain ⟨i, hi⟩ := D.exists_param p
  set e := D.chart i
  set e' := D'.chart (F.index i)
  have hto : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e e.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (D.chart_mem_atlas i))
  have hto' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e' e'.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (D'.chart_mem_atlas _))
  refine ⟨{ toPartialEquiv := (e.trans e'.symm).toPartialEquiv
            open_source := (e.trans e'.symm).open_source
            open_target := (e.trans e'.symm).open_target
            contMDiffOn_toFun := ?_
            contMDiffOn_invFun := ?_ }, ⟨hi, ?_⟩, ?_⟩
  · exact (D'.contMDiffOn_param _).comp (hto.mono inter_subset_left) fun q hq => hq.2
  · exact (D.contMDiffOn_param i).comp (hto'.mono inter_subset_left) fun q hq => hq.2
  · obtain ⟨z, hz, rfl⟩ := hi
    change D.chart i (D.param i z) ∈ D'.dom (F.index i)
    rw [D.chart_param hz]
    exact F.dom_subset i hz
  · rintro q ⟨⟨z, hz, rfl⟩, -⟩
    change F.toFun (D.param i z) = D'.param (F.index i) (D.chart i (D.param i z))
    rw [D.chart_param hz, F.toFun_param hz]

/-- The map is smooth. -/
theorem contMDiff_toFun : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F.toFun :=
  F.isLocalDiffeomorph_toFun.contMDiff

/-- The map is injective when the map of sheets is. -/
theorem injective_toFun (hs : Injective F.onSheet) : Injective F.toFun := by
  have hg : ∀ {g g'} {x : ℝ}, x ∈ D.interval g → x ∈ D.interval g' →
      F.onGate g = F.onGate g' → g = g' := fun hx hx' h =>
    D.eq_of_mem (hs (by rw [← F.sheet_onGate, ← F.sheet_onGate, h])) hx hx'
  intro p q e
  rcases D.exists_rep p with ⟨j, z, hz, rfl⟩ | ⟨g, x, hx, rfl⟩ <;>
    rcases D.exists_rep q with ⟨j', z', hz', rfl⟩ | ⟨g', x', hx', rfl⟩
  · rw [F.toFun_sheetPoint hz, F.toFun_sheetPoint hz', D'.sheetPoint_eq_iff hz hz'] at e
    rw [hs e.1, e.2]
  · rw [F.toFun_sheetPoint hz, F.toFun_linePoint hx'] at e
    exact absurd e.symm (D'.linePoint_ne_sheetPoint (F.interval_subset g' hx') _ _)
  · rw [F.toFun_linePoint hx, F.toFun_sheetPoint hz'] at e
    exact absurd e (D'.linePoint_ne_sheetPoint (F.interval_subset g hx) _ _)
  · rw [F.toFun_linePoint hx, F.toFun_linePoint hx',
      D'.linePoint_eq_iff (F.interval_subset g hx) (F.interval_subset g' hx')] at e
    rcases e with ⟨h1, rfl⟩ | ⟨h1, h2⟩
    · rw [hg hx' hx h1]
    · rw [F.mate_onGate] at h1
      rw [F.shift_onGate] at h2
      subst h2
      rw [hg hx' (D.shift_sub_mem hx) h1, D.linePoint_mate hx]

/-- The map keeps intervals and lifts the gates of each sheet. -/
structure IsCovering : Prop where
  /-- Intervals are kept. -/
  interval_eq : ∀ g, D'.interval (F.onGate g) = D.interval g
  /-- Every gate of the image of a sheet comes from a gate of the sheet. -/
  exists_gate : ∀ j g', D'.sheet g' = F.onSheet j → ∃ g, D.sheet g = j ∧ F.onGate g = g'

/-- A gate over a given gate is determined by its sheet. -/
theorem IsCovering.gate_unique (hF : F.IsCovering) {g g₂ : D.Gate}
    (hs : D.sheet g = D.sheet g₂) (hg : F.onGate g = F.onGate g₂) : g = g₂ := by
  have hx : (D.lo g + D.hi g) / 2 ∈ D.interval g :=
    ⟨by linarith [D.lo_lt_hi g], by linarith [D.lo_lt_hi g]⟩
  refine D.eq_of_mem hs hx ?_
  rw [← hF.interval_eq, ← hg, hF.interval_eq]
  exact hx

/-- The point over a point in a parametrised piece is in a piece over it. -/
theorem IsCovering.exists_index (hF : F.IsCovering) {p : D.Point} {k : D'.Sheet ⊕ D'.Gate}
    {z : ℂ} (hz : z ∈ D'.dom k) (e : F.toFun p = D'.param k z) :
    ∃ i, F.index i = k ∧ z ∈ D.dom i ∧ p = D.param i z := by
  rcases k with j' | g'
  · rcases D.exists_rep p with ⟨j, w, hw, rfl⟩ | ⟨g, x, hx, rfl⟩
    · rw [F.toFun_sheetPoint hw] at e
      obtain ⟨e1, rfl⟩ := (D'.sheetPoint_eq_iff hw hz).1 e
      exact ⟨Sum.inl j, congrArg Sum.inl e1, hz, rfl⟩
    · rw [F.toFun_linePoint hx] at e
      exact absurd e (D'.linePoint_ne_sheetPoint (F.interval_subset g hx) _ _)
  replace e : F.toFun p = D'.gateMap g' z := e
  replace hz : z.re ∈ D'.interval g' := hz
  rcases D.exists_rep p with ⟨j, w, hw, rfl⟩ | ⟨g, x, hx, rfl⟩
  · rw [F.toFun_sheetPoint hw] at e
    rcases lt_trichotomy z.im 0 with h | h | h
    · rw [gateMap_of_neg D' h] at e
      obtain ⟨e1, rfl⟩ := (D'.sheetPoint_eq_iff hw (by simpa using h)).1 e
      obtain ⟨g, rfl, hg⟩ := hF.exists_gate j (D'.mate g') e1.symm
      have hg' : F.onGate (D.mate g) = g' := by rw [← F.mate_onGate, hg, D'.mate_mate]
      refine ⟨Sum.inr (D.mate g), congrArg Sum.inr hg', ?_, ?_⟩
      · change z.re ∈ D.interval (D.mate g)
        rw [← hF.interval_eq, hg']
        exact hz
      · change _ = D.gateMap _ z
        rw [gateMap_of_neg D h, D.mate_mate, ← F.shift_onGate, hg']
    · rw [gateMap_of_zero D' h] at e
      exact absurd e.symm (D'.linePoint_ne_sheetPoint hz _ _)
    · rw [gateMap_of_pos D' h] at e
      obtain ⟨e1, rfl⟩ := (D'.sheetPoint_eq_iff hw h).1 e
      obtain ⟨g, rfl, hg⟩ := hF.exists_gate j g' e1.symm
      refine ⟨Sum.inr g, congrArg Sum.inr hg, ?_, (D.gateMap_of_pos h).symm⟩
      change w.re ∈ D.interval g
      rw [← hF.interval_eq, hg]
      exact hz
  · rw [F.toFun_linePoint hx] at e
    have hx' := F.interval_subset g hx
    rcases lt_trichotomy z.im 0 with h | h | h
    · rw [gateMap_of_neg D' h] at e
      exact absurd e (D'.linePoint_ne_sheetPoint hx' _ _)
    · rw [gateMap_of_zero D' h, D'.linePoint_eq_iff hx' hz] at e
      rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · refine ⟨Sum.inr g, congrArg Sum.inr e1.symm, ?_, ?_⟩
        · change z.re ∈ D.interval g
          rw [e2]; exact hx
        · change _ = D.gateMap g z
          rw [gateMap_of_zero D h, e2]
      · rw [F.mate_onGate] at e1
        rw [F.shift_onGate] at e2
        refine ⟨Sum.inr (D.mate g), congrArg Sum.inr e1.symm, ?_, ?_⟩
        · change z.re ∈ D.interval (D.mate g)
          rw [e2]; exact D.shift_sub_mem hx
        · change _ = D.gateMap (D.mate g) z
          rw [gateMap_of_zero D h, e2, D.linePoint_mate hx]
    · rw [gateMap_of_pos D' h] at e
      exact absurd e (D'.linePoint_ne_sheetPoint hx' _ _)

/-- Different pieces over one piece are disjoint. -/
theorem IsCovering.index_unique (hF : F.IsCovering) {i i₂ : D.Sheet ⊕ D.Gate} {z : ℂ}
    (hz : z ∈ D.dom i) (hz₂ : z ∈ D.dom i₂) (hi : F.index i = F.index i₂)
    (e : D.param i z = D.param i₂ z) : i = i₂ := by
  rcases i with j | g <;> rcases i₂ with j₂ | g₂
  · rw [((D.sheetPoint_eq_iff hz hz).1 e).1]
  · cases hi
  · cases hi
  replace e : D.gateMap g z = D.gateMap g₂ z := e
  replace hz : z.re ∈ D.interval g := hz
  replace hz₂ : z.re ∈ D.interval g₂ := hz₂
  replace hi : F.onGate g = F.onGate g₂ := Sum.inr.inj hi
  congr 1
  rcases lt_trichotomy z.im 0 with h | h | h
  · rw [gateMap_of_neg D h, gateMap_of_neg D h,
      D.sheetPoint_eq_iff (by simpa using h) (by simpa using h)] at e
    have := hF.gate_unique F e.1 (by rw [← F.mate_onGate, hi, F.mate_onGate])
    rw [← D.mate_mate g, this, D.mate_mate]
  · rw [gateMap_of_zero D h, gateMap_of_zero D h, D.linePoint_eq_iff hz hz₂] at e
    rcases e with ⟨e1, -⟩ | ⟨e1, -⟩
    · exact e1.symm
    · rw [e1, ← F.mate_onGate] at hi
      exact absurd hi.symm (D'.mate_ne _)
  · rw [gateMap_of_pos D h, gateMap_of_pos D h, D.sheetPoint_eq_iff h h] at e
    exact hF.gate_unique F e.1 hi

/-- The domains over a domain are the same. -/
theorem IsCovering.dom_eq (hF : F.IsCovering) : ∀ i, D.dom i = D'.dom (F.index i)
  | Sum.inl _ => rfl
  | Sum.inr g => by
    change {z : ℂ | z.re ∈ D.interval g} = {z | z.re ∈ D'.interval (F.onGate g)}
    rw [hF.interval_eq]

open Classical in
/-- A map which keeps intervals and lifts gates is a covering map. -/
theorem isCoveringMap_toFun (hF : F.IsCovering) : IsCoveringMap F.toFun := by
  intro x
  obtain ⟨k, hk⟩ := D'.exists_param x
  let τ : TopologicalSpace {i // F.index i = k} := ⊥
  have : DiscreteTopology {i // F.index i = k} := ⟨rfl⟩
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := {i // F.index i = k}) ?_
  set e' := D'.chart k with he'
  have hU : IsOpen e'.source := e'.open_source
  refine ⟨inferInstance, e'.source, hk, hU, hU.preimage F.contMDiff_toFun.continuous, ?_⟩
  have hsel : ∀ p : F.toFun ⁻¹' e'.source, ∃ i : {i // F.index i = k},
      e' (F.toFun p) ∈ D.dom i.1 ∧ (p : D.Point) = D.param i.1 (e' (F.toFun p)) := by
    intro p
    obtain ⟨z, hz, he⟩ := p.2
    obtain ⟨i, hi, hzi, hp⟩ := hF.exists_index F hz he.symm
    have : e' (F.toFun p) = z := by rw [← he, he', D'.chart_param hz]
    exact ⟨⟨i, hi⟩, by rw [this]; exact ⟨hzi, hp⟩⟩
  have hzmem : ∀ (u : e'.source) (i : {i // F.index i = k}), e' u ∈ D.dom i.1 := by
    intro u i
    rw [hF.dom_eq F, i.2]
    exact e'.map_source u.2
  have hback : ∀ (u : e'.source) (i : {i // F.index i = k}),
      F.toFun (D.param i.1 (e' u)) = u := by
    intro u i
    rw [F.toFun_param (hzmem u i), i.2]
    exact D'.param_chart u.2
  choose sel hsel1 hsel2 using hsel
  have hval : ∀ (p : F.toFun ⁻¹' e'.source) (i : {i // F.index i = k}) (z : ℂ), z ∈ D.dom i.1 →
      (p : D.Point) = D.param i.1 z → sel p = i := by
    intro p i z hz hp
    have hz' : e' (F.toFun p) = z := by
      rw [hp, F.toFun_param hz, i.2, he', D'.chart_param (i.2 ▸ F.dom_subset i.1 hz)]
    refine Subtype.ext (hF.index_unique F (hz' ▸ hsel1 p) hz ((sel p).2.trans i.2.symm) ?_)
    rw [← hp, ← hz']
    exact (hsel2 p).symm
  refine ⟨
    { toFun := fun p => (⟨F.toFun p, p.2⟩, sel p)
      invFun := fun q => ⟨D.param q.2.1 (e' q.1), by
        change F.toFun _ ∈ e'.source
        rw [hback q.1 q.2]; exact q.1.2⟩
      left_inv := fun p => Subtype.ext (hsel2 p).symm
      right_inv := fun q => Prod.ext (Subtype.ext (hback q.1 q.2))
        (hval ⟨_, _⟩ q.2 (e' q.1) (hzmem q.1 q.2) rfl)
      continuous_toFun := ?_
      continuous_invFun := ?_ }, fun _ => rfl⟩
  · refine ((F.contMDiff_toFun.continuous.comp continuous_subtype_val).subtype_mk _).prodMk ?_
    refine (IsLocallyConstant.iff_eventually_eq _).2 (fun p => ?_) |>.continuous
    have hmem : (p : D.Point) ∈ D.param (sel p).1 '' D.dom (sel p).1 :=
      ⟨_, hsel1 p, (hsel2 p).symm⟩
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      ((D.isOpen_param_image _ (D.isOpen_dom _) subset_rfl).mem_nhds hmem)] with q hq
    obtain ⟨z, hz, he⟩ := hq
    exact hval q (sel p) z hz he.symm
  · refine Continuous.subtype_mk ?_ _
    refine continuous_prod_of_discrete_right.2 fun i => ?_
    exact (D.continuousOn_param i.1).comp_continuous
      (e'.continuousOn.comp_continuous continuous_subtype_val fun u => u.2) fun u => hzmem u i

end Hom

end StableMappingClass.EarleEells.GateData
