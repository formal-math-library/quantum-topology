import Canon.AlgebraicGeometry.CharacterVariety.InvariantFunction
import Canon.Geometry.Manifold.Teichmuller.Basic
import Mathlib.Dynamics.Flow
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real

open scoped Manifold ContDiff
open Topology

noncomputable section

namespace Canon.Models.TorusMeridianTwist

attribute [local instance] CharacterVariety.homTopology

/-- The left end `1` or `1/2` of a chart window `(a, a + 1)` on the unit circle. -/
def torusWindow (b : Bool) : ℝ := if b then 1 / 2 else 1

/-- The window used at a point of the circle (avoiding the point `1 = 0`). -/
def torusPick (t : UnitAddCircle) : Bool := by
  classical exact decide (t = ((1 : ℝ) : UnitAddCircle))

/-- A point of the circle avoids the end of its chosen window. -/
theorem ne_torusWindow_torusPick (t : UnitAddCircle) :
    t ≠ ((torusWindow (torusPick t) : ℝ) : UnitAddCircle) := by
  classical
  by_cases h : t = ((1 : ℝ) : UnitAddCircle)
  · have hp : torusPick t = true := by simp [torusPick, h]
    rw [hp, h, torusWindow, if_pos rfl]
    intro h'
    have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 1 / 2)
      (x := 1) (y := 1 / 2) (by norm_num) (by norm_num)).1 h'
    norm_num at this
  · have hp : torusPick t = false := by simp [torusPick, h]
    rw [hp, torusWindow, if_neg Bool.false_ne_true]
    exact h

/-- The closed annulus `ℝ/ℤ × [0, 1]`, the torus cut along a meridian. -/
abbrev Annulus : Type := UnitAddCircle × Set.Icc (0 : ℝ) 1

/-- The torus `ℝ/ℤ × ℝ/ℤ`. -/
abbrev Torus : Type := UnitAddCircle × UnitAddCircle

/-- The sign of an end chart (`1` at `r = 0`, `-1` at `r = 1`). -/
def annSign (e : Bool) : ℝ := if e then -1 else 1

/-- The end of the annulus read by an end chart. -/
def annEnd (e : Bool) : ℝ := if e then 1 else 0

/-- An end chart squares its sign away. -/
theorem annSign_mul_self (e : Bool) : annSign e * annSign e = 1 := by
  cases e <;> norm_num [annSign]

/-- An end chart lands in the half-plane. -/
theorem annSign_mul_nonneg (e : Bool) (t : Set.Icc (0 : ℝ) 1) :
    0 ≤ annSign e * ((t : ℝ) - annEnd e) := by
  obtain ⟨t, h0, h1⟩ := t
  cases e <;> simp [annSign, annEnd] <;> linarith

/-- An end chart is inverted inside `[0, 1]`. -/
theorem annEnd_add_mem (e : Bool) {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) :
    annEnd e + annSign e * u ∈ Set.Icc (0 : ℝ) 1 := by
  cases e <;> simp [annSign, annEnd] <;> constructor <;> linarith

/-- The circle coordinate on the window `(a, a + 1)`. -/
def circ (a : ℝ) (θ : UnitAddCircle) : ℝ :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).symm θ

/-- The circle coordinate lies in its window. -/
theorem circ_mem {a : ℝ} {θ : UnitAddCircle} (h : θ ≠ (a : UnitAddCircle)) :
    circ a θ ∈ Set.Ioo a (a + 1) :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).map_target (x := θ) h

/-- The circle coordinate is a section of the projection. -/
theorem coe_circ {a : ℝ} {θ : UnitAddCircle} (h : θ ≠ (a : UnitAddCircle)) :
    ((circ a θ : ℝ) : UnitAddCircle) = θ :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).right_inv (x := θ) h

/-- The circle coordinate of a point of the window. -/
theorem circ_coe {a v : ℝ} (h : v ∈ Set.Ioo a (a + 1)) : circ a (v : UnitAddCircle) = v :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).left_inv (x := v) h

/-- A point of the window avoids its end. -/
theorem coe_ne_of_mem {a v : ℝ} (h : v ∈ Set.Ioo a (a + 1)) :
    (v : UnitAddCircle) ≠ (a : UnitAddCircle) :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).map_source (x := v) h

/-- The end chart of the annulus on the circle window `c.1`, at the end `c.2`. -/
def annulusChart (c : Bool × Bool) :
    OpenPartialHomeomorph Annulus (EuclideanHalfSpace 2) where
  toFun p := ⟨WithLp.toLp 2 ![annSign c.2 * ((p.2 : ℝ) - annEnd c.2),
    annSign c.2 * circ (torusWindow c.1) p.1], by simpa using annSign_mul_nonneg c.2 p.2⟩
  invFun x := (((annSign c.2 * x.1 1 : ℝ) : UnitAddCircle),
    Set.projIcc 0 1 zero_le_one (annEnd c.2 + annSign c.2 * x.1 0))
  source := {p | p.1 ≠ ((torusWindow c.1 : ℝ) : UnitAddCircle) ∧
    annSign c.2 * ((p.2 : ℝ) - annEnd c.2) < 1}
  target := {x | x.1 0 < 1 ∧
    annSign c.2 * x.1 1 ∈ Set.Ioo (torusWindow c.1) (torusWindow c.1 + 1)}
  map_source' p hp := by
    refine ⟨by simpa using hp.2, ?_⟩
    simpa [← mul_assoc, annSign_mul_self] using circ_mem hp.1
  map_target' x hx := by
    have h0 : (0 : ℝ) ≤ x.1 0 := x.2
    refine ⟨coe_ne_of_mem hx.2, ?_⟩
    rw [Set.projIcc_of_mem _ (annEnd_add_mem c.2 h0 hx.1)]
    simpa [← mul_assoc, annSign_mul_self] using hx.1
  left_inv' p hp := by
    obtain ⟨θ, t⟩ := p
    obtain ⟨h1, -⟩ := hp
    refine Prod.ext ?_ ?_
    · simpa [← mul_assoc, annSign_mul_self] using coe_circ h1
    · have e : annEnd c.2 + annSign c.2 * (annSign c.2 * ((t : ℝ) - annEnd c.2)) = t := by
        rw [← mul_assoc, annSign_mul_self]; ring
      change Set.projIcc 0 1 zero_le_one (annEnd c.2 + annSign c.2 *
        (annSign c.2 * ((t : ℝ) - annEnd c.2))) = t
      rw [e, Set.projIcc_val]
  right_inv' x hx := by
    have h0 : (0 : ℝ) ≤ x.1 0 := x.2
    apply Subtype.ext
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [Set.projIcc_of_mem _ (annEnd_add_mem c.2 h0 hx.1)]
      simp only [add_sub_cancel_left, ← mul_assoc, annSign_mul_self, one_mul]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [circ_coe hx.2, ← mul_assoc, annSign_mul_self, one_mul]
  open_source := by
    refine (isOpen_compl_singleton.preimage continuous_fst).inter ?_
    exact isOpen_lt (continuous_const.mul ((continuous_subtype_val.comp
      continuous_snd).sub continuous_const)) continuous_const
  open_target := by
    have c0 := (EuclideanSpace.proj (0 : Fin 2)).continuous.comp
      (continuous_subtype_val (p := fun x : EuclideanSpace ℝ (Fin 2) => 0 ≤ x 0))
    have c1 : Continuous fun x : EuclideanHalfSpace 2 => annSign c.2 * x.1 1 :=
      continuous_const.mul ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp
        continuous_subtype_val)
    exact (isOpen_lt c0 continuous_const).inter (isOpen_Ioo.preimage c1)
  continuousOn_toFun := by
    have hc : ContinuousOn (fun p : Annulus => circ (torusWindow c.1) p.1)
        {p | p.1 ≠ ((torusWindow c.1 : ℝ) : UnitAddCircle) ∧
          annSign c.2 * ((p.2 : ℝ) - annEnd c.2) < 1} :=
      (AddCircle.openPartialHomeomorphCoe (1 : ℝ) _).continuousOn_invFun.comp
        continuous_fst.continuousOn fun p hp => hp.1
    refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
    exact (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => by
      fin_cases i
      · exact (continuous_const.mul ((continuous_subtype_val.comp
          continuous_snd).sub continuous_const)).continuousOn
      · exact continuousOn_const.mul hc)
  continuousOn_invFun := by
    refine Continuous.continuousOn (Continuous.prodMk ?_ ?_)
    · exact (AddCircle.continuous_mk' 1).comp (continuous_const.mul
        ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val))
    · exact continuous_projIcc.comp (continuous_const.add (continuous_const.mul
        ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val)))

/-- The end chart picked at height `t` reaches `t`. -/
theorem annPick_lt_one {t : ℝ} :
    annSign (decide (1 / 2 < t)) * (t - annEnd (decide (1 / 2 < t))) < 1 := by
  by_cases h : 1 / 2 < t
  · rw [decide_eq_true h]; simp only [annSign, annEnd, ↓reduceIte]; linarith
  · rw [decide_eq_false h]; simp only [annSign, annEnd, Bool.false_eq_true, ↓reduceIte]; linarith

/-- The picked end chart reads the boundary as the line `x₀ = 0`. -/
theorem annPick_boundary {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ¬ 0 < annSign (decide (1 / 2 < t)) * (t - annEnd (decide (1 / 2 < t))) ↔ t = 0 ∨ t = 1 := by
  by_cases h : 1 / 2 < t
  · rw [decide_eq_true h]; simp only [annSign, annEnd, ↓reduceIte]
    constructor
    · intro h'; right; by_contra h''; exact h' (by have := lt_of_le_of_ne h1 h''; linarith)
    · rintro (h' | h') <;> (subst h'; norm_num at *)
  · rw [decide_eq_false h]; simp only [annSign, annEnd, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h'; left; by_contra h''
      exact h' (by have := lt_of_le_of_ne h0 (Ne.symm h''); linarith)
    · rintro (h' | h') <;> (subst h'; norm_num at *)

/-- The chart used at a point of the annulus. -/
def annPick (p : Annulus) : Bool × Bool :=
  (torusPick p.1, decide (1 / 2 < (p.2 : ℝ)))

/-- A point lies in the source of its chart. -/
theorem mem_annulusChart_source (p : Annulus) : p ∈ (annulusChart (annPick p)).source :=
  ⟨ne_torusWindow_torusPick _, annPick_lt_one⟩

/-- The closed annulus as a surface with boundary, charted on the half-plane. -/
scoped instance chartedSpaceAnnulus : ChartedSpace (EuclideanHalfSpace 2) Annulus where
  atlas := Set.range annulusChart
  chartAt p := annulusChart (annPick p)
  mem_chart_source := mem_annulusChart_source
  chart_mem_atlas _ := ⟨_, rfl⟩

/-- The boundary of the annulus is its two circles `r = 0`, `r = 1`. -/
theorem mem_boundary_annulus (p : Annulus) :
    p ∈ (𝓡∂ 2).boundary Annulus ↔ (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1 := by
  rw [← ModelWithCorners.compl_interior, Set.mem_compl_iff]
  change ¬ extChartAt (𝓡∂ 2) p p ∈ interior (Set.range (𝓡∂ 2)) ↔ _
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  change ¬ 0 < annSign (decide (1 / 2 < (p.2 : ℝ))) *
    ((p.2 : ℝ) - annEnd (decide (1 / 2 < (p.2 : ℝ)))) ↔ _
  exact annPick_boundary p.2.2.1 p.2.2.2

/-- The interior of the annulus is the open annulus `0 < r < 1`. -/
theorem mem_interior_annulus (p : Annulus) :
    p ∈ (𝓡∂ 2).interior Annulus ↔ (p.2 : ℝ) ≠ 0 ∧ (p.2 : ℝ) ≠ 1 := by
  rw [← ModelWithCorners.compl_boundary, Set.mem_compl_iff, mem_boundary_annulus, not_or]

/-- The gluing map `j : S|α → T²`, `(θ, r) ↦ (r mod 1, θ)`. -/
def torusProj : C(Annulus, Torus) :=
  ⟨fun p => (((p.2 : ℝ) : UnitAddCircle), p.1),
    ((AddCircle.continuous_mk' 1).comp (continuous_subtype_val.comp continuous_snd)).prodMk
      continuous_fst⟩

/-- The meridian `α = {0} × ℝ/ℤ` of the torus. -/
def meridian : Set Torus := {q | q.1 = 0}

/-- A height `r ∈ [0, 1]` is `0` mod `1` exactly at the ends. -/
theorem coe_eq_zero_iff_of_mem {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    (r : UnitAddCircle) = 0 ↔ r = 0 ∨ r = 1 := by
  rcases h1.lt_or_eq with h1 | rfl
  · rw [AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨h0, h1⟩]
    exact ⟨Or.inl, fun h => h.resolve_right h1.ne⟩
  · exact ⟨fun _ => Or.inr rfl, fun _ => AddCircle.coe_period (p := (1 : ℝ))⟩

/-- Heights in `[0, 1)` are determined mod `1`. -/
theorem eq_of_coe_eq {r r' : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (h0' : 0 ≤ r') (h1' : r' < 1)
    (h : (r : UnitAddCircle) = r') : r = r' :=
  (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0) ⟨h0, by rwa [zero_add]⟩
    ⟨h0', by rwa [zero_add]⟩).1 h

/-- The interior of the annulus is the preimage of the complement of the meridian. -/
theorem interior_eq_preimage : (𝓡∂ 2).interior Annulus = torusProj ⁻¹' meridianᶜ := by
  ext p
  rw [mem_interior_annulus, Set.mem_preimage, Set.mem_compl_iff]
  change _ ↔ ¬ ((p.2 : ℝ) : UnitAddCircle) = 0
  rw [coe_eq_zero_iff_of_mem p.2.2.1 p.2.2.2, not_or]

/-- `j` is a closed map (compact source, Hausdorff target). -/
theorem isClosedMap_torusProj : IsClosedMap torusProj :=
  torusProj.continuous.isClosedMap

/-- A closed continuous map injective on a closed set embeds it. -/
theorem isEmbedding_of_isClosed {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) (hcl : IsClosedMap f) {s : Set X} (hs : IsClosed s)
    (hinj : Set.InjOn f s) : IsEmbedding fun y : s => f y :=
  (IsClosedEmbedding.of_continuous_injective_isClosedMap (hf.comp continuous_subtype_val)
    (fun a b h => Subtype.ext (hinj a.2 b.2 h))
    (hcl.comp hs.isClosedEmbedding_subtypeVal.isClosedMap)).isEmbedding

/-- A closed continuous map injective on a full preimage embeds it. -/
theorem isEmbedding_of_preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) (hcl : IsClosedMap f) (U : Set Y)
    (hinj : Set.InjOn f (f ⁻¹' U)) : IsEmbedding fun y : f ⁻¹' U => f y :=
  IsEmbedding.subtypeVal.comp (IsClosedEmbedding.of_continuous_injective_isClosedMap
    hf.restrictPreimage (fun a b h => Subtype.ext (hinj a.2 b.2 (congrArg Subtype.val h)))
    (hcl.restrictPreimage U)).isEmbedding

/-- `j` is injective on each of the two boundary circles. -/
theorem injOn_level (r : ℝ) : Set.InjOn torusProj {p : Annulus | (p.2 : ℝ) = r} := by
  intro a ha b hb h
  exact Prod.ext (congrArg Prod.snd h) (Subtype.ext (ha.trans hb.symm))

/-- The image of a boundary circle is the meridian. -/
theorem image_level {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hr : r = 0 ∨ r = 1) :
    torusProj '' {p : Annulus | (p.2 : ℝ) = r} = meridian := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    change (((p.2 : ℝ)) : UnitAddCircle) = 0
    rw [hp]
    exact (coe_eq_zero_iff_of_mem hr0 hr1).2 hr
  · intro hq
    refine ⟨(q.2, ⟨r, hr0, hr1⟩), rfl, Prod.ext ?_ rfl⟩
    exact ((coe_eq_zero_iff_of_mem hr0 hr1).2 hr).trans hq.symm

/-- The open annulus maps onto the complement of the meridian. -/
theorem image_interior_torusProj : torusProj '' (𝓡∂ 2).interior Annulus = meridianᶜ := by
  rw [interior_eq_preimage, Set.image_preimage_eq_iff]
  rintro ⟨a, θ⟩ -
  set r := AddCircle.equivIco 1 0 a
  have h1 : (r : ℝ) < 1 := by simpa using r.2.2
  exact ⟨(θ, ⟨r, r.2.1, h1.le⟩), Prod.ext AddCircle.coe_equivIco rfl⟩

/-- The torus `T² = ℝ/ℤ × ℝ/ℤ` cut along the nonseparating meridian `α = {0} × ℝ/ℤ`: the closed
annulus `S|α = ℝ/ℤ × [0, 1]`, `j(θ, r) = (r mod 1, θ)`, `α₊ = {r = 0}`, `α₋ = {r = 1}`. -/
def torusSplit : SplitSurface Torus meridian where
  carrier := Annulus
  proj := torusProj
  isQuotientMap_proj := isClosedMap_torusProj.isQuotientMap torusProj.continuous
    fun q => by
      set r := AddCircle.equivIco 1 0 q.1
      have h1 : (r : ℝ) < 1 := by simpa using r.2.2
      exact ⟨(q.2, ⟨r, r.2.1, h1.le⟩), Prod.ext AddCircle.coe_equivIco rfl⟩
  isEmbedding_interior := by
    rw [interior_eq_preimage]
    refine isEmbedding_of_preimage torusProj.continuous isClosedMap_torusProj _ ?_
    intro a ha b hb h
    rw [← interior_eq_preimage, mem_interior_annulus] at ha hb
    refine Prod.ext (congrArg Prod.snd h) (Subtype.ext ?_)
    exact eq_of_coe_eq a.2.2.1 (lt_of_le_of_ne a.2.2.2 ha.2) b.2.2.1
      (lt_of_le_of_ne b.2.2.2 hb.2) (congrArg Prod.fst h)
  image_interior := image_interior_torusProj
  plus := {p | (p.2 : ℝ) = 0}
  minus := {p | (p.2 : ℝ) = 1}
  disjoint_plus_minus := Set.disjoint_left.2 fun p h0 h1 => by
    simp only [Set.mem_ofPred_eq] at h0 h1
    rw [h0] at h1
    exact zero_ne_one h1
  plus_union_minus := by
    ext p
    rw [mem_boundary_annulus]
    rfl
  isEmbedding_plus := isEmbedding_of_isClosed torusProj.continuous isClosedMap_torusProj
    (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const) (injOn_level 0)
  image_plus := image_level le_rfl zero_le_one (Or.inl rfl)
  isEmbedding_minus := isEmbedding_of_isClosed torusProj.continuous isClosedMap_torusProj
    (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const) (injOn_level 1)
  image_minus := image_level zero_le_one le_rfl (Or.inr rfl)

/-- The cut surface is the annulus and `j` is `torusProj`. -/
theorem torusSplit_proj : torusSplit.proj = torusProj :=
  rfl

/-- The basepoint `0 ∈ ℝ` over `0 ∈ ℝ/ℤ`. -/
def baseLift : ((↑) : ℝ → UnitAddCircle) ⁻¹' {0} := ⟨0, by simp⟩

/-- The deck-group valued monodromy of the covering `ℝ → ℝ/ℤ` at `0`. -/
def deckHom : FundamentalGroup UnitAddCircle 0 →* (Multiplicative (AddSubgroup.zmultiples
    (1 : ℝ)))ᵐᵒᵖ :=
  (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).fundamentalGroupToMulOpposite baseLift

/-- The degree (winding number) of a loop class at `0 ∈ ℝ/ℤ`, as a real number. -/
def degree (γ : FundamentalGroup.Concat UnitAddCircle 0) : ℝ :=
  ((Multiplicative.toAdd (α := AddSubgroup.zmultiples (1 : ℝ)) (deckHom γ.unop).unop : _) : ℝ)

/-- The degree is the endpoint of the lift of the loop from `0`. -/
theorem degree_eq (γ : FundamentalGroup.Concat UnitAddCircle 0) :
    degree γ = ((AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).isCoveringMap.monodromy
      γ.unop baseLift : ℝ) := by
  have h := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).unop_fundamentalGroupToMulOpposite_smul
    (e := baseLift) (γ := γ.unop)
  rw [← h, ← toAdd_vadd, AddSubgroup.vadd_def, vadd_eq_add]
  exact (add_zero _).symm

/-- The degree is additive. -/
theorem degree_mul (γ δ : FundamentalGroup.Concat UnitAddCircle 0) :
    degree (γ * δ) = degree γ + degree δ := by
  simp only [degree, MulOpposite.unop_mul, map_mul, toAdd_mul, AddSubgroup.coe_add]

/-- The degree of the class of a loop `L` at `0` is the endpoint `Γ(1)` of a lift `Γ` from `0`. -/
theorem degree_mk_of_lift (L : Path (0 : UnitAddCircle) 0) (Γ : C(unitInterval, ℝ))
    (hΓ : ∀ s, ((Γ s : ℝ) : UnitAddCircle) = L s) (h0 : Γ 0 = 0) :
    degree (FundamentalGroup.Concat.mk L) = Γ 1 := by
  rw [degree_eq]
  have hΓ' := ((AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).isCoveringMap.eq_liftPath_iff'
    (γ := L.toContinuousMap) (e := (0 : ℝ)) (Γ := Γ) (by simp)).2 ⟨funext hΓ, h0⟩
  exact (congrArg (fun g : C(unitInterval, ℝ) => g 1) hΓ').symm

/-- The class of a loop pushed forward by a map. -/
theorem concat_map_mk {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    {x : X} {y : Y} (h : f x = y) (L : Path x x) :
    FundamentalGroup.Concat.map f h (FundamentalGroup.Concat.mk L) =
      FundamentalGroup.Concat.mk ((L.map f.continuous).cast h.symm h.symm) := by
  apply MulOpposite.unop_injective
  show FundamentalGroup.mapOfEq f h (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk L)) =
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk _)
  rw [FundamentalGroup.mapOfEq_apply]
  rfl

/-- Pointwise comparison of two concatenations (of possibly different paths). -/
theorem trans_apply_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (f : X → Y) (g : Z → Y) {a b c : X} {a' b' c' : Z} (A : Path a b) (B : Path b c)
    (A' : Path a' b') (B' : Path b' c') (hA : ∀ s, f (A s) = g (A' s))
    (hB : ∀ s, f (B s) = g (B' s)) (s : unitInterval) :
    f ((A.trans B) s) = g ((A'.trans B') s) := by
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  exacts [hA _, hB _]

/-- Pointwise comparison of two reversed paths. -/
theorem symm_apply_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (f : X → Y) (g : Z → Y) {a b : X} {a' b' : Z} (A : Path a b) (A' : Path a' b')
    (hA : ∀ s, f (A s) = g (A' s)) (s : unitInterval) : f (A.symm s) = g (A'.symm s) := by
  simp only [Path.symm_apply]
  exact hA _

/-- The base point `(0, 0)` of the annulus, on `α₊`. -/
def basePt : Annulus := (0, ⟨0, le_rfl, zero_le_one⟩)

/-- The base point `x = j(0, 0) = (0, 0)` of the torus, on `α`. -/
def x0 : Torus := torusProj basePt

/-- The first coordinate of the base point is `0`. -/
theorem x0_fst : (ContinuousMap.fst : C(Torus, UnitAddCircle)) x0 = 0 := by
  show ((0 : ℝ) : UnitAddCircle) = 0
  simp

/-- The winding number across the meridian: the degree of the first coordinate. -/
def windDeg (y : FundamentalGroup.Concat Torus x0) : ℝ :=
  degree (FundamentalGroup.Concat.map (ContinuousMap.fst) x0_fst y)

/-- The winding number is additive. -/
theorem windDeg_mul (y z : FundamentalGroup.Concat Torus x0) :
    windDeg (y * z) = windDeg y + windDeg z := by
  simp only [windDeg, map_mul, degree_mul]

/-- The winding number of the unit is `0`. -/
theorem windDeg_one : windDeg 1 = 0 := by
  have h := windDeg_mul 1 1
  rw [mul_one] at h
  linarith

/-- A loop `ℓ` of `S|α`, transported to `x` along a path `p` as `[p · j(ℓ) · p⁻¹]`, does not
cross `α`: its winding number is `0`. The lift to `ℝ` is: the lift `P̃` of the path, the height
`r` of the loop shifted by the integer `P̃(1) - r(c)`, and `P̃` backwards. -/
theorem windDeg_mk_loop {c : Annulus} (p : Path x0 (torusProj c)) (ℓ : Path c c) :
    windDeg (FundamentalGroup.Concat.mk ((p.trans (ℓ.map torusProj.continuous)).trans
      p.symm)) = 0 := by
  have cov := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).isCoveringMap
  let Pc : C(unitInterval, UnitAddCircle) := ContinuousMap.fst.comp p.toContinuousMap
  have hP0 : Pc 0 = ((0 : ℝ) : UnitAddCircle) := by
    simpa [Pc] using x0_fst
  set P := cov.liftPath Pc 0 hP0 with hPdef
  have hP : ∀ s, ((P s : ℝ) : UnitAddCircle) = (p s).1 := fun s =>
    congrFun (cov.liftPath_lifts Pc 0 hP0) s
  have hPz : P 0 = 0 := cov.liftPath_zero Pc 0 hP0
  let Pp : Path (0 : ℝ) (P 1) := ⟨P, hPz, rfl⟩
  set k : ℝ := P 1 - (c.2 : ℝ)
  have hk : ((k : ℝ) : UnitAddCircle) = 0 := by
    have h1 := hP 1
    rw [p.target] at h1
    rw [AddCircle.coe_sub, h1, sub_eq_zero]
    rfl
  let M : Path (P 1) (P 1) :=
    { toFun := fun s => ((ℓ s).2 : ℝ) + k
      continuous_toFun := (continuous_subtype_val.comp (continuous_snd.comp ℓ.continuous)).add
        continuous_const
      source' := by simp [k]
      target' := by simp [k] }
  have hM : ∀ s, ((M s : ℝ) : UnitAddCircle) = (torusProj (ℓ s)).1 := fun s => by
    change ((((ℓ s).2 : ℝ) + k : ℝ) : UnitAddCircle) = (((ℓ s).2 : ℝ) : UnitAddCircle)
    rw [AddCircle.coe_add, hk, add_zero]
  let Γ : Path (0 : ℝ) 0 := (Pp.trans M).trans Pp.symm
  rw [windDeg, concat_map_mk]
  rw [degree_mk_of_lift _ Γ.toContinuousMap ?_ Γ.source]
  · exact Γ.target
  intro s
  rw [Path.cast_coe]
  refine trans_apply_comp _ Prod.fst _ _ _ _ ?_ ?_ s
  · exact trans_apply_comp _ Prod.fst _ _ _ _ hP hM
  · exact symm_apply_comp _ Prod.fst _ _ hP

/-- The meridian loop `θ ↦ (θ, 0)` of `S|α` on `α₊`, at the base point. -/
def meridianLoop : Path basePt basePt where
  toFun s := (((s : ℝ) : UnitAddCircle), ⟨0, le_rfl, zero_le_one⟩)
  continuous_toFun := ((AddCircle.continuous_mk' 1).comp continuous_subtype_val).prodMk
    continuous_const
  source' := by simp [basePt]
  target' := by
    simp only [Set.Icc.coe_one, basePt, Prod.mk.injEq, and_true]
    exact AddCircle.coe_period (p := (1 : ℝ))

/-- The class `α = [j ∘ meridianLoop] ∈ π₁(T², x)` of the meridian, transported along the
constant path: an element of `π₁(S|α)`. -/
def meridianClass : FundamentalGroup.Concat Torus x0 :=
  FundamentalGroup.Concat.mk (((Path.refl x0).trans (meridianLoop.map torusProj.continuous)).trans
    (Path.refl x0).symm)

/-- The meridian does not cross itself: `w(α) = 0`. -/
theorem windDeg_meridianClass : windDeg meridianClass = 0 :=
  windDeg_mk_loop _ _

/-- The longitude `s ↦ (s mod 1, 0)` of the torus, crossing `α` once. -/
def longitude : Path x0 x0 where
  toFun s := (((s : ℝ) : UnitAddCircle), 0)
  continuous_toFun := ((AddCircle.continuous_mk' 1).comp continuous_subtype_val).prodMk
    continuous_const
  source' := rfl
  target' := by
    show ((((1 : ℝ)) : UnitAddCircle), (0 : UnitAddCircle)) = (((0 : ℝ) : UnitAddCircle), 0)
    rw [AddCircle.coe_period (p := (1 : ℝ))]
    simp

/-- The class `β ∈ π₁(T², x)` of the longitude (Goldman's stable letter). -/
def longitudeClass : FundamentalGroup.Concat Torus x0 :=
  FundamentalGroup.Concat.mk longitude

/-- The longitude crosses the meridian once: `w(β) = 1`. -/
theorem windDeg_longitudeClass : windDeg longitudeClass = 1 := by
  rw [longitudeClass, windDeg, concat_map_mk]
  rw [degree_mk_of_lift _ ⟨Subtype.val, continuous_subtype_val⟩ (fun s => rfl) rfl]
  rfl

/-- The character `y ↦ s · w(y)` of `π₁(T²)` in `(ℝ, +)`, written multiplicatively. -/
def twistChar (s : ℝ) : FundamentalGroup.Concat Torus x0 →* Multiplicative ℝ where
  toFun y := Multiplicative.ofAdd (s * windDeg y)
  map_one' := by rw [windDeg_one, mul_zero, ofAdd_zero]
  map_mul' y z := by rw [windDeg_mul, mul_add, ofAdd_add]

/-- The values of the twist character. -/
theorem twistChar_apply (s : ℝ) (y : FundamentalGroup.Concat Torus x0) :
    twistChar s y = Multiplicative.ofAdd (s * windDeg y) :=
  rfl

/-- Goldman's twist about the meridian on `Hom(π₁(T²), ℝ)` for the invariant function
`f(g) = g² / 2` (variation function `F(g) = g`): `Ξ_tφ = φ · (t φ(α)) w`, so `Ξ_tφ = φ` on
`π₁(S|α)` and `Ξ_tφ(β) = φ(β) + t φ(α)` (formula (4.6), `ζ_t = exp(t F(φ(α))) = t φ(α)`). -/
def goldmanTwist (t : ℝ) (φ : FundamentalGroup.Concat Torus x0 →* Multiplicative ℝ) :
    FundamentalGroup.Concat Torus x0 →* Multiplicative ℝ :=
  φ * twistChar (t * Multiplicative.toAdd (φ meridianClass))

/-- The twist leaves `φ` unchanged on every loop of `S|α` transported to `x` as
`[p · j(ℓ) · p⁻¹]`. -/
theorem goldmanTwist_mk_loop (t : ℝ) (φ : FundamentalGroup.Concat Torus x0 →* Multiplicative ℝ)
    {c : Annulus} (p : Path x0 (torusProj c)) (ℓ : Path c c) :
    goldmanTwist t φ (FundamentalGroup.Concat.mk ((p.trans (ℓ.map torusProj.continuous)).trans
      p.symm)) = φ (FundamentalGroup.Concat.mk ((p.trans (ℓ.map torusProj.continuous)).trans
      p.symm)) := by
  rw [goldmanTwist, MonoidHom.mul_apply, twistChar_apply, windDeg_mk_loop, mul_zero,
    ofAdd_zero, mul_one]

/-- The twist fixes `φ(α)`. -/
theorem goldmanTwist_meridianClass (t : ℝ)
    (φ : FundamentalGroup.Concat Torus x0 →* Multiplicative ℝ) :
    goldmanTwist t φ meridianClass = φ meridianClass := by
  rw [goldmanTwist, MonoidHom.mul_apply, twistChar_apply, windDeg_meridianClass, mul_zero,
    ofAdd_zero, mul_one]

/-- Goldman's twist flow (4.6) about the meridian `α` of the torus, `G = (ℝ, +)`, for the
pointwise topology on `Hom(π₁(T²), ℝ)`. -/
def goldmanFlow : Flow ℝ (FundamentalGroup.Concat Torus x0 →* Multiplicative ℝ) where
  toFun := goldmanTwist
  cont' := by
    refine continuous_induced_rng.2 (continuous_pi fun y => ?_)
    have hev : ∀ z, Continuous fun φ : FundamentalGroup.Concat Torus x0 →* Multiplicative ℝ =>
        φ z := fun z => (continuous_apply z).comp continuous_induced_dom
    have h : Continuous fun q : ℝ × (FundamentalGroup.Concat Torus x0 →* Multiplicative ℝ) =>
        q.2 y * Multiplicative.ofAdd (q.1 * Multiplicative.toAdd (q.2 meridianClass) *
          windDeg y) :=
      ((hev y).comp continuous_snd).mul (continuous_ofAdd.comp ((continuous_fst.mul
        (continuous_toAdd.comp ((hev meridianClass).comp continuous_snd))).mul
          continuous_const))
    exact h
  map_add' t₁ t₂ φ := by
    ext y
    change φ y * twistChar _ y = (goldmanTwist t₂ φ) y * twistChar _ y
    rw [goldmanTwist_meridianClass, goldmanTwist, MonoidHom.mul_apply, twistChar_apply,
      twistChar_apply, twistChar_apply, mul_assoc (φ y), ← ofAdd_add]
    congr 2
    ring
  map_zero' φ := by
    ext y
    change φ y * twistChar _ y = φ y
    rw [twistChar_apply, zero_mul, zero_mul, ofAdd_zero, mul_one]

/-- The flow is the twist: `Ξ_t φ = φ · (t φ(α)) w`. -/
theorem goldmanFlow_apply (t : ℝ) (φ : FundamentalGroup.Concat Torus x0 →* Multiplicative ℝ) :
    goldmanFlow t φ = goldmanTwist t φ :=
  rfl

/-- The flow on the longitude: `Ξ_tφ(β) = φ(β) + t φ(α)` (additively). -/
theorem goldmanFlow_longitudeClass (t : ℝ)
    (φ : FundamentalGroup.Concat Torus x0 →* Multiplicative ℝ) :
    goldmanFlow t φ longitudeClass =
      φ longitudeClass * Multiplicative.ofAdd (t * Multiplicative.toAdd (φ meridianClass)) := by
  change φ longitudeClass * twistChar _ longitudeClass = _
  rw [twistChar_apply, windDeg_longitudeClass, mul_one]

/-- The second coordinate of the base point is `0`. -/
theorem x0_snd : (ContinuousMap.snd : C(Torus, UnitAddCircle)) x0 = 0 :=
  rfl

/-- The degree of the second coordinate, a representation `π₁(T²) → (ℝ, +)` with
`φ₂(α) = 1`. -/
def secondRep : FundamentalGroup.Concat Torus x0 →* Multiplicative ℝ where
  toFun y := Multiplicative.ofAdd (degree (FundamentalGroup.Concat.map
    (ContinuousMap.snd : C(Torus, UnitAddCircle)) x0_snd y))
  map_one' := by
    rw [map_one]
    have h := degree_mul 1 1
    rw [mul_one] at h
    rw [show degree 1 = 0 by linarith, ofAdd_zero]
  map_mul' y z := by rw [map_mul, degree_mul, ofAdd_add]

/-- `φ₂(α) = 1`: the meridian winds once around the second factor. -/
theorem secondRep_meridianClass : secondRep meridianClass = Multiplicative.ofAdd 1 := by
  change Multiplicative.ofAdd (degree _) = _
  congr 1
  let U : Path (0 : ℝ) 1 := ⟨⟨Subtype.val, continuous_subtype_val⟩, rfl, rfl⟩
  let Γ : Path (0 : ℝ) 1 := ((Path.refl (0 : ℝ)).trans U).trans (Path.refl (1 : ℝ)).symm
  rw [meridianClass, concat_map_mk, degree_mk_of_lift _ Γ.toContinuousMap ?_ Γ.source]
  · exact Γ.target
  intro s
  rw [Path.cast_coe]
  refine trans_apply_comp _ Prod.snd _ _ _ _ ?_ ?_ s
  · refine trans_apply_comp _ Prod.snd _ _ _ _ ?_ (fun _ => rfl)
    intro _
    show ((0 : ℝ) : UnitAddCircle) = 0
    simp
  · refine symm_apply_comp _ Prod.snd _ _ ?_
    intro _
    show ((1 : ℝ) : UnitAddCircle) = 0
    exact AddCircle.coe_period (p := (1 : ℝ))

/-- The flow moves points: at `t = 1`, `Ξ_1 φ₂(β) = φ₂(β) + 1 ≠ φ₂(β)`. -/
theorem goldmanFlow_ne_id : goldmanFlow 1 secondRep ≠ secondRep := by
  intro h
  have h1 := DFunLike.congr_fun h longitudeClass
  rw [goldmanFlow_longitudeClass, secondRep_meridianClass, toAdd_ofAdd, one_mul] at h1
  have h2 := congrArg Multiplicative.toAdd h1
  rw [toAdd_mul, toAdd_ofAdd] at h2
  linarith

/-- A competitor deformation `φ ↦ φ · φ₂` moves `φ(α)`: the meridian value gains
`φ₂(α) = 1 ≠ 0` (additively). -/
theorem secondRep_mul_meridianClass_ne (φ : FundamentalGroup.Concat Torus x0 →* Multiplicative ℝ) :
    (φ * secondRep) meridianClass ≠ φ meridianClass := by
  rw [MonoidHom.mul_apply, secondRep_meridianClass]
  intro h
  have h2 := congrArg Multiplicative.toAdd h
  rw [toAdd_mul, toAdd_ofAdd] at h2
  linarith

/-- The real Heisenberg group (upper unitriangular `3 × 3` matrices): triples `(a, b, c)` with
`(a, b, c) (a', b', c') = (a + a', b + b', c + c' + a b')`. -/
@[ext] structure Heis where
  /-- The entry above the diagonal in the first row. -/
  a : ℝ
  /-- The entry above the diagonal in the second row. -/
  b : ℝ
  /-- The corner entry. -/
  c : ℝ

/-- The Heisenberg group law, with unit `(0, 0, 0)` and `(a, b, c)⁻¹ = (-a, -b, -c + a b)`. -/
scoped instance heisGroup : Group Heis where
  mul p q := ⟨p.a + q.a, p.b + q.b, p.c + q.c + p.a * q.b⟩
  one := ⟨0, 0, 0⟩
  inv p := ⟨-p.a, -p.b, -p.c + p.a * p.b⟩
  mul_assoc p q r := Heis.ext (add_assoc p.a q.a r.a) (add_assoc p.b q.b r.b)
    (by change p.c + q.c + p.a * q.b + r.c + (p.a + q.a) * r.b =
        p.c + (q.c + r.c + q.a * r.b) + p.a * (q.b + r.b); ring)
  one_mul p := Heis.ext (zero_add p.a) (zero_add p.b)
    (by change 0 + p.c + 0 * p.b = p.c; ring)
  mul_one p := Heis.ext (add_zero p.a) (add_zero p.b)
    (by change p.c + 0 + p.a * 0 = p.c; ring)
  inv_mul_cancel p := Heis.ext (neg_add_cancel p.a) (neg_add_cancel p.b)
    (by change -p.c + p.a * p.b + p.c + -p.a * p.b = 0; ring)

/-- The coordinates `(a, b, c)` of a point of `Heis`. -/
def Heis.coords (p : Heis) : ℝ × ℝ × ℝ := (p.a, p.b, p.c)

/-- The topology of `Heis`, that of `ℝ³` through the coordinates. -/
scoped instance heisTopology : TopologicalSpace Heis :=
  TopologicalSpace.induced Heis.coords inferInstance

/-- The coordinates are continuous. -/
theorem continuous_heis_coords : Continuous Heis.coords :=
  continuous_induced_dom

/-- The coordinate `a` is continuous. -/
theorem continuous_heis_a : Continuous Heis.a :=
  continuous_fst.comp continuous_heis_coords

/-- The coordinate `b` is continuous. -/
theorem continuous_heis_b : Continuous Heis.b :=
  continuous_fst.comp (continuous_snd.comp continuous_heis_coords)

/-- The coordinate `c` is continuous. -/
theorem continuous_heis_c : Continuous Heis.c :=
  continuous_snd.comp (continuous_snd.comp continuous_heis_coords)

/-- A map into `Heis` with continuous coordinates is continuous. -/
theorem continuous_heis_mk {X : Type*} [TopologicalSpace X] {f g h : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous fun x => Heis.mk (f x) (g x) (h x) :=
  continuous_induced_rng.2 (hf.prodMk (hg.prodMk hh))

/-- `Heis` is a topological group. -/
scoped instance heisTopologicalGroup : IsTopologicalGroup Heis :=
  { continuous_mul := continuous_heis_mk
      ((continuous_heis_a.comp continuous_fst).add (continuous_heis_a.comp continuous_snd))
      ((continuous_heis_b.comp continuous_fst).add (continuous_heis_b.comp continuous_snd))
      (((continuous_heis_c.comp continuous_fst).add (continuous_heis_c.comp continuous_snd)).add
        ((continuous_heis_a.comp continuous_fst).mul (continuous_heis_b.comp continuous_snd)))
    continuous_inv := continuous_heis_mk continuous_heis_a.neg continuous_heis_b.neg
      (continuous_heis_c.neg.add (continuous_heis_a.mul continuous_heis_b)) }

/-- The central one-parameter subgroup `z(s) = (0, 0, s)` of `Heis`. -/
def heisZ (s : ℝ) : Heis := ⟨0, 0, s⟩

/-- `z` is continuous. -/
theorem continuous_heisZ : Continuous heisZ :=
  continuous_heis_mk continuous_const continuous_const continuous_id

/-- `z(0) = 1`. -/
theorem heisZ_zero : heisZ 0 = 1 :=
  rfl

/-- `z(s + t) = z(s) z(t)`. -/
theorem heisZ_add (s t : ℝ) : heisZ (s + t) = heisZ s * heisZ t :=
  Heis.ext (by change (0 : ℝ) = 0 + 0; ring) (by change (0 : ℝ) = 0 + 0; ring)
    (by change s + t = s + t + 0 * 0; ring)

/-- `z(s)` is central. -/
theorem heisZ_comm (s : ℝ) (g : Heis) : heisZ s * g = g * heisZ s :=
  Heis.ext (by change 0 + g.a = g.a + 0; ring) (by change 0 + g.b = g.b + 0; ring)
    (by change s + g.c + 0 * g.b = g.c + s + g.a * 0; ring)

/-- `z(1) ≠ 1`. -/
theorem heisZ_one_ne : heisZ 1 ≠ 1 := fun h => by
  have := congrArg Heis.c h
  change (1 : ℝ) = 0 at this
  norm_num at this

/-- The noncentral one-parameter subgroup `h(s) = (s, 0, 0)` of `Heis`. -/
def heisH (s : ℝ) : Heis := ⟨s, 0, 0⟩

/-- `h` is continuous. -/
theorem continuous_heisH : Continuous heisH :=
  continuous_heis_mk continuous_id continuous_const continuous_const

/-- `h(0) = 1`. -/
theorem heisH_zero : heisH 0 = 1 :=
  rfl

/-- `h(s + t) = h(s) h(t)`. -/
theorem heisH_add (s t : ℝ) : heisH (s + t) = heisH s * heisH t :=
  Heis.ext rfl (by change (0 : ℝ) = 0 + 0; ring) (by change (0 : ℝ) = 0 + 0 + s * 0; ring)

/-- The representation `(ℝ, +) → Heis`, `s ↦ (0, s, 0)`. -/
def heisK : Multiplicative ℝ →* Heis where
  toFun s := ⟨0, Multiplicative.toAdd s, 0⟩
  map_one' := Heis.ext rfl toAdd_one rfl
  map_mul' x y := Heis.ext (by change (0 : ℝ) = 0 + 0; ring) (toAdd_mul x y)
    (by change (0 : ℝ) = 0 + 0 + 0 * Multiplicative.toAdd y; ring)

/-- `h(1) = (1, 0, 0)` and `k(1) = (0, 1, 0)` do not commute: their products differ in the
corner. -/
theorem heisH_one_not_commute : ¬ Commute (heisH 1) (heisK (Multiplicative.ofAdd 1)) := fun h => by
  have := congrArg Heis.c h
  change (0 : ℝ) + 0 + 1 * 1 = 0 + 0 + 0 * 0 at this
  norm_num at this

/-- The central twist about the meridian on `Hom(π₁(T²), Heis)`: `Ξ_tφ(y) = φ(y) z(t w(y))`. -/
def heisTwist (t : ℝ) (φ : FundamentalGroup.Concat Torus x0 →* Heis) :
    FundamentalGroup.Concat Torus x0 →* Heis where
  toFun y := φ y * heisZ (t * windDeg y)
  map_one' := by rw [map_one, windDeg_one, mul_zero, heisZ_zero, mul_one]
  map_mul' y z := by
    rw [map_mul, windDeg_mul, mul_add, heisZ_add]
    simp only [mul_assoc]
    rw [← mul_assoc (φ z), ← heisZ_comm (t * windDeg y) (φ z)]
    simp only [mul_assoc]

/-- The twist leaves `φ` unchanged on every loop of `S|α` transported to `x` as
`[p · j(ℓ) · p⁻¹]`. -/
theorem heisTwist_mk_loop (t : ℝ) (φ : FundamentalGroup.Concat Torus x0 →* Heis)
    {c : Annulus} (p : Path x0 (torusProj c)) (ℓ : Path c c) :
    heisTwist t φ (FundamentalGroup.Concat.mk ((p.trans (ℓ.map torusProj.continuous)).trans
      p.symm)) = φ (FundamentalGroup.Concat.mk ((p.trans (ℓ.map torusProj.continuous)).trans
      p.symm)) := by
  change φ _ * heisZ (t * windDeg _) = _
  rw [windDeg_mk_loop, mul_zero, heisZ_zero, mul_one]

/-- The central twist flow about the meridian `α` of the torus in `Heis`, for the pointwise
topology on `Hom(π₁(T²), Heis)`. -/
def heisFlow : Flow ℝ (FundamentalGroup.Concat Torus x0 →* Heis) where
  toFun := heisTwist
  cont' := by
    refine continuous_induced_rng.2 (continuous_pi fun y => ?_)
    have hev : Continuous fun φ : FundamentalGroup.Concat Torus x0 →* Heis => φ y :=
      (continuous_apply y).comp continuous_induced_dom
    have h : Continuous fun q : ℝ × (FundamentalGroup.Concat Torus x0 →* Heis) =>
        q.2 y * heisZ (q.1 * windDeg y) :=
      (hev.comp continuous_snd).mul (continuous_heisZ.comp (continuous_fst.mul continuous_const))
    exact h
  map_add' t₁ t₂ φ := by
    refine MonoidHom.ext fun y => ?_
    change φ y * heisZ ((t₁ + t₂) * windDeg y) =
      φ y * heisZ (t₂ * windDeg y) * heisZ (t₁ * windDeg y)
    rw [add_mul, heisZ_add, mul_assoc, heisZ_comm]
  map_zero' φ := by
    refine MonoidHom.ext fun y => ?_
    change φ y * heisZ (0 * windDeg y) = φ y
    rw [zero_mul, heisZ_zero, mul_one]

/-- On the longitude: `Ξ_tφ(β) = φ(β) z(t)`. -/
theorem heisFlow_longitudeClass (t : ℝ) (φ : FundamentalGroup.Concat Torus x0 →* Heis) :
    heisFlow t φ longitudeClass = φ longitudeClass * heisZ t := by
  change φ longitudeClass * heisZ (t * windDeg longitudeClass) = _
  rw [windDeg_longitudeClass, mul_one]

/-- Conjugation moves past a central factor, `g (x z(u)) g⁻¹ = g x g⁻¹ z(u)`. -/
theorem heis_conj_mul_heisZ (g x : Heis) (u : ℝ) :
    g * (x * heisZ u) * g⁻¹ = g * x * g⁻¹ * heisZ u := by
  rw [mul_assoc g x, mul_assoc, mul_assoc, heisZ_comm u g⁻¹]
  simp only [mul_assoc]

/-- The central twist followed by conjugation by `h_t = (t, 0, 0)`:
`Ξ_tφ(y) = h_t φ(y) z(t w(y)) h_t⁻¹`. -/
def heisConjTwist (t : ℝ) (φ : FundamentalGroup.Concat Torus x0 →* Heis) :
    FundamentalGroup.Concat Torus x0 →* Heis :=
  (MulAut.conj (heisH t)).toMonoidHom.comp (heisTwist t φ)

/-- The conjugated central twist flow about the meridian in `Heis`, for the pointwise topology. -/
def heisConjFlow : Flow ℝ (FundamentalGroup.Concat Torus x0 →* Heis) where
  toFun := heisConjTwist
  cont' := by
    refine continuous_induced_rng.2 (continuous_pi fun y => ?_)
    have hev : Continuous fun φ : FundamentalGroup.Concat Torus x0 →* Heis => φ y :=
      (continuous_apply y).comp continuous_induced_dom
    have h : Continuous fun q : ℝ × (FundamentalGroup.Concat Torus x0 →* Heis) =>
        heisH q.1 * (q.2 y * heisZ (q.1 * windDeg y)) * (heisH q.1)⁻¹ :=
      ((continuous_heisH.comp continuous_fst).mul ((hev.comp continuous_snd).mul
        (continuous_heisZ.comp (continuous_fst.mul continuous_const)))).mul
        (continuous_heisH.comp continuous_fst).inv
    exact h
  map_add' t₁ t₂ φ := by
    refine MonoidHom.ext fun y => ?_
    change heisH (t₁ + t₂) * (φ y * heisZ ((t₁ + t₂) * windDeg y)) * (heisH (t₁ + t₂))⁻¹ =
      heisH t₁ * (heisH t₂ * (φ y * heisZ (t₂ * windDeg y)) * (heisH t₂)⁻¹ *
        heisZ (t₁ * windDeg y)) * (heisH t₁)⁻¹
    rw [heis_conj_mul_heisZ (heisH (t₁ + t₂)), heis_conj_mul_heisZ (heisH t₂),
      heis_conj_mul_heisZ (heisH t₁), heis_conj_mul_heisZ (heisH t₁), heisH_add, mul_inv_rev,
      add_mul, add_comm (t₁ * windDeg y), heisZ_add]
    simp only [mul_assoc]
  map_zero' φ := by
    refine MonoidHom.ext fun y => ?_
    change heisH 0 * (φ y * heisZ (0 * windDeg y)) * (heisH 0)⁻¹ = φ y
    rw [zero_mul, heisZ_zero, mul_one, heisH_zero, one_mul, inv_one, mul_one]

/-- The conjugated twist on a loop of `S|α`: `Ξ_tφ([p · j(ℓ) · p⁻¹]) = h_t φ(…) h_t⁻¹`. -/
theorem heisConjTwist_mk_loop (t : ℝ) (φ : FundamentalGroup.Concat Torus x0 →* Heis)
    {c : Annulus} (p : Path x0 (torusProj c)) (ℓ : Path c c) :
    heisConjFlow t φ (FundamentalGroup.Concat.mk ((p.trans (ℓ.map torusProj.continuous)).trans
      p.symm)) = heisH t * φ (FundamentalGroup.Concat.mk ((p.trans
      (ℓ.map torusProj.continuous)).trans p.symm)) * (heisH t)⁻¹ :=
  congrArg (fun v => heisH t * v * (heisH t)⁻¹) (heisTwist_mk_loop t φ p ℓ)

/-- The loop `s ↦ (θ + s, r)` of `S|α` around the annulus at `c = (θ, r)`. -/
def annulusLoop (c : Annulus) : Path c c where
  toFun s := (c.1 + ((s : ℝ) : UnitAddCircle), c.2)
  continuous_toFun := (continuous_const.add ((AddCircle.continuous_mk' 1).comp
    continuous_subtype_val)).prodMk continuous_const
  source' := by
    show (c.1 + (((0 : unitInterval) : ℝ) : UnitAddCircle), c.2) = c
    rw [Set.Icc.coe_zero, AddCircle.coe_zero, add_zero]
  target' := by
    show (c.1 + (((1 : unitInterval) : ℝ) : UnitAddCircle), c.2) = c
    rw [Set.Icc.coe_one, AddCircle.coe_period, add_zero]

/-- The loop around the annulus at any point `c`, transported to `x` along any path `p`, winds
once around the second factor: `φ₂([p · j(ℓ_c) · p⁻¹]) = 1`. The lift to `ℝ` is: the lift `P̃` of
the path, `P̃(1) + s` along the loop, and `P̃ + 1` backwards. -/
theorem secondRep_mk_annulusLoop {c : Annulus} (p : Path x0 (torusProj c)) :
    secondRep (FundamentalGroup.Concat.mk ((p.trans ((annulusLoop c).map
      torusProj.continuous)).trans p.symm)) = Multiplicative.ofAdd 1 := by
  have cov := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).isCoveringMap
  let Pc : C(unitInterval, UnitAddCircle) := ContinuousMap.snd.comp p.toContinuousMap
  have hP0 : Pc 0 = ((0 : ℝ) : UnitAddCircle) := by
    simpa [Pc] using x0_snd
  set P := cov.liftPath Pc 0 hP0 with hPdef
  have hP : ∀ s, ((P s : ℝ) : UnitAddCircle) = (p s).2 := fun s =>
    congrFun (cov.liftPath_lifts Pc 0 hP0) s
  have hPz : P 0 = 0 := cov.liftPath_zero Pc 0 hP0
  have h1 : ((P 1 : ℝ) : UnitAddCircle) = (torusProj c).2 := by
    rw [hP 1, p.target]
  let Pp : Path (0 : ℝ) (P 1) := ⟨P, hPz, rfl⟩
  let Q : Path (1 : ℝ) (P 1 + 1) :=
    ⟨⟨fun s => P s + 1, P.continuous.add continuous_const⟩,
      by show P 0 + 1 = 1; rw [hPz, zero_add], rfl⟩
  let M : Path (P 1) (P 1 + 1) :=
    { toFun := fun s => P 1 + (s : ℝ)
      continuous_toFun := continuous_const.add continuous_subtype_val
      source' := by show P 1 + ((0 : unitInterval) : ℝ) = P 1; rw [Set.Icc.coe_zero, add_zero]
      target' := by show P 1 + ((1 : unitInterval) : ℝ) = P 1 + 1; rw [Set.Icc.coe_one] }
  have hM : ∀ s, ((M s : ℝ) : UnitAddCircle) =
      (((annulusLoop c).map torusProj.continuous) s).2 := fun s => by
    change ((P 1 + (s : ℝ) : ℝ) : UnitAddCircle) = (torusProj c).2 + ((s : ℝ) : UnitAddCircle)
    rw [AddCircle.coe_add, h1]
  have hQ : ∀ s, ((Q s : ℝ) : UnitAddCircle) = (p s).2 := fun s => by
    change ((P s + 1 : ℝ) : UnitAddCircle) = _
    rw [AddCircle.coe_add, hP s, AddCircle.coe_period, add_zero]
  let Γ : Path (0 : ℝ) 1 := (Pp.trans M).trans Q.symm
  change Multiplicative.ofAdd (degree _) = _
  congr 1
  rw [concat_map_mk, degree_mk_of_lift _ Γ.toContinuousMap ?_ Γ.source]
  · exact Γ.target
  intro s
  rw [Path.cast_coe]
  refine trans_apply_comp _ Prod.snd _ _ _ _ ?_ ?_ s
  · exact trans_apply_comp _ Prod.snd _ _ _ _ hP hM
  · exact symm_apply_comp _ Prod.snd _ _ hQ

end Canon.Models.TorusMeridianTwist
