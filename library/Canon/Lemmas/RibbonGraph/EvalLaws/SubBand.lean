/-
Sliding the middle column of a band inside the band.
-/
import Canon.Lemmas.RibbonGraph.Tail.FollowFan
import Canon.Lemmas.RibbonGraph.TailIndep.ClearFamily
import Canon.Lemmas.RibbonGraph.TailIndep.ValIsotopy
import Canon.Lemmas.RibbonGraph.TailIndep.NarrowCut

/-!
# Sub-bands of tails

The tails of a cutting hang from a column that the positions of the legs prescribe.  When the
legs move, the column moves, while the tails that follow the diagram keep their columns.  Here a
band is slid to a sub-band: its middle column is moved by `u * d` and its half width shrinks to
`halfWidth * (1 - u / 2)`, for `u` running from `0` to `1`.  For `|d| ≤ halfWidth / 2` these
bands lie in the given one, and the chart and the shift are kept.  For small `d` the systems of
sub-bands of a following system stay clear for all narrower bands, so that their cuts are
isotopic with free ends, and a cutting along the last of them has the value of the cut along the
following system.

## Main definitions and results

* `RibbonGraphB.Diagram.Tail.subBand`, `RibbonGraphB.Diagram.TailSystem.subBand`: the sub-bands.
* `RibbonGraphB.Diagram.TailSystem.eventually_isFanClear_subBand`: they stay clear.
* `RibbonGraphB.Diagram.TailSystem.cutsIsotopic_subBand`: their cuts are isotopic.
* `RibbonGraphB.Diagram.Cutting.val_eq_plugVal_of_cutsIsotopic`: the value of a cutting is the
  value with plugs of any cut whose tangles are isotopic to its own.
-/

open CategoryTheory MonoidalCategory Set Function Filter Autonomous
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B A' B' : Boundary C} {D : Diagram A B}

namespace Tail

variable {c : Fin D.graph.coupons} (T : D.Tail c) {d : ℝ}

/-- The bounds of the sub-band at the stage `s`. -/
theorem subBand_bounds (hd : |d| ≤ T.halfWidth / 2) (s : ℝ) :
    0 < T.halfWidth * (1 - Real.smoothTransition s / 2) ∧
      T.column - T.halfWidth ≤ T.column + Real.smoothTransition s * d -
        T.halfWidth * (1 - Real.smoothTransition s / 2) ∧
      T.column + Real.smoothTransition s * d +
        T.halfWidth * (1 - Real.smoothTransition s / 2) ≤ T.column + T.halfWidth := by
  have h0 := Real.smoothTransition.nonneg s
  have h1 := Real.smoothTransition.le_one s
  have h2 := abs_le.1 hd
  have hw := T.halfWidth_pos
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- The band slid inside itself: at the stage `s`, with `u` the smooth step at `s`, the middle
column moves by `u * d` and the half width is multiplied by `1 - u / 2`. The chart, the depth
and the shift are kept. -/
def subBand (d : ℝ) (hd : |d| ≤ T.halfWidth / 2) (s : ℝ) : D.Tail c where
  chart := T.chart
  column := T.column + Real.smoothTransition s * d
  halfWidth := T.halfWidth * (1 - Real.smoothTransition s / 2)
  depth := T.depth
  shift := T.shift
  margin := T.margin
  chart_contDiff := T.chart_contDiff
  margin_pos := T.margin_pos
  margin_lt := T.margin_lt
  halfWidth_pos := (T.subBand_bounds hd s).1
  column_pos := lt_of_lt_of_le T.column_pos (T.subBand_bounds hd s).2.1
  lt_column x hx := lt_of_lt_of_le (T.lt_column x hx) (T.subBand_bounds hd s).2.1
  column_lt := lt_of_le_of_lt (T.subBand_bounds hd s).2.2 T.column_lt
  chart_eq := T.chart_eq
  chart_foot := T.chart_foot
  foot_pos := by linarith [T.foot_pos, (T.subBand_bounds hd s).2.1]
  foot_lt := by linarith [T.foot_lt, (T.subBand_bounds hd s).2.2]
  chart_immersion q hq := T.chart_immersion q <| hq.imp_right fun h =>
    ⟨⟨(T.subBand_bounds hd s).2.1.trans h.1.1, h.1.2.trans (T.subBand_bounds hd s).2.2⟩, h.2⟩
  chart_mem_openCube q hq := T.chart_mem_openCube q
    ⟨⟨(T.subBand_bounds hd s).2.1.trans hq.1.1, hq.1.2.trans (T.subBand_bounds hd s).2.2⟩, hq.2⟩

/-- A sub-band lies in the band. -/
theorem band_subBand_subset (hd : |d| ≤ T.halfWidth / 2) (s : ℝ) :
    (T.subBand d hd s).band ⊆ T.band := fun _ hq =>
  ⟨⟨(T.subBand_bounds hd s).2.1.trans hq.1.1, hq.1.2.trans (T.subBand_bounds hd s).2.2⟩, hq.2⟩

variable {T} in
/-- A sub-band of a descending tail descends. -/
theorem IsMonotone.subBand (h : T.IsMonotone) (hd : |d| ≤ T.halfWidth / 2) (s : ℝ) :
    (T.subBand d hd s).IsMonotone := fun q hq => h q (T.band_subBand_subset hd s hq)

end Tail

namespace TailSystem

variable (τ : D.TailSystem) {d : Fin D.graph.coupons → ℝ}

/-- The system of sub-bands at the stage `s`, for moves `d c` of the middle columns. -/
def subBand (d : Fin D.graph.coupons → ℝ) (hd : ∀ c, |d c| ≤ (τ c).halfWidth / 2) (s : ℝ) :
    D.TailSystem :=
  fun c => (τ c).subBand (d c) (hd c) s

/-- The columns of the fan of a sub-band are moved columns of the fan of the band. -/
theorem fanColumn_subBand (hd : ∀ c, |d c| ≤ (τ c).halfWidth / 2) (s : ℝ) (ℓ : D.graph.Leg)
    (θ : ℝ) :
    (τ.subBand d hd s).fanColumn ℓ θ = Real.smoothTransition s * d ℓ.coupon +
      τ.fanColumn ℓ (θ * (1 - Real.smoothTransition s / 2)) := by
  change (τ ℓ.coupon).column + Real.smoothTransition s * d ℓ.coupon + θ *
      ((τ ℓ.coupon).column + Real.smoothTransition s * d ℓ.coupon +
        (τ ℓ.coupon).halfWidth * (1 - Real.smoothTransition s / 2) *
          ((2 * (τ.legIndex ℓ : ℝ) + 1 - (τ ℓ.coupon).numLegs) / (τ ℓ.coupon).numLegs) -
        ((τ ℓ.coupon).column + Real.smoothTransition s * d ℓ.coupon)) =
    Real.smoothTransition s * d ℓ.coupon + ((τ ℓ.coupon).column +
      θ * (1 - Real.smoothTransition s / 2) *
        ((τ ℓ.coupon).column + (τ ℓ.coupon).halfWidth *
          ((2 * (τ.legIndex ℓ : ℝ) + 1 - (τ ℓ.coupon).numLegs) / (τ ℓ.coupon).numLegs) -
          (τ ℓ.coupon).column))
  ring

/-- The fan of a sub-band of a following system lies in the fan of the followed system, with
the legs at their new positions and the columns moved. -/
theorem Follows.fan_subBand_subset {D' : Diagram A' B'} {τ' : D'.TailSystem} {τ : D.TailSystem}
    {β : ∀ c, (τ c).Blend} {e : D'.graph = D.graph} (h : τ'.Follows τ β e)
    {d : Fin D'.graph.coupons → ℝ} (hd : ∀ c, |d c| ≤ (τ' c).halfWidth / 2) (s : ℝ)
    (c : Fin D.graph.coupons) :
    (τ'.subBand d hd s).fan (Fin.cast (congrArg coupons e.symm) c) ⊆
      τ.fanFrom (fun ℓ => D'.legX (ℓ.cast e.symm))
        (fun c => Real.smoothTransition s * d (Fin.cast (congrArg coupons e.symm) c)) c := by
  intro q hq
  obtain ⟨ℓ', hq⟩ := mem_iUnion.1 hq
  obtain ⟨hℓ', z, hz, rfl⟩ := mem_iUnion.1 hq
  obtain ⟨ℓ, rfl⟩ : ∃ ℓ : D.graph.Leg, ℓ.cast e.symm = ℓ' := ⟨ℓ'.cast e, Leg.cast_cast e ℓ'⟩
  have hc : ℓ.coupon = c := Fin.cast_injective _ hℓ'
  have htime : (τ'.subBand d hd s).legTime (ℓ.cast e.symm) = τ.legTime ℓ := h.legTime ℓ
  rw [htime] at hz
  have h0 := Real.smoothTransition.nonneg s
  have h1 := Real.smoothTransition.le_one s
  refine mem_iUnion.2 ⟨ℓ, mem_iUnion.2 ⟨hc, (z.1 * (1 - Real.smoothTransition s / 2), z.2),
    ⟨⟨mul_nonneg hz.1.1 (by linarith),
      mul_le_one₀ hz.1.2 (by linarith) (by linarith)⟩, hz.2⟩, ?_⟩⟩
  show D.legCurveBetween ℓ (D'.legX (ℓ.cast e.symm))
      (Real.smoothTransition s * d (Fin.cast (congrArg coupons e.symm) ℓ.coupon) +
        τ.fanColumn ℓ (z.1 * (1 - Real.smoothTransition s / 2))) z.2 =
    D'.legCurveAt (ℓ.cast e.symm) ((τ'.subBand d hd s).fanColumn (ℓ.cast e.symm) z.1) z.2
  rw [τ'.fanColumn_subBand hd s, h.fanColumn, ← legCurveBetween_legX,
    legCurveBetween_congr (D' := D') (D := D) (ℓ' := ℓ.cast e.symm) (ℓ := ℓ) rfl rfl
      (length_legs_cast e.symm ℓ.coupon false)]
  rfl

/-- **The sub-bands of following systems are clear for all narrower bands**, for small moves of
the columns and parameters near that of the diagram. -/
theorem eventually_isFanClear_subBand {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (β : ∀ c, (τ c).Blend) {γ : Fin D.graph.ribbons → P → ℝ → ℝ × ℝ × ℝ}
    {κ : Fin D.graph.coupons → P → ℝ × ℝ → ℝ × ℝ × ℝ} {p₀ : P}
    (hγ : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ContinuousAt (uncurry (γ r)) (p₀, s))
    (hκ : ∀ c q, ContDiffAt ℝ 1 (uncurry (κ c)) (p₀, q))
    (hγ₀ : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, γ r p₀ s = D.strand r s) (hκ₀ : ∀ c, κ c p₀ = D.plaque c)
    (hτ : τ.IsFanClear) :
    ∃ ρ > 0, ∀ᶠ p in 𝓝 p₀, ∀ {A' B' : Boundary C} (D' : Diagram A' B') (e : D'.graph = D.graph),
      (∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
        D'.strand (Fin.cast (congrArg ribbons e.symm) r) s = γ r p s) →
      (∀ c, D'.plaque (Fin.cast (congrArg coupons e.symm) c) = κ c p) →
      ∀ τ' : D'.TailSystem, τ'.Follows τ β e →
        ∀ (d : Fin D'.graph.coupons → ℝ) (hd : ∀ c, |d c| ≤ (τ' c).halfWidth / 2),
          (∀ c, |d c| < ρ) → ∀ s, (τ'.subBand d hd s).IsFanClear := by
  have h1 := τ.eventually_strand_notMem_followChart β hγ hκ hγ₀ hκ₀ hτ.strand_notMem
  have h2 := (τ.eventually_injOn_fanFrom β hκ hκ₀ hτ.injOn).and
    (τ.eventually_disjoint_fanFrom β hκ hκ₀ hτ.disjoint)
  rw [nhds_prod_eq, nhds_prod_eq] at h2
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 h2
  obtain ⟨px, hpx, pd, hpd, hxd⟩ := eventually_prod_iff.1 hpb
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hpd
  have h3 := eventually_forall_mem_of_legX hγ (fun c q => (hκ c q).continuousAt) hγ₀ hκ₀ hpx
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [h1, hpa, h3] with p hp1 hp2 hp3 A' B' D' e hs hpl τ' hf d hd hρd s
  have hsmall : pd fun c => Real.smoothTransition s * d (Fin.cast (congrArg coupons e.symm) c) := by
    refine hball ?_
    rw [dist_zero_right, pi_norm_lt_iff hρ]
    intro c
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg s)]
    exact lt_of_le_of_lt
      (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one s)) (hρd _)
  obtain ⟨hinj, hdis⟩ := hab hp2 (hxd (hp3 _ (legX_cast_spec e hs hpl)) hsmall)
  have hc : ∀ c' : Fin D'.graph.coupons, ∃ c, Fin.cast (congrArg coupons e.symm) c = c' :=
    fun c' => ⟨Fin.cast (congrArg coupons e) c', rfl⟩
  have hr : ∀ r' : Fin D'.graph.ribbons, ∃ r, Fin.cast (congrArg ribbons e.symm) r = r' :=
    fun r' => ⟨Fin.cast (congrArg ribbons e) r', rfl⟩
  have hband : ∀ c' : Fin D'.graph.coupons, (τ'.subBand d hd s c').band ⊆ (τ' c').band :=
    fun c' => (τ' c').band_subBand_subset (hd c') s
  refine ⟨?_, ?_, ?_⟩
  · intro c' r' u hu hmem
    obtain ⟨c, rfl⟩ := hc c'
    obtain ⟨r, rfl⟩ := hr r'
    replace hmem : D'.strand (Fin.cast (congrArg ribbons e.symm) r) u ∈
        (τ' (Fin.cast (congrArg coupons e.symm) c)).chart ''
          (τ' (Fin.cast (congrArg coupons e.symm) c)).band := image_mono (hband _) hmem
    rw [hs r u hu, hf.chart, hf.band, hpl] at hmem
    exact hp1 c r u hu hmem
  · intro c₁' c₂' hne
    obtain ⟨c₁, rfl⟩ := hc c₁'
    obtain ⟨c₂, rfl⟩ := hc c₂'
    have hne' : c₁ ≠ c₂ := fun h => hne (congrArg _ h)
    have key := hdis c₁ c₂ hne'
    rw [← hpl, ← hf.chart, ← hf.band, ← hpl, ← hf.chart] at key
    exact key.mono (image_mono (hband _)) (image_mono (hf.fan_subBand_subset hd s c₂))
  · intro c'
    obtain ⟨c, rfl⟩ := hc c'
    have key := hinj c
    rw [← hpl, ← hf.chart, ← hf.band] at key
    exact key.mono (union_subset_union (hf.fan_subBand_subset hd s c) (hband _))

/-- The systems of sub-bands depend smoothly on the stage. -/
theorem isSmoothOn_subBand (hd : ∀ c, |d c| ≤ (τ c).halfWidth / 2) (U : Set ℝ) :
    IsSmoothOn (τ.subBand d hd) U where
  chart c := ((τ c).chart_contDiff.comp contDiff_snd).contDiffOn
  column _ := (contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)).contDiffOn
  halfWidth _ := (contDiff_const.mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.div_const 2))).contDiffOn
  depth _ := contDiffOn_const

/-- **The cuts along a system and along its last sub-bands are isotopic with free ends**, if all
the sub-bands are clear. -/
theorem cutsIsotopic_subBand (hd : ∀ c, |d c| ≤ (τ c).halfWidth / 2) (hτ : τ.IsSeparated)
    (hsep : ∀ s, (τ.subBand d hd s).IsSeparated) (hA : A.IsCentred) (hB : B.IsCentred) :
    CutsIsotopic τ (τ.subBand d hd 1) (τ.bottom hτ) ((τ.subBand d hd 1).bottom (hsep 1)) := by
  have key := (τ.isSmoothOn_subBand hd (Ioo (-1 : ℝ) 2)).cutsIsotopic_of_isSeparated
    (fun s _ => hsep s) hA hB (s := 0) (s' := 1) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩
  have h0 : ∀ c, (τ.subBand d hd 0 c).column = (τ c).column ∧
      (τ.subBand d hd 0 c).halfWidth = (τ c).halfWidth := fun c => by
    constructor
    · change (τ c).column + Real.smoothTransition 0 * d c = (τ c).column
      rw [Real.smoothTransition.zero, zero_mul, add_zero]
    · change (τ c).halfWidth * (1 - Real.smoothTransition 0 / 2) = (τ c).halfWidth
      rw [Real.smoothTransition.zero, zero_div, sub_zero, mul_one]
  have hfeet : (τ.subBand d hd 0).feet = τ.feet := by
    have hf : (τ.subBand d hd 0).foot = τ.foot := by
      funext ℓ
      unfold foot legColumn Tail.cableColumn
      rw [(h0 ℓ.coupon).1, (h0 ℓ.coupon).2]
      rfl
    unfold feet
    rw [hf]
  refine key.congr
    (fun δ => cutStrand_congr (τ := τ.subBand d hd 0) (τ' := τ)
      (fun c => ⟨rfl, (h0 c).1, (h0 c).2, rfl⟩) δ)
    (fun δ => ⟨rfl, rfl⟩) (Boundary.eq_of_pts_eq ?_) rfl
  change A.pts ∪ (τ.subBand d hd 0).feet = A.pts ∪ τ.feet
  rw [hfeet]

end TailSystem

end Diagram

section Value

open TangleB.RibbonCat RibbonGraphB.Diagram TailSystem

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]
variable {A B : Boundary V} {D : Diagram A B} {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

/-- **The value of a cutting is that of every cut with isotopic tangles.** If a diagram is cut
along tails, which need not be those of a cutting, and its tangles are isotopic with free ends
to those of a cutting, then the value of the cutting is the value with plugs of that cut. -/
theorem Diagram.Cutting.val_eq_plugVal_of_cutsIsotopic (X : D.Cutting) {τ : D.TailSystem}
    {A₁ : Boundary V} {E : Diagram A₁ B} (hE : τ.IsCut E)
    (h : CutsIsotopic τ X.tails A₁ X.bottom)
    (hw : A₁.colWord = A.colWord ++ D.footWords X.order)
    (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c)) (hA : A.IsCentred) (hB : B.IsCentred) :
    X.val hθ p hA hB =
      D.plugVal hθ p X.order E hE.coupons_eq_zero (hE.isCentred hA) hB hw := by
  obtain ⟨δ₀, hδ₀, h⟩ := h
  obtain ⟨δ₁, hall, δ, hδ, -⟩ := hE.exists_width
  obtain ⟨δ₁', hall', δ', hδ', -⟩ := X.isCut.exists_width
  have hδ₁ : 0 < δ₁ := hδ.1.trans hδ.2
  have hδ₁' : 0 < δ₁' := hδ'.1.trans hδ'.2
  have hm0 : 0 < min δ₀ (min δ₁ δ₁') := lt_min hδ₀ (lt_min hδ₁ hδ₁')
  obtain ⟨η, hη⟩ : ∃ η, η = min δ₀ (min δ₁ δ₁') / 2 := ⟨_, rfl⟩
  have hlt : η < min δ₀ (min δ₁ δ₁') := hη ▸ half_lt_self hm0
  have hpos : 0 < η := hη ▸ half_pos hm0
  have hm : η ∈ Ioo 0 δ₀ := ⟨hpos, hlt.trans_le (min_le_left _ _)⟩
  have hm1 : η ∈ Ioo 0 δ₁ := ⟨hpos, hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hm1' : η ∈ Ioo 0 δ₁' :=
    ⟨hpos, hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨F, hF⟩ := hall _ hm1
  obtain ⟨F', hF'⟩ := hall' _ hm1'
  have hcut : τ.IsCut F := ⟨hE.pts_eq, δ₁, hall, _, hm1, hF⟩
  have hcut' : X.tails.IsCut F' := ⟨X.isCut.pts_eq, δ₁', hall', _, hm1', hF'⟩
  obtain ⟨T, hT⟩ := hF.exists_isTangle rfl (hE.isCentred hA) hB
  obtain ⟨T', hT'⟩ := hF'.exists_isTangle rfl (X.isCut.isCentred hA) hB
  rw [X.val_eq_plugVal hθ p hA hB hcut',
    D.plugVal_congr hθ p X.order hE.coupons_eq_zero hcut.coupons_eq_zero (hE.isCentred hA) hB hw
      (hE.freeVal_eq hθ hcut (hE.isCentred hA) hB)]
  exact (D.plugVal_eq_of_freeEndIsotopic hθ p X.order _ _ _ _ hB hw X.colWord_bottom hT hT'
    (h _ hm _ hm F F' hF hF' T T' hT hT')).symm

end Value

end RibbonGraphB

end
