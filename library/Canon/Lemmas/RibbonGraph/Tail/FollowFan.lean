/-
Tail systems that follow a moving diagram stay clear for all narrower bands.
-/
import Canon.Lemmas.RibbonGraph.Tail.Follow
import Canon.Lemmas.RibbonGraph.TailExists.Width

/-!
# Following tail systems stay clear for all narrower bands

A system of tails is clear for all narrower bands (`RibbonGraphB.Diagram.TailSystem.IsFanClear`)
when it is clear with the fans of the coupons in the place of the continuations of their legs.
This is an open condition along a family of diagrams on one graph: if a tail system `τ` of a
diagram `D` has it, so has every tail system that follows `τ` in a diagram of the family, for
the parameters near the one of `D`
(`RibbonGraphB.Diagram.TailSystem.eventually_isFanClear_of_follows`).

The fan of a coupon of the following system is the fan of the coupon of `τ` with the legs
attached at their positions in the new diagram and with the columns moved by `0`
(`RibbonGraphB.Diagram.TailSystem.fanFrom`); these positions are near the old ones, and the
clauses of the condition are open in the parameter, the positions and the moves of the columns.
-/

open CategoryTheory MonoidalCategory Set Function Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B A' B' : Boundary C} {D : Diagram A B}

/-! ### Continuations of legs between a position and a column -/

/-- The continuation in the chart of its coupon of a leg that is attached at the position `x`
of its base, for the column `p`: the plane curve `legCurveAt` with `x` in the place of the
position of the leg. -/
def legCurveBetween (D : Diagram A B) (ℓ : D.graph.Leg) (x p s : ℝ) : ℝ × ℝ :=
  if ℓ.top then shiftCurve x p s
  else turnCurve (D.turnSizeOf ℓ.coupon) x p (D.turnHeightOf ℓ) s

/-- With the position of the leg itself, the continuation between a position and a column is the
continuation `legCurveAt` of the leg. -/
theorem legCurveBetween_legX (ℓ : D.graph.Leg) :
    D.legCurveBetween ℓ (D.legX ℓ) = D.legCurveAt ℓ := rfl

/-- The continuation of a leg between a position and a column is continuous in the position, the
column and the parameter together. -/
theorem continuous_legCurveBetween (ℓ : D.graph.Leg) :
    Continuous fun z : ℝ × ℝ × ℝ => D.legCurveBetween ℓ z.1 z.2.1 z.2.2 := by
  unfold legCurveBetween
  split_ifs
  · exact (contDiff_shiftCurve (E := ℝ × ℝ × ℝ) contDiff_fst contDiff_snd.fst
      contDiff_snd.snd).continuous
  · exact (contDiff_turnCurve (E := ℝ × ℝ × ℝ) _ _ contDiff_fst contDiff_snd.fst
      contDiff_snd.snd).continuous

/-- Two legs at the same place of two coupons with the same number of legs on the bottom base
have the same continuations between a position and a column. -/
theorem legCurveBetween_congr {D' : Diagram A' B'} {ℓ' : D'.graph.Leg} {ℓ : D.graph.Leg}
    (ht : ℓ'.top = ℓ.top) (hi : (ℓ'.idx : ℕ) = ℓ.idx)
    (hn : (D'.graph.legs ℓ'.coupon false).length = (D.graph.legs ℓ.coupon false).length) :
    D'.legCurveBetween ℓ' = D.legCurveBetween ℓ := by
  obtain ⟨c', top', i'⟩ := ℓ'
  obtain ⟨c, top, i⟩ := ℓ
  simp only at ht hi hn
  subst ht
  funext x p s
  simp only [legCurveBetween, turnSizeOf, turnHeightOf, hi, hn]

namespace TailSystem

/-- The fan of the coupon `c` when the leg `ℓ` is attached at the position `x ℓ` and the columns
of the coupon `c` are moved by `d c`: the plane set swept by the continuations of the legs of `c`,
attached at these positions, while their moved columns go to the moved middle column of the
band. -/
def fanFrom (τ : D.TailSystem) (x : D.graph.Leg → ℝ) (d : Fin D.graph.coupons → ℝ)
    (c : Fin D.graph.coupons) : Set (ℝ × ℝ) :=
  ⋃ ℓ : D.graph.Leg, ⋃ (_ : ℓ.coupon = c),
    (fun z : ℝ × ℝ => D.legCurveBetween ℓ (x ℓ) (d ℓ.coupon + τ.fanColumn ℓ z.1) z.2) ''
      Icc (0 : ℝ) 1 ×ˢ Icc 0 (τ.legTime ℓ)

namespace Follows

variable {D' : Diagram A' B'} {τ' : D'.TailSystem} {τ : D.TailSystem} {β : ∀ c, (τ c).Blend}
  {e : D'.graph = D.graph}

/-- A system of tails that follows another one has the same columns `fanColumn` of the legs. -/
theorem fanColumn (h : τ'.Follows τ β e) (ℓ : D.graph.Leg) (θ : ℝ) :
    τ'.fanColumn (ℓ.cast e.symm) θ = τ.fanColumn ℓ θ := by
  have h1 : (τ' (ℓ.cast e.symm).coupon).column = (τ ℓ.coupon).column := h.column ℓ.coupon
  unfold TailSystem.fanColumn
  rw [h.legColumn, h1]

/-- The fan of a coupon of the following system lies in the fan of the coupon of the followed
system with the legs attached at their positions in the new diagram. -/
theorem fan_subset (h : τ'.Follows τ β e) (c : Fin D.graph.coupons) :
    τ'.fan (Fin.cast (congrArg coupons e.symm) c) ⊆
      τ.fanFrom (fun ℓ => D'.legX (ℓ.cast e.symm)) 0 c := by
  intro q hq
  obtain ⟨ℓ', hq⟩ := mem_iUnion.1 hq
  obtain ⟨hℓ', z, hz, rfl⟩ := mem_iUnion.1 hq
  obtain ⟨ℓ, rfl⟩ : ∃ ℓ : D.graph.Leg, ℓ.cast e.symm = ℓ' := ⟨ℓ'.cast e, Leg.cast_cast e ℓ'⟩
  have hc : ℓ.coupon = c := Fin.cast_injective _ hℓ'
  rw [h.legTime] at hz
  refine mem_iUnion.2 ⟨ℓ, mem_iUnion.2 ⟨hc, z, hz, ?_⟩⟩
  show D.legCurveBetween ℓ (D'.legX (ℓ.cast e.symm)) (0 + τ.fanColumn ℓ z.1) z.2 =
    D'.legCurveAt (ℓ.cast e.symm) (τ'.fanColumn (ℓ.cast e.symm) z.1) z.2
  rw [zero_add]
  rw [h.fanColumn, ← legCurveBetween_legX, legCurveBetween_congr (D' := D') (D := D)
    (ℓ' := ℓ.cast e.symm) (ℓ := ℓ) rfl rfl (length_legs_cast e.symm ℓ.coupon false)]

end Follows

/-! ### Families of diagrams -/

section Family

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (τ : D.TailSystem)
  (β : ∀ c, (τ c).Blend) {γ : Fin D.graph.ribbons → P → ℝ → ℝ × ℝ × ℝ}
  {κ : Fin D.graph.coupons → P → ℝ × ℝ → ℝ × ℝ × ℝ} {p₀ : P}

/-- **The followed charts stay injective on the fans and the bands.** If the chart of every
tail is injective on its band and the fan of its coupon, then for the parameters near `p₀` and
the positions near those of the legs and the moves of the columns near `0`, the followed charts
are injective on their bands and the fans with these positions and moves. -/
theorem eventually_injOn_fanFrom (hκ : ∀ c q, ContDiffAt ℝ 1 (uncurry (κ c)) (p₀, q))
    (hκ₀ : ∀ c, κ c p₀ = D.plaque c)
    (hinj : ∀ c, InjOn (τ c).chart (τ.fan c ∪ (τ c).band)) :
    ∀ᶠ y : P × (D.graph.Leg → ℝ) × (Fin D.graph.coupons → ℝ) in
      𝓝 (p₀, D.legX, 0), ∀ c,
      InjOn ((τ c).followChart (β c) (κ c y.1)) (τ.fanFrom y.2.1 y.2.2 c ∪ (τ c).band) := by
  refine eventually_all.2 fun c => ?_
  have h0 : (τ c).followChart (β c) (κ c p₀) = (τ c).chart := by
    rw [hκ₀, Tail.followChart_plaque]
  have hunion : ∀ (x : D.graph.Leg → ℝ) (d : Fin D.graph.coupons → ℝ),
      (⋃ i : Option D.graph.Leg, (fun z : ℝ × ℝ => i.elim z fun ℓ =>
        D.legCurveBetween ℓ (x ℓ) (d ℓ.coupon + τ.fanColumn ℓ z.1) z.2) ''
        i.elim (τ c).band fun ℓ =>
          {z | ℓ.coupon = c ∧ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 (τ.legTime ℓ)}) =
      τ.fanFrom x d c ∪ (τ c).band := by
    intro x d
    ext q
    simp only [mem_iUnion, mem_union, fanFrom, mem_image]
    constructor
    · rintro ⟨_ | ℓ, z, hz, rfl⟩
      · exact Or.inr hz
      · exact Or.inl ⟨ℓ, hz.1, z, hz.2, rfl⟩
    · rintro (⟨ℓ, hc, z, hz, rfl⟩ | hq)
      · exact ⟨some ℓ, z, ⟨hc, hz⟩, rfl⟩
      · exact ⟨none, q, hq, rfl⟩
  have key := ImmersionOpen.eventually_injOn_iUnion_image (ι := Option D.graph.Leg)
    (K := fun p => (τ c).followChart (β c) (κ c p))
    (π := fun y : P × (D.graph.Leg → ℝ) × (Fin D.graph.coupons → ℝ) => y.1)
    (G := fun i y z => i.elim z fun ℓ =>
      D.legCurveBetween ℓ (y.2.1 ℓ) (y.2.2 ℓ.coupon + τ.fanColumn ℓ z.1) z.2)
    (S := fun i => i.elim (τ c).band fun ℓ =>
      {z | ℓ.coupon = c ∧ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 (τ.legTime ℓ)})
    (x₀ := (p₀, D.legX, 0)) ?_ continuousAt_fst ?_ ?_ ?_ ?_
  · filter_upwards [key] with y hy
    rw [← hunion y.2.1 y.2.2]
    exact hy
  · rintro (_ | ℓ)
    · exact (τ c).isCompact_band
    · show IsCompact {z : ℝ × ℝ | ℓ.coupon = c ∧ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 (τ.legTime ℓ)}
      by_cases hc : ℓ.coupon = c
      · have h : {z : ℝ × ℝ | ℓ.coupon = c ∧ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 (τ.legTime ℓ)} =
            Icc (0 : ℝ) 1 ×ˢ Icc 0 (τ.legTime ℓ) :=
          Set.ext fun z => and_iff_right hc
        rw [h]
        exact isCompact_Icc.prod isCompact_Icc
      · have h : {z : ℝ × ℝ | ℓ.coupon = c ∧ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 (τ.legTime ℓ)} = ∅ :=
          Set.eq_empty_of_forall_notMem fun z hz => hc hz.1
        rw [h]
        exact isCompact_empty
  · rintro (_ | ℓ) z _
    · exact continuousAt_snd
    · have hcol : Continuous fun θ : ℝ => τ.fanColumn ℓ θ := by
        unfold TailSystem.fanColumn
        fun_prop
      exact ((D.continuous_legCurveBetween ℓ).comp (by fun_prop :
        Continuous fun w : (P × (D.graph.Leg → ℝ) × (Fin D.graph.coupons → ℝ)) × (ℝ × ℝ) =>
          (w.1.2.1 ℓ, w.1.2.2 ℓ.coupon + τ.fanColumn ℓ w.2.1, w.2.2))).continuousAt
  · intro i z _
    exact (τ c).contDiffAt_followChart_family (β c) (hκ c _)
  · rintro (_ | ℓ) z hz
    · show Injective (fderiv ℝ ((τ c).followChart (β c) (κ c p₀)) z)
      rw [h0]
      exact (τ c).chart_immersion z (Or.inr hz)
    · show Injective (fderiv ℝ ((τ c).followChart (β c) (κ c p₀))
        (D.legCurveBetween ℓ (D.legX ℓ) (0 + τ.fanColumn ℓ z.1) z.2))
      rw [h0, zero_add]
      obtain ⟨hc, hz⟩ := hz
      subst hc
      have hmem : D.legCurveBetween ℓ (D.legX ℓ) (τ.fanColumn ℓ z.1) z.2 ∈ τ.fan ℓ.coupon :=
        mem_iUnion.2 ⟨ℓ, mem_iUnion.2 ⟨rfl, z, hz, rfl⟩⟩
      exact (τ ℓ.coupon).chart_immersion _ ((τ.fan_subset ℓ.coupon hmem).imp (fun h => h.1) id)
  · show InjOn ((τ c).followChart (β c) (κ c p₀)) _
    rw [h0]
    have h := hunion D.legX 0
    rw [h]
    have hfan : τ.fanFrom D.legX 0 c = τ.fan c := by
      unfold fanFrom TailSystem.fan
      simp only [Pi.zero_apply, zero_add, legCurveBetween_legX]
    rw [hfan]
    exact hinj c

/-- **The bands of the followed charts stay off the fans of the other coupons.** -/
theorem eventually_disjoint_fanFrom (hκ : ∀ c q, ContDiffAt ℝ 1 (uncurry (κ c)) (p₀, q))
    (hκ₀ : ∀ c, κ c p₀ = D.plaque c)
    (hdis : ∀ c c', c ≠ c' →
      Disjoint ((τ c).chart '' (τ c).band) ((τ c').chart '' τ.fan c')) :
    ∀ᶠ y : P × (D.graph.Leg → ℝ) × (Fin D.graph.coupons → ℝ) in
      𝓝 (p₀, D.legX, 0), ∀ c c', c ≠ c' →
      Disjoint ((τ c).followChart (β c) (κ c y.1) '' (τ c).band)
        ((τ c').followChart (β c') (κ c' y.1) '' τ.fanFrom y.2.1 y.2.2 c') := by
  refine eventually_all.2 fun c => eventually_all.2 fun c' => ?_
  by_cases hcc : c = c'
  · exact Eventually.of_forall fun y h => absurd hcc h
  have h0 : ∀ c, (τ c).followChart (β c) (κ c p₀) = (τ c).chart := fun c => by
    rw [hκ₀, Tail.followChart_plaque]
  have key : ∀ ℓ : D.graph.Leg, ∀ᶠ y : P × (D.graph.Leg → ℝ) × (Fin D.graph.coupons → ℝ) in
      𝓝 (p₀, D.legX, 0),
      ℓ.coupon = c' → Disjoint ((τ c).followChart (β c) (κ c y.1) '' (τ c).band)
        ((fun z : ℝ × ℝ => (τ c').followChart (β c') (κ c' y.1)
          (D.legCurveBetween ℓ (y.2.1 ℓ) (y.2.2 ℓ.coupon + τ.fanColumn ℓ z.1) z.2)) ''
          Icc (0 : ℝ) 1 ×ˢ Icc 0 (τ.legTime ℓ)) := by
    intro ℓ
    by_cases hℓ : ℓ.coupon = c'
    swap
    · exact Eventually.of_forall fun y h => absurd h hℓ
    have hcol : Continuous fun θ : ℝ => τ.fanColumn ℓ θ := by
      unfold TailSystem.fanColumn
      fun_prop
    refine (ImmersionOpen.eventually_disjoint_image_image
      (K := fun y : P × (D.graph.Leg → ℝ) × (Fin D.graph.coupons → ℝ) =>
        (τ c).followChart (β c) (κ c y.1))
      (L := fun (y : P × (D.graph.Leg → ℝ) × (Fin D.graph.coupons → ℝ)) (z : ℝ × ℝ) =>
        (τ c').followChart (β c') (κ c' y.1)
          (D.legCurveBetween ℓ (y.2.1 ℓ) (y.2.2 ℓ.coupon + τ.fanColumn ℓ z.1) z.2))
      (τ c).isCompact_band (isCompact_Icc.prod isCompact_Icc) ?_ ?_ ?_).mono fun y hy _ => hy
    · intro q _
      exact ContinuousAt.comp (g := uncurry fun p => (τ c).followChart (β c) (κ c p))
        (f := fun w : (P × (D.graph.Leg → ℝ) × (Fin D.graph.coupons → ℝ)) × (ℝ × ℝ) =>
          (w.1.1, w.2))
        (x := ((p₀, D.legX, 0), q))
        ((τ c).contDiffAt_followChart_family (β c) (hκ c q)).continuousAt (by fun_prop)
    · intro z _
      exact ContinuousAt.comp (g := uncurry fun p => (τ c').followChart (β c') (κ c' p))
        (f := fun w : (P × (D.graph.Leg → ℝ) × (Fin D.graph.coupons → ℝ)) × (ℝ × ℝ) =>
          (w.1.1, D.legCurveBetween ℓ (w.1.2.1 ℓ) (w.1.2.2 ℓ.coupon + τ.fanColumn ℓ w.2.1) w.2.2))
        (x := ((p₀, D.legX, 0), z))
        ((τ c').contDiffAt_followChart_family (β c') (hκ c' _)).continuousAt
        (continuousAt_fst.fst.prodMk ((D.continuous_legCurveBetween ℓ).comp (by fun_prop :
          Continuous fun w : (P × (D.graph.Leg → ℝ) × (Fin D.graph.coupons → ℝ)) × (ℝ × ℝ) =>
            (w.1.2.1 ℓ, w.1.2.2 ℓ.coupon + τ.fanColumn ℓ w.2.1, w.2.2))).continuousAt)
    · show Disjoint ((τ c).followChart (β c) (κ c p₀) '' (τ c).band)
        ((fun z : ℝ × ℝ => (τ c').followChart (β c') (κ c' p₀)
          (D.legCurveBetween ℓ (D.legX ℓ) (0 + τ.fanColumn ℓ z.1) z.2)) ''
          Icc (0 : ℝ) 1 ×ˢ Icc 0 (τ.legTime ℓ))
      rw [h0 c, h0 c']
      refine (hdis c c' hcc).mono_right ?_
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨_, mem_iUnion.2 ⟨ℓ, mem_iUnion.2 ⟨hℓ, z, hz, rfl⟩⟩, ?_⟩
      simp only [zero_add, legCurveBetween_legX]
  filter_upwards [eventually_all.2 key] with y hy _
  simp only [fanFrom, image_iUnion, disjoint_iUnion_right, image_image]
  exact hy

/-- **Systems that are clear for all narrower bands are followed by such systems.** Let `τ` be
a tail system of a diagram `D` that is clear for all narrower bands, with a blend for every
tail, and let `γ r p` and `κ c p` be families of curves and of squares, the curves continuous
and the squares continuously differentiable in the parameter and the point, that are the
ribbons and the squares of `D` at the parameter `p₀`. Then for all parameters `p` near `p₀`
every tail system that follows `τ` in a diagram with the graph of `D`, the ribbons `γ r p` and
the squares `κ c p` is clear for all narrower bands. -/
theorem eventually_isFanClear_of_follows
    (hγ : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ContinuousAt (uncurry (γ r)) (p₀, s))
    (hκ : ∀ c q, ContDiffAt ℝ 1 (uncurry (κ c)) (p₀, q))
    (hγ₀ : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, γ r p₀ s = D.strand r s) (hκ₀ : ∀ c, κ c p₀ = D.plaque c)
    (hτ : τ.IsFanClear) :
    ∀ᶠ p in 𝓝 p₀, ∀ {A' B' : Boundary C} (D' : Diagram A' B') (e : D'.graph = D.graph),
      (∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
        D'.strand (Fin.cast (congrArg ribbons e.symm) r) s = γ r p s) →
      (∀ c, D'.plaque (Fin.cast (congrArg coupons e.symm) c) = κ c p) →
      ∀ τ' : D'.TailSystem, τ'.Follows τ β e → τ'.IsFanClear := by
  have h1 := τ.eventually_strand_notMem_followChart β hγ hκ hγ₀ hκ₀ hτ.strand_notMem
  have h2 := (τ.eventually_injOn_fanFrom β hκ hκ₀ hτ.injOn).and
    (τ.eventually_disjoint_fanFrom β hκ hκ₀ hτ.disjoint)
  rw [nhds_prod_eq] at h2
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 h2
  have hpb₀ : {x : D.graph.Leg → ℝ | pb (x, 0)} ∈ 𝓝 D.legX :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (t := {z : (D.graph.Leg → ℝ) × (Fin D.graph.coupons → ℝ) | pb z}) hpb
  have h3 := eventually_forall_mem_of_legX hγ (fun c q => (hκ c q).continuousAt) hγ₀ hκ₀ hpb₀
  filter_upwards [h1, hpa, h3] with p hp1 hp2 hp3 A' B' D' e hs hpl τ' hf
  obtain ⟨hinj, hdis⟩ := hab hp2 (hp3 _ (legX_cast_spec e hs hpl))
  have hc : ∀ c' : Fin D'.graph.coupons, ∃ c, Fin.cast (congrArg coupons e.symm) c = c' :=
    fun c' => ⟨Fin.cast (congrArg coupons e) c', rfl⟩
  have hr : ∀ r' : Fin D'.graph.ribbons, ∃ r, Fin.cast (congrArg ribbons e.symm) r = r' :=
    fun r' => ⟨Fin.cast (congrArg ribbons e) r', rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro c' r' s hs'
    obtain ⟨c, rfl⟩ := hc c'
    obtain ⟨r, rfl⟩ := hr r'
    rw [hs r s hs', hf.chart, hf.band, hpl]
    exact hp1 c r s hs'
  · intro c₁' c₂' hne
    obtain ⟨c₁, rfl⟩ := hc c₁'
    obtain ⟨c₂, rfl⟩ := hc c₂'
    have hne' : c₁ ≠ c₂ := fun h => hne (congrArg _ h)
    rw [hf.chart, hf.band, hf.chart, hpl, hpl]
    exact (hdis c₁ c₂ hne').mono_right (image_mono (hf.fan_subset c₂))
  · intro c'
    obtain ⟨c, rfl⟩ := hc c'
    rw [hf.chart, hf.band, hpl]
    exact (hinj c).mono (union_subset_union_left _ (hf.fan_subset c))

/-- **Descending tail systems that are clear for all narrower bands follow a family of
diagrams.** Let `τ` be a tail system with descending tails of a diagram `D` that is clear for
all narrower bands, with a blend for every tail, and let `γ r p` and `κ c p` be families of
curves and of squares, the curves continuous and the squares continuously differentiable in the
parameter and the point, that are the ribbons and the squares of `D` at the parameter `p₀`.
Then for all parameters `p` near `p₀`, every diagram with the graph of `D`, the ribbons `γ r p`
and the squares `κ c p` has a tail system with descending tails that follows `τ` and is clear
for all narrower bands. -/
theorem eventually_exists_follows_isFanClear
    (hγ : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ContinuousAt (uncurry (γ r)) (p₀, s))
    (hκ : ∀ c q, ContDiffAt ℝ 1 (uncurry (κ c)) (p₀, q))
    (hγ₀ : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, γ r p₀ s = D.strand r s) (hκ₀ : ∀ c, κ c p₀ = D.plaque c)
    (hτ : τ.IsFanClear) (hm : ∀ c, (τ c).IsMonotone) :
    ∀ᶠ p in 𝓝 p₀, ∀ {A' B' : Boundary C} (D' : Diagram A' B') (e : D'.graph = D.graph),
      (∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
        D'.strand (Fin.cast (congrArg ribbons e.symm) r) s = γ r p s) →
      (∀ c, D'.plaque (Fin.cast (congrArg coupons e.symm) c) = κ c p) →
      ∃ τ' : D'.TailSystem, τ'.Follows τ β e ∧ τ'.IsFanClear ∧ ∀ c', (τ' c').IsMonotone := by
  filter_upwards [τ.eventually_exists_follows β hγ hκ hγ₀ hκ₀,
    τ.eventually_isFanClear_of_follows β hγ hκ hγ₀ hκ₀ hτ,
    τ.eventually_isMonotone_of_follows β hκ hκ₀ hm] with p h1 h2 h3 A' B' D' e hs hpl
  obtain ⟨τ', hf⟩ := h1 D' e hs hpl
  exact ⟨τ', hf, h2 D' e hs hpl τ' hf, h3 D' e hpl τ' hf⟩

end Family

end TailSystem

end Diagram

end RibbonGraphB

end
