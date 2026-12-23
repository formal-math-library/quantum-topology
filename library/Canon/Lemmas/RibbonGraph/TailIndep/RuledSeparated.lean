/-
The static set of a ruled tail: compactness, the converse of the criterion of separation, and
families of cores and rows.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.RuledRows

/-!
# The static set of a ruled tail of a system of tails

Let the tail of the coupon `c` of a separated system of tails be ruled below a height, and let
its core and rows be replaced there, between the heights `m` and `z₁` of the band. The ribbons
of the diagram, the continuations of the legs of the other coupons and the parts of the
continuations of the legs of `c` from the height `z₁` are not changed: they form the static set
`RibbonGraphB.Diagram.TailSystem.staticSet`, and the new system is separated as soon as the new
lower parts of the continuations of the legs of `c` miss it
(`RibbonGraphB.Diagram.TailSystem.IsSeparated.update_rule`).

Here the static set is shown to be compact and unchanged by the replacement, and the old lower
parts of the continuations are shown to miss it.
For a family of cores and rows that depends continuously on a parameter, the parameters at
which the lower parts over a compact set of heights miss the static set form an open set.

## Main results

* `RibbonGraphB.Diagram.TailSystem.isCompact_staticSet`: the static set is compact.
* `RibbonGraphB.Diagram.TailSystem.IsSeparated.notMem_staticSet`: the lower parts of the
  continuations of a ruled tail of a separated system miss the static set.
* `RibbonGraphB.Diagram.TailSystem.isSeparated_update_rule_iff`: the criterion of separation
  with its converse.
* `RibbonGraphB.Diagram.TailSystem.isOpen_setOf_forall_notMem_staticSet`: the parameters of a
  family at which the lower parts miss the static set form an open set.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace TailSystem

variable (τ : D.TailSystem)

/-! ### The lower parts of the continuations -/

/-- The plane curves of the continuations of the legs of a coupon form a compact set. -/
theorem isCompact_core (c : Fin D.graph.coupons) : IsCompact (τ.core c) :=
  isCompact_iUnion fun ℓ => isCompact_iUnion fun _ =>
    isCompact_Icc.image (τ.contDiff_legCurve ℓ).continuous

/-! ### The static set -/

/-- The static set is compact. -/
theorem isCompact_staticSet (c : Fin D.graph.coupons) (z₁ : ℝ) :
    IsCompact (τ.staticSet c z₁) := by
  refine ((isCompact_iUnion fun r => isCompact_Icc.image (D.strand_contDiff r).continuous).union
    (isCompact_iUnion fun c' => isCompact_iUnion fun _ =>
      (τ.isCompact_core c').image (τ c').chart_contDiff.continuous)).union
    (IsCompact.image ?_ (τ c).chart_contDiff.continuous)
  exact (τ.isCompact_core c).inter_right
    (isClosed_le continuous_const (continuous_snd.add continuous_const))

variable {τ} {c : Fin D.graph.coupons} {t₁ : ℝ} {K w K' w' : ℝ → ℝ × ℝ}

/-- In the ruled part of the band, the chart of a ruled tail on the column of a leg of its
coupon is the graph over the heights of the core displaced along the rows by the offset of the
column from the middle column. -/
theorem _root_.RibbonGraphB.Diagram.Tail.IsRuled.chart_legColumn (h : (τ c).IsRuled t₁ K w)
    (ℓ : D.graph.Leg) {z : ℝ} (hz : z ≤ t₁ + (τ c).depth) :
    (τ c).chart (τ.legColumn ℓ, z - (τ c).depth) =
      atHeight (K z + (τ.legColumn ℓ - (τ c).column) • w z) z := by
  rw [h.chart_eq _ (by simp only; linarith)]
  simp only [ruledChart, sub_add_cancel]

/-- The lower parts of the continuations of the legs of a ruled tail of a separated system of
tails miss the static set. -/
theorem IsSeparated.notMem_staticSet (hτ : τ.IsSeparated) (h : (τ c).IsRuled t₁ K w)
    {z₁ z : ℝ} (hz₁ : z₁ ≤ t₁ + (τ c).depth) (h0 : 0 ≤ z) (hz : z < z₁) {ℓ : D.graph.Leg}
    (hℓ : ℓ.coupon = c) :
    atHeight (K z + (τ.legColumn ℓ - (τ c).column) • w z) z ∉ τ.staticSet c z₁ := by
  rw [← h.chart_legColumn ℓ (by linarith)]
  have hd0 := h.lt_zero
  have hq : (τ.legColumn ℓ, z - (τ c).depth) ∈ τ.core c := by
    subst hℓ
    exact τ.legColumn_mem_core ℓ h0 (by linarith)
  exact hτ.chart_notMem_staticSet hq (by simp only; linarith) (by simp only; linarith)

/-! ### The static set of the replaced system -/

section Rule

variable (h : (τ c).IsRuled t₁ K w) (hK' : ContDiff ℝ ∞ K') (hw' : ContDiff ℝ ∞ w') {z₁ m : ℝ}
  (hz₁ : z₁ < t₁ + (τ c).depth) (htop : ∀ z, z₁ ≤ z → K' z = K z ∧ w' z = w z) (hm : 0 < m)
  (hfoot : ∀ z, z < m → K' z = K z ∧ w' z = w z) (hrow : ∀ z ∈ Icc 0 z₁, w' z ≠ 0)
  (hsq : ∀ z ∈ Ioc 0 z₁, ∀ ξ ∈ Icc (-(τ c).halfWidth) (τ c).halfWidth,
    K' z + ξ • w' z ∈ openSquare)

/-- **The criterion of separation, with its converse.** The system of tails obtained from a
separated system by replacing the core and the rows of a ruled tail between the heights `m` and
`z₁` is separated if and only if at these heights the new lower parts of the continuations of
the legs of the coupon miss the static set. -/
theorem isSeparated_update_rule_iff (hτ : τ.IsSeparated) :
    TailSystem.IsSeparated
        (Function.update τ c ((τ c).rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq)) ↔
      ∀ ℓ : D.graph.Leg, ℓ.coupon = c → ∀ z ∈ Ico m z₁,
        atHeight (K' z + (τ.legColumn ℓ - (τ c).column) • w' z) z ∉ τ.staticSet c z₁ :=
  ⟨fun hsep _ hℓ _ hz => notMem_staticSet_of_isSeparated_update_rule h hK' hw' hz₁ htop hm hfoot
      hrow hsq hsep hℓ ⟨hm.le.trans hz.1, hz.2⟩,
    hτ.update_rule h hK' hw' hz₁ htop hm hfoot hrow hsq⟩

end Rule

/-! ### Families of cores and rows -/

/-- **Missing the static set is an open condition.** For cores and rows that depend
continuously on a parameter, if at one parameter the graphs over a compact set of heights of
the core displaced along the rows by the offsets of the columns of the legs of the coupon miss
the static set, they miss it at all nearby parameters. -/
theorem eventually_forall_notMem_staticSet {X : Type*} [TopologicalSpace X]
    {K' w' : X × ℝ → ℝ × ℝ} (hK' : Continuous K') (hw' : Continuous w') {Z : Set ℝ}
    (hZ : IsCompact Z) {z₁ : ℝ} {x₀ : X}
    (h : ∀ ℓ : D.graph.Leg, ℓ.coupon = c → ∀ z ∈ Z,
      atHeight (K' (x₀, z) + (τ.legColumn ℓ - (τ c).column) • w' (x₀, z)) z ∉ τ.staticSet c z₁) :
    ∀ᶠ x in 𝓝 x₀, ∀ ℓ : D.graph.Leg, ℓ.coupon = c → ∀ z ∈ Z,
      atHeight (K' (x, z) + (τ.legColumn ℓ - (τ c).column) • w' (x, z)) z ∉ τ.staticSet c z₁ := by
  rw [Filter.eventually_all]
  intro ℓ
  by_cases hℓ : ℓ.coupon = c
  · have hv : Continuous fun p : X × ℝ => K' p + (τ.legColumn ℓ - (τ c).column) • w' p := by
      fun_prop
    have hc : Continuous fun p : X × ℝ =>
        atHeight (K' p + (τ.legColumn ℓ - (τ c).column) • w' p) p.2 :=
      hv.fst.prodMk (hv.snd.prodMk continuous_snd)
    have ho : IsOpen ((fun p : X × ℝ =>
        atHeight (K' p + (τ.legColumn ℓ - (τ c).column) • w' p) p.2) ⁻¹' (τ.staticSet c z₁)ᶜ) :=
      (τ.isCompact_staticSet c z₁).isClosed.isOpen_compl.preimage hc
    have key := hZ.eventually_forall_of_forall_eventually (x₀ := x₀)
      (P := fun x z => atHeight (K' (x, z) + (τ.legColumn ℓ - (τ c).column) • w' (x, z)) z ∉
        τ.staticSet c z₁) fun z hz => ho.mem_nhds (h ℓ hℓ z hz)
    filter_upwards [key] with x hx _ using hx
  · exact Filter.Eventually.of_forall fun _ hℓ' => absurd hℓ' hℓ

/-- The parameters of a continuous family of cores and rows at which the graphs over a compact
set of heights of the core displaced along the rows by the offsets of the columns of the legs
of the coupon miss the static set form an open set. -/
theorem isOpen_setOf_forall_notMem_staticSet {X : Type*} [TopologicalSpace X]
    {K' w' : X × ℝ → ℝ × ℝ} (hK' : Continuous K') (hw' : Continuous w') {Z : Set ℝ}
    (hZ : IsCompact Z) (z₁ : ℝ) :
    IsOpen {x : X | ∀ ℓ : D.graph.Leg, ℓ.coupon = c → ∀ z ∈ Z,
      atHeight (K' (x, z) + (τ.legColumn ℓ - (τ c).column) • w' (x, z)) z ∉ τ.staticSet c z₁} :=
  isOpen_iff_eventually.2 fun _ hx => eventually_forall_notMem_staticSet hK' hw' hZ hx

end TailSystem

end Diagram

end RibbonGraphB

end
