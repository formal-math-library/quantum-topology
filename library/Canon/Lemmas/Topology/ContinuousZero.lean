/-
The zero of a continuous family of strictly monotone functions depends continuously on the
parameter.
-/
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Compact

/-!
# Continuous dependence of a zero on a parameter

* `Continuous.of_isClosed_graph`: a map into a compact space whose graph is closed is continuous.
* `exists_continuous_zero_of_strictMonoOn_window`: let `F x` be a family of real functions, jointly
  continuous in the parameter `x` and the variable, and let `F x` be strictly increasing on a
  window `[a x, b x]` that depends continuously on `x` and stays in a bounded interval, with
  `F x (a x) ≤ 0 ≤ F x (b x)`.  Then the zero of `F x` in its window is a continuous function
  of `x`.
* `exists_pos_forall_le_of_isCompact`: a continuous positive function on a compact set is
  bounded below by a positive constant.
* `exists_mem_nhds_forall_lt_zero`: a continuous function on a product with a compact space
  which is negative on the slice over a point is negative on the slices over a neighbourhood of
  the point.
-/

open Set Filter Topology

/-- **Closed graph theorem for compact targets.**  A map into a compact space whose graph is
closed is continuous. -/
theorem Continuous.of_isClosed_graph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] {f : X → Y} (h : IsClosed {p : X × Y | p.2 = f p.1}) : Continuous f := by
  rw [continuous_iff_isClosed]
  intro C hC
  have himg : f ⁻¹' C = Prod.fst '' ({p : X × Y | p.2 = f p.1} ∩ Prod.snd ⁻¹' C) := by
    ext x
    constructor
    · intro hx
      exact ⟨(x, f x), ⟨rfl, hx⟩, rfl⟩
    · rintro ⟨⟨x', y⟩, ⟨hy, hyC⟩, rfl⟩
      have hy' : y = f x' := hy
      have hyC' : y ∈ C := hyC
      change f x' ∈ C
      rw [← hy']
      exact hyC'
  rw [himg]
  exact isClosedMap_fst_of_compactSpace _ (h.inter (hC.preimage continuous_snd))

/-- **The zero of a family of strictly increasing functions is continuous in the parameter.**
Let `F x` be real functions, jointly continuous in the parameter `x` and the variable.  Let
`F x` be strictly increasing on the window `[a x, b x]`, whose ends are continuous in `x` and lie
in a fixed interval `[A, B]`, and let `F x (a x) ≤ 0 ≤ F x (b x)`.  Then there is a continuous
function `τ` such that `τ x` is the zero of `F x` in its window. -/
theorem exists_continuous_zero_of_strictMonoOn_window {X : Type*} [TopologicalSpace X]
    {F : X → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) {a b : X → ℝ} (ha : Continuous a)
    (hb : Continuous b) {A B : ℝ} (hA : ∀ x, A ≤ a x) (hB : ∀ x, b x ≤ B)
    (hab : ∀ x, a x ≤ b x) (hmono : ∀ x, StrictMonoOn (F x) (Icc (a x) (b x)))
    (h0 : ∀ x, F x (a x) ≤ 0) (h1 : ∀ x, 0 ≤ F x (b x)) :
    ∃ τ : X → ℝ, Continuous τ ∧ ∀ x, τ x ∈ Icc (a x) (b x) ∧ F x (τ x) = 0 := by
  have hFx : ∀ x, Continuous (F x) := fun x =>
    hF.comp (Continuous.prodMk continuous_const continuous_id)
  have hex : ∀ x, ∃ y ∈ Icc (a x) (b x), F x y = 0 := fun x =>
    intermediate_value_Icc (hab x) (hFx x).continuousOn ⟨h0 x, h1 x⟩
  choose τ hτ hτ0 using hex
  have hAB : ∀ x, τ x ∈ Icc A B := fun x =>
    ⟨(hA x).trans (hτ x).1, (hτ x).2.trans (hB x)⟩
  let g : X → Icc A B := fun x => ⟨τ x, hAB x⟩
  have hgraph : {p : X × Icc A B | p.2 = g p.1} =
      {p : X × Icc A B | a p.1 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ b p.1 ∧ F p.1 (p.2 : ℝ) = 0} := by
    ext ⟨x, y⟩
    constructor
    · intro hy
      have hy' : y = g x := hy
      rw [hy']
      exact ⟨(hτ x).1, (hτ x).2, hτ0 x⟩
    · rintro ⟨h1, h2, h3⟩
      have h4 : (y : ℝ) = τ x :=
        (hmono x).injOn ⟨h1, h2⟩ (hτ x) (h3.trans (hτ0 x).symm)
      exact Subtype.ext h4
  have hclosed : IsClosed {p : X × Icc A B | p.2 = g p.1} := by
    rw [hgraph]
    have hval : Continuous fun p : X × Icc A B => (p.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    have hFc : Continuous fun p : X × Icc A B => F p.1 (p.2 : ℝ) :=
      hF.comp (continuous_fst.prodMk hval)
    exact (isClosed_le (ha.comp continuous_fst) hval).inter
      ((isClosed_le hval (hb.comp continuous_fst)).inter (isClosed_eq hFc continuous_const))
  have hg : Continuous g := Continuous.of_isClosed_graph hclosed
  exact ⟨τ, continuous_subtype_val.comp hg, fun x => ⟨hτ x, hτ0 x⟩⟩

/-- A continuous positive function on a compact set is bounded below by a positive constant. -/
theorem exists_pos_forall_le_of_isCompact {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsCompact s) {f : X → ℝ} (hf : ContinuousOn f s) (hpos : ∀ x ∈ s, 0 < f x) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ s, m ≤ f x := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun x hx => absurd hx (notMem_empty x)⟩
  · obtain ⟨x₀, hx₀, hmin⟩ := hs.exists_isMinOn hne hf
    exact ⟨f x₀, hpos x₀ hx₀, fun x hx => hmin hx⟩

/-- **A negative slice has negative neighbours.**  Let `G` be a continuous real function on the
product of a space `S` with a compact space `Y`.  If `G` is negative on the slice over the point
`s₀`, then it is negative on the slices over all points of a neighbourhood of `s₀`. -/
theorem exists_mem_nhds_forall_lt_zero {S Y : Type*} [TopologicalSpace S] [TopologicalSpace Y]
    [CompactSpace Y] {G : S × Y → ℝ} (hG : Continuous G) {s₀ : S} (h : ∀ y, G (s₀, y) < 0) :
    ∃ u ∈ 𝓝 s₀, ∀ s ∈ u, ∀ y, G (s, y) < 0 := by
  have hopen : IsOpen {p : S × Y | G p < 0} := isOpen_lt hG continuous_const
  have hsub : ({s₀} : Set S) ×ˢ (univ : Set Y) ⊆ {p : S × Y | G p < 0} := by
    rintro ⟨s, y⟩ ⟨hs, -⟩
    have hs' : s = s₀ := hs
    change G (s, y) < 0
    rw [hs']
    exact h y
  obtain ⟨u, v, hu, -, hsu, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hopen hsub
  exact ⟨u, hu.mem_nhds (hsu rfl), fun s hs y => huv (mk_mem_prod hs (hv (mem_univ y)))⟩
