/-
Straight homotopies into the orbit space of a cone.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.DevelopedWeights
import Mathlib.Topology.Homotopy.Basic

/-!
# Straight homotopies

Two maps into a space of orbits with lifts that move alike under the deck transformations of a
covering of their source are homotopic, if the space above has segments that move with the group.
The vectors of time one of a cone of labels have such segments: scale two vectors so that the
least of the functions is one at both, join them linearly, and bring the sum to time one.  So maps
into the complex of orbits with equivariant lifts to the cone are homotopic off the cusps.

## Main results

* `LowDimensionalTopology.Tower.homotopic_of_lifts`
* `LowDimensionalTopology.Tower.IsLabelSpace.exists_equivariant_segments`
* `LowDimensionalTopology.Tower.IsDeveloped.homotopic_of_lifts`
-/

open Set Filter
open scoped Topology unitInterval

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **Maps with lifts that move alike are homotopic.** -/
theorem homotopic_of_lifts {G E Z W W' : Type*} [TopologicalSpace E] [TopologicalSpace Z]
    [TopologicalSpace W] [TopologicalSpace W'] {act : G → E → E} (p : C(E, Z))
    (hp : ∀ g e, p (act g e) = p e) {q : W' → W} (hq : IsOpenQuotientMap q) {f₀ f₁ : C(W, Z)}
    (l₀ l₁ : C(W', E)) (h₀ : ∀ a, p (l₀ a) = f₀ (q a)) (h₁ : ∀ a, p (l₁ a) = f₁ (q a))
    (hdeck : ∀ a b, q a = q b → ∃ g, l₀ b = act g (l₀ a) ∧ l₁ b = act g (l₁ a))
    (seg : C(I × E × E, E)) (hseg0 : ∀ x y, seg (0, x, y) = x)
    (hseg1 : ∀ x y, seg (1, x, y) = y)
    (hsegg : ∀ g t x y, seg (t, act g x, act g y) = act g (seg (t, x, y))) :
    f₀.Homotopic f₁ := by
  have hs : ∀ y : I × W, ∃ a, (y.1, q a) = y := fun y => by
    obtain ⟨a, ha⟩ := hq.surjective y.2
    exact ⟨a, Prod.ext rfl ha⟩
  choose s hs using hs
  let φ : I × W' → Z := fun x => p (seg (x.1, l₀ x.2, l₁ x.2))
  have hQ : IsOpenQuotientMap (Prod.map id q : I × W' → I × W) := IsOpenQuotientMap.id.prodMap hq
  have hwell : ∀ x : I × W', p (seg (x.1, l₀ (s (x.1, q x.2)), l₁ (s (x.1, q x.2)))) = φ x :=
    fun x => by
    obtain ⟨g, hg0, hg1⟩ := hdeck x.2 (s (x.1, q x.2)) (congrArg Prod.snd (hs (x.1, q x.2))).symm
    rw [hg0, hg1, hsegg, hp]
  let H : I × W → Z := fun y => p (seg (y.1, l₀ (s y), l₁ (s y)))
  have hH : Continuous H := by
    refine hQ.isQuotientMap.continuous_iff.2 ?_
    have : H ∘ Prod.map id q = φ := funext hwell
    rw [this]
    exact p.continuous.comp (seg.continuous.comp (continuous_fst.prodMk
      ((l₀.continuous.comp continuous_snd).prodMk (l₁.continuous.comp continuous_snd))))
  refine ⟨⟨⟨H, hH⟩, fun w => ?_, fun w => ?_⟩⟩
  · show p (seg (0, l₀ (s (0, w)), l₁ (s (0, w)))) = f₀ w
    rw [hseg0, h₀]
    exact congrArg f₀ (congrArg Prod.snd (hs (0, w)))
  · show p (seg (1, l₀ (s (1, w)), l₁ (s (1, w)))) = f₁ w
    rw [hseg1, h₁]
    exact congrArg f₁ (congrArg Prod.snd (hs (1, w)))

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {ρ : G →* (V ≃L[ℝ] V)} {B : G → V →L[ℝ] ℝ} {τ : V →L[ℝ] ℝ} {future C : Set V}
  {q : Set G → V}

/-- The vectors of time one of the cone. -/
def coneSlice (τ : V →L[ℝ] ℝ) (future : Set V) : Set V := {v | v ∈ future ∧ τ v = 1}

/-- The least value of the functions at a vector. -/
def leastValue (B : G → V →L[ℝ] ℝ) (v : V) : ℝ := ⨅ g, B g v

namespace IsLabelSpace

variable (hS : IsLabelSpace ρ B τ future)
include hS

omit hS in
/-- The least value is taken on the labels. -/
theorem leastValue_eq {v : V} {g : G} (hg : g ∈ labels B v) : leastValue B v = B g v :=
  le_antisymm (ciInf_le ⟨B g v, by rintro _ ⟨d, rfl⟩; exact hg d⟩ g) (le_ciInf hg)

/-- The least value is positive on the cone. -/
theorem leastValue_pos {v : V} (hv : v ∈ future) (h0 : v ≠ 0) : 0 < leastValue B v := by
  obtain ⟨g, hg⟩ := (hS.finite_labels hv).2
  rw [leastValue_eq hg]
  exact hS.apply_pos g v (subset_closure hv) h0

/-- The least value is continuous on the cone. -/
theorem continuousOn_leastValue : ContinuousOn (leastValue B) future := by
  intro v hv
  have hev : ∀ᶠ u in 𝓝[future] v, labels B u ⊆ labels B v ∧ u ∈ future :=
    ((hS.eventually_labels_subset hv).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  rw [ContinuousWithinAt, tendsto_iff_forall_eventually_mem]
  intro U hU
  have hfin := (hS.finite_labels hv).1
  have : ∀ᶠ u in 𝓝[future] v, ∀ g ∈ labels B v, B g u ∈ U := by
    refine (eventually_all_finite hfin).2 fun g hg => ?_
    rw [leastValue_eq hg] at hU
    exact mem_nhdsWithin_of_mem_nhds ((B g).continuous.continuousAt.preimage_mem_nhds hU)
  filter_upwards [hev, this] with u hu hmem
  obtain ⟨g, hg⟩ := (hS.finite_labels hu.2).2
  rw [leastValue_eq hg]
  exact hmem g (hu.1 hg)

/-- The action on the vectors of time one of the cone. -/
theorem actOnSlice_mem {v : V} (hv : v ∈ future) (h0 : v ≠ 0) (g : G) :
    actOnSlice ρ τ g v ∈ future ∧ τ (actOnSlice ρ τ g v) = 1 := by
  have hpos : 0 < τ (ρ g v) := hS.time_pos _ (subset_closure (hS.map_future g v hv))
    fun h => h0 ((ρ g).map_eq_zero_iff.1 h)
  exact ⟨hS.smul_mem _ (hS.map_future g v hv) _ (inv_pos.2 hpos),
    by simp [actOnSlice, hpos.ne']⟩

/-- The action of an element on the vectors of time one of the cone. -/
def sliceAct (g : G) (x : coneSlice τ future) : coneSlice τ future :=
  ⟨actOnSlice ρ τ g x.1, hS.actOnSlice_mem x.2.1 (fun h => by simpa [h] using x.2.2) g⟩

/-- **Segments that move with the group.** -/
theorem exists_equivariant_segments :
    ∃ seg : C(I × coneSlice τ future × coneSlice τ future,
        coneSlice τ future),
      (∀ x y, seg (0, x, y) = x) ∧ (∀ x y, seg (1, x, y) = y) ∧
      ∀ g t x y, seg (t, hS.sliceAct g x, hS.sliceAct g y) = hS.sliceAct g (seg (t, x, y)) := by
  let m : coneSlice τ future → ℝ := fun x => leastValue B x.1
  have hne : ∀ x : coneSlice τ future, x.1 ≠ 0 := fun x h => by simpa [h] using x.2.2
  have hm : ∀ x, 0 < m x := fun x => hS.leastValue_pos x.2.1 (hne x)
  let u : I → coneSlice τ future → coneSlice τ future → V := fun t x y =>
    ((1 - t : ℝ) / m x) • x.1 + ((t : ℝ) / m y) • y.1
  have hu : ∀ t x y, u t x y ∈ future ∧ u t x y ≠ 0 ∧ 0 < τ (u t x y) := by
    intro t x y
    have hpos : 0 < τ (u t x y) := by
      have h1 : 0 ≤ (1 - t : ℝ) / m x := div_nonneg (sub_nonneg.2 t.2.2) (hm x).le
      have h2 : 0 ≤ (t : ℝ) / m y := div_nonneg t.2.1 (hm y).le
      simp only [u, map_add, map_smul, smul_eq_mul, x.2.2, y.2.2, mul_one]
      rcases t.2.1.eq_or_lt with ht | ht
      · rw [← ht]; simp [hm x]
      · have : 0 < (t : ℝ) / m y := div_pos ht (hm y)
        linarith
    refine ⟨?_, fun h => hpos.ne' (by rw [h, map_zero]), hpos⟩
    rcases t.2.2.eq_or_lt with ht | ht
    · simp only [u, ht, sub_self, zero_div, zero_smul, zero_add]
      exact hS.smul_mem _ y.2.1 _ (by simpa using hm y)
    · refine hS.add_mem _ (hS.smul_mem _ x.2.1 _ (div_pos (sub_pos.2 ht) (hm x))) _ ?_
      rcases t.2.1.eq_or_lt with ht' | ht'
      · rw [← ht', zero_div, zero_smul]
        exact mem_closure_of_tendsto
          (f := fun s : ℝ => s • x.1) (b := 𝓝[>] (0 : ℝ))
          ((continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ _) |>.mono_left
            nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun s hs => hS.smul_mem _ x.2.1 s hs)
      · exact subset_closure (hS.smul_mem _ y.2.1 _ (div_pos ht' (hm y)))
  have hmc : Continuous m :=
    hS.continuousOn_leastValue.comp_continuous continuous_subtype_val fun x => x.2.1
  have huc : Continuous fun z : I × coneSlice τ future × coneSlice τ future =>
      u z.1 z.2.1 z.2.2 := by
    refine ((Continuous.div ?_ (hmc.comp (by fun_prop)) fun z => (hm _).ne').smul (by fun_prop)).add
      ((Continuous.div ?_ (hmc.comp (by fun_prop)) fun z => (hm _).ne').smul (by fun_prop))
    · fun_prop
    · fun_prop
  refine ⟨⟨fun z => ⟨(τ (u z.1 z.2.1 z.2.2))⁻¹ • u z.1 z.2.1 z.2.2,
      hS.smul_mem _ (hu _ _ _).1 _ (inv_pos.2 (hu _ _ _).2.2),
      by simp [(hu z.1 z.2.1 z.2.2).2.2.ne']⟩, ?_⟩, ?_, ?_, ?_⟩
  · exact (((τ.continuous.comp huc).inv₀ fun z => (hu _ _ _).2.2.ne').smul huc).subtype_mk _
  · intro x y
    refine Subtype.ext ?_
    simp [u, x.2.2, smul_smul, (hm x).ne']
  · intro x y
    refine Subtype.ext ?_
    simp [u, y.2.2, smul_smul, (hm y).ne']
  · intro g t x y
    have hmg : ∀ x : coneSlice τ future, m (hS.sliceAct g x) = m x / τ (ρ g x.1) := fun x => by
      obtain ⟨d, hd⟩ := (hS.finite_labels x.2.1).2
      have hpos : 0 < τ (ρ g x.1) := hS.time_pos _ (subset_closure (hS.map_future g _ x.2.1))
        fun h => hne x ((ρ g).map_eq_zero_iff.1 h)
      have hd' : g * d ∈ labels B ((τ (ρ g x.1))⁻¹ • ρ g x.1) := by
        rw [labels_smul (inv_pos.2 hpos), hS.labels_map]
        exact Set.smul_mem_smul_set hd
      show leastValue B ((τ (ρ g x.1))⁻¹ • ρ g x.1) = leastValue B x.1 / τ (ρ g x.1)
      rw [leastValue_eq hd', leastValue_eq hd, map_smul, hS.equivariant, smul_eq_mul,
        inv_mul_eq_div]
    have hτg : ∀ x : coneSlice τ future, τ (ρ g x.1) ≠ 0 := fun x =>
      (hS.time_pos _ (subset_closure (hS.map_future g _ x.2.1))
        fun h => hne x ((ρ g).map_eq_zero_iff.1 h)).ne'
    have hug : u t (hS.sliceAct g x) (hS.sliceAct g y) = ρ g (u t x y) := by
      simp only [u, hmg, map_add, map_smul]
      congr 1 <;>
      · simp only [sliceAct, actOnSlice, smul_smul]
        congr 1
        field_simp [hτg]
    refine Subtype.ext ?_
    show _ = actOnSlice ρ τ g _
    simp only [ContinuousMap.coe_mk, hug, actOnSlice, map_smul, smul_smul, smul_eq_mul]
    congr 1
    rw [mul_inv, inv_inv]
    field_simp [(hu t x y).2.2.ne']

end IsLabelSpace

/-- **Maps into the complex of orbits with equivariant lifts to the cone are homotopic** in every
set that holds the image of the cone. -/
theorem IsDeveloped.homotopic_of_lifts (h : IsDeveloped ρ B τ future C q) {W W' : Type*}
    [TopologicalSpace W] [TopologicalSpace W'] {π : W' → W} (hπ : IsOpenQuotientMap π)
    {Z : Set (ChainOrbit (labels B '' C) → ℝ)}
    (hZ : ∀ v ∈ future, τ v = 1 → developedPoint B τ C q v ∈ Z)
    {f₀ f₁ : C(W, Z)} (l₀ l₁ : C(W', coneSlice τ future))
    (h₀ : ∀ a, developedPoint B τ C q (l₀ a) = f₀ (π a))
    (h₁ : ∀ a, developedPoint B τ C q (l₁ a) = f₁ (π a))
    (hdeck : ∀ a b, π a = π b →
      ∃ g, (l₀ b).1 = actOnSlice ρ τ g (l₀ a) ∧ (l₁ b).1 = actOnSlice ρ τ g (l₁ a)) :
    f₀.Homotopic f₁ := by
  obtain ⟨seg, h0, h1, hg⟩ := h.labelSpace.exists_equivariant_segments
  let p : C(coneSlice τ future, Z) :=
    ⟨fun x => ⟨developedPoint B τ C q x.1, hZ _ x.2.1 x.2.2⟩,
      (h.continuousOn_developedPoint.comp_continuous continuous_subtype_val
        fun x => ⟨h.mem_of_future _ x.2.1 x.2.2, x.2.1⟩).subtype_mk _⟩
  exact LowDimensionalTopology.Tower.homotopic_of_lifts (act := h.labelSpace.sliceAct) p
    (fun g x => Subtype.ext (h.developedPoint_act (h.mem_of_future _ x.2.1 x.2.2) g)) hπ l₀ l₁
    (fun a => Subtype.ext (h₀ a)) (fun a => Subtype.ext (h₁ a))
    (fun a b hab => (hdeck a b hab).imp fun g hg => ⟨Subtype.ext hg.1, Subtype.ext hg.2⟩)
    seg h0 h1 hg

end LowDimensionalTopology.Tower
