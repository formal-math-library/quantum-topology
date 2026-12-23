/-
Annular ribbons are visible in the figure of a ribbon diagram.
-/
import Canon.Lemmas.RibbonGraph.TangleBridge.Param

/-!
# Annular ribbons and figures

Whether a ribbon diagram has annular ribbons is a property of the set of points of its ribbons:
a closed curve without double points that runs inside the ribbons of a diagram runs along one
annular ribbon. So a diagram whose ribbon points lie among the ribbon points of a diagram
without annular ribbons has no annular ribbon either.

## Main results

* `RibbonGraphB.exists_eq_of_periodic`: a continuous real function of period `1` takes some
  value at two parameters that do not differ by an integer.
* `RibbonGraphB.not_range_subset_image_Icc`: a closed curve without double points does not run
  inside an arc.
* `RibbonGraphB.exists_range_subset_of_pairwise_disjoint`: a curve inside the union of finitely
  many pairwise disjoint closed sets runs inside one of them.
* `RibbonGraphB.Diagram.exists_annular_of_range_subset`: a closed curve without double points
  inside the ribbons of a diagram runs inside one annular ribbon.
* `RibbonGraphB.Diagram.exists_annular_of_points_subset`,
  `RibbonGraphB.Diagram.annular_eq_false_of_points_subset`,
  `RibbonGraphB.Diagram.annular_eq_false_of_figure_subset`: the annular ribbons of a diagram
  whose ribbon points lie among those of another diagram.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-! ### Closed curves -/

/-- A continuous real function of period `1` takes some value at two parameters that do not
differ by an integer. -/
theorem exists_eq_of_periodic {g : ℝ → ℝ} (hg : Continuous g) (hp : Function.Periodic g 1) :
    ∃ s s' : ℝ, g s = g s' ∧ ∀ n : ℤ, s' ≠ s + n := by
  by_contra hcon
  push Not at hcon
  have hinj : ∀ a : ℝ, InjOn g (Icc a (a + 3 / 4)) := by
    intro a s hs s' hs' h
    obtain ⟨n, hn⟩ := hcon s s' h
    have h1 : |(n : ℝ)| < 1 := by
      rw [abs_lt]
      exact ⟨by linarith [hs.1, hs.2, hs'.1, hs'.2], by linarith [hs.1, hs.2, hs'.1, hs'.2]⟩
    have h2 : n = 0 := by
      have h3 : |n| < 1 := by exact_mod_cast h1
      exact Int.abs_lt_one_iff.1 h3
    rw [hn, h2, Int.cast_zero, add_zero]
  have h01 : g 1 = g 0 := by simpa using hp 0
  have hm0 : (0 : ℝ) ∈ Icc (0 : ℝ) (0 + 3 / 4) := ⟨le_rfl, by norm_num⟩
  have hm1 : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) (0 + 3 / 4) := ⟨by norm_num, by norm_num⟩
  have hm2 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (0 + 3 / 4) := ⟨by norm_num, by norm_num⟩
  have hn1 : (1 / 4 : ℝ) ∈ Icc (1 / 4 : ℝ) (1 / 4 + 3 / 4) := ⟨le_rfl, by norm_num⟩
  have hn2 : (1 / 2 : ℝ) ∈ Icc (1 / 4 : ℝ) (1 / 4 + 3 / 4) := ⟨by norm_num, by norm_num⟩
  have hn3 : (1 : ℝ) ∈ Icc (1 / 4 : ℝ) (1 / 4 + 3 / 4) := ⟨by norm_num, by norm_num⟩
  rcases hg.continuousOn.strictMonoOn_of_injOn_Icc' (by norm_num : (0 : ℝ) ≤ 0 + 3 / 4)
    (hinj 0) with h0 | h0 <;>
  rcases hg.continuousOn.strictMonoOn_of_injOn_Icc'
    (by norm_num : (1 / 4 : ℝ) ≤ 1 / 4 + 3 / 4) (hinj (1 / 4)) with h1 | h1
  · have ha : g 0 < g (1 / 4) := h0 hm0 hm1 (by norm_num)
    have hb : g (1 / 4) < g 1 := h1 hn1 hn3 (by norm_num)
    linarith
  · have ha : g (1 / 4) < g (1 / 2) := h0 hm1 hm2 (by norm_num)
    have hb : g (1 / 2) < g (1 / 4) := h1 hn1 hn2 (by norm_num)
    linarith
  · have ha : g (1 / 2) < g (1 / 4) := h0 hm1 hm2 (by norm_num)
    have hb : g (1 / 4) < g (1 / 2) := h1 hn1 hn2 (by norm_num)
    linarith
  · have ha : g (1 / 4) < g 0 := h0 hm0 hm1 (by norm_num)
    have hb : g 1 < g (1 / 4) := h1 hn1 hn3 (by norm_num)
    linarith

variable {E : Type*} [TopologicalSpace E]

/-- A closed curve without double points does not run inside an arc: if `c` is continuous and
injective on `[0, 1]`, a continuous curve `γ` of period `1` that takes equal values only at
parameters which differ by an integer does not have all its points among the `c s` with
`s ∈ [0, 1]`. -/
theorem not_range_subset_image_Icc [T2Space E] {c γ : ℝ → E} (hc : ContinuousOn c (Icc 0 1))
    (hci : InjOn c (Icc 0 1)) (hγ : Continuous γ) (hp : Function.Periodic γ 1)
    (hinj : ∀ s s', γ s = γ s' → ∃ n : ℤ, s' = s + n) : ¬ range γ ⊆ c '' Icc 0 1 := by
  intro hsub
  let f : Icc (0 : ℝ) 1 → E := fun t => c t
  have hf : Continuous f := hc.domRestrict
  have hfi : Function.Injective f := fun t t' h => Subtype.ext (hci t.2 t'.2 h)
  have hemb := hf.isClosedEmbedding hfi
  have hex : ∀ s, ∃ t : Icc (0 : ℝ) 1, f t = γ s := by
    intro s
    obtain ⟨t, ht, h⟩ := hsub (mem_range_self s)
    exact ⟨⟨t, ht⟩, h⟩
  choose σ hσ using hex
  have hσc : Continuous σ := by
    rw [hemb.isEmbedding.continuous_iff]
    have h1 : f ∘ σ = γ := funext hσ
    rw [h1]
    exact hγ
  have hgc : Continuous fun s => (σ s : ℝ) := continuous_subtype_val.comp hσc
  have hgp : Function.Periodic (fun s => (σ s : ℝ)) 1 := by
    intro s
    have h1 : f (σ (s + 1)) = f (σ s) := by rw [hσ, hσ, hp s]
    exact congrArg Subtype.val (hfi h1)
  obtain ⟨s, s', h, hn⟩ := exists_eq_of_periodic hgc hgp
  have h1 : σ s = σ s' := Subtype.ext h
  have h2 : γ s = γ s' := by rw [← hσ s, ← hσ s', h1]
  obtain ⟨n, h3⟩ := hinj s s' h2
  exact hn n h3

/-- A curve inside the union of finitely many pairwise disjoint closed sets runs inside one of
them: the domain of the curve is connected. -/
theorem exists_range_subset_of_pairwise_disjoint {X ι : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] [Nonempty X] [Finite ι] {K : ι → Set E} (hK : ∀ i, IsClosed (K i))
    (hd : ∀ i j, i ≠ j → Disjoint (K i) (K j)) {γ : X → E} (hγ : Continuous γ)
    (hsub : range γ ⊆ ⋃ i, K i) : ∃ i, range γ ⊆ K i := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hsub (mem_range_self x₀))
  refine ⟨i, ?_⟩
  have hcl : IsClosed (γ ⁻¹' K i) := (hK i).preimage hγ
  have hcompl : (γ ⁻¹' K i)ᶜ = ⋃ j : {j // j ≠ i}, γ ⁻¹' K j := by
    ext x
    simp only [mem_compl_iff, mem_preimage, mem_iUnion, Subtype.exists, exists_prop]
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub (mem_range_self x))
      exact ⟨j, fun h => hx (h ▸ hj), hj⟩
    · rintro ⟨j, hji, hj⟩ hx
      exact (hd j i hji).le_bot ⟨hj, hx⟩
  have hop : IsOpen (γ ⁻¹' K i) := by
    rw [← isClosed_compl_iff, hcompl]
    exact isClosed_iUnion_of_finite fun j => (hK j).preimage hγ
  rcases isClopen_iff.1 ⟨hcl, hop⟩ with h | h
  · exact absurd (show x₀ ∈ γ ⁻¹' K i from hi) (by rw [h]; exact notMem_empty x₀)
  · rintro _ ⟨x, rfl⟩
    exact (h ▸ mem_univ x : x ∈ γ ⁻¹' K i)

/-! ### Closed curves inside the ribbons of a diagram -/

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B A' B' : Boundary C}

/-- The points of a ribbon of a diagram form a closed set. -/
theorem isClosed_image_strand (D : Diagram A B) (r : Fin D.graph.ribbons) :
    IsClosed (D.strand r '' Icc 0 1) :=
  (isCompact_Icc.image (D.strand_contDiff r).continuous).isClosed

/-- Distinct ribbons of a diagram have no common point. -/
theorem disjoint_image_strand (D : Diagram A B) {r r' : Fin D.graph.ribbons} (h : r ≠ r') :
    Disjoint (D.strand r '' Icc 0 1) (D.strand r' '' Icc 0 1) := by
  rw [Set.disjoint_left]
  rintro _ ⟨s, hs, rfl⟩ ⟨s', hs', h'⟩
  exact h (D.strand_injective r' r s' s hs' hs h').1.symm

/-- A ribbon that is not an annulus has no double point. -/
theorem injOn_strand (D : Diagram A B) {r : Fin D.graph.ribbons}
    (hr : D.graph.annular r = false) : InjOn (D.strand r) (Icc 0 1) := by
  intro s hs s' hs' h
  rcases (D.strand_injective r r s s' hs hs' h).2 with h1 | h1
  · exact h1
  · rw [hr] at h1
    exact absurd h1.1 (by simp)

/-- An annulus takes equal values only at parameters that differ by an integer. -/
theorem exists_int_of_strand_eq (D : Diagram A B) {r : Fin D.graph.ribbons}
    (hr : D.graph.annular r = true) {s s' : ℝ} (h : D.strand r s = D.strand r s') :
    ∃ n : ℤ, s' = s + n := by
  have h1 : D.strand r (Int.fract s) = D.strand r (Int.fract s') := by
    have e1 : Int.fract s = s + ((-⌊s⌋ : ℤ) : ℝ) := by
      rw [Int.fract, Int.cast_neg]
      ring
    have e2 : Int.fract s' = s' + ((-⌊s'⌋ : ℤ) : ℝ) := by
      rw [Int.fract, Int.cast_neg]
      ring
    rw [e1, e2, D.strand_add_intCast hr, D.strand_add_intCast hr, h]
  have hs : Int.fract s ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  have hs' : Int.fract s' ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg s', (Int.fract_lt_one s').le⟩
  have h2 : Int.fract s = Int.fract s' := by
    rcases (D.strand_injective r r _ _ hs hs' h1).2 with h2 | h2
    · exact h2
    · exfalso
      have h3 := h2.2
      have h4 : |Int.fract s - Int.fract s'| < 1 := by
        rw [abs_lt]
        exact ⟨by linarith [Int.fract_nonneg s, Int.fract_lt_one s'],
          by linarith [Int.fract_nonneg s', Int.fract_lt_one s]⟩
      linarith
  refine ⟨⌊s'⌋ - ⌊s⌋, ?_⟩
  have e1 := Int.fract_add_floor s
  have e2 := Int.fract_add_floor s'
  push_cast
  linarith

/-- **Closed curves in a diagram.**  A closed curve without double points all of whose points
are points of ribbons of a diagram runs inside one annular ribbon. -/
theorem exists_annular_of_range_subset (D : Diagram A B) {γ : ℝ → ℝ × ℝ × ℝ}
    (hγ : Continuous γ) (hp : Function.Periodic γ 1)
    (hinj : ∀ s s', γ s = γ s' → ∃ n : ℤ, s' = s + n)
    (hsub : range γ ⊆ ⋃ r, D.strand r '' Icc 0 1) :
    ∃ r, D.graph.annular r = true ∧ range γ ⊆ D.strand r '' Icc 0 1 := by
  obtain ⟨r, hr⟩ := exists_range_subset_of_pairwise_disjoint D.isClosed_image_strand
    (fun _ _ h => D.disjoint_image_strand h) hγ hsub
  refine ⟨r, ?_, hr⟩
  by_contra hann
  have hann' : D.graph.annular r = false := by simpa using hann
  exact not_range_subset_image_Icc (D.strand_contDiff r).continuous.continuousOn
    (D.injOn_strand hann') hγ hp hinj hr

/-- The points of the ribbons of a diagram, read in its figure. -/
theorem image_fst_figure (D : Diagram A B) :
    (fun z => z.1) '' D.figure.1 = ⋃ r, D.strand r '' Icc 0 1 := by
  ext p
  simp only [mem_image, mem_iUnion]
  constructor
  · rintro ⟨z, ⟨r, s, hs, a, -, b, -, c, rfl⟩, rfl⟩
    exact ⟨r, s, hs, rfl⟩
  · rintro ⟨r, s, hs, rfl⟩
    exact ⟨_, ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩

/-- If the ribbon points of a diagram `X` are ribbon points of a diagram `W`, every annular
ribbon of `X` runs inside an annular ribbon of `W`. -/
theorem exists_annular_of_points_subset (W : Diagram A B) (X : Diagram A' B')
    (h : (fun z => z.1) '' X.figure.1 ⊆ (fun z => z.1) '' W.figure.1)
    {r : Fin X.graph.ribbons} (hr : X.graph.annular r = true) :
    ∃ r', W.graph.annular r' = true ∧ X.strand r '' Icc 0 1 ⊆ W.strand r' '' Icc 0 1 := by
  rw [image_fst_figure, image_fst_figure] at h
  have hsub : range (X.strand r) ⊆ ⋃ r', W.strand r' '' Icc 0 1 := by
    rintro _ ⟨s, rfl⟩
    refine h (mem_iUnion.2 ⟨r, Int.fract s,
      ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩)
    have e1 : Int.fract s = s + ((-⌊s⌋ : ℤ) : ℝ) := by
      rw [Int.fract, Int.cast_neg]
      ring
    rw [e1, X.strand_add_intCast hr]
  obtain ⟨r', hr', hsub'⟩ := W.exists_annular_of_range_subset (X.strand_contDiff r).continuous
    (X.annular_periodic r hr).1 (fun s s' => X.exists_int_of_strand_eq hr) hsub
  exact ⟨r', hr', (image_subset_range _ _).trans hsub'⟩

/-- If the ribbon points of a diagram `X` are ribbon points of a diagram `W` without annular
ribbons, then `X` has no annular ribbon. -/
theorem annular_eq_false_of_points_subset (W : Diagram A B) (X : Diagram A' B')
    (h : (fun z => z.1) '' X.figure.1 ⊆ (fun z => z.1) '' W.figure.1)
    (hW : ∀ r, W.graph.annular r = false) (r : Fin X.graph.ribbons) :
    X.graph.annular r = false := by
  by_contra hr
  obtain ⟨r', hr', -⟩ := W.exists_annular_of_points_subset X h (by simpa using hr)
  rw [hW r'] at hr'
  exact absurd hr' (by simp)

/-- If the ribbons of a diagram `X` are part of the ribbons of a diagram `W` without annular
ribbons, as subsets of space with their structure, then `X` has no annular ribbon. In
particular the property of having no annular ribbon depends only on the figure. -/
theorem annular_eq_false_of_figure_subset (W : Diagram A B) (X : Diagram A' B')
    (h : X.figure.1 ⊆ W.figure.1) (hW : ∀ r, W.graph.annular r = false)
    (r : Fin X.graph.ribbons) : X.graph.annular r = false :=
  W.annular_eq_false_of_points_subset X (image_mono h) hW r

end Diagram

end RibbonGraphB

end
