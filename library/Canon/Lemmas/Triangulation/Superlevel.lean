/-
Superlevel sets of piecewise-linear functions on finite simplicial complexes are triangulated.
-/
import Canon.Lemmas.Combinatorics.LayerCake
import Canon.Lemmas.Triangulation.GaugeRescale
import Canon.Lemmas.Triangulation.GeometricComplex

/-!
# Superlevel sets of piecewise-linear functions

Let `K` be a finite simplicial complex and `f` a real function on its vertices, extended linearly
over the simplices.  For a level `t` that is not a value of `f` at a vertex, the superlevel set
`{f ≥ t}` of the realisation has a triangulation.

The proof has two steps.  A rescaling of the barycentric coordinates
(`TriangulationB.nonempty_homeomorph_gauge`) carries the superlevel set onto the set of the points
whose largest coordinate is attained at a vertex above the level.  That set is the union of the
simplices of the barycentric subdivision spanned by the barycentres of the chains of faces that
have a vertex above the level (`TriangulationB.iUnion_convexHull_faceBarycentre`): a point lies in
the simplex of the chain of its layers, which are the sets where its coordinates are at least a
given positive number.

## Main results

* `TriangulationB.derivedNeighbourhood K s`: the chains of faces of `K` that meet `s`.
* `TriangulationB.nonempty_superlevel`: the superlevel set has a triangulation.
-/

open Set

namespace TriangulationB

open AbstractSimplicialComplex LayerCake

variable {ι : Type*} [Fintype ι]

/-- The barycentre of a set of vertices, in barycentric coordinates: equal weights on the members
of the set. -/
noncomputable def faceBarycentre (σ : Finset ι) : ι → ℝ :=
  (σ : Set ι).indicator fun _ => (σ.card : ℝ)⁻¹

omit [Fintype ι] in
/-- The coordinates of the barycentre of a set of vertices. -/
theorem faceBarycentre_apply [DecidableEq ι] (σ : Finset ι) (v : ι) :
    faceBarycentre σ v = if v ∈ σ then (σ.card : ℝ)⁻¹ else 0 := by
  by_cases hv : v ∈ σ
  · rw [faceBarycentre, Set.indicator_of_mem (Finset.mem_coe.2 hv), if_pos hv]
  · rw [faceBarycentre, Set.indicator_of_notMem (fun h => hv (Finset.mem_coe.1 h)), if_neg hv]

/-- The barycentre of a nonempty set of vertices lies in the closed face that it spans. -/
theorem faceBarycentre_mem_closedFace {σ : Finset ι} (hσ : σ.Nonempty) :
    faceBarycentre σ ∈ closedFace σ := by
  classical
  refine ⟨⟨fun v => ?_, ?_⟩, fun v hv => ?_⟩
  · rw [faceBarycentre_apply]
    split_ifs
    exacts [by positivity, le_rfl]
  · simp only [faceBarycentre_apply, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 hσ.card_pos.ne')
  · rw [faceBarycentre_apply, if_neg hv]

/-- The chains of faces of a complex that meet a set `s` of vertices: the full subcomplex of the
barycentric subdivision spanned by the barycentres of the faces that meet `s`. -/
def derivedNeighbourhood (K : AbstractSimplicialComplex ι) (s : Set ι) :
    PreAbstractSimplicialComplex (Finset ι) where
  faces := {c | c.Nonempty ∧ (∀ σ ∈ c, σ ∈ K.faces ∧ ∃ v ∈ σ, v ∈ s) ∧
    ∀ σ ∈ c, ∀ τ ∈ c, σ ⊆ τ ∨ τ ⊆ σ}
  isRelLowerSet_faces := fun {_} hc =>
    ⟨hc.1, fun _ hdc hd => ⟨hd, fun σ hσ => hc.2.1 σ (hdc hσ), fun σ hσ τ hτ =>
      hc.2.2 σ (hdc hσ) τ (hdc hτ)⟩⟩

/-- The coordinates of a combination of barycentres: the layer sum of the weights divided by the
numbers of elements of the sets. -/
theorem linearCombination_faceBarycentre [DecidableEq ι] (l : Finset ι → ℝ) :
    Fintype.linearCombination ℝ (faceBarycentre : Finset ι → ι → ℝ) l =
      layerSum fun σ => l σ * (σ.card : ℝ)⁻¹ := by
  funext v
  rw [Fintype.linearCombination_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, faceBarycentre_apply, mul_ite, mul_zero]

/-- The weights of a point of the realisation of the chains of faces, divided by the numbers of
elements of the faces, form a chain weight. -/
theorem isChainWeight_of_mem_closedFace [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (s : Set ι) {c : Finset (Finset ι)} (hc : c ∈ (derivedNeighbourhood K s).faces)
    {l : Finset ι → ℝ} (hl : l ∈ closedFace c) :
    IsChainWeight fun σ => l σ * (σ.card : ℝ)⁻¹ := by
  have hmem : ∀ σ : Finset ι, l σ * (σ.card : ℝ)⁻¹ ≠ 0 → σ ∈ c := fun σ hσ => by
    by_contra hn
    exact hσ (by rw [hl.2 σ hn, zero_mul])
  exact ⟨fun σ => mul_nonneg (hl.1.1 σ) (by positivity),
    fun σ hσ => (K.isRelLowerSet_faces (hc.2.1 σ (hmem σ hσ)).1).1,
    fun σ τ hσ hτ => hc.2.2 σ (hmem σ hσ) τ (hmem τ hτ)⟩

/-- A point is a combination of the barycentres of a chain of faces, with barycentric
coordinates, in at most one way. -/
theorem injOn_linearCombination_faceBarycentre (K : AbstractSimplicialComplex ι) (s : Set ι) :
    InjOn (Fintype.linearCombination ℝ (faceBarycentre : Finset ι → ι → ℝ))
      (⋃ c ∈ (derivedNeighbourhood K s).faces, closedFace c) := by
  classical
  intro l hl m hm hlm
  obtain ⟨c, hc, hlc⟩ := mem_iUnion₂.1 hl
  obtain ⟨d, hd, hmd⟩ := mem_iUnion₂.1 hm
  rw [linearCombination_faceBarycentre, linearCombination_faceBarycentre] at hlm
  have h := (isChainWeight_of_mem_closedFace K s hc hlc).eq_of_layerSum_eq
    (isChainWeight_of_mem_closedFace K s hd hmd) hlm
  funext σ
  rcases σ.eq_empty_or_nonempty with rfl | hσ
  · have hc0 : (∅ : Finset ι) ∉ c := fun h0 => by
      simpa using (K.isRelLowerSet_faces (hc.2.1 ∅ h0).1).1
    have hd0 : (∅ : Finset ι) ∉ d := fun h0 => by
      simpa using (K.isRelLowerSet_faces (hd.2.1 ∅ h0).1).1
    rw [hlc.2 ∅ hc0, hmd.2 ∅ hd0]
  · exact mul_right_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.2 hσ.card_pos.ne')) (congrFun h σ)

/-- The union of the convex hulls of the barycentres of the chains of faces that meet `s` is the
set of the points of the realisation whose largest coordinate is attained in `s`: the derived
neighbourhood of the full subcomplex spanned by `s`. -/
theorem iUnion_convexHull_faceBarycentre (K : AbstractSimplicialComplex ι) (s : Set ι) :
    (⋃ c ∈ (derivedNeighbourhood K s).faces,
        convexHull ℝ (faceBarycentre '' (c : Set (Finset ι)))) =
      {y : ι → ℝ | y ∈ K.stdRealization ∧ ‖sᶜ.indicator y‖ ≤ ‖s.indicator y‖} := by
  classical
  apply Subset.antisymm
  · intro y hy
    obtain ⟨c, ⟨hcne, hcK, hchain⟩, hyc⟩ := mem_iUnion₂.1 hy
    -- the largest and the smallest member of the chain
    obtain ⟨τ, hτ, hmax⟩ := c.exists_maximal hcne
    obtain ⟨σ₀, hσ₀, hmin⟩ := c.exists_minimal hcne
    have hall : ∀ ρ ∈ c, ρ ⊆ τ := fun ρ hρ => (hchain ρ hρ τ hτ).elim id fun h1 => hmax hρ h1
    have hall₀ : ∀ ρ ∈ c, σ₀ ⊆ ρ := fun ρ hρ =>
      (hchain σ₀ hσ₀ ρ hρ).elim id fun h1 => hmin hρ h1
    obtain ⟨v₀, hv₀σ, hv₀s⟩ := (hcK σ₀ hσ₀).2
    have hconv : Convex ℝ (closedFace τ ∩ {z : ι → ℝ | ∀ w, z w ≤ z v₀}) := by
      refine (convex_closedFace τ).inter ?_
      have : {z : ι → ℝ | ∀ w, z w ≤ z v₀} = ⋂ w, {z : ι → ℝ | z w ≤ z v₀} := by
        ext z
        simp
      rw [this]
      refine convex_iInter fun w => ?_
      intro z hz z' hz' a b ha hb _
      have h1 : a * z w ≤ a * z v₀ := mul_le_mul_of_nonneg_left hz ha
      have h2 : b * z' w ≤ b * z' v₀ := mul_le_mul_of_nonneg_left hz' hb
      simpa using add_le_add h1 h2
    have hsub : faceBarycentre '' (c : Set (Finset ι)) ⊆
        closedFace τ ∩ {z : ι → ℝ | ∀ w, z w ≤ z v₀} := by
      rintro _ ⟨ρ, hρ, rfl⟩
      have hρne : ρ.Nonempty := (K.isRelLowerSet_faces (hcK ρ hρ).1).1
      refine ⟨closedFace_mono (hall ρ hρ) (faceBarycentre_mem_closedFace hρne), fun w => ?_⟩
      rw [faceBarycentre_apply, faceBarycentre_apply, if_pos (hall₀ ρ hρ hv₀σ)]
      split_ifs
      exacts [le_rfl, by positivity]
    obtain ⟨hyτ, hyv₀⟩ := convexHull_min hsub hconv hyc
    refine ⟨mem_iUnion₂.2 ⟨τ, (hcK τ hτ).1, hyτ⟩, ?_⟩
    have h0 : 0 ≤ y v₀ := hyτ.1.1 v₀
    refine (pi_norm_le_iff_of_nonneg h0).2 (fun w => ?_) |>.trans ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (indicator_apply_nonneg sᶜ hyτ.1.1 w)]
      by_cases hw : w ∈ sᶜ
      · rw [Set.indicator_of_mem hw]
        exact hyv₀ w
      · rw [Set.indicator_of_notMem hw]
        exact h0
    · have := norm_le_pi_norm (s.indicator y) v₀
      rwa [Set.indicator_of_mem hv₀s, Real.norm_eq_abs, abs_of_nonneg h0] at this
  · rintro y ⟨hyK, hnorm⟩
    obtain ⟨τ, hτ, hyτ⟩ := mem_iUnion₂.1 hyK
    -- the layers of the point
    obtain ⟨c, hc, hcy⟩ := exists_isChainWeight y hyτ.1.1
    have hy0 : y ≠ 0 := ne_zero_of_mem_stdSimplex hyτ.1
    have hne : ∃ S, c S ≠ 0 := by
      by_contra hzero
      push Not at hzero
      refine hy0 (hcy ▸ funext fun v => ?_)
      simp [layerSum, hzero]
    -- a largest coordinate is attained in `s`
    obtain ⟨v₀, hv₀all, hv₀sum⟩ := hc.exists_layerSum_eq_sum hne
    have hv₀max : ∀ w, y w ≤ y v₀ := fun w => by
      rw [← hcy, hv₀sum]
      exact hc.layerSum_le_sum w
    have hv₀pos : 0 < y v₀ := by
      obtain ⟨S, hS⟩ := hne
      rw [← hcy]
      exact hc.layerSum_pos hS (hv₀all S hS)
    obtain ⟨v₁, hv₁s, hv₁⟩ : ∃ v₁ ∈ s, y v₀ ≤ y v₁ := by
      by_contra hcon
      push Not at hcon
      have h1 : ‖s.indicator y‖ < y v₀ := by
        refine (pi_norm_lt_iff hv₀pos).2 fun w => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (indicator_apply_nonneg s hyτ.1.1 w)]
        by_cases hw : w ∈ s
        · rw [Set.indicator_of_mem hw]
          exact hcon w hw
        · rw [Set.indicator_of_notMem hw]
          exact hv₀pos
      have hv₀s : v₀ ∈ sᶜ := fun h => lt_irrefl _ (hcon v₀ h)
      have h2 := norm_le_pi_norm (sᶜ.indicator y) v₀
      rw [Set.indicator_of_mem hv₀s, Real.norm_eq_abs, abs_of_nonneg hv₀pos.le] at h2
      exact absurd (h2.trans hnorm) (not_le.2 h1)
    have hmeet : ∀ S, c S ≠ 0 → (S ∩ Finset.univ.filter (· ∈ s)).Nonempty :=
      (hc.forall_inter_nonempty_iff hne _).2
        ⟨v₁, Finset.mem_filter.2 ⟨Finset.mem_univ v₁, hv₁s⟩, fun w _ => by
          rw [hcy]
          exact (hv₀max w).trans hv₁⟩
    -- the chain of the layers is a simplex of the derived neighbourhood
    have hmemC : ∀ {S : Finset ι}, S ∈ Finset.univ.filter (fun S => c S ≠ 0) ↔ c S ≠ 0 := by
      intro S
      simp
    have hC : Finset.univ.filter (fun S => c S ≠ 0) ∈ (derivedNeighbourhood K s).faces := by
      obtain ⟨S₀, hS₀⟩ := hne
      refine ⟨⟨S₀, hmemC.2 hS₀⟩, fun S hS => ⟨?_, ?_⟩, fun S hS T hT =>
        hc.chain S T (hmemC.1 hS) (hmemC.1 hT)⟩
      · refine (K.isRelLowerSet_faces hτ).2 (fun v hv => ?_) (hc.nonempty S (hmemC.1 hS))
        by_contra hvτ
        have := hc.layerSum_pos (hmemC.1 hS) hv
        rw [hcy, hyτ.2 v hvτ] at this
        exact lt_irrefl _ this
      · obtain ⟨v, hv⟩ := hmeet S (hmemC.1 hS)
        exact ⟨v, (Finset.mem_inter.1 hv).1, (Finset.mem_filter.1 (Finset.mem_inter.1 hv).2).2⟩
    refine mem_iUnion₂.2 ⟨_, hC, ?_⟩
    -- the point is the combination of the barycentres with weights `c S * card S`
    have hsum : ∀ v, y v = ∑ S ∈ Finset.univ.filter (fun S => c S ≠ 0),
        if v ∈ S then c S else 0 := fun v => by
      rw [← hcy]
      exact layerSum_eq_sum_filter c v
    have hy : y = ∑ S ∈ Finset.univ.filter (fun S => c S ≠ 0),
        (c S * S.card) • faceBarycentre S := by
      funext v
      rw [hsum v, Finset.sum_apply]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hcard : (S.card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.2 (hc.nonempty S (hmemC.1 hS)).card_pos.ne'
      rw [Pi.smul_apply, smul_eq_mul, faceBarycentre_apply, mul_ite, mul_zero,
        mul_assoc, mul_inv_cancel₀ hcard, mul_one]
    have hone : ∑ S ∈ Finset.univ.filter (fun S => c S ≠ 0), c S * S.card = 1 := by
      rw [← hyτ.1.2]
      simp only [hsum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hy]
    exact (convex_convexHull ℝ _).sum_mem
      (fun S _ => mul_nonneg (hc.nonneg S) (Nat.cast_nonneg _)) hone
      fun S hS => subset_convexHull ℝ _ (mem_image_of_mem _ hS)

/-- The superlevel set of a piecewise-linear function on a finite simplicial complex, at a level
that is not the value of the function at a vertex, has a triangulation.  The function is given by
its values `f v` at the vertices, so that its value at the point with barycentric coordinates `x`
is `∑ v, x v * f v`. -/
theorem nonempty_superlevel (K : AbstractSimplicialComplex ι) (f : ι → ℝ) (t : ℝ)
    (hf : ∀ v, f v ≠ t) :
    Nonempty (TriangulationB ↥{x : ι → ℝ | x ∈ K.stdRealization ∧ t ≤ ∑ v, x v * f v}) := by
  -- the derived neighbourhood of the vertices above the level is triangulated
  obtain ⟨T⟩ := nonempty_of_injOn_linearCombination (derivedNeighbourhood K {v | t < f v})
    faceBarycentre (injOn_linearCombination_faceBarycentre K {v | t < f v})
  rw [iUnion_convexHull_faceBarycentre] at T
  -- and it is homeomorphic to the superlevel set
  obtain ⟨e⟩ := nonempty_homeomorph_gauge
    (isOrthantGauge_sum_mul (c := fun v => |f v - t|) fun v => abs_pos.2 (sub_ne_zero.2 (hf v)))
    isOrthantGauge_norm {v | t < f v} K.faces
  have hset : {x : ι → ℝ | x ∈ K.stdRealization ∧ t ≤ ∑ v, x v * f v} =
      {x : ι → ℝ | x ∈ ⋃ s ∈ K.faces, closedFace s ∧
        ∑ v, |f v - t| * ({v | t < f v}ᶜ.indicator x) v ≤
          ∑ v, |f v - t| * ({v | t < f v}.indicator x) v} := by
    ext x
    constructor
    · rintro ⟨hx, hle⟩
      exact ⟨hx, (sum_abs_indicator_le_iff f t (K.realization_subset_stdSimplex hx)).2 hle⟩
    · rintro ⟨hx, hle⟩
      exact ⟨hx, (sum_abs_indicator_le_iff f t (K.realization_subset_stdSimplex hx)).1 hle⟩
  rw [hset]
  exact ⟨{ T with toHomeomorph := T.toHomeomorph.trans e.symm }⟩

end TriangulationB
