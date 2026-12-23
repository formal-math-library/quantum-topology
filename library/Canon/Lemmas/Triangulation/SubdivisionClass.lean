/-
Linear subdivisions of triangulations of class `C¹`.
-/
import Canon.EulerStructure.Canonical
import Canon.Lemmas.Triangulation.Amalgam
import Canon.Lemmas.Triangulation.CellBarycentre

/-!
# The class of a linear subdivision

## Main results

* `TriangulationB.IsOfClass.of_linear`: a linear subdivision of a triangulation of class `C¹` is of
  class `C¹`.
-/

open Set AbstractSimplicialComplex
open scoped Manifold Topology

/-- A convex part of the realisation of a complex lies in a closed face. -/
theorem AbstractSimplicialComplex.exists_subset_closedFace {ι : Type*} [Fintype ι]
    {K : AbstractSimplicialComplex ι} {C : Set (ι → ℝ)} (hC : Convex ℝ C) (hne : C.Nonempty)
    (hCK : C ⊆ K.stdRealization) : ∃ s ∈ K.faces, C ⊆ closedFace s := by
  classical
  let supp : (ι → ℝ) → Finset ι := fun x => Finset.univ.filter (x · ≠ 0)
  -- a point with as many non-zero coordinates as possible
  obtain ⟨_, ⟨x, hx, rfl⟩, hmax⟩ := (supp '' C).toFinite.exists_maximal (hne.image _)
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 (hCK hx)
  have h0 : ∀ {z}, z ∈ C → ∀ i, 0 ≤ z i := fun hz =>
    (realization_subset_stdSimplex K (hCK hz)).1
  refine ⟨s, hs, fun y hy => ⟨realization_subset_stdSimplex K (hCK hy), fun i hi => ?_⟩⟩
  have hz : (2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • y ∈ C :=
    hC hx hy (by norm_num) (by norm_num) (by norm_num)
  have hpos : ∀ j, x j ≠ 0 ∨ y j ≠ 0 → ((2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • y) j ≠ 0 := fun j hj => by
    have hx0 := h0 hx j
    have hy0 := h0 hy j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases hj with hj | hj
    · have := hx0.lt_of_ne' hj
      positivity
    · have := hy0.lt_of_ne' hj
      positivity
  by_contra hyi
  have hle := hmax (mem_image_of_mem supp hz) fun j hj =>
    Finset.mem_filter.2 ⟨Finset.mem_univ j, hpos j (.inl (Finset.mem_filter.1 hj).2)⟩
  exact (Finset.mem_filter.1 (hle (Finset.mem_filter.2
    ⟨Finset.mem_univ i, hpos i (.inr hyi)⟩))).2 (hxs.2 i hi)

namespace TriangulationB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- A direction of a closed face is a multiple of the difference of two of its points. -/
theorem exists_smul_sub_of_sum_eq_zero {n : ℕ} {s : Finset (Fin n)} (hs : s.Nonempty)
    {v : Fin n → ℝ} (hv : ∀ i, i ∉ s → v i = 0) (hsum : ∑ i, v i = 0) :
    ∃ c : ℝ, ∃ a ∈ closedFace s, ∃ b ∈ closedFace s, v = c • (a - b) := by
  classical
  set b : Fin n → ℝ := fun i => if i ∈ s then (s.card : ℝ)⁻¹ else 0 with hbdef
  have hb : b ∈ closedFace s := barycentre_mem_closedFace hs
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i ∈ s, 0 ≤ b i + δ * v i := by
    refine (Finset.eventually_all s).2 fun i hi => ?_
    have hcont : Filter.Tendsto (fun δ : ℝ => b i + δ * v i) (𝓝[>] 0) (𝓝 (b i + 0 * v i)) :=
      ((continuous_const.add (continuous_id.mul continuous_const)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    have hbi : (0 : ℝ) < b i + 0 * v i := by
      simpa [hbdef, hi] using Finset.card_pos.2 hs
    exact (hcont.eventually (eventually_gt_nhds hbi)).mono fun _ h => h.le
  obtain ⟨δ, h1, hδ⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨δ⁻¹, b + δ • v, ⟨⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩, b, hb, ?_⟩
  · by_cases hi : i ∈ s
    · exact h1 i hi
    · simp [hbdef, hi, hv i hi]
  · have hb1 : ∑ i, b i = 1 := hb.1.2
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hb1]
  · simp [hbdef, hi, hv i hi]
  · rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (ne_of_gt hδ), one_smul]

/-- If the barycentric coordinates in `T` are linear in those in `S`, each simplex of `S` lies in a
simplex of `T`. -/
theorem exists_face_of_linear {X : Type*} [TopologicalSpace X] {T S : TriangulationB X}
    {p : Fin S.numVertices → Fin T.numVertices → ℝ}
    (hp : ∀ y : S.complex.stdRealization,
      (T.toHomeomorph.symm (S.toHomeomorph y) : Fin T.numVertices → ℝ) = ∑ i, y.1 i • p i)
    {s : Finset (Fin S.numVertices)} (hs : s ∈ S.faces) :
    ∃ u ∈ T.faces, MapsTo (Fintype.linearCombination ℝ p) (closedFace s) (closedFace u) := by
  obtain ⟨u, hu, hsu⟩ := exists_subset_closedFace (K := T.complex)
    ((convex_closedFace s).linear_image (Fintype.linearCombination ℝ p))
    (Set.Nonempty.image _ ⟨_, barycentre_mem_closedFace (S.nonempty_of_mem s hs)⟩) (by
      rintro _ ⟨y, hy, rfl⟩
      rw [Fintype.linearCombination_apply, ← hp ⟨y, mem_iUnion₂.2 ⟨s, hs, hy⟩⟩]
      exact Subtype.prop _)
  exact ⟨u, hu, mapsTo_iff_image_subset.2 hsu⟩

/-- A triangulation of class `C¹` in which the points of another triangulation have barycentric
coordinates that are linear in those of the latter makes it one of class `C¹`. -/
theorem IsOfClass.of_linear {T S : TriangulationB M} (hT : T.IsOfClass I 1)
    {p : Fin S.numVertices → Fin T.numVertices → ℝ}
    (hp : ∀ y : S.complex.stdRealization,
      (T.toHomeomorph.symm (S.toHomeomorph y) : Fin T.numVertices → ℝ) = ∑ i, y.1 i • p i) :
    S.IsOfClass I 1 := by
  classical
  let ℓ : (Fin S.numVertices → ℝ) →L[ℝ] (Fin T.numVertices → ℝ) :=
    (Fintype.linearCombination ℝ p).toContinuousLinearMap
  have hℓ : ∀ y : S.complex.stdRealization,
      ℓ y = (T.toHomeomorph.symm (S.toHomeomorph y) : Fin T.numVertices → ℝ) := fun y =>
    (Fintype.linearCombination_apply ℝ p _).trans (hp y).symm
  refine ⟨le_rfl, fun s hs => ?_⟩
  have hsR : closedFace s ⊆ S.complex.stdRealization := fun y hy => mem_iUnion₂.2 ⟨s, hs, hy⟩
  obtain ⟨u, hu, hmaps⟩ := exists_face_of_linear hp hs
  change MapsTo ℓ (closedFace s) (closedFace u) at hmaps
  obtain ⟨g, hg, hgc, hinj⟩ := hT.2 u hu
  refine ⟨g ∘ ℓ, fun y hy => ?_, hgc.comp ℓ.contMDiff.contMDiffOn hmaps,
    fun y hy L hL v hv hsum hLv => ?_⟩
  · have h := hg (T.toHomeomorph.symm (S.toHomeomorph y)) (hℓ y ▸ hmaps hy)
    rw [← hℓ, Homeomorph.apply_symm_apply] at h
    exact h
  have hg₂ := ((hgc (ℓ y) (hmaps hy)).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
  have hcomp := hg₂.comp y ℓ.hasFDerivWithinAt.hasMFDerivWithinAt hmaps
  obtain ⟨c, a, ha, a', ha', hva⟩ := exists_smul_sub_of_sum_eq_zero (S.nonempty_of_mem s hs) hv
    hsum
  have hu1 : ∀ {y}, y ∈ closedFace u → ∑ i, y i = 1 := fun h => h.1.2
  have h0 : ℓ v = 0 := by
    refine hinj (ℓ y) (hmaps hy) _ hg₂ _ (fun i hi => ?_) ?_
      ((mfderivWithin_eq_on_directions hy hv hsum hcomp hL).trans hLv)
    · rw [hva, map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, (hmaps ha).2 i hi,
        (hmaps ha').2 i hi, sub_self, smul_zero]
    · rw [hva, map_smul, map_sub]
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum,
        Finset.sum_sub_distrib, hu1 (hmaps ha), hu1 (hmaps ha'), sub_self, mul_zero]
  rw [hva, map_smul, smul_eq_zero, map_sub, sub_eq_zero] at h0
  rcases h0 with h0 | h0
  · rw [hva, h0, zero_smul]
  rw [hℓ ⟨a, hsR ha⟩, hℓ ⟨a', hsR ha'⟩] at h0
  have h2 : a = a' :=
    congrArg Subtype.val (S.toHomeomorph.injective (T.toHomeomorph.symm.injective (Subtype.ext h0)))
  rw [hva, h2, sub_self, smul_zero]

end TriangulationB
