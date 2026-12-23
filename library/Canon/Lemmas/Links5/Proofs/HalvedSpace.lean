/-
The space of a halved complex as a sublevel set.
-/
import Canon.Lemmas.Links5.Proofs.SimplicialExterior
import Canon.Lemmas.Triangulation.SubadditiveRescale

/-!
# The space of a halved complex as a sublevel set

The complex `LowDimensionalTopology.halvedComplex` cuts a simplicial complex half-way between a subcomplex and
the vertices of the first subdivision off it.  Its space does not depend on where the cut is made:
it corresponds to the set of the points of the complex where a subadditive function is at most zero,
whenever that function is positive on the subcomplex and negative at the barycentres of the other
simplices.  The complex may also be drawn in another space, by a map that is linear in the
barycentric coordinates.

## Main results

* `Links5.bijOn_position`: the points of a complex correspond to the weights on the chains of its
  faces.
* `Links5.exists_homeomorph_halved`: the space of the halved complex corresponds to the sublevel
  set, and corresponding points lie in the same simplices.
-/

open Set Published5 LowDimensionalTopology TriangulationB AbstractSimplicialComplex

noncomputable section

namespace Links5

variable {V : Type*} [Fintype V] [DecidableEq V] {J L : Finset (Finset V)}

omit [Fintype V] [DecidableEq V] in
/-- The second of two bijections determines the third. -/
theorem bijOn_of_comp {X Y Z : Type*} {A : Set X} {B : Set Y} {C : Set Z} {g : X → Y} {b : Y → Z}
    {k : X → Z} (hg : BijOn g A B) (hk : BijOn k A C) (h : ∀ x ∈ A, k x = b (g x)) :
    BijOn b B C := by
  refine ⟨fun y hy => ?_, fun y hy y' hy' e => ?_, fun z hz => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hg.surjOn hy
    exact h x hx ▸ hk.mapsTo hx
  · obtain ⟨x, hx, rfl⟩ := hg.surjOn hy
    obtain ⟨x', hx', rfl⟩ := hg.surjOn hy'
    rw [hk.injOn hx hx' (by rw [h x hx, h x' hx', e])]
  · obtain ⟨x, hx, rfl⟩ := hk.surjOn hz
    exact ⟨g x, hg.mapsTo hx, (h x hx).symm⟩

variable (J) in
/-- The point of a complex whose weights on the barycentres of the faces are given. -/
def position : (Fin J.card → ℝ) →ₗ[ℝ] V → ℝ :=
  Fintype.linearCombination ℝ fun i => faceBarycentre (subdivisionFace J i)

/-- The points of a complex correspond to the weights on chains of faces. -/
theorem bijOn_position (K : AbstractSimplicialComplex V) (hJ : K.faces = J) :
    BijOn (position J) (Canon.geometricRealization (subdivisionComplex J)) K.stdRealization := by
  have h0 : ∀ t, t ∈ (derivedNeighbourhood K univ).faces ↔
      ∃ s ∈ (subdivisionComplex J).faces, s.map ⟨_, subdivisionFace_injective⟩ = t := fun t => by
    refine Iff.trans ?_ (mem_subdivision_iff (K := K.toPreAbstractSimplicialComplex) hJ t)
    refine and_congr_right fun _ => and_congr (forall₂_congr fun σ _ => and_iff_left_of_imp
      fun hσ => (K.isRelLowerSet_faces hσ).1.imp fun v hv => ⟨hv, mem_univ v⟩) ?_
    exact ⟨fun h σ hσ τ hτ _ => h σ hσ τ hτ, fun h σ hσ τ hτ => h.total hσ hτ⟩
  have h1 := bijOn_comp_closedFace _ h0
  have h2 := (injOn_linearCombination_faceBarycentre K univ).bijOn_image
  rw [image_iUnion₂] at h2
  simp only [linearCombination_image_closedFace] at h2
  rw [iUnion_convexHull_faceBarycentre] at h2
  have h3 : {y : V → ℝ | y ∈ K.stdRealization ∧ ‖univᶜ.indicator y‖ ≤ ‖univ.indicator y‖} =
      K.stdRealization := by
    refine Set.ext fun y => and_iff_left ?_
    rw [compl_univ, indicator_empty, indicator_univ]
    exact norm_zero.trans_le (norm_nonneg y)
  rw [h3] at h2
  refine bijOn_of_comp h1 h2 fun x hx => ?_
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hx
  rw [position, Fintype.linearCombination_apply, Fintype.linearCombination_apply]
  refine ((Finset.sum_map Finset.univ ⟨subdivisionFace J, subdivisionFace_injective⟩
    fun σ => x σ • faceBarycentre σ).symm.trans (Finset.sum_subset (Finset.subset_univ _)
      fun σ _ hσ => ?_)).symm
  rw [hxc.2 σ fun h => hσ ?_, zero_smul]
  obtain ⟨i, hi⟩ := exists_subdivisionFace_eq (J := J) (σ := σ)
    (Finset.mem_coe.1 (hJ ▸ (hc.2.1 σ h).1))
  exact Finset.mem_map.2 ⟨i, Finset.mem_univ i, hi⟩

omit [Fintype V] in
/-- The vertices that carry the position. -/
theorem position_ne_zero_iff {y : Fin J.card → ℝ} (hy : ∀ i, 0 ≤ y i) (v : V) :
    position J y v ≠ 0 ↔ ∃ i, y i ≠ 0 ∧ v ∈ subdivisionFace J i := by
  rw [position, Fintype.linearCombination_apply, Finset.sum_apply]
  refine (sum_ne_zero_iff fun i => mul_nonneg (hy i) ?_).trans (exists_congr fun i => ?_)
  · rw [faceBarycentre_apply]
    positivity
  · rw [mul_ne_zero_iff, faceBarycentre_apply]
    refine and_congr_right fun _ => ?_
    split_ifs with h
    · simpa [h] using Finset.card_ne_zero_of_mem h
    · simp [h]

omit [Fintype V] [DecidableEq V] in
theorem isCompact_realization : IsCompact (Canon.geometricRealization (subdivisionComplex J)) :=
  (Set.toFinite (subdivisionComplex J).faces).isCompact_biUnion fun s _ => isCompact_closedFace s

/-- The part of a complex with at most half of the weight on the simplices of `L` corresponds to
the sublevel set of a subadditive function that is positive on `L` and negative at the barycentres
of the other simplices. -/
theorem exists_homeomorph_sublevel {W : Type*} [Fintype W] (K : AbstractSimplicialComplex V)
    (hJ : K.faces = J) {Z : Set (W → ℝ)} (B : (V → ℝ) →ₗ[ℝ] W → ℝ) (hB : BijOn B K.stdRealization Z)
    {ψ : (W → ℝ) → ℝ} (hψ : Continuous ψ) (hmul : ∀ (c : ℝ) (x), 0 ≤ c → ψ (c • x) = c * ψ x)
    (hadd : ∀ x y, ψ (x + y) ≤ ψ x + ψ y)
    (hoff : ∀ σ ∈ J, σ ∉ L → ψ (B (faceBarycentre σ)) < 0)
    (hon : ∀ σ ∈ L, ∀ x ∈ closedFace σ, 0 < ψ (B x)) :
    ∃ e : ↥{y ∈ Canon.geometricRealization (subdivisionComplex J) | weightOn J L y ≤ 1 / 2} ≃ₜ
        ↥{z ∈ Z | ψ z ≤ 0},
      ∀ y, ∃ y' ∈ Canon.geometricRealization (subdivisionComplex J), (∀ i, y' i = 0 ↔ y.1 i = 0) ∧
        (e y).1 = B (position J y') := by
  let X := Canon.geometricRealization (subdivisionComplex J)
  let s : Set (Fin J.card) := {i | subdivisionFace J i ∈ L}
  let φ : (Fin J.card → ℝ) → ℝ := fun y => ψ (B (position J y))
  have hX : ∀ x ∈ X, x ∈ stdSimplex ℝ _ := fun x hx =>
    (subdivisionComplex J).realization_subset_stdSimplex hx
  have hXs : ∀ x ∈ X, ∀ y ∈ stdSimplex ℝ _, (∀ v, x v = 0 → y v = 0) → y ∈ X :=
    fun x hx y hy h => by
      obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hx
      exact mem_iUnion₂.2 ⟨t, ht, hy, fun i hi => h i (hxt.2 i hi)⟩
  have hφ : Continuous φ :=
    hψ.comp (B.continuous_on_pi.comp (position J).continuous_on_pi)
  have hzero : ∀ x ∈ X, ∀ t, weight t x = 0 → ∀ i ∈ t, x i = 0 := fun x hx t h i hi => by
    simpa [hi] using congrFun (indicator_eq_zero_of_weight (hX x hx) h) i
  have h0 : ∀ x ∈ X, weight s x = 0 → φ x < 0 := fun x hx h => by
    have h2 : ∀ i, x i ≠ 0 → x i * ψ (B (faceBarycentre (subdivisionFace J i))) < 0 := fun i hi =>
      mul_neg_of_pos_of_neg (((hX x hx).1 i).lt_of_ne' hi) (hoff _ (subdivisionFace_mem i) fun hL =>
        hi (hzero x hx s h i hL))
    have h3 : ψ 0 = 0 := by simpa using hmul 0 0 le_rfl
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! h4
      simpa [h4] using (hX x hx).2
    calc φ x = ψ (∑ i, x i • B (faceBarycentre (subdivisionFace J i))) := by
          simp [φ, position, Fintype.linearCombination_apply]
      _ ≤ ∑ i, ψ (x i • B (faceBarycentre (subdivisionFace J i))) :=
          Finset.le_sum_of_subadditive ψ h3.le hadd _ _
      _ = ∑ i, x i * ψ (B (faceBarycentre (subdivisionFace J i))) :=
          Finset.sum_congr rfl fun i _ => hmul _ _ ((hX x hx).1 i)
      _ < 0 := Finset.sum_neg' (fun i _ => by
          by_cases hi : x i = 0
          · simp [hi]
          · exact (h2 i hi).le) ⟨i, Finset.mem_univ i, h2 i hi⟩
  have h1 : ∀ x ∈ X, weight s x = 1 → 0 < φ x := fun x hx h => by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! h4
      simpa [h4] using (hX x hx).2
    obtain ⟨i, hi, hmax⟩ := (Finset.univ.filter fun i => x i ≠ 0).exists_max_image
      (fun i => (subdivisionFace J i).card) ⟨i, by simpa using hi⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hmax
    have hsub : ∀ j, x j ≠ 0 → subdivisionFace J j ⊆ subdivisionFace J i := fun j hj =>
      ((mem_realization_subdivision.1 hx).2.total (mem_image_of_mem _ hj)
        (mem_image_of_mem _ hi)).elim id fun h => (Finset.eq_of_subset_of_card_le h (hmax j hj)).ge
    have hiL : subdivisionFace J i ∈ L := by
      by_contra hiL
      have h2 := weight_add_weight_compl (s := s) (hX x hx)
      exact hi (hzero x hx sᶜ (by linarith) i hiL)
    refine hon _ hiL _ ⟨K.realization_subset_stdSimplex ((bijOn_position K hJ).mapsTo hx),
      fun v hv => ?_⟩
    by_contra hne
    obtain ⟨j, hj, hvj⟩ := (position_ne_zero_iff (hX x hx).1 v).1 hne
    exact hv (hsub j hj hvj)
  have hw : ∀ y, weightOn J L y = weight s y := fun y => by
    simp [weightOn, weight, Finset.sum_filter, Set.indicator_apply, s]
  have hA := bijOn_sublevelMap hX h0 h1 hXs hφ (fun c x hc => by simp [φ, hmul c _ hc])
    fun x y => by simpa [φ] using hadd (B (position J x)) (B (position J y))
  have hc : IsCompact {x ∈ X | φ x ≤ 0} :=
    isCompact_realization.inter_right (isClosed_le hφ continuous_const)
  obtain ⟨e₁, he₁⟩ := exists_homeomorph_of_bijOn hc (continuousOn_sublevelMap hX h0 h1 hφ) hA
  have hP : BijOn (fun y => B (position J y)) {x ∈ X | φ x ≤ 0} {z ∈ Z | ψ z ≤ 0} := by
    have := hB.comp (bijOn_position K hJ)
    refine ⟨fun x hx => ⟨this.mapsTo hx.1, hx.2⟩, this.injOn.mono fun x hx => hx.1, ?_⟩
    rintro z ⟨hz, hψz⟩
    obtain ⟨x, hx, rfl⟩ := this.surjOn hz
    exact ⟨x, ⟨hx, hψz⟩, rfl⟩
  obtain ⟨e₂, he₂⟩ := exists_homeomorph_of_bijOn hc
    (B.continuous_on_pi.comp
      (position J).continuous_on_pi).continuousOn hP
  rw [show {y ∈ Canon.geometricRealization (subdivisionComplex J) | weightOn J L y ≤ 1 / 2} =
    {x ∈ X | weight s x ≤ 1 / 2} from Set.ext fun y => by rw [mem_sep_iff, mem_sep_iff, hw]]
  refine ⟨e₁.symm.trans e₂, fun y => ⟨(e₁.symm y).1, (e₁.symm y).2.1, fun i => ?_, he₂ _⟩⟩
  rw [← sublevelMap_eq_zero_iff hX h0 h1 (e₁.symm y).2.1 (e₁.symm y).2.2, ← he₁,
    e₁.apply_symm_apply]

/-- A map without negative entries keeps the coordinates that the entries keep. -/
theorem apply_ne_zero_iff {W : Type*} (B : (V → ℝ) →ₗ[ℝ] W → ℝ)
    (hB : ∀ u w, 0 ≤ B (Pi.single u 1) w) {z : V → ℝ} (hz : ∀ u, 0 ≤ z u) (w : W) :
    B z w ≠ 0 ↔ ∃ u, z u ≠ 0 ∧ B (Pi.single u 1) w ≠ 0 := by
  have h : B z w = ∑ u, z u * B (Pi.single u 1) w := by
    conv_lhs => rw [← (Pi.basisFun ℝ V).sum_repr z]
    simp
  rw [h]
  exact (sum_ne_zero_iff fun u => mul_nonneg (hz u) (hB u w)).trans
    (exists_congr fun u => mul_ne_zero_iff)

/-- **The space of the halved complex** corresponds to the sublevel set of a subadditive
function. -/
theorem exists_homeomorph_halved {W : Type*} [Fintype W] (K : AbstractSimplicialComplex V)
    (hJ : K.faces = J) (hLJ : L ⊆ J) (hL : ∀ σ ∈ L, ∀ τ ∈ J, τ ⊆ σ → τ ∈ L) {Z : Set (W → ℝ)}
    (B : (V → ℝ) →ₗ[ℝ] W → ℝ) (hB0 : ∀ u w, 0 ≤ B (Pi.single u 1) w)
    (hB : BijOn B K.stdRealization Z)
    {ψ : (W → ℝ) → ℝ} (hψ : Continuous ψ) (hmul : ∀ (c : ℝ) (x), 0 ≤ c → ψ (c • x) = c * ψ x)
    (hadd : ∀ x y, ψ (x + y) ≤ ψ x + ψ y)
    (hoff : ∀ σ ∈ J, σ ∉ L → ψ (B (faceBarycentre σ)) < 0)
    (hon : ∀ σ ∈ L, ∀ x ∈ closedFace σ, 0 < ψ (B x)) :
    ∃ e : ↥(Canon.geometricRealization (halvedComplex J L)) ≃ₜ ↥{z ∈ Z | ψ z ≤ 0},
      ∀ (x : ↥(Canon.geometricRealization (halvedComplex J L))) (w : W), (e x).1 w ≠ 0 ↔
        ∃ v, x.1 v ≠ 0 ∧ ∃ u ∈ (halvedPair J L v).2, B (Pi.single u 1) w ≠ 0 := by
  have hne : ∀ σ ∈ J, σ.Nonempty := fun σ hσ =>
    (K.isRelLowerSet_faces (hJ.superset (Finset.mem_coe.2 hσ))).1
  obtain ⟨e, he⟩ := exists_homeomorph_sublevel (L := L) K hJ B hB hψ hmul hadd hoff hon
  have hc : IsCompact (Canon.geometricRealization (halvedComplex J L)) := (Set.toFinite
    (halvedComplex J L).faces).isCompact_biUnion fun s _ => isCompact_closedFace s
  obtain ⟨e₂, h₂⟩ := exists_homeomorph_of_bijOn hc (continuous_halvedMap J L).continuousOn
    (bijOn_halvedMap hne hLJ hL)
  refine ⟨e₂.trans e, fun x w => ?_⟩
  obtain ⟨y, hy, h0, h⟩ := he (e₂ x)
  have hy0 : ∀ i, 0 ≤ y i := ((subdivisionComplex J).realization_subset_stdSimplex hy).1
  have hp : ∀ u, 0 ≤ position J y u :=
    (K.realization_subset_stdSimplex ((bijOn_position K hJ).mapsTo hy)).1
  rw [Homeomorph.trans_apply, h, apply_ne_zero_iff B hB0 hp]
  simp only [position_ne_zero_iff hy0, ne_eq, h0, h₂]
  simp only [← ne_eq, halvedMap_ne_zero_iff x.2]
  constructor
  · rintro ⟨u, ⟨i, ⟨v, hv, hi⟩, hu⟩, hw⟩
    refine ⟨v, hv, u, ?_, hw⟩
    rcases hi with hi | hi
    · exact (halvedPair_spec v).2.2.2 (hi ▸ hu)
    · exact hi ▸ hu
  · rintro ⟨v, hv, u, hu, hw⟩
    obtain ⟨i, hi⟩ := exists_subdivisionFace_eq (halvedPair_spec v).2.1
    exact ⟨u, ⟨i, ⟨v, hv, .inr hi.symm⟩, hi ▸ hu⟩, hw⟩

end Links5
