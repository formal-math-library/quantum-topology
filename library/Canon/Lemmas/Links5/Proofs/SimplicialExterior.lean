/-
The exterior of a subcomplex in the proofs.
-/
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.Join
import Canon.Lemmas.Triangulation.Superlevel
import Canon.Published5.GridExterior

/-!
# The exterior of a subcomplex in the proofs

The exterior `Published5.simplicialExterior` of a subcomplex consists of the simplices of the second
barycentric subdivision that do not meet the subcomplex.  The proofs cut the simplices of the first
subdivision half-way between the subcomplex and the vertices off it; this is
`LowDimensionalTopology.halvedComplex`.  The two are different triangulations, with different vertices, of one
exterior: there is a homeomorphism between the two spaces that maps the part of each into every
simplex of the complex.

## Main results

* `Links5.exists_homeomorph_exterior`: the homeomorphism for every subcomplex of a finite simplicial
  complex.
-/

open Set Published5 LowDimensionalTopology TriangulationB AbstractSimplicialComplex

noncomputable section

namespace Links5

/-- A continuous bijection from a compact set onto a set is a homeomorphism. -/
theorem exists_homeomorph_of_bijOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {S : Set X} {T : Set Y} (hS : IsCompact S) {f : X → Y} (hf : ContinuousOn f S)
    (h : BijOn f S T) : ∃ e : S ≃ₜ T, ∀ x, (e x : Y) = f x := by
  have := isCompact_iff_compactSpace.1 hS
  have hc : Continuous (BijOn.equiv f h) :=
    (continuousOn_iff_continuous_domRestrict.1 hf).subtype_mk _
  exact ⟨hc.homeoOfEquivCompactToT2, fun x => rfl⟩

/-- A sum of numbers that are not negative is not zero when one of them is not zero. -/
theorem sum_ne_zero_iff {α : Type*} [Fintype α] {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    ∑ a, f a ≠ 0 ↔ ∃ a, f a ≠ 0 := by
  rw [ne_eq, Finset.sum_eq_zero_iff_of_nonneg fun a _ => hf a]
  simp

/-- Coordinates at renamed vertices. -/
theorem bijOn_comp_closedFace {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι ↪ κ)
    {F : Set (Finset ι)} {F' : Set (Finset κ)} (h : ∀ t, t ∈ F' ↔ ∃ s ∈ F, s.map f = t) :
    BijOn (fun x : κ → ℝ => x ∘ f) (⋃ t ∈ F', closedFace t) (⋃ s ∈ F, closedFace s) := by
  classical
  have hsum : ∀ {s : Finset ι} {x : κ → ℝ}, (∀ k ∉ s.map f, x k = 0) → ∑ i, x (f i) = ∑ k, x k :=
    fun {s x} hx => by
      rw [← Finset.sum_map Finset.univ f x]
      exact Finset.sum_subset (Finset.subset_univ _) fun k _ hk => hx k fun hks =>
        hk (Finset.map_subset_map.2 (Finset.subset_univ s) hks)
  refine ⟨fun x hx => ?_, fun x hx x' hx' e => ?_, fun y hy => ?_⟩
  · obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hx
    obtain ⟨s, hs, rfl⟩ := (h t).1 ht
    exact mem_iUnion₂.2 ⟨s, hs, ⟨fun i => hxt.1.1 _, (hsum hxt.2).trans hxt.1.2⟩, fun i hi =>
      hxt.2 _ fun hm => hi ((Finset.mem_map' f).1 hm)⟩
  · have h0 : ∀ {x : κ → ℝ}, x ∈ ⋃ t ∈ F', closedFace t → ∀ k ∉ range f, x k = 0 :=
      fun {x} hx k hk => by
        obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hx
        obtain ⟨s, -, rfl⟩ := (h t).1 ht
        exact hxt.2 k fun hm => by
          obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hm
          exact hk ⟨i, rfl⟩
    funext k
    by_cases hk : k ∈ range f
    · obtain ⟨i, rfl⟩ := hk
      exact congrFun e i
    · rw [h0 hx k hk, h0 hx' k hk]
  · obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hy
    have h1 : ∀ i, Function.extend f y 0 (f i) = y i := f.injective.extend_apply y 0
    have h2 : ∀ k ∉ s.map f, Function.extend f y 0 k = 0 := fun k hk => by
      by_cases hr : ∃ i, f i = k
      · obtain ⟨i, rfl⟩ := hr
        rw [h1]
        exact hys.2 i fun hi => hk (Finset.mem_map_of_mem f hi)
      · exact Function.extend_apply' _ _ _ hr
    refine ⟨Function.extend f y 0, mem_iUnion₂.2 ⟨s.map f, (h _).2 ⟨s, hs, rfl⟩, ⟨fun k => ?_, ?_⟩,
      h2⟩, funext h1⟩
    · by_cases hr : ∃ i, f i = k
      · obtain ⟨i, rfl⟩ := hr
        rw [h1]
        exact hys.1.1 i
      · exact (Function.extend_apply' y (0 : κ → ℝ) k hr).ge
    · rw [← hsum h2, ← hys.1.2]
      exact Finset.sum_congr rfl fun i _ => h1 i

variable {V : Type*} [Fintype V] [DecidableEq V] {K M : PreAbstractSimplicialComplex V}
  {J L : Finset (Finset V)}

/-- The vertices of the subdivision that are not in `L`. -/
def offPart (J L : Finset (Finset V)) : Set (Fin J.card) := {i | subdivisionFace J i ∉ L}

variable (J) in
/-- A set of vertices of the subdivision as a set of faces. -/
def faceSet : Finset (Fin J.card) ↪ Finset (Finset V) :=
  (Finset.mapEmbedding ⟨subdivisionFace J, subdivisionFace_injective⟩).toEmbedding

omit [Fintype V] [DecidableEq V] in
/-- The members of the set of faces that belongs to a set of vertices. -/
theorem mem_faceSet {s : Finset (Fin J.card)} {τ : Finset V} :
    τ ∈ faceSet J s ↔ ∃ i ∈ s, subdivisionFace J i = τ :=
  Finset.mem_map

omit [Fintype V] in
/-- The simplices of the barycentric subdivision, on numbered faces. -/
theorem mem_subdivision_iff (hJ : K.faces = J) (s : Finset (Finset V)) :
    s ∈ (DefectTQFT.barycentricSubdivision K).faces ↔
      ∃ d ∈ (subdivisionComplex J).faces, faceSet J d = s := by
  constructor
  · rintro ⟨hne, hK, hc⟩
    have hs : faceSet J (Finset.univ.filter fun i => subdivisionFace J i ∈ s) = s := by
      ext τ
      rw [mem_faceSet]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact (Finset.mem_filter.1 hi).2
      · intro hτ
        obtain ⟨i, rfl⟩ := exists_subdivisionFace_eq (J := J) (by simpa [hJ] using hK τ hτ)
        exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hτ⟩, rfl⟩
    refine ⟨_, ⟨Finset.map_nonempty.1 (hs.symm ▸ hne), hc.mono ?_⟩, hs⟩
    rintro _ ⟨i, hi, rfl⟩
    exact (Finset.mem_filter.1 hi).2
  · rintro ⟨d, ⟨hne, hc⟩, rfl⟩
    refine ⟨Finset.map_nonempty.2 hne, fun τ hτ => ?_, hc.mono fun τ hτ => ?_⟩
    · obtain ⟨i, -, rfl⟩ := mem_faceSet.1 hτ
      exact hJ ▸ subdivisionFace_mem i
    · obtain ⟨i, hi, rfl⟩ := mem_faceSet.1 hτ
      exact ⟨i, hi, rfl⟩

omit [Fintype V] in
/-- The simplices of the exterior: those of the derived neighbourhood of the vertices off `L` in
the second subdivision. -/
theorem mem_exterior_iff (hJ : K.faces = J) (hL : M.faces = L) (c : Finset (Finset (Finset V))) :
    c ∈ (simplicialExterior K M).faces ↔
      ∃ d ∈ (derivedNeighbourhood (subdivisionComplex J) (offPart J L)).faces,
        d.map (faceSet J) = c := by
  have hoff : ∀ σ ∈ (subdivisionComplex J).faces,
      faceSet J σ ∉ (DefectTQFT.barycentricSubdivision M).faces ↔ ∃ v ∈ σ, v ∈ offPart J L :=
    fun σ hσ => by
      obtain ⟨hne, -, hc⟩ := (mem_subdivision_iff hJ _).2 ⟨σ, hσ, rfl⟩
      constructor
      · intro h
        by_contra hcon
        push Not at hcon
        refine h ⟨hne, fun τ hτ => ?_, hc⟩
        obtain ⟨i, hi, rfl⟩ := mem_faceSet.1 hτ
        rw [hL]
        exact not_not.1 (hcon i hi)
      · rintro ⟨v, hv, hvL⟩ h
        refine hvL ?_
        have := h.2.1 _ (mem_faceSet.2 ⟨v, hv, rfl⟩)
        rwa [hL] at this
  constructor
  · rintro ⟨⟨hne, hK, hc⟩, hM⟩
    have hs : (Finset.univ.filter fun σ => faceSet J σ ∈ c).map (faceSet J) = c := by
      ext τ
      rw [Finset.mem_map]
      constructor
      · rintro ⟨σ, hσ, rfl⟩
        exact (Finset.mem_filter.1 hσ).2
      · intro hτ
        obtain ⟨σ, -, rfl⟩ := (mem_subdivision_iff hJ τ).1 (hK τ hτ)
        exact ⟨σ, Finset.mem_filter.2 ⟨Finset.mem_univ σ, hτ⟩, rfl⟩
    refine ⟨_, ⟨Finset.map_nonempty.1 (hs.symm ▸ hne), fun σ hσ => ?_, fun σ hσ τ hτ => ?_⟩, hs⟩
    · obtain ⟨σ', hσ', e⟩ := (mem_subdivision_iff hJ _).1 (hK _ (Finset.mem_filter.1 hσ).2)
      obtain rfl := (faceSet J).injective e
      exact ⟨hσ', (hoff _ hσ').1 (hM _ (Finset.mem_filter.1 hσ).2)⟩
    · exact (hc.total (Finset.mem_filter.1 hσ).2 (Finset.mem_filter.1 hτ).2).imp
        Finset.map_subset_map.1 Finset.map_subset_map.1
  · rintro ⟨d, ⟨hne, hd, hc⟩, rfl⟩
    refine ⟨⟨Finset.map_nonempty.2 hne, fun τ hτ => ?_, ?_⟩, fun τ hτ => ?_⟩
    · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_map.1 hτ
      exact (mem_subdivision_iff hJ _).2 ⟨σ, (hd σ hσ).1, rfl⟩
    · rintro _ h _ h' -
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_map.1 h
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_map.1 h'
      exact (hc σ hσ τ hτ).imp Finset.map_subset_map.2 Finset.map_subset_map.2
    · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_map.1 hτ
      exact (hoff σ (hd σ hσ).1).2 (hd σ hσ).2

/-- The sum of the coordinates. -/
abbrev total {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ := ∑ v, 1 * x v

/-- The sum of the coordinates is a gauge. -/
theorem isOrthantGauge_total {ι : Type*} [Fintype ι] : IsOrthantGauge (total : (ι → ℝ) → ℝ) :=
  isOrthantGauge_sum_mul (c := fun _ => 1) fun _ => one_pos

omit [Fintype V] [DecidableEq V] in
/-- The gauge map carries the half of a complex on the side of `s`, measured by one gauge, onto
the same half measured by another gauge. -/
theorem bijOn_gaugeMap (K' : AbstractSimplicialComplex (Fin J.card)) {a b : (Fin J.card → ℝ) → ℝ}
    (ha : IsOrthantGauge a) (hb : IsOrthantGauge b) (s : Set (Fin J.card)) :
    BijOn (gaugeMap a b s) {y | y ∈ K'.stdRealization ∧ a (sᶜ.indicator y) ≤ a (s.indicator y)}
      {y | y ∈ K'.stdRealization ∧ b (sᶜ.indicator y) ≤ b (s.indicator y)} := by
  have hstd : ∀ {y : Fin J.card → ℝ}, y ∈ K'.stdRealization → y ∈ stdSimplex ℝ _ := fun hy =>
    K'.realization_subset_stdSimplex hy
  have hmem : ∀ {a b : (Fin J.card → ℝ) → ℝ}, IsOrthantGauge a → IsOrthantGauge b →
      MapsTo (gaugeMap a b s) {y | y ∈ K'.stdRealization ∧ a (sᶜ.indicator y) ≤ a (s.indicator y)}
        {y | y ∈ K'.stdRealization ∧ b (sᶜ.indicator y) ≤ b (s.indicator y)} :=
    fun ha hb x hx => by
      obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hx.1
      exact ⟨mem_iUnion₂.2 ⟨t, ht, gaugeMap_mem_closedFace ha hb s hxt⟩,
        (gaugeMap_le_iff ha hb s hxt.1).2 hx.2⟩
  exact InvOn.bijOn ⟨fun x hx => gaugeMap_gaugeMap ha hb s (hstd hx.1),
    fun x hx => gaugeMap_gaugeMap hb ha s (hstd hx.1)⟩ (hmem ha hb) (hmem hb ha)

/-- The map of the exterior in the second subdivision to the first subdivision. -/
def exteriorMap (J L : Finset (Finset V)) (x : Finset (Finset V) → ℝ) : Fin J.card → ℝ :=
  gaugeMap (fun y => ‖y‖) total (offPart J L)
    (Fintype.linearCombination ℝ faceBarycentre (x ∘ faceSet J))

/-- The exterior is carried onto the part of the complex where at least half of the weight lies
off `L`. -/
theorem bijOn_exteriorMap (hJ : K.faces = J) (hL : M.faces = L) :
    BijOn (exteriorMap J L) (⋃ c ∈ (simplicialExterior K M).faces, closedFace c)
      {y ∈ Canon.geometricRealization (subdivisionComplex J) | weightOn J L y ≤ 1 / 2} := by
  have h1 := bijOn_comp_closedFace (faceSet J) (mem_exterior_iff (K := K) (M := M) hJ hL)
  have h2 := (injOn_linearCombination_faceBarycentre (subdivisionComplex J)
    (offPart J L)).bijOn_image
  rw [image_iUnion₂] at h2
  simp only [linearCombination_image_closedFace] at h2
  rw [iUnion_convexHull_faceBarycentre] at h2
  have h3 := bijOn_gaugeMap (subdivisionComplex J) isOrthantGauge_norm isOrthantGauge_total
    (offPart J L)
  have hset : {y ∈ Canon.geometricRealization (subdivisionComplex J) | weightOn J L y ≤ 1 / 2} =
      {y | y ∈ (subdivisionComplex J).stdRealization ∧
        total ((offPart J L)ᶜ.indicator y) ≤ total ((offPart J L).indicator y)} := by
    ext y
    refine and_congr_right fun hy => ?_
    have hy1 : ∑ i, y i = 1 := ((subdivisionComplex J).realization_subset_stdSimplex hy).2
    have h₁ : total ((offPart J L)ᶜ.indicator y) = weightOn J L y := by
      simp only [total, one_mul, weightOn, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : subdivisionFace J i ∈ L <;> simp [offPart, hi]
    have h₂ : total ((offPart J L).indicator y) + total ((offPart J L)ᶜ.indicator y) = 1 := by
      rw [← hy1]
      simp only [total, one_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ =>
        congrFun (Set.indicator_self_add_compl (offPart J L) y) i
    rw [h₁] at h₂ ⊢
    constructor <;> intro h <;> linarith
  rw [hset]
  exact h3.comp (h2.comp h1)

omit [Fintype V] [DecidableEq V] in
/-- The gauge map keeps the coordinates that vanish. -/
theorem gaugeMap_eq_zero_iff {a b : (Fin J.card → ℝ) → ℝ}
    (ha : IsOrthantGauge a) (hb : IsOrthantGauge b) (s : Set (Fin J.card)) {y : Fin J.card → ℝ}
    (hy : y ∈ stdSimplex ℝ _) (i : Fin J.card) : gaugeMap a b s y i = 0 ↔ y i = 0 := by
  have h0 : ∀ {a b : (Fin J.card → ℝ) → ℝ} {y : Fin J.card → ℝ}, y i = 0 → gaugeMap a b s y i = 0 :=
    fun h => by simp [gaugeMap, splitRescale_eq_zero s h]
  exact ⟨fun h => by rw [← gaugeMap_gaugeMap ha hb s hy]; exact h0 h, h0⟩

/-- The combination of barycentres given by a point of the exterior. -/
theorem linearCombination_mem_stdSimplex (hJ : K.faces = J) (hL : M.faces = L)
    {x : Finset (Finset V) → ℝ}
    (hx : x ∈ ⋃ c ∈ (simplicialExterior K M).faces, closedFace c) :
    Fintype.linearCombination ℝ faceBarycentre (x ∘ faceSet J) ∈ stdSimplex ℝ (Fin J.card) := by
  obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.1
    ((bijOn_comp_closedFace (faceSet J) (mem_exterior_iff (K := K) (M := M) hJ hL)).mapsTo hx)
  have h : Fintype.linearCombination ℝ faceBarycentre (x ∘ faceSet J) ∈
      ⋃ c ∈ (derivedNeighbourhood (subdivisionComplex J) (offPart J L)).faces,
        convexHull ℝ (faceBarycentre '' (c : Set (Finset (Fin J.card)))) :=
    mem_iUnion₂.2 ⟨d, hd, linearCombination_image_closedFace faceBarycentre d ▸
      mem_image_of_mem _ hxd⟩
  rw [iUnion_convexHull_faceBarycentre] at h
  exact (subdivisionComplex J).realization_subset_stdSimplex h.1

/-- The simplices of the first subdivision that carry a point of the exterior. -/
theorem exteriorMap_ne_zero_iff (hJ : K.faces = J) (hL : M.faces = L) {x : Finset (Finset V) → ℝ}
    (hx : x ∈ ⋃ c ∈ (simplicialExterior K M).faces, closedFace c) (i : Fin J.card) :
    exteriorMap J L x i ≠ 0 ↔ ∃ c, x c ≠ 0 ∧ subdivisionFace J i ∈ c := by
  have hy := linearCombination_mem_stdSimplex hJ hL hx
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hx
  have hx0 : ∀ d, 0 ≤ x d := hxc.1.1
  have hc0 : ∀ e, x e ≠ 0 → ∃ d, faceSet J d = e := fun e he => by
    obtain ⟨d, -, h⟩ := (mem_subdivision_iff hJ e).1
      (hc.1.2.1 e (by_contra fun h => he (hxc.2 e h)))
    exact ⟨d, h⟩
  rw [exteriorMap, ne_eq, gaugeMap_eq_zero_iff isOrthantGauge_norm isOrthantGauge_total _ hy,
    Fintype.linearCombination_apply, Finset.sum_apply]
  refine (sum_ne_zero_iff fun d => mul_nonneg (hx0 _) ?_).trans ⟨?_, ?_⟩
  · rw [faceBarycentre_apply]
    positivity
  · rintro ⟨d, hd⟩
    refine ⟨faceSet J d, left_ne_zero_of_mul hd, mem_faceSet.2 ⟨i, ?_, rfl⟩⟩
    by_contra hi
    exact right_ne_zero_of_mul hd (by rw [faceBarycentre_apply, if_neg hi])
  · rintro ⟨e, he, hi⟩
    obtain ⟨d, rfl⟩ := hc0 e he
    obtain ⟨j, hj, e⟩ := mem_faceSet.1 hi
    obtain rfl := subdivisionFace_injective e
    refine ⟨d, mul_ne_zero he ?_⟩
    rw [faceBarycentre_apply, if_pos hj]
    exact inv_ne_zero (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hj))

omit [Fintype V] in
/-- The simplices of the first subdivision that carry a point of the halved complex. -/
theorem halvedMap_ne_zero_iff {z : Fin (halvedVertices J L).card → ℝ}
    (hz : z ∈ Canon.geometricRealization (halvedComplex J L)) (i : Fin J.card) :
    halvedMap J L z i ≠ 0 ↔ ∃ v, z v ≠ 0 ∧ ((halvedPair J L v).1 = subdivisionFace J i ∨
      (halvedPair J L v).2 = subdivisionFace J i) := by
  obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.1 hz
  have hz0 : ∀ v, 0 ≤ z v := hzc.1.1
  refine (sum_ne_zero_iff fun v => mul_nonneg (mul_nonneg (hz0 v) (halvedFactor_pos v).le)
    (by split_ifs <;> norm_num)).trans (exists_congr fun v => ?_)
  rw [mul_ne_zero_iff, mul_ne_zero_iff, and_iff_left (halvedFactor_pos v).ne']
  refine and_congr_right fun _ => ?_
  by_cases h₁ : (halvedPair J L v).1 = subdivisionFace J i <;>
    by_cases h₂ : (halvedPair J L v).2 = subdivisionFace J i <;> simp [h₁, h₂]

/-- **The two exteriors are homeomorphic**, and corresponding points lie in the same simplices of
`K`. -/
theorem exists_homeomorph_exterior (hJ : K.faces = J) (hL : M.faces = L) (hLJ : L ⊆ J) :
    ∃ h : ↥(⋃ c ∈ (simplicialExterior K M).faces, closedFace c) ≃ₜ
        ↥(Canon.geometricRealization (halvedComplex J L)),
      ∀ (x : ↥(⋃ c ∈ (simplicialExterior K M).faces, closedFace c)) (σ : Finset V),
        (∀ c, x.1 c ≠ 0 → ∀ τ ∈ c, τ ⊆ σ) ↔ ∀ v, (h x).1 v ≠ 0 → (halvedPair J L v).2 ⊆ σ := by
  have hne : ∀ σ ∈ J, σ.Nonempty := fun σ hσ =>
    (K.isRelLowerSet_faces (hJ.superset (Finset.mem_coe.2 hσ))).1
  have hLd : ∀ σ ∈ L, ∀ τ ∈ J, τ ⊆ σ → τ ∈ L := fun σ hσ τ hτ h => Finset.mem_coe.1 (hL.subset
    ((M.isRelLowerSet_faces (hL.superset (Finset.mem_coe.2 hσ))).2 h (hne τ hτ)))
  have hl : Continuous fun x : Finset (Finset V) → ℝ =>
      Fintype.linearCombination ℝ faceBarycentre (x ∘ faceSet J) := by
    simp only [Fintype.linearCombination_apply, Function.comp_apply]
    exact continuous_finsetSum _ fun d _ => (continuous_apply _).smul continuous_const
  have hc : ContinuousOn (exteriorMap J L) (⋃ c ∈ (simplicialExterior K M).faces, closedFace c) :=
    (continuousOn_gaugeMap isOrthantGauge_norm isOrthantGauge_total _).comp hl.continuousOn
      fun x hx => linearCombination_mem_stdSimplex hJ hL hx
  obtain ⟨e₁, h₁⟩ := exists_homeomorph_of_bijOn ((Set.toFinite
    (simplicialExterior K M).faces).isCompact_biUnion fun s _ => isCompact_closedFace s) hc
    (bijOn_exteriorMap hJ hL)
  obtain ⟨e₂, h₂⟩ := exists_homeomorph_of_bijOn ((Set.toFinite
    (halvedComplex J L).faces).isCompact_biUnion fun s _ => isCompact_closedFace s)
    (continuous_halvedMap J L).continuousOn (bijOn_halvedMap hne hLJ hLd)
  refine ⟨e₁.trans e₂.symm, fun x σ => ?_⟩
  have hx : halvedMap J L (e₂.symm (e₁ x)).1 = exteriorMap J L x.1 := by
    rw [← h₂, e₂.apply_symm_apply, h₁]
  trans ∀ i, exteriorMap J L x.1 i ≠ 0 → subdivisionFace J i ⊆ σ
  · simp only [exteriorMap_ne_zero_iff hJ hL x.2]
    constructor
    · rintro h i ⟨c, hc, hi⟩
      exact h c hc _ hi
    · intro h c hc τ hτ
      obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 x.2
      obtain ⟨i, rfl⟩ := exists_subdivisionFace_eq (J := J) (σ := τ) (Finset.mem_coe.1
        (hJ.subset ((hs.1.2.1 c (by_contra fun h => hc (hxs.2 c h))).2.1 τ hτ)))
      exact h i ⟨c, hc, hτ⟩
  · rw [← hx]
    simp only [halvedMap_ne_zero_iff (e₂.symm (e₁ x)).2]
    constructor
    · intro h v hv
      obtain ⟨i, hi⟩ := exists_subdivisionFace_eq (halvedPair_spec v).2.1
      exact hi ▸ h i ⟨v, hv, Or.inr hi.symm⟩
    · rintro h i ⟨v, hv, hi | hi⟩
      · exact hi ▸ (halvedPair_spec v).2.2.2.trans (h v hv)
      · exact hi ▸ h v hv

end Links5
