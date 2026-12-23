/-
Normals of ribbons over an oriented surface that depend smoothly on direction and band vector.
-/
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.Objects
import Canon.Lemmas.RibbonGraph.EvalLaws.ImageFrame
import Canon.Lemmas.RibbonGraph.Surface.Generic.Push
import Canon.Lemmas.RibbonGraph.Tail.Cross

/-!
# Normals over an oriented surface

Let `M` be an oriented surface. To two independent tangent vectors of `M × ℝ`, the direction and a
band vector of a ribbon, one can add a normal such that the three are a positive frame. Over a
compact part of `M` this can be done for all pairs of vectors at once, smoothly: add up vector
products taken in finitely many charts.

## Main definitions

* `Links5.SurfaceSkein.IsSmoothAlong`: smooth vectors along a map.

## Main results

* `Links5.SurfaceSkein.exists_normal`: the normals.
-/

open Set Filter Bundle
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5.SurfaceSkein

open RibbonGraphB (liftPlane cross3 det3 dot3 outward)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (ℝ × ℝ) M] {f : F → M} {v w : F → ℝ × ℝ × ℝ} {S : Set F} {x : F}

/-- The vectors `v` of `M × ℝ` over the values of the map `f` to `M` are smooth at a point within a
set. The last number of a vector is its vertical part. -/
structure IsSmoothAlong [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] (f : F → M) (v : F → ℝ × ℝ × ℝ) (S : Set F)
    (x : F) : Prop where
  horizontal : ContMDiffWithinAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ × ℝ).tangent ∞
    (fun y => (⟨f y, ((v y).1, (v y).2.1)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M)) S x
  vertical : ContDiffWithinAt ℝ ∞ (fun y => (v y).2.2) S x

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]

/-- A vector over the point `p` read in the chart at `z`. -/
def readAt (z p : M) : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  liftPlane (tangentCoordChange 𝓘(ℝ, ℝ × ℝ) p z p)

/-- Smoothness of vectors along a map is tested in a chart. -/
theorem isSmoothAlong_iff {z : M} (hx : f x ∈ (chartAt (ℝ × ℝ) z).source) :
    IsSmoothAlong f v S x ↔ ContMDiffWithinAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ × ℝ) ∞ f S x ∧
      ContDiffWithinAt ℝ ∞ (fun y => readAt z (f y) (v y)) S x := by
  have h := (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ) (M := M)) z).contMDiffWithinAt_iff
    (IM := 𝓘(ℝ, F)) (IB := 𝓘(ℝ, ℝ × ℝ)) (n := ∞)
    (f := fun y => (⟨f y, ((v y).1, (v y).2.1)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M)) (s := S) (x₀ := x)
    (by simpa [TangentBundle.trivializationAt_source] using hx)
  have e : ∀ y, (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ) (M := M)) z
      (⟨f y, ((v y).1, (v y).2.1)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M)).2 =
        ((readAt z (f y) (v y)).1, (readAt z (f y) (v y)).2.1) := fun y => rfl
  simp only [e, contMDiffWithinAt_iff_contDiffWithinAt] at h
  constructor
  · rintro ⟨h₁, h₂⟩
    obtain ⟨h₃, h₄⟩ := h.1 h₁
    exact ⟨h₃, h₄.fst.prodMk (h₄.snd.prodMk h₂)⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨h.2 ⟨h₁, h₂.fst.prodMk h₂.snd.fst⟩, h₂.snd.snd⟩

namespace IsSmoothAlong

/-- A map along which there are smooth vectors is smooth. -/
theorem base (h : IsSmoothAlong f v S x) : ContMDiffWithinAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ × ℝ) ∞ f S x :=
  ((isSmoothAlong_iff (mem_chart_source _ (f x))).1 h).1

/-- Multiples of smooth vectors with smooth coefficients are smooth. -/
theorem smul (hv : IsSmoothAlong f v S x) {a : F → ℝ} (ha : ContDiffWithinAt ℝ ∞ a S x) :
    IsSmoothAlong f (fun y => a y • v y) S x := by
  rw [isSmoothAlong_iff (mem_chart_source _ (f x))] at hv ⊢
  exact ⟨hv.1, (ha.smul hv.2).congr (fun y _ => map_smul _ _ _) (map_smul _ _ _)⟩

/-- Sums of smooth vectors are smooth. -/
theorem sum {ι : Type*} {t : Finset ι} {v : ι → F → ℝ × ℝ × ℝ}
    (hf : ContMDiffWithinAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ × ℝ) ∞ f S x) (h : ∀ i ∈ t, IsSmoothAlong f (v i) S x) :
    IsSmoothAlong f (fun y => ∑ i ∈ t, v i y) S x := by
  simp only [isSmoothAlong_iff (mem_chart_source _ (f x))] at h ⊢
  exact ⟨hf, (ContDiffWithinAt.sum fun i hi => (h i hi).2).congr (fun y _ => map_sum _ _ _)
    (map_sum _ _ _)⟩

/-- Smoothness depends only on the vectors near the point. -/
theorem congr_of_eventuallyEq (hv : IsSmoothAlong f v S x) (h : w =ᶠ[𝓝[S] x] v) (hx : w x = v x) :
    IsSmoothAlong f w S x := by
  have key : ∀ y, w y = v y → (⟨f y, ((w y).1, (w y).2.1)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M) =
      ⟨f y, ((v y).1, (v y).2.1)⟩ := fun y hy =>
    congrArg (fun u : ℝ × ℝ × ℝ => (⟨f y, (u.1, u.2.1)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M)) hy
  exact ⟨hv.horizontal.congr_of_eventuallyEq (h.mono key) (key x hx),
    hv.vertical.congr_of_eventuallyEq (h.mono fun y hy => congrArg (fun u => u.2.2) hy)
      (congrArg (fun u => u.2.2) hx)⟩

/-- Zero vectors along a smooth map are smooth. -/
theorem zero (hf : ContMDiffWithinAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ × ℝ) ∞ f S x) :
    IsSmoothAlong f (fun _ => 0) S x :=
  (isSmoothAlong_iff (mem_chart_source _ (f x))).2 ⟨hf, by simpa using contDiffWithinAt_const⟩

end IsSmoothAlong

/-- The vector product of two vectors over the point `p`, taken in the chart at `z`. -/
def crossAt (z p : M) (a b : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  liftPlane (tangentCoordChange 𝓘(ℝ, ℝ × ℝ) z p p) (cross3 (readAt z p a) (readAt z p b))

/-- In the chart the vector product is the usual one. -/
theorem readAt_crossAt {z p : M} (hp : p ∈ (chartAt (ℝ × ℝ) z).source) (a b : ℝ × ℝ × ℝ) :
    readAt z p (crossAt z p a b) = cross3 (readAt z p a) (readAt z p b) := by
  unfold crossAt
  generalize cross3 (readAt z p a) (readAt z p b) = u
  have h := RibbonGraphB.tangentCoordChange_cancel hp (mem_chart_source (ℝ × ℝ) p) (u.1, u.2.1)
  exact Prod.ext (congrArg Prod.fst h :) (Prod.ext (congrArg Prod.snd h :) rfl)

/-- Two vectors and their vector product form a positive frame. -/
theorem det3_crossAt_pos [RibbonGraphB.IsOrientedAtlas M] {z p : M}
    (hp : p ∈ (chartAt (ℝ × ℝ) z).source) {a b : ℝ × ℝ × ℝ} (h : LinearIndependent ℝ ![a, b]) :
    0 < det3 a b (crossAt z p a b) := by
  have hdet := RibbonGraphB.det_tangentCoordChange_self_pos (x := p) rfl hp
  have h₁ := RibbonGraphB.det3_liftPlane (tangentCoordChange 𝓘(ℝ, ℝ × ℝ) p z p) a b
    (crossAt z p a b)
  refine (pos_iff_pos_of_mul_pos (h₁ ▸ ?_)).1 hdet
  refine (congrArg (det3 (readAt z p a) (readAt z p b)) (readAt_crossAt hp a b)).symm ▸
    RibbonGraphB.det3_cross3_pos ?_
  refine (LinearIndependent.pair_iff.2 fun s t hst => LinearIndependent.pair_iff.1 h s t
    (RibbonGraphB.liftPlane_injective hdet ?_))
  rw [map_add, map_smul, map_smul, map_zero]
  exact hst

/-- Vector products in a chart are smooth. -/
theorem IsSmoothAlong.cross {z : M} (hx : f x ∈ (chartAt (ℝ × ℝ) z).source)
    (hv : IsSmoothAlong f v S x) (hw : IsSmoothAlong f w S x) :
    IsSmoothAlong f (fun y => crossAt z (f y) (v y) (w y)) S x := by
  rw [isSmoothAlong_iff hx] at hv hw ⊢
  have hev : ∀ᶠ y in 𝓝[S] x, readAt z (f y) (crossAt z (f y) (v y) (w y)) =
      cross3 (readAt z (f y) (v y)) (readAt z (f y) (w y)) := by
    filter_upwards [hv.1.continuousWithinAt.preimage_mem_nhdsWithin
      ((chartAt (ℝ × ℝ) z).open_source.mem_nhds hx)] with y hy
    exact readAt_crossAt hy _ _
  refine ⟨hv.1, ContDiffWithinAt.congr_of_eventuallyEq ?_ hev (readAt_crossAt hx _ _)⟩
  have h₁ := hv.2.fst
  have h₂ := hv.2.snd.fst
  have h₃ := hv.2.snd.snd
  have h₄ := hw.2.fst
  have h₅ := hw.2.snd.fst
  have h₆ := hw.2.snd.snd
  exact ((h₂.mul h₆).sub (h₃.mul h₅)).prodMk
    (((h₃.mul h₄).sub (h₁.mul h₆)).prodMk ((h₁.mul h₅).sub (h₂.mul h₄)))

/-- The square of the length of a vector is smooth in a chart. -/
theorem IsSmoothAlong.dot {z : M} (hx : f x ∈ (chartAt (ℝ × ℝ) z).source)
    (hv : IsSmoothAlong f v S x) :
    ContDiffWithinAt ℝ ∞ (fun y => dot3 (readAt z (f y) (v y)) (readAt z (f y) (v y))) S x := by
  have h := ((isSmoothAlong_iff hx).1 hv).2
  exact ((h.fst.mul h.fst).add (h.snd.fst.mul h.snd.fst)).add (h.snd.snd.mul h.snd.snd)

/-- **Normals over an oriented surface.** Over a compact part of the surface a direction and a
vector in the band of a ribbon have a normal that completes them to a positive frame and depends
smoothly on them. Over finitely many given points the normal of a vertical ribbon is its band
vector, turned to the left or to the right. -/
theorem exists_normal [RibbonGraphB.IsOrientedAtlas M] [T2Space M] {K P : Set M} (hK : IsCompact K)
    (hP : P.Finite) (hPK : P ⊆ K) : ∃ N : M → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
      (∀ p ∈ K, ∀ a b, LinearIndependent ℝ ![a, b] → 0 < det3 a b (N p a b)) ∧
      (∀ p ∈ P, ∀ (up : Bool) (ξ : ℝ × ℝ) (r : ℝ), 0 < r →
        N p (0, 0, r * outward up) (ξ.1, ξ.2, 0) =
          ((normalOf up ξ).1, (normalOf up ξ).2, 0)) ∧
      ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → M} {v w : F → ℝ × ℝ × ℝ}
        {S : Set F} {x : F}, f x ∈ K → v x ≠ 0 → IsSmoothAlong f v S x → IsSmoothAlong f w S x →
          IsSmoothAlong f (fun y => N (f y) (v y) (w y)) S x := by
  have hbump : ∀ z : M, ∃ χ : SmoothBumpFunction 𝓘(ℝ, ℝ × ℝ) z, tsupport χ ⊆ (P \ {z})ᶜ :=
    fun z => by
      obtain ⟨χ, -, h⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, ℝ × ℝ)) z).mem_iff.1
        ((hP.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h : z ∈ P \ {z} => h.2 rfl)
      exact ⟨χ, h⟩
  choose χ' hχP using hbump
  set χ : M → M → ℝ := fun z => ⇑(χ' z)
  have hχ : ∀ z, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (χ z) := fun z => SmoothBumpFunction.contMDiff _
  have hsupp : ∀ z, tsupport (χ z) ⊆ (chartAt (ℝ × ℝ) z).source := fun z =>
    SmoothBumpFunction.tsupport_subset_chartAt_source _
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun z => {p | χ z p = 1}) fun z _ =>
    SmoothBumpFunction.eventuallyEq_one _
  have hone : ∀ p ∈ K, ∃ z ∈ t, χ z p = 1 := fun p hp => by
    obtain ⟨z, hz, hpz⟩ := mem_iUnion₂.1 (ht hp)
    exact ⟨z, hz, hpz⟩
  have hsrc : ∀ {z p}, χ z p ≠ 0 → p ∈ (chartAt (ℝ × ℝ) z).source := fun h =>
    hsupp _ (subset_tsupport _ h)
  -- the square of the length of a vector
  set G : M → ℝ × ℝ × ℝ → ℝ := fun p a => ∑ z ∈ t, χ z p * dot3 (readAt z p a) (readAt z p a)
  have hG0 : ∀ p ∈ K, ∀ a, a ≠ 0 → 0 < G p a := fun p hp a ha => by
    obtain ⟨z, hz, hpz⟩ := hone p hp
    refine Finset.sum_pos' (fun z _ => mul_nonneg (SmoothBumpFunction.nonneg _)
      (RibbonGraphB.dot3_self_nonneg _)) ⟨z, hz, ?_⟩
    rw [hpz, one_mul]
    exact RibbonGraphB.dot3_self_pos ((map_ne_zero_iff _ (RibbonGraphB.liftPlane_injective
      (RibbonGraphB.det_tangentCoordChange_self_pos rfl (hsrc (hpz ▸ one_ne_zero))))).2 ha)
  refine ⟨fun p a b => (√(G p a))⁻¹ • ∑ z ∈ t, χ z p • crossAt z p a b, fun p hp a b hab => ?_,
    fun p hp up ξ r hr => ?_, fun {F} _ _ f v w S x hx hvx hv hw => ?_⟩
  · have hsum : det3 a b ((√(G p a))⁻¹ • ∑ z ∈ t, χ z p • crossAt z p a b) =
        (√(G p a))⁻¹ * ∑ z ∈ t, χ z p * det3 a b (crossAt z p a b) := by
      refine (map_smul (RibbonGraphB.det3Last a b) _ _).trans (congrArg ((√(G p a))⁻¹ * ·) ?_)
      refine (map_sum (RibbonGraphB.det3Last a b) (fun z => χ z p • crossAt z p a b) t).trans
        (Finset.sum_congr rfl fun z _ => ?_)
      rw [map_smul]
      rfl
    rw [hsum]
    refine mul_pos (inv_pos.2 (Real.sqrt_pos.2 (hG0 p hp a (hab.ne_zero 0)))) ?_
    obtain ⟨z, hz, hpz⟩ := hone p hp
    refine Finset.sum_pos' (fun z _ => ?_) ⟨z, hz, ?_⟩
    · by_cases h : χ z p = 0
      · rw [h, zero_mul]
      · exact mul_nonneg (SmoothBumpFunction.nonneg _) (det3_crossAt_pos (hsrc h) hab).le
    · rw [hpz, one_mul]
      exact det3_crossAt_pos (hsrc (hpz ▸ one_ne_zero)) hab
  · have hz : ∀ z, χ z p ≠ 0 → z = p := fun z h => by
      by_contra hne
      exact hχP z (subset_tsupport _ h) ⟨hp, fun h' => hne h'.symm⟩
    obtain ⟨z, hzt, hpz⟩ := hone p (hPK hp)
    obtain rfl := hz z (hpz ▸ one_ne_zero)
    have hread : ∀ a, readAt z z a = a := fun a => by
      have h := tangentCoordChange_self (I := 𝓘(ℝ, ℝ × ℝ)) (x := z) (z := z) (v := (a.1, a.2.1))
        (mem_extChartAt_source z)
      exact Prod.ext (congrArg Prod.fst h :) (Prod.ext (congrArg Prod.snd h :) rfl)
    have hG' : G z (0, 0, r * outward up) = r ^ 2 := by
      refine (Finset.sum_eq_single_of_mem z hzt fun w _ hw => ?_).trans ?_
      · rw [not_not.1 fun h => hw (hz w h), zero_mul]
      · rw [hpz, one_mul, hread]
        cases up <;> simp [dot3, outward] <;> ring
    have hcross := readAt_crossAt (mem_chart_source (ℝ × ℝ) z) (0, 0, r * outward up) (ξ.1, ξ.2, 0)
    rw [hread, hread, hread] at hcross
    dsimp only
    rw [hG', Real.sqrt_sq hr.le, Finset.sum_eq_single_of_mem z hzt fun w _ hw => by
      rw [not_not.1 fun h => hw (hz w h), zero_smul], hpz, one_smul, hcross]
    cases up <;> simp [cross3, outward, normalOf, hr.ne']
  · have hf := hv.base
    have hχf : ∀ z, ContDiffWithinAt ℝ ∞ (fun y => χ z (f y)) S x := fun z =>
      contMDiffWithinAt_iff_contDiffWithinAt.1 ((hχ z).contMDiffAt.comp_contMDiffWithinAt x hf)
    have hoff : ∀ {z}, f x ∉ tsupport (χ z) → ∀ᶠ y in 𝓝[S] x, χ z (f y) = 0 := fun hz =>
      mem_of_superset (hf.continuousWithinAt.preimage_mem_nhdsWithin
        ((isClosed_tsupport _).isOpen_compl.mem_nhds hz)) fun y hy =>
          image_eq_zero_of_notMem_tsupport hy
    have hroot : ContDiffWithinAt ℝ ∞ (fun y => (√(G (f y) (v y)))⁻¹) S x := by
      refine ContDiffWithinAt.inv (ContDiffWithinAt.sqrt (ContDiffWithinAt.sum fun z _ => ?_)
        (hG0 _ hx _ hvx).ne') (Real.sqrt_pos.2 (hG0 _ hx _ hvx)).ne'
      by_cases hz : f x ∈ tsupport (χ z)
      · exact (hχf z).mul (hv.dot (hsupp z hz))
      · refine (contDiffWithinAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
          ((hoff hz).mono fun y hy => ?_) ?_
        · exact mul_eq_zero_of_left hy _
        · exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hz) _
    have hsum : IsSmoothAlong f (fun y => ∑ z ∈ t, χ z (f y) • crossAt z (f y) (v y) (w y)) S
        x := by
      refine .sum hf fun z _ => ?_
      by_cases hz : f x ∈ tsupport (χ z)
      · exact (hv.cross (hsupp z hz) hw).smul (hχf z)
      · refine (IsSmoothAlong.zero hf).congr_of_eventuallyEq ((hoff hz).mono fun y hy => ?_) ?_
        · exact smul_eq_zero_of_left hy _
        · exact smul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hz) _
    exact hsum.smul hroot

end Links5.SurfaceSkein

end
