/-
Wide strips along disjoint arcs.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.Proofs.Remove
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.Widening

/-!
# Wide strips

Disjoint arcs of strips in an oriented surface are the half-circles of radius `3` in disjoint
embeddings of the half-plane without the origin that preserve orientation.

## Main results

* `StatementNotions.OpenModuli.exists_wideStrips`.
-/

open Set Filter Topology Function Manifold OpenClosedTFT
open scoped ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

/-- The reflection reverses the half-circle of radius `3`. -/
theorem mirror_middlePoint (t : I) : mirror (middlePoint t).1 = (middlePoint (σ t)).1 := by
  refine Subtype.ext ?_
  rw [coe_mirror]
  ext i
  fin_cases i <;> simp [mirrorPlane, middlePoint, mul_sub, Real.sin_pi_sub, Real.cos_pi_sub]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- A neighbourhood of the arc of a strip contains the half-plane without the origin. -/
theorem Strip.exists_wide (κ : Strip S) (o : Manifold.Orientation (𝓡∂ 2) S) {U : Set S}
    (hU : IsOpen U) (h : range κ.arc.1 ⊆ U) : ∃ w : EuclideanHalfSpace 2 → S,
      (∀ z, z.1 ≠ 0 → IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ w z) ∧
      (∀ z, z.1 ≠ 0 → planeOrientation.PreservesAt o w z) ∧
      (∀ z z', z.1 ≠ 0 → z'.1 ≠ 0 → w z = w z' → z = z') ∧ (∀ z, z.1 ≠ 0 → w z ∈ U) ∧
      ((∀ t, w (middlePoint t).1 = κ.arc.1 t) ∨ ∀ t, w (middlePoint t).1 = κ.arc.1 (σ t)) := by
  obtain ⟨δ, hδ, hd⟩ := κ.exists_between_disjoint hU.isClosed_compl
    (disjoint_compl_right_iff_subset.2 h)
  obtain ⟨W, hW, hWo, hWi, hWr, hW3⟩ := exists_widening hδ.1 hδ.2
  have hWa : ∀ z, z.1 ≠ 0 → W z ∈ halfAnnulus := fun z hz => by
    have := hWr z hz
    exact ⟨by linarith [this.1, hδ.2], by linarith [this.2, hδ.2]⟩
  let f : EuclideanHalfSpace 2 → S := κ.toFun ∘ toHalfAnnulus
  have hf : ∀ z ∈ halfAnnulus, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ f z := fun z hz =>
    IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorphAt_toHalfAnnulus hz) (κ.isLocalDiffeomorph _)
  have hd' : ∀ {f : EuclideanHalfSpace 2 → S} {z}, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ f z →
      MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) f z := fun h => h.mdifferentiableAt (by simp)
  have key : ∀ m : EuclideanHalfSpace 2 ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ EuclideanHalfSpace 2,
      (∀ z, ‖(m z).1‖ = ‖z.1‖) → (∀ z ∈ halfAnnulus, planeOrientation.PreservesAt o (f ∘ m) z) →
      (∀ z, z.1 ≠ 0 → IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ ((f ∘ m) ∘ W) z) ∧
      (∀ z, z.1 ≠ 0 → planeOrientation.PreservesAt o ((f ∘ m) ∘ W) z) ∧
      (∀ z z', z.1 ≠ 0 → z'.1 ≠ 0 → f (m (W z)) = f (m (W z')) → z = z') ∧
      ∀ z, z.1 ≠ 0 → f (m (W z)) ∈ U := by
    intro m hm hmo
    have hma : ∀ z, z.1 ≠ 0 → m (W z) ∈ halfAnnulus := fun z hz => by
      have := hWa z hz
      exact ⟨this.1.trans_eq (hm _).symm, (hm _).trans_lt this.2⟩
    have hfm : ∀ z, z.1 ≠ 0 → IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (f ∘ m) (W z) := fun z hz =>
      IsLocalDiffeomorphAt.comp _ _ (m.isLocalDiffeomorph _) (hf _ (hma z hz))
    refine ⟨fun z hz => IsLocalDiffeomorphAt.comp _ _ (hW z hz) (hfm z hz), fun z hz =>
      .comp (hmo _ (hWa z hz)) (hWo z hz) (hd' (hfm z hz))
        ((hW z hz).mdifferentiableAt (by simp)),
      fun z z' hz hz' h => ?_, fun z hz => ?_⟩
    · refine hWi z z' hz hz' (m.injective ?_)
      show m (W z) = m (W z')
      rw [← coe_toHalfAnnulus (hma z hz), κ.injective h, coe_toHalfAnnulus (hma z' hz')]
    · refine not_not.1 fun h => disjoint_left.1 hd (mem_image_of_mem _ ?_) h
      show ‖(toHalfAnnulus (m (W z))).1.1‖ ∈ Ioo _ _
      rw [coe_toHalfAnnulus (hma z hz), hm]
      exact hWr z hz
  have hH : IsPreconnected (halfAnnulus : Set (EuclideanHalfSpace 2)) :=
    isPreconnected_iff_preconnectedSpace.2 (inferInstanceAs (PreconnectedSpace halfAnnulus))
  have h3 : ∀ t, W (middlePoint t).1 = (middlePoint t).1 := fun t => hW3 _ (norm_middlePoint _)
  have h4 : ∀ t, f (middlePoint t).1 = κ.arc.1 t := fun t =>
    congrArg κ.toFun (Subtype.ext (coe_toHalfAnnulus (middlePoint t).2))
  rcases planeOrientation.forall_preservesAt_or_forall_neg o (n := ∞) (by simp) hH hf with h | h
  · obtain ⟨h1, h2, h5, h6⟩ := key (.refl _ _ _) (fun _ => rfl) h
    exact ⟨_, h1, h2, h5, h6, .inl fun t => (congrArg f (h3 t)).trans (h4 t)⟩
  · obtain ⟨h1, h2, h5, h6⟩ := key mirror norm_mirror fun z hz => by
      have hz' : mirror z ∈ halfAnnulus :=
        ⟨hz.1.trans_eq (norm_mirror z).symm, (norm_mirror z).trans_lt hz.2⟩
      exact .comp (Orientation.preservesAt_neg_left_iff.2 (h _ hz')) (preservesAt_mirror z)
        (hd' (hf _ hz')) (mirror.mdifferentiable (by simp) z)
    refine ⟨_, h1, h2, h5, h6, .inr fun t => ?_⟩
    rw [comp_apply, comp_apply, h3, mirror_middlePoint, h4]

/-- **Wide strips** along disjoint arcs that avoid a closed set. -/
theorem exists_wideStrips [T2Space S] {ι : Type*} [Finite ι] (o : Manifold.Orientation (𝓡∂ 2) S)
    {κ : ι → Strip S}
    (hκ : Pairwise fun i j => Disjoint (range (κ i).arc.1) (range (κ j).arc.1)) {F : Set S}
    (hF : IsClosed F) (hκF : ∀ i, Disjoint (range (κ i).arc.1) F) :
    ∃ w : ι → EuclideanHalfSpace 2 → S,
      (∀ i z, z.1 ≠ 0 → IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (w i) z) ∧
      (∀ i z, z.1 ≠ 0 → planeOrientation.PreservesAt o (w i) z) ∧
      (∀ i j z z', z.1 ≠ 0 → z'.1 ≠ 0 → w i z = w j z' → i = j ∧ z = z') ∧
      (∀ i z, z.1 ≠ 0 → w i z ∉ F) ∧
      ∀ i, (∀ t, w i (middlePoint t).1 = (κ i).arc.1 t) ∨
        ∀ t, w i (middlePoint t).1 = (κ i).arc.1 (σ t) := by
  have hK : ∀ i, IsCompact (range (κ i).arc.1) := fun i => isCompact_range (κ i).arc.1.continuous
  have h1 : Pairwise (Disjoint on fun i => 𝓝ˢ (range (κ i).arc.1)) := fun i j hij =>
    separatedNhds_iff_disjoint.1 (.of_isCompact_isCompact (hK i) (hK j) (hκ hij))
  obtain ⟨N, hN, hNd⟩ := h1.exists_mem_filter_of_disjoint
  choose w hw ho hi hU h3 using fun i => (κ i).exists_wide o (isOpen_interior.sdiff hF)
    (U := interior (N i) \ F) fun x hx =>
      ⟨subset_interior_iff_mem_nhdsSet.2 (hN i) hx, disjoint_left.1 (hκF i) hx⟩
  refine ⟨w, hw, ho, fun i j z z' hz hz' h => ?_, fun i z hz => (hU i z hz).2, h3⟩
  obtain rfl : i = j := by_contra fun hij => disjoint_left.1 (hNd hij)
    (interior_subset (hU i z hz).1) (h ▸ interior_subset (hU j z' hz').1)
  exact ⟨rfl, hi i z z' hz hz' h⟩

end StatementNotions.OpenModuli
