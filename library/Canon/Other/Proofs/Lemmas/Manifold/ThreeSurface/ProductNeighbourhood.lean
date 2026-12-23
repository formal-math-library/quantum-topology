import Canon.Other.Proofs.Lemmas.Manifold.Bicollar
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LevelTopology
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.RetractionCoordinates

/-!
# Product neighbourhoods of smooth two-sided surfaces

A smooth retraction onto a surface cut out by a function is, together with the function, a system
of coordinates near the surface, and so gives a product neighbourhood. The surface is therefore
two-sided and properly embedded.

## Main results

* `exists_productNeighbourhood_of_retraction`: the product neighbourhood of a given retraction.
* `IsSmoothTwoSidedSurface.exists_productNeighbourhood`: the product neighbourhood.
* `IsSmoothTwoSidedSurface.isTwoSided`: the surface is two-sided.
* `IsSmoothTwoSidedSurface.isProperlyEmbeddedSurface`: it is properly embedded.
-/

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon

noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- In a chart, being with a given point on the boundary or off it is a convex condition, which a
projection that keeps the first coordinate meets. -/
theorem exists_convex_boundary_cond (e : OpenPartialHomeomorph M (EuclideanHalfSpace 3)) {z : M}
    (hz : z ∈ e.source) {P : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hP : ∀ q, P q 0 = q 0) :
    ∃ C : Set (EuclideanSpace ℝ (Fin 3)), Convex ℝ C ∧ P (e z).val ∈ C ∧
      ∀ w ∈ e.source,
        (z ∈ (𝓡∂ 3).boundary M ↔ w ∈ (𝓡∂ 3).boundary M) ↔ (e w).val ∈ C := by
  by_cases h0 : (e z).val 0 = 0
  · refine ⟨{b | b 0 = 0}, convex_hyperplane (EuclideanSpace.proj 0).isLinear 0,
      (hP _).trans h0, fun w hw => ?_⟩
    rw [mem_boundary_iff_chart_zero e hz, mem_boundary_iff_chart_zero e hw]
    simp [h0]
  · refine ⟨{b | 0 < b 0}, convex_halfSpace_gt (EuclideanSpace.proj 0).isLinear 0,
      (lt_of_le_of_ne (e z).2 (Ne.symm h0)).trans_eq (hP _).symm, fun w hw => ?_⟩
    rw [mem_boundary_iff_chart_zero e hz, mem_boundary_iff_chart_zero e hw, iff_false_left h0]
    exact ⟨fun h => lt_of_le_of_ne (e w).2 (Ne.symm h), fun h => ne_of_gt h⟩

/-- A smooth two-sided surface is a smooth retract of a neighbourhood, by a retraction under which
exactly the points of the boundary of the manifold go to that boundary. -/
theorem IsSmoothTwoSidedSurface.exists_retraction [T2Space M] [SigmaCompactSpace M] {S : Set M}
    (hS : IsSmoothTwoSidedSurface S) (hSc : IsCompact S) :
    ∃ (r : M → M) (N : Set M), IsRetractionOn S
      (fun z w => z ∈ (𝓡∂ 3).boundary M ↔ w ∈ (𝓡∂ 3).boundary M) r N ∧ S ⊆ N := by
  refine exists_smooth_retraction_near hSc subset_rfl fun x hx => ?_
  obtain ⟨e, he, hxe, heS⟩ := hS.exists_chart hx
  refine ⟨⟨e, coordProj 2, he, fun q => coordProj_eq_self_iff.2
    (coordProj_self 2 q), fun q hq => ?_, fun z hz =>
      (heS z hz).trans coordProj_eq_self_iff.symm, fun z hz =>
        exists_convex_boundary_cond e hz fun q => by simp [coordProj_apply]⟩, hxe⟩
  show 0 ≤ coordProj 2 q 0
  rw [coordProj_apply, if_neg (by decide)]
  exact hq

/-- A retraction onto a surface and the function cutting it out are coordinates near each point of
the surface. -/
theorem exists_normalChart {S U : Set M} {f : M → ℝ} (hU : IsOpen U)
    (hf : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f U) (hSf : S = {x ∈ U | f x = 0}) {r : M → M}
    {N : Set M} (h : IsRetractionOn S
      (fun z w => z ∈ (𝓡∂ 3).boundary M ↔ w ∈ (𝓡∂ 3).boundary M) r N)
    {s : M} (hs : s ∈ S) (hsN : s ∈ N)
    (hreg : ∃ v : EuclideanSpace ℝ (Fin 3), (s ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f s v ≠ (0 : ℝ)) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M, ∃ c ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M,
      s ∈ c.source ∧ c.source ⊆ U ∩ N ∧ MapsTo r c.source e.source ∧
      (∀ z ∈ e.source, z ∈ S ↔ coordProj 2 (e z).val = (e z).val) ∧
      ∀ y ∈ c.source,
        (c y).val =
          coordProj 2 (e (r y)).val + f y • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  subst hSf
  obtain ⟨e, he, hse, hsub, hef⟩ := exists_levelChart hU hf hs.1 hreg
  have heS : ∀ z ∈ e.source, z ∈ {x ∈ U | f x = 0} ↔ coordProj 2 (e z).val = (e z).val :=
    fun z hz => by
      rw [coordProj_eq_self_iff, hef z hz]
      exact and_iff_right (hsub hz)
  have hL : HasFDerivWithinAt (f ∘ e.symm ∘ (𝓡∂ 3).symm) (EuclideanSpace.proj (𝕜 := ℝ) 2)
      ((𝓡∂ 3).symm ⁻¹' (e.target ∩ e.symm ⁻¹' e.source) ∩ upperHalf) (e s).val := by
    refine (EuclideanSpace.proj (𝕜 := ℝ) 2).hasFDerivWithinAt.congr (fun q hq => ?_) ?_
    · show f (e.symm ((𝓡∂ 3).symm q)) = q 2
      rw [← hef _ hq.1.2, chart_symm_model_symm hq.2 hq.1.1]
    · show f (e.symm ((𝓡∂ 3).symm (e s).val)) = (e s).val 2
      rw [show (𝓡∂ 3).symm (e s).val = e s from (𝓡∂ 3).left_inv _, e.left_inv hse, hef s hse]
  have hsign : ∀ y ∈ e.source ∩ e.source ∩ N, r y ∈ e.source →
      0 ≤ (coordProj 2 (e (r y)).val + f y • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 ∧
      ((coordProj 2 (e (r y)).val + f y • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 = 0 ↔
        (e y).val 0 = 0) := by
    intro y hy hry
    have h0 : (coordProj 2 (e (r y)).val + f y • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 =
        (e (r y)).val 0 := by simp [coordProj_apply]
    rw [h0, ← mem_boundary_iff_chart_zero e hry, ← h.cond y hy.2,
      mem_boundary_iff_chart_zero e hy.1.1]
    exact ⟨(e (r y)).2, Iff.rfl⟩
  obtain ⟨c, hc, hsc, hcsub, hrc, hcoord⟩ := h.exists_chart he (coordProj 2)
    (fun q => coordProj_eq_self_iff.2 (coordProj_self 2 q))
    (fun q hq => show 0 ≤ coordProj 2 q 0 by rw [coordProj_apply, if_neg (by decide)]; exact hq)
    heS
    (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (EuclideanSpace.proj 2) (coordProj_self 2)
    (by simp)
    e.open_source (hf.mono hsub) hse hs hsN hse hL
    (fun v hv => coordProj_eq_self_iff.2 hv) hsign
  exact ⟨e, he, c, hc, hsc, fun y hy => ⟨hsub (hcsub hy).1.1, (hcsub hy).2⟩, hrc, heS, hcoord⟩

/-- A retraction onto a compact surface that keeps the boundary and the function cutting it out
are the coordinates of a product neighbourhood. -/
theorem exists_productNeighbourhood_of_retraction [T2Space M] {S U : Set M} {f : M → ℝ}
    (hS : IsCompact S) (hU : IsOpen U)
    (hf : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f U) (hSf : S = {x ∈ U | f x = 0})
    (hreg : ∀ x ∈ S, ∃ v : EuclideanSpace ℝ (Fin 3), (x ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f x v ≠ (0 : ℝ))
    {r : M → M} {N : Set M} (h : IsRetractionOn S
      (fun z w => z ∈ (𝓡∂ 3).boundary M ↔ w ∈ (𝓡∂ 3).boundary M) r N) (hSN : S ⊆ N) :
    ∃ (ε : ℝ) (c : S × Ioo (-1 : ℝ) 1 → M), 0 < ε ∧
      Topology.IsOpenEmbedding c ∧ range c ⊆ U ∩ N ∧ S ⊆ range c ∧
      (∀ s t, r (c (s, t)) = s ∧ f (c (s, t)) = ε * t) ∧
      (∀ s : S, c (s, ⟨0, by simp⟩) = s) ∧
      ∀ s t, c (s, t) ∈ (𝓡∂ 3).boundary M ↔ (s : M) ∈ (𝓡∂ 3).boundary M := by
  have hSU : ∀ x ∈ S, x ∈ U ∧ f x = 0 := fun x hx => by rw [hSf] at hx; exact hx
  obtain ⟨O, hOUN, hO, hSO, hΨ⟩ := exists_isOpenEmbedding_of_charts hS
    (hU.inter h.isOpen) (subset_inter (fun x hx => (hSU x hx).1) hSN) (J := univ)
    (h.smooth.continuousOn.mono inter_subset_right) (hf.continuousOn.mono inter_subset_left)
    (fun y hy => h.mem y hy.2) (fun _ _ => mem_univ _)
    (fun x hx => h.eq_self x ⟨hSN hx, hx⟩)
    (coordProj 2) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (EuclideanSpace.proj 2)
    (coordProj_self 2)
    (by simp)
    (fun q hq t _ => show (0 : ℝ) ≤
        (coordProj 2 q + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 by
      simpa [coordProj_apply] using hq.out)
    fun x hx => by
      obtain ⟨e, -, c, -, hxc, hcUN, hrc, heS, hc⟩ :=
        exists_normalChart hU hf hSf h hx (hSN hx) (hreg x hx)
      exact ⟨e, c, hxc, hcUN, hrc, fun z hz hzS => (heS z hz).1 hzS, hc⟩
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  have hmidΨ : ∀ x : S, ((⟨r x, h.mem _ (hSN x.2)⟩ : S), (⟨f x, mem_univ _⟩ : (univ : Set ℝ))) =
      (x, ⟨0, mem_univ _⟩) := fun x =>
    Prod.ext (Subtype.ext (h.eq_self _ ⟨hSN x.2, x.2⟩)) (Subtype.ext (hSU _ x.2).2)
  obtain ⟨ε, hε, d, hd, hdΨ⟩ := exists_band_of_isOpenEmbedding (K := Ioo (-1 : ℝ) 1)
    (mem_univ _) (fun _ _ _ => iff_of_true (mem_univ _) (mem_univ _)) (univ_inter _).symm hΨ
    fun x => ⟨⟨x, hSO x.2⟩, hmidΨ x⟩
  have hrd : ∀ p, r (d p).val = p.1 ∧ f (d p).val = ε * p.2 := fun p =>
    ⟨congrArg Subtype.val (hdΨ p).1, (hdΨ p).2⟩
  have hmid : ∀ x : S, (d (x, ⟨0, by simp⟩)).val = x := fun x => by
    have := hΨ.injective (a₁ := d (x, ⟨0, by simp⟩)) (a₂ := ⟨x, hSO x.2⟩) <| by
      refine (Prod.ext (hdΨ _).1 (Subtype.ext ((hdΨ _).2.trans ?_))).trans (hmidΨ x).symm
      exact mul_zero ε
    rw [this]
  refine ⟨ε, fun p => (d p).val, hε, hO.isOpenEmbedding_subtypeVal.comp hd, ?_, ?_,
    fun s t => hrd (s, t), hmid, fun s t => ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact hOUN (d p).2
  · exact fun x hx => ⟨_, hmid ⟨x, hx⟩⟩
  · rw [h.cond _ (hOUN (d (s, t)).2).2, (hrd (s, t)).1]

/-- A compact smooth two-sided surface has a product neighbourhood, on which the projection is a
smooth retraction and the level is a multiple of the function cutting the surface out. -/
theorem IsSmoothTwoSidedSurface.exists_productNeighbourhood_of_isCompact [T2Space M]
    [SigmaCompactSpace M] {S U : Set M} {f : M → ℝ} (hS : IsCompact S) (hU : IsOpen U)
    (hf : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f U) (hSf : S = {x ∈ U | f x = 0})
    (hreg : ∀ x ∈ S, ∃ v : EuclideanSpace ℝ (Fin 3), (x ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f x v ≠ (0 : ℝ)) :
    ∃ (ε : ℝ) (r : M → M) (c : S × Ioo (-1 : ℝ) 1 → M), 0 < ε ∧
      Topology.IsOpenEmbedding c ∧ range c ⊆ U ∧ S ⊆ range c ∧
      ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ r (range c) ∧
      (∀ s t, r (c (s, t)) = s ∧ f (c (s, t)) = ε * t) ∧
      (∀ s : S, c (s, ⟨0, by simp⟩) = s) ∧
      ∀ s t, c (s, t) ∈ (𝓡∂ 3).boundary M ↔ (s : M) ∈ (𝓡∂ 3).boundary M := by
  have hSS : IsSmoothTwoSidedSurface S := ⟨hS.isClosed, U, f, hU, hf, hSf, hreg⟩
  obtain ⟨r, N, h, hSN⟩ := hSS.exists_retraction hS
  obtain ⟨ε, c, hε, hc, hcUN, hSc, hrc, hmid, hcb⟩ :=
    exists_productNeighbourhood_of_retraction hS hU hf hSf hreg h hSN
  exact ⟨ε, r, c, hε, hc, fun y hy => (hcUN hy).1, hSc, h.smooth.mono fun y hy => (hcUN hy).2,
    hrc, hmid, hcb⟩

/-- A smooth two-sided surface in a compact manifold has a product neighbourhood, on which the
projection is a smooth retraction and the level is a multiple of the function cutting the surface
out. -/
theorem IsSmoothTwoSidedSurface.exists_productNeighbourhood [T2Space M] [CompactSpace M]
    {S U : Set M} {f : M → ℝ} (hS : IsClosed S) (hU : IsOpen U)
    (hf : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f U) (hSf : S = {x ∈ U | f x = 0})
    (hreg : ∀ x ∈ S, ∃ v : EuclideanSpace ℝ (Fin 3), (x ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f x v ≠ (0 : ℝ)) :
    ∃ (ε : ℝ) (r : M → M) (c : S × Ioo (-1 : ℝ) 1 → M), 0 < ε ∧
      Topology.IsOpenEmbedding c ∧ range c ⊆ U ∧ S ⊆ range c ∧
      ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ r (range c) ∧
      (∀ s t, r (c (s, t)) = s ∧ f (c (s, t)) = ε * t) ∧
      (∀ s : S, c (s, ⟨0, by simp⟩) = s) ∧
      ∀ s t, c (s, t) ∈ (𝓡∂ 3).boundary M ↔ (s : M) ∈ (𝓡∂ 3).boundary M :=
  exists_productNeighbourhood_of_isCompact hS.isCompact hU hf hSf hreg

/-- A smooth two-sided surface in a compact manifold is two-sided. -/
theorem IsSmoothTwoSidedSurface.isTwoSided [T2Space M] [CompactSpace M] {S : Set M}
    (hS : IsSmoothTwoSidedSurface S) : IsTwoSided S := by
  obtain ⟨hcl, U, f, hU, hf, hSf, hreg⟩ := hS
  obtain ⟨-, -, c, -, hc, -, -, -, -, hmid, -⟩ :=
    exists_productNeighbourhood hcl hU hf hSf hreg
  exact ⟨c, hc, hmid⟩

/-- A smooth two-sided surface in a compact manifold is properly embedded. -/
theorem IsSmoothTwoSidedSurface.isProperlyEmbeddedSurface [T2Space M] [CompactSpace M] {S : Set M}
    (hS : IsSmoothTwoSidedSurface S) : IsProperlyEmbeddedSurface S :=
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  ⟨hS.1, hS.isTopologicalManifoldWithBoundary, hS.boundary_eq, hS.isTwoSided.isLocallyBicollared⟩

end

end Canon
