/-
Balanced diagrams and sutured manifolds defined by sutured Heegaard diagrams.
-/
import Canon.Bridge.Proofs.Sutured.DecomposedDiagram.Transfer
import Canon.Lemmas.FurtherTheory.SuturedDiagram.Components
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Sutured.DiagramModel.Proofs.Model
import Canon.Lemmas.Sutured.TwoHandles.Proofs.OfDiagram
import Canon.Lemmas.Sutured.TwoHandles.Transported
import Canon.Lemmas.Sutured.TwoHandles.Uniqueness
import Canon.Lemmas.Sutured.TwoHandles.WrittenOut

/-!
# Balanced diagrams and products with two-handles

A sutured Heegaard diagram defines a sutured manifold `(M, γ)` when `(M, γ)` is the product of its
surface and the interval with two-handles attached along the circles.  For a diagram in general
position this holds, together with the conditions on a balanced diagram, exactly if the surface and
the circles are those of a `Sutured.BalancedDiagram` of `(M, γ)`.

## Main results

* `Sutured.exists_isOn_iff`: the comparison.
* `Sutured.IsDefinedBy.exists_diffeomorph`: the sutured manifold is unique up to diffeomorphism.
* `Sutured.exists_balancedDiagram_iff_twoHandles`: the comparison, written out.
-/

open Function Metric Set Topology Published2
open scoped ContDiff Manifold unitInterval

noncomputable section

namespace Sutured

namespace HandleDecomposition

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {m n : ℕ} {oS : Manifold.Orientation (𝓡∂ 2) S}
  {α : Fin m → Circle → S} {β : Fin n → Circle → S}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- Every component of the manifold contains a line of the product over an interior point of the
surface. -/
theorem exists_product_mem_connectedComponent (P : HandleDecomposition γ oS α β) (x : M) :
    ∃ s ∈ (𝓡∂ 2).interior S, ∀ t, P.product (s, t) ∈ connectedComponent x := by
  have hprod : ∀ p : S × I, ∃ s ∈ (𝓡∂ 2).interior S,
      ∀ t, P.product (s, t) ∈ connectedComponent (P.product p) := fun p => by
    have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
    obtain ⟨s, hs, hsi⟩ := ((𝓡∂ 2).dense_interior (M := S)).inter_open_nonempty
      (connectedComponent p.1) isOpen_connectedComponent ⟨p.1, mem_connectedComponent⟩
    refine ⟨s, hsi, fun t => ?_⟩
    refine ((isPreconnected_connectedComponent (x := p.1)).prod
      (isPreconnected_univ (α := I))).image P.product
        P.isAttachment.isClosedEmbedding_base.continuous.continuousOn |>.subset_connectedComponent
        ⟨p, ⟨mem_connectedComponent, mem_univ _⟩, rfl⟩ ⟨(s, t), ⟨hs, mem_univ _⟩, rfl⟩
  rcases P.isAttachment.union.symm.subset (mem_univ x) with ⟨p, rfl⟩ | hx
  · exact hprod p
  · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hx
    have : PreconnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
    have : PreconnectedSpace (closedBall (0 : ℝ) 1) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
    obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 2)))).2
      zero_le_one
    obtain ⟨s, hs, hst⟩ := hprod (Fin.append (fun i p => (P.lowerTube i p, (0 : I)))
      (fun j p => (P.upperTube j p, 1)) i ((⟨v, hv⟩, p.2) : AttachingRegion))
    have hc := (isPreconnected_range (P.isAttachment.isClosedEmbedding_handle i).continuous
      ).subset_connectedComponent (mem_range_self p)
        (mem_range_self (⟨v, sphere_subset_closedBall hv⟩, p.2))
    rw [P.isAttachment.glue i ⟨v, hv⟩ p.2] at hc
    exact ⟨s, hs, fun t => connectedComponent_eq hc ▸ hst t⟩

end HandleDecomposition

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {m n : ℕ} {oS : Manifold.Orientation (𝓡∂ 2) S}
  {α : Fin m → Circle → S} {β : Fin n → Circle → S}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M'] {o' : Manifold.Orientation (𝓡∂ 3) M'}
  {γ' : SuturedManifold o'}

/-- **Two sutured manifolds defined by one diagram are diffeomorphic**, if every component of the
boundary of one of them meets the annuli.  The diffeomorphism preserves the orientation and carries
the parts of the boundary onto each other, the annuli with their collars. -/
theorem HandleDecomposition.exists_diffeomorph [CompactSpace S] (P : HandleDecomposition γ oS α β)
    (P' : HandleDecomposition γ' oS α β) (hB : ∀ x ∈ (𝓡∂ 3).boundary M,
      (connectedComponentIn ((𝓡∂ 3).boundary M) x ∩ γ.annuli).Nonempty) :
    ∃ (Φ : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M') (π : Fin γ.numAnnuli → Fin γ'.numAnnuli)
      (ρ : Fin γ.numAnnuli → Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle),
      Bijective π ∧ o.Preserves o' Φ ∧ Φ '' γ.rPlus = γ'.rPlus ∧ Φ '' γ.rMinus = γ'.rMinus ∧
      Φ '' γ.annuli = γ'.annuli ∧
      ∀ i z t, |t| ≤ 5 / 4 → Φ (γ.collar i (z, t)) = γ'.collar (π i) (ρ i z, t) := by
  obtain ⟨F, hA, hP, hM, hF⟩ := P.exists_homeomorph P'
  refine SuturedManifold.exists_diffeomorph_of_homeomorph P.tori_eq P'.tori_eq hB F hA hP hM
    fun x => ?_
  obtain ⟨s, hs, hx⟩ := P.exists_product_mem_connectedComponent x
  obtain ⟨t, ht, hFt⟩ := hF s hs
  obtain ⟨hQ, hQo⟩ := P.smooth s hs t ht
  obtain ⟨hP, hPo⟩ := P'.smooth s hs t ht
  have hFt' : F ∘ P.product =ᶠ[𝓝 (s, t)] P'.product := hFt
  have hFd : IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ F (P.product (s, t)) :=
    hQ.of_comp_right (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq hP hFt'.symm)
  refine ⟨_, hx t, ?_, hFd, ?_⟩
  · exact (hQ.isInteriorPoint_iff (by simp)).1
      (((𝓡∂ 2).interior_prod (J := 𝓡∂ 1)).symm.subset
        (show (s, t) ∈ _ ×ˢ _ from ⟨hs, Icc_isInteriorPoint_interior ht⟩))
  · exact hQo.of_comp_right (hPo.congr_of_eventuallyEq hFt'.symm)
      (hFd.mdifferentiableAt (by simp)) (hQ.mdifferentiableAt (by simp))

/-- **The balanced diagrams of a sutured manifold are the sutured Heegaard diagrams that define
it.**  Let `(S, α, β)` be a sutured Heegaard diagram whose circles cross transversally.  It is the
surface and the circles of a balanced diagram of `(M, γ)` exactly if `(M, γ)` is the product
`S × I` with two-handles attached along the circles `α i × {0}` and `β j × {1}`, there are as many
circles `α i` as `β j`, and every component of the surface without the circles of one family reaches
the boundary. -/
theorem exists_isOn_iff (h : Heegaard.IsSuturedDiagram oS α β)
    (ht : ∀ i j, Manifold.Transverse (𝓡 1) (𝓡 1) (𝓡∂ 2) (α i) (β j)) :
    (∃ (D : BalancedDiagram γ) (e : S → M), D.IsOn oS α β e) ↔
      IsDefinedBy γ oS α β ∧ m = n ∧ ReachesBoundary α ∧ ReachesBoundary β := by
  have := h.compactSpace
  refine ⟨fun ⟨D, e, hD⟩ => hD.isDefinedBy h, fun ⟨⟨P⟩, hmn, hα, hβ⟩ => ?_⟩
  obtain ⟨N, _, _, _, _, _, oN, δ, D, e, hD⟩ := exists_model h ht hmn hα hβ
  obtain ⟨⟨Q⟩, -⟩ := hD.isDefinedBy h
  obtain ⟨Φ, π, ρ, hπ, ho, hP', hM', hA', hstd⟩ := Q.exists_diffeomorph P fun _ hx =>
    FurtherTheory.SuturedDiagram.connectedComponentIn_inter_annuli_nonempty D hx
  exact ⟨_, _, hD.transported Φ ho hP' hM' hA' P.tori_eq hπ.2 (fun i => (ρ i).surjective) hstd⟩

/-- **A balanced diagram defines its sutured manifold uniquely**, up to a diffeomorphism that
preserves the orientation and carries the parts of the boundary and the sutures onto each other. -/
theorem IsDefinedBy.exists_diffeomorph {α β : Fin n → Circle → S}
    (h : Heegaard.IsSuturedDiagram oS α β)
    (ht : ∀ i j, Manifold.Transverse (𝓡 1) (𝓡 1) (𝓡∂ 2) (α i) (β j)) (hα : ReachesBoundary α)
    (hβ : ReachesBoundary β) (hγ : IsDefinedBy γ oS α β) (hγ' : IsDefinedBy γ' oS α β) :
    ∃ Φ : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M', o.Preserves o' Φ ∧ Φ '' γ.rPlus = γ'.rPlus ∧
      Φ '' γ.rMinus = γ'.rMinus ∧ Φ '' γ.annuli = γ'.annuli ∧
      ∃ π : Fin γ.numAnnuli → Fin γ'.numAnnuli, Bijective π ∧
        ∀ i, Φ '' range (γ.suture i) = range (γ'.suture (π i)) := by
  have := h.compactSpace
  obtain ⟨D, -⟩ := (exists_isOn_iff h ht).2 ⟨hγ, rfl, hα, hβ⟩
  obtain ⟨P⟩ := hγ
  obtain ⟨P'⟩ := hγ'
  obtain ⟨Φ, π, ρ, hπ, ho, hP', hM', hA', hstd⟩ := P.exists_diffeomorph P' fun _ hx =>
    FurtherTheory.SuturedDiagram.connectedComponentIn_inter_annuli_nonempty D hx
  refine ⟨Φ, ho, hP', hM', hA', π, hπ, fun i => ?_⟩
  rw [← range_comp, show Φ ∘ γ.suture i = γ'.suture (π i) ∘ ρ i from
    funext fun z => hstd i z 0 (by norm_num)]
  exact (ρ i).surjective.range_comp _

/-- **The balanced diagrams of a sutured manifold, in terms of two-handles.**  A surface `S` with
circles in general position is the surface of a balanced diagram of `(M, γ)` with these circles
exactly if there are as many circles `α i` as `β j`, every component of `S` without the circles of
one family meets the boundary, and `(M, γ)` is the product `S × I` with two-handles attached along
the circles `α i × {0}` and `β j × {1}`, with the annuli `∂S × I` and the sutures `∂S × {1/2}`.
Smoothness is asked inside the product only; this determines the sutured manifold up to
diffeomorphism (`IsDefinedBy.exists_diffeomorph`). -/
theorem exists_balancedDiagram_iff_twoHandles (γ : SuturedManifold o)
    {oS : Manifold.Orientation (𝓡∂ 2) S} {α : Fin m → Circle → S} {β : Fin n → Circle → S}
    (hS : Heegaard.IsSuturedDiagram oS α β)
    (ht : ∀ i j, Manifold.Transverse (𝓡 1) (𝓡 1) (𝓡∂ 2) (α i) (β j)) :
    -- the surface and the circles are those of a balanced diagram
    (∃ (D : BalancedDiagram γ) (e : S → M), IsEmbedding e ∧ range e = closure (range D.inclusion) ∧
      (∀ x, e x ∈ (𝓡∂ 3).boundary M ↔ x ∈ (𝓡∂ 2).boundary S) ∧
      (∀ x ∈ (𝓡∂ 2).interior S, ContMDiffAt (𝓡∂ 2) (𝓡∂ 3) ∞ e x ∧
        ∃ b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
            (TangentSpace (𝓡∂ 2) x), b.orientation = oS.toFun x ∧
          IsPositiveFrame o (e x) ![D.field (e x),
            mfderiv (𝓡∂ 2) (𝓡∂ 3) e x (b (Fin.cast finrank_euclideanSpace_fin.symm 0)),
            mfderiv (𝓡∂ 2) (𝓡∂ 3) e x (b (Fin.cast finrank_euclideanSpace_fin.symm 1))]) ∧
      ((range fun i => e '' range (α i)) = range fun i => D.inclusion '' range (D.lower i)) ∧
      (range fun j => e '' range (β j)) = range fun j => D.inclusion '' range (D.upper j)) ↔
    -- the diagram is balanced
    m = n ∧ (∀ x ∉ ⋃ i, range (α i),
        (connectedComponentIn (⋃ i, range (α i))ᶜ x ∩ (𝓡∂ 2).boundary S).Nonempty) ∧
      (∀ x ∉ ⋃ j, range (β j),
        (connectedComponentIn (⋃ j, range (β j))ᶜ x ∩ (𝓡∂ 2).boundary S).Nonempty) ∧
      -- the manifold is the product with two-handles
      γ.tori = ∅ ∧ ∃ (b : S × I → M) (η : Fin m ⊕ Fin n →
          closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × closedBall (0 : ℝ) 1 → M),
        IsEmbedding b ∧ (∀ k, IsEmbedding (η k)) ∧ (range b ∪ ⋃ k, range (η k)) = univ ∧
        (Pairwise fun k l => Disjoint (range (η k)) (range (η l))) ∧
        (∀ k p, η k p ∈ range b → ‖(p.1 : EuclideanSpace ℝ (Fin 2))‖ = 1) ∧
        (∀ i, η (.inl i) '' {p | ‖(p.1 : EuclideanSpace ℝ (Fin 2))‖ = 1} ⊆
            b '' ((𝓡∂ 2).interior S ×ˢ {0}) ∧
          η (.inl i) '' {p | ‖(p.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 ∧ (p.2 : ℝ) = 0} =
            b '' (range (α i) ×ˢ {0})) ∧
        (∀ j, η (.inr j) '' {p | ‖(p.1 : EuclideanSpace ℝ (Fin 2))‖ = 1} ⊆
            b '' ((𝓡∂ 2).interior S ×ˢ {1}) ∧
          η (.inr j) '' {p | ‖(p.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 ∧ (p.2 : ℝ) = 0} =
            b '' (range (β j) ×ˢ {1})) ∧
        (∀ x ∈ (𝓡∂ 2).interior S, ∀ t ∈ Ioo (0 : I) 1,
          IsLocalDiffeomorphAt ((𝓡∂ 2).prod (𝓡∂ 1)) (𝓡∂ 3) ∞ b (x, t) ∧
            (oS.prod (Manifold.Orientation.icc 0 1)).PreservesAt o b (x, t)) ∧
        -- its sutures
        γ.rMinus = (b '' (univ ×ˢ {0}) \ ⋃ i, η (.inl i) '' {p | |(p.2 : ℝ)| < 1}) ∪
          ⋃ i, η (.inl i) '' {p | |(p.2 : ℝ)| = 1} ∧
        γ.rPlus = (b '' (univ ×ˢ {1}) \ ⋃ j, η (.inr j) '' {p | |(p.2 : ℝ)| < 1}) ∪
          ⋃ j, η (.inr j) '' {p | |(p.2 : ℝ)| = 1} ∧
        γ.annuli = b '' ((𝓡∂ 2).boundary S ×ˢ univ) ∧
        ⋃ i, range (γ.suture i) = b '' ((𝓡∂ 2).boundary S ×ˢ {t : I | (t : ℝ) = 1 / 2}) := by
  have := hS.compactSpace
  have hD : (∃ (D : BalancedDiagram γ) (e : S → M), D.IsOn oS α β e) ↔ _ := exists_isOn_iff hS ht
  rw [isDefinedBy_iff_exists_embeddings] at hD
  refine Iff.trans (exists_congr fun D => exists_congr fun e => ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ =>
    ⟨h1, h2, h3, fun x hx => (h4 x hx).1, fun x hx => (h4 x hx).2, h5, h6⟩, fun h => ⟨h.1, h.2, h.3,
      fun x hx => ⟨h.4 x hx, h.5 x hx⟩, h.6, h.7⟩⟩) (hD.trans ?_)
  exact ⟨fun ⟨h, hmn, hα, hβ⟩ => ⟨hmn, hα, hβ, h⟩, fun ⟨hmn, hα, hβ, h⟩ => ⟨h, hmn, hα, hβ⟩⟩

end Sutured
