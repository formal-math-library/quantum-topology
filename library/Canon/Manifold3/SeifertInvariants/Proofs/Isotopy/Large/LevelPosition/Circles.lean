import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.Large.Setting
import Canon.Lemmas.Manifold3.SeifertFibred.TubeOfFibred
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# The circles of an essential crossing

The common part of two sets that cross in essential circles is a finite family of disjoint
circles, each with a chart `(S¹ × ℝ) × ℝ` in the open set in which the two sets are the coordinate
planes: the tube of the crossing over a circle is open by invariance of domain, so each circle is
open in the common part, which is compact.

## Main results

* `Manifold3.SeifertIsotopy.exists_crossing_circles`
-/

noncomputable section

open Set Function Topology

namespace Manifold3.SeifertIsotopy

variable {M : Type} [TopologicalSpace M] [T2Space M]

/-- The product of a circle and two lines in the order of the open solid torus. -/
private def torusCoord : (Circle × ℝ) × ℝ ≃ₜ ℂ × Circle :=
  (Homeomorph.prodAssoc Circle ℝ ℝ).trans ((Homeomorph.prodComm _ _).trans
    (Complex.equivRealProdCLM.symm.toHomeomorph.prodCongr (Homeomorph.refl Circle)))

/-- The circles of an essential crossing, with their charts. -/
theorem exists_crossing_circles [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {F G O : Set M}
    (hE : IsEssentialCrossing F G O) :
    ∃ (m : ℕ) (γ : Fin m → C(Circle, M)) (ξ : Fin m → (Circle × ℝ) × ℝ → M),
      (F ∩ G = ⋃ k, range (γ k)) ∧ (Pairwise fun k l => Disjoint (range (ξ k)) (range (ξ l))) ∧
      (∀ k, IsOpenEmbedding (ξ k) ∧ range (ξ k) ⊆ O ∧ (∀ u, ξ k ((u, 0), 0) = γ k u) ∧
        (∀ q, ξ k q ∈ F ↔ q.1.2 = 0) ∧ ∀ q, ξ k q ∈ G ↔ q.2 = 0) ∧
      ∀ k, (∀ c : C(Circle, F), (∀ u, (c u : M) = γ k u) → ¬ c.Nullhomotopic) ∧
        ∀ c : C(Circle, G), (∀ u, (c u : M) = γ k u) → ¬ c.Nullhomotopic := by
  classical
  obtain ⟨C⟩ := hE.crossing
  have hN : F ∩ G ∩ O = F ∩ G := inter_eq_left.2 hE.inter_subset
  let c₀ : ℝ := (orderIsoIooNegOneOne ℝ).symm ⟨0, by simp⟩
  let σ : ℝ ≃ₜ Ioo (-1 : ℝ) 1 :=
    (Homeomorph.addRight c₀).trans (orderIsoIooNegOneOne ℝ).toHomeomorph
  have hσ0 : σ 0 = ⟨0, by simp⟩ := by
    show orderIsoIooNegOneOne ℝ (0 + c₀) = _
    rw [zero_add, OrderIso.apply_symm_apply]
  have hσ : ∀ a, (σ a : ℝ) = 0 ↔ a = 0 := fun a =>
    ⟨fun h => σ.injective (Subtype.ext (h.trans (congrArg Subtype.val hσ0).symm)),
      fun h => h ▸ congrArg Subtype.val hσ0⟩
  have hchart : ∀ γ : C(Circle, M), Injective γ → (hγ : range γ ⊆ F ∩ G) →
      ∀ u, γ u ∈ F ∩ G ∩ O := fun γ _ hγ u => hN.symm ▸ hγ (mem_range_self u)
  choose g hgi hgp hgs using hE.circle
  let ξ₀ : (p : M) → p ∈ F ∩ G → (Circle × ℝ) × ℝ → M := fun p hp x =>
    C.tube (⟨g p hp x.1.1, hchart _ (hgi p hp) (hgs p hp) x.1.1⟩, σ x.1.2, σ x.2)
  have hξe : ∀ p hp, IsOpenEmbedding (ξ₀ p hp) := fun p hp => by
    have hi : Injective (ξ₀ p hp) := fun x y h => by
      have h' := C.isOpenEmbedding_tube.injective h
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at h'
      exact Prod.ext (Prod.ext (hgi p hp h'.1) (σ.injective h'.2.1)) (σ.injective h'.2.2)
    have hc : Continuous (ξ₀ p hp) := C.isOpenEmbedding_tube.continuous.comp (by fun_prop)
    have := (isOpenEmbedding_of_injective (hc.comp torusCoord.symm.continuous)
      (hi.comp torusCoord.symm.injective)).comp torusCoord.isOpenEmbedding
    rwa [show (ξ₀ p hp ∘ torusCoord.symm) ∘ torusCoord = ξ₀ p hp from
      funext fun x => congrArg (ξ₀ p hp) (torusCoord.symm_apply_apply x)] at this
  have hξ0 : ∀ p hp u, ξ₀ p hp ((u, 0), 0) = g p hp u := fun p hp u => by
    simp only [ξ₀, hσ0]
    exact C.tube_zero _
  have hξF : ∀ p hp q, ξ₀ p hp q ∈ F ↔ q.1.2 = 0 := fun p hp q =>
    (C.tube_mem_left _ _ _).trans (hσ _)
  have hξG : ∀ p hp q, ξ₀ p hp q ∈ G ↔ q.2 = 0 := fun p hp q =>
    (C.tube_mem_right _ _ _).trans (hσ _)
  have hξN : ∀ p hp y, y ∈ range (ξ₀ p hp) → y ∈ F ∩ G → y ∈ range (g p hp) := by
    rintro p hp _ ⟨⟨⟨u, a⟩, r⟩, rfl⟩ h
    obtain rfl : a = 0 := (hξF p hp _).1 h.1
    obtain rfl : r = 0 := (hξG p hp _).1 h.2
    exact ⟨u, (hξ0 p hp u).symm⟩
  have hgξ : ∀ p hp, range (g p hp) ⊆ range (ξ₀ p hp) := fun p hp =>
    range_subset_iff.2 fun u => ⟨_, hξ0 p hp u⟩
  -- two circles with a common point are one
  have hmeet : ∀ p hp q hq, ¬ Disjoint (range (g p hp)) (range (g q hq)) →
      range (g p hp) ⊆ range (g q hq) := fun p hp q hq hpq y hy => by
    obtain ⟨z, hzp, hzq⟩ := not_disjoint_iff.1 hpq
    by_contra hyq
    obtain ⟨w, hw, hw₁, hw₂⟩ := isPreconnected_range (g p hp).continuous (range (ξ₀ q hq))
      (range (g q hq))ᶜ (hξe q hq).isOpen_range
      (isCompact_range (g q hq).continuous).isClosed.isOpen_compl
      (fun x _ => (em (x ∈ range (g q hq))).imp (fun h => hgξ q hq h) id)
      ⟨z, hzp, hgξ q hq hzq⟩ ⟨y, hy, hyq⟩
    exact hw₂ (hξN q hq w hw₁ (hgs p hp hw))
  have hNc : IsCompact (F ∩ G) := hN ▸ C.isCompact_inter
  obtain ⟨s, hs⟩ := hNc.elim_finite_subcover
    (fun p : (F ∩ G : Set M) => range (ξ₀ p p.2)) (fun p => (hξe p p.2).isOpen_range)
    fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hgξ y hy (hgp y hy)⟩
  set 𝒞 := s.image fun p : (F ∩ G : Set M) => range (g p p.2)
  have hmem : ∀ k : Fin 𝒞.card, ∃ p : (F ∩ G : Set M),
      range (g p p.2) = ((𝒞.equivFin.symm k : 𝒞) : Set M) := fun k => by
    obtain ⟨p, -, hp⟩ := Finset.mem_image.1 (𝒞.equivFin.symm k).2
    exact ⟨p, hp⟩
  choose p hp using hmem
  have hdis : ∀ k l, k ≠ l → Disjoint (range (g (p k) (p k).2)) (range (g (p l) (p l).2)) :=
    fun k l hkl => by
    by_contra h
    refine hkl (𝒞.equivFin.symm.injective (Subtype.ext ?_))
    rw [← hp, ← hp]
    exact (hmeet _ _ _ _ h).antisymm (hmeet _ _ _ _ fun h' => h h'.symm)
  refine ⟨_, fun k => g (p k) (p k).2, fun k => ξ₀ (p k) (p k).2, ?_, fun k l hkl => ?_,
    fun k => ⟨hξe _ _, range_subset_iff.2 fun _ => C.tube_mem _, hξ0 _ _, hξF _ _, hξG _ _⟩,
    fun k => ?_⟩
  · refine Subset.antisymm (fun y hy => ?_) (iUnion_subset fun k => hgs _ _)
    obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 (hs hy)
    refine mem_iUnion.2 ⟨𝒞.equivFin ⟨_, Finset.mem_image_of_mem _ hq⟩, ?_⟩
    rw [hp, Equiv.symm_apply_apply]
    exact hξN _ _ y hyq hy
  · refine disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact disjoint_left.1 (hdis k l hkl) (mem_range_self x.1.1)
      ⟨y.1.1, congrArg (fun z => (z.1 : M)) (C.isOpenEmbedding_tube.injective hy)⟩
  · let d : C(Circle, (F ∩ G : Set M)) :=
      ⟨fun u => ⟨g (p k) (p k).2 u, hgs _ _ (mem_range_self u)⟩, by fun_prop⟩
    obtain ⟨hF, hG⟩ := hE.not_nullhomotopic d
      fun u v h => hgi _ _ (congrArg Subtype.val h)
    refine ⟨fun c hc => ?_, fun c hc => ?_⟩
    · convert hF using 2
      exact ContinuousMap.ext fun u => Subtype.ext (hc u)
    · convert hG using 2
      exact ContinuousMap.ext fun u => Subtype.ext (hc u)

end Manifold3.SeifertIsotopy
