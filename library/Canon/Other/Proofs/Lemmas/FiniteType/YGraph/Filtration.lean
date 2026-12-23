import Canon.Other.Proofs.FiniteType.HomologySphere.Filtration
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedSurgerySublink

/-!
# The Y-graph filtration decreases

An alternating sum over `d + 1` Y-graphs is the difference of two over `d` Y-graphs, one in the
manifold and one in the result of surgery on the Y-graph left out.
-/

noncomputable section

open Topology Module Set
open scoped Manifold ContDiff

namespace Canon

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : ManifoldOrientation (𝓡 3) M} {o₁ : ManifoldOrientation (𝓡 3) N}

/-- A Y-graph inside an open set is carried to a Y-graph by a map which is injective on the set
and an orientation-preserving local diffeomorphism there. -/
theorem IsYGraph.comp_of_subset {e : EuclideanSpace ℝ (Fin 3) → M} (he : IsYGraph o e)
    {U : Set M} {ψ : M → N} (hU : e '' yGraphDomain ⊆ U) (hinj : InjOn ψ U)
    (hψ : ∀ p ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ p)
    (ho : ∀ p ∈ U, PreservesOrientationAt o o₁ ψ p) : IsYGraph o₁ (ψ ∘ e) where
  isOpenEmbedding := by
    have hloc : IsLocalHomeomorphOn ψ U :=
      IsLocalDiffeomorphOn.isLocalHomeomorphOn (I := 𝓡 3) (J := 𝓡 3) (n := ∞) fun p => hψ p p.2
    refine .of_continuous_injective_isOpenMap
      (hloc.continuousOn.comp_continuous he.isOpenEmbedding.continuous fun p => hU ⟨p, p.2, rfl⟩)
      (fun p q h => he.isOpenEmbedding.injective (hinj (hU ⟨p, p.2, rfl⟩) (hU ⟨q, q.2, rfl⟩) h))
      (isOpenMap_iff_nhds_le.2 fun p => le_of_eq ?_)
    show 𝓝 (ψ (e p)) = Filter.map (ψ ∘ fun q : yGraphDomain => e q) (𝓝 p)
    rw [← hloc.map_nhds_eq (hU ⟨p, p.2, rfl⟩), ← he.isOpenEmbedding.map_nhds_eq p,
      Filter.map_map]
  isLocalDiffeomorphAt p hp := (he.isLocalDiffeomorphAt p hp).comp _ _ (hψ _ (hU ⟨p, hp, rfl⟩))
  orientation p hp := PreservesOrientationAt.comp (ho _ (hU ⟨p, hp, rfl⟩)) (he.orientation p hp)
    ((hψ _ (hU ⟨p, hp, rfl⟩)).mdifferentiableAt (by simp))
    ((he.isLocalDiffeomorphAt p hp).mdifferentiableAt (by simp))

/-- The tubes of a surgery link of a family of Y-graphs lie in the images of the handlebody. -/
theorem IsYGraphSurgeryLink.range_subset {ι : Type*} {e : ι → EuclideanSpace ℝ (Fin 3) → M}
    {τ : ι × Bool × Fin 3 → Circle × ℂ → M} (h : IsYGraphSurgeryLink o e τ) (c : ι × Bool × Fin 3) :
    range (τ c) ⊆ e c.1 '' yGraphDomain := by
  obtain ⟨-, θ, hθ, hτ⟩ := h
  obtain ⟨i, c⟩ := c
  rw [hτ i c, range_comp]
  exact image_mono (hθ.1 c).2

variable {R : Type} [CommRing R]

/-- An alternating sum over the subsets of `Fin (d + 1)`, split by membership of `0`. -/
theorem surgeryAlternatingSum_succ {d : ℕ} (N : Finset (Fin (d + 1)) → OrientedHomologySphere) :
    surgeryAlternatingSum R N =
      surgeryAlternatingSum R (fun S => N (S.map (Fin.succEmb d))) -
        surgeryAlternatingSum R (fun S => N (insert 0 (S.map (Fin.succEmb d)))) := by
  classical
  have h0 : (0 : Fin (d + 1)) ∉ Finset.univ.image (Fin.succEmb d) := by simp
  have hu : (Finset.univ : Finset (Fin (d + 1))) =
      insert 0 (Finset.univ.image (Fin.succEmb d)) := by
    ext i
    induction i using Fin.cases <;> simp
  simp only [surgeryAlternatingSum, ← Finset.powerset_univ]
  rw [hu, Finset.sum_powerset_insert h0, Finset.powerset_image,
    Finset.sum_image (Finset.image_injective (Fin.succEmb d).injective).injOn,
    Finset.sum_image (Finset.image_injective (Fin.succEmb d).injective).injOn, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun S _ => ?_
  · rw [Finset.map_eq_image, Finset.card_image_of_injective _ (Fin.succEmb d).injective]
  · rw [Finset.map_eq_image, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (Fin.succEmb d).injective, ← Finsupp.single_neg, pow_succ,
      mul_neg_one]

/-- Each step of the Y-graph filtration contains the next one. -/
theorem yGraphFiltration_succ_le (d : ℕ) : yGraphFiltration R (d + 1) ≤ yGraphFiltration R d := by
  classical
  refine Submodule.span_le.2 ?_
  rintro x ⟨M, e, τ, N, hτ, hN, rfl⟩
  rw [SetLike.mem_coe, surgeryAlternatingSum_succ]
  have hθ := hτ
  obtain ⟨he, θ, hstd, hτe⟩ := hθ
  set τ' : Fin d × Bool × Fin 3 → Circle × ℂ → M.carrier := fun c => τ (c.1.succ, c.2) with hτ'
  refine sub_mem (Submodule.subset_span ⟨M, fun i => e i.succ, τ', _,
    ⟨⟨fun i => he.yGraph i.succ, fun _ _ hij => he.disjoint ((Fin.succ_injective d).ne hij)⟩,
      θ, hstd, fun i c => hτe i.succ c⟩, fun S => ?_, rfl⟩) ?_
  · let f : {c : Fin d × Bool × Fin 3 // c.1 ∈ S} →
        {c : Fin (d + 1) × Bool × Fin 3 // c.1 ∈ S.map (Fin.succEmb d)} := fun c =>
      ⟨(c.1.1.succ, c.1.2), Finset.mem_map_of_mem _ c.2⟩
    have hf : Function.Bijective f := by
      refine ⟨fun a b h => ?_, fun ⟨⟨j, c⟩, hj⟩ => ?_⟩
      · simpa [f, Prod.ext_iff, Subtype.ext_iff] using h
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
        exact ⟨⟨(i, c), hi⟩, rfl⟩
    exact (hN _).reindex (Equiv.ofBijective f hf)
  obtain ⟨σ₁, ψ, h₁⟩ := hN {0}
  have hsub : ∀ i : Fin d, e i.succ '' yGraphDomain ⊆
      (⋃ c : {c : Fin (d + 1) × Bool × Fin 3 // c.1 ∈ ({0} : Finset (Fin (d + 1)))},
        coreCircle (τ c))ᶜ := fun i p hp hm => by
    obtain ⟨c, hc⟩ := mem_iUnion.1 hm
    have h0 : c.1.1 = 0 := Finset.mem_singleton.1 c.2
    exact disjoint_left.1 (he.disjoint (Fin.succ_ne_zero i)) hp
      (h0 ▸ hτ.range_subset c.1 (coreCircle_subset_range _ hc))
  refine Submodule.subset_span ⟨N {0}, fun i => ψ ∘ e i.succ, fun c => ψ ∘ τ' c, _,
    ⟨⟨fun i => (he.yGraph i.succ).comp_of_subset (hsub i) h₁.injOn
      (fun p hp => h₁.isLocalDiffeomorphAt hp) fun p hp => h₁.preservesOrientationAt hp, ?_⟩,
      θ, hstd, fun i c => by show ψ ∘ τ (i.succ, c) = _; rw [hτe i.succ c]; rfl⟩,
    fun S => ?_, rfl⟩
  · intro i j hij
    simp only [image_comp]
    exact disjoint_image_image fun p hp q hq h => disjoint_left.1
      (he.disjoint ((Fin.succ_injective d).ne hij)) hp (h₁.injOn (hsub i hp) (hsub j hq) h ▸ hq)
  let f : {c : Fin (d + 1) × Bool × Fin 3 // c.1 ∈ ({0} : Finset (Fin (d + 1)))} ⊕
      {c : Fin d × Bool × Fin 3 // c.1 ∈ S} →
      {c : Fin (d + 1) × Bool × Fin 3 // c.1 ∈ insert 0 (S.map (Fin.succEmb d))} :=
    Sum.elim (fun c => ⟨c.1, Finset.mem_insert.2 (.inl (Finset.mem_singleton.1 c.2))⟩)
      fun c => ⟨(c.1.1.succ, c.1.2), Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ c.2)⟩
  have hf : Function.Bijective f := by
    refine ⟨Function.Injective.sumElim (fun a b h => Subtype.ext (congrArg Subtype.val h :))
      (fun a b h => by simpa [Prod.ext_iff, Subtype.ext_iff] using h) fun a b h => ?_,
      fun ⟨⟨j, c⟩, hj⟩ => ?_⟩
    · exact Fin.succ_ne_zero b.1.1
        ((congrArg (fun c => c.1.1) h).symm.trans (Finset.mem_singleton.1 a.2))
    · rcases Finset.mem_insert.1 hj with h | h
      · exact ⟨.inl ⟨(j, c), Finset.mem_singleton.2 h⟩, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 h
        exact ⟨.inr ⟨(i, c), hi⟩, rfl⟩
  obtain ⟨σ₂, ψ₂, h₂⟩ := (hN (insert 0 (S.map (Fin.succEmb d)))).reindex (Equiv.ofBijective f hf)
  have he₂ : (fun c : {c : Fin (d + 1) × Bool × Fin 3 //
      c.1 ∈ insert 0 (S.map (Fin.succEmb d))} => τ c) ∘ Equiv.ofBijective f hf =
      Sum.elim (fun c => τ c.1) fun c : {c : Fin d × Bool × Fin 3 // c.1 ∈ S} => τ' c := by
    funext c
    cases c <;> rfl
  rw [he₂] at h₂
  obtain ⟨φ, hφ⟩ := h₁.sublink h₂
  exact ⟨_, φ, hφ⟩

/-- The Y-graph filtration decreases. -/
theorem antitone_yGraphFiltration : Antitone (yGraphFiltration R) :=
  antitone_nat_of_succ_le yGraphFiltration_succ_le

end Canon
