/-
A balanced diagram defines its sutured manifold as a product with two-handles.
-/
import Canon.Lemmas.HandleAttachment.Families
import Canon.Lemmas.Sutured.DiagramCircles
import Canon.Lemmas.Sutured.TwoHandles.Proofs.Product
import Canon.Lemmas.Sutured.TwoHandles.Tubes

/-!
# A balanced diagram defines its sutured manifold

If a balanced diagram of a sutured manifold is on a given surface with given circles, then the
sutured manifold is the product of this surface and an interval with two-handles attached along the
circles.

## Main results

* `Sutured.BalancedDiagram.IsOn.isDefinedBy`
-/

open Checks.Handles Filter Function Metric Published2 Set Topology
open scoped ContDiff Manifold unitInterval

noncomputable section

namespace Checks.Handles

open Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ}
  {Φ : closure (range D.inclusion) × Icc (-1 : ℝ) 1 → M}
  {lo up : Fin D.size → closedBall (0 : Plane) 1 × Icc (-1 : ℝ) 1 → M}

/-- The manifold is the product with all the two-handles attached. -/
theorem IsHandleSum.isAttachment (h : IsHandleSum D Φ lo up) {B : Type*} [TopologicalSpace B]
    {b : B → M} (hb : IsClosedEmbedding b) (hr : range b = range Φ) {m n : ℕ}
    {π : Fin m → Fin D.size} {ρ : Fin n → Fin D.size} (hπ : Bijective π) (hρ : Bijective ρ)
    {φ : Fin m → AttachingRegion → B} {φ' : Fin n → AttachingRegion → B} {N : Set B}
    (hN : ∀ i p, φ i p ∈ N) (hN' : ∀ j p, φ' j p ∈ N)
    (hg : ∀ i (x : sphere (0 : Plane) 1) y,
      lo (π i) (⟨x, sphere_subset_closedBall x.2⟩, lineBall y) = b (φ i (x, y)))
    (hg' : ∀ j (x : sphere (0 : Plane) 1) y,
      up (ρ j) (⟨x, sphere_subset_closedBall x.2⟩, lineBall y) = b (φ' j (x, y))) :
    HandleAttachment.IsAttachment (Fin.append φ φ') b
      (Fin.append (fun i (p : TwoHandle) => lo (π i) (p.1, lineBall p.2))
        fun j (p : TwoHandle) => up (ρ j) (p.1, lineBall p.2)) N := by
  let K : TwoHandle ≃ₜ closedBall (0 : Plane) 1 × Icc (-1 : ℝ) 1 :=
    (Homeomorph.refl _).prodCongr lineBall
  have hlo := h.areTwoHandles_lower
  have hup := h.areTwoHandles_upper
  have hsub : ∀ f : closedBall (0 : Plane) 1 × Icc (-1 : ℝ) 1 → M,
      range (fun p : TwoHandle => f (p.1, lineBall p.2)) = range f := K.surjective.range_comp
  refine HandleAttachment.isAttachment_append hb
    (fun i => (hlo.isClosedEmbedding (π i)).comp K.isClosedEmbedding)
    (fun j => (hup.isClosedEmbedding (ρ j)).comp K.isClosedEmbedding) hN hN' hg hg'
    (fun i p z he => (hlo.mem_range_iff (π i) (K p)).1 (hr.le ⟨z, he.symm⟩))
    (fun j p z he => (hup.mem_range_iff (ρ j) (K p)).1 (hr.le ⟨z, he.symm⟩)) (fun i j hij => ?_)
    (fun i j hij => ?_) (fun i j => ?_) fun y => ?_
  · simp only [hsub]
    exact hlo.disjoint fun he => hij (hπ.1 he)
  · simp only [hsub]
    exact hup.disjoint fun he => hij (hρ.1 he)
  · simp only [hsub]
    exact h.disjoint _ _
  · simp only [hsub, hr]
    rcases h.union.ge (mem_univ y) with (hy | hy) | hy
    · exact Or.inl hy
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
      obtain ⟨i, rfl⟩ := hπ.2 i
      exact Or.inr (Or.inl ⟨i, hi⟩)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hy
      obtain ⟨j, rfl⟩ := hρ.2 j
      exact Or.inr (Or.inr ⟨j, hj⟩)

end Checks.Handles

namespace Sutured.BalancedDiagram.IsOn

/-- Disjoint circles have different images. -/
theorem injective_image_range {ι X Y : Type*} {f : X → Y} (hf : Injective f) {c : ι → Circle → X}
    (hc : Pairwise fun i j => Disjoint (range (c i)) (range (c j))) :
    Injective fun i => f '' range (c i) := fun i j hij => by
  by_contra hne
  have h1 : Disjoint (range (c i)) (range (c j)) := hc hne
  rw [hf.image_injective hij, disjoint_self] at h1
  exact (range_nonempty (c j)).ne_empty h1

/-- Two injective families with the same range are the same up to the order. -/
theorem exists_bijective_of_range_eq {ι κ X : Type*} {f : ι → X} {g : κ → X} (hf : Injective f)
    (hg : Injective g) (h : range f = range g) : ∃ π : ι → κ, Bijective π ∧ ∀ i, f i = g (π i) := by
  choose π hπ using fun i => h.le ⟨i, rfl⟩
  refine ⟨π, ⟨fun i j hij => hf ?_, fun k => ?_⟩, fun i => (hπ i).symm⟩
  · rw [← hπ, ← hπ, hij]
  · obtain ⟨i, hi⟩ := h.ge ⟨k, rfl⟩
    exact ⟨i, hg ((hπ i).trans hi)⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {m n : ℕ} {oS : Manifold.Orientation (𝓡∂ 2) S}
  {α : Fin m → Circle → S} {β : Fin n → Circle → S}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {e : S → M} (h : D.IsOn oS α β e)

include h

/-- The circles correspond to the lower circles. -/
theorem exists_bijective_lower
    (hα : Pairwise fun i j => Disjoint (range (α i)) (range (α j))) :
    ∃ π : Fin m → Fin D.size, Bijective π ∧
      ∀ i, e '' range (α i) = D.inclusion '' range (D.lower (π i)) :=
  exists_bijective_of_range_eq (injective_image_range h.isEmbedding.injective hα)
    (injective_image_range D.isEmbedding.injective D.lower_pairwise_disjoint) h.lower

/-- The circles correspond to the upper circles. -/
theorem exists_bijective_upper
    (hβ : Pairwise fun i j => Disjoint (range (β i)) (range (β j))) :
    ∃ π : Fin n → Fin D.size, Bijective π ∧
      ∀ j, e '' range (β j) = D.inclusion '' range (D.upper (π j)) :=
  exists_bijective_of_range_eq (injective_image_range h.isEmbedding.injective hβ)
    (injective_image_range D.isEmbedding.injective D.upper_pairwise_disjoint) h.upper

/-- **The two-handle decomposition of a balanced diagram.** -/
theorem isDefinedBy_of_disjoint [CompactSpace S]
    (hα : Pairwise fun i j => Disjoint (range (α i)) (range (α j)))
    (hβ : Pairwise fun i j => Disjoint (range (β i)) (range (β j))) : IsDefinedBy γ oS α β := by
  obtain ⟨Φ, lo, up, b, hΦ, hb, hr, hbΦ, hsm⟩ := h.exists_product
  obtain ⟨π, hπ, hπα⟩ := h.exists_bijective_lower hα
  obtain ⟨ρ, hρ, hρβ⟩ := h.exists_bijective_upper hβ
  have hend : ∀ x (t : I), (t : ℝ) = 0 ∨ (t : ℝ) = 1 → b (x, t) = Φ (h.toClosure x, stretch t) :=
    fun x t ht => hbΦ (x, t) <| Or.inl <| by
      rw [ModelWithCorners.boundary_prod]
      exact Or.inl ⟨trivial, (Manifold.mem_boundary_Icc_iff t).2 ht⟩
  have h0 : ∀ x, b (x, 0) = Φ (h.toClosure x, ⟨-1, by norm_num⟩) := fun x =>
    (hend x 0 (Or.inl rfl)).trans
      (congrArg Φ (Prod.ext rfl (Subtype.ext (by norm_num [coe_stretch]))))
  have h1 : ∀ x, b (x, 1) = Φ (h.toClosure x, ⟨1, by norm_num⟩) := fun x =>
    (hend x 1 (Or.inr rfl)).trans
      (congrArg Φ (Prod.ext rfl (Subtype.ext (by norm_num [coe_stretch]))))
  obtain ⟨tube₀, ht₀, hg₀, hR₀⟩ := hΦ.areTwoHandles_lower.exists_tubes hb hr h0 hπ (α := α)
    (fun i x => by rw [← hπα, coe_toClosure, h.isEmbedding.injective.mem_set_image])
    fun j p x he => (h.mem_interior_iff x).1 (hΦ.mem_interior_lower j p _ ((h0 x).symm.trans he))
  obtain ⟨tube₁, ht₁, hg₁, hR₁⟩ := hΦ.areTwoHandles_upper.exists_tubes hb hr h1 hρ (α := β)
    (fun i x => by rw [← hρβ, coe_toClosure, h.isEmbedding.injective.mem_set_image])
    fun j p x he => (h.mem_interior_iff x).1 (hΦ.mem_interior_upper j p _ ((h1 x).symm.trans he))
  have hsut : ∀ x, e x ∈ ⋃ i, range (γ.suture i) ↔ x ∈ (𝓡∂ 2).boundary S := fun x => by
    rw [mem_sutures_iff D, h.mem_boundary_iff]
    exact and_iff_left (IsHandleSum.height_eq_zero (h.toClosure x))
  have hmid : ∀ x (t : I), (t : ℝ) = 1 / 2 → b (x, t) = e x := fun x t ht => by
    rw [hbΦ (x, t) (Or.inr ht), show stretch t = ⟨0, by norm_num⟩ from
      Subtype.ext (by rw [coe_stretch, ht]; norm_num), hΦ.middle, coe_toClosure]
  have hside : ∀ x ∈ (𝓡∂ 2).boundary S, ∀ t, b (x, t) = Φ (h.toClosure x, stretch t) :=
    fun x hx t => hbΦ (x, t) <| Or.inl <| by
      rw [ModelWithCorners.boundary_prod]
      exact Or.inr ⟨hx, trivial⟩
  refine ⟨{
    product := b
    lowerTube := tube₀
    upperTube := tube₁
    lowerHandle := fun i p => lo (π i) (p.1, lineBall p.2)
    upperHandle := fun j p => up (ρ j) (p.1, lineBall p.2)
    isTube_lower := ht₀
    isTube_upper := ht₁
    isAttachment := ?_
    smooth := hsm
    rMinus_eq := hR₀
    rPlus_eq := hR₁
    tori_eq := D.tori_eq_empty
    annuli_eq := ?_
    sutures_eq := ?_ }⟩
  · exact hΦ.isAttachment hb hr hπ hρ (fun _ _ => Or.inl rfl) (fun _ _ => Or.inr rfl) hg₀ hg₁
  · rw [← hΦ.image_sutures]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨x, s⟩, hx, rfl⟩
      obtain ⟨x, rfl⟩ := h.toClosure.surjective x
      obtain ⟨t, rfl⟩ := stretch.surjective s
      exact ⟨(x, t), (hsut x).1 hx, hside x ((hsut x).1 hx) t⟩
    · rintro _ ⟨⟨x, t⟩, hx, rfl⟩
      exact ⟨(h.toClosure x, stretch t), (hsut x).2 hx, (hside x hx t).symm⟩
  · refine Subset.antisymm (fun y hy => ?_) ?_
    · obtain ⟨x, rfl⟩ : y ∈ range e := by
        rw [h.range_eq, mem_closure_range_inclusion]
        exact ((mem_sutures_iff D).1 hy).2
      exact ⟨(x, ⟨1 / 2, by norm_num, by norm_num⟩), ⟨(hsut x).1 hy, rfl⟩, hmid x _ rfl⟩
    · rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      rw [hmid x t ht]
      exact (hsut x).2 hx

/-- If the components of the surface of the diagram without some circles reach the boundary, so do
those of the given surface. -/
theorem reachesBoundary_of_circles [CompactSpace S] {k : ℕ} {c : Fin k → Circle → S}
    (hc : ∀ i z, (𝓡∂ 2).IsInteriorPoint (c i z)) {L : Fin D.size → Circle → D.Surface}
    (hcL : ∀ x p, e x = D.inclusion p → (x ∈ ⋃ i, range (c i) ↔ p ∈ Manifold3.circleSet L))
    (hL : ∀ p ∉ Manifold3.circleSet L,
      (closure (D.inclusion '' connectedComponentIn (Manifold3.circleSet L)ᶜ p) ∩
        (𝓡∂ 3).boundary M).Nonempty) : ReachesBoundary c := fun x hx => by
  by_cases hxb : x ∈ (𝓡∂ 2).boundary S
  · exact ⟨x, mem_connectedComponentIn hx, hxb⟩
  let g : D.Surface → S := fun p => h.toClosure.symm ⟨D.inclusion p, subset_closure ⟨p, rfl⟩⟩
  have hg : Continuous g := h.toClosure.symm.continuous.comp (D.isEmbedding.continuous.subtype_mk _)
  have heg : ∀ p, e (g p) = D.inclusion p := fun p => by
    rw [← h.coe_toClosure, h.toClosure.apply_symm_apply]
  obtain ⟨p, hp⟩ : e x ∈ range D.inclusion := by
    rw [D.range_inclusion]
    exact ⟨(h.mem_interior_iff x).2 (by rwa [← ModelWithCorners.compl_boundary]),
      IsHandleSum.height_eq_zero (h.toClosure x)⟩
  have hxp : g p = x := h.isEmbedding.injective ((heg p).trans hp)
  have hpL : p ∉ Manifold3.circleSet L := fun h1 => hx ((hcL x p hp.symm).2 h1)
  set C := connectedComponentIn (Manifold3.circleSet L)ᶜ p
  obtain ⟨y, hy, hyb⟩ := hL p hpL
  rw [show D.inclusion '' C = e '' (g '' C) by simp_rw [image_image, heg],
    (h.isEmbedding.continuous.isClosedEmbedding h.isEmbedding.injective).closure_image_eq] at hy
  obtain ⟨y, hy, rfl⟩ := hy
  rw [h.mem_boundary_iff] at hyb
  refine ⟨y, ?_, hyb⟩
  have hpre : IsPreconnected (insert y (g '' C)) :=
    (isPreconnected_connectedComponentIn.image g hg.continuousOn).subset_closure
      (subset_insert _ _) (insert_subset hy subset_closure)
  refine hpre.subset_connectedComponentIn
    (mem_insert_of_mem _ ⟨p, mem_connectedComponentIn hpL, hxp⟩)
    (insert_subset (fun hyc => ?_) ?_) (mem_insert _ _)
  · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hyc
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hc i z) hyb
  · rintro _ ⟨q, hq, rfl⟩ hmem
    exact connectedComponentIn_subset _ _ hq ((hcL _ q (heg q)).1 hmem)

/-- **A balanced diagram defines its sutured manifold.** -/
theorem isDefinedBy [T2Space S] (hS : Heegaard.IsSuturedDiagram oS α β) :
    IsDefinedBy γ oS α β ∧ m = n ∧ ReachesBoundary α ∧ ReachesBoundary β := by
  have := hS.compactSpace
  obtain ⟨π, hπ, hπα⟩ := h.exists_bijective_lower hS.disjoint_left
  obtain ⟨ρ, hρ, hρβ⟩ := h.exists_bijective_upper hS.disjoint_right
  have key : ∀ {k : ℕ} {c : Fin k → Circle → S} {L : Fin D.size → Circle → D.Surface}
      {π : Fin k → Fin D.size}, Bijective π →
      (∀ i, e '' range (c i) = D.inclusion '' range (L (π i))) →
      ∀ x p, e x = D.inclusion p → (x ∈ ⋃ i, range (c i) ↔ p ∈ Manifold3.circleSet L) := by
    intro k c L π hπ hc x p hxp
    refine ⟨fun hx => ?_, fun hp => ?_⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      have h1 := mem_image_of_mem e hi
      rw [hc, hxp, D.isEmbedding.injective.mem_set_image] at h1
      exact mem_iUnion.2 ⟨π i, h1⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hp
      obtain ⟨i, rfl⟩ := hπ.2 j
      have h1 := mem_image_of_mem D.inclusion hj
      rw [← hc, ← hxp, h.isEmbedding.injective.mem_set_image] at h1
      exact mem_iUnion.2 ⟨i, h1⟩
  refine ⟨h.isDefinedBy_of_disjoint hS.disjoint_left hS.disjoint_right, ?_,
    h.reachesBoundary_of_circles hS.isInteriorPoint_left (key hπ hπα) D.lower_reaches,
    h.reachesBoundary_of_circles hS.isInteriorPoint_right (key hρ hρβ) D.upper_reaches⟩
  have h1 := Fintype.card_of_bijective hπ
  have h2 := Fintype.card_of_bijective hρ
  simp only [Fintype.card_fin] at h1 h2
  exact h1.trans h2.symm

end Sutured.BalancedDiagram.IsOn
