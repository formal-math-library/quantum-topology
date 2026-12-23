/-
The data of a 3-manifold between two surfaces with its fundamental group.
-/
import Canon.Lemmas.TopManifold.Closed
import Canon.Lemmas.TopManifold.OpenCollar
import Canon.Manifold3.Fibration.Proofs.ProductEnds
import Canon.Published3.Manifold3.ProductEnds
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# Product ends

Some proofs describe a 3-manifold whose boundary and fundamental group are those of a product by
embeddings of the two ends and of the side, `Manifold3.ProductEnds`.  Officially the two ends are
subsets of the manifold, `Published3.HasProductEnds`.

The official notion asks moreover that the manifold is compact and that the ends are included by
homotopy equivalences, where the data ask for bijections on the classes of paths.  This is the only
difference: with these two conditions each notion determines the other.  Neither condition follows
from the data.

## Main results

* `Published3.Links.ProductEndData.hasProductEnds`: the official notion by the data.
* `Published3.Links.ProductEndData.exists_productEnds_iff`: the data by the official notion.
* `Published3.Links.ProductEndData.exists_not_hasProductEnds_torus`,
  `Published3.Links.ProductEndData.exists_not_hasProductEnds_layer`: data that meet one of the two
  conditions, but not the other.
-/

open Set Function Topology CategoryTheory
open scoped ContinuousMap Manifold

namespace Published3.Links.ProductEndData

/-- The inclusion of the image of an embedding is a homotopy equivalence exactly when the embedding
is one. -/
theorem exists_homotopyEquiv_range_iff {P X : Type} [TopologicalSpace P] [TopologicalSpace X]
    {i : C(P, X)} (hi : IsEmbedding i) :
    (∃ e : range i ≃ₕ X, ⇑e = ((↑) : range i → X)) ↔ ∃ e : P ≃ₕ X, ⇑e = i := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨hi.toHomeomorph.toHomotopyEquiv.trans e, funext fun x => congrFun he _⟩
  · rintro ⟨e, he⟩
    exact ⟨hi.toHomeomorph.symm.toHomotopyEquiv.trans e, funext fun x => (congrFun he _).trans
      (congrArg Subtype.val (hi.toHomeomorph.apply_symm_apply x))⟩

/-- A homotopy equivalence is bijective on the classes of paths. -/
theorem bijective_map {P X : Type} [TopologicalSpace P] [TopologicalSpace X] {i : C(P, X)}
    (hi : ∃ e : P ≃ₕ X, ⇑e = i) (x y : P) :
    Bijective fun γ : Path.Homotopic.Quotient x y => γ.map i := by
  obtain ⟨e, he⟩ := hi
  obtain rfl : e.toFun = i := DFunLike.coe_injective he
  have h : (FundamentalGroupoid.map e.toFun).IsEquivalence :=
    (FundamentalGroupoidFunctor.equivOfHomotopyEquiv e).isEquivalence_functor
  exact ⟨(FundamentalGroupoid.map e.toFun).map_injective (X := ⟨x⟩) (Y := ⟨y⟩),
    (FundamentalGroupoid.map e.toFun).map_surjective (X := ⟨x⟩) (Y := ⟨y⟩)⟩

variable {X P Q : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
  [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
  [TopologicalSpace Q] [ChartedSpace (EuclideanHalfSpace 2) Q]

/-- The boundary curves of an embedded surface, seen as a subspace, are the images of the boundary
curves of the surface. -/
theorem image_boundary_range {X : Type} [TopologicalSpace X] {b : P → X} (hb : IsEmbedding b) :
    ((↑) '' TopManifold.boundary 2 (range b) : Set X) = b '' (𝓡∂ 2).boundary P := by
  rw [← TopManifold.image_boundary hb.toHomeomorph, image_image,
    TopManifold.boundary_eq_modelBoundary]
  rfl

/-- Every point of the boundary of a manifold has a chart of the boundary in Euclidean space. -/
theorem exists_chart_boundary {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) X] (x : (𝓡∂ (n + 1)).boundary X) :
    ∃ Ψ : OpenPartialHomeomorph ((𝓡∂ (n + 1)).boundary X) (EuclideanSpace ℝ (Fin n)),
      x ∈ Ψ.source := by
  have h := TopManifold.exists_chart_boundary (n := n) (X := X)
  rw [TopManifold.boundary_eq_modelBoundary] at h
  exact h x

/-! ### From the official notion to the data -/

/-- Embedded surfaces whose images are official product ends are the ends in data of the proofs. -/
theorem exists_productEnds {b : C(P, X)} {t : C(Q, X)} (hb : IsEmbedding b) (ht : IsEmbedding t)
    (h : HasProductEnds 2 (range b) (range t)) :
    ∃ E : Manifold3.ProductEnds X P Q, E.bottom = b ∧ E.top = t := by
  obtain ⟨V, ⟨f, hf, h0, h1, rfl⟩, hV, hP, hQ⟩ := h.exists_region
  let g (p : (𝓡∂ 2).boundary P) : ((↑) '' TopManifold.boundary 2 (range b) : Set X) :=
    ⟨b p, (image_boundary_range hb).superset (mem_image_of_mem b p.2)⟩
  have hg : Surjective g := fun s => by
    obtain ⟨p, hp, e⟩ := (image_boundary_range hb).subset s.2
    exact ⟨⟨p, hp⟩, Subtype.ext e⟩
  have hgi : Injective g := fun p q h => Subtype.ext (hb.injective (congrArg Subtype.val h))
  refine ⟨{
    bottom := b
    top := t
    side := ⟨fun x => f (g x.1, x.2), hf.continuous.comp (by fun_prop)⟩
    bottom_isEmbedding := hb
    top_isEmbedding := ht
    disjoint_ends := disjoint_left.2 fun x hx hx' => by
      obtain ⟨s, rfl⟩ := h1.superset (hQ.subset ⟨hx', .inr hx⟩)
      have hs := h0 ⟨_, hP.subset ⟨hx, .inr hx'⟩⟩
      exact zero_ne_one (congrArg Prod.snd (hf.injective hs))
    side_injective := hf.injective.comp (hgi.prodMap injective_id)
    side_zero := fun p => h0 _
    range_side_one := ((hg.range_comp fun s => f (s, 1)).trans h1).trans (image_boundary_range ht)
    side_mem_bottom := fun x hx => by
      have hs := h0 ⟨_, hP.subset ⟨hx, .inl (mem_range_self _)⟩⟩
      exact (congrArg Prod.snd (hf.injective hs)).symm
    side_mem_top := fun x hx => by
      obtain ⟨s, hs⟩ := h1.superset (hQ.subset ⟨hx, .inl (mem_range_self _)⟩)
      exact (congrArg Prod.snd (hf.injective hs)).symm
    boundary_eq := by
      rw [← TopManifold.boundary_eq_modelBoundary, ← hV]
      exact congrArg (range b ∪ · ∪ range t) ((hg.prodMap surjective_id).range_comp f).symm
    bottom_bijective := bijective_map ((exists_homotopyEquiv_range_iff hb).1 h.exists_equiv_left)
    top_bijective := bijective_map ((exists_homotopyEquiv_range_iff ht).1 h.exists_equiv_right) },
    rfl, rfl⟩

/-! ### The ends of the data -/

/-- The upper end in the data of the proofs is closed, because the lower end and the side without
its upper curves are open in the boundary. -/
theorem isClosed_range_top (E : Manifold3.ProductEnds X P Q) : IsClosed (range E.top) := by
  have h0 : IsEmbedding fun p : (𝓡∂ 2).boundary P => E.bottom p :=
    E.bottom_isEmbedding.comp .subtypeVal
  let e := h0.toHomeomorph.trans (Homeomorph.setCongr
    ((image_eq_range E.bottom _).symm.trans (image_boundary_range E.bottom_isEmbedding).symm))
  have he (s) : E.bottom (e.symm s) = s := congrArg Subtype.val (e.apply_symm_apply s)
  obtain ⟨O, hO, hO'⟩ := TopManifold.exists_isOpen_inter_eq_union_collar
    (f := fun x => E.side (e.symm x.1, x.2)) (exists_chart_boundary (X := X))
    (fun x => ⟨E.bottom_isEmbedding.toHomeomorph.symm.transOpenPartialHomeomorph
      (chartAt (EuclideanHalfSpace 2) _), mem_chart_source _ _⟩) (by fun_prop)
    (E.side_injective.comp (e.symm.injective.prodMap injective_id))
    (fun s => (E.side_zero _).trans (he s)) (range_subset_iff.2 E.bottom_mem_boundary)
    (range_subset_iff.2 fun x => E.side_mem_boundary _) (by
      rintro _ ⟨hx, ⟨⟨s, r⟩, rfl⟩⟩
      obtain rfl : r = 0 := E.side_mem_bottom _ hx
      change E.side (e.symm s, 0) ∈ _
      rw [E.side_zero, he]
      exact s.2)
  convert (Brouwer.isClosed_manifoldBoundary (𝓡∂ 3) (M := X)).sdiff hO using 1
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨E.top_mem_boundary q, fun h => ?_⟩
    rcases hO'.subset ⟨E.top_mem_boundary q, h⟩ with h | ⟨y, hy, h⟩
    · exact E.disjoint_ends.notMem_of_mem_left h (mem_range_self q)
    · exact hy (E.side_mem_top _ ⟨q, h.symm⟩)
  · rintro ⟨hx, hxO⟩
    rcases E.boundary_eq.subset hx with (h | ⟨⟨p, r⟩, rfl⟩) | h
    · exact absurd (hO'.superset (.inl h)).2 hxO
    · by_cases hr : r = 1
      · subst hr
        exact image_subset_range _ _ (E.range_side_one.subset (mem_range_self p))
      · exact absurd (hO'.superset (.inr ⟨(e p, r), hr, by simp⟩)).2 hxO
    · exact h

/-- The two ends in the data of the proofs can be exchanged. -/
theorem exists_exchanged (E : Manifold3.ProductEnds X P Q) :
    ∃ E' : Manifold3.ProductEnds X Q P, E'.bottom = E.top ∧ E'.top = E.bottom := by
  have h (p : (𝓡∂ 2).boundary P) : ∃ q : (𝓡∂ 2).boundary Q, E.top q = E.side (p, 1) := by
    obtain ⟨q, hq, e⟩ := E.range_side_one.subset (mem_range_self p)
    exact ⟨⟨q, hq⟩, e⟩
  choose μ hμ using h
  have hc : Continuous μ := (E.top_isEmbedding.comp .subtypeVal).continuous_iff.2 <| by
    simp only [Function.comp_def, hμ]
    fun_prop
  have hi : Injective μ := fun p p' e =>
    congrArg Prod.fst (E.side_injective (a₁ := (p, 1)) (a₂ := (p', 1)) (by rw [← hμ, ← hμ, e]))
  have hs : Surjective μ := fun q => by
    obtain ⟨p, hp⟩ := E.range_side_one.superset (mem_image_of_mem E.top q.2)
    exact ⟨p, Subtype.ext (E.top_isEmbedding.injective ((hμ p).trans hp))⟩
  let e : (𝓡∂ 2).boundary P ≃ₜ (𝓡∂ 2).boundary Q :=
    (Equiv.ofBijective μ ⟨hi, hs⟩).toHomeomorphOfContinuousOpen hc
      (TopManifold.isOpenMap_of_injective_of_euclidean_charts exists_chart_boundary
        exists_chart_boundary hc hi)
  have he (q) : E.side (e.symm q, 1) = E.top q := by
    rw [← hμ]
    exact congrArg (fun q : (𝓡∂ 2).boundary Q => E.top q) (e.apply_symm_apply q)
  exact ⟨{
    bottom := E.top
    top := E.bottom
    side := ⟨fun x => E.side (e.symm x.1, unitInterval.symm x.2), by fun_prop⟩
    bottom_isEmbedding := E.top_isEmbedding
    top_isEmbedding := E.bottom_isEmbedding
    disjoint_ends := E.disjoint_ends.symm
    side_injective := E.side_injective.comp
      (e.symm.injective.prodMap unitInterval.symm_bijective.1)
    side_zero := fun q => by simp [he]
    range_side_one := by
      have h : (fun q => E.side (e.symm q, unitInterval.symm 1)) =
          (fun p => E.bottom p.1) ∘ e.symm :=
        funext fun q => by rw [unitInterval.symm_one, E.side_zero, comp_apply]
      refine (congrArg range h).trans ?_
      rw [e.symm.surjective.range_comp, image_eq_range]
    side_mem_bottom := fun x hx => by simpa using E.side_mem_top _ hx
    side_mem_top := fun x hx => by simpa using E.side_mem_bottom _ hx
    boundary_eq := by
      refine E.boundary_eq.trans ?_
      rw [union_comm, union_comm (range E.bottom), ← union_assoc]
      exact congrArg (range E.top ∪ · ∪ range E.bottom)
        ((e.symm.surjective.prodMap unitInterval.symm_bijective.2).range_comp E.side).symm
    bottom_bijective := E.top_bijective
    top_bijective := E.bottom_bijective }, rfl, rfl⟩

/-- The lower end in the data of the proofs is closed. -/
theorem isClosed_range_bottom (E : Manifold3.ProductEnds X P Q) : IsClosed (range E.bottom) := by
  obtain ⟨E', -, h⟩ := exists_exchanged E
  exact h ▸ isClosed_range_top E'

/-! ### The side of the data -/

/-- The boundary curves of the lower end are compact if the manifold is. -/
theorem compactSpace_boundary [CompactSpace X] (E : Manifold3.ProductEnds X P Q) :
    CompactSpace ((𝓡∂ 2).boundary P) :=
  have : CompactSpace P :=
    (IsClosedEmbedding.mk E.bottom_isEmbedding (isClosed_range_bottom E)).compactSpace
  isCompact_iff_compactSpace.1 (Brouwer.isClosed_manifoldBoundary (𝓡∂ 2)).isCompact

/-- The side fills the closure of what the ends leave of the boundary. -/
theorem range_side [CompactSpace X] [T2Space X] (E : Manifold3.ProductEnds X P Q) :
    range E.side = closure ((𝓡∂ 3).boundary X \ (range E.bottom ∪ range E.top)) := by
  have := compactSpace_boundary E
  refine subset_antisymm ?_ (closure_minimal (fun x hx => ?_)
    (isCompact_range E.side.continuous).isClosed)
  · rintro _ ⟨⟨p, r⟩, rfl⟩
    have h : r ∈ closure (Ioo (0 : unitInterval) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact ⟨r.2.1, r.2.2⟩
    refine map_mem_closure (f := fun r => E.side (p, r)) (by fun_prop) h fun r hr =>
      ⟨E.side_mem_boundary _, ?_⟩
    rintro (h | h)
    · exact hr.1.ne' (E.side_mem_bottom _ h)
    · exact hr.2.ne (E.side_mem_top _ h)
  · rcases E.boundary_eq.subset hx.1 with (h | h) | h
    · exact absurd (.inl h) hx.2
    · exact h
    · exact absurd (.inr h) hx.2

/-- A homeomorphism of a cylinder over a 1-manifold that fixes one end maps the other to itself. -/
theorem snd_eq_iff {S : Type*} [TopologicalSpace S]
    (hS : ∀ s : S, ∃ Ψ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 1)), s ∈ Ψ.source)
    (θ : S × unitInterval ≃ₜ S × unitInterval) (h0 : ∀ s, θ (s, 0) = (s, 0))
    (x : S × unitInterval) : ((θ x).2 = 0 ↔ x.2 = 0) ∧ ((θ x).2 = 1 ↔ x.2 = 1) := by
  have h (x : S × unitInterval) :
      x ∈ TopManifold.boundary 2 (S × unitInterval) ↔ x.2 = 0 ∨ x.2 = 1 := by
    have := TopManifold.mem_boundary_prod_iff' (k := 1) (m := 1) (hS x.1)
      ⟨chartAt (EuclideanHalfSpace 1) x.2, mem_chart_source _ _⟩
    rwa [TopManifold.boundary_unitInterval] at this
  have hθ : (θ x).2 = 0 ∨ (θ x).2 = 1 ↔ x.2 = 0 ∨ x.2 = 1 := by
    rw [← h, ← h]
    exact TopManifold.mem_boundary_iff_of_isOpenEmbedding θ.isOpenEmbedding x
  have h1 : (θ x).2 = 0 ↔ x.2 = 0 := by
    constructor
    · intro h2
      have h3 : θ x = θ ((θ x).1, 0) := by rw [h0, ← h2]
      exact congrArg Prod.snd (θ.injective h3)
    · intro h2
      rw [show x = (x.1, 0) by rw [← h2], h0]
  have h2 := zero_ne_one (α := unitInterval)
  exact ⟨h1, fun h => (hθ.1 (.inr h)).resolve_left fun h' => h2 ((h1.2 h').symm.trans h),
    fun h => (hθ.2 (.inr h)).resolve_left fun h' => h2 ((h1.1 h').symm.trans h)⟩

/-- The sides with given ends are the injective maps of the cylinder over the boundary curves of the
lower end that start there and fill the closure of what the ends leave of the boundary. -/
theorem exists_side_iff [CompactSpace X] [T2Space X] (E : Manifold3.ProductEnds X P Q)
    (s : C((𝓡∂ 2).boundary P × unitInterval, X)) :
    (∃ E' : Manifold3.ProductEnds X P Q,
      E'.bottom = E.bottom ∧ E'.top = E.top ∧ E'.side = s) ↔
      Injective s ∧ (∀ p, s (p, 0) = E.bottom p) ∧
        range s = closure ((𝓡∂ 3).boundary X \ (range E.bottom ∪ range E.top)) := by
  constructor
  · rintro ⟨E', h0, h1, rfl⟩
    exact ⟨E'.side_injective, fun p => h0 ▸ E'.side_zero p, h0 ▸ h1 ▸ range_side E'⟩
  · rintro ⟨hi, h0, hr⟩
    rw [← range_side E] at hr
    have := compactSpace_boundary E
    let e := (s.continuous.isClosedEmbedding hi).isEmbedding.toHomeomorph
    let e' := (E.side.continuous.isClosedEmbedding E.side_injective).isEmbedding.toHomeomorph
    let θ := (e.trans (Homeomorph.setCongr hr)).trans e'.symm
    have hθ (x) : E.side (θ x) = s x := congrArg Subtype.val (e'.apply_symm_apply _)
    have hθ0 (p) : θ (p, 0) = (p, 0) := E.side_injective (by rw [hθ, h0, E.side_zero])
    have hl := snd_eq_iff exists_chart_boundary θ hθ0
    refine ⟨{ E with
      side := s
      side_injective := hi
      side_zero := h0
      range_side_one := ?_
      side_mem_bottom := fun x hx => (hl x).1.1 (E.side_mem_bottom _ (by rwa [hθ]))
      side_mem_top := fun x hx => (hl x).2.1 (E.side_mem_top _ (by rwa [hθ]))
      boundary_eq := hr ▸ E.boundary_eq }, rfl, rfl, rfl⟩
    rw [← E.range_side_one]
    refine subset_antisymm (range_subset_iff.2 fun p => ?_) (range_subset_iff.2 fun p => ?_)
    · have h1 : θ (p, 1) = ((θ (p, 1)).1, 1) := Prod.ext rfl ((hl (p, 1)).2.2 rfl)
      exact ⟨_, (congrArg E.side h1.symm).trans (hθ _)⟩
    · have h1 : θ.symm (p, 1) = ((θ.symm (p, 1)).1, 1) :=
        Prod.ext rfl ((hl _).2.1 (by rw [θ.apply_symm_apply]))
      exact ⟨_, (congrArg s h1.symm).trans
        ((hθ _).symm.trans (congrArg E.side (θ.apply_symm_apply _)))⟩

/-- The side is a product region between the boundary curves of the two ends. -/
theorem isProductRegion_side [CompactSpace X] [T2Space X] (E : Manifold3.ProductEnds X P Q) :
    IsProductRegion (range E.side) (E.bottom '' (𝓡∂ 2).boundary P)
      (E.top '' (𝓡∂ 2).boundary Q) := by
  have := compactSpace_boundary E
  have hs : IsEmbedding E.side := (E.side.continuous.isClosedEmbedding E.side_injective).isEmbedding
  have h0 : IsEmbedding fun p : (𝓡∂ 2).boundary P => E.bottom p :=
    E.bottom_isEmbedding.comp .subtypeVal
  let e := h0.toHomeomorph.trans (Homeomorph.setCongr (image_eq_range E.bottom _).symm)
  refine ⟨fun q => E.side (e.symm q.1, q.2),
    hs.comp (e.symm.prodCongr (Homeomorph.refl _)).isEmbedding, fun s => ?_, ?_, ?_⟩
  · exact (E.side_zero _).trans (congrArg Subtype.val (e.apply_symm_apply s))
  · exact (e.symm.surjective.range_comp fun p => E.side (p, 1)).trans E.range_side_one
  · exact (e.symm.prodCongr (Homeomorph.refl unitInterval)).surjective.range_comp E.side

/-! ### The agreement -/

/-- An embedded surface in a compact 3-manifold is a manifold with boundary. -/
theorem isTopologicalManifold_range [CompactSpace X] [T2Space X] {b : P → X} (hb : IsEmbedding b) :
    TopManifold.IsTopologicalManifold 2 (range b) := by
  have hX : TopManifold.IsTopologicalManifold 3 X :=
    TopManifold.isTopologicalManifold_of_compactSpace fun x =>
      ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩
  have := hX.secondCountableTopology
  exact TopManifold.isTopologicalManifold_of_forall_exists_chart fun x =>
    ⟨hb.toHomeomorph.symm.transOpenPartialHomeomorph (chartAt (EuclideanHalfSpace 2) _),
      mem_chart_source _ (hb.toHomeomorph.symm x)⟩

/-- Two maps of surfaces to a 3-manifold are embeddings whose images are official product ends
exactly when the manifold is compact and the maps are homotopy equivalences and the ends in data of
the proofs. -/
theorem hasProductEnds_range [T2Space X] (b : C(P, X)) (t : C(Q, X)) :
    IsEmbedding b ∧ IsEmbedding t ∧ HasProductEnds 2 (range b) (range t) ↔
      CompactSpace X ∧ (∃ e : P ≃ₕ X, ⇑e = b) ∧ (∃ e : Q ≃ₕ X, ⇑e = t) ∧
        ∃ E : Manifold3.ProductEnds X P Q, E.bottom = b ∧ E.top = t := by
  constructor
  · rintro ⟨hb, ht, h⟩
    exact ⟨h.compactSpace, (exists_homotopyEquiv_range_iff hb).1 h.exists_equiv_left,
      (exists_homotopyEquiv_range_iff ht).1 h.exists_equiv_right, exists_productEnds hb ht h⟩
  · rintro ⟨hX, h0, h1, E, rfl, rfl⟩
    have hb := E.bottom_isEmbedding
    have ht := E.top_isEmbedding
    refine ⟨hb, ht, hX, TopManifold.isTopologicalManifold_of_compactSpace fun x =>
      ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩, isTopologicalManifold_range hb,
      isTopologicalManifold_range ht, ⟨range E.side, ?_, ?_, ?_, ?_⟩,
      (exists_homotopyEquiv_range_iff hb).2 h0, (exists_homotopyEquiv_range_iff ht).2 h1⟩
    · rw [image_boundary_range hb, image_boundary_range ht]
      exact isProductRegion_side E
    · rw [TopManifold.boundary_eq_modelBoundary, E.boundary_eq]
    · rw [image_boundary_range hb]
      refine subset_antisymm ?_ ?_
      · rintro x ⟨hx, ⟨⟨p, r⟩, rfl⟩ | hx'⟩
        · obtain rfl : r = 0 := E.side_mem_bottom _ hx
          exact ⟨p, p.2, (E.side_zero p).symm⟩
        · exact absurd hx' (E.disjoint_ends.notMem_of_mem_left hx)
      · rintro _ ⟨p, hp, rfl⟩
        exact ⟨mem_range_self p, .inl ⟨(⟨p, hp⟩, 0), E.side_zero _⟩⟩
    · rw [image_boundary_range ht, ← E.range_side_one]
      refine subset_antisymm ?_ ?_
      · rintro x ⟨hx, ⟨⟨p, r⟩, rfl⟩ | hx'⟩
        · obtain rfl : r = 1 := E.side_mem_top _ hx
          exact mem_range_self p
        · exact absurd hx (E.disjoint_ends.notMem_of_mem_left hx')
      · rintro _ ⟨p, rfl⟩
        exact ⟨image_subset_range _ _ (E.range_side_one.subset (mem_range_self p)),
          .inl (mem_range_self _)⟩

/-- **Product ends.** Two subsets of a 3-manifold are official product ends exactly when the
manifold is compact, the subsets are included by homotopy equivalences, and they are the images of
the ends in data of the proofs.  The data do not contain the first two conditions. -/
theorem hasProductEnds [T2Space X] (A B : Set X) :
    HasProductEnds 2 A B ↔
      CompactSpace X ∧ (∃ e : A ≃ₕ X, ⇑e = ((↑) : A → X)) ∧
        (∃ e : B ≃ₕ X, ⇑e = ((↑) : B → X)) ∧
        ∃ (P Q : Type) (_ : TopologicalSpace P) (_ : ChartedSpace (EuclideanHalfSpace 2) P)
          (_ : TopologicalSpace Q) (_ : ChartedSpace (EuclideanHalfSpace 2) Q)
          (E : Manifold3.ProductEnds X P Q), range E.bottom = A ∧ range E.top = B := by
  constructor
  · intro h
    obtain ⟨-, -, ⟨cA⟩⟩ :=
      TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.1 h.isManifold_left
    obtain ⟨-, -, ⟨cB⟩⟩ :=
      TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.1 h.isManifold_right
    let a : C(A, X) := ⟨(↑), continuous_subtype_val⟩
    let b : C(B, X) := ⟨(↑), continuous_subtype_val⟩
    have ha : range a = A := Subtype.range_coe
    have hb : range b = B := Subtype.range_coe
    obtain ⟨hX, h0, h1, E, hEa, hEb⟩ :=
      (hasProductEnds_range a b).1 ⟨.subtypeVal, .subtypeVal, by rwa [ha, hb]⟩
    exact ⟨hX, h0, h1, A, B, _, cA, _, cB, E, by rw [hEa, ha], by rw [hEb, hb]⟩
  · rintro ⟨hX, h0, h1, P, Q, _, _, _, _, E, rfl, rfl⟩
    exact ((hasProductEnds_range E.bottom E.top).2
      ⟨hX, (exists_homotopyEquiv_range_iff E.bottom_isEmbedding).1 h0,
        (exists_homotopyEquiv_range_iff E.top_isEmbedding).1 h1, E, rfl, rfl⟩).2.2

/-- The data of the proofs in terms of the official notion: on a compact manifold, and if the ends
are homotopy equivalences, they are embeddings of two surfaces as official product ends, with an
injective map of the cylinder over the boundary curves of the lower end that starts there and fills
the closure of what the ends leave of the boundary. -/
theorem exists_productEnds_iff [T2Space X] (b : C(P, X)) (t : C(Q, X))
    (s : C((𝓡∂ 2).boundary P × unitInterval, X)) :
    (CompactSpace X ∧ (∃ e : P ≃ₕ X, ⇑e = b) ∧ (∃ e : Q ≃ₕ X, ⇑e = t) ∧
        ∃ E : Manifold3.ProductEnds X P Q, E.bottom = b ∧ E.top = t ∧ E.side = s) ↔
      HasProductEnds 2 (range b) (range t) ∧ IsEmbedding b ∧ IsEmbedding t ∧ Injective s ∧
        (∀ p, s (p, 0) = b p) ∧
          range s = closure ((𝓡∂ 3).boundary X \ (range b ∪ range t)) := by
  constructor
  · rintro ⟨hX, h0, h1, E, rfl, rfl, rfl⟩
    obtain ⟨hb, ht, h⟩ := (hasProductEnds_range _ _).2 ⟨hX, h0, h1, E, rfl, rfl⟩
    exact ⟨h, hb, ht, (exists_side_iff E _).1 ⟨E, rfl, rfl, rfl⟩⟩
  · rintro ⟨h, hb, ht, hs⟩
    obtain ⟨hX, h0, h1, E, rfl, rfl⟩ := (hasProductEnds_range b t).1 ⟨hb, ht, h⟩
    exact ⟨hX, h0, h1, (exists_side_iff E s).2 hs⟩

/-! ### The conditions are needed -/

/-- Two surfaces without boundary that form the boundary of a 3-manifold are the ends in data of the
proofs, if they are disjoint and bijective on the classes of paths. -/
theorem exists_productEnds_of_boundary_eq_empty (hP : (𝓡∂ 2).boundary P = ∅)
    (hQ : (𝓡∂ 2).boundary Q = ∅) {b : C(P, X)} {t : C(Q, X)} (hb : IsEmbedding b)
    (ht : IsEmbedding t) (h : Disjoint (range b) (range t))
    (hX : (𝓡∂ 3).boundary X = range b ∪ range t)
    (hb' : ∀ x y, Bijective fun γ : Path.Homotopic.Quotient x y => γ.map b)
    (ht' : ∀ x y, Bijective fun γ : Path.Homotopic.Quotient x y => γ.map t) :
    ∃ E : Manifold3.ProductEnds X P Q, E.bottom = b ∧ E.top = t := by
  have h0 : IsEmpty ((𝓡∂ 2).boundary P) := isEmpty_coe_sort.2 hP
  let s : C((𝓡∂ 2).boundary P × unitInterval, X) := ⟨isEmptyElim, continuous_of_discreteTopology⟩
  refine ⟨{
    bottom := b
    top := t
    side := s
    bottom_isEmbedding := hb
    top_isEmbedding := ht
    disjoint_ends := h
    side_injective := isEmptyElim
    side_zero := isEmptyElim
    range_side_one := by rw [range_eq_empty, hQ, image_empty]
    side_mem_bottom := isEmptyElim
    side_mem_top := isEmptyElim
    boundary_eq := by rw [hX, range_eq_empty s, union_empty]
    bottom_bijective := hb'
    top_bijective := ht' }, rfl, rfl⟩

/-- The ends must be included by homotopy equivalences: the 3-torus has data of the proofs with both
ends empty, but the empty set is no official product end of it. -/
theorem exists_not_hasProductEnds_torus :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) ((Circle × Circle) × Circle))
      (_ : ChartedSpace (EuclideanHalfSpace 2) Empty)
      (E : Manifold3.ProductEnds ((Circle × Circle) × Circle) Empty Empty),
      ¬ HasProductEnds 2 (range E.bottom) (range E.top) := by
  obtain ⟨-, -, ⟨c⟩⟩ := TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.1
    TopManifold.isTopologicalManifold_threeTorus
  let c' : ChartedSpace (EuclideanHalfSpace 2) Empty := ChartedSpace.empty _ _
  let e : C(Empty, (Circle × Circle) × Circle) := ⟨isEmptyElim, continuous_of_discreteTopology⟩
  obtain ⟨E, -, -⟩ := exists_productEnds_of_boundary_eq_empty (b := e) (t := e)
    (eq_empty_of_isEmpty _) (eq_empty_of_isEmpty _) (.of_subsingleton _) (.of_subsingleton _)
    (by rw [range_eq_empty]; exact disjoint_bot_left)
    (by rw [range_eq_empty, union_empty, ← TopManifold.boundary_eq_modelBoundary,
      TopManifold.boundary_torus_prod_circle]) isEmptyElim isEmptyElim
  refine ⟨c, c', E, fun h => ?_⟩
  obtain ⟨e, -⟩ := h.exists_equiv_left
  obtain ⟨_, p, -⟩ := e.symm 1
  exact p.elim

/-- The manifold must be compact: the layer between two parallel planes has data of the proofs with
the planes as its ends, which are no official product ends. -/
theorem exists_not_hasProductEnds_layer :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) (EuclideanSpace ℝ (Fin 2) × unitInterval))
      (_ : ChartedSpace (EuclideanHalfSpace 2) (EuclideanSpace ℝ (Fin 2)))
      (E : Manifold3.ProductEnds (EuclideanSpace ℝ (Fin 2) × unitInterval)
        (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))),
      ¬ HasProductEnds 2 (range E.bottom) (range E.top) := by
  have hP : TopManifold.IsTopologicalManifold 2 (EuclideanSpace ℝ (Fin 2)) :=
    .of_chartedSpace_euclideanSpace
  have hP' : TopManifold.boundary 2 (EuclideanSpace ℝ (Fin 2)) = ∅ :=
    TopManifold.boundary_eq_empty_of_chartedSpace
  have hX := hP.boundary_prod_unitInterval
  obtain ⟨-, -, ⟨c⟩⟩ := TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.1
    (hP.prod_one TopManifold.isTopologicalManifold_unitInterval)
  obtain ⟨-, -, ⟨c'⟩⟩ := TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.1 hP
  have : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let e (r : unitInterval) : C(EuclideanSpace ℝ (Fin 2), EuclideanSpace ℝ (Fin 2) × unitInterval) :=
    ⟨fun p => (p, r), by fun_prop⟩
  have he (r) : range (e r) = {x | x.2 = r} := by
    ext x
    exact ⟨fun ⟨p, hp⟩ => hp ▸ rfl, fun hx => ⟨x.1, Prod.ext rfl hx.symm⟩⟩
  have he' (r) (x y) : Bijective fun γ : Path.Homotopic.Quotient x y => γ.map (e r) :=
    ⟨injective_of_subsingleton _, fun _ => ⟨.mk (PathConnectedSpace.somePath x y),
      Subsingleton.elim _ _⟩⟩
  simp only [hP', TopManifold.boundary_eq_modelBoundary] at hX
  rw [TopManifold.boundary_eq_modelBoundary] at hP'
  obtain ⟨E, -, -⟩ := exists_productEnds_of_boundary_eq_empty hP' hP' (b := e 0) (t := e 1)
    (isEmbedding_prodMkLeft 0) (isEmbedding_prodMkLeft 1)
    (by rw [he, he]; exact disjoint_left.2 fun x h h' => zero_ne_one (h.symm.trans h'))
    (by rw [hX, he, he]; ext; simp) (he' 0) (he' 1)
  refine ⟨c, c', E, fun h => noncompact_univ (EuclideanSpace ℝ (Fin 2)) ?_⟩
  have := h.compactSpace
  exact (Prod.fst_surjective (β := unitInterval).compactSpace continuous_fst).isCompact_univ

end Published3.Links.ProductEndData
