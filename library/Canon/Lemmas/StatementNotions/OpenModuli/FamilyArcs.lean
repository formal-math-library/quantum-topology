/-
Filling systems of families of surfaces.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.StripArcs
import Canon.Lemmas.StatementNotions.OpenModuli.Strips
import Canon.Lemmas.StatementNotions.OpenModuli.Pullback
import Canon.Lemmas.StatementNotions.OpenModuli.Unions

/-!
# Filling systems of families of surfaces

The classes of arcs of the members of a family of surfaces do not depend on the parameter, and so do
the filling systems. They can be pushed along isomorphisms and glued.

## Main definitions

* `StatementNotions.OpenModuli.IsEmbeddingFamily.arcs`: the effect of a family of open embeddings on
  the classes of arcs.
* `StatementNotions.OpenModuli.SurfaceFamily.IsFilling`: the filling systems.
-/

open Set Filter Topology Function Manifold ChainFactorization
open scoped Manifold ContDiff unitInterval

universe u

noncomputable section

namespace StatementNotions.OpenModuli

variable {m n : ℕ} {M N P Q : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 2) N]
  [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
  [TopologicalSpace Q] [ChartedSpace (EuclideanHalfSpace 2) Q]

section Filling

variable {S T ι ι' : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T] {c : ι → Strip S}
  {A : Set (ArcClass ((𝓡∂ 2).boundary S))}

/-- Whether a set is a filling system depends only on the classes of the ends. -/
theorem IsFillingSystem.congr {d : ι' → Strip S} (hA : IsFillingSystem c A)
    (h : arcClasses d = arcClasses c) : IsFillingSystem d A := by
  obtain ⟨m, κ, hκ, rfl⟩ := hA
  exact ⟨m, κ, hκ, by rw [h]⟩

/-- Filling systems are pushed along diffeomorphisms. -/
theorem IsFillingSystem.map [T2Space S] (hA : IsFillingSystem c A) {f : S → T}
    (hf : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ f) (hfi : Injective f) (hfs : Surjective f) :
    IsFillingSystem (Strip.map hf hfi ∘ c) (mapArcs hf '' A) := by
  obtain ⟨m, κ, hκ, rfl⟩ := hA
  have hfe := isOpenEmbedding_of_isLocalDiffeomorph hf hfi
  refine ⟨m, Strip.map hf hfi ∘ κ, ⟨fun i j hij => ?_, fun x hx => ?_⟩, ?_⟩
  · simp only [Function.comp_apply, range_arc_map]
    exact (disjoint_image_iff hfi).2 (hκ.disjoint hij)
  · obtain ⟨x, rfl⟩ := hfs x
    have hW : (⋃ i, range ((Strip.map hf hfi ∘ κ) i).arc.1)ᶜ =
        f '' (⋃ i, range (κ i).arc.1)ᶜ ∪ ∅ := by
      simp only [Function.comp_apply, range_arc_map, ← image_iUnion, union_empty]
      exact (image_compl_eq ⟨hfi, hfs⟩).symm
    rw [← mem_compl_iff, hW, union_empty, hfi.mem_set_image] at hx
    rw [hW, connectedComponentIn_image_union hfe (isClosed_iUnion_arc κ).isOpen_compl isOpen_empty
      (disjoint_empty _) hx]
    have := hκ.simplyConnected x hx
    exact (hfe.isEmbedding.homeomorphImage _).symm.toHomotopyEquiv.simplyConnectedSpace
  · rw [image_union, image_union, mapArcs_arcClasses hf hfi, mapArcs_arcClasses hf hfi]
    congr 2
    refine Subset.antisymm (ArcClass.image_constantArcs_subset _ _) ?_
    rintro _ ⟨⟨z, hz⟩, rfl⟩
    obtain ⟨x, rfl⟩ := hfs z
    exact ⟨_, ⟨⟨x, (hf.preimage_boundary (by simp)).le hz⟩, rfl⟩, rfl⟩

end Filling

namespace IsEmbeddingFamily

variable {φ : ExtendedSimplex n → M → N} (hφ : IsEmbeddingFamily φ)

/-- All members of a family have the same effect on the classes of arcs. -/
theorem mapArcs_eq_mapArcs (b b' : ExtendedSimplex n) :
    mapArcs (hφ.isLocalDiffeomorph_apply b) = mapArcs (hφ.isLocalDiffeomorph_apply b') := by
  obtain ⟨p⟩ := PathConnectedSpace.joined b b'
  refine funext fun A => ArcClass.map_eq_map_of_homotopy
    ⟨fun q : I × M => φ (p q.1) q.2, hφ.contMDiff_uncurry.continuous.comp
      ((p.continuous.comp continuous_fst).prodMk continuous_snd)⟩ (fun x => ?_) (fun x => ?_)
    (fun t x hx => (hφ.mem_boundary_iff _).2 hx) (hf := fun x => (hφ.mem_boundary_iff b).2)
    (hg := fun x => (hφ.mem_boundary_iff b').2) A
  · exact congrArg (φ · x) p.source
  · exact congrArg (φ · x) p.target

/-- The effect of a family of open embeddings on the classes of arcs. -/
def arcs : ArcClass ((𝓡∂ 2).boundary M) → ArcClass ((𝓡∂ 2).boundary N) :=
  mapArcs (hφ.isLocalDiffeomorph_apply ((ExtendedSimplex.chart n).symm 0))

theorem mapArcs_eq_arcs (b : ExtendedSimplex n) :
    mapArcs (hφ.isLocalDiffeomorph_apply b) = hφ.arcs := hφ.mapArcs_eq_mapArcs b _

/-- Commuting squares of families of open embeddings have commuting effects. -/
theorem arcs_arcs {ψ : ExtendedSimplex n → N → Q} (hψ : IsEmbeddingFamily ψ)
    {φ' : ExtendedSimplex n → M → P} (hφ' : IsEmbeddingFamily φ')
    {ψ' : ExtendedSimplex n → P → Q} (hψ' : IsEmbeddingFamily ψ')
    (h : ∀ b x, ψ b (φ b x) = ψ' b (φ' b x)) (A : ArcClass ((𝓡∂ 2).boundary M)) :
    hψ.arcs (hφ.arcs A) = hψ'.arcs (hφ'.arcs A) := by
  obtain ⟨γ, rfl⟩ := ZerothHomotopy.mk_surjective A
  exact congrArg _ (Subtype.ext (ContinuousMap.ext fun t => h _ _))

theorem arcs_comp {ψ : ExtendedSimplex n → N → Q} (hψ : IsEmbeddingFamily ψ)
    {χ : ExtendedSimplex n → M → Q} (hχ : IsEmbeddingFamily χ) (h : ∀ b x, χ b x = ψ b (φ b x))
    (A : ArcClass ((𝓡∂ 2).boundary M)) : hχ.arcs A = hψ.arcs (hφ.arcs A) := by
  obtain ⟨γ, rfl⟩ := ZerothHomotopy.mk_surjective A
  exact congrArg _ (Subtype.ext (ContinuousMap.ext fun t => h _ _))

theorem arcs_eq_self {φ : ExtendedSimplex n → M → M} (hφ : IsEmbeddingFamily φ)
    (h : ∀ b x, φ b x = x) (A : ArcClass ((𝓡∂ 2).boundary M)) : hφ.arcs A = A := by
  obtain ⟨γ, rfl⟩ := ZerothHomotopy.mk_surjective A
  exact congrArg _ (Subtype.ext (ContinuousMap.ext fun t => h _ _))

theorem arcs_comap (θ : Fin (m + 1) → Fin (n + 1)) : (hφ.comap θ).arcs = hφ.arcs :=
  hφ.mapArcs_eq_mapArcs _ _

theorem image_arcs_image_arcs {ψ : ExtendedSimplex n → N → Q} (hψ : IsEmbeddingFamily ψ)
    {φ' : ExtendedSimplex n → M → P} (hφ' : IsEmbeddingFamily φ')
    {ψ' : ExtendedSimplex n → P → Q} (hψ' : IsEmbeddingFamily ψ')
    (h : ∀ b x, ψ b (φ b x) = ψ' b (φ' b x)) (A : Set (ArcClass ((𝓡∂ 2).boundary M))) :
    hψ.arcs '' (hφ.arcs '' A) = hψ'.arcs '' (hφ'.arcs '' A) := by
  rw [image_image, image_image]
  exact image_congr fun a _ => hφ.arcs_arcs hψ hφ' hψ' h a

theorem image_arcs_comp {ψ : ExtendedSimplex n → N → Q} (hψ : IsEmbeddingFamily ψ)
    {χ : ExtendedSimplex n → M → Q} (hχ : IsEmbeddingFamily χ) (h : ∀ b x, χ b x = ψ b (φ b x))
    (A : Set (ArcClass ((𝓡∂ 2).boundary M))) : hψ.arcs '' (hφ.arcs '' A) = hχ.arcs '' A := by
  rw [image_image]
  exact image_congr fun a _ => (hφ.arcs_comp hψ hχ h a).symm

theorem image_arcs_eq_self {φ : ExtendedSimplex n → M → M} (hφ : IsEmbeddingFamily φ)
    (h : ∀ b x, φ b x = x) (A : Set (ArcClass ((𝓡∂ 2).boundary M))) : hφ.arcs '' A = A := by
  rw [show hφ.arcs = id from funext (hφ.arcs_eq_self h), image_id]

/-- The member of a family of embedded half-annuli at a parameter. -/
def strip {c : ExtendedSimplex n → halfAnnulus → M} (hc : IsEmbeddingFamily c)
    (b : ExtendedSimplex n) : Strip M := ⟨c b, hc.isLocalDiffeomorph_apply b, hc.injective b⟩

theorem mk_arc_strip {c : ExtendedSimplex n → halfAnnulus → M} (hc : IsEmbeddingFamily c)
    (b b' : ExtendedSimplex n) :
    (.mk (hc.strip b).arc : ArcClass ((𝓡∂ 2).boundary M)) = .mk (hc.strip b').arc :=
  congrFun (hc.mapArcs_eq_mapArcs b b') (.mk middleArc)

end IsEmbeddingFamily

namespace SurfaceFamily

variable {L : Type u} {α α' β β' γ : OpenClosedBoundary L} (X : SurfaceFamily α β n)

/-- The collars as strips. -/
def collarStrip (b : ExtendedSimplex n) : Fin α.numOpen ⊕ Fin β.numOpen → Strip X.carrier :=
  Sum.elim (fun i => (X.isCollar_incoming i).isEmbeddingFamily.strip b)
    fun j => (X.isCollar_outgoing j).isEmbeddingFamily.strip b

/-- The filling systems of the members of a family. -/
def IsFilling (A : Set (ArcClass ((𝓡∂ 2).boundary X.carrier))) : Prop :=
  ∀ b, IsFillingSystem (X.collarStrip b) A

variable {X}

theorem isFilling_iff (b : ExtendedSimplex n) {A : Set (ArcClass ((𝓡∂ 2).boundary X.carrier))} :
    X.IsFilling A ↔ IsFillingSystem (X.collarStrip b) A := by
  refine ⟨fun h => h b, fun h b' => h.congr (iUnion_congr fun i => ?_)⟩
  have h' : (.mk (X.collarStrip b' i).arc : ArcClass ((𝓡∂ 2).boundary X.carrier)) =
      .mk (X.collarStrip b i).arc := by
    cases i with
    | inl i => exact (X.isCollar_incoming i).isEmbeddingFamily.mk_arc_strip b' b
    | inr i => exact (X.isCollar_outgoing i).isEmbeddingFamily.mk_arc_strip b' b
  rw [h']

theorem IsFilling.comap {A : Set (ArcClass ((𝓡∂ 2).boundary X.carrier))} (hA : X.IsFilling A)
    (θ : Fin (m + 1) → Fin (n + 1)) : (X.comap θ).IsFilling A := fun b =>
  hA (ExtendedSimplex.map θ b)

/-- The outer parts of the outgoing collars are closed. -/
theorem isClosed_image_outgoing (j : Fin β.numOpen) (b : ExtendedSimplex n) {r : ℝ} (hr : 1 < r) :
    IsClosed (X.outgoing j b '' {z | r ≤ radius z}) := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  have : LocallyCompactSpace X.carrier := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 2)
  obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
  obtain ⟨t, ht, h⟩ := mem_comap.1 (X.tendsto_outgoing j b hK.compl_mem_cocompact)
  obtain ⟨s, hs, hst⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (show (1 : ℝ) < 8 by norm_num)).1 ht
  have hc : Continuous (X.outgoing j b) :=
    ((X.isCollar_outgoing j).isEmbeddingFamily.isOpenEmbedding b).continuous
  filter_upwards [hxK, ((isCompact_radius_mem_Icc hr hs).image hc).isClosed.isOpen_compl.mem_nhds
    fun ⟨z, hz, h⟩ => hx ⟨z, hz.1, h⟩] with y hy hy'
  rintro ⟨z, hz, rfl⟩
  exact hy' ⟨z, ⟨hz, not_lt.1 fun hz' => h (hst ⟨hz', z.2.2⟩) hy⟩, rfl⟩

/-- The outer parts of the incoming collars are closed. -/
theorem isClosed_image_incoming (i : Fin α.numOpen) (b : ExtendedSimplex n) {r : ℝ} (hr : r < 8) :
    IsClosed (X.incoming i b '' {z | radius z ≤ r}) := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  have : LocallyCompactSpace X.carrier := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 2)
  obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
  obtain ⟨t, ht, h⟩ := mem_comap.1 (X.tendsto_incoming i b hK.compl_mem_cocompact)
  obtain ⟨s, hs, hst⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (show (1 : ℝ) < 8 by norm_num)).1 ht
  have hc : Continuous (X.incoming i b) :=
    ((X.isCollar_incoming i).isEmbeddingFamily.isOpenEmbedding b).continuous
  filter_upwards [hxK, ((isCompact_radius_mem_Icc hs hr).image hc).isClosed.isOpen_compl.mem_nhds
    fun ⟨z, hz, h⟩ => hx ⟨z, hz.2, h⟩] with y hy hy'
  rintro ⟨z, hz, rfl⟩
  exact hy' ⟨z, ⟨not_lt.1 fun hz' => h (hst ⟨z.2.1, hz'⟩) hy, hz⟩, rfl⟩

variable {A : Set (ArcClass ((𝓡∂ 2).boundary X.carrier))}

/-- Filling systems are pushed along isomorphisms that may renumber the boundaries. -/
theorem IsFilling.image {Z : SurfaceFamily α' β' n} (hA : X.IsFilling A)
    {i : ExtendedSimplex n → X.carrier → Z.carrier} (hi : IsEmbeddingFamily i)
    (hs : ∀ b, Surjective (i b)) (e : Fin α'.numOpen ≃ Fin α.numOpen)
    (f : Fin β'.numOpen ≃ Fin β.numOpen)
    (hin : ∀ k b z, Z.incoming k b z = i b (X.incoming (e k) b z))
    (hout : ∀ k b z, Z.outgoing k b z = i b (X.outgoing (f k) b z)) :
    Z.IsFilling (hi.arcs '' A) := by
  intro b
  have h := (hA b).map (hi.isLocalDiffeomorph_apply b) (hi.injective b) (hs b)
  rw [hi.mapArcs_eq_arcs] at h
  refine h.congr ((iUnion_congr fun k => ?_).trans ((e.sumCongr f).surjective.iUnion_comp _))
  have h' : Z.collarStrip b k = Strip.map (hi.isLocalDiffeomorph_apply b) (hi.injective b)
      (X.collarStrip b (e.sumCongr f k)) := by
    rcases k with k | k
    · exact Strip.ext (funext (hin k b))
    · exact Strip.ext (funext (hout k b))
  rw [h']
  rfl

/-- Filling systems are pushed along isomorphisms. -/
theorem IsIso.isFilling {X' : SurfaceFamily α β n} {φ : ExtendedSimplex n → X.carrier → X'.carrier}
    (h : IsIso X X' φ) (hA : X.IsFilling A) : X'.IsFilling (h.isEmbeddingFamily.arcs '' A) :=
  hA.image h.isEmbeddingFamily h.surjective (.refl _) (.refl _)
    (fun k b z => (h.incoming k b z).symm) fun k b z => (h.outgoing k b z).symm

/-- Filling systems of two families give one of the composite. -/
theorem IsComposite.isFilling {Y : SurfaceFamily β γ n} {Z : SurfaceFamily α γ n}
    {i : ExtendedSimplex n → X.carrier → Z.carrier} {j : ExtendedSimplex n → Y.carrier → Z.carrier}
    (h : IsComposite X Y Z i j) (hA : X.IsFilling A)
    {B : Set (ArcClass ((𝓡∂ 2).boundary Y.carrier))} (hB : Y.IsFilling B) :
    Z.IsFilling (h.left.isEmbeddingFamily.arcs '' A ∪ h.right.isEmbeddingFamily.arcs '' B) := by
  intro b
  have h' := (hA b).glue (h.left.isEmbeddingFamily.isLocalDiffeomorph_apply b)
    (h.left.injective b) (h.right.isEmbeddingFamily.isLocalDiffeomorph_apply b)
    (h.right.injective b) (eq_univ_of_forall (h.mem_range b))
    (fun a z => (h.eq_iff b _ _).2 ⟨a, z, rfl, rfl⟩) ?_ ?_
    (fun a r => X.isClosed_image_outgoing a b) (fun a r => Y.isClosed_image_incoming a b) (hB b)
  · rw [h.left.isEmbeddingFamily.mapArcs_eq_arcs, h.right.isEmbeddingFamily.mapArcs_eq_arcs] at h'
    convert h' using 1
    ext (k | k) z
    · exact h.incoming k b z
    · exact h.outgoing k b z
  · rintro _ ⟨⟨x, rfl⟩, y, hy⟩
    obtain ⟨a, z, rfl, -⟩ := (h.eq_iff b _ _).1 hy.symm
    exact mem_iUnion.2 ⟨a, z, rfl⟩
  · rintro ⟨a, z⟩ ⟨a', z'⟩ h
    by_cases ha : a = a'
    · subst ha
      exact congrArg _ ((X.isCollar_outgoing a).isEmbeddingFamily.injective b h)
    · exact (X.outgoing_ne a a' ha b z z' h).elim

/-- Filling systems of two families give one of the union. -/
theorem IsUnion.isFilling {Y : SurfaceFamily α' β' n}
    {Z : SurfaceFamily (α.union α') (β.union β') n}
    {i : ExtendedSimplex n → X.carrier → Z.carrier} {j : ExtendedSimplex n → Y.carrier → Z.carrier}
    (h : IsUnion X Y Z i j) (hA : X.IsFilling A)
    {B : Set (ArcClass ((𝓡∂ 2).boundary Y.carrier))} (hB : Y.IsFilling B) :
    Z.IsFilling (h.left.isEmbeddingFamily.arcs '' A ∪ h.right.isEmbeddingFamily.arcs '' B) := by
  intro b
  have h' := ((hA b).congr (d := Sum.elim (X.collarStrip b) fun i : Empty => i.elim) (by
      rw [arcClasses_sum]
      simp [arcClasses])).glue
    (h.left.isEmbeddingFamily.isLocalDiffeomorph_apply b) (h.left.injective b)
    (h.right.isEmbeddingFamily.isLocalDiffeomorph_apply b) (h.right.injective b)
    (eq_univ_of_forall (h.mem_range b)) (fun a => a.elim)
    (fun w ⟨⟨x, hx⟩, y, hy⟩ => (h.ne b x y (hx.trans hy.symm)).elim) (fun p => p.1.elim)
    (fun a => a.elim) (fun a => a.elim) ((hB b).congr
      (d := Sum.elim (fun i : Empty => i.elim) (Y.collarStrip b)) (by
        rw [arcClasses_sum]
        simp [arcClasses]))
  rw [h.left.isEmbeddingFamily.mapArcs_eq_arcs, h.right.isEmbeddingFamily.mapArcs_eq_arcs] at h'
  let E := (Equiv.sumSumSumComm (Fin α.numOpen) (Fin β.numOpen) (Fin α'.numOpen)
    (Fin β'.numOpen)).trans (finSumFinEquiv.sumCongr finSumFinEquiv)
  refine h'.congr ((E.surjective.iUnion_comp _).symm.trans (iUnion_congr fun k => ?_))
  have h'' : Z.collarStrip b (E k) = Sum.elim
      (Strip.map (h.left.isEmbeddingFamily.isLocalDiffeomorph_apply b) (h.left.injective b) ∘
        X.collarStrip b)
      (Strip.map (h.right.isEmbeddingFamily.isLocalDiffeomorph_apply b) (h.right.injective b) ∘
        Y.collarStrip b) k := by
    rcases k with (k | k) | (k | k)
    · exact Strip.ext (funext (h.incoming_left k b))
    · exact Strip.ext (funext (h.outgoing_left k b))
    · exact Strip.ext (funext (h.incoming_right k b))
    · exact Strip.ext (funext (h.outgoing_right k b))
  rw [h'']

/-- A family of strips has one filling system. -/
theorem IsStrip.isFilling_iff {e : BoundaryIso α β} (h : IsStrip e X) :
    X.IsFilling A ↔ A = univ := by
  refine (SurfaceFamily.isFilling_iff ((ExtendedSimplex.chart n).symm 0)).trans
    (isFillingSystem_iff_of_strips (c := X.collarStrip _ ∘ .inl)
      (fun i j z w hzw => by_contra fun hij => X.incoming_ne i j hij _ z w hzw)
      (fun x => h.2 _ x) (iUnion_subset fun i => subset_iUnion_of_subset (.inl i) subset_rfl))

/-- The arcs of collars belong to all filling systems. -/
theorem IsStrip.arcs_mem {S : SurfaceFamily α' β' n} {e : BoundaryIso α' β'} (hS : IsStrip e S)
    {j : ExtendedSimplex n → S.carrier → X.carrier} (hj : IsEmbeddingFamily j)
    (h : ∀ b k, ∃ l, ∀ z, j b (S.incoming k b z) = (X.collarStrip b l).toFun z)
    (hA : X.IsFilling A) (c : ArcClass ((𝓡∂ 2).boundary S.carrier)) : hj.arcs c ∈ A := by
  let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  obtain ⟨m, κ, hκ, rfl⟩ := hA b
  refine .inl ?_
  rw [← hj.mapArcs_eq_arcs b]
  rcases (constantArcs_union_arcClasses_strips (c := S.collarStrip b ∘ .inl)
    (fun k l z w hzw => by_contra fun hkl => S.incoming_ne k l hkl _ z w hzw)
    fun x => hS.2 _ x).ge (mem_univ c) with hc | hc
  · exact .inl (ArcClass.image_constantArcs_subset _ _ (mem_image_of_mem _ hc))
  · obtain ⟨k, hc⟩ := mem_iUnion.1 hc
    obtain ⟨l, hl⟩ := h b k
    have hk : Strip.map (hj.isLocalDiffeomorph_apply b) (hj.injective b)
        (S.collarStrip b (.inl k)) = X.collarStrip b l := Strip.ext (funext hl)
    have hk' : mapArcs (hj.isLocalDiffeomorph_apply b) (.mk (S.collarStrip b (.inl k)).arc) =
        .mk (X.collarStrip b l).arc :=
      congrArg (fun κ : Strip X.carrier => ZerothHomotopy.mk κ.arc) hk
    rcases hc with rfl | rfl
    · exact .inr (mem_iUnion.2 ⟨l, .inl hk'⟩)
    · exact .inr (mem_iUnion.2 ⟨l, .inr ((ArcClass.map_reverse _ _ _).trans
        (congrArg ArcClass.reverse hk'))⟩)

/-- Strips glued to the incoming boundaries bring no new arcs. -/
theorem IsStrip.image_arcs_union_left {S : SurfaceFamily α' α n} {e : BoundaryIso α' α}
    (hS : IsStrip e S) {Z : SurfaceFamily α' β n} {j : ExtendedSimplex n → S.carrier → Z.carrier}
    {i : ExtendedSimplex n → X.carrier → Z.carrier} (h : IsComposite S X Z j i)
    (hA : X.IsFilling A) (B : Set (ArcClass ((𝓡∂ 2).boundary S.carrier))) :
    h.left.isEmbeddingFamily.arcs '' B ∪ h.right.isEmbeddingFamily.arcs '' A =
      h.right.isEmbeddingFamily.arcs '' A :=
  union_eq_right.2 (image_subset_iff.2 fun c _ => hS.arcs_mem h.left.isEmbeddingFamily
    (fun b k => ⟨.inl k, fun z => (h.incoming k b z).symm⟩)
    (hA.image h.right.isEmbeddingFamily (hS.surjective_right h) e.intervals (.refl _)
      (hS.incoming_eq h) h.outgoing) c)

/-- Strips glued to the outgoing boundaries bring no new arcs. -/
theorem IsStrip.image_arcs_union_right {S : SurfaceFamily β β' n} {e : BoundaryIso β β'}
    (hS : IsStrip e S) {Z : SurfaceFamily α β' n} {i : ExtendedSimplex n → X.carrier → Z.carrier}
    {j : ExtendedSimplex n → S.carrier → Z.carrier} (h : IsComposite X S Z i j)
    (hA : X.IsFilling A) (B : Set (ArcClass ((𝓡∂ 2).boundary S.carrier))) :
    h.left.isEmbeddingFamily.arcs '' A ∪ h.right.isEmbeddingFamily.arcs '' B =
      h.left.isEmbeddingFamily.arcs '' A :=
  union_eq_left.2 (image_subset_iff.2 fun c _ => hS.arcs_mem h.right.isEmbeddingFamily
    (fun b k => ⟨.inr (e.intervals k), fun z => by
      rw [← hS.outgoing]
      exact (h.outgoing _ b z).symm⟩)
    (hA.image h.left.isEmbeddingFamily (hS.surjective_left h) (.refl _) e.intervals.symm h.incoming
      fun k b z => by
        rw [← hS.outgoing_eq h, Equiv.apply_symm_apply]) c)

end SurfaceFamily

end StatementNotions.OpenModuli
