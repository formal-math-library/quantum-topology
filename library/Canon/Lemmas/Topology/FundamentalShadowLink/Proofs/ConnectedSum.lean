/-
The manifold of a fundamental shadow link is a connected sum of products of a circle and a sphere.
-/
import Canon.Bridge.Proofs.KneserMilnor.TrivialPieces
import Canon.Lemmas.Topology.FundamentalShadowLink.Necks
import Canon.Lemmas.Topology.FundamentalShadowLink.PillowSphere
import Canon.Lemmas.Topology.FundamentalShadowLink.Proofs.BlockPiece
import Canon.Lemmas.Topology.FundamentalShadowLink.Proofs.Orientable

/-!
# The theorem of Costantino and Thurston

The spheres over the edges of the graph cut the manifold of a fundamental shadow link into the
insides of its blocks, each a punctured three-sphere.  There are `2 g` edges and `g` blocks, so the
manifold is a connected sum of `2 g - g + 1` products of a circle and a sphere.

## Main results

* `FundamentalShadowLink.exists_isIteratedConnectedSum_space`
-/

open Set Metric Topology Function KneserMilnor TopManifold Checks.ShadowLinkBlocks

noncomputable section

namespace FundamentalShadowLink

/-- The unit sphere of space. -/
private abbrev S2 := ↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- The three-sphere. -/
private abbrev S3 := ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- Two quotients of a compact space with the same fibres over open parts: if one part is a
punctured three-sphere, so is the other. -/
private theorem isTrivialPiece_of_fibres {A X : Type*} [TopologicalSpace A] [CompactSpace A]
    [Nonempty A] [TopologicalSpace X] [T2Space X] {q : A → X} {r : A → S3} (hq : Continuous q)
    (hr : Continuous r) {U : Set X} {T : Set S3} (hU : IsOpen U) (hT : IsOpen T)
    (hUq : U ⊆ range q) (hTr : T ⊆ range r) (hUT : ∀ a, q a ∈ U ↔ r a ∈ T)
    (hfib : ∀ a b, q a ∈ U → (q a = q b ↔ r a = r b)) (ht : IsTrivialPiece T) :
    IsTrivialPiece U := by
  obtain ⟨e, he⟩ := ht
  have hUq' : ∀ x ∈ U, ∃ a, q a = x := hUq
  choose! s hs using hUq'
  have hsr : ∀ a, q a ∈ U → r (s (q a)) = r a := fun a ha =>
    ((hfib a _ ha).1 (hs _ ha).symm).symm
  have hmap : MapsTo (r ∘ s) U T := fun x hx => (hUT _).1 ((hs _ hx).symm ▸ hx)
  have hinj : InjOn (r ∘ s) U := fun x hx y hy h => by
    rw [← hs _ hx, ← hs _ hy]
    exact (hfib _ _ ((hs _ hx).symm ▸ hx)).2 h
  have hcont : ContinuousOn (r ∘ s) U := by
    refine continuousOn_iff_isClosed.2 fun C hC => ⟨q '' (r ⁻¹' C),
      hq.isClosedMap _ (hC.preimage hr), ?_⟩
    ext x
    refine and_congr_left fun hx => ⟨fun h => ⟨s x, h, hs _ hx⟩, ?_⟩
    rintro ⟨a, ha, rfl⟩
    show r (s (q a)) ∈ C
    rwa [hsr a hx]
  have himg : ∀ V ⊆ U, (r ∘ s) '' V = r '' (q ⁻¹' V) := fun V hV => by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨s x, by rwa [mem_preimage, hs _ (hV hx)], rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨q a, ha, hsr a (hV ha)⟩
  have hopen : ∀ V ⊆ U, IsOpen V → IsOpen ((r ∘ s) '' V) := fun V hVU hV => by
    have : (r ∘ s) '' V = T ∩ (r '' (q ⁻¹' V)ᶜ)ᶜ := by
      rw [himg V hVU]
      ext y
      constructor
      · rintro ⟨a, ha, rfl⟩
        refine ⟨(hUT a).1 (hVU ha), fun ⟨b, hb, hab⟩ => hb ?_⟩
        have := (hfib a b (hVU ha)).2 hab.symm
        rwa [mem_preimage, ← this]
      · rintro ⟨hy, hy'⟩
        obtain ⟨a, rfl⟩ := hTr hy
        exact ⟨a, by_contra fun ha => hy' ⟨a, ha, rfl⟩, rfl⟩
    rw [this]
    exact hT.inter (hr.isClosedMap _ (hV.preimage hq).isClosed_compl).isOpen_compl
  have hUT' : (r ∘ s) '' U = T := by
    rw [himg U Subset.rfl]
    ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact (hUT a).1 ha
    · intro hy
      obtain ⟨a, rfl⟩ := hTr hy
      exact ⟨a, (hUT a).2 hy, rfl⟩
  refine ⟨e ∘ (r ∘ s), isOpenEmbedding_domRestrict hU (he.continuousOn.comp hcont hmap)
    (he.injOn.comp hinj hmap) fun V hVU hV => ?_, ?_⟩
  · rw [image_comp]
    exact he.isOpen_image ((image_mono hVU).trans hUT'.subset) (hopen V hVU hV)
  · rw [image_comp, hUT']
    exact he.2

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- The points of a block. -/
private def blockMap (v : Fin g) (x : Block × Bool) : D.Space := Quot.mk D.Glued (v, x.1, x.2)

private theorem continuous_blockMap (v : Fin g) : Continuous (D.blockMap v) :=
  continuous_quot_mk.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))

/-- The inside of a block. -/
def blockInside (v : Fin g) : Set D.Space := D.blockMap v '' {x | ∀ i, x.1.1 i < 2 / 3}

theorem mk_mem_blockInside_iff (v : Fin g) (y : Fin g × Block × Bool) :
    Quot.mk D.Glued y ∈ D.blockInside v ↔ y.1 = v ∧ ∀ i, y.2.1.1 i < 2 / 3 := by
  constructor
  · rintro ⟨x, hx, h⟩
    rcases D.mk_eq_mk_iff.1 h with ⟨h1, h2, -⟩ | ⟨i, hi, -⟩
    · exact ⟨h1.symm, fun i => h2 ▸ hx i⟩
    · exact absurd hi (hx i).ne
  · rintro ⟨rfl, h⟩
    exact ⟨y.2, h, rfl⟩

private theorem isOpen_blockInside (v : Fin g) : IsOpen (D.blockInside v) := by
  refine isQuotientMap_quot_mk.isOpen_preimage.1 ?_
  rw [show Quot.mk D.Glued ⁻¹' D.blockInside v =
    {y | y.1 = v} ∩ ⋂ i, {y | y.2.1.1 i < 2 / 3} by
      ext y
      simp only [mem_inter_iff, mem_iInter]
      exact D.mk_mem_blockInside_iff v y]
  exact ((isOpen_discrete {v}).preimage continuous_fst).inter (isOpen_iInter_of_finite fun i =>
    isOpen_lt ((continuous_apply i).comp (continuous_subtype_val.comp
      (continuous_fst.comp continuous_snd))) continuous_const)

/-- The spheres over the edges. -/
def edgeSpheres : Set (Set D.Space) := range fun e : D.ShadowEdge => D.edgeSphere e.1

/-- The inside of a block is a punctured three-sphere. -/
private theorem isTrivialPiece_blockInside (v : Fin g) : IsTrivialPiece (D.blockInside v) := by
  have := D.t2Space_space
  have : Nonempty (Block × Bool) := ⟨(edgeMiddle 0, false)⟩
  have hU : ∀ a, D.blockMap v a ∈ D.blockInside v ↔ ∀ i, a.1.1 i < 2 / 3 := fun a =>
    (D.mk_mem_blockInside_iff v _).trans (and_iff_right rfl)
  refine isTrivialPiece_of_fibres (D.continuous_blockMap v) continuous_toSphere
    (D.isOpen_blockInside v) isOpen_sphereBlock (image_subset_range _ _) sphereBlock_subset
    (fun a => (hU a).trans toSphere_mem_sphereBlock_iff.symm) (fun a b ha => ?_)
    isTrivialPiece_sphereBlock
  rw [toSphere_eq_iff]
  refine D.mk_eq_mk_iff.trans ⟨fun h => ?_, fun h => .inl ⟨rfl, h⟩⟩
  rcases h with h | ⟨i, hi, -⟩
  · exact h.2
  · exact absurd hi ((hU a).1 ha i).ne

private theorem isConnected_blockInside (v : Fin g) : IsConnected (D.blockInside v) :=
  isConnected_image_sphereBlock (D.continuous_blockMap v) fun _ hp =>
    D.mk_eq_mk_iff.2 (.inl ⟨rfl, rfl, .inr hp⟩)

/-- Each point is inside one block or on one sphere. -/
private theorem mem_sUnion_edgeSpheres_iff (y : Fin g × Block × Bool) :
    Quot.mk D.Glued y ∈ ⋃₀ D.edgeSpheres ↔ ∃ i, y.2.1.1 i = 2 / 3 := by
  constructor
  · rintro ⟨_, ⟨e, rfl⟩, h⟩
    obtain ⟨i, hi, -⟩ := (D.mk_mem_edgeSphere_iff e.1 y).1 h
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    rcases lt_or_gt_of_ne (toLex.injective.ne (D.partner_ne (y.1, i))) with h | h
    · refine ⟨_, ⟨⟨D.partner (y.1, i), by rwa [D.partner_partner]⟩, rfl⟩,
        (D.mk_mem_edgeSphere_iff _ y).2 ⟨i, hi, .inr ?_⟩⟩
      rw [D.partner_partner]
    · exact ⟨_, ⟨⟨(y.1, i), h⟩, rfl⟩, (D.mk_mem_edgeSphere_iff _ y).2 ⟨i, hi, .inl rfl⟩⟩

/-- The spheres over two edges are disjoint. -/
private theorem eq_of_mem_edgeSphere {e e' : D.ShadowEdge} {x : D.Space}
    (h : x ∈ D.edgeSphere e.1) (h' : x ∈ D.edgeSphere e'.1) : e = e' := by
  obtain ⟨y, rfl⟩ := Quot.exists_rep x
  obtain ⟨i, hi, h1⟩ := (D.mk_mem_edgeSphere_iff e.1 y).1 h
  obtain ⟨j, hj, h2⟩ := (D.mk_mem_edgeSphere_iff e'.1 y).1 h'
  obtain rfl := eq_of_eq_two_thirds _ hi hj
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact Subtype.ext (h1.symm.trans h2)
  · exact absurd (h2.symm.trans h1) (ShadowEdge.partner_ne e' e)
  · exact absurd (h1.symm.trans h2) (ShadowEdge.partner_ne e e')
  · refine Subtype.ext ?_
    rw [← D.partner_partner e.1, ← h1, h2, D.partner_partner]

/-- The spheres have bicollars. -/
private theorem isBicollared_edgeSphere (e : Fin g × Fin 4) :
    KneserMilnor.IsBicollared (D.edgeSphere e) := by
  obtain ⟨h⟩ := Pillow.nonempty_homeomorph_sphere
  set φ := orderIsoIooNegOneOne ℝ
  have h0 : (φ 0 : ℝ) = 0 := by simp [φ, orderIsoIooNegOneOne, Set.codRestrict]
  refine ⟨fun p => D.neck e (φ p.2, h p.1), isOpenEmbedding_of_injective_sphere_prod
    (fun z => D.isClosedManifold_space.exists_chart z) ?_ fun p q hpq => ?_, ?_⟩
  · exact (D.continuous_neck e).comp (((continuous_subtype_val.comp
      φ.toHomeomorph.continuous).comp continuous_snd).prodMk (h.continuous.comp continuous_fst))
  · have := neck_injOn e (φ p.2).2 (φ q.2).2 hpq
    exact Prod.ext (h.injective (congrArg Prod.snd this))
      (φ.injective (Subtype.ext (congrArg Prod.fst this)))
  · simp only [h0, edgeSphere]
    exact h.surjective.range_comp fun x => D.neck e (0, x)

private theorem isSphereFamily_edgeSpheres : IsSphereFamily D.edgeSpheres := by
  refine ⟨finite_range _, ?_, by rintro _ ⟨e, rfl⟩; exact D.isBicollared_edgeSphere e.1⟩
  rintro _ ⟨e, rfl⟩ _ ⟨e', rfl⟩ hne
  exact disjoint_left.2 fun x hx hx' => hne (congrArg (fun e : D.ShadowEdge => D.edgeSphere e.1)
    (D.eq_of_mem_edgeSphere hx hx'))

private theorem cutComponents_edgeSpheres :
    cutComponents D.edgeSpheres = range D.blockInside := by
  refine cutComponents_eq_of_partition ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨v, rfl⟩
    exact D.isOpen_blockInside v
  · rintro _ ⟨v, rfl⟩
    exact (D.isConnected_blockInside v).isPreconnected
  · rintro _ ⟨v, rfl⟩
    exact (D.isConnected_blockInside v).nonempty
  · rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩ hne
    refine disjoint_left.2 fun x hx hx' => hne ?_
    obtain ⟨y, rfl⟩ := Quot.exists_rep x
    rw [← ((D.mk_mem_blockInside_iff v y).1 hx).1, ← ((D.mk_mem_blockInside_iff w y).1 hx').1]
  · ext x
    obtain ⟨y, rfl⟩ := Quot.exists_rep x
    refine Iff.trans ?_ (not_congr (D.mem_sUnion_edgeSpheres_iff y)).symm
    constructor
    · rintro ⟨_, ⟨v, rfl⟩, h⟩ ⟨i, hi⟩
      exact (((D.mk_mem_blockInside_iff v y).1 h).2 i).ne hi
    · intro h
      exact ⟨_, ⟨y.1, rfl⟩, (D.mk_mem_blockInside_iff _ y).2 ⟨rfl, fun i =>
        lt_of_le_of_ne (y.2.1.2.1 i).2 fun hi => h ⟨i, hi⟩⟩⟩

/-- A 4-valent graph has twice as many edges as vertices. -/
theorem card_shadowEdge : Nat.card D.ShadowEdge = 2 * g := by
  have h1 : Nat.card {e : Fin g × Fin 4 // ¬ toLex e < toLex (D.partner e)} =
      Nat.card D.ShadowEdge := by
    refine Nat.card_congr
      { toFun := fun e => ⟨D.partner e.1, ?_⟩
        invFun := fun e => ⟨D.partner e.1, ?_⟩
        left_inv := fun e => Subtype.ext (D.partner_partner _)
        right_inv := fun e => Subtype.ext (D.partner_partner _) }
    · rw [D.partner_partner]
      exact lt_of_le_of_ne (not_lt.1 e.2) (toLex.injective.ne (D.partner_ne e.1))
    · rw [D.partner_partner]
      exact e.2.asymm
  have h2 := Nat.card_congr (Equiv.sumCompl fun e : Fin g × Fin 4 => toLex e < toLex (D.partner e))
  rw [Nat.card_sum, h1, Nat.card_prod, Nat.card_fin, Nat.card_fin] at h2
  change Nat.card D.ShadowEdge + Nat.card D.ShadowEdge = g * 4 at h2
  omega

/-- **The theorem of Costantino and Thurston**: the manifold of a fundamental shadow link with `g`
vertices is orientable, and with each orientation it is a connected sum of `g + 1` products of a
sphere and a circle. -/
theorem exists_isIteratedConnectedSum_space :
    ∃ h : IsTopologicalManifold 3 D.Space, Nonempty (Orientation 3 D.Space) ∧
      ∀ o : Orientation 3 D.Space, ∃ L : List (OrientedManifold.{0} 3), L.length = g + 1 ∧
        (∀ N ∈ L, Nonempty (N.carrier ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)) ∧
        IsIteratedConnectedSum L ⟨D.Space, h, o⟩ := by
  obtain ⟨h, ho⟩ := (Published2.Links.Manifold.isOrientableManifold_iff_orientation
    (by norm_num)).1 D.isOrientableManifold_space
  refine ⟨h, ho, fun o => ?_⟩
  have := D.isClosedManifold_space.compactSpace
  have := D.connectedSpace_of_link
  let M : OrientedManifold.{0} 3 := ⟨D.Space, h, o⟩
  have : CompactSpace M.carrier := ‹CompactSpace D.Space›
  have : ConnectedSpace M.carrier := ‹ConnectedSpace D.Space›
  obtain ⟨L, hL, hN, hLM⟩ := exists_list_circle_prod_sphere (M := M) D.isSphereFamily_edgeSpheres
    (by
      have := D.cutComponents_edgeSpheres
      intro P hP
      obtain ⟨v, rfl⟩ := this.subset hP
      exact D.isTrivialPiece_blockInside v)
  refine ⟨L, ?_, fun N h => (hN N h).map fun e => e.trans (Homeomorph.prodComm _ _), hLM⟩
  have h1 : D.edgeSpheres.ncard = 2 * g := by
    rw [← D.card_shadowEdge, edgeSpheres, ← image_univ, ncard_image_of_injective, ncard_univ]
    intro e e' he
    obtain ⟨x, hx⟩ := (D.isBicollared_edgeSphere e.1).isConnected.nonempty
    exact D.eq_of_mem_edgeSphere hx (he.subset hx)
  have h2 : (range D.blockInside).ncard = g := by
    rw [← image_univ, ncard_image_of_injective, ncard_univ, Nat.card_fin]
    intro v w hvw
    obtain ⟨x, hx⟩ := (D.isConnected_blockInside v).nonempty
    have hx' := hvw.subset hx
    obtain ⟨y, rfl⟩ := Quot.exists_rep x
    exact ((D.mk_mem_blockInside_iff v y).1 hx).1.symm.trans
      ((D.mk_mem_blockInside_iff w y).1 hx').1
  have h3 : excess (M := M) D.edgeSpheres = 2 * g - g + 1 := by
    have h4 : ((cutComponents D.edgeSpheres).ncard : ℤ) = g := by
      rw [D.cutComponents_edgeSpheres, h2]
    have h5 : (D.edgeSpheres.ncard : ℤ) = 2 * g := by exact_mod_cast h1
    show (D.edgeSpheres.ncard : ℤ) - (cutComponents D.edgeSpheres).ncard + 1 = _
    rw [h4, h5]
  omega

end FundamentalShadowLink
