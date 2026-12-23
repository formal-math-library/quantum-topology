/-
The lifts of the pieces of a manifold cut along tori.
-/
import Canon.Lemmas.Covering.PreimageComponent
import Canon.Lemmas.Covering.ProdMap
import Canon.Lemmas.Manifold3.CutAlongCover
import Canon.Lemmas.Manifold3.CutAlongLabels
import Canon.Manifold3.Incompressible
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The lifts of the pieces

Let `p : E → M` be a covering by a simply connected space, let `M` be cut along `S` by the
neighbourhood `c`, leaving `N`, and let `A` be a set off the neighbourhood, as `∂M` is.  A lift of
a piece is a component `W` of `p ⁻¹' N`.  When every component of `S` is a torus that is injective
on fundamental groups, the components of `p ⁻¹' S` are planes and a lift is a retract of `E`, so it
is the universal cover of its piece.

The label of a point is its cell for the preimage of `A` and the closed bands, and seen from a
lift `W` it is `Manifold3.CutSides.sideLabel`.  Both are constant on a connected part of that
preimage and natural under deck transformations, a deck transformation that fixes a label other
than a point fixes a component over `S` or over `A`, each other lift has one label seen from `W`,
and at most one lift gives four given points four different labels.

## Main results

* `Manifold3.Additivity.tietzeExtension_component_preimage`: the planes over the tori.
* `Manifold3.Additivity.piece_isRetractOf`: a lift is a retract.
* `Manifold3.Additivity.image_piece`: a lift maps onto its piece.
* `Manifold3.Additivity.subsingleton_lifts_injective_sideLabel`: one lift for four points.
* `Manifold3.Additivity.image_cell_eq`, `Manifold3.Additivity.image_sideLabel_eq`: naturality.
* `Manifold3.Additivity.sideLabel_stabiliser`, `Manifold3.Additivity.cell_stabiliser`.
-/

noncomputable section

open Set Topology Function

universe u v

namespace Manifold3.Additivity

variable {E : Type u} {M : Type v} [TopologicalSpace E] [TopologicalSpace M] {p : E → M}

omit [TopologicalSpace M] in
/-- Deck transformations fix preimages. -/
theorem image_preimage_eq_of_deck {g : E ≃ₜ E} (hg : ∀ e, p (g e) = p e) (A : Set M) :
    g '' (p ⁻¹' A) = p ⁻¹' A := by
  ext e
  obtain ⟨e, rfl⟩ := g.surjective e
  rw [g.injective.mem_set_image, mem_preimage, mem_preimage, hg]

/-- A component over a set is a component over one component of it. -/
theorem connectedComponentIn_preimage (hp : Continuous p) {A : Set M} {e : E} (he : p e ∈ A) :
    connectedComponentIn (p ⁻¹' A) e =
      connectedComponentIn (p ⁻¹' connectedComponentIn A (p e)) e := by
  refine Subset.antisymm ?_
    (connectedComponentIn_mono e (preimage_mono (connectedComponentIn_subset _ _)))
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn he) (image_subset_iff.1 ?_)
  exact (isPreconnected_connectedComponentIn.image p hp.continuousOn).subset_connectedComponentIn
    ⟨e, mem_connectedComponentIn he, rfl⟩
    (image_subset_iff.2 (connectedComponentIn_subset _ _))

/-- The component of a point of a subspace is the component of the point in the set. -/
theorem val_image_connectedComponent {A : Set E} (x : A) :
    Subtype.val '' connectedComponent x = connectedComponentIn A (x : E) :=
  (connectedComponentIn_eq_image x.2).symm

/-- **Planes over injective tori**: over a component of `S` that is a torus injective on
fundamental groups, a component of the preimage is an absolute extensor. -/
theorem tietzeExtension_component_preimage [SimplyConnectedSpace E] (hp : IsCoveringMap p)
    {S : Set M} (x : ↥(p ⁻¹' S)) (eT : ↥(connectedComponentIn S (p x)) ≃ₜ Circle × Circle)
    (hinj : IsPi1Injective (connectedComponentIn S (p x))) :
    TietzeExtension.{u} ↥(connectedComponent x) := by
  set T := connectedComponentIn S (p x) with hT
  have hθ : IsCoveringMap (eT.symm ∘ Prod.map Circle.exp Circle.exp) :=
    (Circle.isCoveringMap_exp.prodMap Circle.isCoveringMap_exp).homeomorph_comp eT.symm
  have hθs : Surjective (eT.symm ∘ Prod.map Circle.exp Circle.exp) :=
    eT.symm.surjective.comp (Circle.exp_surjective.prodMap Circle.exp_surjective)
  have : LocallyPathConnectedSpace T := (hθ.isQuotientMap hθs).locallyPathConnectedSpace
  have : PathConnectedSpace T := hθs.pathConnectedSpace hθ.continuous
  obtain ⟨φ⟩ := hp.nonempty_homeomorph_component_inter_preimage (A := T) (B := T) subset_rfl
    (fun b g => ⟨g, by induction g using Path.Homotopic.Quotient.ind with | mk γ => rfl⟩) hinj
    (e := (x : E)) (mem_connectedComponentIn (F := S) x.2) hθ hθs
  have hset : Subtype.val '' connectedComponent x =
      connectedComponentIn (p ⁻¹' T) x ∩ p ⁻¹' T := by
    rw [inter_eq_left.2 (connectedComponentIn_subset _ _), val_image_connectedComponent,
      hT, ← connectedComponentIn_preimage hp.continuous (A := S) x.2]
  let ψ : ↥(connectedComponent x) ≃ₜ
      ↥(connectedComponentIn (p ⁻¹' T) x ∩ p ⁻¹' T) :=
    (IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr hset)
  exact TietzeExtension.of_homeo (ψ.trans φ)

variable (hp : IsCoveringMap p) {S N A : Set M} {c : S × ℝ → M} (hc : IsOpenEmbedding c)
  (hc0 : ∀ s : S, c (s, 0) = s) (hcl : IsClosed (c '' {q | q.2 ∈ Icc (-1 : ℝ) 1}))
  (hN : N = (c '' {q | q.2 ∈ Ioo (-1 : ℝ) 1})ᶜ) (hA : Disjoint A (range c))

include hp hc hc0 hcl hN in
/-- The lifted neighbourhood, in the form the lemmas on sides take. -/
theorem exists_lift :
    ∃ b : ↥(p ⁻¹' S) × ℝ → E, IsOpenEmbedding b ∧
      IsClosed (b '' {q | q.2 ∈ Icc (-1 : ℝ) 1}) ∧
      p ⁻¹' N = (b '' {q | q.2 ∈ Ioo (-1 : ℝ) 1})ᶜ ∧
      b '' {q | q.2 ∈ Icc (-1 : ℝ) 1} = p ⁻¹' (c '' {q | q.2 ∈ Icc (-1 : ℝ) 1}) ∧
      (∀ x, b (x, 0) = x) ∧ (∀ x t, p (b (x, t)) = c (⟨p x, x.2⟩, t)) := by
  obtain ⟨b, hb, hb0, hpb, hbA⟩ := hp.exists_collar_preimage hc hc0
  exact ⟨b, hb, hbA (Icc (-1) 1) ▸ hcl.preimage hp.continuous, by rw [hbA, hN]; rfl,
    hbA (Icc (-1) 1), hb0, hpb⟩

omit [TopologicalSpace E] [TopologicalSpace M] in
include hA in
/-- The preimage of `A` is off a lifted neighbourhood. -/
theorem disjoint_range_lift {b : ↥(p ⁻¹' S) × ℝ → E}
    (hpb : ∀ x t, p (b (x, t)) = c (⟨p x, x.2⟩, t)) : Disjoint (p ⁻¹' A) (range b) :=
  disjoint_left.2 fun _ hv ⟨q, hq⟩ =>
    disjoint_left.1 hA hv ⟨_, (hpb q.1 q.2).symm.trans (congrArg p hq)⟩

omit [TopologicalSpace M] in
/-- A deck transformation maps a lift of a piece to the lift at the image point. -/
theorem image_piece_eq {g : E ≃ₜ E} (hg : ∀ e, p (g e) = p e) (N : Set M) {w : E}
    (hw : p w ∈ N) :
    g '' connectedComponentIn (p ⁻¹' N) w = connectedComponentIn (p ⁻¹' N) (g w) := by
  rw [g.image_connectedComponentIn (show w ∈ p ⁻¹' N from hw), image_preimage_eq_of_deck hg]

include hp in
/-- **A lift maps onto its piece.** -/
theorem image_piece [LocallyPathConnectedSpace N] {w : E} (hw : p w ∈ N) :
    p '' connectedComponentIn (p ⁻¹' N) w = connectedComponentIn N (p w) :=
  hp.image_connectedComponentIn_preimage hw

omit [TopologicalSpace M] in
/-- A connected set over `N` that meets a lift of a piece lies in it. -/
theorem subset_piece {K : Set E} (hK : IsPreconnected K) (hKN : ∀ e ∈ K, p e ∈ N) {w e : E}
    (he : e ∈ K) (heW : e ∈ connectedComponentIn (p ⁻¹' N) w) :
    K ⊆ connectedComponentIn (p ⁻¹' N) w := by
  rw [connectedComponentIn_eq heW]
  exact hK.subset_connectedComponentIn he hKN

variable [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]

include hp hc hc0 hcl hN in
/-- **A lift of a piece is a retract** when the components of `S` are injective tori. -/
theorem piece_isRetractOf [NormalSpace E]
    (htor : ∀ y ∈ S, IsPi1Injective (connectedComponentIn S y) ∧
      Nonempty (↥(connectedComponentIn S y) ≃ₜ Circle × Circle)) {w : E} (hw : p w ∈ N) :
    (connectedComponentIn (p ⁻¹' N) w).IsRetractOf univ := by
  obtain ⟨b, hb, hbcl, hbN, -, -, -⟩ := exists_lift hp hc hc0 hcl hN
  exact CutSides.isRetractOf hb hbcl hbN (fun x =>
    tietzeExtension_component_preimage hp x (htor _ x.2).2.some (htor _ x.2).1) hw

include hp hc hc0 hcl hN in
/-- The other lifts have one label each. -/
theorem sideLabel_eq_of_lift {w w' x y : E} (hw : p w ∈ N)
    (hne : connectedComponentIn (p ⁻¹' N) w ≠ connectedComponentIn (p ⁻¹' N) w')
    (hx : x ∈ connectedComponentIn (p ⁻¹' N) w') (hy : y ∈ connectedComponentIn (p ⁻¹' N) w') :
    CutSides.sideLabel (p ⁻¹' A) (connectedComponentIn (p ⁻¹' N) w) x =
      CutSides.sideLabel (p ⁻¹' A) (connectedComponentIn (p ⁻¹' N) w) y := by
  obtain ⟨b, hb, hbcl, hbN, -, -, -⟩ := exists_lift hp hc hc0 hcl hN
  exact CutSides.sideLabel_eq_of_isPreconnected_compl hb hbcl hbN hw _
    isPreconnected_connectedComponentIn (disjoint_left.2 fun v hv hv' =>
      hne ((connectedComponentIn_eq hv').trans (connectedComponentIn_eq hv).symm)) hx hy

include hp hc hc0 hcl hN in
/-- **At most one lift gives four points four labels.** -/
theorem subsingleton_lifts_injective_sideLabel (x : Fin 4 → E) :
    {W : Set E | (∃ w, p w ∈ N ∧ W = connectedComponentIn (p ⁻¹' N) w) ∧
      Injective fun i => CutSides.sideLabel (p ⁻¹' A) W (x i)}.Subsingleton := by
  obtain ⟨b, hb, hbcl, hbN, -, -, -⟩ := exists_lift hp hc hc0 hcl hN
  exact CutSides.subsingleton_pieces_injective_sideLabel hb hbcl hbN (p ⁻¹' A) x

include hp hc hc0 hcl hN hA in
/-- **One label for each connected set over `A` and the bands.** -/
theorem sideLabel_eq_of_isPreconnected (hAc : IsClosed A) {w : E} (hw : p w ∈ N) {K : Set E}
    (hK : IsPreconnected K) (hKA : ∀ e ∈ K, p e ∈ A ∪ c '' {q | q.2 ∈ Icc (-1 : ℝ) 1})
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) :
    CutSides.sideLabel (p ⁻¹' A) (connectedComponentIn (p ⁻¹' N) w) x =
      CutSides.sideLabel (p ⁻¹' A) (connectedComponentIn (p ⁻¹' N) w) y := by
  obtain ⟨b, hb, hbcl, hbN, hband, -, hpb⟩ := exists_lift hp hc hc0 hcl hN
  have hZb := disjoint_range_lift hA hpb
  have hd : Disjoint (p ⁻¹' A) (b '' {q | q.2 ∈ Icc (-1 : ℝ) 1}) :=
    hZb.mono_right (image_subset_range _ _)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hK _ _ (hAc.preimage hp.continuous) hbcl
    (fun e he => by rw [hband]; exact hKA e he) (by rw [hd.inter_eq, inter_empty]) with h | h
  · exact CutSides.sideLabel_eq_of_isPreconnected_subset hb hbcl hbN hZb hw hK h hx hy
  · obtain ⟨⟨s, t⟩, ht, rfl⟩ := h hx
    obtain ⟨⟨s', t'⟩, ht', rfl⟩ := h hy
    have hKsub : K ⊆ b '' (connectedComponent s ×ˢ Icc (-1 : ℝ) 1) := by
      rw [← CutSides.connectedComponentIn_band hb hbcl hZb s ht]
      exact hK.subset_connectedComponentIn hx (h.trans subset_union_right)
    obtain ⟨q, hq, hqe⟩ := hKsub hy
    obtain rfl := hb.injective hqe
    rw [CutSides.sideLabel_band hb hbcl hbN hw _ mem_connectedComponent ht,
      CutSides.sideLabel_band hb hbcl hbN hw _ hq.1 ht']

include hp hc hc0 hcl hN in
/-- **Naturality of the labels seen from a lift.** -/
theorem image_sideLabel_eq {g : E ≃ₜ E} (hg : ∀ e, p (g e) = p e) {w : E} (hw : p w ∈ N) (x : E) :
    g '' CutSides.sideLabel (p ⁻¹' A) (connectedComponentIn (p ⁻¹' N) w) x =
      CutSides.sideLabel (p ⁻¹' A) (connectedComponentIn (p ⁻¹' N) (g w)) (g x) := by
  obtain ⟨b, hb, hbcl, hbN, -, -, -⟩ := exists_lift hp hc hc0 hcl hN
  exact CutSides.image_sideLabel hb hbcl hbN g (image_preimage_eq_of_deck hg N)
    (image_preimage_eq_of_deck hg A) hw x

omit [TopologicalSpace M] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- **Naturality of the cells.** -/
theorem image_cell_eq {g : E ≃ₜ E} (hg : ∀ e, p (g e) = p e) (D : Set M) (x : E) :
    g '' CutSides.cell (p ⁻¹' D) x = CutSides.cell (p ⁻¹' D) (g x) := by
  rw [CutSides.image_cell, image_preimage_eq_of_deck hg]

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
include hp in
/-- A deck transformation that fixes a set of the lifted neighbourhood over a component fixes the
component. -/
theorem image_component_eq_of_image_band {b : ↥(p ⁻¹' S) × ℝ → E} (hb : IsOpenEmbedding b)
    (hb0 : ∀ x, b (x, 0) = x) (hpb : ∀ x t, p (b (x, t)) = c (⟨p x, x.2⟩, t))
    {g : E ≃ₜ E} (hg : ∀ e, p (g e) = p e) (s : ↥(p ⁻¹' S)) {J : Set ℝ} (hJ : J.Nonempty)
    (h : g '' (b '' (connectedComponent s ×ˢ J)) = b '' (connectedComponent s ×ˢ J)) :
    g '' connectedComponentIn (p ⁻¹' S) s = connectedComponentIn (p ⁻¹' S) s := by
  let gB : ↥(p ⁻¹' S) → ↥(p ⁻¹' S) := fun y => ⟨g y, by
    rw [mem_preimage, hg]; exact y.2⟩
  have hgB : ∀ y t, g (b (y, t)) = b (gB y, t) := fun y t =>
    hp.collar_equivariant hb.continuous hb0 hpb g.continuous hg rfl t
  rw [← val_image_connectedComponent, image_image]
  conv_rhs => rw [← CutSides.image_eq_of_image_level hb g gB hgB hJ h, image_image]

include hp hc hc0 hcl hN hA in
/-- **Stabilisers of labels**: the label of a point seen from a lift is the point, or a component
over `S` or over `A` is fixed by every deck transformation that fixes the lift and the label. -/
theorem sideLabel_stabiliser {w : E} (hw : p w ∈ N) (x : E) :
    CutSides.sideLabel (p ⁻¹' A) (connectedComponentIn (p ⁻¹' N) w) x = {x} ∨
      ∃ T : Set M, (T = S ∨ T = A) ∧ ∃ e, p e ∈ T ∧ ∀ g : E ≃ₜ E, (∀ v, p (g v) = p v) →
        g '' connectedComponentIn (p ⁻¹' N) w = connectedComponentIn (p ⁻¹' N) w →
        g '' CutSides.sideLabel (p ⁻¹' A) (connectedComponentIn (p ⁻¹' N) w) x =
          CutSides.sideLabel (p ⁻¹' A) (connectedComponentIn (p ⁻¹' N) w) x →
        g '' connectedComponentIn (p ⁻¹' T) e = connectedComponentIn (p ⁻¹' T) e := by
  obtain ⟨b, hb, hbcl, hbN, -, hb0, hpb⟩ := exists_lift hp hc hc0 hcl hN
  rcases CutSides.sideLabel_cases hb hbcl hbN (disjoint_range_lift hA hpb) hw x with
    h | ⟨s, σ, -, -, hLW⟩ | ⟨hxA, h⟩
  · exact Or.inl h
  · refine Or.inr ⟨S, Or.inl rfl, s, s.2, fun g hg hgW hgL => ?_⟩
    refine image_component_eq_of_image_band hp hb hb0 hpb hg s (singleton_nonempty σ) ?_
    rw [← hLW, image_inter g.injective, hgL, hgW]
  · exact Or.inr ⟨A, Or.inr rfl, x, hxA, fun g _ _ hgL => by rwa [← h]⟩

omit [SimplyConnectedSpace E] in
include hp hc hc0 hcl hN hA in
/-- **Stabilisers of cells**: the cell of a point is the point, or a component over `S` or over
`A` is fixed by every deck transformation that fixes the cell. -/
theorem cell_stabiliser (hAc : IsClosed A) (x : E) :
    CutSides.cell (p ⁻¹' (A ∪ c '' {q | q.2 ∈ Icc (-1 : ℝ) 1})) x = {x} ∨
      ∃ T : Set M, (T = S ∨ T = A) ∧ ∃ e, p e ∈ T ∧ ∀ g : E ≃ₜ E, (∀ v, p (g v) = p v) →
        g '' CutSides.cell (p ⁻¹' (A ∪ c '' {q | q.2 ∈ Icc (-1 : ℝ) 1})) x =
          CutSides.cell (p ⁻¹' (A ∪ c '' {q | q.2 ∈ Icc (-1 : ℝ) 1})) x →
        g '' connectedComponentIn (p ⁻¹' T) e = connectedComponentIn (p ⁻¹' T) e := by
  obtain ⟨b, hb, hbcl, hbN, hband, hb0, hpb⟩ := exists_lift hp hc hc0 hcl hN
  rw [preimage_union, ← hband]
  rcases CutSides.cell_cases hb hbcl (disjoint_range_lift hA hpb) (hAc.preimage hp.continuous) x
    with h | ⟨s, h⟩ | ⟨hxA, h⟩
  · exact Or.inl h
  · refine Or.inr ⟨S, Or.inl rfl, s, s.2, fun g hg hgL => ?_⟩
    refine image_component_eq_of_image_band hp hb hb0 hpb hg s
      (nonempty_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1)) ?_
    rwa [← h]
  · exact Or.inr ⟨A, Or.inr rfl, x, hxA, fun g _ hgL => by rwa [← h]⟩

end Manifold3.Additivity

end
