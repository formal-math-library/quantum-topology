/-
The parts of one Euler characteristic are components.
-/
import Canon.Lemmas.StableMappingClass.Classifying.Proofs.Component
import Canon.Lemmas.StableMappingClass.HomSpaces.Proofs.Step

/-!
# The parts of one Euler characteristic are components

The members with positive boundary between two vertices, the outgoing one connected, fall into the
parts of one Euler characteristic, and each nonempty part is the component of a member with
connected surface.  Adding a bordism moves the part of `x` into that of `x` plus the
characteristic of the bordism, by an isomorphism in rational homology in the stable range.

## Main definitions

* `StableMappingClass.HomSpaces.bordismEuler W`: the Euler characteristic of a bordism.
* `StableMappingClass.HomSpaces.leftPart`: adding a bordism at the beginning, on the parts.

## Main results

* `StableMappingClass.HomSpaces.exists_mem_eulerPart`
* `StableMappingClass.HomSpaces.exists_component_eq_eulerPart`
* `StableMappingClass.HomSpaces.isHomologyIsoIn_leftPart`
* `StableMappingClass.HomSpaces.nonempty_eulerPart_source`
-/

open Bundle Set Filter Topology Function HigherBord CobordismProgram CategoryTheory Opposite
open AlgebraicTopology (eulerCharacteristic)
open StableMappingClass.PositiveBoundary (slice IsPositiveBordism slice_preimage_map slice_union)
open StableMappingClass.Classifying (toInfinity toInfinity_injective continuous_toInfinity Marking
  homSSet IsHomGraph
  constObj exists_bordism_graph_eq)
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace StableMappingClass.HomSpaces

variable {A B C : CobObj ComplexModel ComplexFibre 2 0}

/-- A member of a component has the Euler characteristic of the surface of the component at each
parameter. -/
theorem eulerCharacteristic_slice_of_mem_component {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [CompactSpace S] (K : Marking A B S)
    {D : SimplexCategoryᵒᵖ} {G : (homSSet A B).obj D} (hG : G ∈ K.component.obj D)
    (s : ExtSimplex D.unop.len) : eulerCharacteristic ↥(slice G.1 s) = eulerCharacteristic S := by
  obtain ⟨x, hx, hxs⟩ := Marking.exists_isParametrised_point hG s
  obtain ⟨e⟩ := nonempty_homeomorph_slice K hx (ExtSimplex.vertex 0)
  rw [← hxs (ExtSimplex.vertex 0)]
  exact (AlgebraicTopology.eulerCharacteristic_congr e).symm

/-- **A member with positive boundary is in the component of each of its vertices.** -/
theorem exists_component_mem (hB : ∀ s, IsConnected (slice B.cylinder s ∩ {p | p.2 = B.time s}))
    {D : SimplexCategoryᵒᵖ} {G : (homSSet A B).obj D} (hG : G ∈ (positiveHom A B).obj D) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) ∞ S) (_ : T2Space S) (_ : CompactSpace S) (K : Marking A B S)
      (o : Manifold.Orientation (𝓡∂ 2) S) (g r : ℕ),
      IsPositiveBordism K.base ∧ IsStructureOriented K.base.graph K.emb o ∧
      Surface.IsOfType S g r 0 ∧ 1 ≤ r ∧ G ∈ K.component.obj D ∧
      K.base.graph = GraphInf.map (fun _ : Fin 1 => (0 : Fin (D.unop.len + 1))) ⁻¹' G.1 := by
  let θ : D ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ D.unop 0).op
  have hG₀ : (homSSet A B).map θ G ∈ (positiveHom A B).obj (op ⦋0⦌) := (positiveHom A B).map θ hG
  obtain ⟨V, hV⟩ := ((homSSet A B).map θ G).2
  obtain ⟨W, hW⟩ := exists_bordism_graph_eq (constObj_zero A) (constObj_zero B) V
  have hWp : IsPositiveBordism W := fun s => by
    rw [hW, hV, Subsingleton.elim s (ExtSimplex.vertex 0)]
    exact hG₀ (ExtSimplex.vertex 0)
  obtain ⟨S, i₁, i₂, i₃, i₄, i₅, K, o, g, r, hK, ho, hS, hr⟩ :=
    exists_marking_connected W hWp hB
  obtain ⟨hV₀, hmem⟩ := mem_component_of_isOfType K K (hK.symm ▸ ho) (hK.symm ▸ ho) hS hS
  have hgr : K.base.graph = ((homSSet A B).map θ G).1 := by rw [hK, hW, hV]
  refine ⟨S, i₁, i₂, i₃, i₄, i₅, K, o, g, r, hK.symm ▸ hWp, hK.symm ▸ ho, hS, hr,
    Classifying.Marking.mem_component_of_map_mem θ G ?_, hgr⟩
  rwa [show (homSSet A B).map θ G = ⟨K.base.graph, hV₀⟩ from Subtype.ext hgr.symm]

/-- **The parts of one Euler characteristic cover the members with positive boundary.** -/
theorem exists_mem_eulerPart (hB : ∀ s, IsConnected (slice B.cylinder s ∩ {p | p.2 = B.time s}))
    {D : SimplexCategoryᵒᵖ} {G : (homSSet A B).obj D} (hG : G ∈ (positiveHom A B).obj D) :
    ∃ x, G ∈ (eulerPart A B x).obj D := by
  obtain ⟨S, _, _, _, _, _, K, o, g, r, -, -, -, -, hmem, -⟩ := exists_component_mem hB hG
  exact ⟨_, hG, eulerCharacteristic_slice_of_mem_component K hmem⟩

/-- A member with positive boundary and Euler characteristic `x` at one parameter is in the part
of `x`. -/
theorem mem_eulerPart_of_slice
    (hB : ∀ s, IsConnected (slice B.cylinder s ∩ {p | p.2 = B.time s}))
    {D : SimplexCategoryᵒᵖ} {G : (homSSet A B).obj D} (hG : G ∈ (positiveHom A B).obj D)
    {s : ExtSimplex D.unop.len} {x : ℤ} (hs : eulerCharacteristic ↥(slice G.1 s) = x) :
    G ∈ (eulerPart A B x).obj D := by
  obtain ⟨y, hy⟩ := exists_mem_eulerPart hB hG
  obtain rfl : y = x := (hy.2 s).symm.trans hs
  exact hy

/-- **The component of a connected member is the part of its Euler characteristic.** -/
theorem component_eq_eulerPart
    (hB : ∀ s, IsConnected (slice B.cylinder s ∩ {p | p.2 = B.time s})) {S : Type}
    [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    [T2Space S] [CompactSpace S] (K : Marking A B S) {o : Manifold.Orientation (𝓡∂ 2) S}
    (ho : IsStructureOriented K.base.graph K.emb o) {g r : ℕ} (hS : Surface.IsOfType S g r 0) :
    K.component = eulerPart A B (eulerCharacteristic S) := by
  have := hS.connectedSpace
  refine le_antisymm (component_le_eulerPart K (hB _).nonempty) fun D' G' hG' => ?_
  obtain ⟨S', _, _, _, _, _, K', o', g', r', -, ho', hS', -, hmem', hgr⟩ :=
    exists_component_mem hB hG'.1
  have hχ : eulerCharacteristic S' = eulerCharacteristic S :=
    (eulerCharacteristic_slice_of_mem_component K' hmem' (ExtSimplex.vertex 0)).symm.trans
      (hG'.2 (ExtSimplex.vertex 0))
  have hr' : r' = r := (card_circles_eq K' hS').symm.trans (card_circles_eq K hS)
  rw [eulerCharacteristic_eq_of_isOfType hS', eulerCharacteristic_eq_of_isOfType hS, hr'] at hχ
  obtain rfl : g' = g := by omega
  obtain ⟨hG₀, h⟩ := mem_component_of_isOfType K K' ho ho' hS hS'
  refine Classifying.Marking.mem_component_of_map_mem
    (SimplexCategory.const ⦋0⦌ D'.unop 0).op G' ?_
  rwa [show (homSSet A B).map (SimplexCategory.const ⦋0⦌ D'.unop 0).op G' =
    ⟨K'.base.graph, hG₀⟩ from Subtype.ext hgr.symm]

/-- **A nonempty part is the component of a member**, whose genus is given by `x` and by the
number of boundary circles of the two ends. -/
theorem exists_component_eq_eulerPart
    (hB : ∀ s, IsConnected (slice B.cylinder s ∩ {p | p.2 = B.time s})) {x : ℤ}
    {D : SimplexCategoryᵒᵖ} {G : (homSSet A B).obj D} (hG : G ∈ (eulerPart A B x).obj D) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) ∞ S) (_ : T2Space S) (_ : CompactSpace S) (K : Marking A B S)
      (o : Manifold.Orientation (𝓡∂ 2) S) (g r : ℕ),
      IsPositiveBordism K.base ∧ IsStructureOriented K.base.graph K.emb o ∧
      Surface.IsOfType S g r 0 ∧ 1 ≤ r ∧ K.component = eulerPart A B x ∧
      x = eulerCharacteristic S ∧ eulerCharacteristic S = 2 - 2 * g - r ∧
      r = Nat.card (_root_.ConnectedComponents ↥(endSet A B)) := by
  obtain ⟨S, i₁, i₂, i₃, i₄, i₅, K, o, g, r, hKp, ho, hS, hr, hmem, -⟩ :=
    exists_component_mem hB hG.1
  have hx : x = eulerCharacteristic S :=
    (hG.2 (ExtSimplex.vertex 0)).symm.trans
      (eulerCharacteristic_slice_of_mem_component K hmem (ExtSimplex.vertex 0))
  refine ⟨S, i₁, i₂, i₃, i₄, i₅, K, o, g, r, hKp, ho, hS, hr, ?_, hx,
    eulerCharacteristic_eq_of_isOfType hS, (card_circles_eq K hS).symm⟩
  exact hx ▸ component_eq_eulerPart hB K ho hS

/-- Adding a bordism at the beginning adds its Euler characteristic. -/
theorem unionLeft_mem_eulerPart {W : Bordism A B} (hW : IsPositiveBordism W)
    (hC : ∀ s, IsConnected (slice C.cylinder s ∩ {p | p.2 = C.time s})) {x : ℤ}
    {D : SimplexCategoryᵒᵖ} {G : (homSSet B C).obj D} (hG : G ∈ (eulerPart B C x).obj D) :
    (unionLeft W C).app D G ∈ (eulerPart A C (bordismEuler W + x)).obj D := by
  obtain ⟨S, _, _, _, _, _, K, o, g, r, -, -, hS, -, hmem, hgr⟩ := exists_component_mem hC hG.1
  obtain ⟨Sw, _, _, _, _, _, Kw, ow, hKw, -⟩ := exists_marking W
  refine mem_eulerPart_of_slice hC (unionLeft_mem hW hG.1) (s := ExtSimplex.vertex 0) ?_
  show eulerCharacteristic ↥(slice (GraphInf.map (fun _ => 0) ⁻¹' W.graph ∪ G.1)
    (ExtSimplex.vertex 0)) = _
  rw [slice_union, slice_preimage_const, ← ExtSimplex.map_vertex
    (fun _ : Fin 1 => (0 : Fin (D.unop.len + 1))) (0 : Fin 1), ← slice_preimage_map, ← hgr,
    ← hKw, eulerCharacteristic_slice_union Kw K ow o hS, eulerCharacteristic_eq_bordismEuler Kw,
    ← eulerCharacteristic_slice_of_mem_component K hmem (ExtSimplex.vertex 0), hG.2]

/-- Adding a bordism at the end adds its Euler characteristic. -/
theorem unionRight_mem_eulerPart {W : Bordism B C} (hW : IsPositiveBordism W)
    (hB : ∀ s, IsConnected (slice B.cylinder s ∩ {p | p.2 = B.time s}))
    (hC : ∀ s, IsConnected (slice C.cylinder s ∩ {p | p.2 = C.time s})) {x : ℤ}
    {D : SimplexCategoryᵒᵖ} {G : (homSSet A B).obj D} (hG : G ∈ (eulerPart A B x).obj D) :
    (unionRight A W).app D G ∈ (eulerPart A C (x + bordismEuler W)).obj D := by
  obtain ⟨S, _, _, _, _, _, K, o, g, r, -, -, hS, -, hmem, hgr⟩ := exists_component_mem hB hG.1
  obtain ⟨Sw, _, _, _, _, _, Kw, ow, gw, rw', hKw, -, hSw, -⟩ := exists_marking_connected W hW hC
  refine mem_eulerPart_of_slice hC (unionRight_mem hW hG.1) (s := ExtSimplex.vertex 0) ?_
  show eulerCharacteristic ↥(slice (G.1 ∪ GraphInf.map (fun _ => 0) ⁻¹' W.graph)
    (ExtSimplex.vertex 0)) = _
  rw [slice_union, slice_preimage_const, ← ExtSimplex.map_vertex
    (fun _ : Fin 1 => (0 : Fin (D.unop.len + 1))) (0 : Fin 1), ← slice_preimage_map, ← hgr,
    ← hKw, eulerCharacteristic_slice_union K Kw o ow hSw, eulerCharacteristic_eq_bordismEuler Kw,
    ← eulerCharacteristic_slice_of_mem_component K hmem (ExtSimplex.vertex 0), hG.2]

/-- A marked member, as a vertex of the part of its Euler characteristic. -/
theorem nonempty_eulerPart_of_marking (W : Bordism A B) (hW : IsPositiveBordism W)
    (hB : ∀ s, IsConnected (slice B.cylinder s ∩ {p | p.2 = B.time s})) :
    ∃ G : (homSSet A B).obj (op ⦋0⦌), G ∈ (eulerPart A B (bordismEuler W)).obj (op ⦋0⦌) := by
  obtain ⟨W', hW'⟩ := exists_bordism_graph_eq (constObj_zero A).symm (constObj_zero B).symm W
  refine ⟨⟨W.graph, W', hW'⟩,
    mem_eulerPart_of_slice hB (fun s => ?_) (s := ExtSimplex.vertex 0) rfl⟩
  rw [Subsingleton.elim s (ExtSimplex.vertex 0)]
  exact hW (ExtSimplex.vertex 0)

/-- **Between a later connected end and a fixed end there are no more circles.** -/
theorem card_endSet_le {A B C : CobObj ComplexModel ComplexFibre 2 0} (W : Bordism A B)
    (hW : IsPositiveBordism W)
    (hB : ∀ s, IsConnected (slice B.cylinder s ∩ {p | p.2 = B.time s}))
    (hC : ∀ s, IsConnected (slice C.cylinder s ∩ {p | p.2 = C.time s})) :
    Nat.card (_root_.ConnectedComponents ↥(endSet A C)) ≤
      Nat.card (_root_.ConnectedComponents ↥(endSet A B)) := by
  classical
  obtain ⟨S, _, _, _, _, _, K, o, g, r, hK, -, hS, hr⟩ := exists_marking_connected W hW hB
  have : Finite (_root_.ConnectedComponents ↥(endSet A B)) :=
    Nat.finite_of_card_ne_zero (by rw [card_circles_eq K hS]; omega)
  set v := ExtSimplex.vertex (0 : Fin 1)
  set a := A.time v
  have hab : a ≠ B.time v := (W.time_lt v).ne
  have hclosed : ∀ t, IsClosed (slice K.base.graph v ∩ {p | p.2 = t}) := fun t => by
    rw [K.slice_base]
    exact (isCompact_range (continuous_toInfinity.comp
      K.emb.contMDiff.continuous)).isClosed.inter (isClosed_eq continuous_snd continuous_const)
  have hPcl : IsClosed (slice A.cylinder v ∩ {p | p.2 = a}) :=
    slice_inter_left K.base ▸ hclosed a
  have hQcl : IsClosed (slice B.cylinder v ∩ {p | p.2 = B.time v}) :=
    slice_inter_right K.base ▸ hclosed (B.time v)
  obtain ⟨q, hq⟩ := (hC v).nonempty
  let g₀ : (ℕ → ℝ) × ℝ → (ℕ → ℝ) × ℝ := fun p => if p.2 = a then p else q
  have hg₀ : ContinuousOn g₀ (endSet A B) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ hPcl hQcl
    · exact continuousOn_id.congr fun p hp => if_pos hp.2
    · exact continuousOn_const.congr fun p hp => if_neg fun h => hab (h.symm.trans hp.2)
  have hmaps : MapsTo g₀ (endSet A B) (endSet A C) := fun p hp => by
    rcases hp with hp | hp
    · exact Or.inl (show g₀ p ∈ _ by rw [show g₀ p = p from if_pos hp.2]; exact hp)
    · exact Or.inr (show g₀ p ∈ _ by
        rw [show g₀ p = q from if_neg fun h => hab (h.symm.trans hp.2)]; exact hq)
  let f : ↥(endSet A B) → ↥(endSet A C) := hmaps.restrict g₀ _ _
  have hf : Continuous f := hg₀.mapsToRestrict hmaps
  refine Nat.card_le_card_of_surjective hf.connectedComponentsMap fun c => ?_
  obtain ⟨⟨p, hp⟩, rfl⟩ := ConnectedComponents.surjective_coe c
  rcases hp with hp | hp
  · refine ⟨ConnectedComponents.mk ⟨p, Or.inl hp⟩, ?_⟩
    exact congrArg ConnectedComponents.mk (Subtype.ext (if_pos hp.2 :))
  · obtain ⟨p₀, hp₀⟩ := (hB v).nonempty
    refine ⟨ConnectedComponents.mk ⟨p₀, Or.inr hp₀⟩, ?_⟩
    refine ConnectedComponents.coe_eq_coe'.2 ?_
    have hv : (f ⟨p₀, Or.inr hp₀⟩ : (ℕ → ℝ) × ℝ) = q :=
      if_neg fun h => hab (h.symm.trans hp₀.2)
    have hpre : _root_.IsPreconnected ((Subtype.val : ↥(endSet A C) → (ℕ → ℝ) × ℝ) ⁻¹'
        (slice C.cylinder v ∩ {x | x.2 = C.time v})) := by
      rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        inter_eq_right.2 (show _ ⊆ endSet A C from subset_union_right)]
      exact (hC v).isPreconnected
    refine hpre.subset_connectedComponent (x := ⟨p, Or.inr hp⟩) hp ?_
    show _ ∈ slice C.cylinder v ∩ {x | x.2 = C.time v}
    rw [hv]
    exact hq

/-- Adding a bordism at the beginning, on the parts. -/
def leftPart {W : Bordism A B} (hW : IsPositiveBordism W)
    (hC : ∀ s, IsConnected (slice C.cylinder s ∩ {p | p.2 = C.time s})) (x : ℤ) :
    (eulerPart B C x : SSet.{0}) ⟶ eulerPart A C (bordismEuler W + x) where
  app D := ↾fun G => ⟨(unionLeft W C).app D G.1, unionLeft_mem_eulerPart hW hC G.2⟩
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun G =>
    Subtype.ext (NatTrans.naturality_apply (unionLeft W C) θ G.1)

/-- An isomorphism in homology between components is one between equal parts. -/
theorem isHomologyIsoIn_of_eq {Y Y' : SSet.{0}} {P Q : Y.Subcomplex} {P' Q' : Y'.Subcomplex}
    (hP : P = Q) (hP' : P' = Q') {v : Y ⟶ Y'} {vc : (P : SSet.{0}) ⟶ P'}
    {ψ : (Q : SSet.{0}) ⟶ Q'} (hvc : vc ≫ P'.ι = P.ι ≫ v) (hψ : ψ ≫ Q'.ι = Q.ι ≫ v) {n : ℕ}
    (h : IsHomologyIsoIn ℚ n vc) : IsHomologyIsoIn ℚ n ψ := by
  subst hP hP'
  obtain rfl : vc = ψ := (cancel_mono P'.ι).1 (hvc.trans hψ.symm)
  exact h

/-- **Adding a bordism at the beginning is an isomorphism in rational homology between parts in
the stable range.** -/
theorem isHomologyIsoIn_leftPart {W : Bordism A B} (hW : IsPositiveBordism W)
    (hC : ∀ s, IsConnected (slice C.cylinder s ∩ {p | p.2 = C.time s})) {x : ℤ}
    {D : SimplexCategoryᵒᵖ} {G : (homSSet B C).obj D} (hG : G ∈ (eulerPart B C x).obj D) {n : ℕ}
    (hn : 2 * (3 * n + 3 : ℤ) + Nat.card (_root_.ConnectedComponents ↥(endSet B C)) ≤ 2 - x) :
    IsHomologyIsoIn ℚ n (leftPart hW hC x) := by
  obtain ⟨S, _, _, _, _, _, K, o, g, r, hKp, ho, hS, hr, hKx, hx, hχ, hcard⟩ :=
    exists_component_eq_eulerPart hC hG
  rw [← hcard, hx, hχ] at hn
  obtain ⟨S', _, _, _, _, _, K', o', g', r', hK', ho', hS', -, hadd, hstep⟩ :=
    exists_step_left W hW K hKp ho hS hr hC
  obtain ⟨vc, hvc, hiso⟩ := hstep n (by omega)
  refine isHomologyIsoIn_of_eq hKx ?_ hvc rfl hiso
  rw [component_eq_eulerPart hC K' (hK'.symm ▸ ho') hS', hadd, hx]

/-- **The part of the source is nonempty in large genus.**  If members of all genera from `g₀` on
exist, each part whose union with a fixed bordism has large enough genus is nonempty. -/
theorem nonempty_eulerPart_source {W : Bordism A B} (hW : IsPositiveBordism W)
    (hC : ∀ s, IsConnected (slice C.cylinder s ∩ {p | p.2 = C.time s})) {g₀ : ℕ}
    (hex : ∀ g, g₀ ≤ g → ∃ V : Bordism B C, IsPositiveBordism V ∧
      ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
        (_ : IsManifold (𝓡∂ 2) ∞ S) (_ : T2Space S) (_ : CompactSpace S) (K : Marking B C S)
        (n : ℕ), K.base = V ∧ Surface.IsOfType S g n 0)
    {y : ℤ} {D : SimplexCategoryᵒᵖ} {G : (homSSet A C).obj D}
    (hG : G ∈ (eulerPart A C y).obj D)
    (hy : 2 * (g₀ : ℤ) + Nat.card (_root_.ConnectedComponents ↥(endSet B C)) ≤
      2 - (y - bordismEuler W)) :
    ∃ G' : (homSSet B C).obj (op ⦋0⦌),
      G' ∈ (eulerPart B C (y - bordismEuler W)).obj (op ⦋0⦌) := by
  have hex' : ∀ g, g₀ ≤ g → ∃ G' : (homSSet B C).obj (op ⦋0⦌), G' ∈ (eulerPart B C
      (2 - 2 * (g : ℤ) - Nat.card (_root_.ConnectedComponents ↥(endSet B C)))).obj (op ⦋0⦌) := by
    intro g hg
    obtain ⟨V, hV, S, _, _, _, _, _, K, n, hK, hS⟩ := hex g hg
    rw [card_circles_eq K hS, ← eulerCharacteristic_eq_of_isOfType hS,
      eulerCharacteristic_eq_bordismEuler K, hK]
    exact nonempty_eulerPart_of_marking V hV hC
  obtain ⟨G₀, hG₀⟩ := hex' g₀ le_rfl
  obtain ⟨_, _, _, _, _, _, -, -, gA, rA, -, -, -, -, -, hxA, hχA, hrA⟩ :=
    exists_component_eq_eulerPart hC hG
  obtain ⟨_, _, _, _, _, _, -, -, gL, rL, -, -, -, -, -, hxL, hχL, hrL⟩ :=
    exists_component_eq_eulerPart hC (unionLeft_mem_eulerPart hW hC hG₀)
  rw [hχA] at hxA
  rw [hχL] at hxL
  obtain ⟨G', hG'⟩ := hex' (g₀ + gA - gL) (by omega)
  refine ⟨G', ?_⟩
  convert hG' using 3
  omega

end StableMappingClass.HomSpaces
