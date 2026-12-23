import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Least
import Canon.Other.Proofs.Lemmas.Manifold.PL.DiscZeroSet
import Canon.Other.Proofs.Lemmas.Manifold.PL.PLBall
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LoopBridge.Disc
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.DiscAcyclic
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.RootCocycle
import Mathlib.Analysis.Normed.Module.Connected

/-!
# A disc gives an acyclic pattern of odd count

A piecewise-linear disc in a polyhedral triangulation, moved to be a part of a zero set, leaves a
pattern. The pattern is acyclic as the disc is simply connected. Its boundary arcs make up the rim,
so when a function on the boundary has no square root on the rim the count on the edges dual to
the root cocycle is odd.

## Main results

* `Canon.Triangulation.exists_isOddSpanning`
-/

open Set Topology Geometry

noncomputable section

namespace Canon

namespace Triangulation

variable {M : Type*} [TopologicalSpace M] {T : Triangulation M}

namespace IsDiscCut

variable {K' : SimplicialComplex ℝ (Fin T.numVertices → ℝ)}
  {h : (Fin T.numVertices → ℝ) → ℝ} {D : Set (Fin T.numVertices → ℝ)} (C : T.IsDiscCut K' h D)
  {a τ τ' : Finset (Fin T.numVertices → ℝ)} {F G : Finset (Fin T.numVertices)}
  {x z : Fin T.numVertices → ℝ}

/-- The segments of the part in the boundary. -/
def rimLinks : Set (Finset (Fin T.numVertices → ℝ)) :=
  {τ | ∃ F, T.tetraComplex.IsBoundaryTriangle F ∧ τ ∈ C.links F}

include C

/-- A point common to two segments lies on a crossed face of both. -/
theorem exists_common_face (hτ : τ ∈ C.links F) (hτ' : τ' ∈ C.links G) (hz : z ∈ zeroCell K' h τ)
    (hz' : z ∈ zeroCell K' h τ') :
    ∃ σ ∈ C.piece.faces, σ ⊆ τ ∧ σ ⊆ τ' ∧ z ∈ openFace σ := by
  obtain ⟨hτP, -, -⟩ := C.mem_links.1 hτ
  obtain ⟨hτK, -, hτD⟩ := C.piece.mem_faces.1 hτP
  obtain ⟨σ, hσ, hzσ⟩ := C.piece.exists_mem_faces (hτD hz)
  have hσK := (C.piece.mem_faces.1 hσ).1
  exact ⟨σ, hσ, face_subset_of_mem hσK hτK hzσ hz.1, face_subset_of_mem hσK
    (C.piece.mem_faces.1 (C.mem_links.1 hτ').1).1 hzσ hz'.1, hzσ⟩

/-- Segments of one triangle with a common point have joined ends. -/
theorem joined_of_meet (hτ : τ ∈ C.links F) (hτ' : τ' ∈ C.links F) (hz : z ∈ zeroCell K' h τ)
    (hz' : z ∈ zeroCell K' h τ') {b b' : Finset (Fin T.numVertices → ℝ)} (hb : b ∈ C.nodes F)
    (hbτ : b ⊆ τ) (hb' : b' ∈ C.nodes F) (hbτ' : b' ⊆ τ') : C.Joined F b b' := by
  obtain ⟨σ, hσ, hστ, hστ', -⟩ := C.exists_common_face hτ hτ' hz hz'
  obtain ⟨e, heσ, he₂, hec⟩ := (C.piece.mem_faces.1 hσ).2.1.exists_edge
  have he := C.mem_nodes_of_link hτ (heσ.trans hστ) he₂ hec
  exact C.joined_trans (C.joined_of_link hτ hbτ (heσ.trans hστ) hb he)
    (C.joined_of_link hτ' (heσ.trans hστ') hbτ' he hb')

/-- Segments of two triangles meet only in a point on both rims. -/
theorem exists_rim_of_meet (hF : F ∈ T.tetraComplex.triangles) (hG : G ∈ T.tetraComplex.triangles)
    (hFG : F ≠ G) (hτ : τ ∈ C.links F) (hτ' : τ' ∈ C.links G) (hz : z ∈ zeroCell K' h τ)
    (hz' : z ∈ zeroCell K' h τ') :
    ∃ σ, σ ∈ C.nodes F ∧ σ ∈ C.nodes G ∧ T.carrier σ ≠ F ∧ T.carrier σ ≠ G ∧ σ ⊆ τ ∧ σ ⊆ τ' ∧
      z = zeroPoint K' h σ := by
  obtain ⟨σ, hσ, hστ, hστ', hzσ⟩ := C.exists_common_face hτ hτ' hz hz'
  obtain ⟨hσK, hσc, -⟩ := C.piece.mem_faces.1 hσ
  obtain ⟨hτP, -, hτF⟩ := C.mem_links.1 hτ
  obtain ⟨hτP', -, hτG⟩ := C.mem_links.1 hτ'
  have h₁ : T.carrier σ ⊆ F := hτF ▸ C.carrier_mono hσK (C.piece.mem_faces.1 hτP).1 hστ
  have h₂ : T.carrier σ ⊆ G := hτG ▸ C.carrier_mono hσK (C.piece.mem_faces.1 hτP').1 hστ'
  have hF₃ := ((mem_triangles_iff C.manifold).1 hF).2
  have hG₃ := ((mem_triangles_iff C.manifold).1 hG).2
  have hne₁ : T.carrier σ ≠ F := fun e ↦
    hFG (Finset.eq_of_subset_of_card_le (e ▸ h₂) (by omega))
  have hne₂ : T.carrier σ ≠ G := fun e ↦
    hFG (Finset.eq_of_subset_of_card_le (e ▸ h₁) (by omega)).symm
  have hcard : σ.card = 2 := le_antisymm
    (by
      have := (C.card_carrier hσK).1
      have := Finset.card_lt_card (h₁.ssubset_of_ne hne₁)
      omega) hσc.two_le_card
  refine ⟨σ, C.mem_nodes.2 ⟨hσ, hcard, h₁⟩, C.mem_nodes.2 ⟨hσ, hcard, h₂⟩, hne₁, hne₂, hστ,
    hστ', ?_⟩
  exact eq_of_mem_zeroCell hσK hcard hσc ⟨openFace_subset_convexHull σ hzσ, hz.2⟩
    (C.zeroPoint_spec hσ).2.1

/-- The rim is the union of the segments in the boundary. -/
theorem mem_rim_iff : x ∈ D ∩ plBoundary 3 T.geometricComplex.space ↔
    ∃ τ ∈ C.rimLinks, x ∈ zeroCell K' h τ := by
  constructor
  · rintro ⟨hx, hxb⟩
    obtain ⟨σ, hσ, hxσ⟩ := C.piece.exists_mem_faces hx
    obtain ⟨hσK, hσc, -⟩ := C.piece.mem_faces.1 hσ
    obtain ⟨hcf, hsub⟩ := C.carrier_spec hσK
    obtain ⟨F, hF, hsF⟩ := exists_isBoundaryTriangle_superset C.manifold hcf (hsub hxσ) hxb
    have hxc : x ∈ zeroCell K' h σ :=
      ⟨openFace_subset_convexHull σ hxσ, (C.piece.mem_space hx).2⟩
    have h₁ := (C.card_carrier hσK).1
    have h₂ := hσc.two_le_card
    have hle := Finset.card_le_card hsF
    rw [((mem_triangles_iff C.manifold).1 hF.1).2] at hle
    by_cases h₃ : σ.card = 3
    · exact ⟨σ, ⟨F, hF, C.mem_links.2 ⟨hσ, h₃, Finset.eq_of_subset_of_card_le hsF
        (by rw [((mem_triangles_iff C.manifold).1 hF.1).2]; omega)⟩⟩, hxc⟩
    · have hnode : σ ∈ C.nodes F := C.mem_nodes.2 ⟨hσ, by omega, hsF⟩
      obtain ⟨τ, hτ⟩ := Finset.card_pos.1
        (show 0 < ((C.links F).filter (σ ⊆ ·)).card by
          rw [C.card_linksAt hF.1 hnode]; split_ifs <;> omega)
      obtain ⟨hτl, hστ⟩ := Finset.mem_filter.1 hτ
      exact ⟨τ, ⟨F, hF, hτl⟩, zeroCell_mono hστ hxc⟩
  · rintro ⟨τ, ⟨F, hF, hτ⟩, hx⟩
    obtain ⟨hτP, -, hτF⟩ := C.mem_links.1 hτ
    obtain ⟨hτK, -, hτD⟩ := C.piece.mem_faces.1 hτP
    exact ⟨hτD hx, closedSimplex_subset_plBoundary C.manifold hF
      (C.convexHull_subset_of_carrier_subset hτK hτF.subset hx.1)⟩

open scoped Classical in
/-- On a connected rim what passes between segments with a common point holds of all. -/
theorem forall_rimLinks (hrim : IsPreconnected (D ∩ plBoundary 3 T.geometricComplex.space))
    {Q : Finset (Fin T.numVertices → ℝ) → Prop}
    (hQ : ∀ τ ∈ C.rimLinks, ∀ τ' ∈ C.rimLinks, ∀ z ∈ zeroCell K' h τ, z ∈ zeroCell K' h τ' →
      Q τ → Q τ')
    {τ₀ : Finset (Fin T.numVertices → ℝ)} (h₀ : τ₀ ∈ C.rimLinks) (hQ₀ : Q τ₀) :
    ∀ τ ∈ C.rimLinks, Q τ := by
  intro τ hτ
  by_contra hQτ
  let S : (Finset (Fin T.numVertices → ℝ) → Prop) → Set (Fin T.numVertices → ℝ) := fun p ↦
    ⋃ t ∈ {t | t ∈ C.rimLinks ∧ p t}, zeroCell K' h t
  have hmem : ∀ {t}, t ∈ C.rimLinks → t ∈ C.piece.faces := fun {t} ht ↦
    let ⟨_, _, hl⟩ := ht; (C.mem_links.1 hl).1
  have hcl : ∀ p, IsClosed (S p) := fun p ↦
    (C.piece.faces.finite_toSet.subset fun t ht ↦ hmem ht.1).isClosed_biUnion fun t ht ↦
      isClosed_zeroCell C.piece.finite (C.piece.mem_faces.1 (hmem ht.1)).1
  have hsub : ∀ t ∈ C.rimLinks, ∀ y ∈ zeroCell K' h t,
      y ∈ D ∩ plBoundary 3 T.geometricComplex.space := fun t ht y hy ↦
    C.mem_rim_iff.2 ⟨t, ht, hy⟩
  have hpoint : ∀ t ∈ C.rimLinks, zeroPoint K' h t ∈ zeroCell K' h t := fun t ht ↦
    (C.zeroPoint_spec (hmem ht)).2.1
  obtain ⟨z, -, hz₁, hz₂⟩ := isPreconnected_closed_iff.1 hrim _ _ (hcl Q) (hcl fun t ↦ ¬ Q t)
    (fun y hy ↦ by
      obtain ⟨t, ht, hyt⟩ := C.mem_rim_iff.1 hy
      by_cases hQt : Q t
      · exact .inl (mem_iUnion₂.2 ⟨t, ⟨ht, hQt⟩, hyt⟩)
      · exact .inr (mem_iUnion₂.2 ⟨t, ⟨ht, hQt⟩, hyt⟩))
    ⟨_, hsub _ h₀ _ (hpoint _ h₀), mem_iUnion₂.2
      ⟨_, ⟨h₀, hQ₀⟩, hpoint _ h₀⟩⟩
    ⟨_, hsub _ hτ _ (hpoint _ hτ), mem_iUnion₂.2
      ⟨_, ⟨hτ, hQτ⟩, hpoint _ hτ⟩⟩
  obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.1 hz₁
  obtain ⟨t', ht', hzt'⟩ := mem_iUnion₂.1 hz₂
  exact ht'.2 (hQ t ht.1 t' ht'.1 z hzt hzt' ht.2)

open scoped Classical in
/-- When `θ` has no square root on a connected rim the count on the dual edges is odd. -/
theorem countOn_capEdges_eq_one {θ : (Fin T.numVertices → ℝ) → ℂ}
    {w : Fin T.numVertices → Fin T.numVertices → ZMod 2} (hw : T.IsRootCocycle θ w)
    (hθ : ContinuousOn θ (plBoundary 3 T.geometricComplex.space))
    (h0 : ∀ x ∈ plBoundary 3 T.geometricComplex.space, θ x ≠ 0)
    (hrim : IsConnected (D ∩ plBoundary 3 T.geometricComplex.space))
    (hno : ¬ ∃ g, ContinuousOn g (D ∩ plBoundary 3 T.geometricComplex.space) ∧
      ∀ x ∈ D ∩ plBoundary 3 T.geometricComplex.space, g x ^ 2 = θ x) :
    (C.pattern.countOn (T.tetraComplex.capEdges w) : ZMod 2) = 1 := by
  refine ((by decide : ∀ i : ZMod 2, i ≠ 0 → i = 1) _) fun heven ↦ hno ?_
  have hX := C.manifold
  have h0' : ∀ F, T.tetraComplex.IsBoundaryTriangle F → ∀ x ∈ closedSimplex F, θ x ≠ 0 :=
    fun F hF x hx ↦ h0 x (closedSimplex_subset_plBoundary hX hF hx)
  -- every segment of the rim has an end on a rim
  have hend : ∀ τ ∈ C.rimLinks, ∀ F, τ ∈ C.links F → ∀ b ∈ C.nodes F, b ⊆ τ →
      ∃ r, C.Joined F b r ∧ T.carrier r ≠ F := by
    intro τ₀ hτ₀ F₀ hl₀ b₀ hb₀ hbτ₀
    by_contra hnone
    let Q : Finset (Fin T.numVertices → ℝ) → Prop := fun τ ↦ τ ∈ C.links F₀ ∧
      ∀ b ∈ C.nodes F₀, b ⊆ τ → C.Joined F₀ b₀ b
    have hF₀ : T.tetraComplex.IsBoundaryTriangle F₀ := by
      obtain ⟨F, hF, hl⟩ := hτ₀
      rwa [← (C.mem_links.1 hl₀).2.2, (C.mem_links.1 hl).2.2]
    have hall := C.forall_rimLinks hrim.isPreconnected (Q := Q) ?_ hτ₀
      ⟨hl₀, fun b hb hbτ ↦ C.joined_of_link hl₀ hbτ₀ hbτ hb₀ hb⟩
    · -- the rim lies in one triangle, where `θ` has a root
      have hsub : D ∩ plBoundary 3 T.geometricComplex.space ⊆ closedSimplex F₀ := fun y hy ↦ by
        obtain ⟨τ, hτ, hyτ⟩ := C.mem_rim_iff.1 hy
        obtain ⟨hτP, -, hτF⟩ := C.mem_links.1 (hall τ hτ).1
        exact C.convexHull_subset_of_carrier_subset (C.piece.mem_faces.1 hτP).1 hτF.subset hyτ.1
      obtain ⟨g, hg, hg₂⟩ := exists_sq_root_of_convex (convex_closedSimplex F₀)
        (hrim.nonempty.mono hsub) (hθ.mono (closedSimplex_subset_plBoundary hX hF₀)) (h0' F₀ hF₀)
      exact hno ⟨g, hg.mono hsub, fun y hy ↦ (pow_two _).trans (hg₂ y (hsub hy))⟩
    · rintro τ - τ' ⟨G, hG, hτ'⟩ z hz hz' ⟨hτ, hjoin⟩
      by_cases hFG : F₀ = G
      · subst hFG
        obtain ⟨e, heτ, he₂, hec⟩ :=
          (C.piece.mem_faces.1 (C.mem_links.1 hτ).1).2.1.exists_edge
        have he := C.mem_nodes_of_link hτ heτ he₂ hec
        exact ⟨hτ', fun b hb hbτ' ↦ C.joined_trans (hjoin e he heτ)
          (C.joined_of_meet hτ hτ' hz hz' he heτ hb hbτ')⟩
      · obtain ⟨σ, hσ, -, hσF, -, hστ, -, -⟩ :=
          C.exists_rim_of_meet hF₀.1 hG.1 hFG hτ hτ' hz hz'
        exact absurd ⟨σ, hjoin σ hσ hστ, hσF⟩ hnone
  -- the arcs
  let pos : Finset (Fin T.numVertices) × ℤ → Fin T.numVertices → ℝ := fun x ↦
    zeroPoint K' h (C.cellOf x)
  let A : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) × ℤ →
      Set (Fin T.numVertices → ℝ) := fun F x ↦
    ⋃ τ ∈ (C.links F).filter (fun τ ↦ ∃ b ⊆ τ, C.Joined F (C.cellOf x) b), zeroCell K' h τ
  have hpartner : ∀ {F a}, F ∈ T.tetraComplex.triangles → a ∈ C.nodes F → T.carrier a ≠ F →
      C.pattern.partner F (C.pointOf a) = C.pointOf (C.endAt F a) ∧
        C.cellOf (C.pointOf (C.endAt F a)) = C.endAt F a := by
    intro F a hF ha hne
    obtain ⟨-, h₂, h₃⟩ := C.endAt_spec hF ha hne
    refine ⟨?_, C.cellOf_pointOf (C.mem_nodes.1 h₃.2.1).1 (C.mem_nodes.1 h₃.2.1).2.1
      (C.card_carrier_of_rim hF h₃.2.1 h₂)⟩
    show C.pointOf (C.endAt F (C.cellOf (C.pointOf a))) = _
    rw [C.cellOf_pointOf (C.mem_nodes.1 ha).1 (C.mem_nodes.1 ha).2.1
      (C.card_carrier_of_rim hF ha hne)]
  have hconn : ∀ f : Finset (Fin T.numVertices) × ℤ → ZMod 2,
      (∀ F x, T.tetraComplex.IsBoundaryTriangle F → C.pattern.IsIncidence F x →
        f (C.pattern.partner F x) = f x) →
      ∀ x ∈ C.pattern.pts, T.tetraComplex.IsBoundaryEdge x.1 → ∀ y ∈ C.pattern.pts,
        T.tetraComplex.IsBoundaryEdge y.1 → f x = f y := by
    intro f hf x hx ⟨F, hF, hFb⟩ y hy ⟨G, hG, hGb⟩
    obtain ⟨a, ha, hane, rfl, -⟩ :=
      C.exists_rim_of_mem_edgePoints hFb.1 hx (Finset.mem_filter.1 hF).2
    obtain ⟨b, hb, hbne, rfl, -⟩ :=
      C.exists_rim_of_mem_edgePoints hGb.1 hy (Finset.mem_filter.1 hG).2
    have hsame : ∀ {F : Finset (Fin T.numVertices)} {c r}, T.tetraComplex.IsBoundaryTriangle F →
        T.carrier c ≠ F → T.carrier r ≠ F → C.Joined F c r →
          f (C.pointOf r) = f (C.pointOf c) := by
      intro F c r hFb hc hr hj
      rcases C.eq_or_eq_endAt hFb.1 hc hr hj with rfl | rfl
      · rfl
      · rw [← (hpartner hFb.1 hj.1 hc).1]
        exact hf F _ hFb ⟨hFb.1, C.pointOf_mem_edgePoints hFb.1 hj.1 hc,
          (C.mem_nodes.1 hj.1).2.2⟩
    let Q : Finset (Fin T.numVertices → ℝ) → Prop := fun τ ↦
      ∀ H, τ ∈ C.links H → ∀ c ∈ C.nodes H, c ⊆ τ → ∀ r, C.Joined H c r → T.carrier r ≠ H →
        f (C.pointOf r) = f (C.pointOf a)
    obtain ⟨τ, hτ⟩ := Finset.card_eq_one.1
      ((C.card_linksAt hFb.1 ha).trans (if_neg hane))
    obtain ⟨hτl, haτ⟩ := Finset.mem_filter.1
      (hτ.symm ▸ Finset.mem_singleton_self τ : τ ∈ (C.links F).filter (a ⊆ ·))
    obtain ⟨τ', hτ'⟩ := Finset.card_eq_one.1
      ((C.card_linksAt hGb.1 hb).trans (if_neg hbne))
    obtain ⟨hτl', hbτ'⟩ := Finset.mem_filter.1
      (hτ'.symm ▸ Finset.mem_singleton_self τ' : τ' ∈ (C.links G).filter (b ⊆ ·))
    refine (C.forall_rimLinks hrim.isPreconnected (Q := Q) ?_ ⟨F, hFb, hτl⟩ ?_ τ'
      ⟨G, hGb, hτl'⟩ G hτl' b hb hbτ' b (C.joined_refl hb) hbne).symm
    · rintro t ⟨H, hH, ht⟩ t' ⟨H', hH', ht'⟩ z hz hz' hQ H₁ ht₁ c hc hct' r hr hrne
      obtain rfl : H' = H₁ := (C.mem_links.1 ht').2.2.symm.trans (C.mem_links.1 ht₁).2.2
      by_cases hHH : H = H'
      · subst hHH
        obtain ⟨e, het, he₂, hec⟩ := (C.piece.mem_faces.1 (C.mem_links.1 ht).1).2.1.exists_edge
        have he := C.mem_nodes_of_link ht het he₂ hec
        exact hQ H ht e he het r
          (C.joined_trans (C.joined_of_meet ht ht' hz hz' he het hc hct') hr) hrne
      · obtain ⟨σ, hσ, hσ', hσne, hσne', hσt, hσt', -⟩ :=
          C.exists_rim_of_meet hH.1 hH'.1 hHH ht ht' hz hz'
        rw [hsame hH' hσne' hrne (C.joined_trans (C.joined_of_link ht' hσt' hct' hσ' hc) hr)]
        exact hQ H ht σ hσ hσt σ (C.joined_refl hσ) hσne
    · intro H hH c hc hcτ r hr hrne
      obtain rfl : F = H := (C.mem_links.1 hτl).2.2.symm.trans (C.mem_links.1 hH).2.2
      exact hsame hFb hane hrne (C.joined_trans (C.joined_of_link hτl haτ hcτ ha hc) hr)
  have hpos : ∀ x ∈ C.pattern.pts, pos x ∈ closedSimplex x.1 := fun x hx ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨haP, ha₂, hae⟩ := Finset.mem_filter.1 ha
    simp only [pos, C.cellOf_pointOf haP ha₂ hae]
    exact C.convexHull_subset (C.piece.mem_faces.1 haP).1
      (openFace_subset_convexHull a (C.zeroPoint_spec haP).1)
  have hA : ∀ F x, T.tetraComplex.IsBoundaryTriangle F → C.pattern.IsIncidence F x →
      IsClosed (A F x) ∧ A F x ⊆ closedSimplex F ∧ A F (C.pattern.partner F x) = A F x ∧
        pos x ∈ A F x := fun F x hF hi ↦ by
    obtain ⟨a, ha, hne, rfl, hcell⟩ := C.exists_rim_of_mem_edgePoints hF.1 hi.2.1 hi.2.2
    obtain ⟨h₁, h₂⟩ := hpartner hF.1 ha hne
    refine ⟨isClosed_biUnion_finset fun τ hτ ↦ isClosed_zeroCell C.piece.finite
      (C.piece.mem_faces.1 (C.mem_links.1 (Finset.mem_filter.1 hτ).1).1).1,
      iUnion₂_subset fun τ hτ ↦ ?_, ?_, ?_⟩
    · obtain ⟨hτP, -, hτF⟩ := C.mem_links.1 (Finset.mem_filter.1 hτ).1
      exact fun y hy ↦
        C.convexHull_subset_of_carrier_subset (C.piece.mem_faces.1 hτP).1 hτF.subset hy.1
    · simp only [A, h₁, h₂, hcell]
      have hj := (C.endAt_spec hF.1 ha hne).2.2
      refine iUnion_congr fun τ ↦ iUnion_congr_Prop ?_ fun _ ↦ rfl
      simp only [Finset.mem_filter, and_congr_right_iff]
      exact fun _ ↦ exists_congr fun b ↦ and_congr_right fun _ ↦
        ⟨C.joined_trans hj, C.joined_trans (C.joined_symm hj)⟩
    · obtain ⟨τ, hτ⟩ := Finset.card_eq_one.1 ((C.card_linksAt hF.1 ha).trans (if_neg hne))
      obtain ⟨hτl, haτ⟩ := Finset.mem_filter.1
        (hτ.symm ▸ Finset.mem_singleton_self τ : τ ∈ (C.links F).filter (a ⊆ ·))
      simp only [A, pos, hcell]
      exact mem_iUnion₂.2 ⟨τ, Finset.mem_filter.2 ⟨hτl, a, haτ, C.joined_refl ha⟩,
        zeroCell_mono haτ (C.zeroPoint_spec (C.mem_nodes.1 ha).1).2.1⟩
  have hmeet : ∀ F x G y, T.tetraComplex.IsBoundaryTriangle F → C.pattern.IsIncidence F x →
      T.tetraComplex.IsBoundaryTriangle G → C.pattern.IsIncidence G y →
      (F ≠ G ∨ (y ≠ x ∧ y ≠ C.pattern.partner F x)) → ∀ z ∈ A F x ∩ A G y,
        ∃ p q, C.pattern.IsIncidence F p ∧ C.pattern.IsIncidence G q ∧
          (p = x ∨ p = C.pattern.partner F x) ∧ (q = y ∨ q = C.pattern.partner G y) ∧
          p = q ∧ z = pos p := by
    intro F x G y hF hi hG hi' hne z ⟨hz, hz'⟩
    obtain ⟨a, ha, hane, rfl, hcell⟩ := C.exists_rim_of_mem_edgePoints hF.1 hi.2.1 hi.2.2
    obtain ⟨b, hb, hbne, rfl, hcell'⟩ := C.exists_rim_of_mem_edgePoints hG.1 hi'.2.1 hi'.2.2
    simp only [A, hcell] at hz
    simp only [A, hcell'] at hz'
    obtain ⟨τ, hτ, hzτ⟩ := mem_iUnion₂.1 hz
    obtain ⟨τ', hτ', hzτ'⟩ := mem_iUnion₂.1 hz'
    obtain ⟨hτ, c, hcτ, hj⟩ := Finset.mem_filter.1 hτ
    obtain ⟨hτ', d, hdτ', hj'⟩ := Finset.mem_filter.1 hτ'
    by_cases hFG : F = G
    · subst hFG
      obtain ⟨hyx, hyp⟩ := hne.resolve_left fun hFF ↦ hFF rfl
      rw [(hpartner hF.1 ha hane).1] at hyp
      have hab := C.joined_trans hj (C.joined_trans
        (C.joined_of_meet hτ hτ' hzτ hzτ' hj.2.1 hcτ hj'.2.1 hdτ') (C.joined_symm hj'))
      rcases C.eq_or_eq_endAt hF.1 hane hbne hab with rfl | rfl
      · exact absurd rfl hyx
      · exact absurd rfl hyp
    · obtain ⟨σ, hσ, hσ', hσne, hσne', hστ, hστ', hzσ⟩ :=
        C.exists_rim_of_meet hF.1 hG.1 hFG hτ hτ' hzτ hzτ'
      refine ⟨C.pointOf σ, C.pointOf σ,
        ⟨hF.1, C.pointOf_mem_edgePoints hF.1 hσ hσne, (C.mem_nodes.1 hσ).2.2⟩,
        ⟨hG.1, C.pointOf_mem_edgePoints hG.1 hσ' hσne', (C.mem_nodes.1 hσ').2.2⟩, ?_, ?_, rfl, ?_⟩
      · rw [(hpartner hF.1 ha hane).1]
        exact (C.eq_or_eq_endAt hF.1 hane hσne
          (C.joined_trans hj (C.joined_of_link hτ hcτ hστ hj.2.1 hσ))).imp
            (congrArg C.pointOf) (congrArg C.pointOf)
      · rw [(hpartner hG.1 hb hbne).1]
        exact (C.eq_or_eq_endAt hG.1 hbne hσne'
          (C.joined_trans hj' (C.joined_of_link hτ' hdτ' hστ' hj'.2.1 hσ'))).imp
            (congrArg C.pointOf) (congrArg C.pointOf)
      · simp only [pos, C.cellOf_pointOf (C.mem_nodes.1 hσ).1 (C.mem_nodes.1 hσ).2.1
          (C.card_carrier_of_rim hF.1 hσ hσne)]
        exact hzσ
  obtain ⟨g, hg, hg₂⟩ := hw.exists_root h0' (P := C.pattern)
    (fun x hx he ↦ card_boundary_trianglesAt hX (C.pattern.card_fst hx) he) hconn heven
    hpos hA hmeet
  refine ⟨g, hg.mono fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  all_goals
    obtain ⟨τ, hτ, hyτ⟩ := C.mem_rim_iff.1 hy
    obtain ⟨F, hF, hτl⟩ := id hτ
    obtain ⟨b, hbτ, hb₂, hbc⟩ := (C.piece.mem_faces.1 (C.mem_links.1 hτl).1).2.1.exists_edge
    have hb := C.mem_nodes_of_link hτl hbτ hb₂ hbc
    obtain ⟨r, hr, hrne⟩ := hend τ hτ F hτl b hb hbτ
    have hA : y ∈ A F (C.pointOf r) := mem_iUnion₂.2 ⟨τ, Finset.mem_filter.2 ⟨hτl, b, hbτ, by
      rw [C.cellOf_pointOf (C.mem_nodes.1 hr.2.1).1 (C.mem_nodes.1 hr.2.1).2.1
        (C.card_carrier_of_rim hF.1 hr.2.1 hrne)]
      exact C.joined_symm hr⟩, hyτ⟩
    have hi : C.pattern.IsIncidence F (C.pointOf r) :=
      ⟨hF.1, C.pointOf_mem_edgePoints hF.1 hr.2.1 hrne, (C.mem_nodes.1 hr.2.1).2.2⟩
  · simp only [mem_iUnion, mem_ofPred_eq]
    exact ⟨F, hF, C.pointOf r, hi, hA⟩
  · rw [pow_two]
    exact hg₂ F _ hF hi y hA

end IsDiscCut

/-- A piecewise-linear disc whose rim is essential, for a map of the boundary that is
null-homotopic wherever `θ` has a square root, gives an acyclic pattern with an odd number of
points on the edges dual to the root cocycle. -/
theorem exists_isOddSpanning (hX : IsPLManifoldSet 3 T.geometricComplex.space) {Y : Type}
    [TopologicalSpace Y] {θ : (Fin T.numVertices → ℝ) → ℂ}
    (hθ : ContinuousOn θ (plBoundary 3 T.geometricComplex.space))
    (h0 : ∀ x ∈ plBoundary 3 T.geometricComplex.space, θ x ≠ 0)
    {w : Fin T.numVertices → Fin T.numVertices → ZMod 2} (hw : T.IsRootCocycle θ w)
    (ρ : C(plBoundary 3 T.geometricComplex.space, Y))
    (hρ : ∀ S, IsEssential (plBoundary 3 T.geometricComplex.space) ρ S →
      ¬ ∃ h, ContinuousOn h S ∧ ∀ x ∈ S, h x ^ 2 = θ x)
    {j : (Fin 2 → ℝ) → Fin T.numVertices → ℝ}
    (hj : IsPLDiscIn T.geometricComplex.space (plBoundary 3 T.geometricComplex.space) j)
    (hess : IsEssential (plBoundary 3 T.geometricComplex.space) ρ (j '' plSphere 1)) :
    ∃ P : T.tetraComplex.Pattern, P.IsOddSpanning (T.tetraComplex.capEdges w) := by
  obtain ⟨K', h, j', hK', hsub, hne, hj', hess', U, hU, hD⟩ := exists_disc_eq_zero_set
    T.finite_faces_geometricComplex hX ⟨univ, isOpen_univ, (inter_univ _).symm⟩ ρ hj hess
  set D := j' '' plBall 2 with hDdef
  have C : T.IsDiscCut K' h D := ⟨hX, hsub, hK', hne,
    (isCompact_plBall 2).image_of_continuousOn hj'.isPiecewiseAffineOn.1, U, hU,
    by rw [hsub.space_eq]; exact hD⟩
  -- the disc is contractible
  have hconv := convex_plBall 2
  have : CompactSpace (plBall 2) := isCompact_iff_compactSpace.1 (isCompact_plBall 2)
  have : ContractibleSpace (plBall 2) := hconv.contractibleSpace ⟨0, by simp [plBall]⟩
  have : LocallyPathConnectedSpace (plBall 2) := hconv.locallyPathConnectedSpace
  let e : plBall 2 ≃ₜ D := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn j' (plBall 2) hj'.injOn)
    ((continuousOn_iff_continuous_domRestrict.1 hj'.isPiecewiseAffineOn.1).subtype_mk _)
  have : ContractibleSpace D := e.symm.contractibleSpace
  have : LocallyPathConnectedSpace D := e.symm.isOpenEmbedding.locallyPathConnectedSpace
  refine ⟨C.pattern, C.isAcyclic_pattern, C.countOn_capEdges_eq_one hw hθ h0 ?_ ?_⟩
  · rw [hDdef, hj'.inter_plBoundary]
    obtain ⟨e₂, -, he₂⟩ := exists_homeomorph_disc_plBall
    rw [← he₂]
    refine (((isConnected_sphere ?_ 0 zero_le_one).image e₂ e₂.continuous.continuousOn).image j' ?_)
    · rw [← Module.finrank_eq_rank]
      simp
    · rw [he₂]
      exact hj'.isPiecewiseAffineOn.1.mono (plSphere_subset_plBall 1)
  · rw [hDdef, hj'.inter_plBoundary]
    exact hρ _ hess'

end Triangulation

end Canon
