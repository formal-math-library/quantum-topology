/-
The anchor at two glued pieces, one of which contains a flat surface.
-/
import Canon.Lemmas.CassonGordon.Acyclicity.Acyclic
import Canon.Lemmas.CassonGordon.Twisted.BoundaryModel
import Canon.Lemmas.TopologicalTheories.CG.Anchor.BlockSignature
import Canon.Lemmas.TopologicalTheories.CG.Anchor.Constancy
import Canon.Lemmas.TopologicalTheories.CG.Anchor.DeckEmbedding
import Canon.Lemmas.TopologicalTheories.CG.Anchor.GluedPair
import Canon.Lemmas.TopologicalTheories.CG.Anchor.Meridian
import Canon.Lemmas.TopologicalTheories.CG.Piece.TubeCocycle
import Canon.Lemmas.TopologicalTheories.CG.Seam.Cocycle
import Canon.Lemmas.TopologicalTheories.CG.Seam.Pieces
import Canon.Lemmas.TopManifold.Boundary

/-!
# The anchor at a filled boundary

Let two compact four-manifolds have the same boundary, the first containing a connected flat
closed surface with a meridian of degree one, and let degree cocycles agree on the boundary.  If
the compact cocycles of the infinite cyclic coverings of the two open pieces give Gram matrices
nonsingular at one, that of the surface side with an isotropic half, and fill the rank of the
twisted homology of the glued complement, then the signature of the other Gram matrix is constant
off a finite set of the circle.

Route: in the covering of the glued complement the Gram matrix is a block matrix, so the anchor
`hermitianSignature_deckGram_eq` applies and the hyperbolic block does not count.

## Main results

* `FarTopology.CG.Anchor.exists_chart_gluedPiece`: charts of a piece in the glued manifold.
* `FarTopology.CG.Anchor.exists_ne_zero_signature_eq_of_filling`: the anchor.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Set Topology CassonGordon
  CyclicCovering TopManifold TopManifold.IsRhoInvariant unitInterval
open scoped LaurentPolynomial Manifold Real
open Knot.IsTwistedIntersectionMatrix
open Knot.IsCassonGordonSignature (hermitianSignature)
open Knot.CassonGordon (IsCocycleCover)

noncomputable section

namespace FarTopology.CG.Anchor

variable {N P C : Type} [TopologicalSpace N] [TopologicalSpace P] [TopologicalSpace C]

/-- The restriction of an embedding of a piece to an open set off the seam is an open embedding. -/
theorem isOpenEmbedding_restrict_eA {X : Type} [TopologicalSpace X] {iP : C(N, P)} {iC : C(N, C)}
    (G : Rho.Glued iP iC X) {W : Set P} (hW : IsOpen W) (hWd : W ⊆ (range iP)ᶜ) :
    IsOpenEmbedding fun v : W => G.eA v := by
  refine ⟨G.isEmbedding_eA.comp IsEmbedding.subtypeVal, ?_⟩
  obtain ⟨O, hO, hOe⟩ := G.isEmbedding_eA.isInducing.isOpen_iff.1 hW
  have h : range (fun v : W => G.eA v) = O ∩ G.seam.Bᶜ := by
    rw [compl_seamB]
    ext x
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨hOe.symm.subset v.2, v, hWd v.2, rfl⟩
    · rintro ⟨hx, v, -, rfl⟩
      exact ⟨⟨v, hOe.subset hx⟩, rfl⟩
  rw [h]
  exact hO.inter G.seam.isClosed_B.isOpen_compl

/-- A chart of a piece with values in the model is a chart of the glued manifold. -/
theorem exists_chart_gluedPiece {X : Type} [TopologicalSpace X] {iP : C(N, P)} {iC : C(N, C)}
    (G : Rho.Glued iP iC X) (hbP : range iP = boundary 4 P)
    {Φ : OpenPartialHomeomorph P (EuclideanSpace ℝ (Fin 4))} (hne : Φ.source.Nonempty) {S : Set P}
    (hΦ : Φ '' (Φ.source ∩ S) = Φ.target ∩ coordPlane 4 2) :
    ∃ Φ' : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 4)), Φ'.target = Φ.target ∧
      Φ' '' (Φ'.source ∩ G.eA '' S) = Φ'.target ∩ coordPlane 4 2 ∧
      (∀ y ∈ Φ.target, Φ'.symm y = G.eA (Φ.symm y)) ∧ ∀ v ∈ Φ.source, G.eA v ∈ Φ'.source := by
  have hd : Φ.source ⊆ (range iP)ᶜ := fun v hv => by
    rw [hbP]
    exact notMem_boundary_of_mem_source Φ hv
  let W : TopologicalSpace.Opens P := ⟨Φ.source, Φ.open_source⟩
  have hν := isOpenEmbedding_restrict_eA G Φ.open_source hd
  have : Nonempty Φ.source := hne.to_subtype
  let e := hν.toOpenPartialHomeomorph _
  let Φ₀ := Φ.subtypeRestr (s := W) this
  have ht : Φ₀.target = Φ.target := by
    refine subset_antisymm (Φ.subtypeRestr_target_subset _) fun y hy => ?_
    have h := Φ₀.map_source (x := ⟨Φ.symm y, Φ.map_target hy⟩)
      (by rw [OpenPartialHomeomorph.subtypeRestr_source]; exact Φ.map_target hy)
    rwa [show Φ₀ ⟨Φ.symm y, Φ.map_target hy⟩ = y from Φ.right_inv hy] at h
  have htarget : (e.symm.trans Φ₀).target = Φ.target := by simp [e, ht]
  have hsymm : ∀ y ∈ Φ.target, (e.symm.trans Φ₀).symm y = G.eA (Φ.symm y) := fun y hy => by
    show G.eA ((Φ₀.symm y : W) : P) = _
    exact congrArg G.eA (Φ.subtypeRestr_symm_eqOn this (ht.symm ▸ hy)).symm
  refine ⟨e.symm.trans Φ₀, htarget, ?_, hsymm, fun v hv => ?_⟩
  · rw [OpenPartialHomeomorph.image_source_inter_eq', htarget]
    rw [OpenPartialHomeomorph.image_source_inter_eq'] at hΦ
    rw [← hΦ]
    ext y
    refine and_congr_right fun hy => ?_
    rw [mem_preimage, mem_preimage, hsymm y hy, G.isEmbedding_eA.injective.mem_set_image]
  · refine ⟨⟨⟨v, hv⟩, trivial, rfl⟩, ?_⟩
    have h : e.symm (G.eA v) = (⟨v, hv⟩ : W) := e.left_inv (x := ⟨v, hv⟩) (by simp [e])
    show e.symm (G.eA v) ∈ Φ₀.source
    rw [h, OpenPartialHomeomorph.subtypeRestr_source]
    exact hv

variable {E EP : Type} [TopologicalSpace E] [TopologicalSpace EP] [AddAction ℤ E] [AddAction ℤ EP]
  [CompactSpace P] [CompactSpace C] {iP : C(N, P)} {iC : C(N, C)}

/-- **The anchor at a filled boundary.** -/
theorem exists_ne_zero_signature_eq_of_filling (hP : IsTopologicalManifold 4 P)
    (hC : IsTopologicalManifold 4 C) (hiP : IsEmbedding iP) (hiC : IsEmbedding iC)
    (hbP : range iP = boundary 4 P) (hbC : range iC = boundary 4 C)
    {zN : singularChain N 3} {zP bP : singularChain P 4} (hzP : IsRelativeFundamentalCycle zP)
    (hbP' : bP ∈ singularChainsIn P (boundary 4 P) 4)
    (heP : singularChainBoundary P 4 zP =
      singularChainPush 3 iP zN + singularChainBoundary P 4 bP)
    {zC bC : singularChain C 4} (hzC : IsRelativeFundamentalCycle zC)
    (hbC' : bC ∈ singularChainsIn C (boundary 4 C) 4)
    (heC : singularChainBoundary C 4 zC =
      singularChainPush 3 iC zN + singularChainBoundary C 4 bC)
    {S : Set P} (hS : IsClosed S) (hSd : Disjoint S (range iP)) (hSc : IsPreconnected S)
    (hflat : ∀ x ∈ S, HasFlatChartAt 4 2 S x) {iS : C(N, ↥Sᶜ)} (hiS : ∀ x, (iS x : P) = iP x)
    {aP : singularCochain ↥Sᶜ ℤ 1} (haP : aP ∈ singularCocyclesB ℤ ↥Sᶜ ℤ 1)
    {aC : singularCochain C ℤ 1} (haC : aC ∈ singularCocyclesB ℤ C ℤ 1)
    (hloop : ∀ (x : N) (γ : Path x x),
      aP (singularSimplexMap 1 iS (ofPath γ)) = aC (singularSimplexMap 1 iC (ofPath γ)))
    {Φ : OpenPartialHomeomorph P (EuclideanSpace ℝ (Fin 4))}
    (hΦ : Φ '' (Φ.source ∩ S) = Φ.target ∩ coordPlane 4 2) (v : EuclideanSpace ℝ (Fin 2)) (r : ℂ)
    (hdisc : ∀ z : ℂ, ‖z‖ ≤ ‖r‖ → FoxMilnor.flatCoord 2 (v, z) ∈ Φ.target) {x₀ : ↥Sᶜ}
    (μ : Path x₀ x₀) (hμ : ∀ s : I, ((μ s : ↥Sᶜ) : P) =
      Φ.symm (FoxMilnor.flatCoord 2 (v, r * (Circle.exp (2 * π * s) : ℂ))))
    (hdeg : aP (ofPath μ) = 1 ∨ aP (ofPath μ) = -1)
    {p : C(E, ↥(range iC)ᶜ)} (hp : IsAddQuotientCoveringMap p ℤ) {fE : E → ℤ}
    (hfE : IsCocycleCover (fun e => aC (singularSimplexMap 1 (subsetInclusion (range iC)ᶜ) e))
      p fE)
    (hfEt : ∀ (j : ℤ) (e : E), fE (j +ᵥ e) = j + fE e)
    {OC : singularChain ↥(range iC)ᶜ 4 → ↥(range iC)ᶜ → Prop} (hOC : IsOrientation OC)
    (hOCz : ∀ c w, OC c w → HomologousRel {(w : C)}ᶜ
      (singularChainPush 4 (subsetInclusion (range iC)ᶜ) c) (-zC))
    {q : C(EP, ↥(range iP ∪ S)ᶜ)} (hq : IsAddQuotientCoveringMap q ℤ) {fP : EP → ℤ}
    (hfP : IsCocycleCover (fun e => aP (singularSimplexMap 1
      (⟨Set.inclusion (compl_subset_compl.2 subset_union_right), continuous_inclusion _⟩ :
        C(↥(range iP ∪ S)ᶜ, ↥Sᶜ)) e)) q fP)
    (hfPt : ∀ (j : ℤ) (e : EP), fP (j +ᵥ e) = j + fP e)
    {OP : singularChain ↥(range iP ∪ S)ᶜ 4 → ↥(range iP ∪ S)ᶜ → Prop} (hOP : IsOrientation OP)
    (hOPz : ∀ c w, OP c w → HomologousRel {(w : P)}ᶜ
      (singularChainPush 4 (subsetInclusion (range iP ∪ S)ᶜ) c) zP)
    {b : ℕ} {φ : Fin b → singularCochain E ℚ 2}
    (hφ : ∀ i, φ i ∈ compactSupportCocycles (univ : Set E) 2) {k : ℕ}
    {ψ : Fin (k + k) → singularCochain EP ℚ 2}
    (hψ : ∀ i, ψ i ∈ compactSupportCocycles (univ : Set EP) 2)
    (hiso : ∀ i j : Fin k, deckPairing hq (pullbackOrientation q OP) (ψ (Fin.castAdd k i))
      (ψ (Fin.castAdd k j)) = 0)
    (hdetφ : ((deckGram hp (pullbackOrientation p OC) φ).map (WittCircle.ev 0)).det ≠ 0)
    (hdetψ : ((deckGram hq (pullbackOrientation q OP) ψ).map (WittCircle.ev 0)).det ≠ 0)
    (hrank : ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
      (G : Rho.Glued iP iC X) (E' : Type) [TopologicalSpace E'] [AddAction ℤ E']
      (p' : E' → ↥(univ : Set ↥(G.eA '' S)ᶜ)) (hp' : IsAddQuotientCoveringMap p' ℤ)
      (a : singularCochain ↥(G.eA '' S)ᶜ (ZMod 1 × ℤ) 1) (f : E' → ZMod 1 × ℤ),
      a ∈ singularCocyclesB ℤ ↥(G.eA '' S)ᶜ (ZMod 1 × ℤ) 1 →
      IsCocycleCover a (coverProj hp') f → (∀ (j : ℤ) (e : E'), f (j +ᵥ e) = (0, j) + f e) →
      ∀ (jP : C(↥Sᶜ, ↥(G.eA '' S)ᶜ)) (jC : C(C, ↥(G.eA '' S)ᶜ)),
        (∀ w, (jP w : X) = G.eA w) → (∀ w, (jC w : X) = G.eB w) →
      ∀ (κP : ↥Sᶜ → ℤ) (κC : C → ℤ),
        (∀ e, (a (singularSimplexMap 1 jP e)).2 = aP e +
          (κP (toMap e (stdSimplex.vertex 1)) - κP (toMap e (stdSimplex.vertex 0)))) →
        (∀ e, (a (singularSimplexMap 1 jC e)).2 = aC e +
          (κC (toMap e (stdSimplex.vertex 1)) - κC (toMap e (stdSimplex.vertex 0)))) →
      ∀ w : Fin (b + (k + k) + 1) → TwistedHomology a,
        ∃ c : Fin (b + (k + k) + 1) → ℂ[T;T⁻¹], c ≠ 0 ∧ ∑ i, c i • w i = 0) :
    ∃ F : ℂ[T;T⁻¹], F ≠ 0 ∧ ∀ ζ : Circle,
      LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits ζ) F ≠ 0 →
        hermitianSignature ((deckGram hp (pullbackOrientation p OC) φ).map
            (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits ζ))) =
          hermitianSignature
            ((deckGram hp (pullbackOrientation p OC) φ).map (WittCircle.ev 0)) := by
  classical
  set Gφ := deckGram hp (pullbackOrientation p OC) φ with hGφ
  set Gψ := deckGram hq (pullbackOrientation q OP) ψ with hGψ
  refine ⟨Gφ.det * Gψ.det, mul_ne_zero (fun h => hdetφ ?_) (fun h => hdetψ ?_), fun ζ hζ => ?_⟩
  · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_zero]
  · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_zero]
  have := hP.t2Space
  have := hC.t2Space
  have := compactSpace_of_range_eq_boundary (n := 3) hP hiP hbP
  obtain ⟨X, _, _, _, G, zX, hOX, hzA, hzB⟩ :=
    exists_gluedPair hP hC hiP hiC hbP hbC hzP hbP' heP hzC hbC' heC
  obtain ⟨G', hG'A, hG'B⟩ := exists_glued_complement G hS.isCompact hSd hiS
  have hSc' : IsCompact (G.eA '' S) := hS.isCompact.image G.eA.continuous
  have hUo : IsOpen (G.eA '' S)ᶜ := hSc'.isClosed.isOpen_compl
  -- the cocycle and its covering
  obtain ⟨aX, haX, κP, κC, hκP, hκC⟩ := exists_glued_cocycle G' haP haC hloop
  choose ch hch using G'.exists_chart
  let csU : ChartedSpace (EuclideanSpace ℝ (Fin 4)) ↥(G.eA '' S)ᶜ :=
    { atlas := range ch, chartAt := ch, mem_chart_source := hch,
      chart_mem_atlas := fun x => ⟨x, rfl⟩ }
  have hUm := Knot.CassonGordon.convexModel_manifold (M := ↥(G.eA '' S)ᶜ) (𝓡 4)
  have := Knot.CassonGordon.locallyPathConnectedSpace_of_convexModel hUm
  obtain ⟨E', _, _, p', f', hp', hf', hft'⟩ := Knot.CassonGordon.exists_isCocycleCover haX
    (Knot.CassonGordon.exists_primitive_near hUm haX)
  let p₁ : E' → ↥(univ : Set ↥(G.eA '' S)ᶜ) := fun e => ⟨p' e, trivial⟩
  have hp₁ : IsAddQuotientCoveringMap p₁ ℤ :=
    { toIsQuotientMap :=
        (Homeomorph.Set.univ ↥(G.eA '' S)ᶜ).symm.isQuotientMap.comp hp'.toIsQuotientMap
      toContinuousConstVAdd := hp'.toContinuousConstVAdd
      apply_eq_iff_mem_orbit := Subtype.ext_iff.trans hp'.apply_eq_iff_mem_orbit
      disjoint := hp'.disjoint }
  have hproj : coverProj hp₁ = p' := ContinuousMap.ext fun _ => rfl
  let ιZ : ℤ ≃+ ZMod 1 × ℤ :=
    { toFun := fun z => (0, z), invFun := Prod.snd, left_inv := fun _ => rfl
      right_inv := fun x => Prod.ext (Subsingleton.elim _ _) rfl
      map_add' := fun _ _ => Prod.ext (add_zero 0).symm rfl }
  let a : singularCochain ↥(G.eA '' S)ᶜ (ZMod 1 × ℤ) 1 := fun e => ιZ (aX e)
  have ha : a ∈ singularCocyclesB ℤ ↥(G.eA '' S)ᶜ (ZMod 1 × ℤ) 1 :=
    mem_singularCocycles_iff.2 (funext fun τ => by
      have h := congrFun (mem_singularCocycles_iff.1 haX) τ
      rw [singularCoboundary_apply_eq_sum, Pi.zero_apply] at h
      rw [singularCoboundary_apply_eq_sum, Pi.zero_apply]
      have h' := congrArg ιZ h
      simpa only [map_sum, map_zsmul, map_zero] using h')
  have hf₁ : IsCocycleCover a (coverProj hp₁) fun e => ιZ (f' e) := hproj ▸ hf'.map_addEquiv ιZ
  have hft₁ : ∀ (j : ℤ) (e : E'), ιZ (f' (j +ᵥ e)) = (0, j) + ιZ (f' e) := fun j e => by
    rw [hft', map_add]
    rfl
  have : T2Space E' := IsCoveringMap.t2Space (p := ⇑p') hp'.isCoveringMap
  -- the orientation
  let valU : C(↥(G.eA '' S)ᶜ, X) := subsetInclusion (G.eA '' S)ᶜ
  let OU := pullbackOrientation valU fun c x => HomologousRel {x}ᶜ c zX
  have hOU : IsOrientation OU := hOX.pullback hUo.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  let O' := pullbackOrientation (coverProj hp₁) OU
  have hO' : IsOrientation O' := hOU.pullback (isLocalHomeomorph_coverProj hp₁ isOpen_univ)
  have hdeck : ∀ j : ℤ, MapsOrientation (deck hp₁ j) O' O' := fun j => by
    have := hp'.toContinuousConstVAdd
    exact mapsOrientation_pullbackOrientation_of_comp_eq (Homeomorph.vadd j).injective
      (Homeomorph.vadd j).isOpenMap fun e => coverProj_vadd hp₁ j e
  -- the two pieces in the covering
  let jC : C(↥(range iC)ᶜ, ↥(G.eA '' S)ᶜ) := G'.eB.comp (subsetInclusion (range iC)ᶜ)
  let inP : C(↥(range iP ∪ S)ᶜ, ↥Sᶜ) :=
    ⟨Set.inclusion (compl_subset_compl.2 subset_union_right), continuous_inclusion _⟩
  let jP : C(↥(range iP ∪ S)ᶜ, ↥(G.eA '' S)ᶜ) := G'.eA.comp inP
  have hjC : IsOpenEmbedding jC := by
    refine .of_comp _ hUo.isOpenEmbedding_subtypeVal ?_
    rw [show Subtype.val ∘ jC = fun w : ↥(range iC)ᶜ => G.eB w from funext fun w => hG'B w]
    refine ⟨G.isEmbedding_eB.comp IsEmbedding.subtypeVal, ?_⟩
    rw [show range (fun w : ↥(range iC)ᶜ => G.eB w) = G.seam.Aᶜ by
      rw [compl_seamA, image_eq_range]]
    exact G.seam.isClosed_A.isOpen_compl
  have hjP : IsOpenEmbedding jP := by
    refine .of_comp _ hUo.isOpenEmbedding_subtypeVal ?_
    rw [show Subtype.val ∘ jP = fun w : ↥(range iP ∪ S)ᶜ => G.eA w from
      funext fun w => hG'A (inP w)]
    exact isOpenEmbedding_restrict_eA G
      (((isCompact_range iP.continuous).isClosed.union hS).isOpen_compl)
      (compl_subset_compl.2 subset_union_left)
  have hvC : ∀ e, aX (singularSimplexMap 1 jC e) =
      aC (singularSimplexMap 1 (subsetInclusion (range iC)ᶜ) e) +
        (κC (toMap e (stdSimplex.vertex 1)) - κC (toMap e (stdSimplex.vertex 0))) := fun e => by
    rw [Knot.CassonGordon.singularSimplexMap_comp, hκC, toMap_singularSimplexMap]
    rfl
  have hvP : ∀ e, aX (singularSimplexMap 1 jP e) = aP (singularSimplexMap 1 inP e) +
      (κP (inP (toMap e (stdSimplex.vertex 1))) -
        κP (inP (toMap e (stdSimplex.vertex 0)))) := fun e => by
    rw [Knot.CassonGordon.singularSimplexMap_comp, hκP, toMap_singularSimplexMap]
    rfl
  obtain ⟨hC₁, hC₁o, hC₁p, hC₁t, hC₁O⟩ :=
    exists_equivariantLift hp hfE hfEt hp' hf' hft' hjC (fun w => κC w) hvC
  obtain ⟨hP₁, hP₁o, hP₁p, hP₁t, hP₁O⟩ :=
    exists_equivariantLift hq hfP hfPt hp' hf' hft' hjP (fun w => κP (inP w)) hvP
  have hmC : MapsOrientation hC₁ (pullbackOrientation p OC) O' := by
    rw [show O' = pullbackOrientation p' OU from congrArg (pullbackOrientation · OU) hproj]
    refine hC₁O OC OU fun c w hc => ⟨univ, isOpen_univ, mem_univ _, Subtype.val_injective.injOn,
      _, (mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _, .refl _ _, ?_⟩
    show HomologousRel {valU (jC w)}ᶜ (singularChainPush 4 valU (singularChainPush 4 jC c)) zX
    rw [← singularChainPush_comp, show valU.comp jC = G.eB.comp (subsetInclusion (range iC)ᶜ) from
        ContinuousMap.ext fun w => hG'B w, singularChainPush_comp,
      show valU (jC w) = G.eB (w : C) from hG'B w]
    have h := (hOCz c w hc).singularChainPush_compl (f := G.eB) G.isEmbedding_eB.injective
    rw [image_singleton, map_neg] at h
    exact h.trans (hzB _ w.2)
  have hmP : MapsOrientation hP₁ (pullbackOrientation q OP) O' := by
    rw [show O' = pullbackOrientation p' OU from congrArg (pullbackOrientation · OU) hproj]
    refine hP₁O OP OU fun c w hc => ⟨univ, isOpen_univ, mem_univ _, Subtype.val_injective.injOn,
      _, (mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _, .refl _ _, ?_⟩
    show HomologousRel {valU (jP w)}ᶜ (singularChainPush 4 valU (singularChainPush 4 jP c)) zX
    rw [← singularChainPush_comp, show valU.comp jP =
        G.eA.comp (subsetInclusion (range iP ∪ S)ᶜ) from ContinuousMap.ext fun w => hG'A (inP w),
      singularChainPush_comp, show valU (jP w) = G.eA (w : P) from hG'A (inP w)]
    have h := (hOPz c w hc).singularChainPush_compl (f := G.eA) G.isEmbedding_eA.injective
    rw [image_singleton] at h
    exact h.trans (hzA _ fun hw => w.2 (Or.inl hw))
  have hdisj : Disjoint (range hC₁) (range hP₁) := disjoint_left.2 <| by
    rintro _ ⟨e, rfl⟩ ⟨e', he⟩
    have h := congrArg (fun x => (p' x : X)) he
    rw [hC₁p, hP₁p] at h
    change ((G'.eA (inP (q e')) : ↥(G.eA '' S)ᶜ) : X) = G'.eB ((p e : ↥(range iC)ᶜ) : C) at h
    rw [hG'A, hG'B] at h
    have hmem : G.eA (q e' : P) ∈ range G.seam.mid := by
      rw [← G.seam.inter_eq, ← G.range_eA, ← G.range_eB]
      exact ⟨mem_range_self _, _, h.symm⟩
    rw [← G.eA_comp] at hmem
    obtain ⟨y, hy⟩ := hmem
    exact (q e').2 (Or.inl ⟨y, G.isEmbedding_eA.injective hy⟩)
  -- the extended cocycles
  choose K hKc _ hφK using fun i => (hφ i).1
  choose L hLc _ hψL using fun i => (hψ i).1
  choose φ' hφ' hφ'K hφ'v using fun i =>
    exists_pushedCocycle hC₁o (hKc i) (hφ i).2 (hφK i)
  choose ψ' hψ' _ hψ'v using fun i =>
    exists_pushedCocycle hP₁o (hLc i) (hψ i).2 (hψL i)
  have hφe : ∀ i, singularCochainMap ℚ ℚ 2 hC₁ (φ' i) = φ i := fun i => funext (hφ'v i)
  have hψe : ∀ i, singularCochainMap ℚ ℚ 2 hP₁ (ψ' i) = ψ i := fun i => funext (hψ'v i)
  have hφP : ∀ i, IsVanishingOn (φ' i) (range hP₁) := fun i τ hτ => hφ'K i τ fun t ht =>
    disjoint_left.1 hdisj (image_subset_range _ _ ht) (hτ t)
  let χ := Fin.append φ' ψ'
  have hχ : ∀ i, χ i ∈ compactSupportCocycles (univ : Set E') 2 := fun i => by
    induction i using Fin.addCases with
    | left i =>
      obtain ⟨⟨Q, hQ, -, hQv⟩, hd⟩ := hφ' i
      simp only [χ, Fin.append_left]
      exact ⟨⟨Q, hQ, subset_univ _, hQv⟩, hd⟩
    | right i =>
      obtain ⟨⟨Q, hQ, -, hQv⟩, hd⟩ := hψ' i
      simp only [χ, Fin.append_right]
      exact ⟨⟨Q, hQ, subset_univ _, hQv⟩, hd⟩
  have hOE : IsOrientation (pullbackOrientation p OC) :=
    hOC.pullback (IsCoveringMap.isLocalHomeomorph hp.isCoveringMap)
  have hOEP : IsOrientation (pullbackOrientation q OP) :=
    hOP.pullback (IsCoveringMap.isLocalHomeomorph hq.isCoveringMap)
  set M := deckGram hp₁ O' χ with hM
  have hMA : M.submatrix (Fin.castAdd (k + k)) (Fin.castAdd (k + k)) = Gφ :=
    Matrix.ext fun i j => by
      show deckPairing hp₁ O' (χ _) (χ _) = deckPairing hp _ (φ i) (φ j)
      simp only [χ, Fin.append_left]
      rw [← deckPairing_singularCochainMap hp hp₁ hC₁o hC₁t hOE hO' hmC (hφ' i).2 (hφ' j),
        hφe, hφe]
  have hMB : M.submatrix (Fin.natAdd b) (Fin.natAdd b) = Gψ := Matrix.ext fun i j => by
    show deckPairing hp₁ O' (χ _) (χ _) = deckPairing hq _ (ψ i) (ψ j)
    simp only [χ, Fin.append_right]
    rw [← deckPairing_singularCochainMap hq hp₁ hP₁o hP₁t hOEP hO' hmP (hψ' i).2 (hψ' j),
      hψe, hψe]
  have hM0 : ∀ i j, M (Fin.castAdd (k + k) i) (Fin.natAdd b j) = 0 := fun i j => by
    show deckPairing hp₁ O' (χ _) (χ _) = 0
    simp only [χ, Fin.append_left, Fin.append_right]
    exact deckPairing_eq_zero_of_isVanishingOn hq hp₁ hP₁o hP₁t hOEP hO' hmP (hφ' i).2 (hφP i)
      (hψ' j)
  have hMh : ∀ i j, conjugate (M j i) = M i j := fun i j =>
    conjugate_deckPairing hp₁ hO' hdeck (hχ i) (hχ j)
  have hblock : ∀ x : Circle,
      LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits x) Gφ.det ≠ 0 →
      LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits x) Gψ.det ≠ 0 →
      hermitianSignature (M.map (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits x))) =
        hermitianSignature (Gφ.map
          (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits x))) := fun x hA hB => by
    rw [← hMA, ← Matrix.submatrix_map]
    refine hermitianSignature_eq_of_isotropic_block (isHermitian_map_eval hMh x)
      (fun i j => by rw [Matrix.map_apply, hM0, map_zero]) (fun i j => ?_) ?_ ?_
    · rw [Matrix.map_apply, ← Matrix.submatrix_apply M (Fin.natAdd b) (Fin.natAdd b), hMB, hGψ,
        show deckGram hq _ ψ (Fin.castAdd k i) (Fin.castAdd k j) = 0 from hiso i j, map_zero]
    · rwa [Matrix.submatrix_map, hMA, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    · rwa [Matrix.submatrix_map, hMB, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  have hdet : M.det = Gφ.det * Gψ.det := by rw [det_eq_mul_of_block hM0, hMA, hMB]
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at hdetφ hdetψ
  have h1 : (M.map (WittCircle.ev 0)).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet, map_mul]
    exact mul_ne_zero hdetφ hdetψ
  have hζ' := hζ
  rw [map_mul, mul_ne_zero_iff] at hζ'
  -- the end
  have hdiscne : Φ.source.Nonempty := ⟨_, Φ.map_target (hdisc r le_rfl)⟩
  obtain ⟨Φ', hΦ't, hΦ'i, hΦ's, -⟩ := exists_chart_gluedPiece G hbP hdiscne hΦ
  have hflat' : ∀ x ∈ G.eA '' S, HasFlatChartAt 4 2 (G.eA '' S) x := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨Ψ, hys, hΨ⟩ := hflat y hy
    obtain ⟨Ψ', -, hΨ'i, -, hΨ'm⟩ := exists_chart_gluedPiece G hbP ⟨y, hys⟩ hΨ
    exact ⟨Ψ', hΨ'm y hys, hΨ'i⟩
  obtain ⟨l, hgerm⟩ := exists_isShiftNilpotentNear_of_meridian_value hSc'
    (hSc.image G.eA G.eA.continuous.continuousOn) hflat' hp₁ hf₁ hft₁ hΦ'i v r
    (fun z hz => hΦ't.symm ▸ hdisc z hz) (μ.map G'.eA.continuous)
    (fun s => by
      show (G'.eA (μ s) : X) = _
      rw [hG'A, hμ, hΦ's _ (hdisc _ (by rw [norm_mul, Circle.norm_coe, mul_one]))]) (by
      show (aX (ofPath (μ.map G'.eA.continuous)) = 1) ∨ (aX (ofPath (μ.map G'.eA.continuous)) = -1)
      rw [show ofPath (μ.map G'.eA.continuous) = singularSimplexMap 1 G'.eA (ofPath μ) from
          ext_toMap fun s => by
            rw [toMap_singularSimplexMap, ContinuousMap.comp_apply, toMap_ofPath, toMap_ofPath]
            rfl,
        hκP, show toMap (ofPath μ) (stdSimplex.vertex 1) = x₀ by simp [toMap_ofPath],
        show toMap (ofPath μ) (stdSimplex.vertex 0) = x₀ by simp [toMap_ofPath], sub_self,
        add_zero]
      exact hdeg)
  have hmain := hermitianSignature_deckGram_eq hp₁ hOU ha hf₁ hft₁ hgerm
    (hrank X G E' p₁ hp₁ a _ ha hf₁ hft₁ G'.eA G'.eB hG'A hG'B κP κC hκP hκC) hχ h1 ζ
    (by rwa [← hM, hdet])
  rw [← hblock ζ hζ'.1 hζ'.2, hmain]
  exact hblock (Circle.exp 0) hdetφ hdetψ

end FarTopology.CG.Anchor

end
