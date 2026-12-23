/-
Capping off with a piece described by its infinite cyclic covering.
-/
import Canon.Lemmas.CassonGordon.Acyclicity.Lift
import Canon.Lemmas.TopologicalTheories.CG.CapPiece.Piece
import Canon.Lemmas.TopologicalTheories.CG.Seam.CapStep

/-!
# Capping off with an infinite cyclic covering

The infinite cyclic covering of the open piece maps to each finite cyclic cover of a manifold
containing the piece, onto the preimage of the piece.  So the cap step holds with the Gram matrix
of the translates of cocycles with compact support of that covering.

## Main results

* `FarTopology.CG.exists_quotientMap_of_cocycleCover`: the map to a finite cyclic cover.
* `FarTopology.CG.exists_forall_signature_eq_of_deckGram`: the cap step.
-/

open scoped Manifold ContDiff LaurentPolynomial
open Set Function Topology AlgebraicTopology SingularSimplex
open TopManifold TopManifold.IsRhoInvariant
open CassonGordon CyclicCovering
open Knot.CassonGordon (IsCocycleCover evalUnit)
open Knot.IsCassonGordonSignature (hermitianSignature)
noncomputable section

namespace FarTopology.CG

open Anchor (deckGram)

variable {E P X Y : Type} [TopologicalSpace E] [TopologicalSpace P] [T2Space P] [AddAction ℤ E]
  [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
  {L : ℕ} [MulAction (Multiplicative (ZMod L)) Y]

/-- **The infinite cyclic covering maps onto the part of a finite cyclic cover over an open
piece**, with the multiples of the order as fibres and carrying the orientations. -/
theorem exists_quotientMap_of_cocycleCover {p : C(E, P)} (hp : IsAddQuotientCoveringMap p ℤ)
    {aP : singularCochain P ℤ 1} {b : E → ℤ} (hb : IsCocycleCover aP p b)
    (hbt : ∀ (j : ℤ) e, b (j +ᵥ e) = j + b e) {aX : singularCochain X (ZMod L) 1} {q : C(Y, X)}
    {c : Y → ZMod L} (hc : IsCocycleCover aX q c) (hq : IsCoveringMap q)
    (hqt : ∀ (γ : Multiplicative (ZMod L)) y, q (γ • y) = q y)
    (hct : ∀ (γ : Multiplicative (ZMod L)) y, c (γ • y) = γ.toAdd + c y) {e₀ : C(P, X)}
    (he₀ : IsOpenEmbedding e₀) {κ : ZMod L} (hκ : AddSubgroup.zmultiples κ = ⊤) (κP : P → ZMod L)
    (ha : ∀ e, aX (singularSimplexMap 1 e₀ e) = aP e • κ +
      (κP (toMap e (stdSimplex.vertex 1)) - κP (toMap e (stdSimplex.vertex 0))))
    {OP : singularChain P 4 → P → Prop} (hOP : IsOrientation OP)
    {OX : singularChain X 4 → X → Prop} (hOX : IsOrientation OX)
    (hmap : MapsOrientation e₀ OP OX) :
    ∃ ψ : C(E, Y), IsLocalHomeomorph ψ ∧
      pullbackOrientation ψ (pullbackOrientation q OX) = pullbackOrientation p OP ∧
      (∀ e, ψ ((1 : ℤ) +ᵥ e) = Multiplicative.ofAdd κ • ψ e) ∧
      (∀ e e', ψ e = ψ e' ↔ ∃ k : ℤ, Multiplicative.ofAdd κ ^ k = 1 ∧ k +ᵥ e = e') ∧
      range ψ = q ⁻¹' range e₀ := by
  have hpl : IsLocalHomeomorph p := hp.isCoveringMap.isLocalHomeomorph
  have hOE : IsOrientation (pullbackOrientation p OP) := hOP.pullback hpl
  choose ch hch _ using hOE
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 4)) E :=
    { atlas := range ch, chartAt := ch, mem_chart_source := hch,
      chart_mem_atlas := fun x => ⟨x, rfl⟩ }
  have : LocallyPathConnectedSpace E :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 4)) E
  obtain ⟨ψ, hqψ, hcψ⟩ := hc.exists_lift hq.isLocalHomeomorph (e₀.comp p)
    (fun x => b x • κ + κP (p x)) fun e => by
      have h := hb.edge e
      rw [Knot.CassonGordon.singularSimplexMap_comp, ha, ← h, add_smul]
      simp only [toMap_singularSimplexMap, ContinuousMap.comp_apply]
      abel
  have hqψ' : IsLocalHomeomorph (⇑q ∘ ⇑ψ) := by
    rw [show ⇑q ∘ ⇑ψ = ⇑e₀ ∘ ⇑p from funext hqψ]
    exact he₀.isLocalHomeomorph.comp hpl
  have hψ : IsLocalHomeomorph ψ :=
    IsLocalHomeomorph.of_comp hqψ' hq.isLocalHomeomorph ψ.continuous
  have hpv : ∀ (j : ℤ) x, p (j +ᵥ x) = p x := fun j x =>
    hp.apply_eq_iff_mem_orbit.2 ⟨j, rfl⟩
  refine ⟨ψ, hψ, ?_, fun x => ?_, fun x x' => ?_, ?_⟩
  · have hOY : IsOrientation (pullbackOrientation q OX) := hOX.pullback hq.isLocalHomeomorph
    have hOψ := hOY.pullback hψ
    have hOp : IsOrientation (pullbackOrientation p OP) := hOP.pullback hpl
    have key : ∀ z x, pullbackOrientation p OP z x →
        pullbackOrientation ψ (pullbackOrientation q OX) z x := by
      rintro z x ⟨V, hV, hxV, hinj, z', hz', hzz', hO⟩
      have hinjψ : InjOn ψ V := fun u hu v hv huv =>
        hinj hu hv (he₀.injective (by rw [← ContinuousMap.comp_apply, ← hqψ, huv, hqψ,
          ContinuousMap.comp_apply]))
      refine ⟨V, hV, hxV, hinjψ, z', hz', hzz', ψ '' V, hψ.isOpenMap V hV,
        mem_image_of_mem ψ hxV, ?_, singularChainPush 4 ψ z',
        singularChainPush_mem_singularChainsIn 4 ψ (fun u hu => mem_image_of_mem ψ hu) hz',
        HomologousRel.refl _ _, ?_⟩
      · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
        rw [hqψ, hqψ] at huv
        rw [hinj hu hv (he₀.injective huv)]
      · rw [← singularChainPush_comp, show q.comp ψ = e₀.comp p from ContinuousMap.ext hqψ,
          singularChainPush_comp, hqψ]
        exact hmap _ _ hO
    funext z x
    refine propext ⟨fun hz => ?_, key z x⟩
    obtain ⟨Nx, hNx, z₀, -, hz₀⟩ := hOp.exists_nhds x
    have hz₀x := hz₀ x (mem_of_mem_nhds hNx)
    exact hOp.of_homologousRel hz₀x (hOψ.homologousRel (key _ _ hz₀x) hz)
  · refine hc.eq_of_eq ?_ ?_
    · rw [hqt, hqψ, hqψ, ContinuousMap.comp_apply, ContinuousMap.comp_apply, hpv]
    · rw [hct, hcψ, hcψ, hpv, hbt, add_smul, one_smul, toAdd_ofAdd]
      abel
  · constructor
    · intro h
      have h1 : p x = p x' := he₀.injective (by
        rw [← ContinuousMap.comp_apply, ← hqψ, h, hqψ, ContinuousMap.comp_apply])
      obtain ⟨k, hk : k +ᵥ x = x'⟩ := hp.apply_eq_iff_mem_orbit.1 h1.symm
      refine ⟨k, ?_, hk⟩
      have h2 := congrArg c h
      rw [hcψ, hcψ, ← hk, hbt, hpv, add_smul, eq_comm, add_assoc, add_eq_right] at h2
      rw [← ofAdd_zsmul, h2, ofAdd_zero]
    · rintro ⟨k, hk, rfl⟩
      refine hc.eq_of_eq (by rw [hqψ, hqψ, ContinuousMap.comp_apply, ContinuousMap.comp_apply,
        hpv]) ?_
      rw [← ofAdd_zsmul, ofAdd_eq_one] at hk
      rw [hcψ, hcψ, hbt, hpv, add_smul, hk, zero_add]
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨p x, (hqψ x).symm⟩
    · rintro y ⟨w, hw⟩
      obtain ⟨x, rfl⟩ := hp.surjective w
      obtain ⟨k, hk : k • κ = c y - (b x • κ + κP (p x))⟩ := AddSubgroup.mem_zmultiples_iff.1
        (hκ ▸ AddSubgroup.mem_top (c y - (b x • κ + κP (p x))))
      refine ⟨k +ᵥ x, hc.eq_of_eq ?_ ?_⟩
      · rw [hqψ, ContinuousMap.comp_apply, hpv, hw]
      · rw [hcψ, hbt, hpv, add_smul, hk]
        abel

variable {W N C : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] [CompactSpace W] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [CompactSpace N] [TopologicalSpace C]
  [CompactSpace C] [T2Space C]

/-- **The cap step with the Gram matrix of translates.**  The orientation of the open piece is
the one opposite to its fundamental chain. -/
theorem exists_forall_signature_eq_of_deckGram {r : ℕ} {g : Fin r → C(N, W)}
    (hginj : Injective fun x : Fin r × N => g x.1 x.2)
    (hgr : range (fun x : Fin r × N => g x.1 x.2) = (𝓡∂ 4).boundary W)
    {oW : Manifold.Orientation (𝓡∂ 4) W} {z bW : singularChain W 4}
    (hbW : bW ∈ singularChainsIn W ((𝓡∂ 4).boundary W) 4) {zN : singularChain N 3}
    (hzb : singularChainBoundary W 4 z =
      ∑ j, singularChainPush 3 (g j) zN + singularChainBoundary W 4 bW)
    {m : ℕ} {a : singularCochain W (ZMod m × ℤ) 1} (ha : ∀ e, (a e).1 = 0) {k : ℕ}
    {A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]} (hA : Knot.IsTwistedIntersectionMatrix oW a z A)
    {sW : ℤ} (hsW : Manifold.IsSignature 1 oW sW)
    (hC : IsTopologicalManifold 4 C) {iN : C(N, C)} (hi : IsEmbedding iN)
    (hib : range iN = boundary 4 C) {zC bC : singularChain C 4}
    (hzC : IsRelativeFundamentalCycle zC) (hbC : bC ∈ singularChainsIn C (boundary 4 C) 4)
    (heC : singularChainBoundary C 4 zC =
      singularChainPush 3 iN zN + singularChainBoundary C 4 bC)
    {aC : singularCochain C ℤ 1} (haC : aC ∈ singularCocyclesB ℤ C ℤ 1)
    (hagree : ∀ j (x : N) (γ : Path x x),
      (a (singularSimplexMap 1 (g j) (ofPath γ))).2 = aC (singularSimplexMap 1 iN (ofPath γ)))
    {p : C(E, ↥(range iN)ᶜ)} (hp : IsAddQuotientCoveringMap p ℤ) {b : E → ℤ}
    (hb : IsCocycleCover (fun e => aC (singularSimplexMap 1 (subsetInclusion (range iN)ᶜ) e)) p b)
    (hbt : ∀ (j : ℤ) e, b (j +ᵥ e) = j + b e)
    {OP : singularChain ↥(range iN)ᶜ 4 → ↥(range iN)ᶜ → Prop} (hOP : IsOrientation OP)
    (hOPz : ∀ c w, OP c w →
      HomologousRel {(w : C)}ᶜ (singularChainPush 4 (subsetInclusion (range iN)ᶜ) c) (-zC))
    {d : ℕ} {φ : Fin d → singularCochain E ℚ 2}
    (hφ : ∀ i, φ i ∈ compactSupportCocycles (univ : Set E) 2)
    (hdet : ((deckGram hp (pullbackOrientation p OP) φ).map (evalUnit 1)).det ≠ 0)
    (hfg : ∀ k, (⊤ : AddSubgroup (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of E))).IsShiftFG (shiftHom (deck hp 1) k))
    (h₁ : ∀ x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of E), ∃ m : ℤ, m ≠ 0 ∧ m • (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (proj hp))).hom x = 0)
    (h₂ : ∀ y : Fin (d + 1) → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of ↥(range iN)ᶜ),
      ∃ c : Fin (d + 1) → ℤ, c ≠ 0 ∧ ∑ i, c i • y i = 0) :
    ∃ q : ℂ[T;T⁻¹], q ≠ 0 ∧ ∀ (L : ℕ) (ζ : Circle), 0 < L → ζ ^ L = 1 →
      evalUnit (Circle.toUnits ζ) q ≠ 0 →
        hermitianSignature (A.map (evalUnit (Circle.toUnits ζ))) +
            r * hermitianSignature
              ((deckGram hp (pullbackOrientation p OP) φ).map (evalUnit (Circle.toUnits ζ))) =
          sW + r * hermitianSignature
            ((deckGram hp (pullbackOrientation p OP) φ).map (evalUnit 1)) := by
  obtain ⟨F, hF, hpiece⟩ := exists_capPiece hp hφ hdet hfg h₁ h₂
  obtain ⟨q, hq, hsig⟩ : ∃ q : ℂ[T;T⁻¹], q ≠ 0 ∧ ∀ (L : ℕ) (ζ : Circle), 0 < L → ζ ^ L = 1 →
      evalUnit (Circle.toUnits ζ) q ≠ 0 →
        hermitianSignature (A.map (evalUnit (Circle.toUnits ζ))) -
            r * -hermitianSignature
              ((deckGram hp (pullbackOrientation p OP) φ).map (evalUnit (Circle.toUnits ζ))) =
          sW - r * -hermitianSignature
            ((deckGram hp (pullbackOrientation p OP) φ).map (evalUnit 1)) := by
    refine exists_forall_signature_eq_of_cap hginj hgr hbW hzb ha hA hsW hC hi hib
      hzC hbC heC haC hagree hF
      (-hermitianSignature ((deckGram hp (pullbackOrientation p OP) φ).map (evalUnit 1)))
      (fun ζ => -hermitianSignature
        ((deckGram hp (pullbackOrientation p OP) φ).map (evalUnit (Circle.toUnits ζ))))
      fun L _ κ ζ hκ hgen hκ2 hne X Y _ _ _ _ _ _ _ _ aX q c hcc hcov hqt hct e₀ he₀ hopen κP hκP
        OX hOX hOXz q₀ q₁ heq₀ heq₁ hq₀ hq₁ => ?_
    intro B ρ U
    have hemb : IsOpenEmbedding (e₀.comp (subsetInclusion (range iN)ᶜ)) :=
      ⟨he₀.comp IsEmbedding.subtypeVal, by
        rw [ContinuousMap.coe_comp, range_comp]
        convert hopen
        exact Subtype.range_coe⟩
    have hmap : MapsOrientation (e₀.comp (subsetInclusion (range iN)ᶜ)) OP OX := fun z w hw => by
      have h := (hOPz z w hw).singularChainPush_compl (f := e₀) he₀.injective
      rw [image_singleton, map_neg, ← singularChainPush_comp] at h
      exact hOX.of_homologousRel (hOXz _ w.2) h.symm
    obtain ⟨ψ, hψ, hψO, hψt, hψf, hψr⟩ := exists_quotientMap_of_cocycleCover hp hb hbt hcc hcov hqt
      hct hemb hgen (fun w => κP w) (fun e => by
        rw [Knot.CassonGordon.singularSimplexMap_comp, hκP]
        simp [toMap_singularSimplexMap, subsetInclusion]) hOP hOX hmap
    have hU : range ψ = U := by
      rw [hψr, ContinuousMap.coe_comp, range_comp]
      congr 2
      exact Subtype.range_coe
    have hg : ∀ γ : Multiplicative (ZMod L), MapsOrientation ((Homeomorph.smul γ : Y ≃ₜ Y) :
        C(Y, Y)) (pullbackOrientation q OX) (pullbackOrientation q OX) := fun γ =>
      mapsOrientation_pullbackOrientation_of_comp_eq (Homeomorph.smul γ).injective
        (Homeomorph.smul γ).isOpenMap fun y => hqt γ y
    have ht : ∀ γ : Multiplicative (ZMod L), γ ∈ Subgroup.zpowers (Multiplicative.ofAdd κ) :=
      fun γ => by
        obtain ⟨k, hk : k • κ = γ.toAdd⟩ :=
          AddSubgroup.mem_zmultiples_iff.1 (hgen ▸ AddSubgroup.mem_top γ.toAdd)
        exact ⟨k, show Multiplicative.ofAdd κ ^ k = γ by rw [← ofAdd_zsmul, hk, ofAdd_toAdd]⟩
    have hζ : (ZMod.toCircle (N := L)).toMonoidHom (Multiplicative.ofAdd κ) = ζ := Subtype.ext hκ
    obtain ⟨h₀, h₁'⟩ := hpiece (hOX.pullback hcov.isLocalHomeomorph) hg ht hψ hψO hψt hψf
      (ZMod.toCircle (N := L)).toMonoidHom heq₀ heq₁ hq₀ hq₁
    rw [hU] at h₀ h₁'
    rw [hζ] at h₁'
    exact ⟨by linear_combination h₀, by linear_combination h₁' hne⟩
  exact ⟨q, hq, fun L ζ hL hζ hne => by linear_combination hsig L ζ hL hζ hne⟩

end FarTopology.CG

end
