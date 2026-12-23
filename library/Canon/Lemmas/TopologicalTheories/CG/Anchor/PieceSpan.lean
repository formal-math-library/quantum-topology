/-
A span of the covering of the interior of the trace by the classes of the solution.
-/
import Canon.Lemmas.TopologicalTheories.CG.Anchor.FilledCover
import Canon.Lemmas.TopologicalTheories.CG.Anchor.SpanReduction
import Canon.Lemmas.TopologicalTheories.CG.CapModel.InteriorHomology
import Canon.Lemmas.TopologicalTheories.CG.PieceP.TraceInterior

/-!
# The span on the side of the piece

Over an infinite cyclic covering of the interior of the trace without the sphere, one polynomial
in the shift moves the second homology into the translates of as many classes as the solution
has.

Route: over the filling without the disc the covering has rationally no first homology below, so
the classes of the solution span it; one turn of the handle reduces the whole to this part.

## Main results

* `FarTopology.CG.exists_overHom_translateSpan`: the span over a part with first homology `ℤ`.
* `FarTopology.CG.exists_pieceSpan`: the span over the interior of the trace.
-/

open CategoryTheory AlgebraicTopology SingularHomology CyclicCovering CassonGordon
open Set Metric Topology Function TopManifold TopManifold.SolidTorusGluing Polynomial
open scoped Manifold unitInterval Polynomial
open Knot.CassonGordon (IsCocycleCover)

noncomputable section

namespace FarTopology.CG

/-- **The span over a part.**  If a part of the base has first homology `ℤ`, on which the cocycle
of the covering is not zero, then classes which generate its second homology give as many classes
whose translates span the covering over it, up to a polynomial. -/
theorem exists_overHom_translateSpan {EP W W₁ : Type} [TopologicalSpace EP] [TopologicalSpace W]
    [TopologicalSpace W₁] [AddAction ℤ EP] {r : C(EP, W)} (hr : IsAddQuotientCoveringMap r ℤ)
    {U : Set W} (h : W₁ ≃ₜ ↥U)
    (hfg : ∀ {X : Type} [TopologicalSpace X] [AddAction ℤ X] {p : X → W₁}
      (hp : IsAddQuotientCoveringMap p ℤ) (k : ℕ),
      (⊤ : AddSubgroup (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of X))).IsShiftFG (shiftHom (deck hp 1) k))
    (e₁ : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of W₁)) ≃+ ℤ)
    {a : singularCochain W ℤ 1} (ha : a ∈ singularCocyclesB ℤ W ℤ 1) {b : EP → ℤ}
    (hb : IsCocycleCover a r b) {z : singularChain W₁ 1}
    (hz : singularChainBoundary W₁ 1 z = 0)
    (hza : Finsupp.linearCombination ℤ a (singularChainPush 1
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, W)).comp (h : C(W₁, ↥U))) z) ≠ 0)
    {d : ℕ} (g : Fin d → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of W₁))
    (hg : ∀ x, ∃ c : Fin d → ℤ, x = ∑ i, c i • g i) :
    ∃ (F : ℤ[X]) (c : Fin d → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of EP)), F ≠ 0 ∧
      ∀ v, overHom r U 2 (aeval (shiftOver hr U 2) F v) ∈ translateSpan hr c := by
  let v : C(W₁, W) := (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, W)).comp (h : C(W₁, ↥U))
  let i : C(↥(r ⁻¹' U), EP) := ⟨Subtype.val, continuous_subtype_val⟩
  let act := preimageAction hr U
  have hpA := (isAddQuotientCoveringMap_restrictPreimage hr U).homeomorph_comp h.symm
  -- a cycle of value zero is a torsion class
  have h₁ : ∀ x, ∃ m : ℤ, m ≠ 0 ∧ m • (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (proj hpA))).hom x = 0 := fun x => by
    obtain ⟨c, rfl⟩ := classHom_surjective 0 x
    have hc : chainPush (proj hpA) 1 c.1 ∈ (chainD W₁ 0).ker := by
      rw [AddMonoidHom.mem_ker, ← chainPush_chainD, AddMonoidHom.mem_ker.1 c.2, map_zero]
    rw [classHom_chainPush (proj hpA) 0 c hc]
    set y : (chainD W₁ 0).ker := ⟨_, hc⟩
    obtain ⟨z₀, hz₀⟩ : ∃ z₀ : (chainD W₁ 0).ker, finiteChain W₁ 1 z₀.1 = z := by
      refine ⟨⟨(singularChainLinearEquivFinsupp ℤ W₁ 1).symm z, ?_⟩,
        (singularChainLinearEquivFinsupp ℤ W₁ 1).apply_symm_apply z⟩
      rw [AddMonoidHom.mem_ker]
      apply (singularChainLinearEquivFinsupp ℤ W₁ 0).injective
      show finiteChain W₁ 0 (chainD W₁ 0 _) = finiteChain W₁ 0 0
      rw [← singularChainBoundary_finiteChain, map_zero]
      refine Eq.trans (congrArg _ ?_) hz
      exact (singularChainLinearEquivFinsupp ℤ W₁ 1).apply_symm_apply z
    have hy : Finsupp.linearCombination ℤ a (singularChainPush 1 v (finiteChain W₁ 1 y.1)) = 0 := by
      rw [← singularChainPush_finiteChain, ← singularChainPush_comp,
        singularChainPush_finiteChain]
      refine linearCombination_chainPush_eq_zero (q := v.comp (proj hpA)) (b := fun w => b w.1)
        (fun τ => ?_) c
      have hcomp : v.comp (proj hpA) = r.comp i := ContinuousMap.ext fun w => by
        show ((h (h.symm _)) : W) = _
        rw [h.apply_symm_apply]
        rfl
      rw [hcomp, Knot.CassonGordon.singularSimplexMap_comp]
      exact hb.edge (singularSimplexMap 1 i τ)
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_zsmul]
    refine e₁.injective ?_
    rw [map_zero]
    set p := e₁ (classHom W₁ 0 y)
    set q := e₁ (classHom W₁ 0 z₀)
    have h0 : classHom W₁ 0 (q • y - p • z₀) = 0 := by
      refine e₁.injective ?_
      rw [map_sub, map_zsmul, map_zsmul, map_sub, map_zsmul, map_zsmul, map_zero, smul_eq_mul,
        smul_eq_mul, mul_comm, sub_self]
    obtain ⟨w, hw⟩ := exists_chainD_eq_of_classHom_eq_zero h0
    have hzero : Finsupp.linearCombination ℤ a
        (singularChainPush 1 v (finiteChain W₁ 1 (q • y - p • z₀).1)) = 0 := by
      rw [← hw, ← singularChainBoundary_finiteChain]
      show Finsupp.linearCombination ℤ a
        (singularChainPush 1 v (singularChainBoundary W₁ 2 (finiteChain W₁ 2 w))) = 0
      rw [show singularChainPush 1 v (singularChainBoundary W₁ 2 (finiteChain W₁ 2 w)) =
          singularChainBoundary W 2 (singularChainPush 2 v (finiteChain W₁ 2 w)) from
          (singularChainBoundary_singularChainPush 2 v _).symm,
        ← linearCombination_singularCoboundary_eq (R := ℤ), mem_singularCocycles_iff.1 ha]
      simp
    simp only [AddSubgroup.coe_sub, AddSubgroupClass.coe_zsmul, map_sub, map_zsmul, hz₀, hy,
      smul_eq_mul] at hzero
    rw [mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at hzero
    exact hzero.resolve_right hza
  obtain ⟨F, c, hF, hc⟩ := exists_translateSpan_of_rational hpA (fun k => hfg hpA k) h₁ g
    fun y => by
      obtain ⟨l, hl⟩ := hg y
      exact ⟨1, one_ne_zero, l, (one_zsmul y).trans hl⟩
  exact ⟨F, _, fun h0 => hF (by rw [h0, eval_zero]),
    overHom_aeval_mem_translateSpan hr hpA (Homeomorph.refl _) (fun _ => rfl) hc⟩

open Knot
open Knot.CappedTube (Sphere₃)

variable {L : Link (𝓡 3) Sphere₃ 1} {T : Tube L} {Q : Type} [TopologicalSpace Q] [CompactSpace Q]
  {e : C(Sphere₃, Q)} {D : Set Q} {k : Fin 1 × Circle → Sphere₃}

/-- **The span on the side of the piece.**  The solution lies openly in the interior of the trace
without the sphere, and an infinite cyclic covering of this, in which some turns of the handle
climb one sheet, is spanned up to a polynomial by at most as many classes as the solution has. -/
theorem exists_pieceSpan [ConnectedSpace Q] (hQ : IsTopologicalManifold 4 Q) (he : IsEmbedding e)
    (heb : range e = boundary 4 Q) (hD : IsSliceDisc D (e '' range k))
    (hk : ∀ i t, k (i, Circle.exp t) = L i t) (h1 : Subsingleton (integralH1 Q)) {m : ℕ}
    {M Z : Type} [TopologicalSpace M] [ConnectedSpace M] [TopologicalSpace Z] {i : C(M, Z)}
    (hsol : IsSolution m i) (ι : C(Z, Q)) (hι : IsOpenEmbedding fun x : ↥(boundary 4 Z)ᶜ => ι x)
    (hdisj : Disjoint (range ι) D)
    (hH : Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ι)))
    {aS : singularCochain ↥(traceSphere T e D)ᶜ ℤ 1}
    (haS : aS ∈ singularCocyclesB ℤ ↥(traceSphere T e D)ᶜ ℤ 1)
    {j : C(↥(traceInterior T e D), ↥(traceSphere T e D)ᶜ)} (hj : ∀ w, (j w).1 = w.1)
    {jW : C(↥(D ∪ boundary 4 Q)ᶜ, ↥(traceSphere T e D)ᶜ)}
    (hjW : ∀ x, (jW x).1 = inlMap _ _ x.1) {z : singularChain ↥(D ∪ boundary 4 Q)ᶜ 1}
    (hz : singularChainBoundary _ 1 z = 0)
    (hza : Finsupp.linearCombination ℤ aS (singularChainPush 1 jW z) ≠ 0)
    (p₀ : PuncturedHandle) (t₀ : ℤ)
    (hval : ∀ {x : ↥(traceSphere T e D)ᶜ} (c : Path x x),
      (∀ s, (c s).1 = inrMap _ _ (handleTurn t₀ (s, p₀)).1) →
        aS (SingularSimplex.ofPath c) = 1)
    {EP : Type} [TopologicalSpace EP] [AddAction ℤ EP] {r : C(EP, ↥(traceInterior T e D))}
    (hr : IsAddQuotientCoveringMap r ℤ) {bS : EP → ℤ}
    (hbS : IsCocycleCover (fun τ => aS (singularSimplexMap 1 j τ)) r bS)
    (hbSt : ∀ (l : ℤ) (x : EP), bS (l +ᵥ x) = l + bS x) :
    ∃ f : C(↥(manifoldInterior 4 Z), ↥(traceInterior T e D)), IsOpenEmbedding f ∧
      (∀ x, (f x).1 = inlMap _ _ (ι x)) ∧
      ∃ (F : ℤ[X]) (d : ℕ) (c : Fin d → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of EP)), F ≠ 0 ∧
        d ≤ Module.finrank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Z)) ∧
        ∀ x, aeval (shiftHom (deck hr 1) 2) F x ∈ translateSpan hr c := by
  obtain ⟨⟨e₁⟩, f₀, hf₀, hf₀ι, d, g, hg, hd⟩ :=
    exists_discComplement_generators hQ hD h1 hsol ι hι hdisj hH
  have := hQ.t2Space
  have hjt : IsEmbedding (e ∘ T.circleTubeMap) :=
    he.comp T.isOpenEmbedding_circleTubeMap.isEmbedding
  set l := inlMap (e ∘ T.circleTubeMap) handleTorus
  have hl : IsClosedEmbedding l :=
    isClosedEmbedding_inlMap hQ hjt isTopologicalManifold_handle isEmbedding_handleTorus
  have hrc : IsClosedEmbedding (inrMap (e ∘ T.circleTubeMap) handleTorus) :=
    isClosedEmbedding_inrMap hQ hjt isTopologicalManifold_handle isEmbedding_handleTorus
  have hmem : ∀ x : ↥(D ∪ boundary 4 Q)ᶜ, l x ∈ traceInterior T e D := fun x =>
    inlMap_mem_traceInterior hQ he heb (fun h => x.2 (Or.inr h)) fun h => x.2 (Or.inl h)
  let φ : C(↥(D ∪ boundary 4 Q)ᶜ, ↥(traceInterior T e D)) :=
    ⟨fun x => ⟨l x.1, hmem x⟩, (l.continuous.comp continuous_subtype_val).subtype_mk hmem⟩
  have hφemb : IsEmbedding φ :=
    IsEmbedding.of_comp φ.continuous continuous_subtype_val
      (hl.isEmbedding.comp IsEmbedding.subtypeVal)
  have hφr : range φ = traceDiscPart T e D := Set.ext fun y =>
    ⟨fun ⟨x, hx⟩ => ⟨x.1, fun h => x.2 h.symm, congrArg Subtype.val hx⟩,
      fun ⟨x, hx, hxy⟩ => ⟨⟨x, fun h => hx h.symm⟩, Subtype.ext hxy⟩⟩
  have hopen : IsOpen (l '' (boundary 4 Q ∪ D)ᶜ) := by
    have hS : IsClosed (boundary 4 Q ∪ D) := union_comm D _ ▸ isClosed_discUnion hQ hD
    rw [show l '' (boundary 4 Q ∪ D)ᶜ = (range (inrMap (e ∘ T.circleTubeMap) handleTorus) ∪
      l '' (boundary 4 Q ∪ D))ᶜ from Set.ext fun y => ?_]
    · exact (hrc.isClosed_range.union (hl.isClosedMap _ hS)).isOpen_compl
    constructor
    · rintro ⟨x, hx, rfl⟩ (⟨p, hp⟩ | ⟨x', hx', hxx⟩)
      · obtain ⟨q, -, hq, -⟩ :=
          (inlMap_eq_inrMap_iff hjt.injective isEmbedding_handleTorus.injective).1 hp.symm
        exact hx (Or.inl (hq ▸ heb.subset (mem_range_self _)))
      · exact hx (hl.injective hxx ▸ hx')
    · intro hy
      rcases GluedSpace.exists_inl_or_inr y with ⟨x, rfl⟩ | ⟨p, rfl⟩
      · exact ⟨x, fun hx => hy (Or.inr ⟨x, hx, rfl⟩), rfl⟩
      · exact absurd (Or.inl ⟨p, rfl⟩) hy
  have hφo : IsOpenEmbedding φ :=
    ⟨hφemb, hφr ▸ hopen.preimage continuous_subtype_val⟩
  let h : ↥(D ∪ boundary 4 Q)ᶜ ≃ₜ ↥(traceDiscPart T e D) :=
    hφemb.toHomeomorph.trans (Homeomorph.setCongr hφr)
  refine ⟨φ.comp f₀, hφo.comp hf₀, fun x => congrArg l (hf₀ι x), ?_⟩
  have hturn : ∀ γ : C(I, EP), (∀ s, (r (γ s) : Glued (e ∘ T.circleTubeMap) handleTorus) =
      inrMap _ _ (handleTurn t₀ (s, p₀)).1) → γ 1 = (1 : ℤ) +ᵥ γ 0 := fun γ hγ => by
    let w : Path (r (γ 0)) (r (γ 0)) :=
      { toFun := fun s => r (γ s)
        continuous_toFun := by fun_prop
        source' := rfl
        target' := Subtype.ext (by rw [hγ, hγ, handleTurn_one, handleTurn_zero]) }
    exact liftPath_end_eq_one_vadd hr hbS hbSt w
      (hval _ fun s => (hj _).trans (hγ s)) γ fun _ => rfl
  have hne : Finsupp.linearCombination ℤ (fun τ => aS (singularSimplexMap 1 j τ))
      (singularChainPush 1 ((⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(traceDiscPart T e D), ↥(traceInterior T e D))).comp (h : C(_, _))) z) ≠ 0 := by
    rw [show (fun τ => aS (singularSimplexMap 1 j τ)) = singularCochainMap ℤ ℤ 1 j aS from rfl,
      linearCombination_singularCochainMap_eq (R := ℤ), ← singularChainPush_comp]
    refine fun h0 => hza (Eq.trans ?_ h0)
    exact congrArg (fun v => Finsupp.linearCombination ℤ aS (singularChainPush 1 v z))
      (ContinuousMap.ext fun x => Subtype.ext ((hjW x).trans (hj (φ x)).symm))
  obtain ⟨F, c, hF, hc⟩ := exists_overHom_translateSpan hr h
    (fun hp k => isShiftFG_discComplement hQ hD (Homeomorph.refl _).isCoveringMap
      (fun w => by simp) hp k) e₁
    (a := fun τ => aS (singularSimplexMap 1 j τ)) (singularCocycleMap ℤ ℤ 1 j ⟨aS, haS⟩).2 hbS hz
    hne g hg
  obtain ⟨G, hG, hGc⟩ := exists_translateSpan_trace hQ he heb hD hk hr p₀ t₀ hturn hF hc
  exact ⟨G, d, c, hG, hd, hGc⟩

end FarTopology.CG

end
