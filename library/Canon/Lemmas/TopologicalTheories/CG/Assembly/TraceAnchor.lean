/-
The anchor at the completed cover of a degree on the trace.
-/
import Canon.Lemmas.TopologicalTheories.CG.Anchor.PieceSpan
import Canon.Lemmas.TopologicalTheories.CG.Assembly.AnchorStep
import Canon.Lemmas.TopologicalTheories.CG.Assembly.SilentSide
import Canon.Lemmas.TopologicalTheories.CG.PieceP.CompletionPart
import Canon.Lemmas.TopologicalTheories.CG.PieceP.CompletionPiece

/-!
# The anchor at the trace

The completion of the cover of a degree on the trace without the sphere is, off its boundary and
the branch set, covered with periods `n` by the infinite cyclic covering of the interior of the
trace without the sphere, which the classes of a solution span up to a polynomial.  So it is a
piece for the anchor and the Gram matrix of a cap has constant signature.

Route: the tower of `FarTopology.CG.exists_degreeTower` over the interior of the trace for the
degree with the sign of the boundary, the span `FarTopology.CG.exists_pieceSpan` and the anchor
`FarTopology.CG.exists_ne_zero_signature_eq_of_pieceTower`.

## Main results

* `FarTopology.CG.exists_ne_zero_signature_eq_of_trace`: the anchor.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Set Topology CassonGordon
  CyclicCovering TopManifold TopManifold.IsRhoInvariant TopManifold.SolidTorusGluing Function
open SingularHomology (integralH1)
open scoped LaurentPolynomial Polynomial Manifold
open Knot.CassonGordon (IsCocycleCover evalUnit phaseCochain singularChainBoundary_ofPath)
open Knot.IsCassonGordonSignature (hermitianSignature)
open FarTopology.CG.Anchor (deckGram)

noncomputable section

namespace FarTopology.CG

open Knot
open Knot.CappedTube (Sphere₃)

/-- A cochain whose pull-back along `g` is `b` is `b` on the edges of maps that factor through
`g`. -/
theorem apply_push_of_factor {X Y Y' B : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Y'] [TopologicalSpace B] {a : singularCochain B ℤ 1}
    {b : singularCochain Y' ℤ 1} (g : C(Y', B)) (hg : ∀ σ, a (singularSimplexMap 1 g σ) = b σ)
    {i : C(Y, B)} {u : C(X, Y)} {v : C(X, Y')} (huv : ∀ x, i (u x) = g (v x))
    (σ : (TopCat.toSSet.obj (TopCat.of X)).obj (op (SimplexCategory.mk 1))) :
    a (singularSimplexMap 1 i (singularSimplexMap 1 u σ)) = b (singularSimplexMap 1 v σ) := by
  rw [← Knot.CassonGordon.singularSimplexMap_comp, show i.comp u = g.comp v from
    ContinuousMap.ext huv, Knot.CassonGordon.singularSimplexMap_comp, hg]

/-- A multiple of a cochain reads the multiple of its value on a chain. -/
theorem linearCombination_smul_cochain {X : Type} [TopologicalSpace X]
    (a : singularCochain X ℤ 1) (ε : ℤ) (c : singularChain X 1) :
    Finsupp.linearCombination ℤ (ε • a) c = ε * Finsupp.linearCombination ℤ a c := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.mul_sum]
  exact Finsupp.sum_congr fun σ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- If `ε` times the value of a cochain on a loop of value one vanishes, so does `ε`. -/
theorem apply_eq_zero_of_push {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {a : singularCochain Y ℤ 1} {ε : ℤ} (j : C(X, Y)) {x : X} (γ : Path x x)
    (hγ : a (ofPath (γ.map j.continuous)) = 1)
    (h : ε * Finsupp.linearCombination ℤ a
      (singularChainPush 1 j (Finsupp.single (ofPath γ) 1)) = 0) :
    ε = 0 := by
  rw [singularChainPush_single, Finsupp.linearCombination_single, one_smul,
    show singularSimplexMap 1 j (ofPath γ) = ofPath (γ.map j.continuous) from
      toSSet_map_ofPath j γ, hγ, mul_one] at h
  exact h

variable {M Z N C E : Type} [TopologicalSpace M] [ConnectedSpace M] [CompactSpace M]
  [TopologicalSpace Z] [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace C] [CompactSpace C] [TopologicalSpace E] [AddAction ℤ E]
  {L : Link (𝓡 3) Sphere₃ 1} {T : Tube L} {Q : Type} [TopologicalSpace Q] [CompactSpace Q]
  [ConnectedSpace Q] {e : C(Sphere₃, Q)} {D : Set Q} {k : Fin 1 × Circle → Sphere₃}

/-- **The anchor at the trace.** -/
theorem exists_ne_zero_signature_eq_of_trace (hQ : IsTopologicalManifold 4 Q) (he : IsEmbedding e)
    (heb : range e = boundary 4 Q) (hD : IsSliceDisc D (e '' range k))
    (hk : ∀ i t, k (i, Circle.exp t) = L i t) (h1 : Subsingleton (integralH1 Q))
    {m : ℕ} (hm : 2 ≤ m) {i : C(M, Z)} (hsol : IsSolution m i)
    (ι : C(Z, Q)) (hι : IsOpenEmbedding fun x : ↥(boundary 4 Z)ᶜ => ι x)
    (hdisj : Disjoint (range ι) D)
    (hH : Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ι)))
    {eP : C(T.ZeroSurgerySpace, Glued (e ∘ T.circleTubeMap) handleTorus)}
    (hext : ∀ x : T.exterior, eP (T.toSurgery x) = inlMap _ _ (e x))
    (hnew : ∀ q, eP (T.newTorus q) = inrMap _ _ (newTorusPoint q))
    {U : C(T.ZeroSurgerySpace, Circle)} (hU : ∀ q, U (T.newTorus q) = q.2)
    {a : singularCochain ↥(traceSphere T e D)ᶜ ℤ 1}
    (ha : a ∈ singularCocyclesB ℤ ↥(traceSphere T e D)ᶜ ℤ 1)
    (hphase : ∀ iS : C(T.ZeroSurgerySpace, ↥(traceSphere T e D)ᶜ), (∀ x, (iS x).1 = eP x) →
      ∀ {x : T.ZeroSurgerySpace} (γ : Path x x),
        a (ofPath (γ.map iS.continuous)) = phaseCochain U (ofPath γ))
    (hmer : ∀ x ∈ traceSphere T e D, ∀ U ∈ 𝓝 x, ∃ (y : ↥(traceSphere T e D)ᶜ) (γ : Path y y),
      (∀ t, (γ t : Glued (e ∘ T.circleTubeMap) handleTorus) ∈ U) ∧ a (ofPath γ) = 1)
    {n : ℕ} [NeZero n] (CP : DegreeCover a n)
    {iP : C(N, Completion CP.proj)} (hiP : IsEmbedding iP)
    (hibP : range iP = boundary 4 (Completion CP.proj))
    {zN : singularChain N 3} {zP bP : singularChain (Completion CP.proj) 4}
    (hzP : IsRelativeFundamentalCycle zP)
    (hbP : bP ∈ singularChainsIn (Completion CP.proj) (boundary 4 (Completion CP.proj)) 4)
    (heP : singularChainBoundary (Completion CP.proj) 4 zP =
      singularChainPush 3 iP zN + singularChainBoundary (Completion CP.proj) 4 bP)
    {ε : ℤ} (hε : IsUnit ε)
    {iS : C(N, ↥(Completion.proj (p := CP.proj) ⁻¹' traceSphere T e D)ᶜ)}
    (hiS : ∀ x, (iS x : Completion CP.proj) = iP x)
    {aP : singularCochain ↥(Completion.proj (p := CP.proj) ⁻¹' traceSphere T e D)ᶜ ℤ 1}
    (haP : aP ∈ singularCocyclesB ℤ _ ℤ 1)
    (haPd : ∀ g : C(CP.E, ↥(Completion.proj (p := CP.proj) ⁻¹' traceSphere T e D)ᶜ),
      (∀ y, (g y : Completion CP.proj) = Completion.ofCover y) →
        ∀ σ, aP (singularSimplexMap 1 g σ) = ε * CP.degree σ)
    (hmerP : ∀ v ∈ Completion.proj (p := CP.proj) ⁻¹' traceSphere T e D, ∀ U ∈ 𝓝 v,
      ∃ (y : ↥(Completion.proj (p := CP.proj) ⁻¹' traceSphere T e D)ᶜ) (γ : Path y y),
        (∀ t, (γ t : Completion CP.proj) ∈ U) ∧ aP (ofPath γ) = 1)
    (hC : IsTopologicalManifold 4 C) {iC : C(N, C)} (hiC : IsEmbedding iC)
    (hibC : range iC = boundary 4 C) {zC bC : singularChain C 4}
    (hzC : IsRelativeFundamentalCycle zC) (hbC : bC ∈ singularChainsIn C (boundary 4 C) 4)
    (heC : singularChainBoundary C 4 zC =
      singularChainPush 3 iC zN + singularChainBoundary C 4 bC)
    {aC : singularCochain C ℤ 1} (haC : aC ∈ singularCocyclesB ℤ C ℤ 1)
    (hloop : ∀ (x : N) (γ : Path x x),
      aP (singularSimplexMap 1 iS (ofPath γ)) = aC (singularSimplexMap 1 iC (ofPath γ)))
    {pC : C(E, ↥(range iC)ᶜ)} (hpC : IsAddQuotientCoveringMap pC ℤ) {bE : E → ℤ}
    (hbE : IsCocycleCover (fun e => aC (singularSimplexMap 1 (subsetInclusion (range iC)ᶜ) e))
      pC bE)
    (hbEt : ∀ (j : ℤ) e, bE (j +ᵥ e) = j + bE e)
    {OC : singularChain ↥(range iC)ᶜ 4 → ↥(range iC)ᶜ → Prop} (hOC : IsOrientation OC)
    (hOCz : ∀ c w, OC c w →
      HomologousRel {(w : C)}ᶜ (singularChainPush 4 (subsetInclusion (range iC)ᶜ) c) (-zC))
    {nC : ℕ} {φ : Fin nC → singularCochain E ℚ 2}
    (hφ : ∀ i, φ i ∈ compactSupportCocycles (univ : Set E) 2)
    (hdet : ((deckGram hpC (pullbackOrientation pC OC) φ).map (evalUnit 1)).det ≠ 0)
    {FC : ℤ[X]} (hFC : FC ≠ 0) {dC : ℕ} (hdC : dC ≤ nC)
    {cC : Fin dC → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of E)}
    (hcC : ∀ x, Polynomial.aeval (shiftHom (deck hpC 1) 2) FC x ∈ translateSpan hpC cC)
    (hN : ∀ c : singularChain N 1, singularChainBoundary N 1 c = 0 →
      Finsupp.linearCombination ℤ aC (singularChainPush 1 iC c) = 0 →
      ∃ m : ℤ, m ≠ 0 ∧ ∃ w, m • c = singularChainBoundary N 2 w) :
    ∃ F : ℂ[T;T⁻¹], F ≠ 0 ∧ ∀ ζ : Circle, evalUnit (Circle.toUnits ζ) F ≠ 0 →
      hermitianSignature
          ((deckGram hpC (pullbackOrientation pC OC) φ).map (evalUnit (Circle.toUnits ζ))) =
        hermitianSignature ((deckGram hpC (pullbackOrientation pC OC) φ).map (evalUnit 1)) := by
  have := hQ.t2Space
  have hj : IsEmbedding (e ∘ T.circleTubeMap) :=
    he.comp T.isOpenEmbedding_circleTubeMap.isEmbedding
  have hs : range (e ∘ T.circleTubeMap) ⊆ boundary 4 Q :=
    (range_comp_subset_range _ _).trans heb.subset
  have hX : IsTopologicalManifold 4 (Glued (e ∘ T.circleTubeMap) handleTorus) :=
    isTopologicalManifold_glued hQ hj hs isTopologicalManifold_handle isEmbedding_handleTorus
      range_handleTorus_subset
  have := hX.t2Space
  have : CompactSpace (Glued (e ∘ T.circleTubeMap) handleTorus) := Quot.compactSpace
  have hcar : range k = L.carrier := range_eq_carrier_of_exp hk
  have hDc : IsSliceDisc D (e '' L.carrier) := hcar ▸ hD
  obtain ⟨hScl, hflat, -⟩ := hasFlatChartAt_traceSphere (T := T) hQ he heb hD hk
  have := pathConnectedSpace_compl_disc hQ he heb hD
  have := pathConnectedSpace_compl_traceSphere (T := T) hQ he heb hDc
  obtain ⟨hP, hcpt, -, -, hbd, hSn, hSnc, hSnf, hSnb⟩ := CP.completionPiece hX hScl
    traceSphere_nonempty (isPreconnected_traceSphere (T := T) he heb hDc) hflat ha hmer
  have := hcpt
  have hiP' : range iP = Completion.proj ⁻¹' boundary 4 (Glued (e ∘ T.circleTubeMap) handleTorus) :=
    hibP.trans (Set.ext fun v => hbd v)
  have hval : ∀ (d : ℤ) (p₀ : PuncturedHandle) {x : ↥(traceSphere T e D)ᶜ} (c : Path x x),
      (∀ s, (c s).1 = inrMap _ _ (handleTurn d (s, p₀)).1) → a (ofPath c) = d :=
    fun d p₀ _ c hc => apply_ofPath_eq_of_handleTurn hQ he heb hDc hext hnew hU ha hphase d p₀ c hc
  obtain ⟨w₁, γ₁, hγ₁⟩ := exists_loop_discComplement (aS := a) hQ he heb hDc ha isUnit_one
    fun d p₀ _ c hc => (hval d p₀ c hc).trans (one_mul d).symm
  -- the interior of the trace without the sphere
  have := pathConnectedSpace_traceInterior (T := T) hQ he heb hD hk
  have hjo := isOpenEmbedding_traceInterior (T := T) hQ he heb hD hk
  let j : C(↥(traceInterior T e D), ↥(traceSphere T e D)ᶜ) :=
    ContinuousMap.inclusion (compl_subset_compl.2 subset_union_right)
  have haj : (fun σ => (ε • a) (singularSimplexMap 1 j σ)) ∈
      singularCocyclesB ℤ ↥(traceInterior T e D) ℤ 1 :=
    (singularCocycleMap ℤ ℤ 1 j ⟨ε • a, Submodule.smul_mem _ ε ha⟩).2
  let p₀ : PuncturedHandle := ⟨⟨((1 / 2 : ℂ), 0), by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_mk]; norm_num⟩, by norm_num⟩
  obtain ⟨w, γ, hγ⟩ := exists_traceInterior_loop hQ he heb hD hk p₀ (aS := a)
    fun c hc => hval 1 p₀ c hc
  obtain ⟨δ, hδ⟩ := Knot.CassonGordon.exists_loop_apply_eq haj γ ε
  have hpush : ∀ {v : ↥(traceInterior T e D)} (c : Path v v),
      singularSimplexMap 1 j (ofPath c) = ofPath (c.map j.continuous) := fun c =>
    toSSet_map_ofPath j c
  have hsm : ∀ σ, (ε • a) σ = ε * a σ := fun σ => rfl
  have hone : (ε • a) (ofPath (δ.map j.continuous)) = 1 :=
    (((congrArg (ε • a) (hpush δ)).symm.trans hδ).trans
      (congrArg (ε * ·) (((congrArg (ε • a) (hpush γ)).trans (hsm _)).trans
        ((congrArg (ε * ·) hγ).trans (mul_one ε))))).trans (Int.isUnit_mul_self hε)
  obtain ⟨EP, _, _, r, q₀, π₁, bS, bd, hr, -, -, -, hbS, hbSt, hq₀, hq₀s, hq₀f, -, -, -, -, -,
    hbdE, hbdt⟩ := exists_degreeTower (convexModel_traceInterior hQ he heb hD hk) hjo
      (Submodule.smul_mem _ ε ha) δ hone (CP.smulUnit hε)
  -- the piece off the boundary and the branch set
  obtain ⟨h, -, hh, -⟩ := CP.exists_completionPart
    (R := boundary 4 (Glued (e ∘ T.circleTubeMap) handleTorus))
    hiP' (j := j) fun _ => rfl
  let hC' : C(↥(CP.proj ⁻¹' range j),
      ↥(range iP ∪ Completion.proj (p := CP.proj) ⁻¹' traceSphere T e D)ᶜ) := ⟨h, h.continuous⟩
  -- the span
  obtain ⟨f, hf, -, F, d, c, hF, hd, hc⟩ := exists_pieceSpan hQ he heb hD hk h1 hsol ι hι hdisj hH
    (Submodule.smul_mem _ ε ha) (j := j) (fun _ => rfl)
    (jW := discComplementIncl (T := T) he heb hDc)
    (fun _ => rfl) (z := Finsupp.single (ofPath γ₁) 1) (singularChainBoundary_ofPath γ₁)
    (fun h0 => hε.ne_zero (apply_eq_zero_of_push _ γ₁ hγ₁
      ((linearCombination_smul_cochain a ε _).symm.trans h0)))
    p₀ ε (fun c hc => (hsm _).trans ((congrArg (ε * ·) (hval ε p₀ c hc)).trans
      (Int.isUnit_mul_self hε))) hr hbS hbSt
  let g : C(CP.E, ↥(Completion.proj (p := CP.proj) ⁻¹' traceSphere T e D)ᶜ) :=
    ⟨fun y => ⟨Completion.ofCover y, (CP.proj y).2⟩,
      ((Completion.isOpenEmbedding_ofCover CP.proj.continuous).continuous).subtype_mk _⟩
  exact exists_ne_zero_signature_eq_of_pieceTower hP hiP hibP hzP hbP heP hSn
    ⟨Completion.ofBranch ⟨_, traceSphere_nonempty.choose_spec⟩, traceSphere_nonempty.choose_spec⟩
    (hibP ▸ hSnb) hSnc hSnf haP hmerP hiS hC hiC hibC hzC hbC heC haC hloop hpC hbE hbEt hOC hOCz
    hφ hdet hFC hdC hcC hN hm hsol f hf hr (NeZero.ne n)
    (q₀ := hC'.comp q₀) (h.isLocalHomeomorph.comp hq₀) (h.surjective.comp hq₀s)
    (fun x y => h.injective.eq_iff.trans (hq₀f x y))
    (fun σ => (congrArg (_ + ·) (apply_push_of_factor g (haPd g fun _ => rfl)
      (fun x => Subtype.ext (hh (q₀ x))) σ)).trans (hbdE σ))
    hbdt hF hc hd

end FarTopology.CG

end
