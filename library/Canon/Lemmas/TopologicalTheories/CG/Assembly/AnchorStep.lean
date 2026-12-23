/-
The anchor at a cap and a piece covered by the tower of a solution.
-/
import Canon.Lemmas.TopologicalTheories.CG.Anchor.Filling
import Canon.Lemmas.TopologicalTheories.CG.Anchor.FilledRank
import Canon.Lemmas.TopologicalTheories.CG.Assembly.CapAndAnchor
import Canon.Lemmas.TopologicalTheories.CG.Assembly.PieceOrientation
import Canon.Lemmas.TopologicalTheories.CG.CapPiece.Gram
import Canon.Lemmas.TopologicalTheories.CG.Lifts.DualBlock
import Canon.Lemmas.TopologicalTheories.CG.PieceP.SlicePart

/-!
# The anchor of a piece and a cap

Let a piece `P` contain a flat surface `S` with loops of value one around it, and let the complement
of `S` and the boundary be covered with periods `n` by an infinite cyclic covering `EP` of the base
of a solution.  Then `EP` covers it for the multiples of `n`, the solution gives a hyperbolic block
in this covering, and a span of `EP` by as many classes as the rank of the solution gives one by
as many classes as the block.  So the Gram matrix of a cap has constant signature off the zeros
of one Laurent polynomial.

Route: these are the inputs of the anchor at a filled boundary and of the rank of the glued
complement.

## Main results

* `FarTopology.CG.isAddQuotientCoveringMap_periodAction`: the covering for the multiples.
* `FarTopology.CG.exists_meridian_of_loops`: a chart meridian of value one up to sign.
* `FarTopology.CG.exists_ne_zero_signature_eq_of_pieceTower`: the anchor.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Set Topology CassonGordon
  CyclicCovering TopManifold TopManifold.IsRhoInvariant unitInterval Metric
open scoped LaurentPolynomial Polynomial Real
open Knot.CassonGordon (IsCocycleCover evalUnit)
open Knot.IsCassonGordonSignature (hermitianSignature)
open FarTopology.CG.Anchor (deckGram deckPairing)

noncomputable section

namespace FarTopology.CG

section Generic

variable {E W B : Type} [TopologicalSpace E] [TopologicalSpace W] [TopologicalSpace B]
  [AddAction ℤ E] {r : E → W}

/-- **The covering for the multiples.**  A local homeomorphism of an infinite cyclic covering onto
a space whose fibres are the orbits of the multiples of `n` is a covering for them. -/
theorem isAddQuotientCoveringMap_periodAction (hr : IsAddQuotientCoveringMap r ℤ) {q : E → B}
    (hq : IsLocalHomeomorph q) (hqs : Function.Surjective q) {n : ℤ} (hn : n ≠ 0)
    (hqf : ∀ e e', q e = q e' ↔ ∃ k : ℤ, (n * k) +ᵥ e = e') :
    letI := periodAction E n
    IsAddQuotientCoveringMap q ℤ := by
  have hfib : ∀ e₁ e₂, q e₁ = q e₂ ↔ ∃ j : ℤ, (j * n) +ᵥ e₂ = e₁ := fun e₁ e₂ => by
    rw [eq_comm, hqf]
    simp only [mul_comm n]
  have hdisj : ∀ e : E, ∃ V ∈ 𝓝 e, ∀ j : ℤ, (((j * n) +ᵥ ·) '' V ∩ V).Nonempty → j = 0 :=
    fun e => by
      obtain ⟨V, hV, hV'⟩ := hr.disjoint e
      exact ⟨V, hV, fun j hj => (mul_eq_zero.1 (hV' _ hj)).resolve_right hn⟩
  have hcont := fun j : ℤ => hr.continuous_const_vadd (j * n)
  let _ := periodAction E n
  exact
  { toIsQuotientMap := hq.isOpenMap.isQuotientMap hq.continuous hqs
    continuous_const_vadd := hcont
    apply_eq_iff_mem_orbit := fun {e₁ e₂} => hfib e₁ e₂
    disjoint := hdisj }

/-- **A covering with a primitive is the cover of the cocycle.** -/
theorem isCocycleCover_of_primitive {q : C(E, B)} (hq : IsAddQuotientCoveringMap q ℤ)
    {a : singularCochain B ℤ 1} {b : E → ℤ}
    (hedge : ∀ e, b (toMap e (stdSimplex.vertex 0)) + a (singularSimplexMap 1 q e) =
      b (toMap e (stdSimplex.vertex 1)))
    (hbt : ∀ (j : ℤ) (e : E), b (j +ᵥ e) = j + b e) : IsCocycleCover a q b where
  edge := hedge
  lift k s g := by
    have hM := hq.toMultiplicative
    obtain ⟨e₀, he₀, hb₀⟩ : ∃ e, q e = toMap s (stdSimplex.vertex 0) ∧ b e = g := by
      obtain ⟨e, he⟩ := hq.surjective (toMap s (stdSimplex.vertex 0))
      exact ⟨(g - b e) +ᵥ e, (hq.apply_eq_iff_mem_orbit.2 ⟨_, rfl⟩).trans he, by
        rw [hbt, sub_add_cancel]⟩
    obtain ⟨τ, hτ, hτ0⟩ := exists_lift_quotient hM s e₀ he₀
    refine ⟨τ, ⟨hτ, by rw [hτ0, hb₀]⟩, fun τ' ⟨hτ', hb'⟩ =>
      lift_quotient_unique hM (hτ'.trans hτ.symm) ?_⟩
    rw [hτ0]
    obtain ⟨j, (hj : j +ᵥ e₀ = toMap τ' (stdSimplex.vertex 0))⟩ := hq.apply_eq_iff_mem_orbit.1
      ((congrArg (fun f => toMap f (stdSimplex.vertex 0)) hτ').trans he₀.symm :
        q (toMap τ' (stdSimplex.vertex 0)) = q e₀)
    have hj0 : j = 0 := by
      have h := hbt j e₀
      rw [hj, hb', hb₀] at h
      linarith
    rw [← hj, hj0]
    exact zero_vadd ℤ e₀

/-- Classes may be padded by zeros. -/
theorem exists_translateSpan_le (hr : IsAddQuotientCoveringMap r ℤ) {d d' k : ℕ} (hd : d ≤ d')
    (c : Fin d → ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of E)) :
    ∃ c' : Fin d' → ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of E), translateSpan hr c ≤ translateSpan hr c' := by
  refine ⟨fun i => if h : (i : ℕ) < d then c ⟨i, h⟩ else 0, AddSubgroup.closure_mono ?_⟩
  rintro _ ⟨⟨l, j⟩, rfl⟩
  exact ⟨(l.castLE hd, j), by simp⟩

end Generic

/-- **A chart meridian from loops of value one.**  If every neighbourhood of the points of a flat
surface contains a loop of value one, the cocycle is `1` or `-1` on a chart meridian. -/
theorem exists_meridian_of_loops {P : Type} [TopologicalSpace P] (hP : IsTopologicalManifold 4 P)
    {S : Set P} (hS : IsClosed S) (hflat : ∀ x ∈ S, HasFlatChartAt 4 2 S x) {x : P} (hx : x ∈ S)
    {aS : singularCochain ↥Sᶜ ℤ 1} (haS : aS ∈ singularCocyclesB ℤ ↥Sᶜ ℤ 1)
    (hmer : ∀ x ∈ S, ∀ U ∈ 𝓝 x, ∃ (y : ↥Sᶜ) (γ : Path y y),
      (∀ t, (γ t : P) ∈ U) ∧ aS (ofPath γ) = 1) :
    ∃ (Φ : OpenPartialHomeomorph P (EuclideanSpace ℝ (Fin 4)))
      (_ : Φ '' (Φ.source ∩ S) = Φ.target ∩ coordPlane 4 2) (v : EuclideanSpace ℝ (Fin 2))
      (ζ : ℂ) (_ : ∀ z : ℂ, ‖z‖ ≤ ‖ζ‖ → FoxMilnor.flatCoord 2 (v, z) ∈ Φ.target) (x₀ : ↥Sᶜ)
      (μ : Path x₀ x₀), (∀ s : I, ((μ s : ↥Sᶜ) : P) =
        Φ.symm (FoxMilnor.flatCoord 2 (v, ζ * (Circle.exp (2 * π * s) : ℂ)))) ∧
      (aS (ofPath μ) = 1 ∨ aS (ofPath μ) = -1) := by
  have hSm := Knot.CassonGordon.convexModel_of_isLocalHomeomorph
    (convexModel_topologicalManifold hP)
    hS.isOpen_compl.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have := Knot.CassonGordon.locallyPathConnectedSpace_of_convexModel hSm
  obtain ⟨E, _, _, p, g, hq, hp, hgt⟩ := Knot.CassonGordon.exists_isCocycleCover haS
    (Knot.CassonGordon.exists_primitive_near hSm haS)
  obtain ⟨Φ, hxs, hΦ⟩ := hflat x hx
  obtain ⟨⟨b₀, v⟩, hbv⟩ := (FoxMilnor.flatCoord 2).surjective (Φ x)
  obtain rfl : v = 0 := FoxMilnor.flatCoord_mem_coordPlane.1
    (hbv ▸ (mem_iff_of_image_source_inter_eq Φ hΦ hxs).1 hx)
  obtain ⟨ρ, hρ, hρT⟩ := Metric.mem_nhds_iff.1
    ((Φ.open_target.preimage (FoxMilnor.flatCoord 2).continuous).mem_nhds
      (show FoxMilnor.flatCoord 2 (b₀, (0 : ℂ)) ∈ Φ.target from hbv.symm ▸ Φ.map_source hxs))
  rw [← ball_prod_same] at hρT
  set A := FoxMilnor.flatCoord 2 '' (ball b₀ ρ ×ˢ ball (0 : ℂ) ρ) with hA
  have hAo : IsOpen A := (FoxMilnor.flatCoord 2).isOpenMap _ (isOpen_ball.prod isOpen_ball)
  have hxA : Φ x ∈ A := ⟨(b₀, 0), ⟨mem_ball_self hρ, mem_ball_self hρ⟩, hbv⟩
  have hAt : A ⊆ Φ.target := image_subset_iff.2 hρT
  obtain ⟨y, γ, hγ, hγ1⟩ := hmer x hx (Φ.source ∩ Φ ⁻¹' A)
    ((Φ.isOpen_inter_preimage hAo).mem_nhds ⟨hxs, hxA⟩)
  obtain ⟨e, rfl⟩ := hq.surjective y
  obtain ⟨e', he', hge', Γ, hΓ⟩ := hp.exists_pathLift hq.isCoveringMap e γ
  obtain rfl : e' = (1 : ℤ) +ᵥ e := hp.eq_of_eq
    (he'.trans (hq.apply_eq_iff_mem_orbit.2 ⟨1, rfl⟩).symm) (by rw [hge', hgt, hγ1, add_comm])
  have hje : JoinedIn (p ⁻¹' (Subtype.val ⁻¹' (Φ.source ∩ Φ ⁻¹' A))) e ((1 : ℤ) +ᵥ e) :=
    ⟨Γ, fun t => by rw [mem_preimage, hΓ]; exact hγ t⟩
  set ζ : ℂ := ((ρ / 2 : ℝ) : ℂ) with hζ
  have hζn : ‖ζ‖ = ρ / 2 := by rw [hζ, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hdisc : ∀ z : ℂ, ‖z‖ ≤ ‖ζ‖ → FoxMilnor.flatCoord 2 (b₀, z) ∈ Φ.target := fun z hz =>
    hAt ⟨(b₀, z), ⟨mem_ball_self hρ, mem_ball_zero_iff.2 (by linarith [hζn ▸ hz])⟩, rfl⟩
  have hnorm : ∀ s : I, ‖ζ * (Circle.exp (2 * π * s) : ℂ)‖ = ρ / 2 := fun s => by
    rw [norm_mul, Circle.norm_coe, mul_one, hζn]
  have hpt : ∀ s : I,
      Φ.symm (FoxMilnor.flatCoord 2 (b₀, ζ * (Circle.exp (2 * π * s) : ℂ))) ∈ Sᶜ := fun s h => by
    have ht := hdisc _ ((hnorm s).trans hζn.symm).le
    have h' := (mem_iff_of_image_source_inter_eq Φ hΦ (Φ.map_target ht)).1 h
    rw [Φ.right_inv ht] at h'
    have h0 := hnorm s
    rw [FoxMilnor.flatCoord_mem_coordPlane.1 h', norm_zero] at h0
    linarith
  have hcont : Continuous fun s : I =>
      Φ.symm (FoxMilnor.flatCoord 2 (b₀, ζ * (Circle.exp (2 * π * s) : ℂ))) :=
    Φ.continuousOn_symm.comp_continuous (by fun_prop)
      fun s => hdisc _ ((hnorm s).trans hζn.symm).le
  let μ₀ : C(I, ↥Sᶜ) := ⟨fun s => ⟨_, hpt s⟩, hcont.subtype_mk _⟩
  let μ : Path (μ₀ 0) (μ₀ 0) := ⟨μ₀, rfl, Subtype.ext (by
    show Φ.symm _ = Φ.symm _
    simp)⟩
  obtain ⟨y₀, hy₀⟩ := hq.surjective (μ₀ 0)
  refine ⟨Φ, hΦ, b₀, ζ, hdisc, μ₀ 0, μ, fun s => rfl, ?_⟩
  let c : Path (p y₀) (p y₀) := μ.cast hy₀ hy₀
  obtain ⟨e₁, he₁, hge₁, Δ, hΔ⟩ := hp.exists_pathLift hq.isCoveringMap y₀ c
  have hlift : hq.isCoveringMap.liftPath c y₀ c.source = Δ :=
    ((hq.isCoveringMap.eq_liftPath_iff' _).2 ⟨funext hΔ, Δ.source⟩).symm
  have hc : aS (ofPath c) = aS (ofPath μ) := congrArg aS (ext_toMap fun s => by
    rw [toMap_ofPath, toMap_ofPath]
    rfl)
  have hend : ∀ k : ℤ, hq.isCoveringMap.liftPath c y₀ c.source 1 = k +ᵥ y₀ →
      aS (ofPath μ) = k := fun k hk => by
    rw [hlift] at hk
    replace hk : Δ 1 = k +ᵥ y₀ := hk
    rw [Δ.target] at hk
    rw [← hc]
    have h := hge₁
    rw [hk, hgt, add_comm (g y₀)] at h
    exact (add_right_cancel h).symm
  exact (Anchor.liftPath_meridian_eq_of_joinedIn hq hΦ hAt hje b₀ ζ
    (fun h => by rw [h, norm_zero] at hζn; linarith) (mem_ball_self hρ) (by linarith) y₀ c
    fun s => rfl).imp (hend 1) (hend (-1))

variable {M Z N W₁ P C E EP : Type} [TopologicalSpace M] [ConnectedSpace M] [CompactSpace M]
  [TopologicalSpace Z] [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [TopologicalSpace W₁] [T2Space W₁]
  [TopologicalSpace P] [CompactSpace P] [TopologicalSpace C] [CompactSpace C]
  [TopologicalSpace E] [AddAction ℤ E]
  [TopologicalSpace EP] [AddAction ℤ EP]

/-- **The anchor of a piece and a cap.** -/
theorem exists_ne_zero_signature_eq_of_pieceTower
    (hP : IsTopologicalManifold 4 P) {iP : C(N, P)} (hiP : IsEmbedding iP)
    (hibP : range iP = boundary 4 P) {zN : singularChain N 3} {zP bP : singularChain P 4}
    (hzP : IsRelativeFundamentalCycle zP) (hbP : bP ∈ singularChainsIn P (boundary 4 P) 4)
    (heP : singularChainBoundary P 4 zP =
      singularChainPush 3 iP zN + singularChainBoundary P 4 bP)
    {S : Set P} (hS : IsClosed S) (hSne : S.Nonempty) (hSi : Disjoint S (range iP))
    (hSc : IsPreconnected S) (hflat : ∀ x ∈ S, HasFlatChartAt 4 2 S x)
    {aS : singularCochain ↥Sᶜ ℤ 1} (haS : aS ∈ singularCocyclesB ℤ ↥Sᶜ ℤ 1)
    (hmer : ∀ x ∈ S, ∀ U ∈ 𝓝 x, ∃ (y : ↥Sᶜ) (γ : Path y y),
      (∀ t, (γ t : P) ∈ U) ∧ aS (ofPath γ) = 1)
    {iS : C(N, ↥Sᶜ)} (hiS : ∀ x, (iS x : P) = iP x)
    (hC : IsTopologicalManifold 4 C) {iC : C(N, C)} (hiC : IsEmbedding iC)
    (hibC : range iC = boundary 4 C) {zC bC : singularChain C 4}
    (hzC : IsRelativeFundamentalCycle zC) (hbC : bC ∈ singularChainsIn C (boundary 4 C) 4)
    (heC : singularChainBoundary C 4 zC =
      singularChainPush 3 iC zN + singularChainBoundary C 4 bC)
    {aC : singularCochain C ℤ 1} (haC : aC ∈ singularCocyclesB ℤ C ℤ 1)
    (hloop : ∀ (x : N) (γ : Path x x),
      aS (singularSimplexMap 1 iS (ofPath γ)) = aC (singularSimplexMap 1 iC (ofPath γ)))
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
      ∃ m : ℤ, m ≠ 0 ∧ ∃ w, m • c = singularChainBoundary N 2 w)
    {m : ℕ} (hm : 2 ≤ m) {i : C(M, Z)} (hi : IsSolution m i)
    (f : C(↥(manifoldInterior 4 Z), W₁)) (hf : IsOpenEmbedding f)
    {r : C(EP, W₁)} (hr : IsAddQuotientCoveringMap r ℤ) {n : ℕ} (hn : n ≠ 0)
    {q₀ : C(EP, ↥(range iP ∪ S)ᶜ)} (hq₀ : IsLocalHomeomorph q₀)
    (hq₀s : Function.Surjective q₀)
    (hq₀f : ∀ e e', q₀ e = q₀ e' ↔ ∃ k : ℤ, ((n : ℤ) * k) +ᵥ e = e') {bd : EP → ℤ}
    (hbd : ∀ e, bd (toMap e (stdSimplex.vertex 0)) + aS (singularSimplexMap 1
        (⟨Set.inclusion (compl_subset_compl.2 subset_union_right), continuous_inclusion _⟩ :
          C(↥(range iP ∪ S)ᶜ, ↥Sᶜ)) (singularSimplexMap 1 q₀ e)) =
      bd (toMap e (stdSimplex.vertex 1)))
    (hbdt : ∀ e, bd ((n : ℤ) +ᵥ e) = 1 + bd e)
    {F₁ : ℤ[X]} (hF₁ : F₁ ≠ 0) {d₁ : ℕ}
    {c₁ : Fin d₁ → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of EP)}
    (hc₁ : ∀ x, Polynomial.aeval (shiftHom (deck hr 1) 2) F₁ x ∈ translateSpan hr c₁)
    (hd₁ : d₁ ≤ Module.finrank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Z))) :
    ∃ F : ℂ[T;T⁻¹], F ≠ 0 ∧ ∀ ζ : Circle, evalUnit (Circle.toUnits ζ) F ≠ 0 →
      hermitianSignature
          ((deckGram hpC (pullbackOrientation pC OC) φ).map (evalUnit (Circle.toUnits ζ))) =
        hermitianSignature ((deckGram hpC (pullbackOrientation pC OC) φ).map (evalUnit 1)) := by
  obtain ⟨x, hx⟩ := hSne
  obtain ⟨Φ, hΦ, v, ρ, hdisc, x₀, μ, hμ, hdeg⟩ :=
    exists_meridian_of_loops hP hS hflat hx haS hmer
  -- facts about the covering of the base, before the action of the multiples is fixed
  have hq := isAddQuotientCoveringMap_periodAction hr hq₀ hq₀s (Int.natCast_ne_zero.2 hn) hq₀f
  have hbdj : ∀ (j : ℤ) e, bd ((j * (n : ℤ)) +ᵥ e) = j + bd e := fun j e => by
    induction j with
    | zero => rw [zero_mul, zero_vadd, zero_add]
    | succ j ih => rw [add_mul, one_mul, add_comm (_ * _), add_vadd, hbdt, ih]; ring
    | pred j ih =>
      have h := hbdt ((((-(j : ℤ) - 1) * (n : ℤ))) +ᵥ e)
      rw [← add_vadd, show (n : ℤ) + (-(j : ℤ) - 1) * n = -(j : ℤ) * n by ring, ih] at h
      linarith
  have hone : ∀ e : EP, ((1 : ℤ) * (n : ℤ)) +ᵥ e = (n : ℤ) +ᵥ e := fun e => by rw [one_mul]
  obtain ⟨FP, cP, hFP, hcP⟩ := @exists_translateSpan_power EP W₁ _ _ _ r hr _ _ EP _
    (periodAction EP (n : ℤ)) q₀ hq n hn (ContinuousMap.id EP) (ContinuousMap.id EP)
    (fun _ => rfl) (fun _ => rfl) hone d₁ 2 F₁ hF₁ c₁ hc₁
  let act : MulAction (Multiplicative ℤ) EP := inferInstance
  have hrM := hr.toMultiplicative
  have := hrM.toContinuousConstSMul
  let ρn : Multiplicative ℤ →* Multiplicative ℤ := (AddMonoidHom.mulRight (n : ℤ)).toMultiplicative
  have hρn : ∀ (j : ℤ) (e : EP),
      (j * (n : ℤ)) +ᵥ e = ρn (Multiplicative.ofAdd j) • e := fun j e => rfl
  have hreps : ∀ (a b : Fin n) (j : ℤ), Multiplicative.ofAdd (a : ℤ) *
      ρn (Multiplicative.ofAdd j) = Multiplicative.ofAdd (b : ℤ) → j = 0 ∧ a = b := by
    intro a b j h
    have h' : (a : ℤ) + j * n = b := congrArg Multiplicative.toAdd h
    have he := congrArg (· % (n : ℤ)) h'
    simp only [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (Int.natCast_nonneg _)
      (Int.ofNat_lt.2 a.2), Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.2 b.2)] at he
    refine ⟨?_, Fin.ext (by exact_mod_cast he)⟩
    rw [he, add_eq_left, mul_eq_zero] at h'
    exact h'.resolve_right (Int.natCast_ne_zero.2 hn)
  -- the orientation of the piece
  have := hP.2.1
  obtain ⟨OP, hOP, hOPz⟩ := exists_isOrientation_compl hP hzP isUnit_one
    ((isCompact_range iP.continuous).isClosed (X := P) |>.union hS)
    (hibP ▸ subset_union_left)
  let _ := periodAction EP (n : ℤ)
  have hfP : IsCocycleCover (fun e => aS (singularSimplexMap 1
      (⟨Set.inclusion (compl_subset_compl.2 subset_union_right), continuous_inclusion _⟩ :
        C(↥(range iP ∪ S)ᶜ, ↥Sᶜ)) e)) q₀ bd :=
    isCocycleCover_of_primitive hq hbd hbdj
  obtain ⟨k, ψ, ⟨hbasis⟩, hψ, hiso, hdetψ⟩ :=
    exists_lagrangianBlock hq hm hi f hf hrM hOP ρn hρn (fun a => Multiplicative.ofAdd (a : ℤ))
      hreps
  rw [Module.finrank_eq_card_basis hbasis, Fintype.card_sum, Fintype.card_fin] at hd₁
  obtain ⟨cP', hcP'⟩ := exists_translateSpan_le hq (d' := k * n + k * n)
    (by rw [← add_mul]; exact Nat.mul_le_mul_right n hd₁) cP
  obtain ⟨cC', hcC'⟩ := exists_translateSpan_le hpC hdC cC
  rw [← ev_zero_eq_evalUnit_one] at hdet hdetψ ⊢
  exact Anchor.exists_ne_zero_signature_eq_of_filling hP hC hiP hiC hibP hibC hzP hbP heP hzC hbC
    heC hS hSi hSc hflat hiS haS haC hloop hΦ v ρ hdisc μ hμ hdeg hpC hbE hbEt hOC hOCz hq hfP
    hbdj hOP (fun c w h => by simpa using (hOPz c w).1 h) hφ hψ hiso hdet hdetψ
    fun X _ _ _ G E' _ _ p' hp' a f' _ hf' hft' jP jC hA hB κP κC hκP hκC w =>
      exists_dependent_twistedHomology_glued G hS hSi hpC hbE hbEt (fun _ => rfl) hq hfP hbdj hFC
        hFP (fun x => hcC' (hcC x)) (fun x => hcP' (hcP x)) hN hp' hf' hft' hA hB κP κC hκP hκC w

end FarTopology.CG

end
