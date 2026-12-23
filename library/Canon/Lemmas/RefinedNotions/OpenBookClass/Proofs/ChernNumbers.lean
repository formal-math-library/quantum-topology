/-
The first Chern classes of the two structures of an open book.
-/
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.ChernVector
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.BookHandle
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.LeastClass
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.WoundTriple
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Proofs.PointLabels

/-!
# The Chern numbers of an open book

The first Chern class of the structure of a generator has on a periodic domain the value of the
label of the generator.  So a triangle with a torsion corner joins structures with the same values
on the domains that the two manifolds have in common.  In the wound triple of an open book such a
triangle joins the canonical structure of the fibred manifold with that of the contact structure.

## Main results

* `RefinedNotions.OpenBookClass.two_mul_dotProduct_eq`: the value of a label.
* `RefinedNotions.OpenBookClass.degree_mem_windingSpan_of_boundsDiscIn`: circles that bound discs.
* `RefinedNotions.OpenBookClass.dotProduct_eq_of_triangle`: triangles.
* `RefinedNotions.OpenBookClass.dotProduct_eq_of_book`: the two structures of a book.
-/

open Set HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Surgery
  FloerAnalysis.Surgery.WindingFrame
open FloerTheory.AbsoluteGrading FloerTheory.TorsionNonvanishing FloerTheory.TwistedInfinity
open FurtherProofs.ContactClass FurtherProofs.FloerNaturality
open Bruschlinsky
open FloerAnalysis.MOV (BoundsDiscIn)
open FurtherTheory.FloerNaturality (MarkedSurface)
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o}
  {s : Manifold.VectorFieldClass (𝓡 3) Y} {v : Fin (D.genus + 1 - 1) → ℤ}

/-- **The Chern vector of a structure gives the values of the labels** of its generators. -/
theorem two_mul_dotProduct_eq (hv : IsChernVector D s v) (hd : 0 < D.genus + 1 - 1)
    {x : D.Generator} (hx : x ∈ D.spinGenerators s) {κ : H1 D.Surface}
    (hκ : HasLabel κ D.lower D.upper D.basepoint x.1) (hc : ∀ k, Continuous (D.lower k))
    {p : Fin (D.genus + 1 - 1) → ℤ}
    (hp : circleSum D.lower hc p ∈ windingSpan (range (range ∘ D.upper))) :
    2 * (p ⬝ᵥ v) = circleSum D.lower hc p κ := by
  obtain ⟨hS, ha, hb, hab⟩ := FloerTheory.GradingAgreement.isAttachingFamily_diagram D
  have hC := D.isDiagram.complexStructure
  have ha' := ha.isCurveFamily
  have hb' := hb.isCurveFamily
  obtain ⟨q, hq⟩ := exists_circleSum_eq (fun k => (hb.1 k).isEmbedding) (neg_mem hp)
  obtain ⟨φ, hφ⟩ := FloerTheory.TriangleEdges.exists_loop_of_combination hS (by omega) ha' hb' x.2
    (p := p) (q := q) fun u => by
      simpa [circleSum_cls] using
        LinearMap.congr_fun ((add_comm _ _).trans (eq_neg_iff_add_eq_zero.1 hq)) (cls u)
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha' hb' hab.crosses φ
  obtain ⟨f, hf⟩ := exists_isDomain φ
  obtain ⟨hP, hk⟩ := FloerTheory.TriangleEdges.hasChernPairing_loop D.isDiagram.isPointed o
    hC.contMDiff hC.isEmbedding hC.injective_mfderiv hC.range_eq ha' hb' hab.crosses
    (fun i => (ha.1 i).contMDiff.comp contMDiff_circleExp)
    (fun i => (hb.1 i).contMDiff.comp contMDiff_circleExp) x.2 hx hμ hf
  have hE : IsOverlay D D.upper D.basepoint D (.refl _ _ _) := {
    genus_eq := rfl
    lowerBody_eq := rfl
    upperBody_eq := rfl
    inclusion_apply := fun _ => rfl
    isOrientationPreservingOn := fun x _ => by simp [mfderiv_id, ContinuousLinearMap.det]
    range_lower := rfl
    range_upper := rfl
    apply_basepoint := rfl }
  rw [← hκ φ μ f p hc hμ hf (hφ f hf).1]
  exact SpinAdmissible.hasChernPairing_unique D.isDiagram.isPointed
    (hv _ _ D _ hE _ p hP fun i θ hθ => by
      have := ((hφ f hf).1 i θ fun j hj => hθ (mem_iUnion.2 ⟨j, hj⟩)).sub
        (hasJump_const (f D.basepoint))
      rwa [sub_zero] at this) hk

omit [CompactSpace Y] in
/-- **Circles that bound discs** in the upper handlebody are combinations of the upper circles. -/
theorem degree_mem_windingSpan_of_boundsDiscIn {c : C(Circle, D.Surface)}
    (h : BoundsDiscIn D.upperBody (D.inclusion ∘ c)) :
    degree c ∈ windingSpan (range (range ∘ D.upper)) := by
  obtain ⟨hS, -, hb, -⟩ := FloerTheory.GradingAgreement.isAttachingFamily_diagram D
  have := hS.compactSpace
  have hC := D.isDiagram.complexStructure
  have hsp := D.isDiagram.isPointed.isHeegaardSplitting
  let j : D.Surface ≃ₜ ↥(D.lowerBody ∩ D.upperBody) :=
    hC.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hC.range_eq)
  let b (i : Fin (D.genus + 1 - 1)) : C(Circle, D.Surface) :=
    ⟨D.upper i, (hb.1 i).isEmbedding.continuous⟩
  obtain ⟨δ, hδ, hd⟩ := FurtherProofs.GradingAgreement.exists_dual_system hS hb
  obtain ⟨v, hv, -⟩ := hd.exists_dual_classes hb hδ
  obtain ⟨e, he⟩ := hsp.exists_homeomorph_snd
  obtain ⟨eS⟩ := hsp.nonempty_homeomorph_inter_standard
  have key (γ : C(Circle, D.Surface)) (x : H1 D.Surface) :
      degree ((j : C(D.Surface, ↥(D.lowerBody ∩ D.upperBody))).comp γ)
        (pullback (j.symm : C(↥(D.lowerBody ∩ D.upperBody), D.Surface)) x) = degree γ x :=
    (degree_pullback _ _ x).trans (congrArg (degree · x) (ContinuousMap.ext fun u =>
      j.symm_apply_apply (γ u)))
  obtain ⟨L, hL⟩ := CLS.exists_linearMap_eq_add
    (inter_subset_right : D.lowerBody ∩ D.upperBody ⊆ _) e
    (fun x => (and_iff_left x.2).trans (he x)) (Surface.isOfType_of_homeomorph_standard eS)
    (a := fun i => (j : C(D.Surface, ↥(D.lowerBody ∩ D.upperBody))).comp (b i))
    (fun i => (D.isDiagram.isPointed.upper_bounds i).imp
      fun _ hd => ⟨hd.1.continuous, hd.2.1, hd.2.2.2⟩)
    (v := fun i => pullback (j.symm : C(↥(D.lowerBody ∩ D.upperBody), D.Surface)) (v i))
    fun i i' => (key _ _).trans (hv i i')
  have h0 : degree c = ∑ i, degree c (v i) • degree (b i) := LinearMap.ext fun x => by
    have := hL (degree ((j : C(D.Surface, ↥(D.lowerBody ∩ D.upperBody))).comp c))
      (pullback (j.symm : C(↥(D.lowerBody ∩ D.upperBody), D.Surface)) x)
    obtain ⟨F, hF, hFc⟩ := h
    obtain ⟨u, hu⟩ := cls_surjective
      (L (pullback (j.symm : C(↥(D.lowerBody ∩ D.upperBody), D.Surface)) x))
    simp only [key] at this
    rw [← hu, pullback_cls, degree_cls, ContinuousMap.comp_assoc, degree_comp_eq_zero_of_disc u
      (D := ⟨fun z => ⟨F z, hF (mem_range_self z)⟩, by fun_prop⟩) fun z w hz =>
        Subtype.ext (hFc z w hz), zero_add] at this
    simpa [LinearMap.sum_apply, mul_comm] using this
  rw [h0]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (degree_mem_windingSpan (γ := b i) (hb.1 i).isEmbedding ⟨i, rfl⟩)

section Domain

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {a b : Fin d → Circle → S} {z : S}

/-- The windings of a periodic domain along the first circles are in a span that contains those
along the other circles but one, if it does not jump there. -/
theorem circleSum_mem_of_isPeriodicDomain (hS : _root_.Surface.IsOfType S d 0 0)
    (ha : IsAttachingFamily a z) (hb : IsAttachingFamily b z) (hab : IsTransversePair a b)
    {m : Fin d} {P : S → ℤ} (hP : IsPeriodicDomain univ (circleSet a) (circleSet b) {z} P)
    (hm : ∀ θ, b m (Circle.exp θ) ∉ circleSet a → HasJump P (b m) θ 0) {x : Fin d → ℤ}
    (hx : ∀ i θ, a i (Circle.exp θ) ∉ circleSet b → HasJump P (a i) θ (x i))
    {M : Submodule ℤ (H1 S →ₗ[ℤ] ℤ)}
    (h : ∀ j ≠ m, degree ⟨b j, hb.isCurveFamily.continuous j⟩ ∈ M) :
    circleSum a ha.isCurveFamily.continuous x ∈ M := by
  obtain ⟨x', y, hxy, hx', hy, -⟩ := exists_null_jumps hS ha hb hab hP
  have hoff {a b : Fin d → Circle → S} (ha : IsAttachingFamily a z) (hb : IsAttachingFamily b z)
      (hab : IsTransversePair a b) (i) : ∃ θ, a i (Circle.exp θ) ∉ circleSet b :=
    (DomainDetermines.exists_angle_notMem ha.isCurveFamily hb.isCurveFamily hab.crosses i).imp
      fun θ hθ h => (mem_iUnion.1 h).elim hθ
  obtain rfl : x' = x := funext fun i =>
    let ⟨θ, hθ⟩ := hoff ha hb hab i
    (hx' i θ hθ).unique (hx i θ hθ)
  have hy0 : y m = 0 :=
    let ⟨θ, hθ⟩ := hoff hb ha (FloerTheory.GradingAgreement.isTransversePair_comm hab) m
    (hy m θ hθ).unique (hm θ hθ)
  have hL : circleSum a ha.isCurveFamily.continuous x' =
      ∑ j, (-y j) • degree ⟨b j, hb.isCurveFamily.continuous j⟩ := LinearMap.ext fun k => by
    obtain ⟨u, rfl⟩ := cls_surjective k
    rw [circleSum_cls]
    simpa [LinearMap.sum_apply, degree_cls] using eq_neg_of_add_eq_zero_left (hxy u)
  rw [hL]
  refine M.sum_mem fun j _ => ?_
  rcases eq_or_ne j m with rfl | hj
  · rw [hy0, neg_zero, zero_smul]
    exact M.zero_mem
  · exact M.smul_mem _ (h j hj)

end Domain

section Triangle

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {E : DualTube X X₀ T} {D : MultiDiagram 3} {U : Set X₀.carrier} {e : D.Surface → X₀.carrier}
  (hD : IsTurnedTriple E D U e) (hU : MOV.IsSide (M := (reversed X₀).toClosed) U)
  (hX : MOV.IsSide (M := (reversed X).toClosed) (E.toBase '' U)) {Y : MarkedSurface D.Surface}
  (hY : IsGeneric D Y) (Δ : MultiAnalyticData (markedMulti D Y))

/-- **A triangle with a torsion corner** joins structures whose Chern vectors agree on the windings
that all three families have in common. -/
theorem dotProduct_eq_of_triangle {s₀ : X₀.SpinClass} {s : X.SpinClass} {v₀ v : Fin D.d → ℤ}
    (hv₀ : IsChernVector (surgeredDiagram hD hU hY Δ) s₀ v₀)
    (hv : IsChernVector (baseDiagram hD hX hY Δ) s v)
    {x : (surgeredDiagram hD hU hY Δ).Generator}
    (hx : x ∈ (surgeredDiagram hD hU hY Δ).spinGenerators s₀)
    {y : (baseDiagram hD hX hY Δ).Generator} (hy : y ∈ (baseDiagram hD hX hY Δ).spinGenerators s)
    {q : ↥(torus (range ∘ (markedMulti D Y).curve 1) ∩ torus (range ∘ (markedMulti D Y).curve 2))}
    {m : Fin D.k} (hq : IsTorsionGenerator (range ∘ (markedMulti D Y).curve 1)
      (range ∘ (markedMulti D Y).curve 2) ((markedMulti D Y).w m) q)
    (ψ : TriangleClass (torus (range ∘ (markedMulti D Y).curve 0))
      (torus (range ∘ (markedMulti D Y).curve 1)) (torus (range ∘ (markedMulti D Y).curve 2))
        x.1 q.1 y.1) (hc : ∀ k, Continuous ((markedMulti D Y).curve 0 k)) {p : Fin D.d → ℤ}
    (h₁ : circleSum ((markedMulti D Y).curve 0) hc p ∈
      windingSpan (range (range ∘ (markedMulti D Y).curve 1)))
    (h₂ : circleSum ((markedMulti D Y).curve 0) hc p ∈
      windingSpan (range (range ∘ (markedMulti D Y).curve 2))) : p ⬝ᵥ v₀ = p ⬝ᵥ v := by
  have hd : 0 < (surgeredDiagram hD hU hY Δ).genus + 1 - 1 := D.d_pos
  have : Subsingleton (Fin D.k) := by rw [hD.one]; infer_instance
  obtain rfl : m = Fin.cast hD.one.symm 0 := Subsingleton.elim _ _
  obtain ⟨hS, ha, hb, hab⟩ :=
    FloerTheory.GradingAgreement.isAttachingFamily_diagram (surgeredDiagram hD hU hY Δ)
  obtain ⟨-, -, hc', hac⟩ :=
    FloerTheory.GradingAgreement.isAttachingFamily_diagram (baseDiagram hD hX hY Δ)
  have := hS.compactSpace
  obtain ⟨κ, hκ⟩ := exists_hasLabel hS ha hb hab.crosses x.2
  obtain ⟨κ', hκ'⟩ := exists_hasLabel hS ha hc' hac.crosses y.2
  have e := HasLabel.apply_eq hS (by omega) ha.isCurveFamily hb.isCurveFamily hc'.isCurveFamily
    hab.crosses ((markedMulti D Y).transverse 1 2 (by decide)) hac.crosses
    (fun k => (ha.1 k).isEmbedding) (fun k => (hb.1 k).isEmbedding) (fun k => (hc'.1 k).isEmbedding)
    (fun k h => ha.2.2.2 (mem_iUnion.2 ⟨k, h⟩)) (fun k h => hb.2.2.2 (mem_iUnion.2 ⟨k, h⟩))
    (fun k h => hc'.2.2.2 (mem_iUnion.2 ⟨k, h⟩)) hq ψ hκ hκ'
    (circleSum_mem_windingSpan (fun k => (ha.1 k).isEmbedding) p) h₁ h₂
  exact mul_left_cancel₀ two_ne_zero <| (two_mul_dotProduct_eq hv₀ hd hx hκ hc h₁).trans
    (e.trans (two_mul_dotProduct_eq hv hd hy hκ' hc h₂).symm)

end Triangle

section Book

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {F : WindingFrame B.Surface (B.number + 1)}

/-- **The Chern numbers of the two structures of a book**, the canonical one of the fibred manifold
and that of the contact structure, are the same on the periodic domains that are bounded by the
lower circles and circles that bound discs in the upper handlebodies of both manifolds. -/
theorem dotProduct_eq_of_book (hK : IsSupportingOpenBook X.orientation α K ρ) [NeZero B.number]
    (hF : B.IsFrame F) {N : ℕ} (htip : HasTipsBeside F (Fin.last B.number) N) (hN : 0 < N)
    {A : C(B.Surface, Circle)} (hA : IsFrameAngle F (Fin.last B.number) A) {n : ℕ} (hn : 1 + 1 < n)
    {hw : F.bumpPoint n 1 ∉
      circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core}
    (hgen : IsGeneric (F.bumpTriple n hw) (.refl _)) (Δ : MultiAnalyticData (F.bumpTriple n hw))
    {s : X.SpinClass} (hs : IsContactSpinClass X.orientation α s)
    {v₀ v : Fin (B.number + 1) → ℤ}
    (hv₀ : IsChernVector (woundDiagram hF htip hN hA one_pos hn hgen Δ) S.canonicalClass v₀)
    (hv : IsChernVector (coreDiagram hF htip hN hA one_pos hn hgen Δ) s v)
    {b : Fin (B.number + 1) → Circle → B.Surface} {z : B.Surface} (hl : IsAttachingFamily F.lower z)
    (hb : IsAttachingFamily b z) (hlb : IsTransversePair F.lower b) {m : Fin (B.number + 1)}
    (h₀ : ∀ j ≠ m, BoundsDiscIn B.upperBodyᶜᶜ (B.placed ∘ b j))
    (h₁ : ∀ j ≠ m, BoundsDiscIn (B.dual.toBase '' B.upperBodyᶜ)ᶜ ((B.dual.toBase ∘ B.placed) ∘ b j))
    {P : B.Surface → ℤ} (hP : IsPeriodicDomain univ (circleSet F.lower) (circleSet b) {z} P)
    (hm : ∀ θ, b m (Circle.exp θ) ∉ circleSet F.lower → HasJump P (b m) θ 0)
    {x : Fin (B.number + 1) → ℤ}
    (hx : ∀ i θ, F.lower i (Circle.exp θ) ∉ circleSet b → HasJump P (F.lower i) θ (x i)) :
    x ⬝ᵥ v₀ = x ⬝ᵥ v := by
  have hρ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ (⋃ j, range (K j))ᶜ := fun x hx =>
    (hK.2.1.1 x hx).1.contMDiffWithinAt
  -- the field across the pages
  obtain ⟨T₀, hT₀, hρT⟩ := hK.2.1.2.2
  obtain ⟨f, hfc, hf⟩ := exists_isBookField hK.2.1.1 hρT
  have hfr := hf.isRelativeVectorField hfc.continuous
  obtain ⟨-, u, hu, hαu, rfl⟩ := hs
  -- the two generators
  obtain ⟨A', c, hAρ, hAF⟩ := B.exists_angle hρ
  obtain ⟨hFA, hFc⟩ := hAF F hF
  have hq := isGeneratorSpinClass_least hK hF htip hN hFA hAρ hFc (k := n) (by omega) hf hfr
  have hp := hF.isGeneratorSpinClass_bumpPoint hρ hFA hAρ hFc (n := n) (k := 0) (by omega) hf hfr
    hq (Or.inl rfl)
  let p : (woundDiagram hF htip hN hA one_pos hn hgen Δ).Generator :=
    ⟨_, mk_turns_mem hFc.isCrossingTuple (k := 0) (by omega) (Or.inl rfl)⟩
  let q : (coreDiagram hF htip hN hA one_pos hn hgen Δ).Generator :=
    ⟨SymmetricProductSpace.mk fun j => F.core j (c j), mk_mem_torus_iff.2 hFc.isCrossingTuple,
      mk_mem_torus _ c⟩
  have hcut := F.isCutPosition_fall hFc.isCrossingTuple (n := n) (k := 0) (by omega)
  obtain ⟨ψ, -⟩ := hcut.exists_class (M := F.bumpTriple n hw) (i := 0) (j := 1) (l := 2) rfl rfl
    (x := p) (y := ⟨_, F.woundTheta_mem (bumpShift n)⟩) (v := q)
    (F.mk_fallTuple hFc.isCrossingTuple (by omega)) F.woundTheta_eq
    (congrArg SymmetricProductSpace.mk (funext fun j => (hcut.band_level_zero j).symm))
  obtain ⟨ht, -⟩ := bumpPoint_height (n := n) (j := 1) (by omega)
  have hsplit := (hF.isComplexHeegaardDiagram (n := n) (w := F.bumpPoint n 1) fun h =>
    F.bumpPoint_notMem (by omega) (Or.inl h)).complexStructure.isHeegaardSplitting
  have hcl : closure B.upperBodyᶜ = B.lowerBody := by
    rw [← MOV.interior_fst_eq hsplit]
    exact (MOV.closure_interior_fst (M := (reversed S.result).toClosed) hsplit).1
  have hU : B.dual.toBase '' B.upperBodyᶜ = (tunnelBody (backTube B.tube) B.tunnel)ᶜ :=
    image_preimage_eq (tunnelBody (backTube B.tube) B.tunnel)ᶜ B.dual.toBase.surjective
  have he : B.dual.toBase ∘ B.placed = B.inclusion :=
    funext fun p => B.dual.toBase.apply_symm_apply _
  have := B.isOfType.compactSpace
  refine dotProduct_eq_of_triangle _ _ _ hgen Δ hv₀ hv (x := p) ⟨_, rfl, ?_⟩ (y := q) ⟨_, rfl, ?_⟩
    (q := ⟨_, F.woundTheta_mem (bumpShift n)⟩) (m := (0 : Fin 1)) (isTorsionGenerator_wound hw
      ⟨(F.s₀, _), abs_lt.2 ⟨lt_of_le_of_lt (by norm_num) ht.1, ht.2.trans_le (by norm_num)⟩, rfl⟩)
    ψ hl.isCurveFamily.continuous
    (circleSum_mem_of_isPeriodicDomain F.isOfType hl hb hlb hP hm hx fun j hj =>
      degree_mem_windingSpan_of_boundsDiscIn (D := woundDiagram hF htip hN hA one_pos hn hgen Δ)
        (h₀ j hj))
    (circleSum_mem_of_isPeriodicDomain F.isOfType hl hb hlb hP hm hx fun j hj =>
      degree_mem_windingSpan_of_boundsDiscIn (D := coreDiagram hF htip hN hA one_pos hn hgen Δ)
        (h₁ j hj))
  · rw [← compl_compl B.upperBody, ← hcl] at hp
    exact hp
  · rw [mk_eq_mk_of_isSupportingOpenBook hK hu hfr hαu hf]
    rw [← compl_compl (tunnelBody _ _), tunnelExterior, ← hU, ← he] at hq
    exact hq

end Book

end RefinedNotions.OpenBookClass

end
