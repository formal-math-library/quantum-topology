/-
A class that two surgeries carry along, in both orders.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.SquareSystems
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.ClassTheory
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.ModelReading

/-!
# Classes in the square of two surgeries

Two disjoint surgeries commute on the values of classes over the side below both tubes, when the
composites of the exchanges in both orders have one sum. Then a class of the manifold after both
surgeries that has one image after each of them has one image before them.

## Main definitions

* `RefinedNotions.ClassTheory.IsTotal`: sums of the composites through a handlebody.
* `RefinedNotions.ClassTheory.HasTotals`: both orders of two surgeries have one sum.

## Main result

* `RefinedNotions.IsSurgerySquare.goesTo`: the fourth surgery.
-/

open CategoryTheory Set Function Canon HeegaardFloer FloerAnalysis StatementNotions
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality BasedSurface
open FurtherProofs.ContactClass GaugeAnalysis.KnotExterior
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff Topology

noncomputable section

namespace RefinedNotions

variable {H : ClassTheory}

namespace ClassTheory

/-- The map `t` has the values of the sum of the composites of the exchanges from `P` to `R` through
the handlebody `X`, where at most one pair in the middle has a part in it. -/
structure IsTotal (H : ClassTheory) {F : BasedSurface} (P R : BodyPair F) (X : Body F)
    (t : H.Value P → H.Value R) : Prop where
  fst {Q : BodyPair F} (hl : Q.lower = P.lower) (hu : Q.upper = X) : H.Exchange P Q
  snd {Q : BodyPair F} (hl : Q.lower = P.lower) (hu : Q.upper = X) : H.Exchange Q R
  /-- A value without images in the middle has none at the end. -/
  eq_zero {z : H.Value P}
    (hz : ∀ (Q : BodyPair F) (h : H.Exchange P Q), Q.upper = X → H.map h z = 0) : t z = 0
  /-- A value with an image for one pair in the middle alone. -/
  eq {z : H.Value P} {Q : BodyPair F} (h : H.Exchange P Q) (h' : H.Exchange Q R) (hQ : Q.upper = X)
    (hz : ∀ (Q' : BodyPair F) (h : H.Exchange P Q'), Q'.upper = X → Q' ≠ Q → H.map h z = 0) :
    H.map h' (H.map h z) = t z

section Tubes

variable {X X₀ : BasedThreeManifold} {L : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube L}
  (E : DualTube X X₀ T) {h : X.carrier → ℝ}
  (hh : ∀ x, levelFn T x = 0 → h =ᶠ[𝓝 x] fun y => 1 - levelFn T y)
  (hw : X.basepoint ∉ T.closedTube) {W : BasedSide X} (hW : W.IsBelow h T.closedTube)
  {W₀ : BasedSide (reversed X₀)} (hW₀ : W₀.carrier = E.toBase ⁻¹' W.carrier)
  {k : (reversed X₀).SpinClass} {s : (reversed X).SpinClass} {F : BasedSurface}
  {a : H.Class k} (ha : a ≠ 0) {b : H.Class s} (hb : b ≠ 0)

include hh hw hW hW₀ ha hb

/-- **Classes of the surgered manifold** have values on the surfaces of the manifold. -/
theorem exists_isReading_source {i : C(F, X.carrier)} {P : BodyPair F} {z : H.Value P}
    (hz : H.IsReading (turnedSide W) i P b z) :
    ∃ (i₀ : C(F, X₀.carrier)) (P₀ : BodyPair F) (z₀ : H.Value P₀),
      (∀ x, E.toBase (i₀ x) = i x) ∧ P.lower = P₀.lower ∧ H.IsReading W₀ i₀ P₀ a z₀ := by
  obtain ⟨n, d, hP, hn, hi⟩ := H.exists_vertex hz
  let n₀ : FloerVertex (reversed X₀) .hat k := vertexOver .hat k W₀
  have hn₀ : n₀.side = W₀ := side_vertexOver W₀
  have hne : ∀ k : FloerVertex (reversed X) .hat s, (k.diagram.spinGenerators s).Nonempty :=
    fun k => by_contra fun hk => hb (H.eq_zero hk b)
  have hne₀ : ∀ l : FloerVertex (reversed X₀) .hat k, (l.diagram.spinGenerators k).Nonempty :=
    fun l => by_contra fun hl => ha (H.eq_zero hl a)
  have hU₀ : n₀.side.carrier = E.toBase ⁻¹' W.carrier := hn₀ ▸ hW₀
  obtain ⟨u⟩ := nonempty_vertexReading
    (genus_eq_of_isBelow E hw hW hU₀ hn ▸ hP.genus_pos) (hne₀ n₀)
  obtain ⟨g, hg⟩ := exists_isCarriedSide E hh hw (pairReading .hat k) (pairReading .hat s) u
    ⟨F, d, P, hP⟩ hW hU₀ hn (hne₀ := hne₀) (hne := hne)
  have hgs : ∀ y, g.symm (g y) = y := g.toDiffeomorph.symm_apply_apply
  let i₀ : C(F, X₀.carrier) := ⟨fun y => u.incl (g.symm y),
    u.incl.continuous.comp g.toDiffeomorph.symm.continuous⟩
  obtain ⟨z₀, hz₀⟩ := H.exists_isReading (u.isDiagramPair.map g) (i := i₀) (fun y =>
    (congrArg u.incl (hgs _)).trans (u.incl_chart y)) a
  refine ⟨i₀, BodyPair.move g u.pair, z₀, fun y => ?_, hg.rel.lower_eq, hn₀ ▸ hz₀⟩
  exact (hg.incl_apply (g.symm y)).symm.trans ((congrArg (n.diagram.inclusion ∘ d.symm)
    (g.toDiffeomorph.apply_symm_apply y)).trans ((hi _).symm.trans
      (congrArg i (d.apply_symm_apply y))))

/-- **Classes of the manifold** have values on the surfaces of the surgered manifold. -/
theorem exists_isReading_target {i₀ : C(F, X₀.carrier)} {P₀ : BodyPair F} {z₀ : H.Value P₀}
    (hz₀ : H.IsReading W₀ i₀ P₀ a z₀) :
    ∃ (i : C(F, X.carrier)) (P : BodyPair F) (z : H.Value P),
      (∀ x, E.toBase (i₀ x) = i x) ∧ P.lower = P₀.lower ∧
        H.IsReading (turnedSide W) i P b z := by
  obtain ⟨n₀, d, hP, hn₀, hi⟩ := H.exists_vertex hz₀
  let n : FloerVertex (reversed X) .hat s := vertexOver .hat s (turnedSide W)
  have hn : n.side = turnedSide W := side_vertexOver _
  have hne : ∀ k : FloerVertex (reversed X) .hat s, (k.diagram.spinGenerators s).Nonempty :=
    fun k => by_contra fun hk => hb (H.eq_zero hk b)
  have hne₀ : ∀ l : FloerVertex (reversed X₀) .hat k, (l.diagram.spinGenerators k).Nonempty :=
    fun l => by_contra fun hl => ha (H.eq_zero hl a)
  have hU₀ : n₀.side.carrier = E.toBase ⁻¹' W.carrier := hn₀ ▸ hW₀
  obtain ⟨v⟩ := nonempty_vertexReading
    (genus_eq_of_isBelow E hw hW hU₀ hn ▸ hP.genus_pos) (hne n)
  obtain ⟨g, hg⟩ := exists_isCarriedSide E hh hw (pairReading .hat k) (pairReading .hat s)
    ⟨F, d, P₀, hP⟩ v hW hU₀ hn (hne₀ := hne₀) (hne := hne)
  have hgs : ∀ y, g (g.symm y) = y := g.toDiffeomorph.apply_symm_apply
  let i : C(F, X.carrier) := ⟨fun y => v.incl (g y),
    v.incl.continuous.comp g.toDiffeomorph.continuous⟩
  have h1 : IsUpperExchange (BodyPair.move g.symm (BodyPair.move g P₀))
    (BodyPair.move g.symm v.pair) := IsUpperExchange.move g.symm hg.rel
  have h2 : BodyPair.move g.symm (BodyPair.move g P₀) = P₀ := bodyPairs.move_symm_eq rfl
  rw [h2] at h1
  obtain ⟨z, hz⟩ := H.exists_isReading (v.isDiagramPair.map g.symm) (i := i) (fun y =>
    (congrArg v.incl (hgs _)).trans (v.incl_chart y)) b
  refine ⟨i, BodyPair.move g.symm v.pair, z, fun y => ?_, h1.lower_eq, hn ▸ hz⟩
  exact (congrArg E.toBase ((congrArg i₀ (d.apply_symm_apply y)).symm.trans (hi _))).trans
    (hg.incl_apply y).symm

end Tubes

section Through

variable {X X₀ : BasedThreeManifold} {L : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube L}
  {E : DualTube X X₀ T} {k : (reversed X₀).SpinClass} {s : (reversed X).SpinClass}
  {W : BasedSide X} {a : H.Class k} {b : H.Class s}

/-- **Two surgeries in a row**: the image of a class after both is that of its image after the
first. -/
theorem GoesTo.eq_of_isTotal (g : H.GoesTo E W a b) {F : BasedSurface} {i₀ : C(F, X₀.carrier)}
    {i : C(F, X.carrier)} (hi : ∀ x, E.toBase (i₀ x) = i x) {W₀ : BasedSide (reversed X₀)}
    (hW₀ : W₀.carrier = E.toBase ⁻¹' W.carrier) (u : ∀ x, i x ∈ W.carrierᶜ) {P R : BodyPair F}
    {t : H.Value P → H.Value R} (ht : H.IsTotal P R (dyingLoops i u) t) {z₀ : H.Value P}
    (hz₀ : H.IsReading W₀ i₀ P a z₀) :
    (b = 0 → t z₀ = 0) ∧ (b ≠ 0 → ∀ {Q : BodyPair F} {z : H.Value Q},
      H.IsReading (turnedSide W) i Q b z → Q.lower = P.lower →
        ∃ h : H.Exchange Q R, H.map h z = t z₀) := by
  refine ⟨fun hb => ht.eq_zero fun Q h hQ => ?_, fun hb Q z hz hl => ?_⟩
  · obtain ⟨h1, h2⟩ := g.map_eq hi hW₀ h u hQ hz₀
    by_cases hr : ∃ z, H.IsReading (turnedSide W) i Q b z
    · obtain ⟨z, hz⟩ := hr
      exact (h1 z hz).trans ((H.eq_zero_iff hz).2 hb)
    · exact h2 (not_exists.1 hr)
  · have hQ : Q.upper = dyingLoops i u := hz.isSmoothEmbedding.2.2.2 u
    have h := ht.fst hl hQ
    refine ⟨ht.snd hl hQ, ?_⟩
    rw [← ht.eq h (ht.snd hl hQ) hQ fun Q' h hQ' hne => (g.map_eq hi hW₀ h u hQ' hz₀).2
      fun z' hz' => hne (hz'.eq_pair hz hb), (g.map_eq hi hW₀ h u hQ hz₀).1 z hz]

end Through

end ClassTheory

variable {X X₀ : BasedThreeManifold} {L : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube L}
  (E : DualTube X X₀ T)

/-- A surface off the core of the surgered manifold is embedded in the manifold. -/
theorem DualTube.isSmoothEmbedding_toBase {F : BasedSurface} {i₀ : C(F, X₀.carrier)}
    (hi₀ : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ i₀) (hK : ∀ x, i₀ x ∉ range (E.knot 0))
    {i : C(F, X.carrier)} (hi : ∀ x, E.toBase (i₀ x) = i x) :
    Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ i := by
  have h1 : (i : F → X.carrier) = E.toBase ∘ i₀ := (funext hi).symm
  have h2 : ContMDiff (𝓡 2) (𝓡 3) ∞ i := fun x => h1 ▸
    (E.contMDiffAt_toBase _ (hK x)).comp x (hi₀.contMDiff x)
  refine Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) h2
    (fun x y h => hi₀.isEmbedding.injective (E.toBase.injective (by rw [hi, h, hi]))) fun x => ?_
  rw [h1, mfderiv_comp x ((E.contMDiffAt_toBase _ (hK x)).mdifferentiableAt (by simp))
    (hi₀.contMDiff.mdifferentiableAt (by simp))]
  have h3 := E.isLocalDiffeomorphAt_toBase (hK x)
  rw [← h3.mfderivToContinuousLinearEquiv_coe (by simp)]
  exact (h3.mfderivToContinuousLinearEquiv (by simp)).injective.comp
    (hi₀.isImmersion.injective_mfderiv (by simp) x)

section Square

variable {X X₁ X₂ Z : BasedThreeManifold} {K C : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {S : Knot.Tube C} {C₁ : Knot.Link (𝓡 3) X₁.carrier 1} {S₁ : Knot.Tube C₁}
  {K₂ : Knot.Link (𝓡 3) X₂.carrier 1} {T₂ : Knot.Tube K₂} {E₁ : DualTube X X₁ T}
  {E₂ : DualTube X X₂ S} {E₃ : DualTube X₁ Z S₁} {E₄ : DualTube X₂ Z T₂}

/-- **The other tube** lies above the same side of the surgered manifold. -/
theorem isBelow_of_toBase (E : DualTube X X₁ T) (hS₁ : ∀ p, E.toBase (S₁ 0 p) = S 0 p)
    (hTS : Disjoint T.closedTube S.closedTube) {f : X.carrier → ℝ}
    (hfT : ∀ x, levelFn T x = 0 → f =ᶠ[𝓝 x] fun y => 1 - levelFn T y)
    (hfS : ∀ x, levelFn S x = 0 → f =ᶠ[𝓝 x] fun y => 1 - levelFn S y)
    (hT : X.basepoint ∉ T.closedTube) (hS : X.basepoint ∉ S.closedTube) {U : BasedSide X}
    (hU : U.IsBelow f (T.closedTube ∪ S.closedTube)) {W : BasedSide X₁}
    (hW : W.carrier = E.toBase ⁻¹' U.carrier) :
    (∀ y, levelFn S₁ y = 0 → f ∘ E.toBase =ᶠ[𝓝 y] fun z => 1 - levelFn S₁ z) ∧
      X₁.basepoint ∉ S₁.closedTube ∧ W.IsBelow (f ∘ E.toBase) S₁.closedTube := by
  have hlev := levelFn_toBase E hS₁
  have e : E.toBase ⁻¹' S.closedTube = S₁.closedTube := Set.ext fun y => by
    rw [mem_preimage, mem_closedTube_iff_levelFn, mem_closedTube_iff_levelFn, hlev]
  refine ⟨fun y hy => ?_, ?_, ?_⟩
  · have h0 : levelFn S (E.toBase y) = 0 := (hlev y).trans hy
    have hy' := DualTube.notMem_core E fun h =>
      disjoint_left.1 hTS h ((mem_closedTube_iff_levelFn _).2 h0.le)
    filter_upwards [(E.contMDiffAt_toBase y hy').continuousAt.eventually (hfS _ h0)] with z hz
    rw [comp_apply, hz, hlev]
  · rw [← e, mem_preimage, E.toBase_basepoint]
    exact hS
  · obtain ⟨V, hV, h⟩ := DualTube.exists_side_isBelow E hfT hT hTS hU
    obtain rfl : V = W := BasedSide.ext (hV.trans hW.symm)
    exact e ▸ h

/-- A surface off a knot lies in the surgered manifold. -/
theorem DualTube.exists_lift (E : DualTube X X₁ T) {F : BasedSurface} {i : C(F, X.carrier)}
    (hK : ∀ x, i x ∉ range (K 0)) : ∃ i₁ : C(F, X₁.carrier), ∀ x, E.toBase (i₁ x) = i x :=
  ⟨⟨fun x => E.toBase.symm (i x), continuous_iff_continuousAt.2 fun x =>
    (DualTube.contMDiffAt_symm E (hK x)).continuousAt.comp i.continuous.continuousAt⟩,
      fun _ => E.toBase.apply_symm_apply _⟩

/-- **Both orders of two surgeries** have one sum on the values of classes at the side `U`. -/
def ClassTheory.HasTotals (H : ClassTheory) (E₁ : DualTube X X₁ T) (E₂ : DualTube X X₂ S)
    (E₃ : DualTube X₁ Z S₁) (U : BasedSide X) : Prop :=
  ∀ ⦃F : BasedSurface⦄ ⦃i : C(F, X.carrier)⦄ ⦃i₁ : C(F, X₁.carrier)⦄ ⦃i₂ : C(F, X₂.carrier)⦄
    ⦃i₃ : C(F, Z.carrier)⦄ (_ : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ i)
    (_ : range i = frontier U.carrier) (_ : i F.point = X.basepoint)
    (_ : ∀ x, E₁.toBase (i₁ x) = i x) (_ : ∀ x, E₂.toBase (i₂ x) = i x)
    (_ : ∀ x, E₃.toBase (i₃ x) = i₁ x) (u : ∀ x, i x ∈ U.carrierᶜ)
    (u₁ : ∀ x, i₁ x ∈ (E₁.toBase ⁻¹' U.carrier)ᶜ) (u₂ : ∀ x, i₂ x ∈ (E₂.toBase ⁻¹' U.carrier)ᶜ)
    (u₃ : ∀ x, i₃ x ∈ (E₃.toBase ⁻¹' (E₁.toBase ⁻¹' U.carrier))ᶜ)
    (v : ∀ x, i₃ x ∈ closure (E₃.toBase ⁻¹' (E₁.toBase ⁻¹' U.carrier))) ⦃P R : BodyPair F⦄,
    P.lower = dyingLoops i₃ v → P.upper = dyingLoops i₃ u₃ → R.upper = dyingLoops i u →
      R.lower = P.lower →
        ∃ t, H.IsTotal P R (dyingLoops i₁ u₁) t ∧ H.IsTotal P R (dyingLoops i₂ u₂) t

variable (Q : IsSurgerySquare E₁ E₂ E₃ E₄) (D : LinkSide T S) {f : X.carrier → ℝ}
  (hD : D.side.IsBelow f (T.closedTube ∪ S.closedTube))
  (hfT : ∀ x, levelFn T x = 0 → f =ᶠ[𝓝 x] fun y => 1 - levelFn T y)
  (hfS : ∀ x, levelFn S x = 0 → f =ᶠ[𝓝 x] fun y => 1 - levelFn S y)
  (hT : X.basepoint ∉ T.closedTube) (hS : X.basepoint ∉ S.closedTube)
  {W₁ : BasedSide X₁} (hW₁ : W₁.carrier = E₁.toBase ⁻¹' D.side.carrier)
  {W₂ : BasedSide X₂} (hW₂ : W₂.carrier = E₂.toBase ⁻¹' D.side.carrier)
  {k : (reversed Z).SpinClass} {k₁ : (reversed X₁).SpinClass} {k₂ : (reversed X₂).SpinClass}
  {s : (reversed X).SpinClass} {a : H.Class k} {b₁ : H.Class k₁} {b₂ : H.Class k₂} {b : H.Class s}

include Q D hD hfT hfS hT hS hW₁ hW₂

/-- **Classes in the square of two surgeries.** A class of the manifold after both surgeries goes to
classes after either. If one of them goes to a class before the surgeries, so does the other. -/
theorem IsSurgerySquare.goesTo (hH : H.HasTotals E₁ E₂ E₃ D.side) (h₃ : H.GoesTo E₃ W₁ a b₁)
    (h₄ : H.GoesTo E₄ W₂ a b₂) (h₂ : H.GoesTo E₂ D.side b₂ b) : H.GoesTo E₁ D.side b₁ b := by
  have hTS : Disjoint T.closedTube S.closedTube := disjoint_left.2 fun x h1 h2 =>
    (D.lt_or_lt x).elim
      (fun h => (D.level_pos.trans h).not_ge ((mem_closedTube_iff_levelFn x).1 h1))
      fun h => (D.level_pos.trans h).not_ge ((mem_closedTube_iff_levelFn x).1 h2)
  obtain ⟨hh₁, hw₁, hB₁⟩ := isBelow_of_toBase E₁ Q.toBase_second hTS hfT hfS hT hS hD hW₁
  obtain ⟨hh₂, hw₂, hB₂⟩ := isBelow_of_toBase E₂ Q.toBase_first hTS.symm hfS hfT hS hT
    (union_comm _ _ ▸ hD) hW₂
  have hDT : D.side.IsBelow f T.closedTube := by
    obtain ⟨k, h1, h2, h3, h4⟩ := hD
    exact ⟨k, h1, fun x hx => h2 x (Or.inl hx), h3, fun x hx => h4 x (Or.inl hx)⟩
  have hDS : D.side.IsBelow f S.closedTube := by
    obtain ⟨k, h1, h2, h3, h4⟩ := hD
    exact ⟨k, h1, fun x hx => h2 x (Or.inr hx), h3, fun x hx => h4 x (Or.inr hx)⟩
  obtain ⟨hDo, hTD⟩ := isOpen_and_disjoint_of_isBelow hT hDT
  obtain ⟨-, hSD⟩ := isOpen_and_disjoint_of_isBelow hS hDS
  have hoff : ∀ x ∈ closure D.side.carrier, x ∉ range (K 0) ∪ range (C 0) := fun x hx h =>
    h.elim (fun h => disjoint_left.1 hTD (DualTube.range_subset_closedTube T h) hx)
      fun h => disjoint_left.1 hSD (DualTube.range_subset_closedTube S h) hx
  -- the side after both surgeries
  obtain ⟨V, hV⟩ := DualTube.exists_side E₃ hh₁ hw₁ hB₁
  let W₃ : BasedSide (reversed Z) := turnedSide V
  have hW₃ : W₃.carrier = E₃.toBase ⁻¹' W₁.carrier := hV
  have hW₄ : W₃.carrier = E₄.toBase ⁻¹' W₂.carrier := hV.trans <| by
    rw [hW₁, hW₂]
    refine Set.ext fun z => ⟨fun h => ?_, fun h => ?_⟩
    · exact (congrArg (· ∈ D.side.carrier) (Q.toBase_eq z (hoff _ (subset_closure h)))).mpr h
    · exact (congrArg (· ∈ D.side.carrier) (Q.symm.toBase_eq z
        (union_comm _ _ ▸ hoff _ (subset_closure h)))).mpr h
  -- both orders on one surface
  have key : ∀ {F : BasedSurface} {i : C(F, X.carrier)} {i₁ : C(F, X₁.carrier)}
      {i₂ : C(F, X₂.carrier)} {i₃ : C(F, Z.carrier)} {P R : BodyPair F} {z₀ : H.Value P}
      (u : ∀ x, i x ∈ D.side.carrierᶜ) (_ : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ i)
      (_ : range i = frontier D.side.carrier) (_ : i F.point = X.basepoint)
      (_ : ∀ x, E₁.toBase (i₁ x) = i x) (_ : ∀ x, E₂.toBase (i₂ x) = i x)
      (_ : ∀ x, E₃.toBase (i₃ x) = i₁ x) (_ : R.upper = dyingLoops i u) (_ : R.lower = P.lower)
      (_ : H.IsReading W₃ i₃ P a z₀), ∃ (u₁ : ∀ x, i₁ x ∈ W₁.carrierᶜ)
        (u₂ : ∀ x, i₂ x ∈ W₂.carrierᶜ) (t : H.Value P → H.Value R),
          H.IsTotal P R (dyingLoops i₁ u₁) t ∧ H.IsTotal P R (dyingLoops i₂ u₂) t := by
    intro F i i₁ i₂ i₃ P R z₀ u hi hr hp e₁ e₂ e₃ hR hl hz
    have u₁ : ∀ x, i₁ x ∈ (E₁.toBase ⁻¹' D.side.carrier)ᶜ := fun x h => u x (e₁ x ▸ h)
    have u₂ : ∀ x, i₂ x ∈ (E₂.toBase ⁻¹' D.side.carrier)ᶜ := fun x h => u x (e₂ x ▸ h)
    have u₃ : ∀ x, i₃ x ∈ (E₃.toBase ⁻¹' (E₁.toBase ⁻¹' D.side.carrier))ᶜ := fun x h =>
      u₁ x (e₃ x ▸ h)
    have hW : W₃.carrierᶜ = (E₃.toBase ⁻¹' (E₁.toBase ⁻¹' D.side.carrier))ᶜ := by rw [hW₃, hW₁]
    have hP := (hz.isSmoothEmbedding.2.2.2 fun x => hW ▸ u₃ x).trans (dyingLoops_congr hW _ u₃)
    have hW' := congrArg closure (compl_injective hW)
    have v : ∀ x, i₃ x ∈ closure W₃.carrier := fun x =>
      frontier_subset_closure (hz.isSmoothEmbedding.2.1 ▸ mem_range_self x)
    have hP' := (hz.lower_eq v).trans (dyingLoops_congr hW' _ fun x => hW' ▸ v x)
    obtain ⟨t, h₁, h₂⟩ := hH hi hr hp e₁ e₂ e₃ u u₁ u₂ u₃ _ hP' hP hR hl
    refine ⟨fun x => hW₁ ▸ u₁ x, fun x => hW₂ ▸ u₂ x, t, ?_, ?_⟩
    · exact dyingLoops_congr (congrArg compl hW₁) _ u₁ ▸ h₁
    · exact dyingLoops_congr (congrArg compl hW₂) _ u₂ ▸ h₂
  have h0 : b₁ = 0 → b = 0 := fun hb₁ => by_contra fun hb => by
    have hb₂ : b₂ ≠ 0 := fun h => hb (h₂.eq_zero h)
    have ha : a ≠ 0 := fun h => hb₂ (h₄.eq_zero h)
    obtain ⟨F, i, R, z, hz, hz0⟩ := H.exists_isReading_ne_zero (V := turnedSide D.side)
      (fun n hn => by
        have h1 := isOfType_of_isSmoothHeegaardSplitting D.isLinkFrame.isSplitting
          (F := n.diagram.Surface) (i := n.diagram.inclusion)
          n.diagram.isDiagram.complexStructure.isEmbedding
          ((range_inclusion_eq_frontier n).trans (by
            rw [hn, ← frontier_compl]
            exact congrArg frontier ((congrArg compl D.side_eq).trans (compl_compl _))))
        have h2 := Surface.IsOfType.genus_eq (FloerTheory.GradingDefect.isOfType_surface n.diagram) h1
        omega) hb
    obtain ⟨i₂, P₂, z₂, e₂, r₂, hz₂⟩ := H.exists_isReading_source E₂ hfS hS hDS
      (W₀ := turnedSide W₂) hW₂ hb₂ hb hz
    obtain ⟨i₃, P, z₀, e₄, r₄, hz₀⟩ := H.exists_isReading_source E₄ hh₂ hw₂ hB₂ hW₄ ha hb₂ hz₂
    obtain ⟨hi, hr, hp, hu⟩ := hz.isSmoothEmbedding
    have hri : ∀ x, i x ∈ frontier D.side.carrier := fun x => hr ▸ mem_range_self x
    have u : ∀ x, i x ∈ D.side.carrierᶜ := fun x => (hDo.frontier_eq ▸ hri x :
      i x ∈ closure D.side.carrier \ D.side.carrier).2
    have hio : ∀ x, i x ∉ range (K 0) ∪ range (C 0) := fun x =>
      hoff _ (frontier_subset_closure (hri x))
    obtain ⟨i₁, e₁⟩ := DualTube.exists_lift E₁ (i := i) fun x h => hio x (Or.inl h)
    have e₃ : ∀ x, E₃.toBase (i₃ x) = i₁ x := fun x => E₁.toBase.injective <|
      (Q.symm.toBase_eq _ (by rw [e₄, e₂, union_comm]; exact hio x)).trans (by rw [e₄, e₂, e₁])
    obtain ⟨u₁, u₂, t, H₁, H₂⟩ := key u hi hr hp e₁ e₂ e₃ (hu u) (r₂.trans r₄) hz₀
    have v₁ := (h₃.eq_of_isTotal e₃ hW₃ u₁ H₁ hz₀).1 hb₁
    obtain ⟨g₂, v₂⟩ := (h₄.eq_of_isTotal e₄ hW₄ u₂ H₂ hz₀).2 hb₂ hz₂ r₄
    exact hz0 (((h₂.map_eq e₂ (W₀ := turnedSide W₂) hW₂ g₂ u (hu u) hz₂).1 z hz).symm.trans
      (v₂.trans v₁))
  refine ⟨h0, fun {F i₁ i} e₁ W₀ hW₀ P₁ R h u hR z₁ hz₁ => ?_⟩
  obtain rfl : W₀ = turnedSide W₁ := BasedSide.ext (hW₀.trans hW₁.symm)
  by_cases hb₁ : b₁ = 0
  · have e : H.map h z₁ = 0 := by rw [(H.eq_zero_iff hz₁).2 hb₁, H.map_zero]
    exact ⟨fun z hz => e.trans ((H.eq_zero_iff hz).2 (h0 hb₁)).symm, fun _ => e⟩
  have ha : a ≠ 0 := fun h => hb₁ (h₃.eq_zero h)
  obtain ⟨i₃, P, z₀, e₃, r₃, hz₀⟩ := H.exists_isReading_source E₃ hh₁ hw₁ hB₁ hW₃ ha hb₁ hz₁
  obtain ⟨hi₁, hr₁, hp₁, -⟩ := hz₁.isSmoothEmbedding
  have hr : range i = frontier D.side.carrier := by
    have h1 : range i = E₁.toBase '' range i₁ := by
      rw [← range_comp]
      exact congrArg range (funext fun x => (e₁ x).symm)
    rw [h1, hr₁, hW₀, DualTube.frontier_preimage E₁ hDo hTD,
      image_preimage_eq _ E₁.toBase.surjective]
  have hio : ∀ x, i x ∉ range (K 0) ∪ range (C 0) := fun x =>
    hoff _ (frontier_subset_closure (hr ▸ mem_range_self x))
  have hi := DualTube.isSmoothEmbedding_toBase E₁ hi₁ (fun x h => hio x (Or.inl
    (e₁ x ▸ (E₁.toBase_mem_core_iff _).2 h))) e₁
  have hp : i F.point = X.basepoint := by rw [← e₁, hp₁]; exact E₁.toBase_basepoint
  obtain ⟨i₂, e₂⟩ := DualTube.exists_lift E₂ (i := i) fun x h => hio x (Or.inr h)
  have e₄ : ∀ x, E₄.toBase (i₃ x) = i₂ x := fun x => E₂.toBase.injective <|
    (Q.toBase_eq _ (by rw [e₃, e₁]; exact hio x)).trans (by rw [e₃, e₂, e₁])
  obtain ⟨u₁, u₂, t, H₁, H₂⟩ := key u hi hr hp e₁ e₂ e₃ hR ((H.lower_eq h).trans r₃) hz₀
  obtain ⟨g₁, v₁⟩ := (h₃.eq_of_isTotal e₃ hW₃ u₁ H₁ hz₀).2 hb₁ hz₁ r₃
  obtain ⟨v₀, v₂⟩ := h₄.eq_of_isTotal e₄ hW₄ u₂ H₂ hz₀
  by_cases hb₂ : b₂ = 0
  · have e : H.map h z₁ = 0 := v₁.trans (v₀ hb₂)
    exact ⟨fun z hz => e.trans ((H.eq_zero_iff hz).2 (h₂.eq_zero hb₂)).symm, fun _ => e⟩
  obtain ⟨i₂', P₂, z₂, e₄', r₄, hz₂⟩ := H.exists_isReading_target E₄ hh₂ hw₂ hB₂ hW₄ ha hb₂ hz₀
  obtain rfl : i₂' = i₂ := ContinuousMap.ext fun x => (e₄' x).symm.trans (e₄ x)
  obtain ⟨g₂, v₂⟩ := v₂ hb₂ hz₂ r₄
  have v := h₂.map_eq e₂ (W₀ := turnedSide W₂) hW₂ g₂ u hR hz₂
  rw [v₂, ← v₁] at v
  exact v

end Square

end RefinedNotions

end
