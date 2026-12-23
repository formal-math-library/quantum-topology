/-
The sign of a trajectory depends on orientations only.
-/
import Canon.Lemmas.MonopoleFloer.Signs.Existence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EqualBorders
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineOrder

/-!
# The sign of a trajectory depends on orientations only

A border of the linearised equation along a path of points consists of further unknowns and further
equations.  The sign of the path stays the same if the path begins later and if the border is
changed, as long as the further unknowns can be moved into each other without meeting the image and
the further equations have the same orientation on the solutions.

## Main result

* `MonopoleFloer.isGluingSign_of_isPositiveOn`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology BoundedContinuousFunction
open Set Manifold MeasureTheory Filter Module UniformSpace MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open Supplements (IsGluingSign)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SingularInstanton (Border)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {X : Type*} [AddCommGroup X] [Module ℝ X] {U₀ : Submodule ℝ X}
  {Φ : U₀ →ₗ[ℝ] ℝ → SmoothSection F} {δ : ℝ}

/-- **Paths which begin later** are, up to the weight, sections over the cylinder which begin
later. -/
private theorem IsSquareSpace.lpEquiv_value (h : IsSquareSpace Φ fun t => δ * t)
    (hφ : ContDiff ℝ ∞ fun t => δ * t) {c : ℝ} {u v : U₀} (huv : ∀ t, Φ v t = Φ u (t + c)) :
    (T.isIdentification_translate c).lpEquiv V rfl rfl ((h.weakSpaces hφ).value u) =
      Real.exp (δ * c) • (h.weakSpaces hφ).value v := by
  have h1 := MetricBundle.coeFn_sliceEquiv_cutLp (F := F)
    ((T.isIdentification_translate c).isSharedCutoff rfl rfl)
    (F.isIdentification_translate c) (fun _ _ => rfl) (θ := fun _ => 1) continuous_const
    (fun _ => abs_one.le) (fun _ => rfl) ((h.weakSpaces hφ).value u)
  rw [(T.isIdentification_translate c).cutLp_isSharedCutoff rfl rfl] at h1
  refine F.sliceEquiv.injective (Lp.ext ?_)
  rw [map_smul]
  filter_upwards [h1, (measurePreserving_add_right volume c).quasiMeasurePreserving.ae
    (h.coeFn_sliceEquiv_value hφ u), h.coeFn_sliceEquiv_value hφ v,
    Lp.coeFn_smul (Real.exp (δ * c)) (F.sliceEquiv ((h.weakSpaces hφ).value v))] with t h2 h3 h4 h5
  rw [h2, h5, Pi.smul_apply, h4, one_smul, huv, smul_smul, ← Real.exp_add, ← mul_add, add_comm c]
  exact h3

section Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle Ψ.frame V}

/-- **Operators along a path which begins later** are those along the path, moved in time. -/
private theorem diagonalOperator_moveJets (γ : Fin (n + 1) → V →L[ℝ] V)
    (B : C(EReal × EReal, Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F))) (c : ℝ)
    (G : F.cylinder.jets) :
    diagonalOperator γ B ⊤ c (MetricFrame.End.moveJets F.isIdentification_translate c G) =
      Ψ.moveLp V c (diagonalOperator γ B ⊤ 0 G) := by
  let b (q : EReal) : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F) :=
    diagonal B ⊤ q
  have h1 : (b c).compContinuous ⟨(· + -c), by fun_prop⟩ = b 0 :=
    BoundedContinuousFunction.ext fun t => by
      refine congrArg B (Prod.ext ?_ ?_)
      · exact (EReal.coe_add_top _).trans (EReal.coe_add_top _).symm
      · show ((t + -c : ℝ) : EReal) + (c : EReal) = (t : EReal) + 0
        rw [← EReal.coe_add, neg_add_cancel_right, add_zero]
  exact (MetricBundle.lineOperator_moveJets F.isIdentification_translate c _ G).trans
    (congrArg (fun b => Ψ.moveLp V c (F.lineOperator F.cylinder γ (.id ℝ V) (.id ℝ V) b G)) h1)

end Cylinder

end FurtherProofs.InstantonKnot

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

private theorem continuous_add_coe (c : ℝ) : Continuous fun a : EReal => a + c :=
  continuous_iff_continuousAt.2 fun _ => ContinuousAt.comp
    (g := fun z : EReal × EReal => z.1 + z.2) (f := fun a : EReal => (a, (c : EReal)))
    (EReal.continuousAt_add (.inr (EReal.coe_ne_bot c)) (.inr (EReal.coe_ne_top c)))
    (continuousAt_id.prodMk continuousAt_const)

/-- The terms `B (p, q + c)`. -/
private def laterTerms {X : Type*} [TopologicalSpace X] (B : C(EReal × EReal, X)) (c : ℝ) :
    C(EReal × EReal, X) :=
  ⟨fun z => B (z.1, z.2 + c), B.continuous.comp (continuous_fst.prodMk
    ((continuous_add_coe c).comp continuous_snd))⟩

private theorem diagonal_laterTerms {X : Type*} [NormedAddCommGroup X] (B : C(EReal × EReal, X))
    (c : ℝ) (p q : EReal) : diagonal (laterTerms B c) p q = diagonal B p (q + c) :=
  BoundedContinuousFunction.ext fun _ => congrArg B (Prod.ext rfl (add_assoc _ _ _))

namespace SliceDatum

attribute [local instance] normedSections innerSections

variable {D : SliceDatum} {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
    (direction D.isLocalFrameOn D.field)} {hT : SolvableOperator (freeOperator hn)}
  {γ : EReal → BlownUp D.Slice} {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
  {K N : EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {k' : EReal → EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {B : C(EReal × EReal, Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
    Completion (FrameFields D.isLocalFrameOn SpinorPair))}

/-- The terms along a path which begins later. -/
private theorem areSwitchedTerms_later (h : AreSwitchedTerms hT q γ K N k' B) (c : ℝ) :
    AreSwitchedTerms hT q (fun a => γ (a + c)) (fun a => K (a + c)) (fun a => N (a + c))
      (fun a b => k' a (b + c)) (laterTerms B c) where
  haveOperators_zero a := h.haveOperators_zero (a + c)
  haveOperators_one a := h.haveOperators_one (a + c)
  isSquareTerm := ⟨fun p q => h.isSquareTerm.apply_coe p (q + c), fun hn => by
    obtain ⟨L, hL, hL'⟩ := h.isSquareTerm.exists_lifts hn
    exact ⟨laterTerms L c, fun p q j => by
      rw [diagonal_laterTerms]
      exact hL _ _ _, fun p q => hL' p (q + c)⟩⟩
  adjoint_apply a b := h.adjoint_apply a (b + c)

private theorem cylinderOperator_laterTerms (δ c : ℝ) (p q : EReal) :
    D.cylinderOperator (laterTerms B c) δ p q = D.cylinderOperator B δ p (q + c) := by
  rw [cylinderOperator_eq, cylinderOperator_eq, diagonal_laterTerms]

variable (D) in
/-- Sections over the cylinder begin later. -/
private def laterJets (c : ℝ) : D.pairs.cylinder.jets ≃ₗᵢ[ℝ] D.pairs.cylinder.jets :=
  MetricFrame.End.moveJets (Ψ := D.metric.earlyEnd) D.pairs.isIdentification_translate c

variable (D) in
/-- Square integrable sections over the cylinder begin later. -/
private def laterLp (c : ℝ) :
    Lp SlicePair 2 D.metric.cylinder.volume ≃ₗᵢ[ℝ] Lp SlicePair 2 D.metric.cylinder.volume :=
  D.metric.earlyEnd.moveLp SlicePair c

private theorem jetValue_laterJets (c : ℝ) (J : D.pairs.cylinder.jets) :
    D.pairs.cylinder.jetValue (D.laterJets c J) = D.laterLp c (D.pairs.cylinder.jetValue J) :=
  (D.pairs.isIdentification_translate c).jetValue_jetEquiv rfl rfl J

/-- Slow paths which begin later, as sections over the cylinder. -/
private theorem laterLp_value {δ : ℝ} (hδ : 0 < δ) {c : ℝ} {u v : slowPaths D.Slice δ}
    (h : ∀ t, (v : ExtendedPath D.Slice) t = (u : ExtendedPath D.Slice) (t + c)) :
    D.laterLp c ((D.slowSpaces hδ (hasRates_mul δ)).value u) =
      Real.exp (δ * c) • (D.slowSpaces hδ (hasRates_mul δ)).value v := by
  refine (isSquareSpace_slowSections (D := D) hδ (hasRates_mul δ)).lpEquiv_value
    (hasRates_mul δ).contDiff fun t => ?_
  refine congrArg D.sectionEquiv (FrameFields.ext' ?_)
  show extendedSection (v.1 t) = extendedSection (u.1 (t + c))
  rw [h]

private theorem cylinderOperator_laterJets (δ c : ℝ) (J : D.pairs.cylinder.jets) :
    D.cylinderOperator B δ ⊤ c (D.laterJets c J) = D.laterLp c (D.cylinderOperator B δ ⊤ 0 J) := by
  exact diagonalOperator_moveJets (Ψ := D.metric.earlyEnd) (F := D.pairs)
    (cylinderSymbol slicePairSymbol) (D.sliceTerms B δ) c J

/-- **The sign of a border which begins later.** -/
private theorem eq_of_isPositiveOn {δ c : ℝ} (hδ : 0 < δ) {𝓛 : Type*} {β : 𝓛 → D.ZeroTerm}
    {σ : 𝓛 → 𝓛 → BorderFunction D.pairs.cylinder.jets (Lp SlicePair 2 D.metric.cylinder.volume)}
    (hσ : D.AreSigns β σ) {x y : 𝓛} (hx : β x = D.sliceTerms B δ (⊤, ⊥))
    (hy : β y = D.sliceTerms B δ (⊤, ⊤)) {P : ExtendedPath D.Slice → ExtendedPath D.Slice}
    (hP : (D.slowSpaces hδ (hasRates_mul δ)).Realises P (D.cylinderOperator B δ ⊤ 0))
    {b b' : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)} {s s' : ℤ}
    (hb : IsSigned hδ (D.cylinderOperator B δ ⊤ 0) (σ y x) b s)
    (hb' : IsSigned hδ (D.cylinderOperator B δ ⊤ c) (σ y x) b' s') (hm : b'.m = b.m)
    (hψ : ∀ r ∈ Icc (0 : ℝ) 1, ∀ w ∈ slowPaths D.Slice δ, ∀ p : Fin b.m → ℝ,
      P w + ∑ j, p j • ((1 - r) • b.ψ j + r • shift c (b'.ψ (Fin.cast hm.symm j))) = 0 → p = 0)
    {k : ℕ} {w : Fin k → slowPaths D.Slice δ} (hw : ∀ j, P (w j) = 0)
    (h : IsPositiveOn b fun j => (w j : ExtendedPath D.Slice))
    (h' : IsPositiveOn b' fun j => shift (-c) (w j : ExtendedPath D.Slice)) : s' = s := by
  have h1 : IsOperatorClass (D.cylinderOperators (β y) (β x)) :=
    MetricBundle.isOperatorClass_lineOperators D.pairs.isIdentification_translate
      (hσ.isInvertible y) (hσ.isInvertible x)
  have h2 := MetricBundle.keepsSigns_lineOperators (Ψ := D.metric.earlyEnd) (F := D.pairs)
    D.pairs.isIdentification_translate h1 (hσ.orients y x) c
  have hL (c : ℝ) : D.cylinderOperator B δ ⊤ c ∈ D.cylinderOperators (β y) (β x) :=
    cylinderOperator_mem (tendsto_const_nhds.congr fun t => (EReal.coe_add_top t).symm)
      (tendsto_coe_add_atTop (EReal.coe_ne_bot c))
      (tendsto_const_nhds.congr fun t => (EReal.coe_add_top t).symm)
      (tendsto_coe_add_atBot (EReal.coe_ne_top c)) hy hx
  have hmove (c : ℝ) (u : slowPaths D.Slice δ) : ∃ v : slowPaths D.Slice δ,
      (v : ExtendedPath D.Slice) = shift c u :=
    ((arePaths_slowSections (he := D.isLocalFrameOn)).exists_move c u).imp fun _ h => h.1
  refine hb.hasSign.eq_of_keepsSigns hb'.hasSign hP (hσ.orients y x) h2 (hL 0) (hL c)
    (jetValue_laterJets c) (cylinderOperator_laterJets δ c) (Real.exp_pos (δ * c)) (fun u => ?_)
    (fun u => ?_) hm ⟨fun u v => ?_, fun r u => ?_⟩ hψ hw h h'
  · obtain ⟨v, hv⟩ := hmove c u
    exact ⟨v, hv, laterLp_value hδ fun t => by rw [hv, shift, add_sub_cancel_right]⟩
  · obtain ⟨v, hv⟩ := hmove (-c) u
    exact ⟨v, hv, laterLp_value hδ fun t => by rw [hv, shift, sub_neg_eq_add]⟩
  · exact funext fun i => (isLinearMap_of_mem_evalForms (hb'.mem_evalForms i)).map_add _ _
  · exact funext fun i => (isLinearMap_of_mem_evalForms (hb'.mem_evalForms i)).map_smul _ _

private theorem sliceTerms_laterTerms (δ c : ℝ) {a b : EReal} (hb : b + c = b) :
    D.sliceTerms (laterTerms B c) δ (a, b) = D.sliceTerms B δ (a, b) := by
  have h1 : laterTerms B c (a, b) = B (a, b) := congrArg B (Prod.ext rfl hb)
  exact congrArg (fun X => InstantonKnot.termCongr D.sectionEquiv X - _) h1

/-- **The sign of a path of points** does not change when the path begins later and its border
moves through borders, if both borders are positive on solutions. -/
theorem isGluingSign_of_isPositiveOn (h : AreSwitchedTerms hT q γ K N k' B)
    (hgap : ∀ τ x y, IsWeakEigenvector (-freeOperator hn + k' ⊤ ⊤) 0 τ x y → x = 0 ∧ y = 0)
    {b b' f g : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)} {c : ℝ} {s : ℤ}
    (hb : b.IsFraming (pathOperator D.isLocalFrameOn D.field q (fun t : ℝ => γ t) fun _ => 0)
      (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice))
    (hb' : b'.IsFraming (pathOperator D.isLocalFrameOn D.field q (fun t : ℝ => γ (t + c : ℝ))
      fun _ => 0) (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice))
    (hf : f.IsFraming (endOperator D.isLocalFrameOn D.field q (γ ⊥)) (weightedPaths D.Slice)
      (weightedPaths D.Slice) (evalForms D.Slice))
    (hg : g.IsFraming (endOperator D.isLocalFrameOn D.field q (γ ⊤)) (weightedPaths D.Slice)
      (weightedPaths D.Slice) (evalForms D.Slice))
    (hm : b'.m = b.m) (hψ : ∀ r ∈ Icc (0 : ℝ) 1, ∀ w ∈ weightedPaths D.Slice,
      ∀ p : Fin b.m → ℝ, pathOperator D.isLocalFrameOn D.field q (fun t : ℝ => γ t) (fun _ => 0) w +
        ∑ j, p j • ((1 - r) • b.ψ j + r • shift c (b'.ψ (Fin.cast hm.symm j))) = 0 → p = 0)
    {k : ℕ} {w : Fin k → ExtendedPath D.Slice} (hw : ∀ j, w j ∈ weightedPaths D.Slice ∧
      pathOperator D.isLocalFrameOn D.field q (fun t : ℝ => γ t) (fun _ => 0) (w j) = 0)
    (hp : IsPositiveOn b w) (hp' : IsPositiveOn b' fun j => shift (-c) (w j))
    (hs : IsGluingSign D.isLocalFrameOn D.field q (fun t : ℝ => γ t) b f g s) :
    IsGluingSign D.isLocalFrameOn D.field q (fun t : ℝ => γ (t + c : ℝ)) b' f g s := by
  have hl := areSwitchedTerms_later h c
  have hbot : (⊥ : EReal) + c = ⊥ := EReal.bot_add _
  have htop : (⊤ : EReal) + c = ⊤ := EReal.top_add_coe c
  have hc : (fun t : ℝ => γ (t + c : ℝ)) = fun t : ℝ => γ ((t : EReal) + c) := rfl
  rw [hc] at hb' ⊢
  have h0 := eventually_isGluingSign_iff.{0} h.haveOperators_zero h.haveOperators_one
    h.isSquareTerm h.adjoint_apply hgap hb hf hg
  have h0' := eventually_isGluingSign_iff.{0} (f := f) (g := g) hl.haveOperators_zero
    hl.haveOperators_one hl.isSquareTerm hl.adjoint_apply (by simpa only [htop] using hgap) hb'
    (by simpa only [hbot] using hf) (by simpa only [htop] using hg)
  have h1 := eventually_exists_areSigns h.isSquareTerm h.adjoint_apply (𝓛 := Bool × Bool)
    fun z => (cond z.1 ⊤ ⊥, cond z.2 ⊤ ⊥)
  have h2 {a c : EReal} {f : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
      (hf : f.IsFraming (switchedOperator D.isLocalFrameOn D.field q γ a c) (slowPaths D.Slice 0)
        (slowPaths D.Slice 0) (evalForms D.Slice)) :=
    eventually_exists_isSigned h.haveOperators_zero h.haveOperators_one h.isSquareTerm
      h.adjoint_apply a c hf
  have h2' {f : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
      (hf : f.IsFraming (switchedOperator D.isLocalFrameOn D.field q (fun a => γ (a + c)) ⊤ 0)
        (slowPaths D.Slice 0) (slowPaths D.Slice 0) (evalForms D.Slice)) :=
    eventually_exists_isSigned hl.haveOperators_zero hl.haveOperators_one hl.isSquareTerm
      hl.adjoint_apply ⊤ 0 hf
  have h6 := eventually_realises_cylinderOperator h.haveOperators_zero h.haveOperators_one
    h.isSquareTerm h.adjoint_apply
  have h7 := eventually_gains_switchedOperator h.haveOperators_zero h.haveOperators_one
    h.isSquareTerm h.adjoint_apply
  rw [← switchedOperator_top_zero] at hb
  rw [← switchedOperator_top_zero (γ := fun a => γ (a + c))] at hb'
  rw [← switchedOperator_zero_bot] at hf
  rw [← switchedOperator_zero_top] at hg
  obtain ⟨δ, ⟨⟨h0, h0'⟩, ⟨σ, hσ⟩, ⟨h6, h7⟩, ⟨h3, h3'⟩, h4, h5⟩, hδ⟩ :=
    (((h0.and h0').and (h1.and ((h6.and h7).and (((h2 hb).and (h2' hb')).and
      ((h2 hf).and (h2 hg)))))).and self_mem_nhdsWithin).exists
  obtain ⟨e, h8⟩ := hσ.exists_isMultiple (s := (false, true)) (t := (false, false))
    (isComplexTerm_sliceTerms h.haveOperators_zero h.haveOperators_one h.isSquareTerm δ ⊤)
    (isComplexTerm_sliceTerms h.haveOperators_zero h.haveOperators_one h.isSquareTerm δ ⊥)
  obtain ⟨sb, hsb⟩ := h3 hδ (σ (true, true) (true, false))
  obtain ⟨sb', hsb'⟩ := h3' hδ (σ (true, true) (true, false))
  obtain ⟨sf, hsf⟩ := h4 hδ (σ (true, false) (false, false))
  obtain ⟨sg, hsg⟩ := h5 hδ (σ (true, true) (false, true))
  have h9 := (h0 hδ hσ (x := (true, false)) (x' := (false, false)) (y := (true, true))
    (y' := (false, true)) rfl rfl rfl rfl h8 hsb hsf hsg s).1 hs
  have hx {a b : EReal} (h : b + c = b) := (sliceTerms_laterTerms (B := B) (a := a) δ c h).symm
  have hw' (j) : w j ∈ slowPaths D.Slice δ := by
    refine h7 ⊤ 0 _ (hw j).1 ?_
    rw [switchedOperator_top_zero, (hw j).2]
    exact zero_mem _
  have h10 : sb' = sb := by
    refine eq_of_isPositiveOn hδ hσ (x := (true, false)) (y := (true, true)) rfl rfl (h6 hδ ⊤ 0).2
      hsb ?_ hm (fun r hr v hv => ?_) (w := fun j => ⟨w j, hw' j⟩) (fun j => ?_) hp hp'
    · rwa [cylinderOperator_laterTerms, zero_add] at hsb'
    · rw [switchedOperator_top_zero]
      exact hψ r hr v (slowPaths_le hδ.le hv)
    · rw [switchedOperator_top_zero]
      exact (hw j).2
  refine (h0' hδ hσ (x := (true, false)) (x' := (false, false)) (y := (true, true))
    (y' := (false, true)) (hx hbot) (hx hbot) (hx htop) (hx htop) (sf := sf) (sg := sg) h8 hsb' ?_
    ?_ s).2 ?_
  · rwa [cylinderOperator_laterTerms, hbot]
  · rwa [cylinderOperator_laterTerms, htop]
  · rw [h10, hm]
    exact h9

end SliceDatum

end FurtherProofs.MonopoleKnot

namespace MonopoleFloer

open FurtherProofs.MonopoleKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

/-- **The sign of a trajectory depends on orientations only**: it stays the same if the trajectory
begins later, and if the border moves through borders and has the same orientation on solutions. -/
theorem isGluingSign_of_isPositiveOn
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ)
    {c c' : BlownUp Y} (hc : IsNondegenerate he u q c) (hc' : IsNondegenerate he u q c')
    (h₀ : TendsToPoint e atBot γ c) (h₁ : TendsToPoint e atTop γ c')
    {β β' f g : Border (ExtendedPath Y) (ExtendedPath Y)} {τ : ℝ} {ς : ℤ}
    (hβ : β.IsFraming (pathOperator he u q γ fun _ => 0) (weightedPaths Y) (weightedPaths Y)
      (evalForms Y))
    (hβ' : β'.IsFraming (pathOperator he u q (fun t => γ (t + τ)) fun _ => 0) (weightedPaths Y)
      (weightedPaths Y) (evalForms Y))
    (hf : f.IsFraming (endOperator he u q c) (weightedPaths Y) (weightedPaths Y) (evalForms Y))
    (hg : g.IsFraming (endOperator he u q c') (weightedPaths Y) (weightedPaths Y) (evalForms Y))
    (hm : β'.m = β.m) (hψ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w ∈ weightedPaths Y, ∀ p : Fin β.m → ℝ,
      pathOperator he u q γ (fun _ => 0) w + ∑ j, p j • ((1 - s) • β.ψ j +
        s • shift τ (β'.ψ (Fin.cast hm.symm j))) = 0 → p = 0)
    {k : ℕ} {w : Fin k → ExtendedPath Y} (hw : ∀ j, w j ∈ weightedPaths Y ∧
      pathOperator he u q γ (fun _ => 0) (w j) = 0)
    (h : IsPositiveOn β w) (h' : IsPositiveOn β' fun j => shift (-τ) (w j))
    (hs : IsGluingSign he u q γ β f g ς) :
    IsGluingSign he u q (fun t => γ (t + τ)) β' f g ς := by
  obtain ⟨_, _, _, _, _, _, hB, hgap⟩ :=
    exists_areSwitchedTerms_gap hu hu0 hq hγ hc hc' h₀ h₁
  obtain rfl : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
  exact SliceDatum.isGluingSign_of_isPositiveOn
    (D := ⟨Y, e, he, u, hu, hu0, q, hq, univ, fun _ _ _ _ => trivial⟩) hB hgap
    hβ hβ' hf hg hm hψ hw h h' hs

end MonopoleFloer
