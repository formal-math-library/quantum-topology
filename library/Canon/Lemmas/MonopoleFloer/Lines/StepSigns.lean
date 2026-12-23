/-
The signs of the entries of short steps.
-/
import Canon.Lemmas.MonopoleFloer.Lines.ComplexOperators
import Canon.Lemmas.MonopoleFloer.Lines.NearDegrees
import Canon.Lemmas.MonopoleFloer.Lines.NearSigns
import Canon.Lemmas.MonopoleFloer.Lines.PathOperators
import Canon.Lemmas.MonopoleFloer.Lines.ShortStepFlows
import Canon.Lemmas.MonopoleFloer.Signs.ChangedCylinder
import Canon.Lemmas.MonopoleFloer.Signs.ComplexSign
import Canon.Lemmas.MonopoleFloer.Signs.GreenLines
import Canon.Lemmas.MonopoleFloer.Windows.StepGauges
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.EntrySigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.NearSigns

/-!
# The signs of the entries of short steps

A short step along a path of data of monopole Floer theory joins data near one time.  Let `x` be a
nondegenerate irreducible monopole at this time.  The monopoles which the step counts between two
monopoles near `x` all have the same sign.  We show that it is the product of the signs of operators
over the cylinders over both ends.  These lead from complex linear limits to the two monopoles, and
they are near one operator over the slice at this time.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.HasNearSign.mono`: larger distances.
* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_eventually_entries_eq`: **the entries.**
-/

open Filter Finsupp Manifold MeasureTheory MonopoleFloer Set UniformSpace
open scoped ContDiff Manifold NNReal Topology
open private term_add_formPath from Canon.Lemmas.MonopoleFloer.Lines.ShortStepFlows

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot SpincBundle.Continuation

/-- Operators near an invertible one are invertible. -/
private theorem exists_isInvertible {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {L : E →L[ℝ] F}
    (h : L.IsInvertible) : ∃ η > 0, ∀ A : E →L[ℝ] F, ‖A - L‖ ≤ η → A.IsInvertible := by
  obtain ⟨e, rfl⟩ := h
  obtain ⟨η, hη, h1⟩ := Metric.nhds_basis_closedBall.mem_iff.1 e.nhds
  exact ⟨η, hη, fun A hA => h1 (mem_closedBall_iff_norm.2 hA)⟩

/-- An operator is invertible if it carries one invertible operator to another one. -/
private theorem isInvertible_of_forall {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (V : F ≃ₗᵢ[ℝ] G) {X Z : E →L[ℝ] F} (hX : X.IsInvertible) (hZ : Z.IsInvertible) {Q : G →L[ℝ] G}
    (hQ : ∀ u, Q (V (X u)) = V (Z u)) : Q.IsInvertible := by
  obtain ⟨X, rfl⟩ := hX
  obtain ⟨Z, rfl⟩ := hZ
  refine ⟨(V.symm.toContinuousLinearEquiv.trans X.symm).trans
    (Z.trans V.toContinuousLinearEquiv), ContinuousLinearMap.ext fun f => ?_⟩
  have h1 := hQ (X.symm (V.symm f))
  simpa using h1.symm

/-- Operators over the cylinder in terms of others. -/
private theorem isInvertible_greenOperator {D : SliceDatum} {β β' : D.ZeroTerm}
    (hβ : (D.line (.const ℝ β)).IsInvertible) (hβ' : (D.line (.const ℝ β')).IsInvertible) :
    (greenOperator (D.green β) (.const ℝ (β' - β))).IsInvertible :=
  isInvertible_of_forall D.paths hβ hβ' (SliceDatum.greenOperator_green hβ (.const ℝ β'))

/-- The multiple `c` of a sign which is one. -/
private theorem eq_of_isMultiple {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {c : ℤ} {𝒟 : Set (E →L[ℝ] F)}
    {σ τ : BorderFunction E F} (h : IsMultiple c 𝒟 σ τ) {K : E ≃L[ℝ] F}
    (hK : K.toContinuousLinearMap ∈ 𝒟) (hσ : σ (withoutBorder K.toContinuousLinearMap) = 1) :
    τ (withoutBorder K.toContinuousLinearMap) = c :=
  (h (withoutBorder K.toContinuousLinearMap) hK (isInvertible_withoutBorder ⟨K, rfl⟩)).trans
    ((congrArg (c * ·) hσ).trans (mul_one c))

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}

theorem HasNearSign.mono {t : ℝ} {y : (P.datum t).ZeroTerm} {p q : ℕ}
    {S : SquarePaths (Completion (SmoothSection (P.datum t).pairs)) × (Fin p → ℝ) →L[ℝ]
      SquarePaths (Completion (SmoothSection (P.datum t).pairs)) × (Fin q → ℝ)} {δ δ' : ℝ}
    (hδ : δ ≤ δ') {s : ℝ} {c : (P.datum s).Change} {hr : c.datum.IsRegular} {d}
    {A : c.datum.Monopole} {e : ℤ} (h : HasNearSign y S δ hr d A e) :
    HasNearSign y S δ' hr d A e := by
  obtain ⟨b, hb, T, h1, h2, h3, h4, h5⟩ := h
  exact ⟨b, hb, T, h1.trans hδ, h2, h3, h4.trans hδ, h5⟩

/-- Signs of operators over a short slow line near the constant operator of a monopole. -/
private theorem exists_sign_eq {t : ℝ} {β : (P.datum t).ZeroTerm}
    (hβ : ((P.datum t).line (.const ℝ β)).IsInvertible) (y : (P.datum t).ComplexTerm) {p q : ℕ}
    {S : SquarePaths (Completion (SmoothSection (P.datum t).pairs)) × (Fin p → ℝ) →L[ℝ]
      SquarePaths (Completion (SmoothSection (P.datum t).pairs)) × (Fin q → ℝ)}
    (hS : corner S ∈ greenHull (-1) ((P.datum t).green β) (y.1 - β) 0) (iS : S.IsInvertible)
    (B : ℝ) : ∃ η > (0 : ℝ), ∀ {s s'} {L : TimeLine s s'}, L.bound = B →
      ∀ {c : (P.datum s).Change} {c' : (P.datum s').Change} {hr : c.datum.IsRegular} {d}
        {hr' : c'.datum.IsRegular} {d'} {δ : ℝ≥0}
        (h : (P.datum t).spinc.pairs.IsNear (P.line L).pairs δ), δ ≤ η →
        let W : (P.line L).Continuation (hr.counted d) (hr'.counted d') :=
          ((P.toLine L).change c c').ends
        ∀ {ρ o} (σ : W.NormalSigns (fun _ => 0) parity (endSigns (hr.counted d) (hr'.counted d'))
          ρ o) {ε : ℤˣ}, (∀ (x : ∀ k, (slices (hr.counted d) (hr'.counted d') k).ComplexTerm) G A,
            (P.line L).IsPairI G A → IsMultiple ε (W.operators (fun k => .inr (x k)) G)
              (complexSigns A (pairI.compLpL 2 (P.lineFrame L).volume))
                (σ.sign (fun k => .inr (x k)) G)) →
        ∀ {A : c.datum.Monopole} {A' : c'.datum.Monopole} {e e' : ℤ},
          HasNearSign y.1 S η hr d A e → HasNearSign y.1 S η hr' d' A' e' →
          ∀ K ∈ W.operators (labels (.inl A) (.inl A')) 1,
            ‖(h.lpEquiv PairSpace).symm.toContinuousLinearMap ∘L K ∘L
              h.jetEquiv.toContinuousLinearMap - (P.datum t).line (.const ℝ β)‖ ≤ η →
            σ.sign (labels (.inl A) (.inl A')) 1 (withoutBorder K) = ε * (e * e') := by
  have h0 := (SliceDatum.isGreen_green hβ).exists_isSignBound
    (isInvertible_greenOperator hβ y.2.2) hS iS (-(3 + (B + 20)) / 2) (-(3 + (B + 20)) / 2)
  obtain ⟨ε₀, hε₀, h0⟩ := h0
  have h1 := exists_norm_linePaths_sub_le (P := P) hβ y.1 hε₀
  obtain ⟨η₁, hη₁, h1⟩ := h1
  have h2 := exists_isInvertible hβ
  obtain ⟨η₂, hη₂, h2⟩ := h2
  have h3 := exists_isInvertible y.2.2
  obtain ⟨η₃, hη₃, h3⟩ := h3
  have h4 := P.exists_mem_operators_complexSigns t y (lt_min hη₁ hη₃)
  obtain ⟨η₄, hη₄, h4⟩ := h4
  refine ⟨min (min ε₀ η₁) (min η₂ η₄), by positivity, ?_⟩
  intro s s' L hL c c' hr d hr' d' δ h hδ W ρ o σ ε hσ A A' e e' hA hA' K hK hKn
  simp only [le_min_iff] at hδ hKn
  have iK : K.IsInvertible := by
    have h5 := h2 _ hKn.2.1
    exact ContinuousLinearMap.isInvertible_comp_equiv.1
      (ContinuousLinearMap.isInvertible_equiv_comp.1 h5)
  obtain ⟨K, rfl⟩ := iK
  obtain ⟨b, hb0, T, hb, hT, iT, hTS, hTe⟩ := hA
  obtain ⟨b', hb0', T', hb', hT', iT', hTS', hTe'⟩ := hA'
  simp only [le_min_iff] at hb hb' hTS hTS'
  let B' : ∀ k, (slices (hr.counted d) (hr'.counted d') k).ComplexTerm
    | .inl _ => b
    | .inr _ => b'
  have h5 := h4 (c := c) (c' := c') h hδ.2.2 B' (by
    rintro (_ | _)
    exacts [hb.2.2, hb'.2.2])
  obtain ⟨K', hK', hK'n, hK'1⟩ := h5
  have iK' : K'.IsInvertible := by
    have h6 := h3 _ (hK'n.trans (min_le_right _ _))
    exact ContinuousLinearMap.isInvertible_comp_equiv.1
      (ContinuousLinearMap.isInvertible_equiv_comp.1 h6)
  obtain ⟨K', rfl⟩ := iK'
  have h6 := h1 h K K' hKn.1.2 (hK'n.trans (min_le_left _ _))
  have hI : ∀ u, (P.line L).pairs.IsSmooth u → (P.line L).pairs.IsSmooth fun x => pairI (u x) :=
    fun _ hu => SpincBundle.isSmooth_pairs_stretch.2
      (SliceDatum.isSmooth_pairI (SpincBundle.isSmooth_pairs_stretch.1 hu))
  obtain ⟨A₀, hA₀⟩ := W.exists_isPairI hI 1
  have h7 : σ.sign (fun k => .inr (B' k)) 1 (withoutBorder K'.toContinuousLinearMap) = ε :=
    eq_of_isMultiple (hσ B' 1 A₀ hA₀) hK' (hK'1 A₀ hA₀)
  let X := labels (N := hr.counted d) (N' := hr'.counted d') (.inl A) (.inl A')
  have h₀ : ∀ k, ((slices (hr.counted d) (hr'.counted d') k).line
      (.const ℝ (X k).term)).IsInvertible := by
    rintro (_ | _)
    exacts [hb0, hb0']
  have h9 := sign_eq_mul σ (x := X) (y := fun k => .inr (B' k)) (G := 1) hK hK' h₀
    (b := linePaths h) (A := endChange c c' t) (a := fun _ => -(3 + (B + 20)) / 2)
    (isCarried_linePaths W (R := B + 20)
      (fun p _ => Prod.ext (show p.1 + -1 * 20 + -1 * L.bound = _ by rw [hL]; ring) rfl)
      (fun p _ => Prod.ext (show p.1 + 1 * 20 + 1 * L.bound = _ by rw [hL]; ring) rfl) h) hε₀.le h0
    h6 (L' := fun k => k.casesOn (fun _ => T) fun _ => T') ?_ ?_ ?_
  · rw [← hTe, ← hTe', ← h7]
    exact h9
  · rintro (_ | _)
    exacts [hT, hT']
  · rintro (_ | _)
    exacts [iT, iT']
  · rintro (_ | _)
    exacts [hTS.1.1, hTS'.1.1]

section Steps

variable [MeasurableSpace Y] [BorelSpace Y]

/-- The linearised equation of a short step at a pair near `x` is near the constant one. -/
private theorem exists_norm_operator_sub_le (t : ℝ) {x : MonopoleFloer.Field Y}
    (hx : (P.datum t).IsNondegenerate x) {η : ℝ} (hη : 0 < η) :
    ∃ ρ > (0 : ℝ), ∀ {s s'} {q q'}, (P.datum s).TendsToForm q (P.form s) →
      (P.datum s').TendsToForm q' (P.form s') → ∀ᶠ n in atTop,
      ∀ {c : (P.datum s).Change} {c' : (P.datum s').Change}, c.perturbation = q n →
        c'.perturbation = q' n →
        ∀ {Q : (P.line (.step s s')).Family Unit}, Q.metric () = 1 →
        ∀ {b}, (∀ v, Q.term () v = ((P.comp (TimeLine.step s s').contDiff).datum 0).pathEquiv
              (0, fun r => P.stepPerturbation s s' (q n) (q' n) b r
                ((P.comp (TimeLine.step s s').contDiff).slice v r))) →
        ∀ {δ : ℝ≥0} (h : (P.datum t).spinc.pairs.IsNear (P.line (.step s s')).pairs δ), δ ≤ ρ →
        ∀ {u z}, (P.line (.step s s')).theory.IsField u →
          (∀ p, ‖u p - (P.datum 0).pathEquiv (0, fun _ => x) p‖ ≤ ρ) → IsSmoothFamily z →
          (P.line (.step s s')).theory.IsGaugeEquivalent u ((P.datum 0).pathEquiv (0, z)) →
          (∀ τ, ∃ g ∈ gaugeGroup Y, fieldNorm (P.frame t) 7
            (gaugeField (P.isLocalFrameOn t) (P.datum t).field g
              (P.transfer ((TimeLine.step s s').toFun τ) t (z τ)) - x) ≤ 1) →
          ‖(h.lpEquiv PairSpace).symm.toContinuousLinearMap ∘L
            (Q.problem fun _ _ => ()).fieldOperator ((), u) ∘L h.jetEquiv.toContinuousLinearMap -
              (P.datum t).line (.const ℝ ((P.datum t).limitTerm hx.1.smooth))‖ ≤ η := by
  obtain rfl := BorelSpace.measurable_eq (α := Y)
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨ρ, hρ, h1⟩ := P.exists_norm_fieldOperator_sub_le t hx hη
  refine ⟨ρ, hρ, fun {s s' q q'} hq hq' => ?_⟩
  filter_upwards [h1 hq hq' (fieldNorm (P.frame t) 7 x + 1)] with n h1 c c' hc hc' Q hQ b hQb δ h hδ
    u z hu hux hz huz hzx
  let L := TimeLine.step s s'
  have hF : Q.equation () =
      (((P.toLine L).change c c').equation 1).add (fun _ => formPath P L b) :=
    (Equation.mk.injEq ..).mpr
      ⟨hQ, funext fun v => (hQb v).trans (term_add_formPath hc hc' b v).symm⟩
  refine h1 L c c' hc hc' hF h hδ hu (fun p => ?_) huz fun τ _ => ?_
  · have h2 := hux p
    rwa [P.pathEquiv_datum (Q := P) rfl t 0]
  · have h2 : (P.comp L.contDiff).slice ((P.datum 0).pathEquiv (0, z)) τ = z τ := by
      refine congrFun (congrArg Prod.snd (Equiv.symm_apply_eq _ |>.2 ?_ :
        ((P.comp L.contDiff).datum 0).pathEquiv.symm _ = (0, z))) τ
      exact congrArg (fun e => e (0, z)) ((P.comp L.contDiff).pathEquiv_datum (Q := P) rfl 0 0)
    obtain ⟨g, hg, h3⟩ := hzx τ
    refine ⟨g, hg, ?_⟩
    rw [h2]
    have h4 : IsSmoothField (gaugeField (P.isLocalFrameOn t) (P.datum t).field g
        (P.transfer (L.toFun τ) t (z τ))) :=
      isSmoothField_gaugeField (SeibergWitten.contMDiff_direction (P.isLocalFrameOn t)
        (P.datum t).field (P.datum t).contMDiff_field (P.datum t).field_ne_zero) hg
        (isSmoothField_transfer (P := P) (isSmoothField_slice hz τ))
    have h5 := fieldNorm_add_le (P.isLocalFrameOn t) 7 (isSmoothField_sub h4 hx.1.smooth)
      hx.1.smooth
    rw [sub_add_cancel] at h5
    exact h5.trans (by linarith)

variable (P) in
/-- **The entries of a short step.**  Let `x` be a nondegenerate irreducible monopole at the time
`t`, and let `S` be an invertible operator which leads from the complex linear limit `y` to `x`.
All monopoles on a short step near `t` which lead from `A` to `A'` near `x` have the same sign.
It is the product of the signs of operators near `S` over both ends, and of the sign `η` of the
step. -/
theorem exists_forall_eventually_entries_eq (t : ℝ) {x : MonopoleFloer.Field Y}
    (hx : (P.datum t).IsNondegenerate x) (hx0 : x.2 ≠ 0) (y : (P.datum t).ComplexTerm) {k l : ℕ}
    {S : SquarePaths (Completion (SmoothSection (P.datum t).pairs)) × (Fin k → ℝ) →L[ℝ]
      SquarePaths (Completion (SmoothSection (P.datum t).pairs)) × (Fin l → ℝ)}
    (hS : corner S ∈ greenHull (-1) ((P.datum t).green ((P.datum t).limitTerm hx.1.smooth))
      (y.1 - (P.datum t).limitTerm hx.1.smooth) 0) (iS : S.IsInvertible) :
    ∃ δ > 0, ∀ {s s'}, |s - t| ≤ δ → |s' - t| ≤ δ → ∀ {q q'},
      (P.datum s).TendsToForm q (P.form s) → (P.datum s').TendsToForm q' (P.form s') →
      ∀ᶠ n in atTop, ∃ ρ > 0, ∀ {c : (P.datum s).Change} {c' : (P.datum s').Change},
        c.perturbation = q n → c'.perturbation = q' n →
        ∀ {hr : c.datum.IsRegular} {d} {hr' : c'.datum.IsRegular} {d'},
        let W : (P.line (.step s s')).Continuation (hr.counted d) (hr'.counted d') :=
          ((P.toLine (.step s s')).change c c').ends
        ∀ {η : ℤˣ}, W.IsComplexSign η → ∀ {Q : (P.line (.step s s')).Family Unit}
          (hQ : Q.IsCylindrical W), Q.metric () = 1 → ∀ {b}, IsSmallForm (P.frame t) ρ ![-1, 0] b →
          (∀ v, Q.term () v = ((P.comp (TimeLine.step s s').contDiff).datum 0).pathEquiv
              (0, fun r => P.stepPerturbation s s' (q n) (q' n) b r
                ((P.comp (TimeLine.step s s').contDiff).slice v r))) →
          ∀ {A : c.datum.Monopole} {A' : c'.datum.Monopole} {e e' : ℤ},
            fieldNorm (P.frame t) 7 (P.transfer s t A.1 - x) ≤ δ →
            fieldNorm (P.frame t) 7 (P.transfer s' t A'.1 - x) ≤ δ →
            HasNearSign y.1 S δ hr d A e → HasNearSign y.1 S δ hr' d' A' e' →
            ∃ m : ℕ, W.entries hQ univ A.toClass A'.toClass = m * (η * (e * e')) := by
  have h1 := exists_sign_eq (SliceDatum.IsNondegenerate.isInvertible_line hx) y hS iS 1
  obtain ⟨η₁, hη₁, h1⟩ := h1
  have h2 := exists_norm_operator_sub_le t hx hη₁
  obtain ⟨η₂, hη₂, h2⟩ := h2
  have h3 := P.exists_forall_eventually_turn_mem_near t hx hx0 (lt_min hη₂ one_pos)
  obtain ⟨δ₁, hδ₁, h3⟩ := h3
  have h4 := P.exists_isNear t (δ := ⟨min η₁ η₂, by positivity⟩) (lt_min hη₁ hη₂)
  obtain ⟨δ₂, hδ₂, h4⟩ := h4
  refine ⟨min (min η₁ δ₁) (δ₂ / 4), by positivity, ?_⟩
  intro s s' hs hs' q q' hq hq'
  simp only [le_min_iff] at hs hs'
  filter_upwards [h2 hq hq', h3 hs.1.2 hs'.1.2 hq hq'] with n h2 h3
  obtain ⟨ρ, hρ, h3⟩ := h3
  refine ⟨ρ, hρ, ?_⟩
  intro c c' hc hc' hr d hr' d' W η hW Q hQ hQ1 b hb hQb A A' e e' hA hA' he he'
  simp only [le_min_iff] at hA hA'
  obtain ⟨_, _, σ, hσ, hη⟩ := hW
  have hL := TimeLine.isSlow_step (t := t) (ρ := δ₂) hs.2 hs'.2
  have h := h4 (TimeLine.step s s').contDiff hL.norm_sub_le hL.norm_deriv_le
  refine exists_entries_eq_mul hσ hQ (B := monopoles A A') fun v hv hvB hvr => ?_
  have e1 : (fun k => (monopoles (N := hr.counted d) (N' := hr'.counted d') A A' k).toClass) =
      limits (N := hr.counted d) (N' := hr'.counted d') A.toClass A'.toClass :=
    funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  have e2 : (fun k => .inl (monopoles A A' k) :
      ∀ k, (slices (hr.counted d) (hr'.counted d') k).Label) = labels (.inl A) (.inl A') :=
    funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  have e3 : hQ.metricAt () = 1 := (MetricFrame.Metric.mk.injEq ..).mpr hQ1
  have h5 := h3 hc hc' hQ hQ1 hb (fun v _ => hQb v) hA.1.2 hA'.1.2 (e1 ▸ hvB) hv hvr.hasDimension
  obtain ⟨g, hg, hgx, z, hz, hgz, hzx⟩ := h5
  refine ⟨g, hg, ?_⟩
  have hu := SpincBundle.Ends.isSolution_turn hv g
  have h6 := h2 hc hc' hQ1 hQb h (min_le_right _ _) hu.1 (fun p => (hgx p).trans (min_le_left _ _))
    hz hgz fun τ => (hzx τ).imp fun _ h => ⟨h.1, h.2.trans (min_le_right _ _)⟩
  have h8 := W.fieldOperator_mem_operators isRegular_slices hQ (monopoles A A') ⟨hu, hg⟩
  rw [e2, e3] at h8
  have h7 := h1 rfl h (min_le_left _ _) σ hη (A := A) (A' := A') (e := e) (e' := e')
    (he.mono ((min_le_left _ _).trans (min_le_left _ _)))
    (he'.mono ((min_le_left _ _).trans (min_le_left _ _))) _ h8 h6
  rw [e2, e3]
  exact h7

end Steps

end DataPath

end FurtherProofs.MonopoleKnot
