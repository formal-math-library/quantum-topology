/-
The order of two lifts of a generator does not matter for their common sign.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangedStops
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineExchange
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FiniteLabels
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleSizes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelFields
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelPartners
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OppositeMonopole
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PartnerStrips
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.ReferenceCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StopSigns

/-!
# The order of two lifts

Two lifts of one generator have static ends in a plug, and these have a common sign. It does not
matter which of the lifts stands first.

## Main result

* `SeibergWitten.HeegaardPlug.holdsForStars_symm`: **the order of two lifts** does not matter.
-/

open Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory MonopoleFloer Set
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  (hE : IsGenericDiagram E) (hD : IsPlugDiagram E.upper E.lower c T)
  (hz : c.symm 0 = E.basepoint) {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody) (ht : (F 0).HasTime)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
  {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀) (Ω : StripSigns E or P ν δ₀)

omit [ConnectedSpace Y] in
/-- Two static ends of one generator, with the same number of turns, have an invertible operator on
the strip. -/
private theorem holdsWithScale_exists_isInvertible [MeasurableSpace Y] [BorelSpace Y]
    (hA : IsAligning F w A P ν ε δ δ₀) (Ω : StripSigns E or P ν δ₀) (n₀ : ℕ) :
    HoldsWithScale F w A P ν ε δ fun {_ _ _ _ _} s _ N => ∀ {m Z}, N.IsStripSize s Z →
      ∀ l l' : N.StripLabel Ω s n₀ m, l.turns = l'.turns →
        ∃ S ∈ greenHull 1 Z.green (l.term Z) (l'.term Z), S.IsInvertible := by
  obtain ⟨B, hB⟩ := exists_holdsWithScale_isWideEnd hA Ω n₀
  let Φ (n : ℕ) (K L : ℝ) : Prop := ∀ {r α β c : ℝ} (hc : 0 < c) {l : E.Generator × ℤ}
    {b b' : IntervalFunctions (E.genus + 1 - 1) α β →L[ℝ] IntervalFunctions (E.genus + 1 - 1) α β},
    0 < r → α ∈ Icc (-L) 0 → β ∈ Icc 1 (1 + L) → Ω.IsWideEnd (ε n * δ n) n₀ K 1 r L (B n) l b →
      Ω.IsWideEnd (ε n * δ n) n₀ K 1 r L (B n) l b' →
        ∃ S ∈ greenHull 1 (dilatedOperator hc (timeGreen (intervalInverse α β))) b b',
          S.IsInvertible
  refine (hB (Φ := Φ) ?_).mono ?_
  · filter_upwards [(hA.tendsto.mul hA.tendsto_right).eventually_le_const
      (by norm_num : (0 : ℝ) * 0 < 1 / 2)] with n hn K hK
    obtain ⟨L, hL, h⟩ := Ω.exists_mem_greenHull ⟨mul_pos (hA.pos_left n) (hA.pos_right n), hn⟩ n₀
      hK one_pos (B n)
    exact ⟨L, hL, fun hc => fun hr hα hβ => h hc hr le_rfl hα hβ⟩
  · intro n d H μ _ s _ N h m Z hZ l l' hl
    obtain ⟨L, h1, hα, hβ, h2⟩ := h (m := m) hZ
    exact h1 Z.c_pos Z.r_pos hα hβ (h2 l) (hl ▸ h2 l')

variable {s : Manifold.VectorFieldClass (𝓡 3) Y} {a : ℝ}
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
include hE hD hz hF hcl ht hv hwind hm hm1 hw hA

/-- The static ends of two lifts without turns are not degenerate, and they are partners. -/
private theorem holdsForStars_arePartnerPaths (n₀ : ℕ) :
    HoldsForStars F w A P ν ε δ a x' m Empty.elim fun {_ _ _ _ _} σ η N Q r _ _ _ _ =>
      letI : MeasurableSpace Y := borel Y
      haveI : BorelSpace Y := ⟨rfl⟩
      (Q.opposite.frame r = fun k y => -N.frame k y) ∧ ∃ Z, N.IsStripSize σ Z ∧
        ∃ S : Set (N.StripLabel Ω σ n₀ Q.direction), (∀ (x : E.spinGenerators s) u,
          IsEndLabel P n₀ x.1 u → (u.2 : ℝ) < T → ∃ l ∈ S, l.1 = (N.liftEnd η x.1 u, 0)) ∧
        (∀ l ∈ S, ∃ h, ((Q.opposite.datum r).perturb (q := fun _ => (r • l.curve.form, 0))
          h).IsNondegenerate (reverseField (fun _ => l.curve.monopole r) 0)) ∧
        ∀ l ∈ S, ∀ l' ∈ S, ∃ t t' a a',
          l.IsPath Q.opposite r Z r (Q.opposite.datum r).massTerm t a ∧
            l'.IsPath Q.opposite r Z r (Q.opposite.datum r).massTerm t' a' ∧
            ∀ J C, N.IsExchange σ Z N.toExactField N.toExactField 1 (Q.opposite.datum r).massTerm
              (Q.opposite.datum r).massTerm J C →
                ArePartnerPaths ((Q.opposite.datum r).besideStrip Z (Q.opposite.datum r).massTerm)
                  ((Q.opposite.datum r).besideStrip Z (Q.opposite.datum r).massTerm) J C
                    (a.path (Z.M / Z.r)) (a'.path (Z.M / Z.r)) := by
  borelize Y
  refine ⟨1, one_pos, fun ε₁ _ _ K _ _ _ _ => ?_⟩
  have h0 := exists_holds_isEndCurve_endCurve hE hD hz hF hcl ht hv hwind hm hm1 hw hA Ω n₀
  obtain ⟨k₀, hk₀, h1⟩ := h0
  have h2 := hA.holds_exists_isStripSize hw (fun B => exists_hasPartnerPaths.{0} B
    (VortexLine.exists_isProfile (κ := 1 / 2) (by norm_num)).choose_spec) k₀ hk₀
  have h3 := holdsWithScale_exists_areStripSigns hA Ω n₀
  have h4 := holdsWithScale_exists_isEdgeCutoff hA hw
  have h5 := (hA.holds_isStill_stillField hD hw n₀).holdsWithScale
  have h6 := hA.holdsWithScale_isRaised hF hwind
  have h7 : HoldsWithScale F w A P ν ε δ fun {_ _ _ _ B} _ _ _ => 1 / 10 < B :=
    .of_isFlat ⟨0, 0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ _ _ => .of_forall fun _ =>
      .of_forall fun _ => .of_forall fun _ _ _ _ => (eventually_gt_atTop _).mono fun _ hB =>
        .of_forall fun _ => .of_forall fun _ _ _ => hB⟩
  refine (((h1.and h2).and (h3.and h4)).and (h5.and (h6.and h7))).mono ?_
  intro n d H μ B σ η N h G G₀ Q hG hQ _ hs _ _
  obtain ⟨⟨⟨⟨hk, h1⟩, h2⟩, h3, h4⟩, h5, ⟨hr, hH, -, hμ, hA'⟩, hB⟩ := h
  obtain ⟨Z, hZ, hN, hkZ, hP⟩ := h2
  have h0 (r) : Q.opposite.frame r = fun k y => -N.frame k y :=
    congrArg (fun e => fun k y => -e k y) ((hG.isFieldPath.frame_eq r).trans hG.frame_eq)
  let S : Set (N.StripLabel Ω σ n₀ Q.direction) := {l | ∃ (x : E.spinGenerators s) (u : _),
    IsEndLabel P n₀ x.1 u ∧ (u.2 : ℝ) < T ∧ l.1 = (N.liftEnd η x.1 u, 0)}
  have hS : S.Finite := by
    refine (((finite_setOf_isEndLabel hA hw n₀).image fun l =>
      (N.liftEnd η l.1 l.2, (0 : ℤ))).preimage Subtype.val_injective.injOn).subset ?_
    rintro l ⟨x, u, hu, -, hl⟩
    exact ⟨(x.1, u), hu, hl.symm⟩
  have h6 (x : E.spinGenerators s) (u) (hu : IsEndLabel P n₀ x.1 u) (hT : (u.2 : ℝ) < T) :=
    h1 G₀ Q s hG.frame_eq hG.form_eq hG.isFieldPath hG.isFitting hQ hs x.1 x.2 u hu hT
  have hl (l) (hl : l ∈ S) : N.IsEndCurve Ω σ (k₀ n σ) Q.direction l.1.1 l.curve ∧ l.1.2 = 0 ∧
      l.1.1.1.frame = N.frame := by
    obtain ⟨x, u, hu, hT, hl⟩ := hl
    rw [AlignedField.StripLabel.curve, hl]
    exact ⟨h6 x u hu hT, rfl, (h5 x.1 u hu).frame_eq⟩
  have h7 : ∀ᶠ r in atTop, ∀ l ∈ S, ∃ h, ((Q.opposite.datum r).perturb
      (q := fun _ => (r • l.curve.form, 0)) h).IsNondegenerate
        (reverseField (fun _ => l.curve.monopole r) 0) := by
    refine (eventually_all_finite hS).2 fun l h => ?_
    obtain ⟨h7, -, h8⟩ := hl l h
    filter_upwards [h7.isStationary, h7.isNondegenerate] with r h9 h10
    rw [h7.form_eq]
    exact (ExactField.exists_isNondegenerate_iff ((h0 r).trans (h8 ▸ rfl))).2 ⟨h9, h10⟩
  have h8 : ∀ᶠ r in atTop, ∀ l ∈ S, ∀ l' ∈ S, _ := (eventually_all_finite hS).2 fun l h =>
    (eventually_all_finite hS).2 fun l' h' =>
      AlignedField.StripLabel.eventually_exists_arePartnerPaths hP hN hr hA' hkZ (h3 hZ) hB hH hμ.2
        (h4 hZ) (hQ ▸ hm1) (hl l h).1 (hl l' h').1 (hl l h).2.1 (hl l' h').2.1 (hl l h).2.2
          (hl l' h').2.2 (m₀ := 1) (fun i j hij => by rw [not_imp_comm.1 Matrix.one_apply_ne hij])
            fun i j hij p _ => by rw [not_imp_comm.1 Matrix.one_apply_ne hij]
  filter_upwards [h7, h8] with r h7 h8 _ _
  refine ⟨h0 r, Z, hZ, S, fun x u hu hT => ?_, h7, fun l h l' h' => ?_⟩
  · exact ⟨⟨(N.liftEnd η x.1 u, 0), by simp, k₀ n σ, hk, _, h6 x u hu hT⟩, ⟨x, u, hu, hT, rfl⟩, rfl⟩
  · have h9 := h8 l h l' h' (Q := Q.opposite) rfl (h0 r)
    obtain ⟨t, t', a, a', ha, ha', hp⟩ := h9
    exact ⟨t, t', a, a', ha, ha', fun J C => hp 1 J C fun _ _ => id⟩

/-- **The order of two lifts** of one generator does not matter for their sign. -/
theorem holdsForStars_symm (n₀ : ℕ) :
    HoldsForStars F w A P ν ε δ a x' m Empty.elim fun {_ _ _ _ _} σ η N Q r _ _ _ _ =>
      letI : MeasurableSpace Y := borel Y
      haveI : BorelSpace Y := ⟨rfl⟩
      ∀ {ρ σ₀ e}, N.ArePairSigns Ω n₀ σ η Q r ρ σ₀ e → ∀ (x : E.spinGenerators s) u v,
        IsEndLabel P n₀ x.1 u → IsEndLabel P n₀ x.1 v → (u.2 : ℝ) < T → (v.2 : ℝ) < T →
          e u v = e v u := by
  borelize Y
  have h1 := (holdsWithScale_exists_isInvertible hA Ω n₀).holdsForStars (a := a) (x' := x') (m := m)
    (b := Empty.elim)
  have h2 := (hA.holds_exists_isExchange hw).holdsForStars (a := a) (x' := x') (m := m)
    (b := Empty.elim)
  have h3 := (holdsWithScale_exists_isEdgeCutoff hA hw).holdsForStars (a := a) (x' := x') (m := m)
    (b := Empty.elim)
  have h4 := holdsForStars_arePartnerPaths (a := a) (x' := x') hE hD hz hF hcl ht hv hwind hm hm1 hw
    hA Ω n₀
  refine ((h1.and h2).and (h3.and h4)).mono ?_
  intro n _ _ _ _ σ η N Q r _ _ _ _ h ρ σ₀ e he x u v hu hv huT hvT
  obtain ⟨⟨h1, h2⟩, h3, h0, Z, hZ, S, h4, h5, h6⟩ := h
  obtain ⟨l, hl, hlu⟩ := h4 x u hu huT
  obtain ⟨l', hl', hlv⟩ := h4 x v hv hvT
  obtain ⟨J, C, hJ⟩ := h2 hZ (G := N.toExactField) rfl h0
  have h7 := h6 l hl l hl
  have h8 := h6 l hl l' hl'
  obtain ⟨t, t₁, a, a₁, ha, ha₁, hp⟩ := h7
  obtain ⟨t₂, t', a₂, a', ha₂, ha', hq⟩ := h8
  have hD := Q.opposite.isInvertible_massTerm r
  obtain ⟨rfl, rfl⟩ := AlignedField.StripLabel.IsPath.eq (b := Z.toStripBounds)
    (b' := Z.toStripBounds) ha ha₁ hZ (h3 hZ) hD
  obtain ⟨rfl, rfl⟩ := AlignedField.StripLabel.IsPath.eq (b := Z.toStripBounds)
    (b' := Z.toStripBounds) ha ha₂ hZ (h3 hZ) hD
  have h9 : l'.turns = l.turns := by
    rw [AlignedField.StripLabel.turns, AlignedField.StripLabel.turns, hlu, hlv]
    rfl
  obtain ⟨T, hT, iT⟩ := h1 hZ l' l h9
  refine he.symm hu hv fun S hS => ?_
  have h10 := hS.symm Matrix.isSymm_one hZ rfl h0 hJ (congrArg Prod.snd hlu) (congrArg Prod.snd hlv)
    ha ha' (hp J C hJ) (hq J C hJ) (h5 l hl) (h5 l' hl') hT iT
  rwa [hlu, hlv] at h10

end SeibergWitten.HeegaardPlug
