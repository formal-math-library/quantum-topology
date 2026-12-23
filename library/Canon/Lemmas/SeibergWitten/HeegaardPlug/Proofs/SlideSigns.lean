/-
The official signs of small slides beside a copy of a plug that rests.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangedFrames
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.SlideRestCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StopLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SwappedHandles
import Canon.Lemmas.SeibergWitten.VortexSurface.EqualData
import Canon.Lemmas.SeibergWitten.VortexSurface.PlainStripSigns

/-!
# The signs of small slides

A static end of a plug slides in a neck, while another copy of the plug is at rest. The line along a
small part of the slide has no clocks, and the equation on the strip of its curve has the sign one.
So the line has the signs of its ends beside the copy at rest.

## Main definition

* `SeibergWitten.HeegaardPlug.endPairSign`: the sign of two ends, if one of both copies is named.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holds_hasClockSign_slide`: **the signs of small slides.**
-/

open Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory Metric MonopoleFloer Set Topology
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : AnalyticDiagram o} {or : E.Orientations} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {w : ℝ} {A : ℕ → Set Y}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}

/-- **The sign of the ends `l` and `l'`**, if `l` is an end of the copy `i`. -/
def endPairSign (S : StopEnd E × ℤ → StopEnd E → ℤˣ) (i : Fin 2) (l : StopEnd E × ℤ)
    (l' : StopEnd E) : ℤˣ :=
  ![S l l', S (l', 0) l.1] i

/-- **A line without columns and clocks** has the official signs of its ends. -/
private theorem holdsWithScale_hasClockSign_rest (hA : IsAligning F w A P ν ε δ δ₀)
    (hF : IsThinning F)
    (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2) (hw : 0 < w)
    (Ω : StripSigns E or P ν δ₀) {m : Y → Fin 3 → ℝ} (hm1 : ∀ y, m y ⬝ᵥ m y = 1) (n₀ : ℕ)
    (b : ℕ → ∀ {d : ℝ}, FineScale w d → StripBounds)
    (hb : ∀ (n : ℕ) {d : ℝ} (sc : FineScale w d) (K : ℝ), b n { sc with bound := K } = b n sc) :
    HoldsWithScale F w A P ν ε δ fun {n _ H _ B} sc _ N => ∀ {Z}, N.IsStripSize sc Z →
      Z.toStripBounds = b n sc → ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
        {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
        {u : (y : Y) → TangentSpace (𝓡 3) y} {C₀ : Matrix _ _ ℝ}
        {z : ℝ → ℝ → MonopoleFloer.Field Y} {l l' l₀ : N.StripLabel Ω sc n₀ m}
        {X : WideCurve Y (E.genus + 1 - 1)},
        N.IsRestCurve Ω sc Z he u C₀ z l l' l₀ X → (∀ y, u y = l.1.1.1.vector (m y) y) →
        C₀ ∈ Matrix.orthogonalGroup _ ℝ → (∀ i j, C₀ i j ≠ 0 → i.isLeft = j.isLeft ∧
          IsFrameIdentification e l₀.1.1.1.frame (N.exchange i j (H.radius 0)) ∧
            ∀ p ∈ ball 0 B, m (N.handle j p) = m (N.handle i p)) →
      ∀ᶠ r in atTop, ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q₁ Q₂ : DataPath Y V}
          {a : V}, Q₁.direction = m → Q₂.direction = m → (Q₁.frame a = fun k y => -e k y) →
          (Q₂.frame a = fun k y => -l₀.1.1.1.frame k y) →
        let D := Q₁.datum a
        ∀ {ρ ρ'} {ς : ℤˣ}, D.IsLimitLine ρ →
          ((∃ S, N.AreStopSigns Ω n₀ sc r Q₁ Q₂ a ρ ρ' C₀ S ∧ ς = S l.1 l₀.1.1 * S l'.1 l₀.1.1) ∨
            (l.1.2 = 0 ∧ l'.1.2 = 0) ∧ ∃ S, N.AreStopSigns Ω n₀ sc r Q₂ Q₁ a ρ' ρ C₀ᵀ S ∧
              ς = S (l₀.1.1, 0) l.1.1 * S (l₀.1.1, 0) l'.1.1) →
        ∀ {W : ℝ → Y → Fin 3 → ℝ} {T' : ℝ} {x : Fin 0 → ℝ → ℝ} {y : Fin 0 → Y → Fin 3 → ℝ}
          {left right : MonopoleFloer.Field Y} {γ : Y → ℂ}, γ ∈ gaugeGroup Y →
          let path t := gaugeField D.isLocalFrameOn D.field γ (reverseField (z r) t)
        D.IsRigidLine W T' x y left right path →
        ∀ {s₀ t₀ : D.Limit}, D.IsLimitAt (W (-T')) left s₀ → D.IsLimitAt (W T') right t₀ →
          D.HasClockSign ρ x y s₀ t₀ path ς := by
  refine (((holdsWithScale_hasClockSign_stop hA hF hwind hw Ω hm1 n₀ b hb 0 0).and
    (holdsWithScale_of_holdsForStrips hA (fun B => exists_hasStripSign B
      (VortexLine.exists_isProfile (κ := 1 / 2) (by norm_num)).choose_spec) b hb)).and
        (holdsWithScale_exists_isEdgeCutoff (F := F) hA hw)).mono ?_
  rintro n d H μ B sc η N ⟨⟨hT, hL⟩, hξ⟩ Z hZ hZb e he u C₀ z l l' l₀ X hX hu hC hC'
  obtain ⟨v₁, θ, A', φ, X₀, X₁, Q₀, h1, h2, h3⟩ := hX.exists_partner
  by_cases hσ : N.AreStripSigns Ω sc n₀ m Z (N.stripSigns Ω sc n₀ m Z)
  swap
  · refine .of_forall fun r V _ _ Q₁ Q₂ v hQ₁ hQ₂ _ _ ρ ρ' ς _ hς => (hσ ?_).elim
    obtain ⟨S, hS, -⟩ | ⟨-, S, hS, -⟩ := hς
    exacts [hQ₁ ▸ (hS Z hZ).1, hQ₂ ▸ (hS Z hZ).1]
  obtain ⟨hi₁, hs⟩ := hX.strip_sign hσ
  have hcut : IsEdgeCutoff Z.p₁ Z.q Z.cutoff := StripSize.isEdgeCutoff_cutoff (hξ hZ)
  have hone (δ' : ℝ) : IsPointCutoff δ' ∅ fun _ => 1 :=
    ⟨contDiff_const, fun _ => by simp, fun h => h.elim, fun _ => rfl⟩
  obtain ⟨δ₁, -, hL⟩ := hL Z hZb hZ ∅ finite_empty (by simp) Z.cutoff hcut
  obtain ⟨t₁, -, hL⟩ := hL _ (hone δ₁)
  obtain ⟨δ₂, -, hT⟩ := hT hZ hZb ∅ finite_empty (by simp) Z.cutoff hcut
  obtain ⟨t₂, -, hT⟩ := hT _ (hone δ₂)
  have hN : (fun j : Fin 0 => (clockField he ((nofun : Fin 0 → ℝ → ℝ) j)
      ((nofun : Fin 0 → Y → Fin 3 → ℝ) j) : ℝ → Y → SpinorPair)) = nofun := Subsingleton.elim _ _
  have h4 := hT ∅ (empty_subset _) rfl (w' := nofun) (η' := nofun) (K := N.inFrame l.1.1.1)
    (K' := N.inFrame l₀.1.1.1) hX.eq_empty hu (hN ▸ h1) h2 rfl rfl h1.frame_eq.1 h2.frame_eq.symm h3
    hC (fun a c h => h2.frame_eq ▸ hC' a c h) (Q₀.areLinear_zero he u v₁ Z _ _) (by
      rw [hN]
      exact hL ∅ (empty_subset _) hX.eq_empty h1.hasLine h3 hi₁)
  filter_upwards [h4] with r h4
  intro V _ _ Q₁ Q₂ v hQ₁ hQ₂ hfr hfr' D ρ ρ' ς hρ hς W T' x y left right γ hγ path hpath s₀ t₀ hs₀
    ht₀
  have h5 := h4 hQ₁ hQ₂ hfr (h2.frame_eq ▸ hfr') hρ
    (hς.imp_right fun h => ⟨⟨h.1.1, h.1.2, hi₁⟩, h.2⟩) (W := W) (T' := T') (left := left)
    (right := right) hγ
  rw [Subsingleton.elim x fun j t => (nofun : Fin 0 → ℝ → ℝ) j (-t),
    Subsingleton.elim y nofun] at hpath ⊢
  have h6 := h5 hpath hs₀ ht₀
  have h7 : FurtherProofs.InstantonKnot.frameSign (Pi.basisFun ℝ (Fin 0)) = 1 := by
    simp [FurtherProofs.InstantonKnot.frameSign, Module.Basis.det_isEmpty]
  rwa [hs, h7, pow_zero, one_mul, one_mul, one_mul] at h6

variable (hD : IsPlugDiagram E.upper E.lower c T) (hz : c.symm 0 = E.basepoint) (hF : IsThinning F)
  (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) (hw : 0 < w)
  (hA : IsAligning F w A P ν ε δ δ₀) (Ω : StripSigns E or P ν δ₀)
  {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
  (hLT : L ≤ T) {a : ℝ} (haL : a < L)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (l : Fin 2 → E.spinGenerators s × ℕ)
  (x : Fin 2 → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ)
  (hxl : ∀ i j, P j (x i j) ∈ SymmetricProductSpace.points (l i).1.1.1)
  (j : Fin 2 → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) (hj : (j 0).isLeft = (j 1).isLeft)

include hD hz hF hcl hwind hv hw hA hm hm1 hLT haL hxl hj

/-- **The sign of a small slide** of the copy `i`, while the other copy rests. -/
theorem exists_holds_hasClockSign_slide (n₀ : ℕ) : ∃ ε₀ > 0, ∃ δ₂ > 0, ∃ η₂ > 0, ∀ ε₁ < ε₀,
    (F 0).IsFine ε₁ → ∀ δ₁ ∈ Ioc 0 δ₂, ∀ η₁ ∈ Ioc 0 η₂,
    HoldsWithScale F w A P ν ε δ fun {n d _ _ _} σ η N =>
      ∀ G G₀ Q, N.IsStar η x' G G₀ Q → Q.direction = m →
        (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) →
        (∀ i, (F n).action (l i).1.1.1 + (l i).2 ≤ a) →
        (∀ i, ∀ y ∈ (N.handle i).target, m y = ![-1, 0, 0]) →
        -- the turns of both copies
        ∀ (ζ : ℝ) (Z₀ Z₁ : Fin 2 → ExactField (-o)) (Θ : Fin 2 → Fin 3 → ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y)
          (K K' : Fin 2 → ℝ × ℝ → ExactField (-o)), (∀ i, N.IsStill η (x i) (Z₀ i) ∧
          N.IsStill η (Function.update (x i) (j i) (x i (j i) + w)) (Z₁ i) ∧
          N.IsTurnWay (l i).1.1.1 (x i) (j i) ζ G₀ (Z₀ i) (Z₁ i) (Θ i) (K i) (K' i)) →
        -- the slide `u` of the copy `i`
        ∀ i u : Fin 2,
        let S := turnSlide w (x i (j i) + w) u d
        let K₁ := turnPart (K i) u
        ∀ Z ζ' Γ, ζ' ∈ Ioc 0 (1 / 4) →
        let n' (p : ℂ × ℝ) : Y := N.neck (j i) (p.1 + S.curve (0, p.2), p.2)
        MapsTo n' (lineBox S.first S.last ζ') (N.handle (j i)).target →
        IsSlidingLine K₁ (Θ i u.succ) Z n' S.first S.last ζ' →
        IsSpeedFamily K₁ (Θ i u.succ) Z n' S.first S.last ζ' Γ →
        -- a small part of it
        ∃ κ > 0, ∀ t₀ ∈ Icc (0 : ℝ) 1, ∀ t₁ ∈ Icc (0 : ℝ) 1, |t₁ - t₀| ≤ κ →
          let c' (t : ℝ) : ℝ := t₀ + (t₁ - t₀) * Real.smoothTransition (-t)
          ∀ R : N.SolvableSurface (K₁ 0).isFrame (fun y => (K₁ 0).vector (m y) y) (K₁ t₁) (K₁ t₀)
              (l i).2 (l i).2 0 δ₁ η₁,
            R.IsSliding Γ (Θ i u.succ) c' (![0, 1] u) (l i).1.1.1
              (![Function.update (x i) (j i) (x i (j i) + w), x i] u) σ.bound → R.HasRoom σ →
            ∃ x₁ x₂ z, R.AreLines (l i).1.1.1 (l i).1.1.1 ε₁ x₁ x₂ z ∧
              ∀ X₀ : DataPath Y, IsFieldPath X₀ (K₁ 0) → X₀.direction = m → ∀ᶠ r in atTop,
                ∀ X : Fin 2 → DataPath Y (ℝ × ℝ), (∀ i, IsFieldFamily m r (K i) (X i)) →
                  ∀ (O : OfficialLines) S,
                N.AreStopSigns Ω n₀ σ r (X 0) (X 1) (![1, 4] u, 0) (O.line _) (O.line _)
                  (swapMatrix (j 0) (j 1)) S →
                let B := X₀.opposite.datum r
                let v (i : Fin 2) (t : ℝ) : StopEnd E :=
                  (K i (![1, 4] u + t, 0), (l i).1.1, (l i).2)
                ∀ left right s₀ s₁, B.IsRigidLine (fun t => r • (R.field (-t)).field) 23
                    (fun i t => R.weight i (-t)) R.test left right (reverseField (z r)) →
                  B.IsLimitAt (r • (K₁ t₀).field) left s₀ →
                  B.IsLimitAt (r • (K₁ t₁).field) right s₁ → ∀ q ∈ ({0, 1} : Set ℝ),
                    B.HasClockSign (O.line B) (fun i t => R.weight i (-t)) R.test s₀ s₁
                      (reverseField (z r)) (endPairSign S i (v i t₀, 0) (v i.rev q) *
                        endPairSign S i (v i t₁, 0) (v i.rev q) : ℤˣ) := by
  have hsize : HoldsForFineFields F w A P ν ε δ fun {_ _ H μ B} _ _ => 0 < μ ∧ H.radius 0 < B :=
    .of_isFlat ⟨0, 0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ _ _ => .of_forall fun _ =>
      .of_forall fun _ H' _ _ => (eventually_gt_atTop (H'.radius 0)).mono fun _ hB =>
        .of_forall fun _ => eventually_mem_nhdsWithin.mono fun _ hμ _ _ => ⟨hμ, hB⟩⟩
  have hC (i) : (![swapMatrix (j 0) (j 1), (swapMatrix (j 0) (j 1))ᵀ] i : Matrix _ _ ℝ) ∈
      Matrix.orthogonalGroup _ ℝ := by
    obtain ⟨C, -, -, h1, h2⟩ := exists_continuous_swapMatrix (j 0) (j 1)
    have h3 := h1 ▸ (h2 1).1
    fin_cases i
    exacts [h3, (Matrix.mem_orthogonalGroup_iff ..).2
      (by simpa using (Matrix.mem_orthogonalGroup_iff' ..).1 h3)]
  obtain ⟨ε₀, hε₀, δ₂, hδ₂, η₂, hη₂, h⟩ := exists_holds_isRestCurve (x' := x') hD hz hF hcl hwind hv
    hw hA Ω hm hm1 hLT haL l x hxl j hj n₀
  refine ⟨ε₀, hε₀, δ₂, hδ₂, η₂, hη₂, fun ε₁ hε₁ hfine δ₁ hδ₁ η₁ hη₁ => ?_⟩
  obtain ⟨b, hb, h⟩ := h ε₁ hε₁ hfine δ₁ hδ₁ η₁ hη₁
  refine ((h.and hsize.holdsWithScale).and
    (holdsWithScale_hasClockSign_rest hA hF hwind hw Ω hm1 n₀ b hb)).mono ?_
  rintro n d H μ B σ η N ⟨⟨hG, hμ, hB⟩, hJ⟩ G G₀ Q hstar hQ hover hact hmN ζ Z₀ Z₁ Θ K K' hK i u S
    K₁ Zs ζ' Γ hζ' n' hn' hline hspeed
  obtain ⟨κ, hκ, hG⟩ := hG G G₀ Q hstar hQ hover hact hmN ζ Z₀ Z₁ Θ K K' hK i u Zs ζ' Γ hζ' hn'
    hline hspeed
  refine ⟨κ, hκ, fun t₀ ht₀ t₁ ht₁ hκ' R hR hroom => ?_⟩
  obtain ⟨Z, hZ, hZb, x₁, x₂, z, hz, hG⟩ := hG t₀ ht₀ t₁ ht₁ hκ' R hR hroom
  refine ⟨x₁, x₂, z, hz, fun X₀ hX₀ hX₀m => ?_⟩
  -- the frames rest
  have hu1 : (![1, 4] u : ℝ) = 1 ∨ (![1, 4] u : ℝ) = 4 := by fin_cases u <;> simp
  have hfr (i) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      (K i (![1, 4] u + t, 0)).frame = (K i (![1, 4] u, 0)).frame := by
    have h4 := (hK i).2.2.isCopyWay
    rcases hu1 with hu1 | hu1 <;> rw [hu1]
    · exact h4.frame_slide _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · exact (h4.frame_slide' _ (by linarith [ht.1])).trans (h4.frame_slide' _ le_rfl).symm
  have h0 : turnPart (K i) u 0 = K i (![1, 4] u, 0) := by
    rw [← add_zero (![1, 4] u : ℝ)]
    exact turnPart_of_mem ⟨le_rfl, zero_le_one⟩
  have hend : R.field (-(-23)) = K₁ t₀ ∧ R.field (-23) = K₁ t₁ := by
    have h1 (u : ℝ) : deriv (fun u => t₀ + (t₁ - t₀) * Real.smoothTransition (-u)) u =
        -((t₁ - t₀) * deriv Real.smoothTransition (-u)) := by
      rw [deriv_const_add', deriv_const_mul_field, deriv_comp_neg, mul_neg]
    rw [hR.field_eq, hR.field_eq, h1, h1, neg_neg,
      Real.smoothTransition.zero_of_nonpos (by norm_num),
      Real.deriv_smoothTransition_of_nonpos (by norm_num),
      Real.smoothTransition.one_of_one_le (by norm_num),
      Real.deriv_smoothTransition_of_one_le (by norm_num)]
    simp only [mul_zero, neg_zero, add_zero, mul_one, add_sub_cancel, hspeed.eq_static, and_self]
  have key : ∀ q ∈ ({0, 1} : Set ℝ), ∀ᶠ r in atTop, ∀ X : Fin 2 → DataPath Y (ℝ × ℝ),
      (∀ i, IsFieldFamily m r (K i) (X i)) → ∀ (O : OfficialLines) S,
        N.AreStopSigns Ω n₀ σ r (X 0) (X 1) (![1, 4] u, 0) (O.line _) (O.line _)
          (swapMatrix (j 0) (j 1)) S →
        let B := (X i).datum (![1, 4] u, 0)
        let v (i : Fin 2) (t : ℝ) : StopEnd E := (K i (![1, 4] u + t, 0), (l i).1.1, (l i).2)
        ∀ left right s₀ s₁, B.IsRigidLine (fun t => r • (R.field (-t)).field) 23
            (fun i t => R.weight i (-t)) R.test left right (reverseField (z r)) →
          B.IsLimitAt (r • (K₁ t₀).field) left s₀ → B.IsLimitAt (r • (K₁ t₁).field) right s₁ →
            B.HasClockSign (O.line B) (fun i t => R.weight i (-t)) R.test s₀ s₁ (reverseField (z r))
              (endPairSign S i (v i t₀, 0) (v i.rev q) *
                endPairSign S i (v i t₁, 0) (v i.rev q) : ℤˣ) := by
    intro q hq
    obtain ⟨l₁, l₀, l₂, hl₁, hl₀, hl₂, X', hX'⟩ := hG q hq
    have h2 : l₂.1.1.1.frame = (K i.rev (![1, 4] u, 0)).frame := by
      rw [hl₂]
      exact hfr _ (by rcases hq with rfl | rfl <;> simp)
    filter_upwards [hJ hZ hZb hX' (fun y => by
      simp only [hl₁, h0, ExactField.vector, hfr i ht₁]) (hC i)
      fun k k' hk => ⟨(N.eq_of_swapMatrix_ne_zero hmN hj i hk le_rfl).1, by
        rw [h0, h2]
        exact AlignedField.isFrameIdentification_turns hμ hB (fun i => (hK i).2.1.frame_eq)
          (fun i => (hK i).2.2) i hk _, (N.eq_of_swapMatrix_ne_zero hmN hj i hk le_rfl).2⟩]
      with r hJ
    intro X hX O τ hS B v left right s₀ s₁ hline hs₀ hs₁
    have hfr (i : Fin 2) :
        (X i).frame (![1, 4] u, 0) = fun k y => -(K i (![1, 4] u, 0)).frame k y := ((hX i).eq _).1
    have hς : (∃ S', N.AreStopSigns Ω n₀ σ r (X i) (X i.rev) (![1, 4] u, 0) (O.line _) (O.line _)
        (![swapMatrix (j 0) (j 1), (swapMatrix (j 0) (j 1))ᵀ] i) S' ∧
          endPairSign τ i l₁.1 l₂.1.1 * endPairSign τ i l₀.1 l₂.1.1 =
            S' l₁.1 l₂.1.1 * S' l₀.1 l₂.1.1) ∨
        (l₁.1.2 = 0 ∧ l₀.1.2 = 0) ∧ ∃ S', N.AreStopSigns Ω n₀ σ r (X i.rev) (X i) (![1, 4] u, 0)
          (O.line _) (O.line _) (![swapMatrix (j 0) (j 1), (swapMatrix (j 0) (j 1))ᵀ] i)ᵀ S' ∧
          endPairSign τ i l₁.1 l₂.1.1 * endPairSign τ i l₀.1 l₂.1.1 =
            S' (l₂.1.1, 0) l₁.1.1 * S' (l₂.1.1, 0) l₀.1.1 := by
      fin_cases i
      exacts [.inl ⟨τ, hS, rfl⟩, .inr ⟨⟨by rw [hl₁], by rw [hl₀]⟩, τ, hS, rfl⟩]
    have h3 := hJ (a := (![1, 4] u, 0)) (hX i).direction_eq (hX i.rev).direction_eq (h0 ▸ hfr i)
      (h2 ▸ hfr i.rev) (O.isLimitLine _) hς (W := fun t => r • (R.field (-t)).field) (T' := 23)
      (x := fun i t => R.weight i (-t)) (y := R.test) (left := left) (right := right)
      (γ := fun _ => 1) ⟨contMDiff_const, fun _ => norm_one⟩
    have h4 : (fun t => gaugeField B.isLocalFrameOn B.field (fun _ => 1) (reverseField (z r) t)) =
        reverseField (z r) := funext fun t => gaugeField_one _
    have h5 := h3 (h4.symm ▸ hline) (s₀ := s₀) (t₀ := s₁) (hend.1.symm ▸ hs₀) (hend.2.symm ▸ hs₁)
    rw [hl₁, hl₀, hl₂, mul_comm] at h5
    exact h4 ▸ h5
  filter_upwards [key 0 (by simp), key 1 (by simp)] with r h1 h2
  intro X hX O S hS B v left right s₀ s₁ hline hs₀ hs₁ q hq
  refine DataPath.hasClockSign_of_eq (P := X i) (P' := X₀.opposite) (v := (![1, 4] u, 0)) (v' := r)
    (((hX i).eq _).1.trans ?_) ((hX i).direction_eq.trans hX₀m.symm) (((hX i).eq _).2.trans ?_) O ?_
    left right s₀ s₁ hline hs₀ hs₁
  · rw [← h0]
    exact funext fun k => funext fun y => by rw [← hX₀.frame_eq r]; rfl
  · rw [← h0]
    exact funext fun y => (hX₀.form_eq r y).symm
  · rcases hq with rfl | rfl
    exacts [h1 X hX O S hS, h2 X hX O S hS]

end SeibergWitten.HeegaardPlug
