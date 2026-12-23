import Canon.Lemmas.Skein.SLnCut.ExchangeWindows
import Canon.Lemmas.Skein.SLnCut.HeightExchange
import Canon.Lemmas.Skein.SLnCut.MixedHeightExchange
import Canon.Lemmas.Skein.SLnCut.WindowSum

/-!
# The sums on the two sides of an exchange

Let two straight crossings of one height lie on the wall.  The drawing with the second one raised
and the first one lowered and the drawing with the shifts exchanged agree outside two windows, and
in them they consist of two strands across the cut with exchanged heights.  So the exchange of
heights at a cut gives one sum over lifts to both.

## Main results

* `Skein.SLnCut.IsExchangePosition.finsum_lifts_eq`: the two sums agree.
-/

open scoped Manifold ContDiff Topology
open Set Filter Bundle

universe u

noncomputable section

namespace Skein.SLnCut.IsExchangePosition

open Fibred KRel WallTangle WebPicture

section Away

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {n nC nE : ℕ}
  {A : Set S} {ψ : Coords → S × ℝ}
  {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} {κ κ' : Fin nC ⊕ Fin nE}
  {t t' k k' lam : ℝ} {p q : Coords} {g : ℝ → ℝ} {σ σ' : ℝ}

/-- A time away from the windows has a large offset from them. -/
theorem le_abs_strandOffset_of_isAwayTime (hlam : 0 < lam) {κ₁ : Fin nC ⊕ Fin nE} {r : ℝ}
    (hr : r ∈ drawnDomain κ₁)
    (h : IsAwayTime ![κ, κ'] ![t, t'] ![lam / k, lam / k'] 3 κ₁ r) :
    (κ₁ = κ → 3 * lam / |k| ≤ |strandOffset κ t r|) ∧
      (κ₁ = κ' → 3 * lam / |k'| ≤ |strandOffset κ' t' r|) := by
  have key : ∀ l : Fin 2, κ₁ = ![κ, κ'] l →
      3 * |![lam / k, lam / k'] l| ≤ |strandOffset (![κ, κ'] l) (![t, t'] l) r| := by
    intro l hl
    rw [← hl]
    rcases κ₁ with i | j
    · have h1 := h l hl (-round (r - ![t, t'] l)) (mem_univ _)
      simp only [strandOffset, Sum.elim_inl]
      rwa [Int.cast_neg, show r + -(round (r - ![t, t'] l) : ℝ) - ![t, t'] l =
        r - ![t, t'] l - round (r - ![t, t'] l) by ring] at h1
    · have h1 := h l hl 0 (by simpa using hr)
      simpa [strandOffset] using h1
  constructor <;> intro hk
  · have h1 : 3 * |lam / k| ≤ |strandOffset κ t r| := key 0 hk
    rwa [abs_div, abs_of_pos hlam, ← mul_div_assoc] at h1
  · have h1 : 3 * |lam / k'| ≤ |strandOffset κ' t' r| := key 1 hk
    rwa [abs_div, abs_of_pos hlam, ← mul_div_assoc] at h1

end Away

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}
  {o : Manifold.Orientation (𝓡∂ 2) S} {pr : S₀ → S} {A : Set S} {n nC nE : ℕ}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → S × ℝ}
  {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} {κ κ' : Fin nC ⊕ Fin nE}
  {t t' ρ ρ' k k' : ℝ} {N N' : Set (S × ℝ)} {p q : Coords} {L : Set Coords}
  {R : Type*} [CommRing R]

/-- **The exchange of two heights keeps the sum over the lifts**, for small shifts. -/
theorem finsum_lifts_eq [T2Space S₀] [T2Space S]
    (h : IsExchangePosition n A ψ c e κ κ' t t' ρ ρ' N N' p q k k' L) (hj : IsWallCut o₀ o pr A)
    (hn : 0 < n) (hψ : IsWallChart o A ch ψ) (v : Rˣ) :
    ∃ B > 0, ∀ C ∈ Ioo 0 B, ∀ lam ∈ Ioo 0 B, ∀ (W : Bool → FramedWeb (𝓡∂ 2) S n)
      (s : Fin nE → Bool → Fin n),
      (∀ b, IsWebParam n
          (raisedPairCircles ψ c κ κ' t t' p q k k' lam (heightShift C) (bif b then 1 else -1))
          (raisedPairEdges ψ e κ κ' t t' p q k k' lam (heightShift C) (bif b then 1 else -1)) ∧
        IsCrossingDrawing A
          (raisedPairCircles ψ c κ κ' t t' p q k k' lam (heightShift C) (bif b then 1 else -1))
          (raisedPairEdges ψ e κ κ' t t' p q k k' lam (heightShift C) (bif b then 1 else -1)) ∧
        (W b).frames = webFrames
          (raisedPairCircles ψ c κ κ' t t' p q k k' lam (heightShift C) (bif b then 1 else -1))
          (raisedPairEdges ψ e κ κ' t t' p q k k' lam (heightShift C) (bif b then 1 else -1)) ∧
        (W b).vertices = webVertices
          (raisedPairEdges ψ e κ κ' t t' p q k k' lam (heightShift C) (bif b then 1 else -1)) ∧
        (W b).states = webStates
          (raisedPairEdges ψ e κ κ' t t' p q k k' lam (heightShift C) (bif b then 1 else -1)) s) →
      ∑ᶠ V ∈ (W true).lifts pr, StatedSLnSkein.mk o₀ R v V =
        ∑ᶠ V ∈ (W false).lifts pr, StatedSLnSkein.mk o₀ R v V := by
  obtain ⟨B, hB, hwin⟩ := h.exists_isWindowStrands hψ
  refine ⟨B, hB, fun C hC lam hlam W s hW => ?_⟩
  obtain ⟨h9, h9', hstr⟩ := hwin C hC lam hlam
  obtain ⟨hlam0, -⟩ := hlam
  set g := heightShift C
  set σ : Bool → ℝ := fun b => bif b then 1 else -1
  have hσ : ∀ b, |σ b| = 1 := fun b => by cases b <;> simp [σ]
  have hφ := isOrientedWallDisc_exchangeDisc hψ hlam0 h.lt
  -- the two drawings agree away from the windows
  have hout : ∀ b κ₁, ∀ r ∈ drawnDomain κ₁,
      IsAwayTime ![κ, κ'] ![t, t'] ![lam / k, lam / k'] 3 κ₁ r →
      strandCurve (raisedPairCircles ψ c κ κ' t t' p q k k' lam g (σ b))
        (raisedPairEdges ψ e κ κ' t t' p q k k' lam g (σ b)) κ₁ r = strandCurve c e κ₁ r :=
    fun b κ₁ r hr haw => raisedPair_outside (le_abs_strandOffset_of_isAwayTime hlam0 hr haw).1
      (le_abs_strandOffset_of_isAwayTime hlam0 hr haw).2
  -- they have one set of ends
  have hends : ∀ b x, endFrame (raisedPairEdges ψ e κ κ' t t' p q k k' lam g (σ b)) x =
      endFrame e x := by
    rintro b ⟨j, d⟩
    have hR : ∀ {k₁ ρ₁ : ℝ}, 9 * |lam / k₁| < ρ₁ → 3 * lam / |k₁| ≤ ρ₁ := fun {k₁ ρ₁} h1 => by
      rw [abs_div, abs_of_pos hlam0] at h1
      rw [mul_div_assoc]
      linarith [div_nonneg hlam0.le (abs_nonneg k₁)]
    exact raisedPair_outside (c := c) (e := e) (κ₁ := .inr j) (r := endTime d)
      (fun hj' => (hR h9).trans (h.fst.window.le_abs_offset_endTime hj'.symm d))
      (fun hj' => (hR h9').trans (h.snd.window.le_abs_offset_endTime hj'.symm d))
  have hst : ∀ b b' l, (W b).states l = (W b').states l := by
    suffices ∀ b l, (W b).states l = webStates e s l from fun b b' l =>
      (this b l).trans (this b' l).symm
    intro b l
    rw [(hW b).2.2.2.2]
    show webStates (raisedPairEdges ψ e κ κ' t t' p q k k' lam g (σ b)) s l = webStates e s l
    simp only [webStates, hends]
  obtain ⟨ψ₁, ψ₂, N₀, M₀, loc, loc', δ, δ', c₀, e₀, s₀, Rs, -, -, -, hloc, hloc', hD, hsum⟩ :=
    exists_finsum_lifts_eq_of_windowStrands hj hn hφ (U := Bool)
      (fun b => (hW b).1) (fun b => (hW b).2.1) (fun b st => hstr (σ b) (hσ b) st)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun b b' κ₁ r hr haw => (hout b κ₁ r hr haw).trans (hout b' κ₁ r hr haw).symm)
      (fun b => (hW b).2.2.1) (fun b => (hW b).2.2.2.1) hst
  have e₁ : (fun i => (loc i).2) = fun i => sideEnd (![lam / k, lam / k'] i) := funext hloc
  have e₂ : (fun i => (loc' i).2) = fun i => !sideEnd (![lam / k, lam / k'] i) := funext hloc'
  have hT₁ : ∀ b st, IsTangle (fun i => (loc i).2) ![-1, 1]
      (levelTangle (fun i => sideEnd (![lam / k, lam / k'] i)) ![-1, 1] ![-1, 1] ![-σ b, σ b]
        (st : Fin 2 → Fin n)) := fun b st => e₁ ▸ (hstr (σ b) (hσ b) st).tangle
  have hT₂ : ∀ b st, IsTangle (fun i => (loc' i).2) ![1, -1]
      (levelTangle (fun i => !sideEnd (![lam / k, lam / k'] i)) ![1, -1] ![1, -1] ![-σ b, σ b]
        (st : Fin 2 → Fin n)) := fun b st => e₂ ▸ (hstr (σ b) (hσ b) st).tangle'
  rw [hsum true (hT₁ true) (hT₂ true), hsum false (hT₁ false) (hT₂ false)]
  refine finsum_congr fun τ => ?_
  -- the exchange of heights at the cut
  have hsw : (![-σ false, σ false] : Fin 2 → ℝ) = ![-σ true, σ true] ∘ Equiv.swap 0 1 := by
    ext i
    fin_cases i <;> simp [σ]
  have key : ∀ (sd sd' : Fin 2 → Bool) (hh : Fin 2 → ℝ), (fun i => (loc i).2) = sd →
      (fun i => (loc' i).2) = sd' → hh = ![-σ true, σ true] ∘ Equiv.swap 0 1 →
      ∀ (hT : ∀ st : Fin 2 → Fin n, IsTangle (fun i => (loc i).2) ![-1, 1]
          (levelTangle sd ![-1, 1] ![-1, 1] ![-σ true, σ true] st))
        (hT' : ∀ st : Fin 2 → Fin n, IsTangle (fun i => (loc' i).2) ![1, -1]
          (levelTangle sd' ![1, -1] ![1, -1] ![-σ true, σ true] st))
        (hU : ∀ st : Fin 2 → Fin n, IsTangle (fun i => (loc i).2) ![-1, 1]
          (levelTangle sd ![-1, 1] ![-1, 1] hh st))
        (hU' : ∀ st : Fin 2 → Fin n, IsTangle (fun i => (loc' i).2) ![1, -1]
          (levelTangle sd' ![1, -1] ![1, -1] hh st)),
        ∑ st, StatedSLnSkein.mk o₀ R v
            (hD.plugTwo (outerLiftStates pr Rs e₀ s₀ τ) (hT st) (hT' st)) =
          ∑ st, StatedSLnSkein.mk o₀ R v
            (hD.plugTwo (outerLiftStates pr Rs e₀ s₀ τ) (hU st) (hU' st)) := by
    rintro _ _ _ rfl rfl rfl hT hT' hU hU'
    have hline : ∀ i, |(![-1, 1] : Fin 2 → ℝ) i| = 1 ∧ |(![1, -1] : Fin 2 → ℝ) i| = 1 := by
      intro i
      fin_cases i <;> simp
    have hh : ∀ i, |(![-σ true, σ true] : Fin 2 → ℝ) i| ≤ 3 := by
      intro i
      fin_cases i <;> simp [σ]
    have h01 : (![-σ true, σ true] : Fin 2 → ℝ) 0 < (![-σ true, σ true] : Fin 2 → ℝ) 1 := by
      simp [σ]
    by_cases hside : (loc 0).2 = (loc 1).2
    · refine hD.sum_mk_plugTwo_swap _ (fun i => by rw [(hline i).1]; norm_num)
        (fun i => by rw [(hline i).2]; norm_num) (fun i => by rw [(hline i).1]; norm_num)
        (fun i => by rw [(hline i).2]; norm_num) hh (by simp) (by simp) h01 hside ?_ hT hT' hU hU'
      have h2 := hside
      rw [hloc, hloc] at h2
      rw [hloc', hloc', h2]
    · refine hD.sum_mk_plugTwo_swap_mixed _ (fun i => by rw [(hline i).1]; norm_num)
        (fun i => by rw [(hline i).2]; norm_num) (fun i => by rw [(hline i).1]; norm_num)
        (fun i => by rw [(hline i).2]; norm_num) hh (by simp) (by simp) h01 hside ?_ hT hT' hU hU'
      have h2 := hside
      rw [hloc, hloc] at h2
      rw [hloc', hloc']
      exact fun h3 => h2 (by simpa using h3)
  exact key _ _ _ e₁ e₂ hsw (hT₁ true) (hT₂ true) (hT₁ false) (hT₂ false)

end Skein.SLnCut.IsExchangePosition
