/-
Sums over lifts of drawings with the same strands away from a window.
-/
import Canon.Lemmas.Skein.SLnCut.WindowPieces
import Canon.Lemmas.Skein.SLnCut.LiftsTilt

/-!
# Sums over lifts with strands in a window

Drawings which agree away from the windows of their strands have their cut drawings on one set
of pieces.  So one web with windows at two walls of the cut surface serves them all: the sum over
the lifts of each is the sum over the states of the crossings outside the window and of the
strands of this web with the legs of the drawing plugged in.

## Main definitions

* `Skein.WallTangle.IsAwayTime`: the times away from the windows.

## Main results

* `Skein.WallTangle.exists_finsum_lifts_eq_of_windowStrands`: the sums.
-/

open scoped Manifold ContDiff Topology
open Set Filter

universe u

noncomputable section

namespace Skein

namespace WallTangle

open WebPicture CutCurve SLnCut

variable {n nC nE k : ℕ}

/-- The time `t` of the curve `κ'` is at least `r |d i|` away from every window. -/
def IsAwayTime (κ : Fin k → Fin nC ⊕ Fin nE) (τ d : Fin k → ℝ) (r : ℝ) (κ' : Fin nC ⊕ Fin nE)
    (t : ℝ) : Prop :=
  ∀ i, κ' = κ i → ∀ m : ℤ, t + m ∈ drawnDomain κ' → r * |d i| ≤ |t + m - τ i|

section Glued

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {A : Set S} {φ : EuclideanSpace ℝ (Fin 2) → S} {f : ℝ → ℝ}
  {c c' : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e e' : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {κ : Fin k → Fin nC ⊕ Fin nE} {τ d ρ line line' : Fin k → ℝ} {T T' : Data n k 0}

/-- A time which is not away from the windows is a time of a window. -/
theorem exists_window_of_not_isAwayTime
    (hW : IsWindowStrands A φ f c e κ τ d ρ line line' T T') (hp : IsWebParam n c e)
    {κ' : Fin nC ⊕ Fin nE} {t r : ℝ} (ht : t ∈ drawnDomain κ') (hr : r ≤ 9)
    (h : ¬IsAwayTime κ τ d r κ' t) :
    ∃ i, κ' = κ i ∧ ∃ m : ℤ, (∀ j, κ' = Sum.inr j → m = 0) ∧ |t + m - τ i| < r * |d i| ∧
      strandCurve c e κ' t = strandCurve c e (κ i) (t + m) := by
  simp only [IsAwayTime, not_forall, not_le] at h
  obtain ⟨i, hi, m, hm, hlt⟩ := h
  have hm0 : ∀ j, κ' = Sum.inr j → m = 0 := by
    rintro j rfl
    have h1 := hW.mem_domain i
    rw [← hi] at h1
    have h0 := h1 (show τ i - 9 * |d i| ∈ Icc (τ i - 9 * |d i|) (τ i + 9 * |d i|) from
      ⟨le_rfl, by linarith [abs_nonneg (d i)]⟩)
    have h2 := h1 (show τ i + 9 * |d i| ∈ Icc (τ i - 9 * |d i|) (τ i + 9 * |d i|) from
      ⟨by linarith [abs_nonneg (d i)], le_rfl⟩)
    have hd : r * |d i| ≤ 9 * |d i| := mul_le_mul_of_nonneg_right hr (abs_nonneg _)
    have h9 := abs_lt.1 (hlt.trans_le hd)
    have h1' : (-1 : ℝ) < m ∧ (m : ℝ) < 1 := by
      constructor <;> linarith [ht.1, ht.2, h0.1, h2.2]
    have : (-1 : ℤ) < m ∧ m < 1 := ⟨by exact_mod_cast h1'.1, by exact_mod_cast h1'.2⟩
    omega
  exact ⟨i, hi, m, hm0, hlt, by rw [← hi, strandCurve_add_int hp hm0]⟩

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Drawings which agree away from the windows agree near every time further away. -/
theorem eventually_strandCurve_eq
    (hW : IsWindowStrands A φ f c e κ τ d ρ line line' T T')
    (hagree : ∀ κ', ∀ t ∈ drawnDomain κ', IsAwayTime κ τ d 3 κ' t →
      strandCurve c' e' κ' t = strandCurve c e κ' t)
    {κ' : Fin nC ⊕ Fin nE} {t : ℝ} (h : IsAwayTime κ τ d 4 κ' t) :
    ∀ᶠ z in 𝓝[drawnDomain κ'] t, strandCurve c' e' κ' z = strandCurve c e κ' z := by
  have h1 : ∀ᶠ z in 𝓝 t, ∀ i, |z - t| < |d i| := eventually_all.2 fun i =>
    ((by fun_prop : Continuous fun z : ℝ => |z - t|).tendsto t).eventually_lt_const
      (by simpa using hW.ne_zero i)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1] with z hz hz1
  refine hagree κ' z hz fun i hi m hm => ?_
  by_contra hlt
  rw [not_le] at hlt
  by_cases htm : t + m ∈ drawnDomain κ'
  · have h2 := h i hi m htm
    have h3 := abs_sub_le (t + m) (z + m) (τ i)
    rw [show |t + m - (z + m)| = |z - t| by rw [abs_sub_comm]; ring_nf] at h3
    linarith [hz1 i]
  · refine htm ?_
    have h4 : |t + m - τ i| ≤ 9 * |d i| := by
      have := abs_sub_le (t + m) (z + m) (τ i)
      rw [show |t + m - (z + m)| = |z - t| by rw [abs_sub_comm]; ring_nf] at this
      linarith [hz1 i, abs_nonneg (d i)]
    rw [abs_le] at h4
    exact hi ▸ hW.mem_domain i ⟨by linarith, by linarith⟩

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Curves which agree near a time have the same velocity there. -/
theorem curveVelocity_congr_eventually {F G : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {s : Set ℝ} {t : ℝ} (ht : t ∈ s) (h : ∀ᶠ z in 𝓝[s] t, F z = G z) :
    @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (curveVelocity F s t) (curveVelocity G s t) := by
  have h1 : mfderivWithin 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun r => (F r).proj) s t =
      mfderivWithin 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun r => (G r).proj) s t :=
    Filter.EventuallyEq.mfderivWithin_eq (h.mono fun z hz => congrArg Bundle.TotalSpace.proj hz)
      (congrArg Bundle.TotalSpace.proj (h.self_of_nhdsWithin ht))
  unfold curveVelocity
  exact congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ => L 1) h1

/-- Two times of the curves of a web at one point of the wall differ by a period. -/
theorem exists_shift_of_drawnCurve_eq (hp : IsWebParam n c e)
    (hend : ∀ x, (endFrame e x).proj.1 ∉ A) {κ₀ κ' : Fin nC ⊕ Fin nE} {t t₀ : ℝ}
    (ht : t ∈ drawnDomain κ') (ht₀ : t₀ ∈ drawnDomain κ₀) (hA : (drawnCurve c e κ₀ t₀).1 ∈ A)
    (h : drawnCurve c e κ' t = drawnCurve c e κ₀ t₀) :
    κ' = κ₀ ∧ ∃ m : ℤ, t + m = t₀ := by
  rcases κ₀ with i₀ | j₀ <;> rcases κ' with i | j
  · obtain ⟨rfl, m, hm⟩ := hp.2.2.1 i₀ i t₀ t h.symm
    exact ⟨rfl, -m, by rw [hm]; push_cast; ring⟩
  · exact absurd h.symm (hp.2.2.2.1 i₀ j t₀ t ht)
  · exact absurd h (hp.2.2.2.1 i j₀ t t₀ ht₀)
  · rcases hp.2.2.2.2.1 j j₀ t ht t₀ ht₀ h with ⟨rfl, rfl⟩ | ⟨-, h0, -⟩
    · exact ⟨rfl, 0, by simp⟩
    · rcases h0 with rfl | rfl
      · exact absurd hA (hend (j₀, false))
      · exact absurd hA (hend (j₀, true))

/-- Drawings which agree away from the windows meet the wall at the same times. -/
theorem drawnCurve_mem_iff (hW : IsWindowStrands A φ f c e κ τ d ρ line line' T T')
    {T₁ T₁' : Data n k 0} (hW' : IsWindowStrands A φ f c' e' κ τ d ρ line line' T₁ T₁')
    (hp : IsWebParam n c e) (hp' : IsWebParam n c' e')
    (hagree : ∀ κ', ∀ t ∈ drawnDomain κ', IsAwayTime κ τ d 3 κ' t →
      strandCurve c' e' κ' t = strandCurve c e κ' t)
    {κ' : Fin nC ⊕ Fin nE} {t : ℝ} (ht : t ∈ drawnDomain κ') :
    (drawnCurve c' e' κ' t).1 ∈ A ↔ (drawnCurve c e κ' t).1 ∈ A := by
  by_cases h : IsAwayTime κ τ d 3 κ' t
  · rw [← proj_strandCurve, hagree κ' t ht h, proj_strandCurve]
  obtain ⟨i, hi, m, hm, hlt, heq⟩ := exists_window_of_not_isAwayTime hW hp ht (by norm_num) h
  have heq' : strandCurve c' e' κ' t = strandCurve c' e' (κ i) (t + m) := by
    rw [← hi, strandCurve_add_int hp' hm]
  have hlt' : |t + m - τ i| < 9 * |d i| := by linarith [abs_nonneg (d i)]
  rw [← proj_strandCurve, ← proj_strandCurve (c := c), heq, heq', proj_strandCurve,
    proj_strandCurve]
  exact ⟨fun h1 => hW'.eq_of_mem i _ hlt' h1 ▸ hW.mem_wall i,
    fun h1 => hW.eq_of_mem i _ hlt' h1 ▸ hW'.mem_wall i⟩

variable {rC : Fin nC → ℕ} {rE : Fin nE → ℕ} {s₀ : Fin nC → ℝ}
  {τC αC : ∀ i, Fin (rC i) → ℝ} {τE αE : ∀ j, Fin (rE j) → ℝ}
  {loc loc' : Fin k → Fin (pieceNumber rC rE) × Bool}

/-- Near a time at which two drawings agree their reframed pieces agree. -/
theorem windowCut_congr (h : IsCrossingData A c e rC rE s₀ τC αC τE αE) (hp : IsWebParam n c e)
    (hp' : IsWebParam n c' e') {p : Fin (pieceNumber rC rE)} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (heq : ∀ᶠ z in 𝓝[drawnDomain (curveIndex (pieceIndex rC rE p).1)]
        (affineTime (times s₀ τC τE _ (pieceIndex rC rE p).2.castSucc)
          (times s₀ τC τE _ (pieceIndex rC rE p).2.succ) t),
      strandCurve c' e' (curveIndex (pieceIndex rC rE p).1) z =
        strandCurve c e (curveIndex (pieceIndex rC rE p).1) z) :
    windowCut c' e' s₀ τC αC τE αE loc loc' ρ p t = windowCut c e s₀ τC αC τE αE loc loc' ρ p t := by
  set β := (pieceIndex rC rE p).1
  set j := (pieceIndex rC rE p).2
  set T₀ := affineTime (times s₀ τC τE β j.castSucc) (times s₀ τC τE β j.succ) t
  have hsub := (h.piece_subset β j).trans (IsCrossingData.times_subset β)
  have hTm : T₀ ∈ CutCurve.domain β :=
    hsub (image_affineTime (h.times_lt β j) ▸ mem_image_of_mem _ ht)
  have heq' : ∀ᶠ z in 𝓝[CutCurve.domain β] T₀, CutCurve.curve c' e' β z = CutCurve.curve c e β z := by
    rw [domain_eq_drawnDomain, curve_eq_strandCurve, curve_eq_strandCurve]
    exact heq
  have h0 := heq'.self_of_nhdsWithin hTm
  have hv := curveVelocity_congr_eventually hTm heq'
  have hF : ∀ (c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)), IsWebParam n c e →
      MDifferentiableWithinAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (fun t => (CutCurve.curve c e β t).proj) (CutCurve.domain β) T₀ := fun c e hp => by
    have hs : ∀ β' : CutCurve rC nE, ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun t => (CutCurve.curve c e β' t).proj) (CutCurve.domain β') := by
      rintro (j' | i)
      · exact (hp.2.1 j').1.1
      · exact (hp.1 i.1).1.1
    exact ((hs β) _ hTm).mdifferentiableWithinAt (by simp)
  have hv1 : @Eq (EuclideanSpace ℝ (Fin 2) × ℝ)
      (curveVelocity (pieces c' e' s₀ τC αC τE αE p) (Icc 0 1) t)
      (curveVelocity (pieces c e s₀ τC αC τE αE p) (Icc 0 1) t) :=
    (curveVelocity_cutPiece (α := coeff αC αE β j.castSucc) (β := coeff αC αE β j.succ)
      (h.times_lt β j) ht hsub (hF c' e' hp')).trans
      ((congrArg ((times s₀ τC τE β j.succ - times s₀ τC τE β j.castSucc) • ·) hv).trans
        (curveVelocity_cutPiece (α := coeff αC αE β j.castSucc) (β := coeff αC αE β j.succ)
          (h.times_lt β j) ht hsub (hF c e hp)).symm)
  have h0' : (CutCurve.curve c' e' β T₀).proj = (CutCurve.curve c e β T₀).proj :=
    congrArg Bundle.TotalSpace.proj h0
  refine tangentBundle_ext h0' ?_
  have h2 : @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (pieces c' e' s₀ τC αC τE αE p t).2
      (pieces c e s₀ τC αC τE αE p t).2 := by
    show (show EuclideanSpace ℝ (Fin 2) × ℝ from (CutCurve.curve c' e' β T₀).2) -
        ((1 - t) * coeff αC αE β j.castSucc + t * coeff αC αE β j.succ) •
          (show EuclideanSpace ℝ (Fin 2) × ℝ from
            curveVelocity (CutCurve.curve c' e' β) (CutCurve.domain β) T₀) = _
    rw [hv]
    exact congrArg (· - _) (congrArg
      (fun z : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
        (z.2 : EuclideanSpace ℝ (Fin 2) × ℝ)) h0)
  exact congrArg₂ (fun v w : EuclideanSpace ℝ (Fin 2) × ℝ =>
    windowWeight loc loc' ρ p t • (v + windowTilt s₀ τC αC τE αE loc loc' p t • w)) h2 hv1

variable {U : Type*} {c : U → Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : U → Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} {T T' : U → Data n k 0}

/-- Drawings which agree away from the windows have crossing data with one set of times and
coefficients. -/
theorem exists_common_crossingData (u₀ : U) (hA : IsClosed A)
    (hφA : ∀ x, φ x ∈ A → x 0 = 0)
    (hfi : ∀ y, MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (fun z : EuclideanHalfSpace 2 => φ z.1) y)
    (hp : ∀ u, IsWebParam n (c u) (e u)) (hT : IsCrossingDrawing A (c u₀) (e u₀))
    (hW : ∀ u, IsWindowStrands A φ f (c u) (e u) κ τ d ρ line line' (T u) (T' u))
    (hagree : ∀ u u' κ', ∀ t ∈ drawnDomain κ', IsAwayTime κ τ d 3 κ' t →
      strandCurve (c u) (e u) κ' t = strandCurve (c u') (e u') κ' t) :
    ∃ (rC : Fin nC → ℕ) (rE : Fin nE → ℕ) (s₀ : Fin nC → ℝ) (τC αC : ∀ i, Fin (rC i) → ℝ)
      (τE αE : ∀ j, Fin (rE j) → ℝ),
      ∀ u, IsCrossingData A (c u) (e u) rC rE s₀ τC αC τE αE := by
  classical
  obtain ⟨rE, τE, s₀, rC, τC, hE, hC⟩ := hT.exists_crossingTimes (hp u₀) hA
  let a : ∀ (κ' : Fin nC ⊕ Fin nE), ℝ → ℝ := fun κ' t =>
    if ∃ r : ℝ, 0 < r ∧ @Eq (EuclideanSpace ℝ (Fin 2) × ℝ)
        (strandCurve (c u₀) (e u₀) κ' t).2 (0, r) then 0
    else if hx : ∃ a r : ℝ, 0 < r ∧ @Eq (EuclideanSpace ℝ (Fin 2) × ℝ)
        (strandCurve (c u₀) (e u₀) κ' t).2 (a • (show EuclideanSpace ℝ (Fin 2) × ℝ from
          curveVelocity (strandCurve (c u₀) (e u₀) κ') (drawnDomain κ') t) + (0, r))
      then hx.choose else 0
  have ha : ∀ u κ' t, t ∈ drawnDomain κ' → (∀ j, κ' = Sum.inr j → t ∈ Ioo (0 : ℝ) 1) →
      (drawnCurve (c u₀) (e u₀) κ' t).1 ∈ A →
      ∃ r : ℝ, 0 < r ∧ @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (strandCurve (c u) (e u) κ' t).2
        (a κ' t • (show EuclideanSpace ℝ (Fin 2) × ℝ from
          curveVelocity (strandCurve (c u) (e u) κ') (drawnDomain κ') t) + (0, r)) := by
    intro u κ' t ht hio hA'
    by_cases haw : IsAwayTime κ τ d 4 κ' t
    · have hev := eventually_strandCurve_eq (hW u₀) (hagree u u₀) haw
      have h0 := hev.self_of_nhdsWithin ht
      obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ, 0 < r ∧ @Eq (EuclideanSpace ℝ (Fin 2) × ℝ)
          (strandCurve (c u₀) (e u₀) κ' t).2 (a κ' t • (show EuclideanSpace ℝ (Fin 2) × ℝ from
            curveVelocity (strandCurve (c u₀) (e u₀) κ') (drawnDomain κ') t) + (0, r)) := by
        simp only [a]
        split_ifs with h1 h2
        · obtain ⟨r, hr, hr'⟩ := h1
          exact ⟨r, hr, hr'.trans ((zero_add _).symm.trans
            (congrArg (· + ((0 : EuclideanSpace ℝ (Fin 2)), r)) (zero_smul ℝ _).symm))⟩
        · exact h2.choose_spec
        · refine absurd ?_ h2
          rcases κ' with i | j
          · exact (hT.circle i t hA').2
          · exact (hT.edge j t (hio j rfl) hA').2
      refine ⟨r, hr, ?_⟩
      rw [curveVelocity_congr_eventually ht hev]
      exact (congrArg (fun z : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
        (z.2 : EuclideanSpace ℝ (Fin 2) × ℝ)) h0).trans hr'
    · obtain ⟨i, hi, m, hm, hlt, heq⟩ :=
        exists_window_of_not_isAwayTime (hW u₀) (hp u₀) ht (by norm_num) haw
      rw [← proj_strandCurve, heq, proj_strandCurve] at hA'
      have htm := (hW u₀).eq_of_mem i _ (by linarith [abs_nonneg (d i)]) hA'
      have hu : ∀ u, strandCurve (c u) (e u) κ' t = strandCurve (c u) (e u) (κ i) (τ i) :=
        fun u => by rw [← htm, ← hi, strandCurve_add_int (hp u) hm]
      obtain ⟨r₀, hr₀, hr₀'⟩ := (hW u₀).exists_vertical hφA hfi i
      obtain ⟨r, hr, hr'⟩ := (hW u).exists_vertical hφA hfi i
      have ha0 : a κ' t = 0 := if_pos ⟨r₀, hr₀, (congrArg
        (fun z : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
          (z.2 : EuclideanSpace ℝ (Fin 2) × ℝ)) (hu u₀)).trans hr₀'⟩
      refine ⟨r, hr, ?_⟩
      rw [ha0, zero_smul, zero_add]
      exact (congrArg (fun z : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
        (z.2 : EuclideanSpace ℝ (Fin 2) × ℝ)) (hu u)).trans hr'
  have hiff : ∀ u κ' t, t ∈ drawnDomain κ' →
      ((drawnCurve (c u) (e u) κ' t).1 ∈ A ↔ (drawnCurve (c u₀) (e u₀) κ' t).1 ∈ A) :=
    fun u κ' t ht => drawnCurve_mem_iff (hW u₀) (hW u) (hp u₀) (hp u) (hagree u u₀) ht
  refine ⟨rC, rE, s₀, τC, fun i l => a (Sum.inl i) (s₀ i + τC i l), τE,
    fun j l => a (Sum.inr j) (τE j l), fun u => ⟨fun j => (hE j).1, fun j => (hE j).2.1,
      fun j t ht => (hiff u (Sum.inr j) t ht).trans ((hE j).2.2 t ht), fun j l => ?_,
      fun i => (hC i).1, fun i => (hC i).2.1,
      fun i t ht => (hiff u (Sum.inl i) _ (mem_univ _)).trans ((hC i).2.2 t ht), fun i l => ?_⟩⟩
  · exact ha u (Sum.inr j) _ (Ioo_subset_Icc_self ((hE j).2.1 l))
      (fun j' hj => (Sum.inr_injective hj) ▸ (hE j).2.1 l)
      (((hE j).2.2 _ (Ioo_subset_Icc_self ((hE j).2.1 l))).2 ⟨l, rfl⟩)
  · exact ha u (Sum.inl i) _ (mem_univ _) (fun j hj => absurd hj Sum.inl_ne_inr)
      (((hC i).2.2 _ (Ioo_subset_Icc_self ((hC i).2.1 l))).2 ⟨l, rfl⟩)

end Glued

section Sum

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}
  {o : Manifold.Orientation (𝓡∂ 2) S} {pr : S₀ → S} {A : Set S}
  {φ : EuclideanSpace ℝ (Fin 2) → S} {f : ℝ → ℝ} {κ : Fin k → Fin nC ⊕ Fin nE}
  {τ d ρ line line' : Fin k → ℝ}

/-- **Sums over lifts with strands in a window.**  Let drawings of webs `W u` agree away from
the windows of their strands, whose legs are `T u st`, `T' u st`, the states at the wall being
`st`.  Then there is one web with windows at two walls of the cut surface such that the sum over
the lifts of each `W u` is the sum over the states of the crossings in `R` and of the strands of
this web with its legs plugged in. -/
theorem exists_finsum_lifts_eq_of_windowStrands [T2Space S₀] (hj : IsWallCut o₀ o pr A)
    (hn : 0 < n) (hφ : IsOrientedWallDisc o A φ) {U : Type*} [Nonempty U]
    {c : U → Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : U → Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hp : ∀ u, IsWebParam n (c u) (e u)) (hT : ∀ u, IsCrossingDrawing A (c u) (e u))
    {T T' : U → (Fin k → Fin n) → Data n k 0}
    (hW : ∀ u st, IsWindowStrands A φ f (c u) (e u) κ τ d ρ line line' (T u st) (T' u st))
    (hstate : ∀ u st i, (T u st).state (.inl i) (sideEnd (d i)) = st i)
    (hstate' : ∀ u st i, (T' u st).state (.inl i) (!sideEnd (d i)) = st i)
    (hagree : ∀ u u' κ', ∀ t ∈ drawnDomain κ', IsAwayTime κ τ d 3 κ' t →
      strandCurve (c u) (e u) κ' t = strandCurve (c u') (e u') κ' t)
    {W : U → FramedWeb (𝓡∂ 2) S n} (hf : ∀ u, (W u).frames = webFrames (c u) (e u))
    (hv : ∀ u, (W u).vertices = webVertices (e u))
    (hst : ∀ u u' l, (W u).states l = (W u').states l) :
    ∃ (ψ₁ ψ₂ : EuclideanHalfSpace 2 → S₀) (N M : ℕ) (loc loc' : Fin k → Fin N × Bool)
      (δ δ' : Fin k → ℝ) (c₀ : Fin M → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S₀ × ℝ))
      (e₀ : Fin N → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S₀ × ℝ))
      (s : Fin N → Bool → Fin n) (R : Set (S × ℝ)),
      R.Finite ∧ (∀ x, pr (ψ₁ x) = φ x.1) ∧ (∀ x, pr (ψ₂ x) = φ (-x.1)) ∧
      (∀ i, (loc i).2 = sideEnd (d i)) ∧ (∀ i, (loc' i).2 = !sideEnd (d i)) ∧
      ∃ hD : IsDoubleBase o₀ ψ₁ ψ₂ f f n c₀ e₀ loc loc' δ δ' line line',
        ∀ u (hT₁ : ∀ st, IsTangle (fun i => (loc i).2) line (T u st))
          (hT₂ : ∀ st, IsTangle (fun i => (loc' i).2) line' (T' u st))
          {G : Type*} [AddCommMonoid G] (g : FramedWeb (𝓡∂ 2) S₀ n → G),
          ∑ᶠ V ∈ (W u).lifts pr, g V = ∑ᶠ σ : R → Fin n, ∑ st : Fin k → Fin n,
            g (hD.plugTwo (outerLiftStates pr R e₀ s σ) (hT₁ st) (hT₂ st)) := by
  classical
  have hc := hj.isCutMap
  obtain ⟨u₀⟩ := ‹Nonempty U›
  let st₀ : Fin k → Fin n := fun _ => ⟨0, hn⟩
  have hAi : A ⊆ (𝓡∂ 2).interior S := fun y hy =>
    ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint y).resolve_right
      (Set.disjoint_left.1 hc.disjoint_wall_boundary hy)
  have hφA : ∀ x, φ x ∈ A → x 0 = 0 := fun x => (hφ.2.2.2 x).1
  obtain ⟨ψ', -, hψ', -, hψ'pr, -⟩ := hj.exists_halfDisc_lifts hφ
  have hfi : ∀ y, MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (fun z : EuclideanHalfSpace 2 => φ z.1) y := by
    intro y
    rw [show (fun z : EuclideanHalfSpace 2 => φ z.1) = pr ∘ ψ' from
      funext fun z => (hψ'pr z).symm]
    exact (hc.contMDiff.mdifferentiableAt (by simp)).comp y (hψ'.1.mdifferentiableAt (by simp))
  obtain ⟨rC, rE, s₀, τC, αC, τE, αE, hdata⟩ := exists_common_crossingData u₀ hc.isClosed_wall
    hφA hfi hp (hT u₀) (fun u => hW u st₀) hagree
  choose loc hloc using fun i => exists_isWindowEnd (hdata u₀) (hp u₀)
    ((hW u₀ st₀).mem_drawnDomain i) ((hW u₀ st₀).mem_wall i) (sideEnd (d i))
  choose loc' hloc' using fun i => exists_isWindowEnd (hdata u₀) (hp u₀)
    ((hW u₀ st₀).mem_drawnDomain i) ((hW u₀ st₀).mem_wall i) (!sideEnd (d i))
  set δ := windowLength s₀ τC τE d loc
  set δ' := windowLength s₀ τC τE d loc'
  set E := fun u => windowCut (c u) (e u) s₀ τC αC τE αE loc loc' ρ
  have hK : ∀ u st, IsCutWindow (nE := pieceNumber rC rE) (m := 0) (m' := 0) A φ f n
      (freeCircles rC (c u)) (E u) loc loc' δ δ' line line' (T u st) (T' u st) := fun u st =>
    (hW u st).isCutWindow (hdata u) (hp u) hloc hloc' hφA hAi hfi (hT u)
  obtain ⟨ψ₁, ψ₂, c₀, e₀, h₁, h₂, hD, hcc, hee⟩ := (hK u₀ st₀).exists_isDoubleBase hj hφ
  have hlen := (hW u₀ st₀).windowLength_spec (hdata u₀) (hp u₀) (side := sideEnd) hloc
  have hlen' := (hW u₀ st₀).windowLength_spec (hdata u₀) (hp u₀)
    (side := fun r => !sideEnd r) hloc'
  -- the pieces of the drawings agree outside the windows
  have hout : ∀ u (p : Fin (pieceNumber rC rE)), ∀ t ∈ Icc (0 : ℝ) 1,
      IsOuterTime loc δ p t → IsOuterTime loc' δ' p t → E u p t = E u₀ p t := by
    intro u p t ht ho ho'
    by_cases hnear : ∃ i, ((loc i).1 = p ∧ depth (loc i).2 t ≤ δ i) ∨
        ((loc' i).1 = p ∧ depth (loc' i).2 t ≤ δ' i)
    · obtain ⟨i, ⟨rfl, hd⟩ | ⟨rfl, hd⟩⟩ := hnear
      · have hθ := windowTime_mem (hlen i).1
          ((mem_windowSet (by linarith [(hlen i).2.1])).2 ⟨ht, hd⟩)
        have key : ∀ u, E u (loc i).1 t = tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
            ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map (fun x : EuclideanHalfSpace 2 => φ x.1) f)
            (legGerm (line i) (depth (loc i).2 (windowTime (loc i).2 (δ i) t))) := fun u => by
          have h1 := (hK u st₀).leg i _ hθ
          rw [edgeTime_windowTime (hlen i).1] at h1
          refine h1.trans (IsBase.pieceCurve_germ (hK u st₀).tangle hθ ?_)
          rw [depth_windowTime (hlen i).1, le_div_iff₀ (hlen i).1]
          linarith [ho i _ rfl]
        rw [key u, key u₀]
      · have hθ := windowTime_mem (hlen' i).1
          ((mem_windowSet (by linarith [(hlen' i).2.1])).2 ⟨ht, hd⟩)
        have key : ∀ u, E u (loc' i).1 t = tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
            ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map (fun x : EuclideanHalfSpace 2 => φ (-x.1)) f)
            (legGerm (line' i) (depth (loc' i).2 (windowTime (loc' i).2 (δ' i) t))) := fun u => by
          have h1 := (hK u st₀).leg' i _ hθ
          rw [edgeTime_windowTime (hlen' i).1] at h1
          refine h1.trans (IsBase.pieceCurve_germ (hK u st₀).tangle' hθ ?_)
          rw [depth_windowTime (hlen' i).1, le_div_iff₀ (hlen' i).1]
          linarith [ho' i _ rfl]
        rw [key u, key u₀]
    · refine windowCut_congr (hdata u₀) (hp u₀) (hp u) ht ?_
      have hTm := domain_eq_drawnDomain (pieceIndex rC rE p).1 ▸
        ((hdata u₀).piece_subset _ _).trans (IsCrossingData.times_subset _)
          (image_affineTime ((hdata u₀).times_lt _ (pieceIndex rC rE p).2) ▸
            mem_image_of_mem _ ht)
      refine eventually_strandCurve_eq (hW u₀ st₀) (hagree u u₀) ?_
      by_contra haw
      obtain ⟨i, hi, m, hm, hlt, heq⟩ :=
        exists_window_of_not_isAwayTime (hW u₀ st₀) (hp u₀) hTm (by norm_num) haw
      set T₁ := affineTime (times s₀ τC τE _ (pieceIndex rC rE p).2.castSucc)
        (times s₀ τC τE _ (pieceIndex rC rE p).2.succ) t
      have hpt : (E u₀ p t).proj = drawnCurve (c u₀) (e u₀) (κ i) (T₁ + m) := by
        rw [← proj_strandCurve, ← heq, proj_strandCurve]
        show (CutCurve.curve _ _ _ _).proj = _
        rw [curve_eq_strandCurve, proj_strandCurve]
      have hd0 := abs_pos.2 ((hW u₀ st₀).ne_zero i)
      obtain ⟨x, hx⟩ : ∃ x, d i * x = T₁ + m - τ i :=
        ⟨(T₁ + m - τ i) / d i, mul_div_cancel₀ _ ((hW u₀ st₀).ne_zero i)⟩
      have hx4 : |x| < 4 := by
        rw [← hx, abs_mul] at hlt
        nlinarith
      rw [abs_lt] at hx4
      have hA0 : (endFrame (E u₀) (loc i)).proj = drawnCurve (c u₀) (e u₀) (κ i) (τ i) :=
        IsWindowStrands.proj_endFrame_windowCut (hp u₀) (hloc i)
      have hA0' : (endFrame (E u₀) (loc' i)).proj = drawnCurve (c u₀) (e u₀) (κ i) (τ i) :=
        IsWindowStrands.proj_endFrame_windowCut (hp u₀) (hloc' i)
      have hcut := (hK u₀ st₀).cut
      have hne : ∀ {b : Bool} {t' : ℝ}, depth b t' < 1 → t' ≠ endTime (!b) := by
        rintro b t' hd rfl
        cases b <;> simp [depth, endTime] at hd
      rcases le_total 0 x with hx0 | hx0
      · obtain ⟨θ, hθ, hθd⟩ := exists_depth_eq (sideEnd (d i)) (r := x / 4)
          ⟨by linarith, by linarith⟩
        have hdd : depth (loc i).2 (edgeTime (loc i).2 (δ i) θ) ≤ δ i := by
          rw [depth_edgeTime, (hloc i).dir, hθd]
          nlinarith [(hlen i).1]
        have heq' : (E u₀ p t).proj = (E u₀ (loc i).1 (edgeTime (loc i).2 (δ i) θ)).proj := by
          rw [show E u₀ (loc i).1 (edgeTime (loc i).2 (δ i) θ) = _ from (hK u₀ st₀).leg i θ hθ,
            ← (hW u₀ st₀).strand i θ hθ, hθd, hpt]
          congr 1
          linarith
        rcases hcut.eq_or_eq_endTime ((hK u₀ st₀).loc_ne i i) (hA0.trans hA0'.symm)
            (by rw [hA0]; exact (hW u₀ st₀).mem_wall i) ht
            ((mem_windowSet (by linarith [(hlen i).2.1])).1 (edgeTime_mem (hlen i).1 hθ)).1
            (hne (by linarith [(hlen i).2.1])) heq' with ⟨h1, rfl⟩ | ⟨-, h1, rfl⟩
        · exact hnear ⟨i, .inl ⟨h1.symm, hdd⟩⟩
        · exact hnear ⟨i, .inr ⟨h1.symm, by rw [depth_endTime]; exact (hlen' i).1.le⟩⟩
      · obtain ⟨θ, hθ, hθd⟩ := exists_depth_eq (!sideEnd (d i)) (r := -x / 4)
          ⟨by linarith, by linarith⟩
        have hdd : depth (loc' i).2 (edgeTime (loc' i).2 (δ' i) θ) ≤ δ' i := by
          rw [depth_edgeTime, (hloc' i).dir, hθd]
          nlinarith [(hlen' i).1]
        have heq' : (E u₀ p t).proj = (E u₀ (loc' i).1 (edgeTime (loc' i).2 (δ' i) θ)).proj := by
          rw [show E u₀ (loc' i).1 (edgeTime (loc' i).2 (δ' i) θ) = _ from
            (hK u₀ st₀).leg' i θ hθ, ← (hW u₀ st₀).strand' i θ hθ, hθd, hpt]
          congr 1
          linarith
        rcases hcut.eq_or_eq_endTime ((hK u₀ st₀).loc_ne i i).symm (hA0'.trans hA0.symm)
            (by rw [hA0']; exact (hW u₀ st₀).mem_wall i) ht
            ((mem_windowSet (by linarith [(hlen' i).2.1])).1 (edgeTime_mem (hlen' i).1 hθ)).1
            (hne (by linarith [(hlen' i).2.1])) heq' with ⟨h1, rfl⟩ | ⟨-, h1, rfl⟩
        · exact hnear ⟨i, .inr ⟨h1.symm, hdd⟩⟩
        · exact hnear ⟨i, .inl ⟨h1.symm, by rw [depth_endTime]; exact (hlen i).1.le⟩⟩
  -- the circles without crossings agree everywhere
  have hfree : ∀ u, freeCircles rC (c u) = freeCircles rC (c u₀) := fun u => funext fun i =>
    funext fun t => by
      refine hagree u u₀ (Sum.inl _) t (mem_univ t) fun l hl _ _ => ?_
      exfalso
      obtain ⟨x, hx⟩ := exists_isWindowEnd (hdata u₀) (hp u₀)
        ((hW u₀ st₀).mem_drawnDomain l) ((hW u₀ st₀).mem_wall l) false
      have h3 := hx.index
      rw [← hl] at h3
      rcases hβ : (pieceIndex rC rE x.1).1 with j | i'
      · rw [hβ] at h3
        exact Sum.inr_ne_inl h3
      · rw [hβ] at h3
        exact i'.2 (Sum.inl_injective h3 ▸
          ((Fintype.equivFin {i : Fin nC // rC i = 0}).symm i).2)
  -- the crossings outside the window
  set P := fun u i => drawnCurve (c u) (e u) (κ i) (τ i) with hPdef
  set R := (W u₀).crossings A \ range (P u₀)
  have hPmem : ∀ u i, P u i ∈ (W u).crossings A := fun u i => by
    refine ⟨?_, (hW u st₀).mem_wall i⟩
    show P u i ∈ Sigma.fst '' (W u).frames
    rw [hf, SLnCut.mem_fst_webFrames_iff]
    have hm := (hW u st₀).mem_drawnDomain i
    show (∃ _ _, _) ∨ _
    simp only [hPdef]
    generalize κ i = κ₁ at hm ⊢
    rcases κ₁ with a | a
    · exact .inl ⟨a, _, rfl⟩
    · exact .inr ⟨a, _, hm, rfl⟩
  have hcross : ∀ u p, p ∈ (W u).crossings A ↔ ∃ κ', ∃ t ∈ drawnDomain κ',
      drawnCurve (c u) (e u) κ' t = p ∧ p.1 ∈ A := fun u p => by
    show (p ∈ Sigma.fst '' (W u).frames ∧ _) ↔ _
    rw [hf, SLnCut.mem_fst_webFrames_iff]
    constructor
    · rintro ⟨⟨i, t, h⟩ | ⟨j, t, ht, h⟩, hA⟩
      exacts [⟨.inl i, t, mem_univ t, h, hA⟩, ⟨.inr j, t, ht, h, hA⟩]
    · rintro ⟨κ', t, ht, h, hA⟩
      rcases κ' with i | j
      exacts [⟨.inl ⟨i, t, h⟩, hA⟩, ⟨.inr ⟨j, t, ht, h⟩, hA⟩]
  have hR : ∀ u, (W u).crossings A = R ∪ range (P u) ∧ ∀ i, P u i ∉ R := by
    have step : ∀ u u' p, p ∈ (W u).crossings A → p ∉ range (P u) →
        p ∈ (W u').crossings A ∧ p ∉ range (P u') := by
      intro u u' p hp' hP'
      obtain ⟨κ', t, ht, rfl, hA⟩ := (hcross u p).1 hp'
      have haw : IsAwayTime κ τ d 3 κ' t := by
        by_contra hn'
        obtain ⟨i, hi, m, hm, hlt, heq⟩ :=
          exists_window_of_not_isAwayTime (hW u st₀) (hp u) ht (by norm_num) hn'
        rw [← proj_strandCurve, heq, proj_strandCurve] at hA
        have htm := (hW u st₀).eq_of_mem i _ (by linarith [abs_nonneg (d i)]) hA
        refine hP' ⟨i, ?_⟩
        show drawnCurve _ _ _ _ = _
        rw [← htm, ← proj_strandCurve, ← heq, proj_strandCurve]
      have heq : drawnCurve (c u) (e u) κ' t = drawnCurve (c u') (e u') κ' t := by
        rw [← proj_strandCurve, hagree u u' κ' t ht haw, proj_strandCurve]
      refine ⟨(hcross u' _).2 ⟨κ', t, ht, heq.symm, hA⟩, fun ⟨i, hi⟩ => ?_⟩
      obtain ⟨rfl, m, hm⟩ := exists_shift_of_drawnCurve_eq (hp u') (hT u').end_notMem ht
        ((hW u' st₀).mem_drawnDomain i) ((hW u' st₀).mem_wall i) (heq.symm.trans hi.symm)
      have h3 := haw i rfl m (hm ▸ (hW u' st₀).mem_drawnDomain i)
      rw [hm, sub_self, abs_zero] at h3
      nlinarith [abs_pos.2 ((hW u st₀).ne_zero i)]
    refine fun u => ⟨Set.ext fun p => ⟨fun hp' => ?_, ?_⟩, fun i hi => ?_⟩
    · by_cases hP' : p ∈ range (P u)
      exacts [.inr hP', .inl (step u u₀ p hp' hP')]
    · rintro (⟨h1, h2⟩ | ⟨i, rfl⟩)
      exacts [(step u₀ u p h1 h2).1, hPmem u i]
    · exact (step u₀ u _ hi.1 hi.2).2 ⟨i, rfl⟩
  have hRfin : R.Finite := ((hT u₀).finite_points (hp u₀) hc.isClosed_wall).subset
    fun p hp' => ⟨by rw [← hf]; exact hp'.1.1, hp'.1.2⟩
  -- the states of the other ends
  set s : Fin (pieceNumber rC rE) → Bool → Fin n := fun j b =>
    if hl : ∃ l, Prod.map pr id (endFrame e₀ (j, b)).proj ∈ (W u₀).states l then hl.choose
      else ⟨0, hn⟩
  refine ⟨ψ₁, ψ₂, _, _, loc, loc', δ, δ', c₀, e₀, s, R, hRfin, h₁, h₂, fun i => (hloc i).dir,
    fun i => (hloc' i).dir, hD, fun u hT₁ hT₂ G _ g => ?_⟩
  have := hRfin.to_subtype
  have hee' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, IsOuterTime loc δ j t → IsOuterTime loc' δ' j t →
      E u j t = tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (Prod.map pr (id : ℝ → ℝ)) (e₀ j t) := fun j t ht ho ho' =>
    (hout u j t ht ho ho').trans (hee j t ht).symm
  have hEf : (W u).frames = webFrames (freeCircles rC (c u)) (E u) := by
    rw [hf]
    exact ((hW u st₀).webFrames_windowCut (hdata u) (hp u)).symm
  have houter : ∀ (l : Fin k → Fin (pieceNumber rC rE) × Bool) (δl : Fin k → ℝ),
      (∀ i, δl i ≤ 4 / 9) → ∀ y : Fin (pieceNumber rC rE) × Bool, (∀ i, l i ≠ y) →
        IsOuterTime l δl y.1 (endTime y.2) := by
    intro l δl hl y hy i b hb
    have hne : b ≠ y.2 := fun h => hy i (hb.trans (by rw [h]))
    have h1 : depth b (endTime y.2) = 1 := by
      revert hne
      cases b <;> cases y.2 <;> simp [depth, endTime]
    linarith [hl i]
  have hdown : ∀ y : Fin (pieceNumber rC rE) × Bool, (∀ i, loc i ≠ y) → (∀ i, loc' i ≠ y) →
      Prod.map pr id (endFrame e₀ y).proj = (endFrame (E u) y).proj := fun y hy hy' =>
    (congrArg Bundle.TotalSpace.proj (hee' y.1 _ (endTime_mem y.2)
      (houter loc δ (fun i => (hlen i).2.1) y hy)
      (houter loc' δ' (fun i => (hlen' i).2.1) y hy'))).symm
  refine hD.finsum_lifts_eq_sum_plugTwo (T := T u) (T' := T' u) (e := E u) hc hn hT₁ hT₂
    (hK u st₀).cut (fun i t => (hcc i t).trans (by rw [hfree u]))
    (fun st J t ht => hD.tangentMap_plugEdge_eq hc.contMDiff h₁ h₂ (hT₁ st) (hT₂ st) hee'
      (hK u st).leg (fun a => a.elim0) (hK u st).leg' (fun a => a.elim0) J ht)
    hEf (by rw [hv]; exact (IsWindowStrands.webVertices_windowCut (hdata u) (hp u) (hT u)).symm)
    s (fun y hy hy' hb => ?_) (P := P u) (hR u).1 (hR u).2
    (fun i i' h => (hW u st₀).eq_of_drawnCurve_eq hφA h) (fun y hy hy' hi => ?_)
    (fun st z hz hz0 => ?_) (fun st z hz hz0 => ?_) g
  · have hd := hdown y hy hy'
    obtain ⟨l, hl, -⟩ := (W u).existsUnique_states (p := (endFrame (E u) y).proj)
      (FramedWeb.endFrame_mem_carrier hEf y) (by rw [← hd]; exact hb)
    have hex : ∃ l, Prod.map pr id (endFrame e₀ (y.1, y.2)).proj ∈ (W u₀).states l :=
      ⟨l, by rw [hd, hst u₀ u]; exact hl⟩
    rw [hst u u₀]
    simp only [s, dif_pos hex]
    exact hex.choose_spec
  · obtain ⟨i, hi⟩ := hi
    have hd := hdown y hy hy'
    have h1 : (endFrame (E u) (loc i)).proj = P u i :=
      IsWindowStrands.proj_endFrame_windowCut (hp u) (hloc i)
    have h1' : (endFrame (E u) (loc' i)).proj = P u i :=
      IsWindowStrands.proj_endFrame_windowCut (hp u) (hloc' i)
    obtain ⟨w, -, hw, -⟩ := (hK u st₀).cut.partner (loc i) (by
      rw [h1]; exact (hW u st₀).mem_wall i)
    obtain rfl : loc' i = w := ((hw (loc' i)).1 (h1'.trans h1.symm)).resolve_left
      ((hK u st₀).loc_ne i i).symm
    rcases (hw y).1 (hd.symm.trans (hi.symm.trans h1.symm)) with h | h
    exacts [hy i h.symm, hy' i h.symm]
  · obtain ⟨i | a, b⟩ := z
    · obtain rfl : b = (loc i).2 := hz
      refine ⟨i, ?_, by rw [(hloc i).dir]; exact hstate u st i⟩
      rw [map_wallChart_apply h₁, (hloc i).dir]
      have h0 := (hW u st).strand i _ (endTime_mem (sideEnd (d i)))
      rw [depth_endTime, mul_zero, mul_zero, add_zero] at h0
      exact h0.symm
    · exact a.elim0
  · obtain ⟨i | a, b⟩ := z
    · obtain rfl : b = (loc' i).2 := hz
      refine ⟨i, ?_, by rw [(hloc' i).dir]; exact hstate' u st i⟩
      rw [map_wallChart_apply h₂, (hloc' i).dir]
      have h0 := (hW u st).strand' i _ (endTime_mem (!sideEnd (d i)))
      rw [depth_endTime, mul_zero, mul_zero, sub_zero] at h0
      exact h0.symm
    · exact a.elim0

end Sum

end WallTangle

end Skein
