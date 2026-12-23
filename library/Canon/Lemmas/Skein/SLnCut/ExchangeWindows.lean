import Canon.Lemmas.Skein.SLnCut.ExchangeBox
import Canon.Lemmas.Skein.SLnCut.WindowPieces

/-!
# The windows of an exchange

Let two straight crossings of one height lie on the wall and let all other crossings have other
heights.  If the box is small, then either way of raising and lowering the two crossings gives a
drawing which in the box consists of two strands across the cut, following level legs.

## Main definitions

* `Skein.SLnCut.IsExchangePosition`: two straight crossings of one height over the wall.

## Main results

* `Skein.SLnCut.IsExchangePosition.exists_isWindowStrands`: the windows of the two sides.
* `Skein.SLnCut.IsExchangePosition.raisedPair_outside`: the two sides agree away from the windows.
-/

open scoped Manifold ContDiff Topology
open Set Filter Bundle

noncomputable section

namespace Skein.SLnCut

open Fibred KRel WallTangle WebPicture

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n nC nE : ℕ} {o : Manifold.Orientation (𝓡∂ 2) S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → S × ℝ}
  {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} {κ κ' : Fin nC ⊕ Fin nE}
  {t t' ρ ρ' k k' lam : ℝ} {N N' : Set (S × ℝ)} {p q : Coords} {L : Set Coords}

/-- The web has two straight crossings `p`, `q` of one height on the wall of the chart, and its
points over the wall are the points `ψ x`, `x ∈ L`, of which the others have other heights. -/
structure IsExchangePosition (n : ℕ) (A : Set S) (ψ : Coords → S × ℝ)
    (c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (κ κ' : Fin nC ⊕ Fin nE)
    (t t' ρ ρ' : ℝ) (N N' : Set (S × ℝ)) (p q : Coords) (k k' : ℝ) (L : Set Coords) : Prop where
  /-- It is a web. -/
  isWebParam : IsWebParam n c e
  /-- The window of the first crossing. -/
  fst : IsStraightWindow ψ c e κ t ρ N p k
  /-- The window of the second crossing. -/
  snd : IsStraightWindow ψ c e κ' t' ρ' N' q k'
  /-- The windows are open. -/
  isOpen : IsOpen N ∧ IsOpen N'
  /-- The windows are apart. -/
  disjoint : Disjoint N N'
  /-- The first crossing is on the wall. -/
  fst_zero : p 0 = 0
  /-- The second crossing is on the wall. -/
  snd_zero : q 0 = 0
  /-- The first crossing is before the second. -/
  lt : p 1 < q 1
  /-- They have one height. -/
  height_eq : p 2 = q 2
  /-- There are finitely many crossings. -/
  finite : L.Finite
  /-- The first is a crossing. -/
  fst_mem : p ∈ L
  /-- The second is a crossing. -/
  snd_mem : q ∈ L
  /-- The points over the wall are the crossings. -/
  overWall : ∀ κ₁, ∀ r ∈ strandTimes κ₁, (strandCurve c e κ₁ r).proj.1 ∈ A →
    ∃ x ∈ L, (strandCurve c e κ₁ r).proj = ψ x
  /-- The others have other heights. -/
  others : ∀ x ∈ L, x ≠ p → x ≠ q → x 2 ≠ p 2

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The drawn curve is the projection of the framed strand. -/
theorem drawnCurve_eq_proj (c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (κ : Fin nC ⊕ Fin nE)
    (r : ℝ) : drawnCurve c e κ r = (strandCurve c e κ r).proj := by
  cases κ <;> rfl

/-- In a wall chart the wall is where the first coordinate vanishes. -/
theorem mem_wall_iff_zero (hψ : IsWallChart o A ch ψ) (x : Coords) : (ψ x).1 ∈ A ↔ x 0 = 0 := by
  rw [hψ.mem_wall_iff _ (hψ.isFibreChart.proj_mem_source _), hψ.isFibreChart.chart_proj]
  simp

namespace IsExchangePosition

variable (h : IsExchangePosition n A ψ c e κ κ' t t' ρ ρ' N N' p q k k' L) {g : ℝ → ℝ} {σ : ℝ}
  (hψ : IsWallChart o A ch ψ) (hlam : 0 < lam) (hR : 3 * lam / |k| < ρ)
  (hR' : 3 * lam / |k'| < ρ') (hg0 : g 0 = 0) (hg1 : deriv g 0 = 1)

include h hψ hR in
/-- The second window is apart from the changed times of the first crossing. -/
theorem le_abs_offset {s : ℝ} (hs : |s| < ρ') (hκ : κ' = κ) :
    3 * lam / |k| ≤ |strandOffset κ t (t' + s)| := by
  subst hκ
  by_contra hlt
  rw [not_le] at hlt
  have h1 := h.fst.straight _ (hlt.trans hR)
  rw [IsStrandWindow.curve_eq_add_offset h.isWebParam, h.snd.straight s hs] at h1
  have h2 := hψ.isFibreChart.injective (congrArg TotalSpace.proj h1)
  exact h.lt.ne (by simpa using (congrArg (fun v : Coords => v 1) h2).symm)

include h hψ hlam hR hR' hg0 hg1 in
/-- The raised strands in their windows. -/
theorem raisedPair_window :
    (∀ s, |s| < ρ → strandCurve (raisedPairCircles ψ c κ κ' t t' p q k k' lam g σ)
        (raisedPairEdges ψ e κ κ' t t' p q k k' lam g σ) κ (t + s) =
          raisedStrand ψ p k lam g (-σ) s) ∧
      ∀ s, |s| < ρ' → strandCurve (raisedPairCircles ψ c κ κ' t t' p q k k' lam g σ)
        (raisedPairEdges ψ e κ κ' t t' p q k k' lam g σ) κ' (t' + s) =
          raisedStrand ψ q k' lam g σ s := by
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩ <;>
    rw [raisedPairCircles, raisedPairEdges, strandCurve_splice]
  · have hoff : strandOffset κ t (t + s) = s :=
      strandOffset_add (hs.trans h.fst.window.lt_half)
    have hinner : spliceCurve (strandCurve c e κ) (raisedStrand ψ p k lam g (-σ))
        (strandOffset κ t) (3 * lam / |k|) (t + s) = raisedStrand ψ p k lam g (-σ) s := by
      unfold spliceCurve
      split_ifs with hlt
      · rw [hoff]
      · rw [h.fst.straight s hs, raisedStrand_of_le hg0 hg1 hlam h.fst.ne_zero
          (by rwa [not_lt, hoff] at hlt)]
    by_cases hκ : κ = κ'
    · subst hκ
      have hle : 3 * lam / |k'| ≤ |strandOffset κ t' (t + s)| := by
        by_contra hlt
        rw [not_le] at hlt
        have h1 := h.snd.straight _ (hlt.trans hR')
        rw [IsStrandWindow.curve_eq_add_offset h.isWebParam, h.fst.straight s hs] at h1
        have h2 := hψ.isFibreChart.injective (congrArg TotalSpace.proj h1)
        exact h.lt.ne (by simpa using congrArg (fun v : Coords => v 1) h2)
      rw [if_pos rfl]
      refine (if_neg (not_lt.2 hle)).trans ?_
      rw [strandCurve_splice, if_pos rfl]
      exact hinner
    · rw [if_neg hκ, strandCurve_splice, if_pos rfl]
      exact hinner
  · have hoff : strandOffset κ' t' (t' + s) = s :=
      strandOffset_add (hs.trans h.snd.window.lt_half)
    rw [if_pos rfl]
    unfold spliceCurve
    split_ifs with hlt
    · rw [hoff]
    · rw [raisedStrand_of_le hg0 hg1 hlam h.snd.ne_zero (by rwa [not_lt, hoff] at hlt),
        ← h.snd.straight s hs, strandCurve_splice]
      split_ifs with hκ
      · obtain rfl := hκ
        exact if_neg (not_lt.2 (h.le_abs_offset hψ hR hs rfl))
      · rfl

omit hψ hlam hg0 hg1 hR hR' [IsManifold (𝓡∂ 2) ∞ S] in
/-- Away from the windows the raised pair is the web. -/
theorem raisedPair_outside {κ₁ : Fin nC ⊕ Fin nE} {r : ℝ}
    (h1 : κ₁ = κ → 3 * lam / |k| ≤ |strandOffset κ t r|)
    (h2 : κ₁ = κ' → 3 * lam / |k'| ≤ |strandOffset κ' t' r|) :
    strandCurve (raisedPairCircles ψ c κ κ' t t' p q k k' lam g σ)
      (raisedPairEdges ψ e κ κ' t t' p q k k' lam g σ) κ₁ r = strandCurve c e κ₁ r := by
  rw [raisedPairCircles, raisedPairEdges, strandCurve_splice]
  by_cases hq : κ₁ = κ'
  · subst hq
    rw [if_pos rfl]
    refine (if_neg (not_lt.2 (h2 rfl))).trans ?_
    rw [strandCurve_splice]
    split_ifs with hp
    · subst hp
      exact if_neg (not_lt.2 (h1 rfl))
    · rfl
  · rw [if_neg hq, strandCurve_splice]
    split_ifs with hp
    · subst hp
      exact if_neg (not_lt.2 (h1 rfl))
    · rfl

omit hlam hR hR' hg0 hg1
include h hψ

omit hψ in
/-- **Small boxes**: near the segment of the wall through the box the web is in the two windows,
and the other crossings have heights outside. -/
theorem exists_bound [T2Space S] (hψ : IsWallChart o A ch ψ) :
    ∃ B > 0, ∀ κ₁, ∀ r ∈ strandTimes κ₁, ∀ x : Coords, (strandCurve c e κ₁ r).proj = ψ x →
      (|x 0| < B → |x 1 - (p 1 + q 1) / 2| ≤ 3 * ((q 1 - p 1) / 2) → |x 2 - p 2| < B →
        ψ x ∈ N ∪ N') ∧
      ((ψ x).1 ∈ A → |x 2 - p 2| < B → ψ x ∈ N ∪ N') := by
  have hF := hψ.isFibreChart
  set P : Set (S × ℝ) := Sigma.fst '' webFrames c e
  have hmem : ∀ κ₁, ∀ r ∈ strandTimes κ₁, (strandCurve c e κ₁ r).proj ∈ P := by
    rintro (i | j) r hr
    exacts [mem_fst_webFrames_iff.2 (.inl ⟨i, r, rfl⟩),
      mem_fst_webFrames_iff.2 (.inr ⟨j, r, hr, rfl⟩)]
  set Q : Set (S × ℝ) := P \ (N ∪ N')
  have hQ : IsClosed Q :=
    ((isCompact_fst_webFrames h.isWebParam).diff (h.isOpen.1.union h.isOpen.2)).isClosed
  set J : Set ℝ := Icc ((p 1 + q 1) / 2 - 3 * ((q 1 - p 1) / 2))
    ((p 1 + q 1) / 2 + 3 * ((q 1 - p 1) / 2))
  have hopen : IsOpen {z : ℝ × ℝ × ℝ | ψ !₂[z.2.1, z.1, z.2.2] ∉ Q} :=
    hQ.isOpen_compl.preimage (hF.contMDiff.continuous.comp (by fun_prop))
  have hsub : J ×ˢ ({((0 : ℝ), p 2)} : Set (ℝ × ℝ)) ⊆ {z | ψ !₂[z.2.1, z.1, z.2.2] ∉ Q} := by
    rintro ⟨y, ⟨_, _⟩⟩ ⟨-, hz⟩ ⟨hP, hN⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_singleton_iff.1 hz)
    have hA : (ψ !₂[0, y, p 2]).1 ∈ A := (mem_wall_iff_zero hψ _).2 (by simp)
    have hex : ∃ x ∈ L, ψ !₂[0, y, p 2] = ψ x := by
      rcases mem_fst_webFrames_iff.1 hP with ⟨i, r, hr⟩ | ⟨j, r, hr, hjr⟩
      · obtain ⟨x, hx, hxr⟩ := h.overWall (.inl i) r (mem_univ r) (by
          show (c i r).proj.1 ∈ A
          rw [hr]
          exact hA)
        exact ⟨x, hx, hr ▸ hxr⟩
      · obtain ⟨x, hx, hxr⟩ := h.overWall (.inr j) r hr (by
          show (e j r).proj.1 ∈ A
          rw [hjr]
          exact hA)
        exact ⟨x, hx, hjr ▸ hxr⟩
    obtain ⟨x, hx, hxx⟩ := hex
    have hx2 : x 2 = p 2 := by
      have := congrArg (fun v : Coords => v 2) (hF.injective hxx)
      simpa using this.symm
    refine hN ?_
    rw [hxx]
    by_cases hxp : x = p
    · exact .inl (hxp ▸ h.fst.mem)
    by_cases hxq : x = q
    · exact .inr (hxq ▸ h.snd.mem)
    exact absurd hx2 (h.others x hx hxp hxq)
  obtain ⟨u, v, -, hv, hu, hzv, huv⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hopen hsub
  obtain ⟨B₁, hB₁, hball⟩ := Metric.isOpen_iff.1 hv _ (hzv (mem_singleton _))
  have hfin : ((fun x : Coords => x 2) '' (L \ {p, q})).Finite := h.finite.sdiff.image _
  have hnot : p 2 ∉ (fun x : Coords => x 2) '' (L \ {p, q}) := by
    rintro ⟨x, ⟨hx, hne⟩, hxp⟩
    exact h.others x hx (fun h => hne (.inl h)) (fun h => hne (.inr h)) hxp
  obtain ⟨B₂, hB₂, hball₂⟩ := Metric.mem_nhds_iff.1 (hfin.isClosed.isOpen_compl.mem_nhds hnot)
  refine ⟨min B₁ B₂, lt_min hB₁ hB₂, fun κ₁ r hr x hx => ⟨fun h0 h1 h2 => ?_, fun hA h2 => ?_⟩⟩
  · by_contra hN
    refine huv (show (x 1, (x 0, x 2)) ∈ u ×ˢ v from ⟨hu ⟨?_, ?_⟩, hball ?_⟩) ?_
    · linarith [(abs_le.1 h1).1]
    · linarith [(abs_le.1 h1).2]
    · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero]
      exact ⟨(lt_min_iff.1 h0).1, (lt_min_iff.1 h2).1⟩
    · have hxx : (!₂[x 0, x 1, x 2] : Coords) = x := by
        ext l
        fin_cases l <;> simp
      show ψ !₂[x 0, x 1, x 2] ∈ Q
      rw [hxx]
      exact ⟨hx ▸ hmem κ₁ r hr, hN⟩
  · obtain ⟨z, hz, hzx⟩ := h.overWall κ₁ r hr (by rw [hx]; exact hA)
    have hzx' : x = z := hF.injective (hx.symm.trans hzx)
    subst hzx'
    by_cases hxp : x = p
    · exact .inl (hxp ▸ h.fst.mem)
    by_cases hxq : x = q
    · exact .inr (hxq ▸ h.snd.mem)
    exact absurd (hball₂ (by rw [Metric.mem_ball, Real.dist_eq]; exact (lt_min_iff.1 h2).2))
      (not_not.2 ⟨x, ⟨hz, fun h => h.elim hxp hxq⟩, rfl⟩)

omit hψ in
/-- **The windows of the two sides of an exchange**, for small boxes. -/
theorem exists_isWindowStrands [T2Space S] (hψ : IsWallChart o A ch ψ) :
    ∃ B > 0, ∀ C ∈ Ioo 0 B, ∀ lam ∈ Ioo 0 B, 9 * |lam / k| < ρ ∧ 9 * |lam / k'| < ρ' ∧
      ∀ σ : ℝ, |σ| = 1 → ∀ st : Fin 2 → Fin n,
        IsWindowStrands A (exchangeDisc ch p q lam) (exchangeHeight (heightShift C) (p 2))
          (raisedPairCircles ψ c κ κ' t t' p q k k' lam (heightShift C) σ)
          (raisedPairEdges ψ e κ κ' t t' p q k k' lam (heightShift C) σ)
          ![κ, κ'] ![t, t'] ![lam / k, lam / k'] ![1, 1] ![-1, 1] ![1, -1]
          (levelTangle (fun i => sideEnd (![lam / k, lam / k'] i)) ![-1, 1] ![-1, 1] ![-σ, σ] st)
          (levelTangle (fun i => !sideEnd (![lam / k, lam / k'] i)) ![1, -1] ![1, -1] ![-σ, σ]
            st) := by
  obtain ⟨B₀, hB₀, hbox⟩ := h.exists_bound hψ
  have hF := hψ.isFibreChart
  set B := min (B₀ / 4) (min (ρ * |k| / 10) (ρ' * |k'| / 10))
  have hk := abs_pos.2 h.fst.ne_zero
  have hk' := abs_pos.2 h.snd.ne_zero
  have hB : 0 < B := lt_min (by linarith) (lt_min (by have := mul_pos h.fst.pos hk; linarith)
    (by have := mul_pos h.snd.pos hk'; linarith))
  refine ⟨B, hB, fun C hC lam hlam => ?_⟩
  simp only [B, mem_Ioo, lt_min_iff] at hC hlam
  obtain ⟨hC0, hCB, -, -⟩ := hC
  obtain ⟨hlam, hlB, hlρ, hlρ'⟩ := hlam
  have h9 : 9 * |lam / k| < ρ := by
    rw [abs_div, abs_of_pos hlam, mul_div_assoc', div_lt_iff₀ hk]
    linarith
  have h9' : 9 * |lam / k'| < ρ' := by
    rw [abs_div, abs_of_pos hlam, mul_div_assoc', div_lt_iff₀ hk']
    linarith
  refine ⟨h9, h9', fun σ hσ st => ?_⟩
  have hR : 3 * lam / |k| < ρ := by
    rw [div_lt_iff₀ hk]
    linarith
  have hR' : 3 * lam / |k'| < ρ' := by
    rw [div_lt_iff₀ hk']
    linarith
  set g := heightShift C
  have hg : ContDiff ℝ ∞ g := contDiff_heightShift
  have hgb : ∀ z, |g z| < B₀ := fun z =>
    (abs_heightShift_lt hC0 z).trans_le (by nlinarith [Real.pi_le_four])
  obtain ⟨hwp, hwq⟩ := h.raisedPair_window hψ hlam hR hR' (g := g) (σ := σ) heightShift_zero
    (deriv_heightShift_zero hC0.ne')
  set c' := raisedPairCircles ψ c κ κ' t t' p q k k' lam g σ
  set e' := raisedPairEdges ψ e κ κ' t t' p q k k' lam g σ
  set d : Fin 2 → ℝ := ![lam / k, lam / k']
  set r : Fin 2 → Coords := ![p, q]
  set m : Fin 2 → ℝ := ![k, k']
  set τ : Fin 2 → ℝ := ![-σ, σ]
  set T : Fin 2 → ℝ := ![t, t']
  set K : Fin 2 → Fin nC ⊕ Fin nE := ![κ, κ']
  set P : Fin 2 → ℝ := ![ρ, ρ']
  have hwin : ∀ i s, |s| < P i → strandCurve c' e' (K i) (T i + s) =
      raisedStrand ψ (r i) (m i) lam g (τ i) s := by
    intro i
    fin_cases i
    exacts [hwp, hwq]
  have hd9 : ∀ i, 9 * |d i| < P i := by
    intro i
    fin_cases i
    exacts [h9, h9']
  have hm : ∀ i, m i ≠ 0 := by
    intro i
    fin_cases i
    exacts [h.fst.ne_zero, h.snd.ne_zero]
  have hdm : ∀ i, d i = lam / m i := by
    intro i
    fin_cases i <;> rfl
  have hr0 : ∀ i, r i 0 = 0 := by
    intro i
    fin_cases i
    exacts [h.fst_zero, h.snd_zero]
  have hdist : ∀ i j, i ≠ j → τ i ≠ τ j := by
    intro i j hij
    have : σ ≠ 0 := fun h0 => by simp [h0] at hσ
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
    · show -σ ≠ σ
      intro hh
      exact this (by linarith)
    · show σ ≠ -σ
      intro hh
      exact this (by linarith)
  have htan : ∀ (sd : Fin 2 → Bool) (l : Fin 2 → ℝ), (∀ i, |l i| = 1) → Function.Injective l →
      IsTangle sd l (levelTangle sd l l τ st) := fun sd l hl hinj =>
    isTangle_staged (fun _ => contDiff_const) (fun _ => contDiff_const)
      (fun i => by rw [hl i]; norm_num) (fun i _ _ => by rw [hl i]; norm_num)
      (fun i _ _ => by
        have : |τ i| = 1 := by fin_cases i <;> simp [τ, hσ]
        rw [this]
        norm_num) hinj (fun i j hij => by_contra fun hne => hdist i j hne hij)
      fun i j hij _ _ => .inl (hdist i j hij)
  have hl : ∀ i, |(![-1, 1] : Fin 2 → ℝ) i| = 1 ∧ |(![1, -1] : Fin 2 → ℝ) i| = 1 := by
    intro i
    fin_cases i <;> simp
  -- a point of a leg is a point of the strand
  have hleg : ∀ (ε : ℝ), |ε| = 1 → ∀ (sd : Fin 2 → Bool) (l : Fin 2 → ℝ),
      (∀ i, r i 1 = (p 1 + q 1) / 2 + (q 1 - p 1) / 2 * (ε * l i)) → ∀ i, ∀ θ ∈ Icc (0 : ℝ) 1,
      pieceCurve (fun x : EuclideanHalfSpace 2 => exchangeDisc ch p q lam (ε • x.1))
        (exchangeHeight g (p 2)) (levelTangle sd l l τ st) (.inl i) θ =
        strandCurve c' e' (K i) (T i + ε * (d i * (4 * depth (sd i) θ))) := by
    intro ε hε sd l hy i θ hθ
    have hr2 : r i 2 = p 2 := by
      fin_cases i
      exacts [rfl, h.height_eq.symm]
    rw [pieceCurve_levelTangle hψ hlam h.lt hg hε (hm i) i (hr0 i) (hy i) hr2 hθ, hwin]
    · congr 1
      rw [hdm]
      ring
    · rw [abs_mul, hε, one_mul, abs_mul, abs_of_nonneg (a := 4 * _)
        (mul_nonneg (by norm_num) (depth_mem hθ).1)]
      have := (depth_mem (b := sd i) hθ).2
      nlinarith [hd9 i, abs_nonneg (d i)]
  have hy₁ : ∀ i, r i 1 = (p 1 + q 1) / 2 + (q 1 - p 1) / 2 * (1 * (![-1, 1] : Fin 2 → ℝ) i) := by
    intro i
    fin_cases i <;> simp [r] <;> ring
  have hy₂ : ∀ i, r i 1 =
      (p 1 + q 1) / 2 + (q 1 - p 1) / 2 * ((-1) * (![1, -1] : Fin 2 → ℝ) i) := by
    intro i
    fin_cases i <;> simp [r] <;> ring
  have hleg₁ := hleg 1 (by simp) (fun i => sideEnd (d i)) _ hy₁
  have hleg₂ := hleg (-1) (by simp) (fun i => !sideEnd (d i)) _ hy₂
  simp only [one_smul, one_mul] at hleg₁
  simp only [neg_one_smul, neg_one_mul, ← sub_eq_add_neg] at hleg₂
  -- points at times in the windows
  have hpt : ∀ i s, |s| < P i → ((strandCurve c' e' (K i) (T i + s)).proj.1 ∈ A ↔ s = 0) := by
    intro i s hs
    rw [hwin i s hs]
    refine (mem_wall_iff_zero hψ _).trans ?_
    simp [hr0, hm]
  have hz : ∀ i, |(0 : ℝ)| < P i := fun i => by
    rw [abs_zero]
    linarith [hd9 i, abs_nonneg (d i)]
  -- times outside the windows
  have hcase : ∀ κ₁, ∀ u ∈ strandTimes κ₁,
      (∃ i s, |s| < P i ∧ (strandCurve c' e' κ₁ u).proj =
        (strandCurve c' e' (K i) (T i + s)).proj) ∨
      (strandCurve c' e' κ₁ u = strandCurve c e κ₁ u ∧
        (strandCurve c e κ₁ u).proj ∉ N ∪ N') := by
    intro κ₁ u hu
    have hperiod : ∀ (κ₂ : Fin nC ⊕ Fin nE) (t₂ : ℝ),
        strandCurve c' e' κ₂ (t₂ + strandOffset κ₂ t₂ u) = strandCurve c' e' κ₂ u := by
      rintro (i | j) t₂
      · have hper : Function.Periodic (c' i) 1 := by
          intro z
          have hc : ∀ z, c i (z + 1) = c i z := (h.isWebParam.1 i).2.1
          simp only [c', raisedPairCircles, spliceCircles]
          split_ifs with h1 h2 <;> subst_vars <;> simp [spliceCurve, strandOffset_periodic, hc]
        show c' i (t₂ + (u - t₂ - round (u - t₂))) = c' i u
        have h1 := hper.sub_int_mul_eq (x := u) (round (u - t₂))
        rw [mul_one] at h1
        rw [← h1]
        congr 1
        ring
      · simp [strandCurve, strandOffset]
    by_cases h1 : κ₁ = κ ∧ |strandOffset κ t u| < ρ
    · obtain ⟨rfl, h1⟩ := h1
      exact .inl ⟨0, _, h1, (congrArg TotalSpace.proj (hperiod κ₁ t)).symm⟩
    by_cases h2 : κ₁ = κ' ∧ |strandOffset κ' t' u| < ρ'
    · obtain ⟨rfl, h2⟩ := h2
      exact .inl ⟨1, _, h2, (congrArg TotalSpace.proj (hperiod κ₁ t')).symm⟩
    refine .inr ⟨raisedPair_outside
      (fun hk => hR.le.trans (not_lt.1 fun hlt => h1 ⟨hk, hlt⟩))
      (fun hk => hR'.le.trans (not_lt.1 fun hlt => h2 ⟨hk, hlt⟩)), ?_⟩
    rintro (hN | hN)
    exacts [h1 (h.fst.window.only κ₁ u hu hN), h2 (h.snd.window.only κ₁ u hu hN)]
  have hcoords : ∀ (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ), |x 0| ≤ 3 → |x 1| ≤ 3 →
      |(!₂[lam * x 0, (p 1 + q 1) / 2 + (q 1 - p 1) / 2 * x 1, p 2 + g z] : Coords) 0| < B₀ ∧
      |(!₂[lam * x 0, (p 1 + q 1) / 2 + (q 1 - p 1) / 2 * x 1, p 2 + g z] : Coords) 1 -
        (p 1 + q 1) / 2| ≤ 3 * ((q 1 - p 1) / 2) ∧
      |(!₂[lam * x 0, (p 1 + q 1) / 2 + (q 1 - p 1) / 2 * x 1, p 2 + g z] : Coords) 2 - p 2| <
        B₀ := by
    intro x z h0 h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      add_sub_cancel_left, abs_mul, abs_of_pos hlam, abs_of_pos (half_pos (sub_pos.2 h.lt))]
    refine ⟨by nlinarith [abs_nonneg (x 0)], ?_, hgb z⟩
    nlinarith [half_pos (sub_pos.2 h.lt)]
  refine ⟨isHeightChange_exchangeHeight hg (deriv_heightShift_pos hC0.ne') _,
    htan _ _ (fun i => (hl i).1) (by intro i j; fin_cases i <;> fin_cases j <;> norm_num),
    htan _ _ (fun i => (hl i).2) (by intro i j; fin_cases i <;> fin_cases j <;> norm_num),
    fun i => ?_, fun i => by fin_cases i <;> norm_num, fun i => ?_, fun i => ?_,
    fun i u hu hA => ?_, fun i θ hθ => ?_, fun i θ hθ => ?_, fun i θ hθ => ?_, fun i θ hθ => ?_,
    fun κ₁ u hu z hz' he => ?_, fun κ₁ u hu hA _ hh => ?_⟩
  · exact (hdm i).symm ▸ div_ne_zero hlam.ne' (hm i)
  · intro u hu
    show u ∈ strandTimes (K i)
    have hsub : |u - T i| < P i := lt_of_le_of_lt (abs_le.2 ⟨by linarith [hu.1], by linarith
        [hu.2]⟩)
      (hd9 i)
    rw [show u = T i + (u - T i) by ring]
    fin_cases i
    exacts [(h.fst.window.mem_times hsub).1, (h.snd.window.mem_times hsub).1]
  · rw [drawnCurve_eq_proj, show T i = T i + 0 by ring]
    exact (hpt i 0 (hz i)).2 rfl
  · rw [drawnCurve_eq_proj, show u = T i + (u - T i) by ring] at hA
    linarith [(hpt i _ (hu.trans (hd9 i))).1 hA]
  · rw [drawnCurve_eq_proj, hleg₁ i θ hθ]
  · rw [hleg₁ i θ hθ, show (![1, 1] : Fin 2 → ℝ) i = 1 by fin_cases i <;> rfl, one_smul]
  · rw [drawnCurve_eq_proj, hleg₂ i θ hθ]
  · rw [hleg₂ i θ hθ, show (![1, 1] : Fin 2 → ℝ) i = 1 by fin_cases i <;> rfl, one_smul]
  · obtain ⟨x, z⟩ := z
    obtain ⟨hx, hz2⟩ := hz'
    rw [map_exchangeDisc_apply hψ, drawnCurve_eq_proj] at he
    rcases hcase κ₁ u hu with ⟨i, s, hs, hi⟩ | ⟨hold, hout⟩
    · refine ⟨i, s / d i, ?_, ?_⟩
      · rw [hwin i s hs] at hi
        have h0 := congrArg (fun v : Coords => v 0) (hF.injective (hi.symm.trans he))
        simp [hr0] at h0
        rw [hdm, div_div_eq_mul_div, show s * m i = lam * x 0 from h0,
          mul_div_cancel_left₀ _ hlam.ne']
        exact hx 0
      · rw [drawnCurve_eq_proj, drawnCurve_eq_proj, hi,
          mul_div_cancel₀ _ (show d i ≠ 0 by rw [hdm]; exact div_ne_zero hlam.ne' (hm i))]
    · exfalso
      rw [hold] at he
      obtain ⟨h0, h1, h2⟩ := hcoords x z (hx 0) (hx 1)
      exact hout (he ▸ (hbox κ₁ u hu _ he).1 h0 h1 h2)
  · rw [drawnCurve_eq_proj] at hA hh
    rcases hcase κ₁ u hu with ⟨i, s, hs, hi⟩ | ⟨hold, hout⟩
    · refine ⟨i, ?_⟩
      rw [hi] at hA
      rw [drawnCurve_eq_proj, drawnCurve_eq_proj, hi, (hpt i s hs).1 hA, add_zero]
    · exfalso
      rw [hold] at hA hh
      obtain ⟨x, -, hx⟩ := h.overWall κ₁ u hu hA
      obtain ⟨z, -, hz'⟩ := hh
      rw [hx, hψ.height] at hz'
      refine hout (hx ▸ (hbox κ₁ u hu x hx).2 (hx ▸ hA) ?_)
      rw [← hz', exchangeHeight, add_sub_cancel_left]
      exact hgb z

end IsExchangePosition

end Skein.SLnCut
