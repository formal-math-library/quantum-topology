/-
A cap below a saddle is homotopic to the route through the saddle.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.SaddleFlow

/-!
# The route of a cap through the saddle

In the band from the level below a saddle to the level just above it, the cap below is homotopic
to the segment of the edge, half an arc above up to the axis of the box, the segment across the box,
half the neighbouring arc and back along the edge.  An arc which avoids the box is homotopic to its
counterpart above between segments of the edges.

## Main definitions

* `Manifold3.SeifertIsotopy.IsCapRoute`, `Manifold3.SeifertIsotopy.IsArcRoute`
* `Manifold3.SeifertIsotopy.axisSegment`

## Main results

* `Manifold3.SeifertIsotopy.IsColumnFlow.isCapRoute`
* `Manifold3.SeifertIsotopy.IsColumnFlow.isArcRoute`
-/

open Set Function Filter Topology
open scoped ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

/-- In `X` every path in `L` from `(c, x)` to `(c, y)` is homotopic to every route along the edge
to `(c, a)`, in `K` to `b`, in `S` to `b'`, in `K'` to `(c, a')` and along the edge. -/
def IsCapRoute (X : Set (ℝ × ℝ)) (c x a a' y : ℝ) (b b' : ℝ × ℝ) (L K S K' : Set (ℝ × ℝ)) :
    Prop :=
  ∀ ⦃x₁ a₁ b₁ b₂ a₂ y₁ : X⦄, x₁.1 = (c, x) → a₁.1 = (c, a) → b₁.1 = b → b₂.1 = b' →
    a₂.1 = (c, a') → y₁.1 = (c, y) →
    ∀ (p : Path x₁ y₁) (A : Path x₁ a₁) (P : Path a₁ b₁) (Q : Path b₁ b₂) (P' : Path b₂ a₂)
      (A' : Path a₂ y₁), (∀ s, (p s).1 ∈ L) → (∀ s, (A s).1 ∈ ({c} ×ˢ uIcc x a : Set (ℝ × ℝ))) →
      (∀ s, (P s).1 ∈ K) → (∀ s, (Q s).1 ∈ S) → (∀ s, (P' s).1 ∈ K') →
      (∀ s, (A' s).1 ∈ ({c} ×ˢ uIcc a' y : Set (ℝ × ℝ))) →
      p.Homotopic (A.trans (P.trans (Q.trans (P'.trans A'))))

/-- In `X` every path in `L` from `(-1, x)` to `(1, y)` is homotopic to every path along the left
edge to `(-1, a)`, in `K` to `(1, a')` and along the right edge. -/
def IsArcRoute (X : Set (ℝ × ℝ)) (x a a' y : ℝ) (L K : Set (ℝ × ℝ)) : Prop :=
  ∀ ⦃x₁ a₁ a₂ y₁ : X⦄, x₁.1 = (-1, x) → a₁.1 = (-1, a) → a₂.1 = (1, a') → y₁.1 = (1, y) →
    ∀ (p : Path x₁ y₁) (A : Path x₁ a₁) (P : Path a₁ a₂) (A' : Path a₂ y₁), (∀ s, (p s).1 ∈ L) →
      (∀ s, (A s).1 ∈ ({-1} ×ˢ uIcc x a : Set (ℝ × ℝ))) → (∀ s, (P s).1 ∈ K) →
      (∀ s, (A' s).1 ∈ ({1} ×ˢ uIcc a' y : Set (ℝ × ℝ))) →
      p.Homotopic (A.trans (P.trans A'))

/-- The segment across the `m`-th box along its first axis up to the distance `r`. -/
def axisSegment (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (r : ℝ) (m : ℤ) : Set (ℝ × ℝ) :=
  (fun x => e.symm (x, 0) + (0, (m : ℝ))) '' Icc (-r) r

section

variable {X : Type*} [TopologicalSpace X] {x y a a' α β : X}

/-- Two homotopic pairs of tracks compare the paths between their ends. -/
theorem homotopic_transfer {p : Path x y} {M : Path a a'} {γ : Path α β} {A₁ : Path α x}
    {B₁ : Path β y} {A₂ : Path α a} {B₂ : Path β a'} {A : Path x a} {A' : Path a' y}
    (h₁ : γ.Homotopic (A₁.trans (p.trans B₁.symm))) (h₂ : γ.Homotopic (A₂.trans (M.trans B₂.symm)))
    (hA : A.Homotopic (A₁.symm.trans A₂)) (hA' : A'.Homotopic (B₂.symm.trans B₁)) :
    p.Homotopic (A.trans (M.trans A')) := by
  rw [← Path.Homotopic.Quotient.eq] at h₁ h₂ hA hA' ⊢
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at h₁ h₂ hA hA' ⊢
  have hsolve : Path.Homotopic.Quotient.mk p = (Path.Homotopic.Quotient.mk A₁).symm.trans
      ((Path.Homotopic.Quotient.mk γ).trans (Path.Homotopic.Quotient.mk B₁)) := by
    rw [h₁]
    simp only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  rw [hsolve, h₂, hA, hA']
  simp only [Path.Homotopic.Quotient.trans_assoc]

/-- The route of two halves and a segment, regrouped. -/
theorem homotopic_star {c₁ c₂ b b' : X} {Pl : Path α c₁} {Pr : Path β c₂} {ρ : Path c₁ c₂}
    {sl : Path c₁ b} {sr : Path c₂ b'} {Q : Path b b'} {A₂ : Path α a} {A₃ : Path β a'}
    {P : Path a b} {P' : Path b' a'} {C : Path b b} {C' : Path b' b'}
    (hρ : ρ.Homotopic (sl.trans (Q.trans sr.symm))) (hC : C.Homotopic (Path.refl b))
    (hC' : C'.Homotopic (Path.refl b'))
    (hl : (Pl.trans sl).Homotopic (A₂.trans (P.trans C.symm)))
    (hr : (Pr.trans sr).Homotopic (A₃.trans (P'.symm.trans C'.symm))) :
    (Pl.trans (ρ.trans Pr.symm)).Homotopic (A₂.trans ((P.trans (Q.trans P')).trans A₃.symm)) := by
  have hr' := hr.symm₂
  rw [← Path.Homotopic.Quotient.eq] at hρ hC hC' hl hr' ⊢
  simp only [Path.trans_symm, Path.symm_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_refl] at hρ hC hC' hl hr' ⊢
  rw [hρ]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk Pl), hl, hC, hr', hC']
  have hsymm : ∀ z : X, (Path.Homotopic.Quotient.refl z).symm = Path.Homotopic.Quotient.refl z :=
    fun z => by rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm,
      Path.refl_symm]
  simp [Path.Homotopic.Quotient.trans_assoc, hsymm, Path.Homotopic.Quotient.refl_trans]

end

/-- A composite path stays where both parts do. -/
theorem forall_mem_trans {E : Type*} [TopologicalSpace E] {X K : Set E} {x y z : X} {p : Path x y}
    {q : Path y z} (hp : ∀ s, (p s).1 ∈ K) (hq : ∀ s, (q s).1 ∈ K) :
    ∀ s, ((p.trans q) s).1 ∈ K := fun s => by
  rw [Path.trans_apply]
  split_ifs
  exacts [hp _, hq _]

variable {g : ℝ × ℝ → ℝ} {t₁ t₂ d r c : ℝ} {z₀ : ℝ × ℝ}
  {e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} {T T' : C(ℝ × ℝ × (ℝ × ℝ), ℝ × ℝ)}

namespace IsColumnFlow

variable (hC : IsColumnFlow g t₁ t₂ z₀ e d r T T')
include hC

/-- **The segments of the edge between the levels**: the tracks of an end lie in an interval of
the edge inside the band. -/
theorem exists_edge_hull (hc : |c| = 1) {α : ℝ} (hα : g (c, α) = g z₀) :
    ∃ U : Set ℝ, IsPreconnected U ∧ U.Nonempty ∧
      ({c} ×ˢ U : Set (ℝ × ℝ)) ⊆ bandDomain g t₁ (g z₀ + r ^ 2) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, T (1, u, (c, α)) ∈ ({c} ×ˢ U : Set (ℝ × ℝ)) ∧
        T' (1, u, (c, α)) ∈ ({c} ×ˢ U : Set (ℝ × ℝ))) ∧
      uIcc (T (1, 0, (c, α))).2 (T' (1, 0, (c, α))).2 ⊆ U := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hb := hC.saddle.box.boxBump_edge (z := (c, α)) hc
  set φ := fun u => (T (1, u, (c, α))).2
  set φ' := fun u => (T' (1, u, (c, α))).2
  have hU : IsPreconnected (φ '' Icc 0 1 ∪ φ' '' Icc 0 1) :=
    IsPreconnected.union α ⟨1, h1, by simp [φ, hC.up.refl]⟩ ⟨1, h1, by simp [φ', hC.down.refl]⟩
      (isPreconnected_Icc.image _ (by fun_prop)) (isPreconnected_Icc.image _ (by fun_prop))
  refine ⟨_, hU, ⟨_, Or.inl (mem_image_of_mem φ h0)⟩, ?_, fun u hu => ?_, ?_⟩
  · rintro ⟨x, θ⟩ ⟨hx, hθ⟩
    obtain rfl : x = c := hx
    rcases hθ with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · show (x, φ u) ∈ _
      rw [← hC.up.eq_edge hc]
      obtain ⟨a, b⟩ := hC.up.mem 1 h1 u hu (x, α) hc.le
        (by rw [pushUp_one]; simp [boxPush, hb, hα])
      exact hC.up_mem hu a b
    · show (x, φ' u) ∈ _
      rw [← hC.down.eq_edge hc]
      obtain ⟨a, b⟩ := hC.down.mem 1 h1 u hu (x, α) hc.le
        (by rw [pushDown_one]; simp [boxPush, hb, hα])
      exact hC.down_mem hu a b
  · rw [hC.up.eq_edge hc 1 u α, hC.down.eq_edge hc 1 u α]
    exact ⟨⟨rfl, Or.inl ⟨u, hu, rfl⟩⟩, ⟨rfl, Or.inr ⟨u, hu, rfl⟩⟩⟩
  · exact hU.ordConnected.uIcc_subset (Or.inl ⟨0, h0, rfl⟩) (Or.inr ⟨0, h0, rfl⟩)

/-- The disc of a box below the level above the saddle is simply connected, lies in the band and
holds the segment of the axis. -/
theorem isSimplyConnected_disc (m : ℤ) :
    IsSimplyConnected ((fun q => e.symm q + (0, (m : ℝ))) ''
        {q | sqRadius q ≤ 2 * d ^ 2 ∧ q.1 ^ 2 - q.2 ^ 2 ≤ r ^ 2}) ∧
      (fun q => e.symm q + (0, (m : ℝ))) ''
          {q | sqRadius q ≤ 2 * d ^ 2 ∧ q.1 ^ 2 - q.2 ^ 2 ≤ r ^ 2} ⊆
        bandDomain g t₁ (g z₀ + r ^ 2) ∧
      axisSegment e r m ⊆ (fun q => e.symm q + (0, (m : ℝ))) ''
          {q | sqRadius q ≤ 2 * d ^ 2 ∧ q.1 ^ 2 - q.2 ^ 2 ≤ r ^ 2} := by
  set D := {q : ℝ × ℝ | sqRadius q ≤ 2 * d ^ 2 ∧ q.1 ^ 2 - q.2 ^ 2 ≤ r ^ 2}
  have htarget : ∀ q ∈ D, q ∈ e.target := fun q hq =>
    hC.saddle.box.disc q (hq.1.trans (by nlinarith [sq_nonneg d]))
  refine ⟨?_, ?_, ?_⟩
  · have hstar : StarConvex ℝ (0 : ℝ × ℝ) D := by
      intro q hq a b ha hb hab
      simp only [smul_zero, zero_add]
      have hb2 : b ^ 2 ≤ 1 := pow_le_one₀ hb (by linarith)
      refine ⟨?_, ?_⟩
      · have h : sqRadius (b • q) = b ^ 2 * sqRadius q := by simp [sqRadius]; ring
        rw [h]
        exact (mul_le_of_le_one_left (by simp only [sqRadius]; positivity) hb2).trans hq.1
      · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, ← mul_sub]
        rcases le_total (q.1 ^ 2 - q.2 ^ 2) 0 with h | h
        · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) h).trans (sq_nonneg r)
        · exact (mul_le_of_le_one_left h hb2).trans hq.2
    have : ContractibleSpace D := hstar.contractibleSpace ⟨0, by simp [D, sqRadius, sq_nonneg]⟩
    refine isSimplyConnected_image_of_leftInvOn (f' := fun z => e (z - (0, (m : ℝ))))
      (show IsSimplyConnected D from SimplyConnectedSpace.ofContractible _)
      ((e.continuousOn_symm.mono htarget).add continuousOn_const) ?_
      fun q hq => by simp [e.right_inv (htarget q hq)]
    refine e.continuousOn.comp (continuous_id.sub continuous_const).continuousOn ?_
    rintro _ ⟨q, hq, rfl⟩
    simpa using e.map_target (htarget q hq)
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨hs, hg⟩ := hC.height_symm hq.1 m
    have hper : Periodic g ((0, 1) : ℝ × ℝ) := hC.saddle.period
    have hband := (hC.saddle.box.band _ hs).1
    rw [← show g (e.symm q + (0, (m : ℝ))) = g (e.symm q) by simpa using hper.zsmul m (e.symm q)]
      at hband
    exact ⟨show |(e.symm q + ((0 : ℝ), (m : ℝ))).1| ≤ 1 by
        simpa using (hC.saddle.box.inside _ hs).le,
      hband.le, by rw [hg]; linarith [hq.2]⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hx2 : x ^ 2 ≤ r ^ 2 := sq_le_sq' hx.1 hx.2
    exact ⟨(x, 0), ⟨by simp only [sqRadius]; nlinarith [hC.saddle.push_le, sq_nonneg d],
      by simpa using hx2⟩, rfl⟩

/-- **A cap is homotopic to its route through the saddle.** -/
theorem isCapRoute {α β α' β' i j : ℝ} {m : ℤ} {w w' u u' : ℝ → ℝ × ℝ}
    (h : IsSplit g z₀ e d (r ^ 2) c α β α' β' i j m w w' u u') {L K K' : ℝ → ℝ × ℝ}
    (hL : IsBandArc g t₁ L) (hK : IsBandArc g (g z₀ + r ^ 2) K)
    (hK' : IsBandArc g (g z₀ + r ^ 2) K')
    (hLm : ∀ y ∈ Icc (-1 : ℝ) 1, T (1, 0, w y) ∈ L '' Icc (-1) 1)
    (hKm : ∀ y ∈ Icc (-1 : ℝ) 1, T' (1, 0, u y) ∈ K '' Icc (-1) 1)
    (hK'm : ∀ y ∈ Icc (-1 : ℝ) 1, T' (1, 0, u' y) ∈ K' '' Icc (-1) 1) :
    e.symm (i * r, 0) + (0, (m : ℝ)) ∈ K '' Icc (-1) 1 ∧
    e.symm (-i * r, 0) + (0, (m : ℝ)) ∈ K' '' Icc (-1) 1 ∧
    IsCapRoute (bandDomain g t₁ (g z₀ + r ^ 2)) c (T (1, 0, (c, α))).2 (T' (1, 0, (c, α))).2
      (T' (1, 0, (c, β))).2 (T (1, 0, (c, β))).2 (e.symm (i * r, 0) + (0, (m : ℝ)))
      (e.symm (-i * r, 0) + (0, (m : ℝ))) (L '' Icc (-1) 1) (K '' Icc (-1) 1) (axisSegment e r m)
      (K' '' Icc (-1) 1) := by
  set X := bandDomain g t₁ (g z₀ + r ^ 2)
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
  have hp1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
  have hc : |c| = 1 := by simpa [h.up_ends.1] using h.up.start
  have hval : ∀ θ : ℝ, (c, θ) ∈ w '' Icc (-1) 1 → g (c, θ) = g z₀ := fun θ ⟨y, hy, he⟩ => by
    have := h.up.level y hy
    rwa [he, boxPush, hC.saddle.box.boxBump_edge hc, mul_zero, add_zero, sub_eq_zero] at this
  have hgα : g (c, α) = g z₀ := hval α ⟨-1, hm1, h.up_ends.1⟩
  have hgβ : g (c, β) = g z₀ := hval β ⟨1, hp1, h.up_ends.2⟩
  -- the levels lie in the band
  have hw : IsBandArc (fun z => pushUp g z₀ e d t₁ (r ^ 2) (1, z)) 0 w :=
    h.up.congr fun y hy => (pushUp_one ..).trans (h.up.level y hy)
  have hu : IsBandArc (fun z => pushDown g z₀ e d (r ^ 2) (1, z)) 0 u :=
    h.down.congr fun y hy => (pushDown_one ..).trans (h.down.level y hy)
  have hu' : IsBandArc (fun z => pushDown g z₀ e d (r ^ 2) (1, z)) 0 u' :=
    h.down'.congr fun y hy => (pushDown_one ..).trans (h.down'.level y hy)
  have hwX : w '' Icc (-1) 1 ⊆ X := by
    rintro _ ⟨y, hy, rfl⟩
    exact hC.up_mem h1 (hw.abs_fst_le hy) (hw.level y hy)
  have huX : ∀ v, IsBandArc (fun z => pushDown g z₀ e d (r ^ 2) (1, z)) 0 v →
      v '' Icc (-1) 1 ⊆ X := fun v hv => by
    rintro _ ⟨y, hy, rfl⟩
    exact hC.down_mem h1 (hv.abs_fst_le hy) (hv.level y hy)
  obtain ⟨hD, hDX, hSD⟩ := hC.isSimplyConnected_disc m
  set D := (fun q => e.symm q + ((0 : ℝ), (m : ℝ))) ''
    {q | sqRadius q ≤ 2 * d ^ 2 ∧ q.1 ^ 2 - q.2 ^ 2 ≤ r ^ 2}
  -- the branches, and the pieces inside the box
  obtain ⟨Pl, hPl, hαPl, hcPl, hPlw, hPlu⟩ := h.left
  obtain ⟨Pr, hPr, hβPr, hcPr, hPrw, hPru⟩ := h.left'
  have hni : |(-i)| = 1 := (abs_neg i).trans h.fst
  have hnj : |(-j)| = 1 := (abs_neg j).trans h.snd
  obtain ⟨S₀, hS₀, ha₀, hb₀, -, hS₀D⟩ := hC.saddle.exists_inner h.up h.fst hni h.snd (hPlw hcPl)
  obtain ⟨S₁, hS₁, ha₁, -, hq₁, hS₁D⟩ :=
    hC.saddle.exists_inner_neg h.down h.fst h.snd hnj (hPlu hcPl)
  obtain ⟨S₂, hS₂, ha₂, -, hq₂, hS₂D⟩ :=
    hC.saddle.exists_inner_neg h.down' hni h.snd hnj (hPru hcPr)
  rw [Real.sqrt_sq hC.pos.le] at hq₁ hq₂
  have hshift : ∀ {S : Set (ℝ × ℝ)}, (∀ q ∈ S, q ∈ e.target) → IsPreconnected S →
      IsPreconnected ((fun q => e.symm q + ((0 : ℝ), (m : ℝ))) '' S) := fun {S} hS hpre =>
    hpre.image _ ((e.continuousOn_symm.mono hS).add continuousOn_const)
  have htgt : ∀ q : ℝ × ℝ, sqRadius q ≤ 2 * d ^ 2 → q ∈ e.target := fun q hq =>
    hC.saddle.box.disc q (hq.trans (by nlinarith [sq_nonneg d]))
  obtain ⟨R₀, hR₀, hcl₀, hcr₀, hR₀S⟩ := exists_isSimplyConnected_between h.up
    (hshift (fun q hq => htgt q (hS₀D q hq).1) hS₀)
    (by rintro _ ⟨q, hq, rfl⟩; exact (hS₀D q hq).2.2.2)
    (mem_image_of_mem _ ha₀) (mem_image_of_mem _ hb₀)
  obtain ⟨R₁, hR₁, hcl₁, hb₁R, hR₁S⟩ := exists_isSimplyConnected_between h.down
    (hshift (fun q hq => htgt q (hS₁D q hq).1) hS₁)
    (by rintro _ ⟨q, hq, rfl⟩; exact (hS₁D q hq).2.2.2)
    (mem_image_of_mem _ ha₁) (mem_image_of_mem _ hq₁)
  obtain ⟨R₂, hR₂, hcr₂, hb₂R, hR₂S⟩ := exists_isSimplyConnected_between h.down'
    (hshift (fun q hq => htgt q (hS₂D q hq).1) hS₂)
    (by rintro _ ⟨q, hq, rfl⟩; exact (hS₂D q hq).2.2.2)
    (mem_image_of_mem _ ha₂) (mem_image_of_mem _ hq₂)
  have hR₀w : R₀ ⊆ w '' Icc (-1) 1 ∩ D := fun z hz => by
    obtain ⟨q, hq, rfl⟩ := hR₀S hz
    obtain ⟨a1, a2, -, a4⟩ := hS₀D q hq
    exact ⟨a4, q, ⟨a1, a2.trans (sq_nonneg r)⟩, rfl⟩
  have hR₁u : R₁ ⊆ u '' Icc (-1) 1 ∩ D := fun z hz => by
    obtain ⟨q, hq, rfl⟩ := hR₁S hz
    obtain ⟨a1, -, a3, a4⟩ := hS₁D q hq
    exact ⟨a4, q, ⟨a1, a3⟩, rfl⟩
  have hR₂u : R₂ ⊆ u' '' Icc (-1) 1 ∩ D := fun z hz => by
    obtain ⟨q, hq, rfl⟩ := hR₂S hz
    obtain ⟨a1, -, a3, a4⟩ := hS₂D q hq
    exact ⟨a4, q, ⟨a1, a3⟩, rfl⟩
  obtain ⟨yb, hyb, hub⟩ := (hR₁u hb₁R).1
  obtain ⟨yb', hyb', hub'⟩ := (hR₂u hb₂R).1
  refine ⟨?_, ?_, ?_⟩
  · rw [← (hC.down_fixed h.fst m).2.2 0 h0]
    exact hub ▸ hKm yb hyb
  · rw [← (hC.down_fixed hni m).2.2 0 h0]
    exact hub' ▸ hK'm yb' hyb'
  intro x₁ a₁ b₁ b₂ a₂ y₁ hx ha hb hb' ha' hy p A P Q P' A' hp hA hP hQ hP' hA'
  let αX : X := ⟨(c, α), hwX ⟨-1, hm1, h.up_ends.1⟩⟩
  let βX : X := ⟨(c, β), hwX ⟨1, hp1, h.up_ends.2⟩⟩
  let c₁ : X := ⟨boxCorner e d i j m, hwX (hPlw hcPl)⟩
  let c₂ : X := ⟨boxCorner e d (-i) j m, hwX (hPrw hcPr)⟩
  obtain ⟨pl, hpl⟩ := exists_path_mem hPl (hPlw.trans hwX) (x := αX) (y := c₁) hαPl hcPl
  obtain ⟨pr, hpr⟩ := exists_path_mem hPr (hPrw.trans hwX) (x := βX) (y := c₂) hβPr hcPr
  obtain ⟨ρ, hρ⟩ := exists_path_mem hR₀ (fun z hz => hwX (hR₀w hz).1) (x := c₁) (y := c₂) hcl₀ hcr₀
  obtain ⟨sl, hsl⟩ := exists_path_mem hR₁ (fun z hz => hDX (hR₁u hz).2) (x := c₁) (y := b₁) hcl₁
    (hb.symm ▸ hb₁R)
  obtain ⟨sr, hsr⟩ := exists_path_mem hR₂ (fun z hz => hDX (hR₂u hz).2) (x := c₂) (y := b₂) hcr₂
    (hb'.symm ▸ hb₂R)
  -- the sweeps
  obtain ⟨A₁, B₁, hA₁, hB₁, hup⟩ := hC.up.exists_sweep (fun v hv z => hC.up_mem hv) h1 h0 hw
    (hL.congr fun y hy => by rw [pushUp_zero, hL.level y hy, sub_self]) hLm hm1 hp1
    (x := αX) (y := βX) (x' := x₁) (y' := y₁) h.up_ends.1.symm h.up_ends.2.symm
    (by rw [hx, h.up_ends.1, ← hC.up.eq_edge hc]) (by rw [hy, h.up_ends.2, ← hC.up.eq_edge hc])
  obtain ⟨A₂, C, hA₂, hCr, hdown⟩ := hC.down.exists_sweep (fun v hv z => hC.down_mem hv) h1 h0 hu
    (hK.congr fun y hy => by rw [pushDown_zero, hK.level y hy, sub_self]) hKm hm1 hyb
    (x := αX) (y := b₁) (x' := a₁) (y' := b₁) h.down_ends.1.symm (hb.trans hub.symm)
    (by rw [ha, h.down_ends.1, ← hC.down.eq_edge hc])
    (by rw [hb, hub, (hC.down_fixed h.fst m).2.2 0 h0])
  obtain ⟨A₃, C', hA₃, hC'r, hdown'⟩ := hC.down.exists_sweep (fun v hv z => hC.down_mem hv) h1 h0
    hu' (hK'.congr fun y hy => by rw [pushDown_zero, hK'.level y hy, sub_self]) hK'm hm1 hyb'
    (x := βX) (y := b₂) (x' := a₂) (y' := b₂) h.down_ends'.1.symm (hb'.trans hub'.symm)
    (by rw [ha', h.down_ends'.1, ← hC.down.eq_edge hc])
    (by rw [hb', hub', (hC.down_fixed hni m).2.2 0 h0])
  have hpoint : ∀ {b : X} (C : Path b b), (∀ s, (C s).1 = b.1) → C.Homotopic (Path.refl b) :=
    fun {b} C hC => homotopic_of_isSimplyConnected (K := {b.1})
      (show IsSimplyConnected _ from
        have : ContractibleSpace ({b.1} : Set (ℝ × ℝ)) :=
          (convex_singleton b.1).contractibleSpace (singleton_nonempty _)
        SimplyConnectedSpace.ofContractible _)
      (singleton_subset_iff.2 b.2) C _ (fun s => hC s) fun _ => rfl
  have hCb : C.Homotopic (Path.refl b₁) := hpoint C fun s => by
    obtain ⟨v, hv, he⟩ := hCr s
    rw [he, hub, (hC.down_fixed h.fst m).2.2 v hv, hb]
  have hC'b : C'.Homotopic (Path.refl b₂) := hpoint C' fun s => by
    obtain ⟨v, hv, he⟩ := hC'r s
    rw [he, hub', (hC.down_fixed hni m).2.2 v hv, hb']
  have hrho : ρ.Homotopic (sl.trans (Q.trans sr.symm)) :=
    homotopic_of_isSimplyConnected hD hDX ρ _ (fun s => (hR₀w (hρ s)).2)
      (forall_mem_trans (fun s => (hR₁u (hsl s)).2)
        (forall_mem_trans (fun s => hSD (hQ s)) fun s => (hR₂u (hsr _)).2))
  have hstar := homotopic_star hrho hCb hC'b
    (hdown (pl.trans sl) P (forall_mem_trans (fun s => hPlu (hpl s)) fun s => (hR₁u (hsl s)).1) hP)
    (hdown' (pr.trans sr) P'.symm
      (forall_mem_trans (fun s => hPru (hpr s)) fun s => (hR₂u (hsr s)).1) fun s => hP' _)
  have hup' := hup (pl.trans (ρ.trans pr.symm)) p (forall_mem_trans (fun s => hPlw (hpl s))
    (forall_mem_trans (fun s => (hR₀w (hρ s)).1) fun s => hPrw (hpr _))) hp
  -- along the edge
  obtain ⟨U, hU, hUne, hUX, hUtrack, hUI⟩ := hC.exists_edge_hull hc hgα
  obtain ⟨V, hV, hVne, hVX, hVtrack, hVI⟩ := hC.exists_edge_hull hc hgβ
  have hAe : A.Homotopic (A₁.symm.trans A₂) := by
    refine homotopic_of_isSimplyConnected (isSimplyConnected_edge c hU hUne) hUX A _
      (fun s => ⟨(hA s).1, hUI (hA s).2⟩)
      (forall_mem_trans (fun s => ?_) fun s => ?_)
    · obtain ⟨v, hv, he⟩ := hA₁ (unitInterval.symm s)
      rw [Path.symm_apply, comp_apply, he, h.up_ends.1]
      exact (hUtrack v hv).1
    · obtain ⟨v, hv, he⟩ := hA₂ s
      rw [he, h.down_ends.1]
      exact (hUtrack v hv).2
  have hA'e : A'.Homotopic (A₃.symm.trans B₁) := by
    refine homotopic_of_isSimplyConnected (isSimplyConnected_edge c hV hVne) hVX A' _
      (fun s => ⟨(hA' s).1, hVI (by rw [uIcc_comm]; exact (hA' s).2)⟩)
      (forall_mem_trans (fun s => ?_) fun s => ?_)
    · obtain ⟨v, hv, he⟩ := hA₃ (unitInterval.symm s)
      rw [Path.symm_apply, comp_apply, he, h.down_ends'.1]
      exact (hVtrack v hv).2
    · obtain ⟨v, hv, he⟩ := hB₁ s
      rw [he, h.up_ends.2]
      exact (hVtrack v hv).1
  refine (homotopic_transfer hup' hstar hAe hA'e).trans ((Path.Homotopic.refl A).hcomp ?_)
  exact (Path.Homotopic.trans_assoc P (Q.trans P') A').trans
    ((Path.Homotopic.refl P).hcomp (Path.Homotopic.trans_assoc Q P' A'))

/-- **An arc which avoids the box is homotopic to its counterpart above.** -/
theorem isArcRoute {v : ℝ → ℝ × ℝ} (hv : IsBandArc (boxPush g z₀ e d (-(r ^ 2)) (g z₀)) 0 v)
    (hnt : ¬ Touches z₀ e d v) {α α' : ℝ} (hva : v (-1) = (-1, α)) (hvb : v 1 = (1, α'))
    {L K : ℝ → ℝ × ℝ} (hL : IsBandArc g t₁ L) (hK : IsBandArc g (g z₀ + r ^ 2) K)
    (hLm : ∀ y ∈ Icc (-1 : ℝ) 1, T (1, 0, v y) ∈ L '' Icc (-1) 1)
    (hKm : ∀ y ∈ Icc (-1 : ℝ) 1, T' (1, 0, v y) ∈ K '' Icc (-1) 1) :
    IsArcRoute (bandDomain g t₁ (g z₀ + r ^ 2)) (T (1, 0, (-1, α))).2 (T' (1, 0, (-1, α))).2
      (T' (1, 0, (1, α'))).2 (T (1, 0, (1, α'))).2 (L '' Icc (-1) 1) (K '' Icc (-1) 1) := by
  intro x₁ a₁ a₂ y₁ hx ha ha' hy p A P A' hp hA hP hA'
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
  have hp1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
  have hl : |(-1 : ℝ)| = 1 := by simp
  have hr : |(1 : ℝ)| = 1 := by simp
  have hw : IsBandArc (fun z => pushDown g z₀ e d (r ^ 2) (1, z)) 0 v :=
    hv.congr fun y hy => (pushDown_one ..).trans (hv.level y hy)
  have hv' : IsBandArc (boxPush g z₀ e d (r ^ 2) (g z₀)) 0 v :=
    hv.congr fun y hy => by
      have hout := notMem_inner fun hD => hnt ⟨y, hy, hD⟩
      have h1 := hv.level y hy
      rw [hC.saddle.box.push_eq hout] at h1 ⊢
      exact h1
  have hwu : IsBandArc (fun z => pushUp g z₀ e d t₁ (r ^ 2) (1, z)) 0 v :=
    hv'.congr fun y hy => (pushUp_one ..).trans (hv'.level y hy)
  have hvX : v '' Icc (-1) 1 ⊆ bandDomain g t₁ (g z₀ + r ^ 2) := by
    rintro _ ⟨y, hy, rfl⟩
    exact hC.down_mem h1 (hw.abs_fst_le hy) (hw.level y hy)
  have hgα : ∀ y ∈ Icc (-1 : ℝ) 1, |(v y).1| = 1 → g (v y) = g z₀ := fun y hy he => by
    have := hv.level y hy
    rwa [boxPush, hC.saddle.box.boxBump_edge he, mul_zero, add_zero, sub_eq_zero] at this
  let αX : bandDomain g t₁ (g z₀ + r ^ 2) := ⟨v (-1), hvX (mem_image_of_mem v hm1)⟩
  let βX : bandDomain g t₁ (g z₀ + r ^ 2) := ⟨v 1, hvX (mem_image_of_mem v hp1)⟩
  obtain ⟨γ, hγ⟩ := exists_path_mem (isSimplyConnected_arc hv) hvX (x := αX) (y := βX)
    (mem_image_of_mem v hm1) (mem_image_of_mem v hp1)
  obtain ⟨A₁, B₁, hA₁, hB₁, hup⟩ := hC.up.exists_sweep (fun u hu z => hC.up_mem hu) h1 h0 hwu
    (hL.congr fun y hy => by rw [pushUp_zero, hL.level y hy, sub_self]) hLm hm1 hp1
    (x := αX) (y := βX) (x' := x₁) (y' := y₁) rfl rfl
    (by rw [hx, hva, ← hC.up.eq_edge hl]) (by rw [hy, hvb, ← hC.up.eq_edge hr])
  obtain ⟨A₂, B₂, hA₂, hB₂, hdown⟩ := hC.down.exists_sweep (fun u hu z => hC.down_mem hu) h1 h0 hw
    (hK.congr fun y hy => by rw [pushDown_zero, hK.level y hy, sub_self]) hKm hm1 hp1
    (x := αX) (y := βX) (x' := a₁) (y' := a₂) rfl rfl
    (by rw [ha, hva, ← hC.down.eq_edge hl]) (by rw [ha', hvb, ← hC.down.eq_edge hr])
  obtain ⟨U, hU, hUne, hUX, hUtrack, hUI⟩ :=
    hC.exists_edge_hull hl (α := α) (hva ▸ hgα (-1) hm1 hv.start)
  obtain ⟨V, hV, hVne, hVX, hVtrack, hVI⟩ :=
    hC.exists_edge_hull hr (α := α') (hvb ▸ hgα 1 hp1 hv.finish)
  refine homotopic_transfer (hup γ p hγ hp) (hdown γ P hγ hP) ?_ ?_
  · refine homotopic_of_isSimplyConnected (isSimplyConnected_edge _ hU hUne) hUX A _
      (fun s => ⟨(hA s).1, hUI (hA s).2⟩) (forall_mem_trans (fun s => ?_) fun s => ?_)
    · obtain ⟨u, hu, he⟩ := hA₁ (unitInterval.symm s)
      rw [Path.symm_apply, comp_apply, he, hva]
      exact (hUtrack u hu).1
    · obtain ⟨u, hu, he⟩ := hA₂ s
      rw [he, hva]
      exact (hUtrack u hu).2
  · refine homotopic_of_isSimplyConnected (isSimplyConnected_edge _ hV hVne) hVX A' _
      (fun s => ⟨(hA' s).1, hVI (by rw [uIcc_comm]; exact (hA' s).2)⟩)
      (forall_mem_trans (fun s => ?_) fun s => ?_)
    · obtain ⟨u, hu, he⟩ := hB₂ (unitInterval.symm s)
      rw [Path.symm_apply, comp_apply, he, hvb]
      exact (hVtrack u hu).2
    · obtain ⟨u, hu, he⟩ := hB₁ s
      rw [he, hvb]
      exact (hVtrack u hu).1

end IsColumnFlow

end Manifold3.SeifertIsotopy

end
