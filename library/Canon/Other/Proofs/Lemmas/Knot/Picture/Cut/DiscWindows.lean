import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.DiscMoves
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.DiscPerturbation

/-!
# Codes over a disc along a motion with windows

A moving link in general position with windows round the crossings of a rim has its parameters
marked by the windows and, outside them, by their sides at the start; so the codes of the tangles
over the disc at its two ends are equivalent by moves.

## Main results

* `Canon.CurveFamily.moveEquiv_of_hasRimWindows`.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon.CurveFamily

variable {G : CurveFamily} {c : ℝ × ℝ} {r : ℝ} {k : ℕ} {comp : Fin k → Fin G.numComponents}
  {t : Fin k → ℝ} {η : ℝ} {flag : Fin k → Bool}

open scoped Classical in
/-- The parameters in a window are seams, the others inner or outer by their sides at the start. -/
private def windowMark (G : CurveFamily) (c : ℝ × ℝ) (r : ℝ) (comp : Fin k → Fin G.numComponents)
    (t : Fin k → ℝ) (η : ℝ) (p : Fin G.numComponents × ℝ) : TangleMark k :=
  if h : ∃ j, ∃ u ∈ Ioo (t j - η) (t j + η), SameParam (comp j, u) p then .seam h.choose
  else if G.sqDist c p.1 (0, p.2) < r ^ 2 then .inner else .outer

section

variable (hw : G.HasRimWindows c r comp t η flag)
include hw

private theorem windowMark_seam {p : Fin G.numComponents × ℝ} {j : Fin k} {u : ℝ}
    (hu : u ∈ Ioo (t j - η) (t j + η)) (h : SameParam (comp j, u) p) :
    windowMark G c r comp t η p = .seam j := by
  have hex : ∃ j, ∃ u ∈ Ioo (t j - η) (t j + η), SameParam (comp j, u) p := ⟨j, u, hu, h⟩
  obtain ⟨v, hv, hv'⟩ := hex.choose_spec
  rw [windowMark, dif_pos hex]
  exact congrArg _ (hw.disjoint _ j v (Ioo_subset_Icc_self hv) u (Ioo_subset_Icc_self hu)
    (hv'.trans h.symm)).1

private theorem windowMark_eq_of_sameParam {p q : Fin G.numComponents × ℝ} (h : SameParam p q) :
    windowMark G c r comp t η p = windowMark G c r comp t η q := by
  by_cases hp : ∃ j, ∃ u ∈ Ioo (t j - η) (t j + η), SameParam (comp j, u) p
  · obtain ⟨j, u, hu, hj⟩ := hp
    rw [windowMark_seam hw hu hj, windowMark_seam hw hu (hj.trans h)]
  · have hq : ¬ ∃ j, ∃ u ∈ Ioo (t j - η) (t j + η), SameParam (comp j, u) q :=
      fun ⟨j, u, hu, hj⟩ => hp ⟨j, u, hu, hj.trans h.symm⟩
    obtain ⟨hi, n, hn⟩ := h
    rw [windowMark, windowMark, dif_neg hp, dif_neg hq, hn, ← hi, sqDist_add_int]

/-- Near a parameter in a window the mark is that seam. -/
private theorem eventually_seam {i : Fin G.numComponents} {s : ℝ} {j : Fin k} {u : ℝ}
    (hu : u ∈ Ioo (t j - η) (t j + η)) (h : SameParam (comp j, u) (i, s)) :
    ∀ᶠ x in 𝓝 s, windowMark G c r comp t η (i, x) = .seam j := by
  obtain ⟨hi, n, hn⟩ := h
  dsimp only at hi hn
  have hlim : Tendsto (fun x : ℝ => x - n) (𝓝 s) (𝓝 u) := by
    have h := (continuous_sub_right (n : ℝ)).tendsto s
    rwa [show s - (n : ℝ) = u by linarith] at h
  filter_upwards [hlim.eventually (isOpen_Ioo.mem_nhds hu)] with x hx
  exact windowMark_seam hw hx ⟨hi, n, by simp⟩

end

/-- Near a parameter in no closed window the mark is its side at the start. -/
private theorem eventually_side {i : Fin G.numComponents} {s : ℝ}
    (hoff : ∀ j, ∀ u ∈ Icc (t j - η) (t j + η), ¬SameParam (comp j, u) (i, s))
    (h0 : G.sqDist c i (0, s) ≠ r ^ 2) :
    ∀ᶠ x in 𝓝 s, windowMark G c r comp t η (i, x) =
      if G.sqDist c i (0, s) < r ^ 2 then .inner else .outer := by
  have hfree : ∀ᶠ x in 𝓝 s, ∀ j, ∀ u ∈ Ioo (t j - η) (t j + η), ¬SameParam (comp j, u) (i, x) := by
    refine eventually_all.2 fun j => ?_
    by_cases hj : comp j = i
    swap
    · exact .of_forall fun x u _ h => hj h.1
    have hn : ∀ n : ℤ, ∀ᶠ x : ℝ in 𝓝 s, x - (n : ℝ) ∉ Icc (t j - η) (t j + η) := fun n =>
      (continuous_sub_right (n : ℝ)).continuousAt.eventually
        (isClosed_Icc.isOpen_compl.mem_nhds fun h => hoff j _ h ⟨hj, n, by simp⟩)
    filter_upwards [Metric.ball_mem_nhds s one_pos,
      (Set.finite_Icc ⌊s - 1 - (t j + η)⌋ ⌈s + 1 - (t j - η)⌉).eventually_all.2 fun n _ => hn n]
      with x hx hall
    rintro u hu ⟨-, n, hxn⟩
    simp only at hxn
    rw [Real.ball_eq_Ioo] at hx
    refine hall n ⟨?_, ?_⟩ (by rw [hxn, add_sub_cancel_right]; exact Ioo_subset_Icc_self hu)
    · exact Int.le_of_lt_add_one (Int.floor_lt.2 (by push_cast; linarith [hx.1, hu.2]))
    · exact_mod_cast (show (n : ℝ) ≤ s + 1 - (t j - η) by linarith [hx.2, hu.1]).trans
        (Int.le_ceil _)
  have hc : Continuous fun x => G.sqDist c i (0, x) :=
    (G.continuous_sqDist c i).comp (continuous_const.prodMk continuous_id)
  rcases lt_or_gt_of_ne h0 with h | h
  · filter_upwards [hfree, hc.continuousAt.eventually (gt_mem_nhds h)] with x hx hx'
    rw [windowMark, dif_neg fun ⟨j, u, hu, hj⟩ => hx j u hu hj, if_pos hx', if_pos h]
  · filter_upwards [hfree, hc.continuousAt.eventually (lt_mem_nhds h)] with x hx hx'
    rw [windowMark, dif_neg fun ⟨j, u, hu, hj⟩ => hx j u hu hj, if_neg hx'.not_gt, if_neg h.not_gt]

/-- **Codes over a disc along a motion with windows.** A motion in general position with windows
round the crossings of the rim, all of whose components reach the disc, joins the codes over the
disc at its two ends by moves, if the ends over the rim are numbered by the windows. -/
theorem moveEquiv_of_hasRimWindows (hGP : G.IsInGeneralPosition)
    (hw : G.HasRimWindows c r comp t η flag) (hr : 0 < r) {e : ℝ → Fin k → PictureEnd}
    (he : ∀ τ, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, (G.link hτ).IsRimList c r (e τ))
    (hflag : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ j, (e τ j).2 = (e 0 j).2)
    (hwin : ∀ τ, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, ∀ j, ∃ s ∈ Ioo (t j - η) (t j + η),
      (G.link hτ).curve (comp j) s = (e τ j).1)
    (hreach : ∀ i, ∃ s, G.sqDist c i (0, s) ≤ r ^ 2) {h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1}
    {h₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1} {T T' : VirtualTangleDiagram k} {point ends circle}
    (hT : (G.link h₀).IsTangleIn c r T point ends (e 0) circle) {point' ends' circle'}
    (hT' : (G.link h₁).IsTangleIn c r T' point' ends' (e 1) circle') : T.MoveEquiv T' := by
  classical
  have halone : ∀ {τ}, τ ∈ Icc (0 : ℝ) 1 → ∀ {p q : Fin G.numComponents × ℝ},
      G.IsMeeting τ p q → ∀ j, ∀ u ∈ Icc (t j - η) (t j + η), ¬SameParam (comp j, u) p :=
    fun {τ} hτ {p q} hm j u hu h => hm.2 (h.symm.trans (hw.alone τ hτ j u hu q
      ((plane_eq_of_sameParam h τ).symm.trans hm.1)))
  have hmark : ∀ {τ}, τ ∈ Icc (0 : ℝ) 1 → ∀ {i : Fin G.numComponents} {s : ℝ},
      (∀ j, ∀ u ∈ Icc (t j - η) (t j + η), ¬SameParam (comp j, u) (i, s)) →
      (G.sqDist c i (τ, s) < r ^ 2 ∧ ∀ᶠ x in 𝓝 s, windowMark G c r comp t η (i, x) = .inner) ∨
        r ^ 2 < G.sqDist c i (τ, s) ∧
          ∀ᶠ x in 𝓝 s, windowMark G c r comp t η (i, x) = .outer := by
    intro τ hτ i s hoff
    have ho : ∀ j, ∀ u ∈ Ioo (t j - η) (t j + η), ¬SameParam (comp j, u) (i, s) :=
      fun j u hu => hoff j u (Ioo_subset_Icc_self hu)
    obtain ⟨hne, hiff⟩ := hw.side τ hτ i s ho
    have key := eventually_side (r := r) hoff (hw.side 0 h₀ i s ho).1
    rcases lt_or_gt_of_ne hne with h | h
    · rw [if_pos (hiff.1 h)] at key
      exact .inl ⟨h, key⟩
    · rw [if_neg fun h' => (hiff.2 h').not_gt h] at key
      exact .inr ⟨h, key⟩
  refine moveEquiv_of_isTangleIn (μ := windowMark G c r comp t η) hGP hw.crossesCleanly hr he
    hflag (fun p q h => windowMark_eq_of_sameParam hw h) (fun τ hτ j i s h => ?_)
    (fun τ hτ p q hm => hmark hτ (halone hτ hm)) (fun τ hτ p h => (hw.calm τ hτ p h).2)
    (fun τ hτ p h => ?_) (fun τ hτ i => hw.exists_le hτ (hreach i)) hT hT'
  · obtain ⟨u, hu, hc⟩ := hwin τ hτ j
    exact eventually_seam hw hu ((G.link hτ).eq_imp (comp j) i u s (hc.trans h.symm))
  · obtain ⟨i, s⟩ := p
    refine ((hmark hτ (i := i) (s := s) fun j u hu hs => ?_).resolve_right fun hout =>
      (hw.calm τ hτ (i, s) hout.1.le).1 h).2
    have hsp := hw.speed τ hτ j u hu
    obtain ⟨hi, n, hn⟩ := hs
    dsimp only at hi hn
    dsimp only at h
    subst hi
    rw [← G.radialSpeed_add_int c (comp j) τ u n, ← hn, radialSpeed, h] at hsp
    simp at hsp

end Canon.CurveFamily

end
