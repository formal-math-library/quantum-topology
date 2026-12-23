import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Discs
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.InnerPart
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.RimFamily
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.CuspEvent
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.StepMoves
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.TangencyEvent
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.TripleEvent

/-!
# Codes over a disc along a moving link

A moving link in general position crosses the rim of a disc cleanly, its parameters are marked as
seams at the crossings of the rim and otherwise as inner or outer at its crossings, and outside
the disc it has no events. The link with the rim drawn above it then changes by moves at inner
crossings only, so the codes of the tangles over the disc at the two ends are equivalent by moves.

## Main results

* `Canon.CurveFamily.moveEquiv_of_isTangleIn`.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon

namespace MarkedCode.IsProjectionOf

variable {κ : Type*} {X : MarkedCode κ}

private theorem transport {L M : Link} (e : L = M) {μ : Fin L.numComponents × ℝ → κ}
    {ν : Fin M.numComponents × ℝ → κ} (h : HEq μ ν) (hX : X.IsProjectionOf L μ) :
    X.IsProjectionOf M ν := by
  subst e
  obtain rfl := eq_of_heq h
  exact hX

end MarkedCode.IsProjectionOf

namespace CurveFamily

variable {G : CurveFamily}

variable {c : ℝ × ℝ} {r : ℝ} {m : ℕ} {e : ℝ → Fin m → PictureEnd}
  {μ : Fin G.numComponents × ℝ → TangleMark m}

/-- **Codes over a disc along a moving link.** If the link is marked at the crossings of the rim
by seams and elsewhere by sides, has no events outside the disc and keeps every component over it,
then the codes of the tangles over the disc at the two ends are equivalent by moves. -/
theorem moveEquiv_of_isTangleIn (hGP : G.IsInGeneralPosition) (hG : G.CrossesCleanly c r)
    (hr : 0 < r) (he : ∀ τ, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, (G.link hτ).IsRimList c r (e τ))
    (hflag : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ j, (e τ j).2 = (e 0 j).2)
    (hμ : ∀ p q, SameParam p q → μ p = μ q)
    (hseam : ∀ τ, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, ∀ j i s, (G.link hτ).curve i s = (e τ j).1 →
      ∀ᶠ t in 𝓝 s, μ (i, t) = .seam j)
    (hside : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p q, G.IsMeeting τ p q →
      G.sqDist c p.1 (τ, p.2) < r ^ 2 ∧ (∀ᶠ t in 𝓝 p.2, μ (p.1, t) = .inner) ∨
        r ^ 2 < G.sqDist c p.1 (τ, p.2) ∧ ∀ᶠ t in 𝓝 p.2, μ (p.1, t) = .outer)
    (hcalm : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p, r ^ 2 ≤ G.sqDist c p.1 (τ, p.2) →
      (∀ q, G.IsMeeting τ p q → G.cross τ p q ≠ 0) ∧
        ∀ q q', G.IsMeeting τ p q → G.IsMeeting τ p q' → SameParam q q')
    (hfree : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p : Fin G.numComponents × ℝ,
      partialParam (G.plane p.1) (τ, p.2) = 0 → ∀ᶠ t in 𝓝 p.2, μ (p.1, t) = .inner)
    (hreach : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i, ∃ s, G.sqDist c i (τ, s) ≤ r ^ 2)
    {T T' : VirtualTangleDiagram m} {h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1} {h₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1}
    {point ends circle} (hT : (G.link h₀).IsTangleIn c r T point ends (e 0) circle)
    {point' ends' circle'}
    (hT' : (G.link h₁).IsTangleIn c r T' point' ends' (e 1) circle') : T.MoveEquiv T' := by
  classical
  obtain ⟨H, hH⟩ := G.exists_height_lt
  let Gp := G.withRim c r H hr fun τ hτ i s _ => hH τ hτ i s
  let ν : Fin (G.numComponents + 1) × ℝ → TangleMark m := fun p =>
    Fin.lastCases .outer (fun i => μ (i, p.2)) p.1
  have hν : ∀ (i : Fin G.numComponents) (t : ℝ), ν (i.castSucc, t) = μ (i, t) := fun i t => by
    simp [ν]
  have hinv : ∀ p q, SameParam p q → ν p = ν q := by
    rintro ⟨i, s⟩ ⟨j, t⟩ ⟨rfl, h⟩
    induction i using Fin.lastCases with
    | last => simp [ν]
    | cast i => rw [hν, hν]; exact hμ (i, s) (i, t) ⟨rfl, h⟩
  have hev : ∀ {i : Fin G.numComponents} {t₀ : ℝ} {k : TangleMark m},
      (∀ᶠ t in 𝓝 t₀, μ (i, t) = k) → ∀ᶠ t in 𝓝 t₀, ν (i.castSucc, t) = k :=
    fun h => h.mono fun t ht => (hν _ t).trans ht
  -- a point on the circle is an end
  have hend : ∀ τ, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, ∀ i s, G.sqDist c i (τ, s) = r ^ 2 →
      ∃ j, (G.link hτ).curve i s = (e τ j).1 := fun τ hτ i s h => by
    obtain ⟨j, hj⟩ := (he τ hτ).2.1 i s (by rw [link_shadow]; exact h)
    exact ⟨j, hj.symm⟩
  have hmark : Gp.IsMarking ν := by
    refine ⟨hinv, fun τ hτ p q hm hlt => ?_⟩
    rcases withRim_cases q with ⟨q', rfl⟩ | ⟨s, rfl⟩
    · obtain ⟨k, hk⟩ : ∃ k, ∀ᶠ t in 𝓝 q'.2, μ (q'.1, t) = k := by
        rcases withRim_cases p with ⟨p', rfl⟩ | ⟨u, rfl⟩
        · rcases hside τ hτ q' p' (isMeeting_withRim.1 hm).symm with ⟨-, h⟩ | ⟨-, h⟩
          exacts [⟨_, h⟩, ⟨_, h⟩]
        · obtain ⟨j, hj⟩ := hend τ hτ q'.1 q'.2
            (sqDist_of_meet_rim (by simpa [Gp] using hm.1.symm))
          exact ⟨_, hseam τ hτ j _ _ hj⟩
      filter_upwards [hev hk] with t ht
      exact ht.trans (hev hk).self_of_nhds.symm
    · exfalso
      rcases withRim_cases p with ⟨p', rfl⟩ | ⟨u, rfl⟩
      · simp only [Gp, withRim_height_castSucc, withRim_height_last] at hlt
        exact absurd hlt (hH τ hτ _ _).not_gt
      · exact hm.2 (sameParam_of_rim_eq hτ hm.1)
  -- events happen inside
  have hjoin : ∀ τ ∈ Icc (0 : ℝ) 1, Gp.IsJoinedAt ν .inner τ := by
    intro τ hτ
    have hin : ∀ p : Fin G.numComponents × ℝ, G.sqDist c p.1 (τ, p.2) < r ^ 2 →
        ∀ q, G.IsMeeting τ p q → ∀ᶠ t in 𝓝 p.2, ν (p.1.castSucc, t) = .inner := fun p hp q hq =>
      hev ((hside τ hτ p q hq).resolve_right fun h => (h.1.trans hp).false).2
    rcases isInGeneralPosition_withRim (hr := hr)
        (hH := fun τ hτ i s _ => hH τ hτ i s) hG hGP τ hτ with h | ⟨hτ', ⟨x, h⟩ | ⟨a, b, h⟩ |
        ⟨a, b, d, h⟩⟩
    · exact isJoinedAt_of_isGeneric hmark hτ h
    · rcases withRim_cases x with ⟨x', rfl⟩ | ⟨s, rfl⟩
      · exact h.isJoinedAt hτ' hmark (hev (hfree τ hτ x' (by simpa [Gp] using h.eq_zero)))
      · refine absurd h.eq_zero ((Gp.immersed τ hτ _ s).resolve_right fun h0 => h0 ?_)
        refine (hasDerivAt_param ((Gp.contDiff_height _).differentiable (by simp) _)).unique ?_
        simp only [Gp, withRim_height_last]
        exact hasDerivAt_const s H
    · rcases cross_withRim_ne hG hτ h.isMeeting with ⟨a', b', rfl, rfl⟩ | h'
      swap
      · exact absurd h.cross_eq_zero h'
      have hab := isMeeting_withRim.1 h.isMeeting
      have h0 : G.cross τ a' b' = 0 := (cross_withRim (hr := hr)
        (hH := fun τ hτ i s _ => hH τ hτ i s) a' b').symm.trans h.cross_eq_zero
      exact h.isJoinedAt hτ' hmark
        (hin a' (not_le.1 fun ha => (hcalm τ hτ a' ha).1 b' hab h0) b' hab)
        (hin b' (not_le.1 fun hb => (hcalm τ hτ b' hb).1 a' hab.symm
          (by rw [cross_swap, h0, neg_zero])) a' hab.symm)
    · rcases withRim_triple hG hτ h.isMeeting_top_middle h.isMeeting_top_bottom with
        hs | ⟨a', b', d', rfl, rfl, rfl, hab, had⟩
      · exact absurd hs h.isMeeting_middle_bottom.2
      have hbd := isMeeting_withRim.1 h.isMeeting_middle_bottom
      have hlt : G.sqDist c a'.1 (τ, a'.2) < r ^ 2 :=
        not_le.1 fun ha => hbd.2 ((hcalm τ hτ a' ha).2 b' d' hab had)
      have hplane : ∀ {q}, G.IsMeeting τ a' q → G.sqDist c q.1 (τ, q.2) < r ^ 2 := fun hq => by
        unfold sqDist at hlt ⊢
        rwa [← hq.1]
      exact h.isJoinedAt hτ' hmark (hin b' (hplane hab) a' hab.symm).self_of_nhds
        (hin d' (hplane had) a' had.symm).self_of_nhds
  -- the codes are inner parts
  have hinner : ∀ τ, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, ∀ {S : VirtualTangleDiagram m}
      {point ends circle}, (G.link hτ).IsTangleIn c r S point ends (e τ) circle →
      ∀ {X : MarkedCode (TangleMark m)}, X.IsProjectionOf (Gp.link hτ) ν → X.IsInnerPart S := by
    intro τ hτ S point ends circle hS X hX
    have hH' : ∀ j, (e τ j).1 2 < H := fun j => by
      obtain ⟨i, s, hs, -⟩ := (he τ hτ).1 j
      exact hs ▸ (link_height hτ i s).trans_lt (hH τ hτ i s)
    refine hS.isInnerPart (he τ hτ) hr hH' (fun i => ?_) (μ := ν) hinv (fun j i s hs => ?_)
      (fun i s i' s' hst hlt => ?_) (hX.transport
        (withRim_link_eq hτ ((he τ hτ).rimData hr H hH') rfl rfl rfl) HEq.rfl)
    · obtain ⟨s, hs⟩ := hreach τ hτ i
      refine ⟨s, ?_⟩
      show _ + _ ≤ r ^ 2
      exact (congrFun (link_shadow hτ i) s).symm ▸ hs
    · exact (hν i s).trans (hseam τ hτ j i s hs).self_of_nhds
    · have hm : G.IsMeeting τ (i, s) (i', s') := by
        refine ⟨(link_shadow_eq_iff hτ (i, s) (i', s')).1 hst, fun h => ?_⟩
        exact absurd (height_eq_of_sameParam h τ)
          ((link_height_lt_iff hτ (i, s) (i', s')).1 hlt).ne'
      rcases hside τ hτ _ _ hm with ⟨h, hk⟩ | ⟨h, hk⟩
      · exact .inl ⟨(congrFun (link_shadow hτ i) s).symm ▸ h, (hν i s).trans hk.self_of_nhds⟩
      · exact .inr ⟨(congrFun (link_shadow hτ i) s).symm ▸ not_le.2 h,
          (hν i s).trans hk.self_of_nhds⟩
  have hgen : ∀ τ, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, (Gp.link hτ).IsGeneric → (G.link hτ).IsGeneric := by
    intro τ hτ h
    refine isGeneric_link_of_hasNoTriple hτ (fun i t => ?_) (fun p q hpq => ?_)
      fun p q q' h₁ h₂ => ?_
    · intro h0
      refine h.immersed i.castSucc t ((deriv_link_shadow hτ (F := Gp) i.castSucc t).trans ?_)
      simpa [Gp] using h0
    · exact cross_withRim (hr := hr) (hH := fun τ hτ i s _ => hH τ hτ i s) p q ▸
        cross_ne_zero_of_isGeneric h _ _ (isMeeting_withRim.2 hpq)
    · rcases h.sameParam_or (p := (p.1.castSucc, p.2)) (q := (q.1.castSucc, q.2))
          (r := (q'.1.castSucc, q'.2)) ((link_shadow_eq_iff hτ _ _).2 (isMeeting_withRim.2 h₁).1)
          ((link_shadow_eq_iff hτ _ _).2 (isMeeting_withRim.2 h₂).1) with h' | h' | h'
      exacts [absurd (sameParam_castSucc_iff.1 h') h₁.2, absurd (sameParam_castSucc_iff.1 h') h₂.2,
        sameParam_castSucc_iff.1 h']
  have hR : ∀ X, Gp.IsCode ν X →
      X.diagram.IsPlanar ∧ ∃ D, X.IsInnerPart D ∧ D.isInward = fun j => !(e 0 j).2 := by
    rintro X ⟨τ, hτ, hX⟩
    obtain ⟨D, _, _, _, -, hD⟩ :=
      Link.exists_isTangleIn (hgen τ hτ hX.1.1) hr (he τ hτ)
    exact ⟨hX.1.isPlanar, D, hinner τ hτ hD hX,
      funext fun j => (hD.isInward_eq j).trans (congrArg _ (hflag τ hτ j))⟩
  have hcode : ∀ τ, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, (G.link hτ).IsGeneric →
      ∃ X : MarkedCode (TangleMark m), X.IsProjectionOf (Gp.link hτ) ν := by
    intro τ hτ h
    have hg : (Gp.link hτ).IsGeneric :=
      isGeneric_link_of_hasNoTriple hτ
        (immersed_withRim hτ fun i t => deriv_link_shadow hτ i t ▸ h.immersed i t)
        (fun p q => transversal_withRim hG hτ (cross_ne_zero_of_isGeneric h))
        (hasNoTriple_withRim hG hτ fun p q q' h₁ h₂ => by
          rcases h.sameParam_or ((link_shadow_eq_iff hτ p q).2 h₁.1)
            ((link_shadow_eq_iff hτ p q').2 h₂.1) with h' | h' | h'
          exacts [absurd h' h₁.2, absurd h' h₂.2, h'])
    obtain ⟨B, hB⟩ := hg.exists_isProjectionOf
    obtain ⟨X, -, hX⟩ := MarkedCode.exists_isProjectionOf hB ν
    exact ⟨X, hX⟩
  have hgp : ∀ {τ}, τ ∉ Ioo (0 : ℝ) 1 → ∀ hτ : τ ∈ Icc (0 : ℝ) 1, (G.link hτ).IsGeneric :=
    fun hne hτ => (hGP _ hτ).resolve_right fun h => hne h.1
  obtain ⟨X, hX⟩ := hcode 0 h₀ (hgp (fun h => lt_irrefl _ h.1) h₀)
  obtain ⟨X', hX'⟩ := hcode 1 h₁ (hgp (fun h => lt_irrefl _ h.2) h₁)
  exact MarkedCode.MoveEquiv.innerPart hR (moveEquiv_of_isJoinedAt hmark hjoin hX hX')
    (hinner 0 h₀ hT hX) (hinner 1 h₁ hT' hX') (funext fun j => hT.isInward_eq j)
    (funext fun j => (hT'.isInward_eq j).trans (congrArg _ (hflag 1 h₁ j)))

end CurveFamily

end Canon

end
