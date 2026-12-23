import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.AgreeingLinks
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Labels

/-!
# Agreement and general position

Agreement of links over two parts of the plane is agreement over their union, and general position
is local in the plane.

## Main results

* `Canon.Link.AgreesOn.union`, `Canon.Link.IsGeneric.of_agreesOn`.
-/

noncomputable section

open Set

namespace Canon.Link

/-- Links that agree over two parts of the plane agree over both. -/
theorem AgreesOn.union {L L' : Link} {Ω Ω' : Set (ℝ × ℝ)} (h : L.AgreesOn L' Ω)
    (h' : L.AgreesOn L' Ω') : L.AgreesOn L' (Ω ∪ Ω') :=
  ⟨fun x hx => hx.elim (h.mem_iff x) (h'.mem_iff x),
    fun i s hs => hs.elim (h.exists_pos_smul i s) (h'.exists_pos_smul i s)⟩

/-- A link that agrees round every point of the plane with one in general position is in general
position. -/
theorem IsGeneric.of_agreesOn {G : Link}
    (h : ∀ P, ∃ (L : Link) (Ω : Set (ℝ × ℝ)), L.IsGeneric ∧ P ∈ Ω ∧ L.AgreesOn G Ω) :
    G.IsGeneric := by
  refine ⟨fun i t => ?_, fun p q r hp hq hr hpq hpr => ?_, fun p q hp hq hne hpq => ?_⟩
  · obtain ⟨L, Ω, hL, hP, hag⟩ := h (G.shadow i t)
    obtain ⟨j, u, a, ha, -, hd⟩ := hag.symm.exists_deriv_shadow hP
    rw [hd]
    exact smul_ne_zero ha.ne' (hL.immersed j u)
  · obtain ⟨L, Ω, hL, hP, hag⟩ := h (G.shadow p.1 p.2)
    obtain ⟨jp, up, ap, -, ep, -⟩ := hag.symm.exists_deriv_shadow hP
    obtain ⟨jq, uq, aq, -, eq, -⟩ := hag.symm.exists_deriv_shadow (hpq ▸ hP)
    obtain ⟨jr, ur, ar, -, er, -⟩ := hag.symm.exists_deriv_shadow (hpr ▸ hP)
    have hs : ∀ {j u} {x : Fin G.numComponents × ℝ}, L.curve j u = G.curve x.1 x.2 →
        L.shadow j u = G.shadow x.1 x.2 := fun e => congrArg (fun y => (y 0, y 1)) e
    have hback : ∀ {j u j' u'} {x y : Fin G.numComponents × ℝ}, L.curve j u = G.curve x.1 x.2 →
        L.curve j' u' = G.curve y.1 y.2 → x.2 ∈ Ico (0 : ℝ) 1 → y.2 ∈ Ico (0 : ℝ) 1 →
        SameParam (j, u) (j', u') → x = y := fun e e' hx hy hs' =>
      G.eq_of_sameParam_of_mem hx hy
        (G.eq_imp _ _ _ _ (e.symm.trans ((L.curve_eq_of_sameParam hs').symm.trans e')))
    rcases hL.sameParam_or (p := (jp, up)) (q := (jq, uq)) (r := (jr, ur))
      ((hs ep).trans (hpq.trans (hs eq).symm)) ((hs ep).trans (hpr.trans (hs er).symm))
      with e | e | e
    exacts [.inl (hback ep eq hp hq e), .inr (.inl (hback ep er hp hr e)),
      .inr (.inr (hback eq er hq hr e))]
  · obtain ⟨L, Ω, hL, hP, hag⟩ := h (G.shadow p.1 p.2)
    obtain ⟨jp, up, ap, hap, ep, dp⟩ := hag.symm.exists_deriv_shadow hP
    obtain ⟨jq, uq, aq, haq, eq, dq⟩ := hag.symm.exists_deriv_shadow (hpq ▸ hP)
    have hsp : L.shadow jp up = G.shadow p.1 p.2 := congrArg (fun y => (y 0, y 1)) ep
    have hsq : L.shadow jq uq = G.shadow q.1 q.2 := congrArg (fun y => (y 0, y 1)) eq
    have hd := hL.transverse (jp, Int.fract up) (jq, Int.fract uq)
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      (fun e => hne (G.eq_of_sameParam_of_mem hp hq (G.eq_imp _ _ _ _ (ep.symm.trans
        ((L.curve_eq_of_sameParam (((L.sameParam_fract' (jp, up)).symm.trans
          (e ▸ L.sameParam_fract' (jq, uq))))).symm.trans eq)))))
      (by rw [← L.shadow_eq_of_sameParam (L.sameParam_fract' (jp, up)),
        ← L.shadow_eq_of_sameParam (L.sameParam_fract' (jq, uq))]
          exact hsp.trans (hpq.trans hsq.symm))
    rw [← L.deriv_shadow_eq_of_sameParam (L.sameParam_fract' (jp, up)),
      ← L.deriv_shadow_eq_of_sameParam (L.sameParam_fract' (jq, uq))] at hd
    rw [dp, dq, show ∀ u v : ℝ × ℝ, planeCross (ap • u) (aq • v) = ap * aq * planeCross u v from
      fun u v => by simp [planeCross]; ring]
    exact mul_ne_zero (mul_pos hap haq).ne' hd

end Canon.Link

end
