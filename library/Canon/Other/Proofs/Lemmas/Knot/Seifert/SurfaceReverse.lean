import Canon.Other.Proofs.Knot.SeifertSurface

/-!
# Seifert surfaces of a link run backwards

With the opposite normal a Seifert surface spans the reversed link.

## Main results

* `Canon.SeifertSurface.exists_reverse`
-/

noncomputable section

open scoped RealInnerProductSpace Matrix Topology

namespace Canon

/-- With the opposite normal a surface spans the link run backwards. -/
theorem SeifertSurface.exists_reverse {L : Link} (F : SeifertSurface L) :
    ∃ G : SeifertSurface L.reverse, G.carrier = F.carrier ∧ G.normal = fun x => -F.normal x := by
  have himage : L.reverse.image = L.image := by
    ext p
    simp only [Link.image, Set.mem_iUnion]
    refine exists_congr fun i => ⟨?_, ?_⟩
    · rintro ⟨t, rfl⟩; exact ⟨-t, rfl⟩
    · rintro ⟨t, rfl⟩; exact ⟨-t, by simp [Link.reverse, Link.reverseComponents]⟩
  refine ⟨{ carrier := F.carrier
            normal := fun x => -F.normal x
            numComponents_pos := F.numComponents_pos
            isCompact := F.isCompact
            isConnected := F.isConnected
            image_subset := himage ▸ F.image_subset
            continuousOn_normal := F.continuousOn_normal.neg
            norm_normal := fun x hx => by rw [norm_neg]; exact F.norm_normal x hx
            exists_chart := ?_
            exists_boundary_chart := ?_ }, rfl, rfl⟩
  · intro x hx hxi
    obtain ⟨U, hU, hxU, f, hf, heq, hN, hk⟩ := F.exists_chart x hx (himage ▸ hxi)
    exact ⟨U, hU, hxU, fun y => -f y, hf.neg, by simpa using heq,
      by simpa [fderiv_fun_neg] using hN,
      fun v hv => by simp [fderiv_fun_neg, hk v (by simpa using hv)]⟩
  · intro i t
    obtain ⟨U, hU, hxU, f, h, hf, hh, heq, h0, hN, hk, hl⟩ := F.exists_boundary_chart i (-t)
    have hd : deriv (L.reverse.curve i) t = -deriv (L.curve i) (-t) := by
      show deriv (fun s => if true then L.curve i (-s) else L.curve i s) t = _
      simp only [if_true]
      exact deriv_comp_neg (L.curve i) t
    have hc : L.reverse.curve i t = L.curve i (-t) := rfl
    refine ⟨U, hU, hc ▸ hxU, fun y => -f y, h, hf.neg, hh, by simpa using heq, hc ▸ h0, ?_, ?_, ?_⟩
    · rw [hc]; simpa [fderiv_fun_neg] using hN
    · intro v hv
      rw [hc] at hv ⊢
      simp [fderiv_fun_neg, hk v (by simpa using hv)]
    · rw [hd, hc]
      simpa using hl

end Canon

end
