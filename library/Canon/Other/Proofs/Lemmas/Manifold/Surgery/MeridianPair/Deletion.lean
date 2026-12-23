import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.DiscShrink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.HopfPair

/-!
# A component with a zero-framed meridian is deleted

Over a zero-framed meridian a component is unknotted from the others. It then bounds a disc that
misses them, so an ambient isotopy makes it a small circle far from them, where it is deleted
together with its meridian.

## Main results

* `Canon.SpatialFramedLink.IsRinged.isKirbyEquivalent_of_others`
-/

noncomputable section

open Set Function Metric
open scoped ContDiff

namespace Canon

open SurgeryExamples (circle)

private lemma isExtraCurve_small {G : Link} {R : ℝ} (hR : 10 ≤ R)
    (hG : ∀ k t, R < ‖G.curve k t‖) : G.IsExtraCurve (circle (Real.exp (-1)) 0) := by
  refine ⟨SurgeryExamples.contDiff_circle _ _, SurgeryExamples.circle_periodic _ _,
    SurgeryExamples.deriv_circle_ne_zero (Real.exp_ne_zero _) _,
    fun s t e => (SurgeryExamples.circle_eq_imp (Real.exp_pos _) (Real.exp_pos _) e).2.2,
    fun k s t e => ?_⟩
  obtain ⟨z, hz, hze⟩ := (SurgeryExamples.range_circle (Real.exp (-1)) 0).subset ⟨s, rfl⟩
  have h6 := SurgeryExamples.norm_flatDisc_le (r := Real.exp (-1)) (h := 0)
    (by rw [abs_of_pos (Real.exp_pos _)]; linarith [SurgeryExamples.exp_neg_one_lt]) (by norm_num)
    (mem_sphere_zero_iff_norm.1 hz).le
  rw [hze, e] at h6
  linarith [hG k t]

namespace SpatialFramedLink

/-- A component that has a zero-framed meridian is deleted together with it: the link is Kirby
equivalent to any framed link made of the other components with their framing numbers. -/
theorem IsRinged.isKirbyEquivalent_of_others {L G : SpatialFramedLink} {M : Link}
    {i : Fin M.numComponents} {g : Fin M.numComponents → ℤ} (h : L.IsRinged M i g 0)
    (e : Option (Fin G.numComponents) ≃ Fin M.numComponents) (he : e none = i)
    (hG : ∀ k, range (M.curve (e (some k))) = range (G.curve k) ∧
      G.framingNumber k = g (e (some k))) : L.IsKirbyEquivalent G := by
  subst he
  obtain ⟨M', e', g', L', d, hothers, ⟨hd, himm, hinj, hrim, hmiss⟩, hL', hLL'⟩ :=
    exists_unknotted h
  obtain ⟨R, hR, hdel⟩ := SurgeryExamples.exists_radius_deletion
  have hne : ∀ k, e (some k) ≠ e none := fun k => e.injective.ne (Option.some_ne_none k)
  have hmissG : ∀ z, ‖z‖ ≤ 1 → ∀ k t, G.curve k t ≠ d z := fun z hz k t ht =>
    hmiss z hz (e (some k)) (hne k) (by rw [(hG k).1]; exact ⟨t, ht⟩)
  obtain ⟨ψ, hψd, hψG⟩ := exists_ambientIsotopy_disc_to_circle (G := G.toLink) hd himm hinj hmissG
    (Real.exp_pos (-1)) R
  set G₁ := G.stage ψ 1
  have hiso : G.IsIsotopicUnoriented G₁ :=
    (show G.IsIsotopic G₁ from ⟨Equiv.refl _, ψ, fun _ => .id, fun _ _ => rfl,
      fun k => (G₁.isFraming k).homotopic_refl⟩).isIsotopicUnoriented
  have hnum : ∀ k, G₁.framingNumber k = G.framingNumber k := fun k =>
    framingNumber_eq_of_isotopy (F := G) (G := G₁) (Equiv.refl _) ψ (fun _ => .id)
      (fun _ _ => rfl) (fun k => (G₁.isFraming k).homotopic_refl) k
  have hfar : ∀ k t, R < ‖G₁.curve k t‖ := hψG
  have hin := isExtraCurve_small (G := G₁.toLink) hR hfar
  set n := g' (e' (e none))
  obtain ⟨L₅, hL₅⟩ := exists_isRinged (G₁.toLink.snoc hin) (Fin.last G₁.numComponents)
    (Fin.snoc (α := fun _ => ℤ) G₁.framingNumber n) 0
  set e₂ : Fin M'.numComponents ≃ Fin (G₁.toLink.snoc hin).numComponents :=
    (e'.symm.trans e.symm).trans finSuccEquivLast.symm
  have he₂ : ∀ x, e₂ (e' (e x)) = finSuccEquivLast.symm x := fun x => by
    show finSuccEquivLast.symm (e.symm (e'.symm (e' (e x)))) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hlast : e₂ (e' (e none)) = Fin.last G₁.numComponents :=
    (he₂ none).trans finSuccEquivLast_symm_none
  have hstep : L'.IsIsotopicUnoriented L₅ := by
    refine hL'.isIsotopicUnoriented_of_isotopy ψ e₂
      (show L₅.IsRinged _ (e₂ (e' (e none))) _ 0 by rw [hlast]; exact hL₅) (fun m => ?_) fun m => ?_
    all_goals
      obtain ⟨m, rfl⟩ := e'.surjective m
      obtain ⟨x, rfl⟩ := e.surjective m
      rw [he₂]
      rcases x with _ | k
    · erw [finSuccEquivLast_symm_none]
      refine (congrArg _ hrim).trans (hψd.trans (congrArg range ?_))
      exact (Fin.snoc_last (α := fun _ => ℝ → EuclideanSpace ℝ (Fin 3)) ..).symm
    · erw [finSuccEquivLast_symm_some]
      rw [(hothers _ (hne k)).1, (hG k).1, ← range_comp]
      exact congrArg range
        (Fin.snoc_castSucc (α := fun _ => ℝ → EuclideanSpace ℝ (Fin 3)) (circle (Real.exp (-1)) 0)
          G₁.curve k).symm
    · erw [finSuccEquivLast_symm_none]
      exact Fin.snoc_last (α := fun _ => ℤ) ..
    · erw [finSuccEquivLast_symm_some]
      exact (Fin.snoc_castSucc (α := fun _ => ℤ) _ _ k).trans
        (((hnum k).trans (hG k).2).trans (hothers _ (hne k)).2.symm)
  exact (hLL'.trans _ _ _ (.rel _ _ (.inl hstep))).trans _ _ _
    ((hdel hfar n hL₅).trans _ _ _ (.symm _ _ (.rel _ _ (.inl hiso))))

end SpatialFramedLink

end Canon
