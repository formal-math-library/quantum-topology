/-
Isotopies and reflections keep the framing numbers of attaching links in the three-sphere.
-/
import Canon.Lemmas.Knot.SphereLinkingClass
import Canon.Lemmas.Published5.BallRestriction
import Canon.Lemmas.Published5.Cerf.BallDiagram

/-!
# Framing numbers and isotopies

The framing of a component of an attaching link in the boundary of the unit ball of four-space is an
integer.  Isotopies of four-space that keep the ball, isotopies in the sphere and reflections of the
solid tori keep it.

## Main results

* `Published5.Cerf.Ball.framing_eq_of_ambientIsotopy`: isotopies of four-space keep framings.
* `Published5.Cerf.Ball.framing_eq_of_isotopy`: isotopies in the sphere keep framings.
* `Published5.Cerf.Ball.framing_eq_of_reflection`: reflections of the solid tori keep framings.
-/

open Manifold Metric Set
open scoped Manifold ContDiff

noncomputable section

namespace Published5.Cerf.Ball

/-- A diffeomorphism of four-space that keeps the unit ball restricts to the unit sphere. -/
theorem exists_sphere_diffeomorph
    {ψ : EuclideanSpace ℝ (Fin 4) ≃ₘ⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4)}
    (h : ∀ x, emptyLink.cut (ψ x) ≤ 0 ↔ emptyLink.cut x ≤ 0) :
    ∃ Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ∀ x, (Φ x : EuclideanSpace ℝ (Fin 4)) = ψ x := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h1 (x : EuclideanSpace ℝ (Fin 4)) : x ∈ closedBall 0 1 ↔ emptyLink.cut x ≤ 0 := by
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg x)]
    exact (sub_nonpos (a := ‖x‖ ^ 2) (b := 1)).symm
  have h2 : ψ ⁻¹' sphere 0 1 = sphere 0 1 := by
    rw [← frontier_closedBall (0 : EuclideanSpace ℝ (Fin 4)) one_ne_zero]
    refine (ψ.toHomeomorph.preimage_frontier _).trans (congrArg frontier ?_)
    ext x
    exact (h1 (ψ x)).trans ((h x).trans (h1 x).symm)
  have h3 (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ψ x ∈ sphere 0 1 :=
    (Set.ext_iff.1 h2 x).2 x.2
  have h4 (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ψ.symm x ∈ sphere 0 1 :=
    (Set.ext_iff.1 h2 _).1 (by simp)
  exact ⟨{ toFun := fun x => ⟨ψ x, h3 x⟩
           invFun := fun x => ⟨ψ.symm x, h4 x⟩
           left_inv := fun x => Subtype.ext (ψ.symm_apply_apply _)
           right_inv := fun x => Subtype.ext (ψ.apply_symm_apply _)
           contMDiff_toFun := ContMDiff.codRestrict_sphere (ψ.contMDiff.comp contMDiff_coe_sphere) _
           contMDiff_invFun :=
             ContMDiff.codRestrict_sphere (ψ.symm.contMDiff.comp contMDiff_coe_sphere) _ },
    fun _ => rfl⟩

variable {L L' : AttachingLink (EuclideanSpace ℝ (Fin 4))} {hL : ∀ x, L.cut x = 0 → ‖x‖ = 1}
  {hL' : ∀ x, L'.cut x = 0 → ‖x‖ = 1} {i : Fin L.numTubes} {i' : Fin L'.numTubes}

/-- The framing of a component is its linking number with a parallel. -/
theorem framing_framedLink :
    (framedLink hL).framing i = ((tube hL).corePair i).sphereLinkingNumber 0 1 := rfl

/-- An isotopy of four-space that keeps the unit ball keeps the framing of a solid torus. -/
theorem framing_eq_of_ambientIsotopy
    {ψ : ℝ → EuclideanSpace ℝ (Fin 4) ≃ₘ⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4)}
    (hψ : IsCompactlySupportedIsotopy (𝓡 4) ψ)
    (hb : ∀ x, emptyLink.cut (ψ 1 x) ≤ 0 ↔ emptyLink.cut x ≤ 0)
    (h : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → L'.tube i' (t, w) = ψ 1 (L.tube i (t, w))) :
    (framedLink hL').framing i' = (framedLink hL).framing i := by
  obtain ⟨Φ, hΦ⟩ := exists_sphere_diffeomorph hb
  have h1 : (tube hL').corePair i' = ((tube hL).corePair i).mapDiffeo Φ :=
    Knot.Link.ext fun a t => Subtype.ext ((h t _ (norm_shrink_le _)).trans
      (hΦ ((tube hL).corePair i a t)).symm)
  have h2 (x : EuclideanSpace ℝ (Fin 4)) : emptyLink.cut x ≤ 0 ↔ ‖x‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg x)]
    exact sub_nonpos (a := ‖x‖ ^ 2) (b := 1)
  rw [framing_framedLink, framing_framedLink, h1]
  exact Knot.Link.sphereLinkingNumber_mapDiffeo _ Φ (preserves_of_det_pos
    ((ψ 1).contMDiff.contDiff.differentiable (by simp))
    (fun y hy => (h2 _).1 ((hb y).2 ((h2 y).2 hy))) (det_fderiv_pos hψ 1)
    (Φ.mdifferentiable (by simp)) hΦ) 0 1

/-- An isotopy of a solid torus in the sphere keeps the framing. -/
theorem framing_eq_of_isotopy {T : ℝ → Fin L.numTubes → ℝ × ℂ → EuclideanSpace ℝ (Fin 4)}
    (hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 4) ∞
      fun p : ℝ × ℝ × ℂ => T p.1 i p.2) (hT : ∀ s, IsTubeFamily L.cut (T s))
    (h0 : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → T 0 i (t, w) = L.tube i (t, w))
    (h1 : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → T 1 i (t, w) = L'.tube i' (t, w)) :
    (framedLink hL').framing i' = (framedLink hL).framing i := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let F (s : ℝ) := (tube (L := L.withTubes (hT s)) hL).corePair i
  have hF : Knot.Link.IsSmoothFamily F := fun a => by
    refine ContMDiff.codRestrict_sphere (f := fun p : ℝ × ℝ => T p.1 i (p.2, shrink (a : ℕ))) ?_ _
    exact hs.comp (contMDiff_fst.prodMk (contMDiff_snd.prodMk contMDiff_const))
  have h2 : (tube hL').corePair i' = F 1 :=
    Knot.Link.ext fun a t => Subtype.ext (h1 t _ (norm_shrink_le _)).symm
  have h3 : F 0 = (tube hL).corePair i :=
    Knot.Link.ext fun a t => Subtype.ext (h0 t _ (norm_shrink_le _))
  rw [framing_framedLink, framing_framedLink, h2, ← h3]
  exact ((Knot.Link.isotopic_of_isSmoothFamily hF 0 1).sphereLinkingNumber_eq 0 1).symm

/-- Reflections of a solid torus keep the framing. -/
theorem framing_eq_of_reflection {a b : Bool}
    (h : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → L'.tube i' (t, w) =
      L.tube i (bif a then -t else t, bif b then (starRingEnd ℂ) w else w)) :
    (framedLink hL').framing i' = (framedLink hL).framing i := by
  have h1 : (tube hL').corePair i' = ((tube hL).corePair i).reorient fun _ => a :=
    Knot.Link.ext fun c t => Subtype.ext ((h t _ (norm_shrink_le _)).trans
      (congrArg (L.tube i) (Prod.ext rfl (by cases b <;> simp [← shrink_conj]))))
  rw [framing_framedLink, framing_framedLink, h1, Knot.Link.sphereLinkingNumber_reorient]
  cases a <;> simp

end Published5.Cerf.Ball
