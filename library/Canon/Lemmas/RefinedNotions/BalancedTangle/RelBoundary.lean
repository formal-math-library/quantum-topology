/-
Isotopy of balanced tangles relative to the boundary.
-/
import Canon.Lemmas.FurtherTheorems.BraidDetection.Deformation
import Canon.Lemmas.RefinedNotions.BalancedTangle.Families
import Canon.Lemmas.RefinedNotions.BalancedTangle.Standardised

/-!
# Isotopy relative to the boundary

Two balanced tangles are isotopic relative to the boundary exactly when they are isotopic and have
the same ends: as the ends keep their order in an isotopy, they do not turn around each other.

## Main results

* `RefinedNotions.BalancedTangle.isotopicRelBoundary_iff`
-/

open Set Knot FurtherTheory.TangleClosure FurtherTheorems.BraidDetection
open scoped ContDiff

noncomputable section

namespace RefinedNotions.BalancedTangle

variable {n c : ℕ} {T T' : BalancedTangle n c}

/-- **Isotopic tangles with the same ends** are joined relative to the boundary. -/
theorem joinedRel_of_isotopic_of_ends (h : T.Isotopic T')
    (he : range (endPoint T) = range (endPoint T')) : JoinedRel T T' := by
  obtain ⟨θ, hθ, δ, hδ, hf⟩ := exists_fits (F := fun _ => T)
    (fun i => (T.arc_contDiff i).comp contDiff_snd) fun _ _ _ _ _ _ _ _ _ h => h
  replace hf := hf 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨σ, hσs, hσ, h0, h1⟩ := exists_transition
  obtain ⟨π, hπ⟩ := exists_perm (endPoint_injective T) (endPoint_injective T') he
  have hm := fun u => moves_slide (T := T) rfl hθ hδ (hσ u) hf
  have hm' := fun u => moves_slide (T := T') he hθ hδ (hσ u) hf
  have hsm : ∀ a : ℝ → ℂ × ℝ, ContDiff ℝ ∞ a → ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      lift (slide (endPoint T) θ δ (σ q.1)) (a q.2) := fun a ha =>
    (contDiff_slide (e := fun k _ => endPoint T k) (fun _ => contDiff_const) contDiff_const
      contDiff_const (fun _ => hδ.ne') (hσs.comp contDiff_fst) (ha.comp contDiff_snd)).prodMk
      (contDiff_snd.comp (ha.comp contDiff_snd))
  have hid : lift (slide (endPoint T) θ δ (σ 0)) = id := by
    rw [h0]
    exact funext fun p => Prod.ext (slide_zero _ _ _ p) rfl
  have key : JoinedRel (push T (hm 0)) (push T' (hm' 0)) :=
    exists_isotopy_of_families (F := fun u => push T (hm u)) (F' := fun u => push T' (hm' u))
      (fun i => hsm _ (T.arc_contDiff i)) (fun j => hsm _ (T.circle_contDiff j))
      (fun i => hsm _ (T'.arc_contDiff i)) (fun j => hsm _ (T'.circle_contDiff j))
      (fun i t ht => by
        obtain ⟨b, rfl⟩ : ∃ b : Bool, (bif b then 1 else 0 : ℝ) = t := by
          rcases ht with rfl | rfl
          exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
        exact ⟨(π (i, b)).1, bif (π (i, b)).2 then 1 else 0, by cases (π (i, b)).2 <;> simp,
          fun u => congrArg (lift _) (hπ (i, b)).symm⟩)
      (joinedRel_of_isotopic h _ _ ⟨θ, hθ, δ, hδ, hf, by rw [carrier_push, h1]⟩
        ⟨θ, hθ, δ, hδ, hf.congr hπ, by rw [carrier_push, h1, slide_congr hπ]⟩)
  exact (joinedRel_of_carrier_eq (by rw [carrier_push, hid, image_id])).trans
    (key.trans (joinedRel_of_carrier_eq (by rw [carrier_push, hid, image_id])))

/-- **Isotopy relative to the boundary is isotopy of tangles with the same ends.** -/
theorem isotopicRelBoundary_iff : T.IsotopicRelBoundary T' ↔
    T.Isotopic T' ∧ T.carrier ∩ endDiscs = T'.carrier ∩ endDiscs := by
  refine ⟨fun h => ⟨isotopic_of_isotopicRelBoundary h, ?_⟩, fun ⟨h, he⟩ => ?_⟩
  · obtain ⟨F, -, -, h0, h1, hend⟩ := exists_family_of_isotopicRelBoundary h
    have key : endPoint (F 0) = endPoint (F 1) := funext fun ⟨i, b⟩ => by
      cases b
      exacts [(hend 0 i).1.trans (hend 1 i).1.symm, (hend 0 i).2.trans (hend 1 i).2.symm]
    rw [← h0, ← h1, ← range_endPoint, key, range_endPoint]
  · rw [← range_endPoint, ← range_endPoint] at he
    obtain ⟨H, hH, e⟩ := joinedRel_of_isotopic_of_ends h he
    exact isotopicRelBoundary_of_isAmbientIsotopyRel hH e

end RefinedNotions.BalancedTangle
