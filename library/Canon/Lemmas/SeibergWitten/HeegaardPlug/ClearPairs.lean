/-
Pairs near a generator of a plug have no zeros over the rest of the surface.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelSlices
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PhaseClass

/-!
# Pairs near a generator

The spinor of a pair near a generator of the Heegaard diagram has no zeros over the rest of the
surface. So near such a pair the phases over this part do not change.

## Main results

* `SeibergWitten.HeegaardPlug.IsNearLabel.isClear`: near a generator there are no other zeros.
* `SeibergWitten.HeegaardPlug.PlugField.HasLabel.phaseClass_eq_one`: the phases do not change.
-/

open Complex HeegaardFloer Metric Set
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)}
  {F : PlugField o ι a b c thin T L} {A : Set S} {P : PathSequence o} {ε t : ℝ} {n k : ℕ}
  {x : SymmetricProductSpace S g}

/-- Near a generator the spinors have no zeros off the discs about its points. -/
theorem IsNearLabel.isClear (h : IsNearLabel P F ε x k n t)
    (hP : MonopoleFloer.IsSmoothFamily (P.path n)) (hPF : P.field n = F.toExactField)
    (hε : F.IsFine ε) (hA1 : Disjoint A (c.symm '' closedBall 0 1))
    (hA : ∀ p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b, Disjoint A (chartDisc p ε))
    (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) :
    F.IsClear P.direction A (P.path n t) := by
  refine ⟨hP.2.continuous.comp (Continuous.prodMk_right t), fun p hp t' ht' => ?_⟩
  have hp1 : p ∉ c.symm '' closedBall 0 1 := fun h => disjoint_left.1 hA1 hp h
  have h3 {q : S} (hq : q ∉ c.symm '' closedBall 0 1) {t : ℝ} (ht : t ∈ Ioo 1 2) :=
    F.mk_mem_source (fun h => hq ⟨0, by simp, h.symm⟩) ht
  have h4 : t' ∈ Ioo 1 2 := ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  have h5 : F.winding (F.page (p, t')) = exp (2 * π / T * (t' * I)) := by
    rw [F.winding_page _ (h3 hp1 h4), F.height_eq_zero _ hp1, ofReal_zero, zero_add]
  have h6 := alphaPart_ne_zero_of_notMem_smallSet (P.direction_eq n)
    (h.notMem t (by simp) (F.page (p, t')) ?_ ?_ ?_)
  · rwa [hPF] at h6
  · exact .inl (.inl (mem_iUnion₂.2 ⟨t', ht', 1, zero_le_one, by simpa using h5⟩))
  · rw [h5, show (2 * π / T * (t' * I) : ℂ) = (2 * π / T * t' : ℝ) * I by
      push_cast; ring, norm_exp_ofReal_mul_I]
    exact hε.lt_one.le
  · intro p' hp' q hq t'' ht'' h7
    have hp2 := mem_circleSet_of_mem_points hx hp'
    have hq1 := hε.notMem_basepoint hp2 (image_mono (ball_subset_ball (by linarith [hε.pos])) hq)
    obtain rfl : p = q := congrArg Prod.fst (F.page.injOn (h3 hp1 h4) (h3 hq1 ht'') h7)
    exact disjoint_left.1 (hA p' hp2) hp hq

namespace PlugField.HasLabel

variable {d : M → Fin 3 → ℝ} {z w w' : MonopoleFloer.Field M} [T2Space M] [CompactSpace M]
  (h : F.HasLabel d ε x k z) (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ y, d y ⬝ᵥ d y = 1)
  (hε : F.IsFine ε) (hA1 : Disjoint A (c.symm '' closedBall 0 1))
  (hA2 : ∀ p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b, Disjoint A (chartDisc p ε))
  (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
include h hd hd1 hε hA1 hA2 hx

/-- **Pairs near a pair with a label** have no zeros off the discs about the points of its
generator. -/
theorem isClear (hw : MonopoleFloer.IsSmoothField w) (hwz : ∀ p, ‖w.2 p - z.2 p‖ ≤ 1 / 16) :
    F.IsClear d A w := by
  have hw' : MonopoleFloer.IsSmoothFamily fun _ : ℝ => w :=
    ⟨hw.1.comp contMDiff_snd, hw.2.comp contMDiff_snd⟩
  obtain ⟨P, hP, hPd, hPw⟩ := PathSequence.exists_const F.toExactField hd hd1 hw'
  have hPs : MonopoleFloer.IsSmoothFamily (P.path 0) := hPw ▸ hw'
  simpa only [hPd, hPw] using (h P 0 0 hP hPd hPs fun _ _ p => hPw ▸ hwz p).isClear hPs hP
    hε hA1 hA2 hx

/-- **Pairs near a pair with a label** have the same phase. -/
theorem phaseClass_eq_one (hF : F.IsThin) (hA : IsCompact A) (hw : MonopoleFloer.IsSmoothField w)
    (hwz : ∀ p, ‖w.2 p - z.2 p‖ ≤ 1 / 16) (hw' : MonopoleFloer.IsSmoothField w')
    (hwz' : ∀ p, ‖w'.2 p - z.2 p‖ ≤ 1 / 16) : F.phaseClass d A w w' = 1 := by
  let v : ℝ → MonopoleFloer.Field M := fun t => w' + t • (w - w')
  have hv1 : v 1 = w := by simp [v]
  have hv0 : v 0 = w' := by simp [v]
  have key := PlugField.phaseClass_eq_one (F := F) (d := d) (v := v) (s := 0) (t := 1) hF
    (fun h => disjoint_left.1 hA1 h ⟨0, by simp, rfl⟩) hd1 hd.continuous hA ?_ ?_
  · rwa [hv1, hv0] at key
  · exact (hw'.2.continuous.comp continuous_snd).add
      (continuous_fst.smul ((hw.2.continuous.comp continuous_snd).sub
        (hw'.2.continuous.comp continuous_snd)))
  · intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    refine h.isClear hd hd1 hε hA1 hA2 hx ?_ fun p => ?_
    · exact ⟨hw'.1.add ((contMDiff_const (c := t) (I' := 𝓘(ℝ, ℝ))).smul (hw.1.sub hw'.1)),
        hw'.2.add ((contMDiff_const (c := t) (I' := 𝓘(ℝ, ℝ))).smul (hw.2.sub hw'.2))⟩
    · have h1 : w'.2 p + t • (w.2 p - w'.2 p) - z.2 p =
          (1 - t) • (w'.2 p - z.2 p) + t • (w.2 p - z.2 p) := by module
      refine (congrArg norm h1).trans_le ((norm_add_le _ _).trans ?_)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (by linarith [ht.2])]
      nlinarith [hwz p, hwz' p, ht.1, ht.2]

end PlugField.HasLabel

end SeibergWitten.HeegaardPlug
