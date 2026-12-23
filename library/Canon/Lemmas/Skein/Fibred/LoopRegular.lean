/-
A band germ with a standard loop beside it is regular over the square of the loop.
-/
import Canon.Lemmas.Skein.Fibred.ChartChange
import Canon.Lemmas.Skein.Fibred.JoinBands
import Canon.Lemmas.Skein.Fibred.LoopShadow
import Canon.Lemmas.Skein.Fibred.StripTwist

/-!
# Regularity of a standard loop

Let `a` be a standard loop beside the band germ `g` over a square of a fibre chart
(`Skein.Fibred.IsLoopGerm`).  Over the open square the germ `g` has no point, and the germ `g`
with the loop added has only the points of the loop: the circle of radius `3/2` of the chart,
whose shadow is an embedded circle, and along which the flat annulus is nowhere vertical.  So
both germs are regular over the square.

## Main results

* `Skein.Fibred.IsLoopGerm.isRegularGermOver`: both germs are regular over the open square.
-/

open scoped Manifold ContDiff Topology

open Set Filter

noncomputable section

namespace Skein.Fibred

open Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-- **A band germ with a standard loop beside it is regular over the square**, and so is the
band germ alone.  The germ alone has no point over the square; with the loop, the only core
points over the square are those of the loop, a circle which is embedded in the base and along
which the loop is nowhere vertical. -/
theorem IsLoopGerm.isRegularGermOver {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    {ρ : ℝ} {n : ℕ} {g : Fin n → ℝ × ℝ → M} {a : ℝ × ℝ → M} (h : IsLoopGerm o p e ψ ρ g a)
    (hg : IsBandGerm I (Fin.append g fun _ : Fin 1 => a)) :
    IsRegularGermOver o p g (e.symm '' {v | |v 0| < ρ ∧ |v 1| < ρ}) ∧
      IsRegularGermOver o p (Fin.append g fun _ : Fin 1 => a)
        (e.symm '' {v | |v 0| < ρ ∧ |v 1| < ρ}) := by
  -- no point of a core of `g` lies over the square
  have hfree : ∀ i s, p (g i (s, 0)) ∉ e.symm '' {v | |v 0| < ρ ∧ |v 1| < ρ} := by
    rintro i s ⟨v, hv, hveq⟩
    have hint : I.IsInteriorPoint (g i (s, 0)) := by
      have := hg.2.2.2.2 (Fin.castAdd 1 i) s
      rwa [Fin.append_left] at this
    exact h.proj_ne hint hv.1 hv.2 hveq.symm
  have hlast : ∀ j : Fin 1, Fin.natAdd n j = Fin.last n := fun j => by
    rw [Fin.fin_one_eq_zero j]
    rfl
  -- a core point of the germ with the loop over the square is a point of the loop
  have hloop : ∀ (i : Fin (n + 1)) (s : ℝ),
      p (Fin.append g (fun _ : Fin 1 => a) i (s, 0)) ∈ e.symm '' {v | |v 0| < ρ ∧ |v 1| < ρ} →
      i = Fin.last n := by
    intro i s hW
    induction i using Fin.addCases with
    | left j =>
      rw [Fin.append_left] at hW
      exact absurd hW (hfree j s)
    | right j => exact hlast j
  have happ : ∀ q : ℝ × ℝ, Fin.append g (fun _ : Fin 1 => a) (Fin.last n) q = a q := by
    intro q
    rw [← hlast 0, Fin.append_right]
  -- two core points over the square with the same shadow are the same parameter point
  have hsame : ∀ (i j : Fin (n + 1)) (s s' : ℝ),
      p (Fin.append g (fun _ : Fin 1 => a) i (s, 0)) ∈ e.symm '' {v | |v 0| < ρ ∧ |v 1| < ρ} →
      p (Fin.append g (fun _ : Fin 1 => a) i (s, 0)) =
        p (Fin.append g (fun _ : Fin 1 => a) j (s', 0)) → i = j ∧ ∃ k : ℤ, s' = s + k := by
    intro i j s s' hW hss
    have hi := hloop i s hW
    have hj := hloop j s' (hss ▸ hW)
    subst hi
    subst hj
    rw [happ, happ, h.proj_core, h.proj_core] at hss
    have hinj : Function.Injective e.symm := by
      have := e.symm.injOn
      rwa [e.symm_source, h.chart.target_eq, injOn_univ] at this
    exact ⟨rfl, exists_int_of_shadowL_tiltedBand_zero_eq (hinj hss)⟩
  refine ⟨⟨⟨fun _ _ _ i s hW => absurd hW (hfree i s),
    fun _ _ _ i _ s _ hW => absurd hW (hfree i s),
    fun i _ _ s _ _ hW => absurd hW (hfree i s)⟩,
    fun _ _ _ i s hW => absurd hW (hfree i s)⟩, ⟨?_, ?_⟩⟩
  · refine isRegularOver_of_exists_isFibreChart hg.isCoreSystem (fun i s hW => ?_)
      (fun i j s s' hW hss hne => absurd (hsame i j s s' hW hss) hne)
      (fun i j k s s' s'' hW hss _ => Or.inl (hsame i j s s' hW hss))
    have hi := hloop i s hW
    subst hi
    refine ⟨e, ψ, h.chart, (h.chart.mem_symm_image_iff.1 hW).1, fun h0 => ?_⟩
    apply h.twistDet_ne_zero s
    rw [twistDet, h0]
    simp [planeDet]
  · intro e' ψ' h' i s hW hsrc' h0
    have hi := hloop i s hW
    subst hi
    have hint := hg.2.2.2.2 (Fin.last n) s
    exact absurd (h'.twistDet_eq_zero_of_twistDet_eq_zero h.chart hg.1 (Fin.last n)
      (h'.mem_range _ hint hsrc') (h.chart.mem_range _ hint (h.chart.mem_symm_image_iff.1 hW).1)
      h0) (h.twistDet_ne_zero s)

end Skein.Fibred
