/-
The spinor is small near the short orbit when the label of a path changes.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelSlices

/-!
# Paths whose labels change

A path of pairs is near two generators at two times, with different numbers of points of the short
orbit. Between these times its spinor is small at some point of a circle about this orbit.

## Main result

* `SeibergWitten.HeegaardPlug.IsNearLabel.exists_mem_smallSet`
-/

open Filter HeegaardFloer MeasureTheory Metric Set SymmetricProductSpace Topology
open EmbeddedContact (discDensity)
open SeibergWitten.LargeField (alphaPart alphaPath)
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **The spinor is small near the short orbit** between two labels with different numbers of points
of this orbit. -/
theorem IsNearLabel.exists_mem_smallSet {M S : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
    {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
    {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L ε s s' : ℝ}
    {F : PlugField o ι a b c thin T L} {P : PathSequence o} {y y' : SymmetricProductSpace S g}
    {k m n : ℕ} (h : IsNearLabel P F ε y k n s) (h' : IsNearLabel P F ε y' m n s') (hkm : k ≠ m)
    (hF : F.IsThin) (hD : IsPlugDiagram a b c T) (hε : F.IsFine ε)
    (hy : ∀ p ∈ points y, p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b)
    (hPF : P.field n = F.toExactField) (hP : MonopoleFloer.IsSmoothFamily (P.path n)) :
    ∃ t ∈ uIcc s s', ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
      (t, F.short (0, F.short.radius / 2 * ζ)) ∈ P.smallSet n := by
  by_contra! h0
  obtain ⟨U, hU, hFU, hU1⟩ :=
    eventually_nhdsSet_iff_exists.1 (hF.eventually_dotProduct_self hD.lt)
  have hE := hε.isLabelDisc_short hy hD
  let f (t : ℝ) : ℝ := ∫ ζ in ball 0 1, discDensity (P.form n)
    (fun ζ => (t, F.short (0, F.short.radius / 2 * ζ))) ζ
  -- nearby times
  have key {t t' : ℝ} (ht : t ∈ uIcc s s') (ht' : t' ∈ uIcc s s')
      (h1 : ∀ z ∈ F.screen, ‖(P.path n t').2 z - (P.path n t).2 z‖ < 1 / 16) : f t' = f t := by
    refine (P.isWindingForm n).integral_discDensity_eq (P.contMDiff_direction_field n)
      (P.direction_field_self n) (P.contMDiff_direction_field n) (P.direction_field_self n)
      (P.field n).contMDiff (P.field n).contMDiff hP hP (P.isWindingForm n)
      (hE.contMDiffOn.continuousOn.isOpen_inter_preimage isOpen_ball hU)
      (fun ζ hζ => ⟨closedBall_subset_ball (by norm_num) hζ,
        hFU (hE.mem_screen ζ (mem_closedBall_zero_iff.1 hζ))⟩)
      (hE.contMDiffOn.mono inter_subset_left)
      (fun ζ hζ => ⟨by rw [hPF]; exact hU1 _ hζ.2, rfl, rfl⟩) fun ζ hζ => ?_
    have h2 := h0 t ht ζ hζ
    have h3 := h0 t' ht' ζ hζ
    have h4 := h1 _ (hE.mem_screen ζ hζ.le)
    have h5 := hU1 _ (hFU (hE.mem_screen ζ hζ.le))
    rw [mem_smallSet_iff hPF, not_lt] at h2 h3
    set z := F.short (0, F.short.radius / 2 * ζ)
    have h6 (t : ℝ) : alphaPath (P.field n).isFrame (fun z => (P.field n).vector (P.direction z) z)
        (P.field n).field (P.path n) t z =
          alphaPart (F.field z) (P.direction z) ((P.path n t).2 z) := by
      rw [alphaPath, P.direction_eq, hPF]
    have h7 : alphaPart (F.field z) (P.direction z) ((P.path n t').2 z) -
        alphaPart (F.field z) (P.direction z) ((P.path n t).2 z) =
          alphaPart (F.field z) (P.direction z) ((P.path n t').2 z - (P.path n t).2 z) := by
      simp only [alphaPart, mul_sub, sub_mul]
      module
    have h8 : ‖alphaPart (F.field z) (P.direction z) ((P.path n t').2 z - (P.path n t).2 z)‖ ≤
        ‖(P.path n t').2 z - (P.path n t).2 z‖ :=
      le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq
        (LargeField.norm_sq_eq h5 (P.direction_self z)).symm) (norm_nonneg _)
    rw [h6, h6, h7]
    exact ⟨h2, h3, h8.trans_lt (h4.trans_le (by
      by_contra! h9
      nlinarith [norm_nonneg (alphaPart (F.field z) (P.direction z) ((P.path n t).2 z))]))⟩
  -- the number of zeros near the orbit does not change
  have h1 : f s = f s' := by
    refine isPreconnected_uIcc.induction₂' (fun t t' => f t = f t') (fun t ht => ?_)
      (fun _ _ _ _ _ _ => Eq.trans) left_mem_uIcc right_mem_uIcc
    have h1 : ∀ᶠ t' in 𝓝 t, ∀ z ∈ F.screen, ‖(P.path n t').2 z - (P.path n t).2 z‖ < 1 / 16 := by
      refine F.isCompact_screen.eventually_forall_of_forall_eventually fun z _ => ?_
      have h2 : Continuous fun p : ℝ × M => (P.path n p.1).2 p.2 := hP.2.continuous
      have h3 : Continuous fun p : ℝ × M => ‖(P.path n p.1).2 p.2 - (P.path n t).2 p.2‖ :=
        (h2.sub (h2.comp (continuous_const.prodMk continuous_snd))).norm
      exact h3.continuousAt.eventually_lt_const (by simp)
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with t' h1 ht'
    exact ⟨(key ht ht' h1).symm, key ht ht' h1⟩
  exact hkm (Nat.cast_injective (h.integral_short.symm.trans (h1.trans h'.integral_short)))

end SeibergWitten.HeegaardPlug
