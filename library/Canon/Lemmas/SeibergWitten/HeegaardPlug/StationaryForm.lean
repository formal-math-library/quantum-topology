/-
The two-forms of the zeros of stationary solutions.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Coordinates
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StationaryOn
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SteadyOn
import Canon.Lemmas.SeibergWitten.LargeField.WindingTime

/-!
# The two-forms of constant paths

The two-form of the zeros of a constant path is that of the spinor on the three-manifold, where the
field has length one.

## Main result

* `SeibergWitten.HeegaardPlug.PathSequence.IsStationaryOn.eventually_form_eq`
-/

open EmbeddedContact SeibergWitten.LargeField Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug.PathSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {P : PathSequence o} {G : ExactField o} {V : Set M}
  {x : ℕ → MonopoleFloer.Field M} {y : M}

/-- **The two-forms of constant paths** do not depend on the time and vanish in its direction, where
the field has length one. -/
theorem IsStationaryOn.eventually_form_eq (h : P.IsStationaryOn G V x) (hyV : y ∈ V)
    (hy : ∀ᶠ z in 𝓝 y, G.field z ⬝ᵥ G.field z = 1) : ∀ᶠ z in 𝓝 y, ∀ n t,
      P.form n (t, z) = P.form n (0, z) ∧ ∀ w, P.form n (t, z) ![(1, 0), w] = 0 := by
  obtain ⟨v, hv, hv1, hvG⟩ := exists_unit_field_eventuallyEq G.contMDiff hy
  obtain ⟨O, hO, hOo, hyO⟩ := mem_nhds_iff.1 hvG
  filter_upwards [hOo.mem_nhds hyO] with z hz n t
  have hx := (h.isPathAt n 0 y hyV).smooth
  have hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (SeibergWitten.direction G.isFrame fun y => G.vector (P.direction y) y) :=
    h.field_eq n ▸ P.contMDiff_direction_field n
  have hd1 (y : M) : SeibergWitten.direction G.isFrame (fun y => G.vector (P.direction y) y) y ⬝ᵥ
      SeibergWitten.direction G.isFrame (fun y => G.vector (P.direction y) y) y = 1 :=
    h.field_eq n ▸ P.direction_field_self n y
  have hP : IsWindingForm G.isFrame (fun y => G.vector (P.direction y) y) G.field (fun _ => x n)
      (P.form n) := by
    have h1 := P.isWindingForm n
    rwa [h.path_eq n, h.field_eq n] at h1
  obtain ⟨τ, hτ⟩ := exists_isWindingForm (he := G.isFrame) hd hd1 hv hx
  have hs : IsSameOn G.isFrame G.isFrame (fun y => G.vector (P.direction y) y)
      (fun y => G.vector (P.direction y) y) v G.field O :=
    ⟨hOo, fun _ _ _ => rfl, fun _ _ => rfl, fun y hy => hO hy⟩
  have h1 {τ'} (hτ' : IsWindingForm G.isFrame (fun y => G.vector (P.direction y) y) v
      (fun _ => x n) τ') (s : ℝ) : τ' (s, z) = P.form n (s, z) :=
    hs.eq_of_isWindingForm hd hd1 hv hv1 hτ' hP hz
  refine ⟨?_, fun w => ?_⟩
  · have h2 := h1 (hτ.comp_raise t) 0
    rw [← h1 hτ t, ← h2]
    simp [raise]
  · rw [← h1 hτ t]
    have h2 (k : Fin 3) : τ (t, z) ![(1, 0), (0, G.frame k z)] = 0 := by
      have h3 := hτ.abs_apply_time_le hd hd1 hv hv1 hx t z k
      simpa using h3
    let T := (τ (t, z)).toMultilinearMap.toLinearMap ![(1, 0), 0] 1
    have hT (w : ℝ × EuclideanSpace ℝ (Fin 3)) : τ (t, z) ![(1, 0), w] = T w :=
      congrArg (τ (t, z)) (funext (Fin.forall_fin_two.2 ⟨by simp, by simp⟩))
    have h3 : w = w.1 • ((1, 0) : ℝ × EuclideanSpace ℝ (Fin 3)) + ∑ k, G.coord z w.2 k •
        ((0, G.frame k z) : ℝ × EuclideanSpace ℝ (Fin 3)) := by
      refine Prod.ext (by simp [Prod.fst_sum]) ?_
      simp only [Prod.snd_add, Prod.smul_mk, smul_zero, Prod.snd_sum, zero_add]
      exact (G.vector_coord z w.2).symm
    rw [hT, h3, map_add, map_smul, map_sum, ← hT, (τ (t, z)).map_eq_zero_of_eq _ (i := 0) (j := 1)
      rfl (by simp), smul_zero, zero_add]
    exact Finset.sum_eq_zero fun k _ => by rw [map_smul, ← hT, h2, smul_zero]

end SeibergWitten.HeegaardPlug.PathSequence
