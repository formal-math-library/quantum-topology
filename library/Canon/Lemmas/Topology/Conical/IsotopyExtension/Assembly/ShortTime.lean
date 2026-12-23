/-
Short times from isotopy extension.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Scale

/-!
# Short times from isotopy extension

Where isotopies with tracks in open sets extend, every isotopy extends for a short time over a
compact set of points where it is defined at time zero, as its tracks then stay near the points.

## Main results

* `Topology.IsotopyExtensionIn.exists_short_solution`.
-/

open Set Filter

noncomputable section

namespace Topology

open PartialFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Y : ConicallySmoothStratifiedSpace} {O : Set Y.carrier}

/-- Isotopies extend for a short time where isotopies extend. -/
theorem IsotopyExtensionIn.exists_short_solution (hO : IsotopyExtensionIn Y O)
    {W : Set (E × Y.carrier)} (hW : IsOpen W) (hWO : W ⊆ univ ×ˢ O)
    {H : PartialFamily (ℝ × E) Y} (hH : H.StartsAtId) {C : Set (E × Y.carrier)}
    (hC : IsCompact C) (hCW : C ⊆ W ∩ H.sourceAtZero) {A : Set (E × Y.carrier)}
    (hA : IsClosed A) (hHA : H.FixedNear A) :
    ∃ T ∈ Ioc (0 : ℝ) 1, ∃ Ψ, (H.scale T).Solves Ψ C W A := by
  let f : ℝ × (E × Y.carrier) → (ℝ × E) × Y.carrier := fun q => ((q.1, q.2.1), q.2.2)
  have hf : Continuous f := by fun_prop
  have hΩ : IsOpen ((f ⁻¹' H.source) ∩
      (fun q : ℝ × (E × Y.carrier) => (q.2.1, H.fn (f q))) ⁻¹' W) :=
    (continuous_snd.fst.continuousOn.prodMk
      (H.continuousOn_fn.comp hf.continuousOn fun q hq => hq)).isOpen_inter_preimage
        (H.open_source.preimage hf) hW
  obtain ⟨J, N, hJ, -, hJ0, hCN, hJN⟩ := generalized_tube_lemma (s := {(0 : ℝ)})
    isCompact_singleton hC hΩ (by
      rintro ⟨τ, z⟩ ⟨rfl, hz⟩
      exact ⟨(hCW hz).2, show (z.1, H.fn ((0, z.1), z.2)) ∈ W by
        rw [hH _ _ (hCW hz).2]; exact (hCW hz).1⟩)
  obtain ⟨r, hr, hrJ⟩ := Metric.isOpen_iff.1 hJ 0 (hJ0 rfl)
  set T := min (r / 2) 1
  have hT : 0 < T := lt_min (half_pos hr) one_pos
  obtain ⟨Ψ, hΨ⟩ := hO E (H.scale T) C W A (hH.scale T) hC hW hWO hA (hHA.scale T)
    fun z hz τ hτ => by
      have hb : T * τ ∈ J := hrJ (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hT.le hτ.1)]
        exact lt_of_le_of_lt ((mul_le_of_le_one_right hT.le hτ.2).trans (min_le_left _ _))
          (half_lt_self hr))
      obtain ⟨h1, h2⟩ := hJN (a := (T * τ, z)) ⟨hb, hCN hz⟩
      exact ⟨(mem_scale_source _ _).2 h1, by rw [scale_fn]; exact h2⟩
  exact ⟨T, ⟨hT, min_le_right _ _⟩, Ψ, hΨ⟩

end Topology
