/-
Monopoles of a datum are conjugate to monopoles of countably many fields which tend to the
constant solution along the ends.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndSolutions.Conjugate
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.EndFields
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.EndGauge
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.EndOperatorData
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.Energy

/-!
# Good representatives of the monopoles

A monopole is moved to the end field beyond distance one, read in the unitary gauge at the energy
of its level and moved to one of countably many fields by a conjugation which is one beyond some
distance, so it keeps the limit along the ends.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.PreData.exists_tendsto_representative`: a
  representative with the limit.
* `SeibergWitten.TorsionSide.TorusManifold.PreData.exists_good_representative`: one of the
  countably many fields.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Quaternion Manifold MeasureTheory Module

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.PreData

open Cylinder

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.PreData b)

/-- A conjugation which is one off a compact set keeps the limit along the ends. -/
theorem tendsto_conjugate {u : P.Field} {f : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)}
    {w : ℍ[ℝ] × (Fin 3 → ℝ)} (hf : Tendsto f (comap d.exhaustion atTop) (𝓝 w))
    {g : P.carrier → ℍ[ℝ]} {L : Set P.carrier} (hL : IsCompact L) (hgL : ∀ x ∉ L, g x = 1) :
    Tendsto (fun x => ((f x).1 * g x, (f x).2 + conjugationForm d.isFrame u g x))
      (comap d.exhaustion atTop) (𝓝 w) := by
  obtain ⟨B, hB⟩ := (hL.image d.contMDiff_exhaustion.continuous).bddAbove
  refine hf.congr' ?_
  filter_upwards [(eventually_gt_atTop B).comap d.exhaustion] with x hx
  have hxL : x ∉ L := fun h => absurd (hB (mem_image_of_mem _ h)) (not_le.2 hx)
  rw [conjugationForm_congr (g' := fun _ => (1 : ℍ[ℝ]))
      (eventually_of_mem (hL.isClosed.isOpen_compl.mem_nhds hxL) hgL),
    conjugationForm_one, hgL x hxL, mul_one, add_zero]

/-- **A representative tending to the constant solution along the ends.** -/
theorem exists_tendsto_representative {u : P.Field} {f : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hu : IsEndField d.isFrame d.endField u)
    (hf : IsEndMonopole d.isFrame u (d.form u) d.reference f) :
    ∃ (v : P.Field) (f' : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)),
      IsConjugate d.isFrame (u, f) (v, f') ∧ IsEndField d.isFrame d.endField v ∧
      IsEndMonopole d.isFrame v (d.form v) d.reference f' ∧
      Tendsto f' (comap d.exhaustion atTop)
        (𝓝 (((2 * Real.sqrt d.strength : ℝ) : ℍ[ℝ]), 0)) := by
  rcases eq_or_ne P.numEnds 0 with hE | hE
  · refine ⟨u, f, IsConjugate.refl _, hu, hf, ?_⟩
    have hneg : ∀ x, ¬0 < d.exhaustion x := fun x hx =>
      ((d.exhaustion_pos_iff x).1 hx).elim fun i _ => (hE ▸ i).elim0
    rw [show comap d.exhaustion atTop = ⊥ from empty_mem_iff_bot.1
      (mem_of_superset (preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))) fun x hx => hneg x hx)]
    exact tendsto_bot
  obtain ⟨v₁, f₁, h₁, hv₁, hf₁, hd₁⟩ := d.exists_isConjugate_endField hu hf
  obtain ⟨𝓛, B₀, h𝓛, hd₀⟩ := d.exists_isControlled
  obtain ⟨B, hB⟩ := exists_energy_le_level (b := b) hE d.strength B₀ (∑ j, d.periods j *
    IsTuraevClass.degree P.orientation d.isFrame (d.circleMap j) v₁)
  obtain ⟨T, _, t, _, ht, hrep⟩ := exists_unitary_representative (b := b) d.strength_pos h𝓛 B₀ B
  obtain ⟨hi, hI⟩ := hB 𝓛 d hd₀ v₁ f₁ hv₁ hf₁ hd₁ le_rfl
  obtain ⟨v₂, f₂, h₂, hv₂, hf₂, -, hrate⟩ := hrep d hd₀ v₁ f₁ hv₁ hf₁ hd₁ hi hI
  exact ⟨v₂, f₂, h₁.trans h₂, hv₂, hf₂,
    d.tendsto_of_rate ht fun m x hx => (hrate m).2.2 x hx⟩

/-- **Good representatives**: given countably many end fields which represent all of them by
conjugations which are one beyond some distance, every monopole is conjugate to one of one of
these fields which tends to the constant solution and whose field is the end field far out. -/
theorem exists_good_representative {S : Set P.Field}
    (hS : ∀ u, IsEndField d.isFrame d.endField u → ∃ v ∈ S, ∃ (m : ℕ) (g : P.carrier → ℍ[ℝ]),
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g ∧ (∀ x, normSq (g x) = 1) ∧
      (∀ x, imQ (direction d.isFrame v x) = star (g x) * imQ (direction d.isFrame u x) * g x) ∧
      ∀ x, (m : ℝ) < d.exhaustion x → g x = 1 ∧
        direction d.isFrame u x = direction d.isFrame d.endField x ∧
        direction d.isFrame v x = direction d.isFrame d.endField x)
    {u : P.Field} {f : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hu : IsEndField d.isFrame d.endField u)
    (hf : IsEndMonopole d.isFrame u (d.form u) d.reference f) :
    ∃ v ∈ S, ∃ (f' : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)) (T : ℝ),
      IsConjugate d.isFrame (u, f) (v, f') ∧
      IsEndMonopole d.isFrame v (d.form v) d.reference f' ∧
      (∀ x, T < d.exhaustion x → direction d.isFrame v x = direction d.isFrame d.endField x) ∧
      Tendsto f' (comap d.exhaustion atTop)
        (𝓝 (((2 * Real.sqrt d.strength : ℝ) : ℍ[ℝ]), 0)) := by
  obtain ⟨v₁, f₁, h₁, hv₁, hf₁, hlim⟩ := d.exists_tendsto_representative hu hf
  obtain ⟨v, hvS, m, g, hg, hg1, hgc, hgo⟩ := hS v₁ hv₁
  have hL : ∀ x ∉ {x | d.exhaustion x ≤ (m : ℝ)}, g x = 1 := fun x hx => (hgo x (not_le.1 hx)).1
  have h₂ : IsConjugate d.isFrame (v₁, f₁)
      (v, fun x => ((f₁ x).1 * g x, (f₁ x).2 + conjugationForm d.isFrame v₁ g x)) :=
    ⟨g, hg, hg1, hgc, fun x => rfl⟩
  refine ⟨v, hvS, _, m, h₁.trans h₂, ?_, fun x hx => (hgo x hx).2.2,
    d.tendsto_conjugate hlim (d.isCompact_le m) hL⟩
  rw [show d.form v = d.form v₁ from (d.form_conjugate _ _ h₂).symm]
  exact hf₁.conjugate_of_eq_one
    (contMDiff_direction d.isFrame v₁ hv₁.contMDiff hv₁.ne_zero)
    (fun x => dotProduct_direction_self d.isFrame v₁ (hv₁.ne_zero x)) hg hg1 hgc
    (d.isCompact_le m) hL

end SeibergWitten.TorsionSide.TorusManifold.PreData

end
