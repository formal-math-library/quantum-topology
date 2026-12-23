/-
Sequences of trajectories for one field of a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MildMass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OfficialPath

/-!
# Sequences of trajectories for one field

Trajectories for larger and larger multiples of the field of a plug, read backwards, are a sequence
of solutions for this field. The field may move in a small set.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.exists_pathSequence_of_frequently`
-/

open Filter Manifold MeasureTheory MonopoleFloer Set Topology
open FurtherProofs.MonopoleKnot (IsFlowOn)
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

/-- **Trajectories for larger and larger multiples** of the field of a plug, read backwards, are a
sequence of solutions for this field. -/
theorem PlugField.exists_pathSequence_of_frequently (F : PlugField o ι a b c thin T L) {A : Set M}
    (hA : IsClosed A) (hFA : F.handles ⊆ A) {d : M → Fin 3 → ℝ}
    (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
    {f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) {κ D : ℝ}
    {p : ℝ → (ℝ → MonopoleFloer.Field M) → Prop}
    (h : ∃ᶠ r in atTop, ∃ v, F.IsMotion A f κ v ∧ ∃ z : ℝ → MonopoleFloer.Field M,
      IsFlowOn hf (fun x => ∑ k, d x k • f k x) (fun t _ => (r • v t, 0)) univ z ∧
        (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm f 0 (timeDeriv 1 z t) ^ 2 ≤ D * r) ∧ p r z) :
    ∃ (P : PathSequence o) (z : ℕ → ℝ → MonopoleFloer.Field M),
      (∀ n, P.field n = F.toExactField) ∧ P.direction = d ∧ (∀ x ∉ A, P.IsSteadyAt D x) ∧
        ∀ n, (∀ t, P.path n t = (-(z n (-t)).1, (√(P.strength n))⁻¹ • (z n (-t)).2)) ∧
          p (P.strength n) (z n) := by
  obtain ⟨r, hr, h2⟩ := exists_seq_forall_of_frequently
    (h.and_eventually (F.eventually_isPathAt hA hFA hd hd1 hf κ D))
  choose v hv z hz hE hp using fun n => (h2 n).1
  have h3 (n : ℕ) := (h2 n).2 (v n) (hv n) (z n) (hz n) (hE n)
  have hdir := ExactField.direction_eq (G := F.toExactField) hd1
  choose τ hτ using fun n => exists_isWindingForm (he := F.isFrame)
    (u := fun x => F.vector (d x) x) (v := F.field) (hdir.symm ▸ hd) (fun y => by rw [hdir, hd1])
      F.contMDiff (h3 n).1
  refine ⟨⟨fun _ => F.toExactField, d, r, _, τ, hd, hd1, hr, hτ⟩, z, fun _ => rfl, rfl,
    fun x hx => ?_, fun n => ⟨fun _ => rfl, hp n⟩⟩
  have h4 := hA.isOpen_compl.mem_nhds hx
  refine ⟨⟨0, ?_⟩, Aᶜ, h4, fun S => .of_forall fun i => ⟨fun t _ y hy =>
    ((h3 i).2.1 t y hy).1, fun t _ y hy => ((h3 i).2.1 t y hy).2, (h3 i).2.2 S⟩⟩
  filter_upwards [h4] with y hy n _
    using ⟨fun _ => rfl, rfl, F.dotProduct_self y fun h5 => hy (hFA h5)⟩

end SeibergWitten.HeegaardPlug
