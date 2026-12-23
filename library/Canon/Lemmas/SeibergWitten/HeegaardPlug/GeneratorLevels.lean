/-
The levels of the monopoles near the generators of a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EnergyNearGenerator
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelEnergy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentZeroEnergy

/-!
# The levels near the generators

For thin handles and large perturbations the level of a monopole near a generator of the Floer
complex of a Heegaard diagram is near the action of this generator, for all fields of a path.

## Main result

* `SeibergWitten.HeegaardPlug.exists_forall_abs_level_sub_le_of_mem_labelSet`: the levels.
-/

open Filter HeegaardFloer Manifold Set Topology
open MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [ConnectedSpace S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}

/-- **The levels of the monopoles near the generators** are near the actions. -/
theorem exists_forall_abs_level_sub_le_of_mem_labelSet (hD : IsPlugDiagram a b c T)
    (hF : IsThinning F) (hA : IsShrinking F A) {m : M → Fin 3 → ℝ}
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ z, m z ⬝ᵥ m z = 1) :
    ∃ ε₁ > 0, ∀ ε < ε₁, (F 0).IsFine ε → ∀ᶠ n in atTop,
      ∀ G : ℝ → ExactField o, IsMildPath G → ∀ μ : ℝ, g * μ ≤ 1 / 2 →
      (∀ s ∈ Icc (0 : ℝ) 1, (F n).IsVariant (A n) (G s) L μ) → ∀ e : ℝ, ∃ β : ℝ → ℝ,
        (∀ s ∈ Icc (0 : ℝ) 1, (G s).IsZeroEnergy m (β s)) ∧
        ∀ᶠ r in atTop, ∀ s ∈ Icc (0 : ℝ) 1, ∀ (P : DataPath M) t,
          P.frame t = (fun k x => -(G s).frame k x) → P.direction = m →
          ∀ h : IsTame (P.datum t).isLocalFrameOn (P.datum t).field fun _ => (r • (G s).field, 0),
          ∀ x, IsStationary (P.datum t).isLocalFrameOn (P.datum t).field
            (fun _ => (r • (G s).field, 0)) x →
          ∀ y ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)), ∀ k : ℕ, k < T →
            x ∈ (F n).labelSet m ε r y k → (F n).action y + k ≤ e →
            ∀ j, (P.datum t).HasDegree x j →
              |(Real.pi * r)⁻¹ * ((P.datum t).perturb h).value x j + β s -
                ((F n).action y + k)| ≤ 2 := by
  obtain ⟨ε₁, hε₁, h0⟩ := exists_forall_energy_le_of_mem_labelSet hD hF hA hm hm1
  refine ⟨ε₁, hε₁, fun ε hε hfine => (h0 ε hε hfine).mono fun n h0 G hG μ hμ hv e => ?_⟩
  obtain ⟨β, -, hβ⟩ := hG.exists_isZeroEnergy hm hm1
  choose W τ hW using fun s => (G s).exists_isVacuumData (n := fun _ => m)
    (hm.comp contMDiff_snd) fun _ y h => by simpa [h] using hm1 y
  obtain ⟨C, hC⟩ := h0 G hG μ hv (fun s => W s 0) (fun s => τ s 0) fun s => (hW s).1 0
  obtain ⟨R, hR⟩ := (F n).exists_abs_energy_sub_le_of_hasLabel hD hG hv hm hm1
    (fun s => (hW s).1 0) ((hF.isFine_iff n).2 hfine) one_half_pos C
  refine ⟨β, hβ, ?_⟩
  filter_upwards [hG.exists_abs_level_sub_le hm hm1 (fun s => (hW s).1 0) hβ (e + 1) one_pos,
    eventually_ge_atTop R, eventually_gt_atTop 0, hC] with r h1 hr hr0 h2 s hs P t hP hPm h x hx y
      hy k hk hxy hke j hj
  obtain ⟨hyk, hxC⟩ := h2 s hs P t hP hPm x hx y hy k hk hxy
  subst hPm
  set E := VortexLine.energy (G s).isFrame (fun y => (G s).vector (P.direction y) y)
    (fun y k => (G s).form y fun _ => (G s).frame k y) (W s 0) (-x.1, (√r)⁻¹ • x.2)
  have h3 : |E - ((F n).action y + k)| ≤ g * μ + 1 / 2 := hR s hs r hr _
    (ExactField.isPath_of_isStationary (P.isLocalFrameOn t) hP hr0 hx) hxC y hy k hyk
  have h4 : |(Real.pi * r)⁻¹ * ((P.datum t).perturb h).value x j + β s - E| ≤ 1 :=
    h1 s hs P t hP rfl h x hx _ (SliceDatum.zeroPart_mem_symmOps hx.smooth) (by simp) j hj
      (.inr (by linarith [(abs_le.1 h3).2]))
  rw [abs_le] at h3 h4 ⊢
  constructor <;> linarith

end SeibergWitten.HeegaardPlug
