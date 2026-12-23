import Canon.Lemmas.SeibergWitten.HeegaardPlug.Classes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentLabel
import Canon.Lemmas.SeibergWitten.HeegaardPlug.VacuumLimit

/-!
# The zeros of solutions near a generator

The fields of a path are equal to the field of a plug off a closed set. For large perturbations
along these fields the stationary solutions near a generator of the Floer complex of the Heegaard
diagram have no zeros off the lines of the generator, if the other lines leave the plug.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.exists_forall_alphaPart_ne_zero`
-/

open EmbeddedContact Filter HeegaardFloer Manifold MeasureTheory Set SymmetricProductSpace Topology
open SeibergWitten.LargeField (IsPath IsVacuumData alphaPart isSmoothFunctionFamily_const)
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L E μ ε : ℝ} {thin : Set (S × ℝ)}
  {F : PlugField o ι a b c thin T L} {A : Set M} {n : M → Fin 3 → ℝ} {G : ℝ → ExactField o}

/-- **Solutions near a generator** have no zeros off its lines. -/
theorem PlugField.exists_forall_alphaPart_ne_zero (hD : IsPlugDiagram a b c T)
    (hG : IsMildPath G) (h : ∀ s ∈ Icc (0 : ℝ) 1, F.IsVariant A (G s) E μ)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ x, n x ⬝ᵥ n x = 1)
    {W : ℝ → M → Fin 3 → ℝ} {τ : ℝ → M → Fin 3 → Fin 3 → ℝ}
    (hW : ∀ s, IsVacuumData (G s).isFrame (fun x => (G s).vector (n x) x) (G s).field (W s) (τ s))
    (hε : F.IsFine ε) {y : SymmetricProductSpace S g}
    (hy : y ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {V : Set M} (hV : IsOpen V)
    (hyV : ∀ p ∈ points y, F.closedLine p ⊆ V) (hA : ∀ z ∉ V, 1 ≤ ‖F.winding z‖ → z ∉ A ∧
      (z ∈ F.page '' (F.page.source ∩ {q | q.2 ∈ Ioo (5 / 4) (7 / 4)}) ∨
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ γ, (G s).IsTrajectory γ → γ 0 = z → ∃ t, γ t ∈ F.outside))
    (k : ℕ) : ∃ R : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ≥ R, ∀ x,
      IsPath (G s).isFrame (fun y => (G s).vector (n y) y) (G s).field 0 r (fun _ => x) →
      VortexLine.energy (G s).isFrame (fun y => (G s).vector (n y) y)
        (fun y k => (G s).form y fun _ => (G s).frame k y) (W s) x ≤ E → F.HasLabel n ε y k x →
          ∀ z ∉ V, 1 ≤ ‖F.winding z‖ → alphaPart (F.field z) (n z) (x.2 z) ≠ 0 := by
  by_contra! h0
  choose s hs r hr x hx hE hxy z hzV hz1 hz0 using fun i : ℕ => h0 (i + 1)
  obtain ⟨s₀, hs₀, P, φ, -, -, rfl, N, B, K, Λ, hm, hΛt⟩ :=
    hG.exists_hasMultiplicities h hn hn1 hW hs hr hx hE
  have hΛE := le_of_tendsto (hΛt _ hG.isSmoothFunctionFamily_form) (.of_forall fun i => hE (φ i))
  -- the generator of the limit
  obtain ⟨y', hy', k', h1, -, -, h2⟩ := hm.exists_hasLabel hD (h s₀ hs₀) hΛE
  obtain ⟨i, hi⟩ := (h2 ε hε).exists
  obtain ⟨rfl, rfl⟩ :=
    (h s₀ hs₀).eq_of_hasLabel hD hn hn1 hε (hx (φ i)).smooth hy hy' (hxy (φ i)) hi
  -- a limit of the zeros
  obtain ⟨z₀, -, hz₀⟩ := isCompact_univ.ultrafilter_le_nhds
    ((hyperfilter ℕ).map fun i => z (φ i)) (by simp)
  change Tendsto (fun i => z (φ i)) (hyperfilter ℕ) (𝓝 z₀) at hz₀
  have hz₀V : z₀ ∉ V := hV.isClosed_compl.mem_of_tendsto hz₀ (.of_forall fun i => hzV (φ i))
  obtain ⟨hzA, hz⟩ := hA z₀ hz₀V
    (ge_of_tendsto ((F.contMDiff_winding.continuous.norm.tendsto z₀).comp hz₀)
      (.of_forall fun i => hz1 (φ i)))
  have hΛ0 : (G s₀).VanishesAt Λ z₀ := by
    obtain ⟨q, ⟨hq, ht⟩, rfl⟩ | hz := hz
    · have h3 := h1 q hq ht
      rw [if_neg fun h4 => hz₀V (hyV _ h4 (subset_closure ⟨q, ⟨rfl, ?_⟩, rfl⟩))] at h3
      · exact h3.vanishesAt
      · exact Ioo_subset_Ioo (by norm_num) (by norm_num) ht
    · obtain ⟨γ, hγ, rfl⟩ := (G s₀).exists_isTrajectory z₀
      obtain ⟨t, ht⟩ := hz s₀ hs₀ γ hγ rfl
      exact (h s₀ hs₀).vanishesAt hm.isCurrent hm.exists_hasMultiplicity hΛE hγ ht 0
  have hF {w : M} (hw : w ∉ A) : (G s₀).field w = F.field w ∧ F.field w ⬝ᵥ F.field w = 1 :=
    ⟨(h s₀ hs₀).field_eq hw, F.dotProduct_self w fun h3 => hw ((h s₀ hs₀).handles_subset h3)⟩
  have h3 := hm.isStationaryOn.eventually_le_norm_sq_alphaPart (hW s₀) Nat.hyperfilter_le_atTop
    (fun η hη hηA => (hΛt (fun _ => η) (isSmoothFunctionFamily_const hη)).congr fun i =>
        (h _ (hs _)).energy_eq (h s₀ hs₀) hn hn1 (hW _) (hW s₀) hηA _) hzA (fun h3 => by
          have h4 := (hF hzA).2
          rw [← (hF hzA).1, h3, zero_dotProduct] at h4
          exact zero_ne_one h4) hΛ0 one_half_pos
  obtain ⟨i, hi, hiA⟩ := (((tendsto_id.prodMk hz₀).eventually h3).and
    (hz₀.eventually ((h s₀ hs₀).isClosed.isOpen_compl.mem_nhds hzA))).exists
  have h4 : √((G s₀).field (z (φ i)) ⬝ᵥ (G s₀).field (z (φ i))) ≤
    ‖alphaPart ((√((G s₀).field (z (φ i)) ⬝ᵥ (G s₀).field (z (φ i))))⁻¹ • (G s₀).field (z (φ i)))
      (P.direction (z (φ i))) ((x (φ i)).2 (z (φ i)))‖ ^ 2 + 1 / 2 := hi
  rw [(hF hiA).1, (hF hiA).2, Real.sqrt_one, inv_one, one_smul, hz0, norm_zero] at h4
  norm_num at h4

end SeibergWitten.HeegaardPlug
