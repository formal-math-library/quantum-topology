/-
Local sections of the spinor line bundle along holomorphic curves of a moving field.
-/
import Canon.Lemmas.EmbeddedContact.Flat.FrameCoordinates
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MovingField
import Canon.Lemmas.SeibergWitten.VortexSurface.ImmersedSection

/-!
# Sections along the curves of a moving field

Near each point of a holomorphic curve for a moving field there is a section of the spinor line
bundle whose zeros are the curve.

## Main result

* `SeibergWitten.HeegaardPlug.IsCurveAt.exists_isMovingSectionAt`: these sections.
-/

open Filter SeibergWitten.VortexLine SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : M) → TangentSpace (𝓡 3) x} {v : ℝ → M → Fin 3 → ℝ} {G : ℝ → ExactField o}
  {S : Set (ℝ × M)} {p : ℝ × M}

omit [T2Space M] [CompactSpace M] in
/-- The almost complex structure is linear in the field. -/
theorem leftMul_smul_apply (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (l : ℝ)
    (v : M → Fin 3 → ℝ) (x : M) (a : ℝ × EuclideanSpace ℝ (Fin 3)) :
    leftMul he (fun x => l • v x) x a = l • leftMul he v x a := by
  refine Prod.ext ?_ ?_
  · change -((l • v x) ⬝ᵥ _) = l • -(v x ⬝ᵥ _)
    rw [smul_dotProduct, smul_neg]
  · let c := (he.toBasisAt (mem_univ x)).equivFun
    change c.symm (a.1 • l • v x + (l • v x) ⨯₃ c a.2) = l • c.symm (a.1 • v x + v x ⨯₃ c a.2)
    rw [← map_smul, smul_add, smul_comm, map_smul, LinearMap.smul_apply]

/-- **Local sections along holomorphic curves** of a moving field. -/
theorem IsCurveAt.exists_isMovingSectionAt (h : IsCurveAt G S p)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun q : ℝ × M => v q.1 q.2)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hGe : ∀ t, (G t).frame = e)
    (hGv : ∀ᶠ q in 𝓝 p, q ∈ S → ∃ l : ℝ, l ≠ 0 ∧ (G q.1).field q.2 = l • v q.1 q.2) {ι : Type*}
    [Finite ι] {T : ι → LinearTube e} {k : ι → ℕ} (hk : ∀ i t, k i ≠ 0 → p.2 ≠ T i (t, 0)) :
    ∃ τ, IsMovingSectionAt he u T k S v τ p := by
  obtain ⟨w, rfl, h1, h2, h3, h4⟩ := h
  have h5 : Tendsto w (𝓝 0) (𝓝 (w 0)) := h1.self_of_nhds.continuousAt
  refine exists_isMovingSectionAt_of_immersion hn hn1 hv hv1 h1 h2 ?_ h4 hk
  filter_upwards [h3, h5.eventually hGv, h5.eventually (h4 1 one_pos),
    Metric.ball_mem_nhds (0 : ℂ) one_pos] with z h6 h7 h8 h9 a
  obtain ⟨l, hl, h10⟩ := h7 (h8.2 ⟨z, by simpa using h9, rfl⟩)
  let W : ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) w z
  obtain ⟨b, hb⟩ := h6 (l⁻¹ • a)
  have h11 : W b = leftMul (G (w z).1).isFrame (G (w z).1).field (w z).2 (W (l⁻¹ • a)) := hb
  rw [EmbeddedContact.Flat.leftMul_congr (he := he) (v := fun x => l • v (w z).1 x)
    (fun k => by rw [hGe]) h10, leftMul_smul_apply, ← map_smul, ← map_smul,
    smul_inv_smul₀ hl] at h11
  exact ⟨b, h11⟩

end SeibergWitten.HeegaardPlug
