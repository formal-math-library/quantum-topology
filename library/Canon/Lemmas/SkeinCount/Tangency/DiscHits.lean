/-
The hits of the chain by a map of a half-disc.
-/
import Canon.Lemmas.Manifold.SignedZeros.Homotopy
import Canon.Lemmas.SkeinCount.Adapted.Hits
import Canon.Lemmas.SkeinCount.Stability.Hits
import Canon.Lemmas.SkeinCount.Tangency.HalfDisc

/-!
# Hits of the chain in half-disc coordinates

A map which carries a half-disc into an adapted chart hits the chain there at the zeros of
`(y₁, y₂)` with `y₃ ≠ 0`.  If `y₃` has one sign at all of them, then the number of hits is the
number of zeros up to this sign.

## Main statements

* `SkeinsOnBranes.NodalMap.chainHits_compl_eq`: the number of hits is a number of zeros.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M} {s : ℝ} {U : Set X}
  {Φ : X → Fin 3 → ℂ} {u : NodalMap E X}

/-- **The hits of the chain in half-disc coordinates.**  Let `h` carry the open half-disc into an
adapted chart, and let the interior points sent into `O` lie in this half-disc.  Let its zeros of
`(y₁, y₂)` that are sent into `O` be those in `V`, and let `y₃` have the sign `ε` at these.  Then
the number of hits in `O` is `-ε` times the number of zeros of `(y₁, y₂)` in `V`. -/
theorem NodalMap.chainHits_compl_eq (hch : B.IsAdaptedChart s U Φ)
    {p : u.carrier} {R : ℝ} {χ : ℂ → u.carrier} {τ : ℂ → EuclideanSpace ℝ (Fin 2)}
    (hχ : u.IsHalfDiscParam p R χ τ) {h : u.carrier → X} (hh : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ h)
    (hreg : ∀ q ∈ (𝓡∂ 2).interior u.carrier, ∀ w, h q = B.chainMap s w →
      Manifold.intersectionSign u.orientation B.chainOrientation B.ambientOrientation h
        (B.chainMap s) q w ≠ 0)
    {O : Set X} {V : Set ℂ} (hV : ∀ z ∈ V, ‖z‖ < R ∧ 0 < z.im)
    (hU : ∀ z : ℂ, ‖z‖ < R → 0 < z.im → h (χ z) ∈ U)
    (hO : ∀ q ∈ (𝓡∂ 2).interior u.carrier, h q ∈ O → ∃ z : ℂ, ‖z‖ < R ∧ 0 < z.im ∧ χ z = q)
    (hVO : ∀ z : ℂ, ‖z‖ < R → 0 < z.im → normalPart (Φ (h (χ z))) = 0 → (z ∈ V ↔ h (χ z) ∈ O))
    {ε : SignType} (hε : ε ≠ 0)
    (hy : ∀ z ∈ V, normalPart (Φ (h (χ z))) = 0 → SignType.sign (Φ (h (χ z)) 2).im = ε)
    {n : ℤ} (hn : SignedZeros.HasZeroNumber (fun _ => OpenPartialHomeomorph.refl ℂ) V
      (fun z => normalPart (Φ (h (χ z)))) n) :
    u.chainHits B h s univ Oᶜ = -(ε : ℤ) * n := by
  set f : ℂ → ℂ := fun z => normalPart (Φ (h (χ z)))
  -- each zero is one hit
  have hit : ∀ z, z ∈ V ∧ f z = 0 → ∃ w, h (χ z) = B.chainMap s w ∧
      (∀ w', h (χ z) = B.chainMap s w' → w' = w) ∧
      B.chainWeight w * Manifold.intersectionSign u.orientation B.chainOrientation
        B.ambientOrientation h (B.chainMap s) (χ z) w =
          -(ε : ℤ) * (SignType.sign (fderiv ℝ f z).det : SignType) := fun z ⟨hz, h0⟩ => by
    obtain ⟨hzR, hzi⟩ := hV z hz
    obtain ⟨w, hw, hwu, hws⟩ := NodalMap.exists_chain_hit hch (hχ.contMDiffAt z hzR hzi)
      (hχ.det_pos z hzR hzi) (hh.contMDiffAt.mdifferentiableAt (by simp)) (hU z hzR hzi) h0
      fun h2 => hε (by rw [← hy z hz h0, h2, sign_zero])
    refine ⟨w, hw, hwu, hws.trans ?_⟩
    rw [hy z hz h0, mul_comm, SignType.coe_mul, SignType.coe_neg]
  choose w hw hwu hws using hit
  have hint : ∀ z ∈ V, χ z ∈ (𝓡∂ 2).interior u.carrier := fun z hz =>
    (hχ.mem_interior_iff z ⟨(hV z hz).1.le, (hV z hz).2.le⟩).2 (hV z hz).2
  have hne : ∀ z hz, B.chainWeight (w z hz) * Manifold.intersectionSign u.orientation
      B.chainOrientation B.ambientOrientation h (B.chainMap s) (χ z) (w z hz) ≠ 0 := fun z hz => by
    rw [(hch.2.2.2.2.2.2.1 (w z hz) (hw z hz ▸ hU z (hV z hz.1).1 (hV z hz.1).2)).2.2.1, one_mul]
    exact hreg _ (hint z hz.1) _ (hw z hz)
  -- the zeros are regular
  obtain ⟨K, δ, -, hKV, hKz, hδ, hn⟩ := hn
  have hcount : ∑ᶠ z ∈ V ∩ f ⁻¹' {0}, ((SignType.sign (fderiv ℝ f z).det : SignType) : ℤ) = n := by
    rw [← hn f (fun z hz => ?_) (fun z hz h0 => ?_) fun z _ => by simpa using hδ]
    · exact finsum_mem_congr (ext fun z => ⟨fun hz => ⟨interior_subset (hKz z hz.1 hz.2), hz.2⟩,
        fun hz => ⟨hKV hz.1, hz.2⟩⟩) fun _ _ => rfl
    · obtain ⟨hzR, hzi⟩ := hV z (hKV hz)
      exact (normalPart.contDiff.contMDiff.contMDiffAt.comp z
        ((hch.isPointChart.contMDiffAt (hU z hzR hzi)).comp z
          (hh.contMDiffAt.comp z (hχ.contMDiffAt z hzR hzi)))).contDiffAt
    · exact fun h1 => hne z ⟨hKV hz, h0⟩
        ((hws z ⟨hKV hz, h0⟩).trans (mul_eq_zero_of_right _ h1))
  rw [← hcount, mul_finsum_mem, chainHits, ← finsum_mem_inter_support,
    ← finsum_set_coe_eq_finsum_mem, ← finsum_set_coe_eq_finsum_mem (V ∩ f ⁻¹' {0})]
  refine (finsum_eq_of_bijective (fun z : ↥(V ∩ f ⁻¹' {0}) => ⟨(χ z, w z z.2), ⟨hint z z.2.1,
    mem_univ _, not_not_intro ((hVO z (hV z z.2.1).1 (hV z z.2.1).2 z.2.2).1 z.2.1)⟩, hne z z.2⟩)
    ⟨fun z z' he => ?_, ?_⟩ fun z => (hws z z.2).symm).symm
  · exact Subtype.ext (hχ.injOn ⟨(hV z z.2.1).1.le, (hV z z.2.1).2.le⟩
      ⟨(hV z' z'.2.1).1.le, (hV z' z'.2.1).2.le⟩ (congrArg (fun x => x.1.1) he))
  · rintro ⟨⟨q, w'⟩, ⟨hq, -, hqO⟩, hs⟩
    have hqw : h q = B.chainMap s w' := by
      by_contra hne
      exact hs (mul_eq_zero_of_right _ (Manifold.intersectionSign_of_ne hne))
    obtain ⟨z, hzR, hzi, rfl⟩ := hO q hq (not_not.1 hqO)
    have hc := hch.2.2.2.2.2.2.1 w' (hqw ▸ hU z hzR hzi)
    rw [← hqw] at hc
    have h0 : f z = 0 := (normalPart_apply _).trans (Complex.ext hc.1 hc.2.1)
    have hz : z ∈ V := (hVO z hzR hzi h0).2 (not_not.1 hqO)
    exact ⟨⟨z, hz, h0⟩, Subtype.ext (Prod.ext rfl (hwu z ⟨hz, h0⟩ w' hqw).symm)⟩

end SkeinsOnBranes
