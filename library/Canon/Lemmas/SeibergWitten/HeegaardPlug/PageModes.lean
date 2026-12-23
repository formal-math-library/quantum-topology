/-
The normal fields of the clocks of a page, along curves near it.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageColumns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageSolutions
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageStillSet
import Canon.Lemmas.SeibergWitten.VortexSurface.SolvableCurrent

/-!
# The clocks of the surface of a page

The surface of a generator and a page outside the plug has two clocks, which measure the complex
time of the page. Along the page their normal fields belong together for the complex structure of
the normal bundle.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.IsPage.clockNormal_eq_neg_mul`
-/

open Complex Filter Manifold Set Topology
open SeibergWitten.MovingPath SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin thin' : Set (S × ℝ)}
  {T L w d : ℝ} {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {K κ ℓ η δ₁ η₁ : ℝ} {C : ℕ → ℝ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G : ExactField o} {x : SymmetricProductSpace S g} {k : ℕ}
  {F' : PlugField o ι a b c thin' T L} {X : F'.PageDisc} {O : Set (ℝ × M)}
  {R : N.RigidSurface K κ ℓ C η (fun _ => x) u G G x k (k + 1) 2 δ₁ η₁ (some X.time)}
  {x' : Fin g ⊕ Fin g → ℝ} {Z : X.Clocks O}

/-- **The clocks of the surface of a page** have normal fields that belong together for the complex
structure, along each curve with the zeros of the surface. -/
theorem AlignedField.RigidSurface.IsPage.clockNormal_eq_neg_mul (hR : R.IsPage x' Z) (hT : 6 < T)
    (hA : IsClosed A) (hAt : ∀ y ∈ A, ∃ t : ℝ, (|t - 1| < 1 / 8 ∨ |t - 2| < 1 / 8) ∧
      F.winding y = exp (2 * π / T * (t * I))) (hμ : 0 < μ) (hε : ε ∈ Ioo 0 (1 / 2))
    (hB : H.radius 0 < B) (hF : F'.planeMap X.time = F.planeMap X.time)
    (hO : ∀ p ∈ O, ∃ z : ℂ, z.im ∈ Ioo (5 / 2) (T + 1 / 2) ∧ F.winding p.2 = exp (2 * π / T * z))
    {Ω : Set (ℝ × M)} {σ P' B' : ℝ → M → ℍ[ℝ]} {c₀ d' : ℝ} {foot : ℝ × M → ℝ × M}
    {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hS : IsCurveSetting N.isFrame u R.unit Ω σ P' B' d' foot R')
    (hσ : IsPositiveMultiple Ω c₀ R.σ σ) {p : ℝ × M} (hp : p ∈ interior Ω) (h0 : σ p.1 p.2 = 0) :
    clockNormal N.isFrame u R.unit σ (R.weight 1) (R.test 1) p.1 p.2 =
      -(clockNormal N.isFrame u R.unit σ (R.weight 0) (R.test 0) p.1 p.2 *
        imQ (direction N.isFrame u p.2)) := by
  by_cases h1 : ∀ i, clockNormal N.isFrame u R.unit σ (R.weight i) (R.test i) p.1 p.2 = 0
  · rw [h1, h1, zero_mul, neg_zero]
  push Not at h1
  obtain ⟨i, hi⟩ := h1
  obtain ⟨h1, h2⟩ := mem_tsupport_of_clockNormal_ne_zero hi
  obtain ⟨h3, hshort⟩ := R.notMem_tsupport i p.2 h2
  obtain ⟨hpA, hpc⟩ := not_or.1 h3
  have hpR : p.2 ∉ R.ends := fun h => hpc (interior_subset (R.hasSurface.subset_interior h))
  rw [hR.weight_eq] at h1
  rw [hR.test_eq] at h2
  obtain ⟨z, hz, h4⟩ := hO p (Z.prod_subset i.castSucc
    ⟨subset_tsupport _ h1, tsupport_gradientForm_subset _ _ _ h2⟩)
  have h5 : p.2 ∈ F.slice z.im := PlugField.mem_slice_of_mem_plane (p := (0, p.2))
    (PlugField.mem_plane_iff.2 (by simpa using h4))
  -- the zeros near the page
  have h6 := (R.hasSurface.isMovingSectionAt p hpR).eventually_eq_zero_iff
  have h7 : p ∈ F.plane X.time := by
    obtain (h | h) | ⟨-, t, -, h⟩ :=
      h6.self_of_nhds.1 ((hσ.eq_zero_iff (interior_subset hp)).1 h0)
    · exact absurd h5 (R.isGuided.notMem_slice hμ hε hB hAt (by linarith) hz h)
    · exact h
    · exact absurd h.symm (hshort t)
  -- the field near the page
  let W := (A ∪ R.ends)ᶜ
  have hW : IsOpen W := (hA.union (R.isFilled 0).isClosed).isOpen_compl
  have h8 := F.clockNormal_eq_neg_mul (R.im_mem _ rfl) hT hS (w := (Z.weight 0).1)
    (w' := (Z.weight 1).1) (Z.contMDiff_factor 0) (Z.contMDiff_factor 1) Z.contMDiff_primitive h7
    (by
      filter_upwards [h6, isOpen_interior.mem_nhds hp, continuous_snd.continuousAt.eventually
        (hW.mem_nhds fun h => h.elim hpA hpR), continuous_snd.continuousAt.eventually
          (R.isGuided.eventually_field_eq_of_notMem hμ hpA)] with y h8 hy hyW h9
      obtain ⟨h10, h11⟩ := N.field_eq_of_notMem hA hB fun h => hyW (.inl h)
      have h12 := ((R.isFilled y.1).unit_eq fun h => hyW (.inr h)).2
      rw [h9 y.1, h10, h11, Real.sqrt_one, inv_one, one_smul] at h12
      exact ⟨fun h => ⟨interior_subset hy, (hσ.eq_zero_iff (interior_subset hy)).2
        (h8.2 (.inl (.inr h)))⟩, h12.symm, N.frame_eq _ fun h => hyW (.inl h)⟩)
    (hF ▸ Z.density_one_eq)
  rw [hR.weight_eq, hR.test_eq]
  exact h8

end SeibergWitten.HeegaardPlug
