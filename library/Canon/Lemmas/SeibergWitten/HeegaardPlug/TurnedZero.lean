/-
Diffeomorphisms that turn a handle of an aligned field are isometries near the zeros.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedDirection

/-!
# Turned zeros

Near its zeros the metric of an aligned field is flat. So a diffeomorphism that turns a handle about
its axis is an isometry near the zeros.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.exists_mfderiv_frame_eq`
-/

open Filter HeegaardFloer Manifold Matrix Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  (N : AlignedField F A H P ν ε δ μ B)

/-- Near the zeros the coordinates of the handles are those of the frame. -/
private theorem mfderiv_handle (j : Fin g ⊕ Fin g) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ ball 0 1 ∩ ball 0 B) (v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) (𝓡 3) (N.handle j) p v = μ • ∑ k, v k • N.frame k (N.handle j p) := by
  have h1 : ∑ k, v k • H.frame k p = v := by
    refine (Finset.sum_congr rfl fun k _ => congrArg (v k • ·) (H.frame_eq_single hp.1 k)).trans
      (show ∑ k, v k • EuclideanSpace.single k (1 : ℝ) = v from ?_)
    ext i
    simp [Pi.single_apply]
  conv_lhs => rw [← h1]
  refine (map_sum _ _ _).trans ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => (map_smul _ _ _).trans ?_
  rw [(N.isScaled j).mfderiv_frame p hp.2, smul_comm]

/-- A diffeomorphism that is linear in a handle changes the frame near its zero by constants. -/
private theorem eventually_mfderiv_frame_eq (hμ : μ ≠ 0) (hB : 0 < B) {j : Fin g ⊕ Fin g}
    {Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {R : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hΦ : ∀ᶠ p in 𝓝 0, Φ (N.handle j p) = N.handle j (R p)) :
    ∀ᶠ y in 𝓝 (N.handle j 0), ∀ i, mfderiv (𝓡 3) (𝓡 3) Φ y (N.frame i y) =
      ∑ k, R (EuclideanSpace.single i 1) k • N.frame k (Φ y) := by
  have hdiff {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B) :
      MDifferentiableAt (𝓡 3) (𝓡 3) (N.handle j) p :=
    ((N.isScaled j).isSmoothChart.contMDiffOn.contMDiffAt ((N.handle j).open_source.mem_nhds
      ((N.isScaled j).source_eq ▸ hp))).mdifferentiableAt (by simp)
  rw [(N.handle j).eventually_nhds _ ((N.isScaled j).source_eq ▸ mem_ball_self hB)]
  have hball : ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩ ball 0 B ∈ 𝓝 0 :=
    inter_mem (ball_mem_nhds 0 one_pos) (ball_mem_nhds 0 hB)
  have hR : R ⁻¹' (ball 0 1 ∩ ball 0 B) ∈ 𝓝 0 :=
    R.continuous.continuousAt.preimage_mem_nhds (by rwa [map_zero])
  filter_upwards [hΦ.eventually_nhds, hball, hR] with p hp hp1 hpR i
  have h1 := mfderiv_comp p (Φ.contMDiff.mdifferentiableAt (x := N.handle j p) (by simp))
    (hdiff hp1.2)
  have h2 := mfderiv_comp p (hdiff hpR.2) R.mdifferentiableAt
  have h3 : mfderiv (𝓡 3) (𝓡 3) (Φ ∘ N.handle j) p = mfderiv (𝓡 3) (𝓡 3) (N.handle j ∘ R) p :=
    (show Φ ∘ N.handle j =ᶠ[𝓝 p] N.handle j ∘ R from hp).mfderiv_eq
  have h4 (k : Fin 3) : mfderiv (𝓡 3) (𝓡 3) (N.handle j) p (EuclideanSpace.single k 1) =
      μ • N.frame k (N.handle j p) := by
    rw [N.mfderiv_handle j hp1]
    simp [ite_smul]
  have h5 : mfderiv (𝓡 3) (𝓡 3) R p (EuclideanSpace.single i 1) =
      R (EuclideanSpace.single i 1) := by
    rw [mfderiv_eq_fderiv]
    exact congrArg (fun D => D (EuclideanSpace.single i 1)) R.fderiv
  have h6 : μ • mfderiv (𝓡 3) (𝓡 3) Φ (N.handle j p) (N.frame i (N.handle j p)) =
      μ • ∑ k, R (EuclideanSpace.single i 1) k • N.frame k (N.handle j (R p)) := by
    refine (map_smul _ _ _).symm.trans ((congrArg _ (h4 i).symm).trans (Eq.trans ?_
      (N.mfderiv_handle j hpR _)))
    exact (congrArg (fun D => D (EuclideanSpace.single i 1)) (h1.symm.trans (h3.trans h2))).trans
      (congrArg (mfderiv (𝓡 3) (𝓡 3) (N.handle j) (R p)) h5)
  rw [hp.self_of_nhds]
  exact smul_right_injective _ hμ h6

/-- **Diffeomorphisms that turn a handle** are isometries near the zeros, and keep them. -/
theorem exists_mfderiv_frame_eq (hμ : μ ≠ 0) (hB : 0 < B) {j : Fin g ⊕ Fin g}
    {ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {α : ℝ} (hψ : ∀ᶠ p in 𝓝 0, ψ p =
      !₂[Real.cos α * p 0 - Real.sin α * p 1, Real.sin α * p 0 + Real.cos α * p 1, p 2])
    {Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hΦ : ∀ p ∈ ball 0 B, Φ (N.handle j p) = N.handle j (ψ p))
    (hΦ' : ∀ x ∉ (N.handle j).target, Φ x = x) (i : Fin g ⊕ Fin g) :
    Φ (N.handle i 0) = N.handle i 0 ∧ ∃ R : Matrix (Fin 3) (Fin 3) ℝ, R * Rᵀ = 1 ∧
      ∀ᶠ y in 𝓝 (N.handle i 0), ∀ k,
        mfderiv (𝓡 3) (𝓡 3) Φ y (N.frame k y) = ∑ l, R l k • N.frame l (Φ y) := by
  obtain rfl | hij := eq_or_ne i j
  · let R : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun p => !₂[Real.cos α * p 0 - Real.sin α * p 1,
            Real.sin α * p 0 + Real.cos α * p 1, p 2]
          map_add' := fun p q => by ext k; fin_cases k <;> simp <;> ring
          map_smul' := fun r p => by ext k; fin_cases k <;> simp <;> ring }
    have h1 : ∀ᶠ p in 𝓝 0, Φ (N.handle i p) = N.handle i (R p) := by
      filter_upwards [hψ, ball_mem_nhds 0 hB] with p hp hpB
      rw [hΦ p hpB, hp]
      rfl
    have h2 := N.eventually_mfderiv_frame_eq hμ hB h1
    refine ⟨by simpa using h1.self_of_nhds, .of fun k l => R (EuclideanSpace.single l 1) k, ?_,
      by simpa only [of_apply] using h2⟩
    have h3 : (of fun k l => R (EuclideanSpace.single l 1) k) =
        !![Real.cos α, -Real.sin α, 0; Real.sin α, Real.cos α, 0; 0, 0, 1] := by
      ext k l
      fin_cases k <;> fin_cases l <;> simp [R]
    have h4 := Real.sin_sq_add_cos_sq α
    rw [h3]
    ext k l
    fin_cases k <;> fin_cases l <;> simp [mul_apply, Fin.sum_univ_three, mul_comm] <;> linarith
  · have h1 : ∀ᶠ x in 𝓝 (N.handle i 0), Φ x = x := by
      filter_upwards [(N.handle i).open_target.mem_nhds ((N.handle i).map_source
        ((N.isScaled i).source_eq ▸ mem_ball_self hB))] with x hx
      exact hΦ' x fun hx' => disjoint_left.1 (N.disjoint hij) (.inl hx) (.inl hx')
    refine ⟨h1.self_of_nhds, 1, by simp, h1.eventually_nhds.mono fun x hx k => ?_⟩
    have h2 : mfderiv (𝓡 3) (𝓡 3) Φ x = .id ℝ _ :=
      ((hasMFDerivAt_id x).congr_of_eventuallyEq hx).mfderiv
    have h3 (z : M) (hz : z = x) : N.frame k x = (N.frame k z : EuclideanSpace ℝ (Fin 3)) := by
      rw [hz]
    refine (congrArg (fun D => D (N.frame k x)) h2).trans ((h3 _ hx.self_of_nhds).trans ?_)
    show N.frame k (Φ x) = _
    simp [one_apply, ite_smul]

end SeibergWitten.HeegaardPlug.AlignedField
