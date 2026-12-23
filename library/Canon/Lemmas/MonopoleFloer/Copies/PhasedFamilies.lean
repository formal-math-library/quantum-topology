/-
Isotopies of copies, and the pairs along them.
-/
import Canon.Lemmas.MonopoleFloer.Copies.SectionPath

/-!
# The pairs along isotopies of copies

Along an isotopy of copies the spinors follow the frames by parallel transport of the direction, up
to a phase. Where the frames and the isotopies of two families belong together, the pairs correspond
to each other in the same way.

## Main definition

* `FurtherProofs.MonopoleKnot.IsPhasedFamily`: such bijections of pairs.

## Main result

* `FurtherProofs.MonopoleKnot.IsPhasedFamily.value_eq`: **two families** which belong together.
-/

open scoped ContDiff Manifold Matrix Quaternion Topology
open Set Manifold MonopoleFloer SeibergWitten

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- The rotations of frames which are identified. -/
private theorem rotation_eq {e₀ e₁ e₀' e₁' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {E : OpenPartialHomeomorph Y Y} (h₀ : IsFrameIdentification e₀ e₀' E)
    (h₁ : IsFrameIdentification e₁ e₁' E)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e₀' univ)
    {f f' : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {z : Y} (hz : z ∈ E.source) (hfz : f z ∈ E.source)
    (hf : ∀ᶠ w in 𝓝 z, f' (E w) = E (f w)) {R R' : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : ∀ i, mfderiv (𝓡 3) (𝓡 3) f z (e₁ i z) = ∑ k, R i k • e₀ k (f z))
    (hR' : ∀ i, mfderiv (𝓡 3) (𝓡 3) f' (E z) (e₁' i (E z)) = ∑ k, R' i k • e₀' k (f' (E z))) :
    R' = R := by
  have h1 : mfderiv (𝓡 3) (𝓡 3) (f' ∘ E) z = mfderiv (𝓡 3) (𝓡 3) (E ∘ f) z :=
    Filter.EventuallyEq.mfderiv_eq hf
  rw [mfderiv_comp z (f'.contMDiff.mdifferentiable (by simp) _) (h₁.mdifferentiableAt hz),
    mfderiv_comp z (h₀.mdifferentiableAt hfz) (f.contMDiff.mdifferentiable (by simp) _)] at h1
  have h2 : f' (E z) = E (f z) := hf.self_of_nhds
  have h3 (i : Fin 3) : (∑ k, R' i k • e₀' k (E (f z)) : EuclideanSpace ℝ (Fin 3)) =
      ∑ k, R i k • e₀' k (E (f z)) := by
    have h4 : (∑ k, R' i k • e₀' k (f' (E z)) : EuclideanSpace ℝ (Fin 3)) =
        mfderiv (𝓡 3) (𝓡 3) E (f z) (∑ k, R i k • e₀ k (f z)) := by
      rw [← hR i]
      refine (hR' i).symm.trans (Eq.trans ?_ (DFunLike.congr_fun h1 (e₁ i z)))
      exact congrArg (mfderiv (𝓡 3) (𝓡 3) f' (E z)) (h₁.mfderiv_eq z hz i).symm
    rw [h2] at h4
    refine h4.trans ((map_sum (mfderiv (𝓡 3) (𝓡 3) E (f z)) _ _).trans
      (Finset.sum_congr rfl fun k _ => (map_smul _ _ _).trans ?_))
    exact congrArg (R i k • ·) (h₀.mfderiv_eq _ hfz k)
  ext i k
  have h5 := congrArg (he.coeff k (E (f z))) (h3 i)
  exact (he.coeff_sum_smul (mem_univ (E (f z))) (R' i) k).symm.trans
    (h5.trans (he.coeff_sum_smul (mem_univ (E (f z))) (R i) k))

omit [IsManifold (𝓡 3) ∞ Y] in
/-- **The isometries of pairs along copies**: `Φ` is the isotopy, `e` are the frames, and the
spinors turn along with the direction `m`, up to the phase `ξ`. -/
structure IsPhasedFamily (m : Y → Fin 3 → ℝ) (e : ℝ → Fin 3 → (y : Y) → TangentSpace (𝓡 3) y)
    (Φ : ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y) (ξ : ℝ → Y → ℝ) (I : ℝ → PairIso Y Y) : Prop where
  map_eq (v : ℝ) : (I v).map = (Φ v).symm.toEquiv
  exists_rotation : ∃ R : ℝ → Y → Matrix (Fin 3) (Fin 3) ℝ,
    (∀ v y, R v y * (R v y)ᵀ = 1 ∧ (R v y).det = 1) ∧
    (∀ v y i, mfderiv (𝓡 3) (𝓡 3) (Φ v).symm y (e v i y) = ∑ k, R v y i k • e 0 k ((Φ v).symm y)) ∧
    (∀ v y x, (I v).form y x = R v y *ᵥ x) ∧
    ∀ v y p, (I v).spinor (Φ v y) p = rotQ (R v (Φ v y))
      (p * ((Real.cos (ξ v y) + Real.sin (ξ v y) * imQ (m y)) *
        turnAlong (fun r => (R r (Φ r y))ᵀ *ᵥ m (Φ r y)) v))

/-- **Two families** which belong together: the pairs correspond to each other in the same way. -/
theorem IsPhasedFamily.value_eq {m m' : Y → Fin 3 → ℝ}
    {e e' : ℝ → Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {Φ Φ' : ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
    {ξ ξ' : ℝ → Y → ℝ} {I I' : ℝ → PairIso Y Y} (h : IsPhasedFamily m e Φ ξ I)
    (h' : IsPhasedFamily m' e' Φ' ξ' I')
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e' 0) univ)
    {E : OpenPartialHomeomorph Y Y} (hE : ∀ v, IsFrameIdentification (e v) (e' v) E)
    (hΦ : ∀ v, ∀ y ∈ E.source, Φ v y ∈ E.source ∧ Φ' v (E y) = E (Φ v y))
    (hm : ∀ y ∈ E.source, m' (E y) = m y) (hξ : ∀ v, ∀ y ∈ E.source, ξ' v (E y) = ξ v y) (v : ℝ)
    {y : Y} (hy : y ∈ E.source) : (I' v).value (Φ' v (E y)) = (I v).value (Φ v y) := by
  obtain ⟨R, -, hd, hf, hs⟩ := h.exists_rotation
  obtain ⟨R', -, hd', hf', hs'⟩ := h'.exists_rotation
  have h1 (r : ℝ) : R' r (Φ' r (E y)) = R r (Φ r y) := by
    obtain ⟨h2, h3⟩ := hΦ r y hy
    have h4 : (Φ r).symm (Φ r y) ∈ E.source := ((Φ r).symm_apply_apply y).symm ▸ hy
    rw [h3]
    refine rotation_eq (hE 0) (hE r) he h2 h4 ?_ (hd r _) (hd' r _)
    filter_upwards [(Φ r).symm.continuous.continuousAt.eventually (E.open_source.mem_nhds h4)]
      with w hw
    have h5 := (hΦ r _ hw).2
    rw [(Φ r).apply_symm_apply] at h5
    exact (Φ' r).injective (((Φ' r).apply_symm_apply _).trans h5.symm)
  have h2 : turnAlong (fun r => (R' r (Φ' r (E y)))ᵀ *ᵥ m' (Φ' r (E y))) v =
      turnAlong (fun r => (R r (Φ r y))ᵀ *ᵥ m (Φ r y)) v :=
    congrArg (turnAlong · v) (funext fun r => by
      rw [h1, (hΦ r y hy).2, hm _ (hΦ r y hy).1])
  refine ContinuousLinearMap.ext fun p => ?_
  rw [PairIso.value_apply, PairIso.value_apply, hf, hf', hs, hs', h1, h2, hm y hy, hξ v y hy]

end FurtherProofs.MonopoleKnot
