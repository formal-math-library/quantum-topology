/-
The linking number with ℝ³ in coordinates.
-/
import Canon.Lemmas.SkeinCount.Adapted.Hits
import Canon.Lemmas.SkeinCount.ChainNumber
import Canon.Lemmas.SkeinCount.FlatChart

/-!
# The linking number with `ℝ³` in coordinates

The chain of the flat brane is `{y₁ = y₂ = 0}`.  A transverse curve meets it with the sign of
`-y₃` times the sign of the Jacobian of `(y₁, y₂)`.

## Main results

* `Supplements.SkeinCount.weight_mul_intersectionSign`: the sign of a point in an adapted chart.
* `Supplements.SkeinCount.leavesChain_flat`: the curves that leave the chain at their boundary.
* `Supplements.SkeinCount.chainNumber_flat`: the linking number with `ℝ³`.
-/

open Set Module SkeinsOnBranes
open scoped Manifold ContDiff

noncomputable section

namespace Supplements.SkeinCount

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : RadialBraneFamily σ IM M} {s : ℝ} {U : Set X}
  {Φ : X → Fin 3 → ℂ}

/-- In an adapted chart a point of a curve on the chain, off the brane, counts with the sign of
`-y₃` times the sign of the Jacobian of `(y₁, y₂)`. -/
theorem weight_mul_intersectionSign [BoundarylessManifold IM M] (h : B.IsAdaptedChart s U Φ)
    (u : NodalMap E X) {p : u.carrier} (hpU : u.toFun p ∈ U) {w : B.Chain}
    (hw : u.toFun p = B.chainMap s w) (h2 : (Φ (u.toFun p) 2).im ≠ 0) {D : Fin 2 → Fin 3 → ℂ}
    (hD : ∀ k, D k = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ (u.toFun p) (u.partialDeriv p k)) :
    B.chainWeight w * Manifold.intersectionSign u.orientation B.chainOrientation
        B.ambientOrientation u.toFun (B.chainMap s) p w =
      ((SignType.sign ((D 1 0).im * (D 0 1).im - (D 0 0).im * (D 1 1).im) *
        -SignType.sign (Φ (u.toFun p) 2).im : SignType) : ℤ) := by
  classical
  have hcU : B.chainMap s w ∈ U := hw ▸ hpU
  rw [(h.2.2.2.2.2.2.1 w hcU).2.2.1, one_mul]
  obtain ⟨L, hL, hLo⟩ := h.isPointChart.exists_linearEquiv hpU
  let bA : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex (Equiv.swap 0 1)
  have hna : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hnb : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  have hV : 2 + 4 = finrank ℝ (Fin 3 → ℂ) := by
    rw [finrank_real_of_complex, finrank_fin_fun]
  have hA : (bA.reindex (finCongr hna.symm)).orientation = u.orientation.toFun p := by
    refine Eq.trans ?_ (u.orientation_eq p).symm
    refine congrArg Basis.orientation (Basis.eq_of_apply_eq fun i => ?_)
    simp [halfPlaneFrame, bA, Basis.reindex_apply]
  let oB : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) := B.chainOrientation.toFun w
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) := ⟨⟨0, by omega⟩⟩
  let bB' := (finBasis ℝ (EuclideanSpace ℝ (Fin 4))).adjustToOrientation oB
  let bB : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) := bB'.reindex (finCongr hnb)
  have hB : (bB.reindex (finCongr hnb.symm)).orientation = B.chainOrientation.toFun w := by
    change _ = oB
    rw [← (finBasis ℝ (EuclideanSpace ℝ (Fin 4))).orientation_adjustToOrientation oB]
    refine congrArg Basis.orientation (Basis.eq_of_apply_eq fun i => ?_)
    simp [bB, bB', Basis.reindex_apply]
  let q : Fin 4 → Fin 3 → ℂ := fun j => L (mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (B.chainMap s) w (bB j))
  let Dc : EuclideanSpace ℝ (Fin 4) →L[ℝ] (Fin 4 → ℝ) :=
    mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 4 → ℝ) (chainCoord ∘ Φ ∘ B.chainMap s) w
  have hq : ∀ j, q j = chainSection (Dc (bB j)) := fun j => by
    refine (hL _).trans
      (Eq.trans ?_ (h.isPointChart.chainSection_mfderiv_chainCoord hcU (bB j)).symm)
    have key : ∀ x : X, x = B.chainMap s w → ∀ e : E,
        (show Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ x e) =
          (show Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ (B.chainMap s w) e) := by
      rintro x rfl e
      rfl
    exact key _ hw _
  rw [Manifold.intersectionSign_eq_sign_det hna hnb hV bA bB hA hB complexFrame L hLo hw]
  congr 1
  rw [det_complexFrame_eq_mul hV (fun i => L (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (bA i))) q
    (fun j => by rw [hq j]; exact chainSection_im_zero _)
    (fun j => by rw [hq j]; exact chainSection_im_one _), sign_mul]
  have hmat : (Matrix.of fun i j : Fin 4 => ![(q j 2).im, (q j 0).re, (q j 1).re, (q j 2).re] i) =
      (Pi.basisFun ℝ (Fin 4)).toMatrix fun j => Dc (bB j) := by
    ext i j
    rw [Matrix.of_apply, Basis.toMatrix_apply, Pi.basisFun_repr, ← chainCoord_apply, hq j,
      chainCoord_chainSection]
  have hDL (k : Fin 2) : L (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single k 1)) = D k :=
    (hL _).trans (hD k).symm
  congr 1
  · rw [Matrix.det_fin_two]
    simp [bA, hDL]
  · rw [hmat, ← Basis.det_apply]
    refine (h.sign_det_chainCoord hcU ?_ bB hB).trans ?_
    · rwa [← hw]
    · rw [← hw]

/-- The identity is a chart of the flat brane. -/
theorem isOpening_id : Flat.IsOpening univ id id where
  isOpen := isOpen_univ
  zero_mem := mem_univ _
  contDiffAt _ _ := contDiffAt_id
  contDiff_inverse := contDiff_id
  inverse_mem _ := mem_univ _
  inverse_apply _ _ := rfl
  apply_inverse _ := rfl
  hasFDerivAt_zero := hasFDerivAt_id 0
  isReal_iff _ _ := .rfl
  chain_iff _ _ := .rfl
  apply_line m _ := ⟨1, one_ne_zero, fun t => by
    funext k
    fin_cases k <;> simp [Flat.real_apply, Flat.field]⟩

/-- A transverse curve leaves the chain of `ℝ³` at its boundary if the form of the first two
coordinates is not zero on it there. -/
theorem leavesChain_flat {u : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ)}
    (hu : u.IsTransverse Flat.brane.toBraneFamily s)
    (hb : ∀ p ∈ (𝓡∂ 2).boundary u.carrier, (u.partialDeriv p 1 0).re * (u.partialDeriv p 0 0).im +
      (u.partialDeriv p 1 1).re * (u.partialDeriv p 0 1).im ≠ 0) :
    u.LeavesChain Flat.brane.toBraneFamily s := by
  refine ⟨hu.1, fun p hp => ⟨fun w hw => by_contra fun hw' =>
    Flat.brane.chainMap_notMem s w hw' (hw ▸ hu.1 hp),
    fun m _ (τ : EuclideanSpace ℝ (Fin 3)) hτ h => hb p hp ?_⟩⟩
  have hr (v : EuclideanSpace ℝ (Fin 3)) : (show Fin 3 → ℂ from
      mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (Flat.brane.map s) m v) = Flat.real v := by
    show mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) Flat.real m v = _
    rw [mfderiv_eq_fderiv, Flat.real.fderiv]
    rfl
  have h0 : u.partialDeriv p 1 = Flat.real τ := hτ.symm.trans (hr τ)
  have h1 : inner ℝ Flat.field τ * Flat.form ![Flat.real Flat.field, u.partialDeriv p 0] =
      inner ℝ Flat.field Flat.field * Flat.form ![Flat.real τ, u.partialDeriv p 0] := by
    rw [← hr, ← hr]
    exact h
  rw [h0]
  rw [Flat.form_apply, Flat.form_apply] at h1
  simp [Flat.field, Flat.real_apply, Fin.sum_univ_three, EuclideanSpace.inner_single_left] at h1 ⊢
  linarith

/-- **The linking number with `ℝ³` in coordinates.**  The points of the interior with `y₁ = y₂ = 0`
count with the sign of `-y₃` times the sign of the Jacobian of `(y₁, y₂)`. -/
theorem chainNumber_flat {u : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ)}
    (hu : u.IsTransverse Flat.brane.toBraneFamily s) :
    u.chainNumber Flat.brane.toBraneFamily s =
      ∑ᶠ p ∈ {p ∈ (𝓡∂ 2).interior u.carrier | (u.toFun p 0).im = 0 ∧ (u.toFun p 1).im = 0},
        -(SignType.sign ((u.toFun p 2).im *
          ((u.partialDeriv p 1 0).im * (u.partialDeriv p 0 1).im -
            (u.partialDeriv p 0 0).im * (u.partialDeriv p 1 1).im)) : ℤ) := by
  classical
  have h := isOpening_id.isAdaptedChart s
  let S : Set (u.carrier × Flat.brane.Chain) :=
    {q | q.1 ∈ (𝓡∂ 2).interior u.carrier ∧ u.toFun q.1 = Flat.brane.chainMap s q.2}
  have h1 : u.chainNumber Flat.brane.toBraneFamily s = ∑ᶠ q ∈ S, Flat.brane.chainWeight q.2 *
      Manifold.intersectionSign u.orientation Flat.brane.chainOrientation
        Flat.brane.ambientOrientation u.toFun (Flat.brane.chainMap s) q.1 q.2 := by
    refine finsum_congr fun q => ?_
    rw [finsum_eq_if]
    by_cases hq : q.1 ∈ (𝓡∂ 2).interior u.carrier
    · by_cases hq' : u.toFun q.1 = Flat.brane.chainMap s q.2
      · rw [if_pos hq, if_pos (show q ∈ S from ⟨hq, hq'⟩)]
      · rw [if_pos hq, if_neg fun h => hq' h.2, Manifold.intersectionSign_of_ne hq', mul_zero]
    · rw [if_neg hq, if_neg fun h => hq h.1]
  rw [h1]
  have hoff {p : u.carrier} (hp : p ∈ (𝓡∂ 2).interior u.carrier) :
      u.toFun p ∉ range (Flat.brane.map s) := (hu.2.2 p ⟨hp, notMem_empty p⟩).1
  have hchain {q : u.carrier × Flat.brane.Chain} (hq : q ∈ S) :=
    NodalMap.im_two_ne_zero h hu hq.1 (mem_univ _) hq.2
  refine finsum_mem_eq_of_bijOn Prod.fst ⟨fun q hq => ⟨hq.1, (hchain hq).1, (hchain hq).2.1⟩,
    fun q hq q' hq' he => ?_, fun p hp => ?_⟩ fun q hq => ?_
  · refine Prod.ext he ((h.2.2.2.2.2.2.2.1 _ (mem_univ _) (hoff hq.1) (hchain hq).1
      (hchain hq).2.1).unique hq.2.symm ?_)
    rw [← hq'.2, he]
  · obtain ⟨w, hw, -⟩ := h.2.2.2.2.2.2.2.1 _ (mem_univ _) (hoff hp.1) hp.2.1 hp.2.2
    exact ⟨(p, w), ⟨hp.1, hw.symm⟩, rfl⟩
  · rw [weight_mul_intersectionSign h u (mem_univ _) hq.2 (hchain hq).2.2
      (D := fun k => u.partialDeriv q.1 k) fun k => ?_]
    · rw [sign_mul, mul_comm, id]
      simp
    · rw [mfderiv_id]
      rfl

end Supplements.SkeinCount
