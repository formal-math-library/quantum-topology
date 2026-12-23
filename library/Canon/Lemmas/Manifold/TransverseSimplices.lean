/-
Lemmas only: smooth simplices are made transverse to a map by a free deformation.
-/
import Canon.Geometry.Manifold.SmoothSingularChains
import Canon.Lemmas.Manifold.FreeDeformation

/-!
# Transverse simplices

A smooth simplex of a manifold is transverse to a map on all its faces once it is moved by a free
deformation with almost any parameter.  The time of the deformation may be an affine function on the
simplex, if the simplex is transverse to the map where the function vanishes: so the prisms over a
transverse simplex are transverse.

## Main results

* `Manifold.IsTransverseSimplex`: smooth simplices transverse to a map on all their faces.
* `Manifold.IsFreeDeformation.ae_isTransverseSimplex`: general position of a simplex.
* `Manifold.IsFreeDeformation.ae_isTransverseSimplex_of_isTransverseSimplex`: general position of
  a prism.
-/

open Function MeasureTheory Metric Set
open scoped ContDiff Manifold

noncomputable section

namespace Manifold

/-- The map of `ℝ^{k+1}` onto the open face of the simplex with vertices in `J`. -/
def openFaceMap {k : ℕ} (J : Finset (Fin (k + 1))) (x : Fin (k + 1) → ℝ) (a : Fin (k + 1)) : ℝ :=
  if a ∈ J then Real.exp (x a) / ∑ b ∈ J, Real.exp (x b) else 0

section OpenFace

variable {k : ℕ} {J : Finset (Fin (k + 1))}

/-- The total weight is positive. -/
theorem sum_exp_pos (hJ : J.Nonempty) (x : Fin (k + 1) → ℝ) : 0 < ∑ b ∈ J, Real.exp (x b) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) hJ

/-- The map onto an open face is smooth. -/
theorem contDiff_openFaceMap (hJ : J.Nonempty) : ContDiff ℝ ∞ (openFaceMap J) := by
  refine contDiff_pi.2 fun a => ?_
  by_cases ha : a ∈ J
  · simp only [openFaceMap, if_pos ha]
    exact (contDiff_apply ℝ ℝ a).exp.div (ContDiff.sum fun b _ => (contDiff_apply ℝ ℝ b).exp)
      fun x => (sum_exp_pos hJ x).ne'
  · simp only [openFaceMap, if_neg ha]
    exact contDiff_const

/-- The weights add up to one. -/
theorem sum_openFaceMap (hJ : J.Nonempty) (x : Fin (k + 1) → ℝ) : ∑ a, openFaceMap J x a = 1 := by
  simp only [openFaceMap, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div]
  exact div_self (sum_exp_pos hJ x).ne'

/-- The map has its values in the simplex. -/
theorem openFaceMap_mem (hJ : J.Nonempty) (x : Fin (k + 1) → ℝ) :
    openFaceMap J x ∈ stdSimplex ℝ (Fin (k + 1)) := by
  refine ⟨fun a => ?_, sum_openFaceMap hJ x⟩
  unfold openFaceMap
  split_ifs
  · exact div_nonneg (Real.exp_pos _).le (sum_exp_pos hJ x).le
  · exact le_rfl

/-- Every point of the simplex lies in the open face of its nonzero coordinates. -/
theorem openFaceMap_log (t : stdSimplex ℝ (Fin (k + 1))) :
    openFaceMap {a | t a ≠ 0} (fun a => Real.log (t a)) = t := by
  have h1 (a : Fin (k + 1)) (ha : t a ≠ 0) : Real.exp (Real.log (t a)) = t a :=
    Real.exp_log ((t.2.1 a).lt_of_ne' ha)
  have h2 : ∑ b ∈ ({a | t a ≠ 0} : Finset (Fin (k + 1))), Real.exp (Real.log (t b)) = 1 := by
    rw [Finset.sum_congr rfl fun b hb => h1 b (Finset.mem_filter.1 hb).2, Finset.sum_filter_ne_zero]
    exact t.2.2
  funext a
  simp only [openFaceMap, h2, div_one, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with ha
  · exact h1 a ha
  · exact (not_not.1 ha).symm

/-- The derivatives are tangent to the face. -/
theorem fderiv_openFaceMap (hJ : J.Nonempty) (x v : Fin (k + 1) → ℝ) :
    ∑ a, fderiv ℝ (openFaceMap J) x v a = 0 ∧ ∀ a ∉ J, fderiv ℝ (openFaceMap J) x v a = 0 := by
  have h1 := hasFDerivAt_pi'.1
    ((contDiff_openFaceMap hJ).differentiable (by simp) x).hasFDerivAt
  constructor
  · have h2 : HasFDerivAt (fun y => ∑ a, openFaceMap J y a) _ x :=
      HasFDerivAt.fun_sum fun a _ => h1 a
    rw [funext (sum_openFaceMap hJ)] at h2
    simpa using DFunLike.congr_fun (h2.unique (hasFDerivAt_const 1 x)) v
  · intro a ha
    have h2 := h1 a
    rw [show (fun y => openFaceMap J y a) = fun _ => 0 from funext fun y => if_neg ha] at h2
    simpa using DFunLike.congr_fun (h2.unique (hasFDerivAt_const 0 x)) v

/-- The tangent vectors of a face lift along a map of vertices. -/
theorem exists_linearMap_eq {n : ℕ} (f : Fin (k + 1) → Fin (n + 1)) (t : stdSimplex ℝ (Fin (k + 1)))
    {u : Fin (n + 1) → ℝ} (hu : ∑ a, u a = 0) (hut : ∀ a, stdSimplex.map f t a = 0 → u a = 0) :
    ∃ v : Fin (k + 1) → ℝ, ∑ j, v j = 0 ∧ (∀ j, t j = 0 → v j = 0) ∧
      FunOnFinite.linearMap ℝ ℝ f v = u := by
  have h1 (a : Fin (n + 1)) : ∑ j with f j = a, t j / stdSimplex.map f t (f j) * u (f j) = u a := by
    by_cases ha : stdSimplex.map f t a = 0
    · rw [hut a ha]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [(Finset.mem_filter.1 hj).2, hut a ha, mul_zero]
    · rw [Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2], ← Finset.sum_mul,
        ← Finset.sum_div]
      have h2 : ∑ j with f j = a, t j = stdSimplex.map f t a := by
        rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
      rw [h2, div_self ha, one_mul]
  refine ⟨fun j => t j / stdSimplex.map f t (f j) * u (f j), ?_, fun j hj => by simp [hj],
    funext fun a => ?_⟩
  · rw [← Finset.sum_fiberwise Finset.univ f, Finset.sum_congr rfl fun a _ => h1 a, hu]
  · rw [FunOnFinite.linearMap_apply_apply, h1 a]

end OpenFace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {F HM M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM} [TopologicalSpace M] [ChartedSpace HM M]
  {k : ℕ}

/-- A simplex stays smooth when it is read through a map of vertices. -/
theorem IsSmoothOnSimplex.comp_map {n : ℕ} {σ : stdSimplex ℝ (Fin (n + 1)) → X}
    (hσ : IsSmoothOnSimplex 𝓘(ℝ, E) X n σ) (f : Fin (k + 1) → Fin (n + 1)) :
    IsSmoothOnSimplex 𝓘(ℝ, E) X k (σ ∘ stdSimplex.map f) :=
  (SmoothSimplex.comap f ⟨σ, hσ⟩).2

/-- A smooth simplex stays smooth under a free deformation whose time is affine on the simplex. -/
theorem IsFreeDeformation.isSmoothOnSimplex {N : ℕ} {h : EuclideanSpace ℝ (Fin N) × ℝ × X → X}
    (hh : IsFreeDeformation E ∅ h) {w : EuclideanSpace ℝ (Fin N)} (hw : w ∈ ball 0 1)
    {σ : stdSimplex ℝ (Fin (k + 1)) → X} (hσ : IsSmoothOnSimplex 𝓘(ℝ, E) X k σ)
    (τ : Fin (k + 1) → ℝ) :
    IsSmoothOnSimplex 𝓘(ℝ, E) X k fun t => h (w, ∑ j, t j * τ j, σ t) := by
  obtain ⟨U, g, hU, hΔ, hg, hgσ⟩ := hσ
  refine ⟨U, fun x => h (w, ∑ j, x j * τ j, g x), hU, hΔ, ?_,
    fun t => congrArg (fun x => h (w, ∑ j, t j * τ j, x)) (hgσ t)⟩
  have h1 : ContDiff ℝ ∞ fun x : Fin (k + 1) → ℝ => ∑ j, x j * τ j :=
    ContDiff.sum fun j _ => (contDiff_apply ℝ ℝ j).mul contDiff_const
  exact hh.contMDiffOn.comp (contMDiffOn_const.prodMk (h1.contMDiff.contMDiffOn.prodMk hg))
    fun x _ => ⟨hw, mem_univ _⟩

variable (E IM) in
/-- The singular simplex `σ` is **smooth and transverse to the map `i` on all its faces**: where a
face meets `i`, the tangent vectors of the face and those of `i` span the tangent space. -/
def IsTransverseSimplex (i : M → X) (σ : stdSimplex ℝ (Fin (k + 1)) → X) : Prop :=
  ∃ (U : Set (Fin (k + 1) → ℝ)) (g : (Fin (k + 1) → ℝ) → X), IsOpen U ∧
    stdSimplex ℝ (Fin (k + 1)) ⊆ U ∧ ContMDiffOn 𝓘(ℝ, Fin (k + 1) → ℝ) 𝓘(ℝ, E) ∞ g U ∧
    (∀ t : stdSimplex ℝ (Fin (k + 1)), g t = σ t) ∧
    ∀ (t : stdSimplex ℝ (Fin (k + 1))) (m : M), σ t = i m → ∀ e : E,
      ∃ v u, ∑ a, v a = 0 ∧ (∀ a, t a = 0 → v a = 0) ∧
        sumDeriv 𝓘(ℝ, Fin (k + 1) → ℝ) IM 𝓘(ℝ, E) g i t m (v, u) = e

/-- A transverse simplex stays transverse when it is read through a map of vertices. -/
theorem IsTransverseSimplex.comp_map {i : M → X} {n : ℕ} {σ : stdSimplex ℝ (Fin (n + 1)) → X}
    (hσ : IsTransverseSimplex E IM i σ) (f : Fin (k + 1) → Fin (n + 1)) :
    IsTransverseSimplex E IM i fun t : stdSimplex ℝ (Fin (k + 1)) =>
      σ (stdSimplex.map f t) := by
  obtain ⟨U, g, hU, hΔ, hg, hgσ, hσ⟩ := hσ
  let L : (Fin (k + 1) → ℝ) →L[ℝ] Fin (n + 1) → ℝ :=
    LinearMap.toContinuousLinearMap (FunOnFinite.linearMap ℝ ℝ f)
  refine ⟨L ⁻¹' U, g ∘ L, hU.preimage L.continuous, fun t ht => hΔ (stdSimplex.map f ⟨t, ht⟩).2,
    hg.comp L.contMDiff.contMDiffOn fun _ hx => hx, fun t => hgσ (stdSimplex.map f t),
    fun t m htm e => ?_⟩
  obtain ⟨v', u, h1, h2, h3⟩ := hσ (stdSimplex.map f t) m htm e
  obtain ⟨v, hv, hvt, hvv⟩ := exists_linearMap_eq f t h1 h2
  refine ⟨v, u, hv, hvt, Eq.trans ?_ h3⟩
  let g' : (Fin (n + 1) → ℝ) →L[ℝ] E := mfderiv 𝓘(ℝ, Fin (n + 1) → ℝ) 𝓘(ℝ, E) g (L t)
  have h4 : HasMFDerivAt 𝓘(ℝ, Fin (n + 1) → ℝ) 𝓘(ℝ, E) g (L t) g' :=
    ((hg.contMDiffAt (hU.mem_nhds (hΔ (stdSimplex.map f t).2))).mdifferentiableAt
      (by simp)).hasMFDerivAt
  have h5 : HasMFDerivAt 𝓘(ℝ, Fin (k + 1) → ℝ) 𝓘(ℝ, E) (g ∘ L) t (g'.comp L) :=
    h4.comp (t : Fin (k + 1) → ℝ) L.hasMFDerivAt
  exact (congrArg (fun l : (Fin (k + 1) → ℝ) →L[ℝ] E => l v +
    (show F →L[ℝ] E from mfderiv IM 𝓘(ℝ, E) i m) u) h5.mfderiv).trans
      (congrArg (fun y => g' y + (show F →L[ℝ] E from mfderiv IM 𝓘(ℝ, E) i m) u) hvv)

open Topology in
/-- The transversality of a simplex does not depend on the way in which the simplex is extended to a
map on an open set. -/
theorem IsTransverseSimplex.exists_sumDeriv_eq {i : M → X} {σ : stdSimplex ℝ (Fin (k + 1)) → X}
    (hσ : IsTransverseSimplex E IM i σ) {g : (Fin (k + 1) → ℝ) → X}
    (hgσ : ∀ t : stdSimplex ℝ (Fin (k + 1)), g t = σ t) {t : stdSimplex ℝ (Fin (k + 1))}
    (hg : MDifferentiableAt 𝓘(ℝ, Fin (k + 1) → ℝ) 𝓘(ℝ, E) g t) {m : M} (htm : σ t = i m) (e : E) :
    ∃ v u, ∑ a, v a = 0 ∧ (∀ a, t a = 0 → v a = 0) ∧
      sumDeriv 𝓘(ℝ, Fin (k + 1) → ℝ) IM 𝓘(ℝ, E) g i t m (v, u) = e := by
  obtain ⟨U, g', hU, hΔ, hg', hgσ', h⟩ := hσ
  obtain ⟨v, u, hv, hvt, huv⟩ := h t m htm e
  refine ⟨v, u, hv, hvt, Eq.trans ?_ huv⟩
  let γ (r : ℝ) : Fin (k + 1) → ℝ := t + r • v
  have hγ0 : γ 0 = t := by simp [γ]
  have hγ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (k + 1) → ℝ) γ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight v) :=
    (((1 : ℝ →L[ℝ] ℝ).smulRight v).hasFDerivAt.const_add (t : Fin (k + 1) → ℝ)).hasMFDerivAt
  have hγΔ : ∀ᶠ r in 𝓝 0, γ r ∈ stdSimplex ℝ (Fin (k + 1)) := by
    have h1 : ∀ᶠ r in 𝓝 0, ∀ a, 0 ≤ γ r a := Filter.eventually_all.2 fun a => by
      by_cases ha : t a = 0
      · exact Filter.Eventually.of_forall fun r => by simp [γ, ha, hvt a ha]
      · have h2 : Continuous fun r => γ r a := by fun_prop
        have h3 : 0 < γ 0 a := hγ0 ▸ (t.2.1 a).lt_of_ne' ha
        exact (h2.tendsto 0).eventually (le_mem_nhds h3)
    filter_upwards [h1] with r hr
    refine ⟨hr, ?_⟩
    have h2 : ∑ a, t a = 1 := t.2.2
    simp [γ, Finset.sum_add_distrib, ← Finset.mul_sum, hv, h2]
  let D : (Fin (k + 1) → ℝ) →L[ℝ] E := mfderiv 𝓘(ℝ, Fin (k + 1) → ℝ) 𝓘(ℝ, E) g t
  let D' : (Fin (k + 1) → ℝ) →L[ℝ] E := mfderiv 𝓘(ℝ, Fin (k + 1) → ℝ) 𝓘(ℝ, E) g' t
  have h1 : HasMFDerivAt 𝓘(ℝ, Fin (k + 1) → ℝ) 𝓘(ℝ, E) g (γ 0) D := by
    rw [hγ0]
    exact hg.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, Fin (k + 1) → ℝ) 𝓘(ℝ, E) g' (γ 0) D' := by
    rw [hγ0]
    exact ((hg'.contMDiffAt (hU.mem_nhds (hΔ t.2))).mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 : D.comp ((1 : ℝ →L[ℝ] ℝ).smulRight v) = D'.comp ((1 : ℝ →L[ℝ] ℝ).smulRight v) :=
    hasMFDerivAt_unique (h1.comp 0 hγ) ((h2.comp 0 hγ).congr_of_eventuallyEq
      (hγΔ.mono fun r hr => (hgσ ⟨γ r, hr⟩).trans (hgσ' ⟨γ r, hr⟩).symm))
  have h4 : D v = D' v := by simpa using DFunLike.congr_fun h3 1
  exact congrArg (· + (show F →L[ℝ] E from mfderiv IM 𝓘(ℝ, E) i m) u) h4

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ F]
  [IsManifold IM ∞ M] [BoundarylessManifold IM M] [SecondCountableTopology M]
  {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {Y : Type} [TopologicalSpace Y]
  [ChartedSpace E₀ Y] {N : ℕ} {h : EuclideanSpace ℝ (Fin N) × ℝ × Y → Y} {Φ : Y → X} {i : M → X}

/-- **General position of a simplex.** Let `Φ` be transverse to `i`, and let the time of a free
deformation of the source of `Φ` be an affine function on a smooth simplex, not negative.  If `Φ` on
the simplex is transverse to `i` on the face where the function vanishes, then `Φ` on the deformed
simplex is so on all its faces, for almost all parameters. -/
theorem IsFreeDeformation.ae_isTransverseSimplex (hh : IsFreeDeformation E₀ ∅ h)
    (hΦ : ContMDiff 𝓘(ℝ, E₀) 𝓘(ℝ, E) ∞ Φ) (hi : ContMDiff IM 𝓘(ℝ, E) ∞ i)
    (hΦi : ∀ y m, Φ y = i m → Surjective (sumDeriv 𝓘(ℝ, E₀) IM 𝓘(ℝ, E) Φ i y m))
    {U : Set (Fin (k + 1) → ℝ)} (hU : IsOpen U) (hΔ : stdSimplex ℝ (Fin (k + 1)) ⊆ U)
    {g : (Fin (k + 1) → ℝ) → Y} (hg : ContMDiffOn 𝓘(ℝ, Fin (k + 1) → ℝ) 𝓘(ℝ, E₀) ∞ g U)
    {τ : Fin (k + 1) → ℝ} (hτ : ∀ j, 0 ≤ τ j) (hgi : ∀ (t : stdSimplex ℝ (Fin (k + 1))) (m : M),
      (∀ j, t j ≠ 0 → τ j = 0) → Φ (g t) = i m → ∀ e : E, ∃ v u, ∑ j, v j = 0 ∧
        (∀ j, t j = 0 → v j = 0) ∧
          sumDeriv 𝓘(ℝ, Fin (k + 1) → ℝ) IM 𝓘(ℝ, E) (Φ ∘ g) i t m (v, u) = e) :
    ∀ᵐ w, w ∈ ball 0 1 → IsTransverseSimplex E IM i
      fun t : stdSimplex ℝ (Fin (k + 1)) => Φ (h (w, ∑ j, t j * τ j, g t)) := by
  have hτ' : ContDiff ℝ ∞ fun x : Fin (k + 1) → ℝ => ∑ j, x j * τ j :=
    ContDiff.sum fun j _ => (contDiff_apply ℝ ℝ j).mul contDiff_const
  have h1 : ∀ᵐ w, ∀ J : Finset (Fin (k + 1)), (∃ j ∈ J, τ j ≠ 0) → w ∈ ball 0 1 → ∀ x m,
      Φ (h (w, ∑ j, openFaceMap J x j * τ j, g (openFaceMap J x))) = i m →
        Surjective (sumDeriv 𝓘(ℝ, Fin (k + 1) → ℝ) IM 𝓘(ℝ, E)
          (fun x => Φ (h (w, ∑ j, openFaceMap J x j * τ j, g (openFaceMap J x)))) i x m) := by
    refine ae_all_iff.2 fun J => ?_
    by_cases hJ : ∃ j ∈ J, τ j ≠ 0
    · obtain ⟨j, hj, hj'⟩ := hJ
      have hJ' : J.Nonempty := ⟨j, hj⟩
      have h2 : ContMDiff 𝓘(ℝ, Fin (k + 1) → ℝ) 𝓘(ℝ, E₀) ∞ fun x => g (openFaceMap J x) :=
        contMDiffOn_univ.1 (hg.comp (contDiff_openFaceMap hJ').contMDiff.contMDiffOn fun x _ =>
          hΔ (openFaceMap_mem hJ' x))
      have h3 (x : Fin (k + 1) → ℝ) : 0 < ∑ j, openFaceMap J x j * τ j := by
        refine Finset.sum_pos' (fun j _ => mul_nonneg ((openFaceMap_mem hJ' x).1 j) (hτ j))
          ⟨j, Finset.mem_univ j, mul_pos ?_ ((hτ j).lt_of_ne' hj')⟩
        rw [openFaceMap, if_pos hj]
        exact div_pos (Real.exp_pos _) (sum_exp_pos hJ' x)
      filter_upwards [hh.ae_surjective_sumDeriv (hτ'.comp (contDiff_openFaceMap hJ')).contMDiff h2
        hΦ hi (fun y m _ => hΦi y m) fun x _ m _ h0 => absurd h0 (by simpa using h3 x)] with
          w hw _ hwb x m hxm
      exact hw hwb x BoundarylessManifold.isInteriorPoint m BoundarylessManifold.isInteriorPoint hxm
    · exact Filter.Eventually.of_forall fun w hJ' => (hJ hJ').elim
  filter_upwards [h1] with w hw hwb
  let f (x : Fin (k + 1) → ℝ) : Y := h (w, ∑ j, x j * τ j, g x)
  have hf : ContMDiffOn 𝓘(ℝ, Fin (k + 1) → ℝ) 𝓘(ℝ, E) ∞ (Φ ∘ f) U :=
    hΦ.comp_contMDiffOn (hh.contMDiffOn.comp (contMDiffOn_const.prodMk
      (hτ'.contMDiff.contMDiffOn.prodMk hg)) fun x _ => ⟨hwb, mem_univ _⟩)
  refine ⟨U, Φ ∘ f, hU, hΔ, hf, fun t => rfl, fun t m htm e => ?_⟩
  have hgt : MDifferentiableAt 𝓘(ℝ, Fin (k + 1) → ℝ) 𝓘(ℝ, E₀) g t :=
    (hg.contMDiffAt (hU.mem_nhds (hΔ t.2))).mdifferentiableAt (by simp)
  by_cases ht : ∀ j, t j ≠ 0 → τ j = 0
  · -- the deformation is constant on the face
    have h2 : ∑ j, t j * τ j = 0 := Finset.sum_eq_zero fun j _ => by
      by_cases hj : t j = 0
      · rw [hj, zero_mul]
      · rw [ht j hj, mul_zero]
    have h3 : ∑ j, t j * τ j ≤ 0 ∨ g t ∈ (∅ : Set Y) := Or.inl h2.le
    have h4 : f t = g t := hh.apply_eq w _ _ h3
    obtain ⟨v, u, hv, hv', huv⟩ := hgi t m ht ((congrArg Φ h4).symm.trans htm) e
    refine ⟨v, u, hv, hv', Eq.trans ?_ huv⟩
    let g' : (Fin (k + 1) → ℝ) →L[ℝ] E₀ := mfderiv 𝓘(ℝ, Fin (k + 1) → ℝ) 𝓘(ℝ, E₀) g t
    let Φ' : E₀ →L[ℝ] E := mfderiv 𝓘(ℝ, E₀) 𝓘(ℝ, E) Φ (g t)
    have hΦ' : HasMFDerivAt 𝓘(ℝ, E₀) 𝓘(ℝ, E) Φ (g t) Φ' :=
      (hΦ.mdifferentiableAt (by simp)).hasMFDerivAt
    have h5 : HasMFDerivAt 𝓘(ℝ, Fin (k + 1) → ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E₀))
        (fun x : Fin (k + 1) → ℝ => (∑ j, x j * τ j, g x)) t
          ((fderiv ℝ (fun x : Fin (k + 1) → ℝ => ∑ j, x j * τ j) t).prod g') :=
      (hτ'.differentiable (by simp) _).hasFDerivAt.hasMFDerivAt.prodMk hgt.hasMFDerivAt
    have h6 : HasMFDerivAt 𝓘(ℝ, Fin (k + 1) → ℝ) 𝓘(ℝ, E₀) f t g' :=
      (hh.hasMFDerivAt w hwb _ _ h3).comp (t : Fin (k + 1) → ℝ) h5
    have h7 : HasMFDerivAt 𝓘(ℝ, E₀) 𝓘(ℝ, E) Φ (f t) Φ' := h4 ▸ hΦ'
    exact congrArg (fun L : (Fin (k + 1) → ℝ) →L[ℝ] E => L v +
      (show F →L[ℝ] E from mfderiv IM 𝓘(ℝ, E) i m) u)
        ((h7.comp (t : Fin (k + 1) → ℝ) h6).mfderiv.trans
          (hΦ'.comp (t : Fin (k + 1) → ℝ) hgt.hasMFDerivAt).mfderiv.symm)
  · -- the deformation moves the face freely
    have ht' := openFaceMap_log t
    set J : Finset (Fin (k + 1)) := {j | t j ≠ 0}
    set x : Fin (k + 1) → ℝ := fun j => Real.log (t j)
    obtain ⟨j, hj, hj'⟩ : ∃ j ∈ J, τ j ≠ 0 := by
      push Not at ht
      simpa [J] using ht
    have hJ : J.Nonempty := ⟨j, hj⟩
    let L : (Fin (k + 1) → ℝ) →L[ℝ] Fin (k + 1) → ℝ := fderiv ℝ (openFaceMap J) x
    let f' : (Fin (k + 1) → ℝ) →L[ℝ] E := mfderiv 𝓘(ℝ, Fin (k + 1) → ℝ) 𝓘(ℝ, E) (Φ ∘ f) t
    have h3 : HasMFDerivAt 𝓘(ℝ, Fin (k + 1) → ℝ) 𝓘(ℝ, E) (Φ ∘ f) (openFaceMap J x) f' := by
      rw [ht']
      exact ((hf.contMDiffAt (hU.mem_nhds (hΔ t.2))).mdifferentiableAt (by simp)).hasMFDerivAt
    have h4 : HasMFDerivAt 𝓘(ℝ, Fin (k + 1) → ℝ) 𝓘(ℝ, E) (fun x => Φ (f (openFaceMap J x))) x
        (f'.comp L) :=
      h3.comp x ((contDiff_openFaceMap hJ).differentiable (by simp) x).hasFDerivAt.hasMFDerivAt
    obtain ⟨⟨v, u⟩, hvu⟩ := hw J ⟨j, hj, hj'⟩ hwb x m (by rw [ht']; exact htm) e
    obtain ⟨h5, h6⟩ := fderiv_openFaceMap hJ x v
    refine ⟨L v, u, h5, fun a ha => h6 a (by simp [J, ha]), Eq.trans ?_ hvu⟩
    exact congrArg (fun L : (Fin (k + 1) → ℝ) →L[ℝ] E => L v +
      (show F →L[ℝ] E from mfderiv IM 𝓘(ℝ, E) i m) u) h4.mfderiv.symm

/-- **General position of a prism.** Let `Φ` be transverse to `i`, and to `i` on a smooth simplex.
Then it stays so under a free deformation of the simplex whose time is affine on the simplex, for
almost all parameters. -/
theorem IsFreeDeformation.ae_isTransverseSimplex_of_isTransverseSimplex
    (hh : IsFreeDeformation E₀ ∅ h) (hΦ : ContMDiff 𝓘(ℝ, E₀) 𝓘(ℝ, E) ∞ Φ)
    (hi : ContMDiff IM 𝓘(ℝ, E) ∞ i)
    (hΦi : ∀ y m, Φ y = i m → Surjective (sumDeriv 𝓘(ℝ, E₀) IM 𝓘(ℝ, E) Φ i y m))
    {σ : stdSimplex ℝ (Fin (k + 1)) → Y} (hσ : IsSmoothOnSimplex 𝓘(ℝ, E₀) Y k σ)
    (hσi : IsTransverseSimplex E IM i (Φ ∘ σ)) {τ : Fin (k + 1) → ℝ} (hτ : ∀ j, 0 ≤ τ j) :
    ∀ᵐ w, w ∈ ball 0 1 → IsTransverseSimplex E IM i
      fun t : stdSimplex ℝ (Fin (k + 1)) => Φ (h (w, ∑ j, t j * τ j, σ t)) := by
  obtain ⟨U, g, hU, hΔ, hg, hgσ⟩ := hσ
  filter_upwards [hh.ae_isTransverseSimplex hΦ hi hΦi hU hΔ hg hτ fun t m _ htm =>
    hσi.exists_sumDeriv_eq (fun t => congrArg Φ (hgσ t)) ((hΦ.mdifferentiableAt (by simp)).comp _
      ((hg.contMDiffAt (hU.mem_nhds (hΔ t.2))).mdifferentiableAt (by simp)))
        ((congrArg Φ (hgσ t)).symm.trans htm)] with w hw hwb
  exact (congrArg (IsTransverseSimplex E IM i) (funext fun t => congrArg
    (fun y => Φ (h (w, ∑ j, t j * τ j, y))) (hgσ t))).mp (hw hwb)

end Manifold
