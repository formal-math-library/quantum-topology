import Canon.Other.Proofs.HigherCategory.Tangle.Family
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Tangent spaces of families of tangles

The tangent spaces of an `n`-dimensional family of tangles have dimension at most `n`, so a
family of tangles meets no cut in the first `d - n` directions.
-/

open CategoryTheory Set Filter
open scoped ContDiff Topology

namespace Canon.HigherTangle

open Bordism

variable {d n l : ℕ} {lev : Fin d → ℕ}

/-- The velocity of a curve in a member of a family is a tangent vector. -/
theorem deriv_mem_tangentSpace {M : Set (Point d l)} {p : Point d l} {γ : ℝ → Fin d → ℝ}
    {v : Fin d → ℝ} (hγ : HasDerivAt γ v 0) (h0 : γ 0 = p.1)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), (γ t, p.2) ∈ M) : v ∈ tangentSpace M p := by
  have h1 : (1 : ℝ) ∈ tangentConeAt ℝ {t | (γ t, p.2) ∈ M} 0 := by
    simp [tangentConeAt_of_mem_nhds (show {t | (γ t, p.2) ∈ M} ∈ 𝓝 (0 : ℝ) from h)]
  have h2 := hγ.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone h1
  have h3 : v ∈ tangentConeAt ℝ (γ '' {t | (γ t, p.2) ∈ M}) p.1 := by simpa [h0] using h2
  exact Submodule.subset_span (tangentConeAt_mono (image_subset_iff.2 fun t ht ↦ ht) h3)

/-- A function constant on a member of a family has vanishing derivative on its tangent space. -/
theorem tangentSpace_le_ker {M : Set (Point d l)} {p : Point d l} {h : (Fin d → ℝ) → ℝ}
    {h' : (Fin d → ℝ) →L[ℝ] ℝ} (hd : HasFDerivAt h h' p.1) {c : ℝ} (hc : h p.1 = c)
    (hM : ∀ x, (x, p.2) ∈ M → h x = c) : tangentSpace M p ≤ LinearMap.ker h'.toLinearMap := by
  refine Submodule.span_le.2 fun v hv ↦ ?_
  have h2 := tangentConeAt_mono (t := {c}) (image_subset_iff.2 fun x hx ↦ hM x hx)
    (hd.hasFDerivWithinAt.mapsTo_tangent_cone hv)
  obtain ⟨ι, F, hF, a, e, -, hmem, hlim⟩ := exists_fun_of_mem_tangentConeAt h2
  have := hF
  refine (tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds
    (hmem.mono fun i hi ↦ ?_) : h' v = 0)
  simp only [hc, mem_singleton_iff, add_eq_left] at hi
  simp [hi]

/-- The tangent space of a fibrewise `n`-dimensional submanifold has dimension at most `n`. -/
theorem finrank_tangentSpace_le {M : Set (Point d l)} (hM : IsFibrewiseSubmanifold n M)
    {p : Point d l} (hp : p ∈ M) : Module.finrank ℝ (tangentSpace M p) ≤ n := by
  obtain ⟨Φ, L, hpΦ, hL, hsnd, hs, hs', hmem⟩ := hM p hp
  let φ : (Fin d → ℝ) → (Fin d → ℝ) := fun x ↦ (Φ (x, p.2)).1
  let ψ : (Fin d → ℝ) → (Fin d → ℝ) := fun x ↦ (Φ.symm (x, p.2)).1
  have hΦp : Φ p = (φ p.1, p.2) := Prod.ext rfl (hsnd p hpΦ)
  have hφd : DifferentiableAt ℝ φ p.1 := (hs.1 p hpΦ).differentiableAt (by simp)
  have hψd : DifferentiableAt ℝ ψ (φ p.1) := by
    have h := hs'.1 _ (Φ.map_source hpΦ)
    rw [hΦp] at h
    exact h.differentiableAt (by simp)
  have hsrc : ∀ᶠ x in 𝓝 p.1, (x, p.2) ∈ Φ.source :=
    (Continuous.prodMk_left p.2).continuousAt.eventually (Φ.open_source.eventually_mem hpΦ)
  have hinv : ψ ∘ φ =ᶠ[𝓝 p.1] id := hsrc.mono fun x hx ↦ by
    have e : Φ (x, p.2) = (φ x, p.2) := Prod.ext rfl (hsnd _ hx)
    show (Φ.symm (φ x, p.2)).1 = x
    rw [← e, Φ.left_inv hx]
  have hinj : Function.Injective (fderiv ℝ φ p.1) := by
    refine Function.LeftInverse.injective (g := fderiv ℝ ψ (φ p.1)) fun v ↦ ?_
    rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp _ hψd hφd, hinv.fderiv_eq]
    simp
  have hfd : HasFDerivAt φ (fderiv ℝ φ p.1) p.1 := hφd.hasFDerivAt
  have hcone : tangentSpace M p ≤ L.comap (fderiv ℝ φ p.1).toLinearMap := by
    refine Submodule.span_le.2 fun v hv ↦ ?_
    have hv' : v ∈ tangentConeAt ℝ (fibre M p.2 ∩ {x | (x, p.2) ∈ Φ.source}) p.1 := by
      rwa [tangentConeAt_inter_nhds hsrc]
    have himg : φ '' (fibre M p.2 ∩ {x | (x, p.2) ∈ Φ.source}) ⊆ L := by
      rintro _ ⟨x, ⟨hx, hxs⟩, rfl⟩
      exact (hmem _ hxs).1 hx
    have h := tangentConeAt_mono himg (hfd.hasFDerivWithinAt.mapsTo_tangent_cone hv')
    obtain ⟨ι, F, hF, c, e, -, hmem', hlim⟩ := exists_fun_of_mem_tangentConeAt h
    have := hF
    refine L.closed_of_finiteDimensional.mem_of_tendsto hlim (hmem'.mono fun i hi ↦ L.smul_mem _ ?_)
    simpa [φ] using L.sub_mem hi ((hmem p hpΦ).1 hp)
  have hker : LinearMap.ker (fderiv ℝ φ p.1).toLinearMap = ⊥ := LinearMap.ker_eq_bot.2 hinj
  calc Module.finrank ℝ (tangentSpace M p)
      ≤ Module.finrank ℝ (L.comap (fderiv ℝ φ p.1).toLinearMap) := Submodule.finrank_mono hcone
    _ = Module.finrank ℝ ((L.comap (fderiv ℝ φ p.1).toLinearMap).map
          (fderiv ℝ φ p.1).toLinearMap) :=
        (Submodule.equivMapOfInjective _ hinj _).finrank_eq
    _ ≤ Module.finrank ℝ L := Submodule.finrank_mono (Submodule.map_comap_le _ _)
    _ = n := hL

/-- A space that surjects onto the coordinates `i, …, d - 1` has dimension at least `d - i`. -/
theorem le_finrank_of_surjects {V : Submodule ℝ (Fin d → ℝ)} {i : Fin d}
    (h : ∀ w : Fin d → ℝ, ∃ v ∈ V, ∀ j, i ≤ j → v j = w j) : d - i ≤ Module.finrank ℝ V := by
  let π : V →ₗ[ℝ] (Fin (d - i) → ℝ) :=
    { toFun := fun v j ↦ (v : Fin d → ℝ) ⟨i + j, by omega⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hπ : Function.Surjective π := fun w ↦ by
    obtain ⟨v, hv, hvw⟩ := h fun j ↦
      if hj : (i : ℕ) ≤ j then w ⟨j - i, by omega⟩ else 0
    refine ⟨⟨v, hv⟩, funext fun j ↦ ?_⟩
    have := hvw ⟨i + j, by omega⟩ (Fin.le_def.2 (Nat.le_add_right _ _))
    simpa [π] using this
  simpa using LinearMap.finrank_le_finrank_of_surjective hπ

/-- An `n`-dimensional family of tangles avoids the cuts in the first `d - n` directions. -/
theorem IsTangleFamily.notMem_interval {I : IntervalGrid lev l} {M : Set (Point d l)}
    (hM : IsTangleFamily 0 n I M) {p : Point d l} (hp : p ∈ M) {i : Fin d} (hi : i + n < d)
    (j : Fin (lev i + 1)) : p.1 i ∉ Icc ((I i).lo j p.2) ((I i).hi j p.2) := fun h ↦ by
  have := le_finrank_of_surjects (hM.transverse p hp i j h)
  have := finrank_tangentSpace_le hM.isSubmanifold hp
  omega

/-- With a level `0` in one of the first `d - n` directions there is only the empty tangle. -/
theorem IsTangleFamily.eq_empty {I : IntervalGrid lev l} {M : Set (Point d l)}
    (hM : IsTangleFamily 0 n I M) {i : Fin d} (hi : i + n < d) (hlev : lev i = 0) : M = ∅ :=
  eq_empty_iff_forall_notMem.2 fun p hp ↦ by
    refine hM.notMem_interval hp hi 0 ?_
    have h := hM.subset_box hp i
    rw [show Fin.last (lev i) = 0 from Fin.ext (by simp [hlev])] at h
    exact Ioo_subset_Icc_self h

/-- The projection of a family of `n`-dimensional tangles in `ℝ^(k + n)` to the last `n`
coordinates is proper over the box: over a compact set of times it is compact, as it stays away
from the sides of the box in the first `k` directions. -/
theorem IsTangleFamily.isCompact_inter_times {k : ℕ} {lev : Fin (k + n) → ℕ}
    {I : IntervalGrid lev l} {M : Set (Point (k + n) l)} (hM : IsTangleFamily 0 n I M)
    {K : Set ((Fin n → ℝ) × TopologicalSimplex l)} (hK : IsCompact K)
    (hKbox : ∀ q ∈ K, ∀ i : Fin n, q.1 i ∈ Ioo ((I (Fin.natAdd k i)).lo 0 q.2)
      ((I (Fin.natAdd k i)).hi (Fin.last _) q.2)) :
    IsCompact (M ∩ (fun p ↦ ((fun i ↦ p.1 (Fin.natAdd k i), p.2) :
      (Fin n → ℝ) × TopologicalSimplex l)) ⁻¹' K) := by
  let π : Point (k + n) l → (Fin n → ℝ) × TopologicalSimplex l :=
    fun p ↦ (fun i ↦ p.1 (Fin.natAdd k i), p.2)
  have hπ : Continuous π := by unfold π; fun_prop
  let A : Set (Point (k + n) l) := π ⁻¹' K ∩ ⋂ i : Fin k,
    {p | p.1 (Fin.castAdd n i) ∈ Icc ((I (Fin.castAdd n i)).hi 0 p.2)
      ((I (Fin.castAdd n i)).lo (Fin.last _) p.2)}
  have hMA : M ∩ π ⁻¹' K ⊆ A := fun p hp ↦ by
    refine ⟨hp.2, mem_iInter.2 fun i ↦ ⟨le_of_not_gt fun h ↦ ?_, le_of_not_gt fun h ↦ ?_⟩⟩
    · exact hM.notMem_interval hp.1 (i := Fin.castAdd n i)
        (by simp only [Fin.val_castAdd]; omega) 0 ⟨(hM.subset_box hp.1 _).1.le, h.le⟩
    · exact hM.notMem_interval hp.1 (i := Fin.castAdd n i)
        (by simp only [Fin.val_castAdd]; omega) (Fin.last _) ⟨h.le, (hM.subset_box hp.1 _).2.le⟩
  have hc : Continuous fun p : Point (k + n) l ↦ p.2 := continuous_snd
  have hclosed : IsClosed A := by
    refine (hK.isClosed.preimage hπ).inter (isClosed_iInter fun i ↦ ?_)
    exact (isClosed_le (((I _).continuous_hi 0).comp hc)
      ((continuous_apply _).comp continuous_fst)).inter
      (isClosed_le ((continuous_apply _).comp continuous_fst)
        (((I _).continuous_lo _).comp hc))
  have hA : IsCompact A := by
    have hr : ∀ i : Fin k, ∃ r : ℝ, ∀ s : TopologicalSimplex l,
        |(I (Fin.castAdd n i)).hi 0 s| ≤ r ∧ |(I (Fin.castAdd n i)).lo (Fin.last _) s| ≤ r :=
      fun i ↦ by
        obtain ⟨r₁, h₁⟩ := isCompact_univ.exists_bound_of_continuousOn
          ((I (Fin.castAdd n i)).continuous_hi 0).continuousOn
        obtain ⟨r₂, h₂⟩ := isCompact_univ.exists_bound_of_continuousOn
          ((I (Fin.castAdd n i)).continuous_lo (Fin.last _)).continuousOn
        exact ⟨max r₁ r₂, fun s ↦ ⟨(h₁ s trivial).trans (le_max_left _ _),
          (h₂ s trivial).trans (le_max_right _ _)⟩⟩
    choose r hr using hr
    have hj : Continuous fun q : (Fin k → ℝ) × ((Fin n → ℝ) × TopologicalSimplex l) ↦
        ((Fin.addCases q.1 q.2.1, q.2.2) : Point (k + n) l) :=
      (continuous_pi (Fin.addCases (fun i ↦ by simp only [Fin.addCases_left]; fun_prop)
        (fun i ↦ by simp only [Fin.addCases_right]; fun_prop))).prodMk
        (continuous_snd.comp continuous_snd)
    refine (((isCompact_univ_pi fun i : Fin k ↦ isCompact_Icc (a := -r i) (b := r i)).prod hK
      ).image hj).of_isClosed_subset hclosed fun p hp ↦ ?_
    refine ⟨(fun i ↦ p.1 (Fin.castAdd n i), π p), ⟨fun i _ ↦ ?_, hp.1⟩, ?_⟩
    · have h1 := abs_le.1 (hr i p.2).1
      have h2 := abs_le.1 (hr i p.2).2
      exact ⟨h1.1.trans (mem_iInter.1 hp.2 i).1, (mem_iInter.1 hp.2 i).2.trans h2.2⟩
    · exact Prod.ext (funext fun i ↦ Fin.addCases (fun i ↦ by simp) (fun i ↦ by simp [π]) i) rfl
  refine hA.of_isClosed_subset (isClosed_of_closure_subset fun p hp ↦ ?_) hMA
  have hpA := closure_minimal hMA hclosed hp
  refine ⟨hM.isClosed p (closure_mono inter_subset_left hp) fun i ↦ ?_, hpA.1⟩
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
  · exact ⟨((I _).lo_lt_hi _ _).trans_le (mem_iInter.1 hpA.2 i).1,
      (mem_iInter.1 hpA.2 i).2.trans_lt ((I _).lo_lt_hi _ _)⟩
  · exact hKbox _ hpA.1 i

end Canon.HigherTangle
