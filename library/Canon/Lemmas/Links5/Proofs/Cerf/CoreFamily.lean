/-
Families of maps with embedded cores in a level make tubes isotopic.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Level
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.IsotopicTubes

/-!
# Isotopies of tubes from families of germs

What matters of a tube is its germ at the core: a smooth family of maps into a regular level of a
four-manifold which embed the cores and have injective differentials along them makes the tubes at
its ends isotopic.

## Main results

* `Links5.Cerf.areIsotopicTubes_of_family`.
-/

open Set Filter Function Metric Manifold HandleCalculus.Cerf
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Links5.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {h : M → ℝ} {m : ℕ}

/-- A smooth family of maps into a regular level which embed the cores and have injective
differentials along them makes the tubes at its ends isotopic. -/
theorem areIsotopicTubes_of_family (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0) {K : ℝ → Fin m → ℝ × ℂ → M}
    (hK : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 4) ∞
      fun q : ℝ × ℝ × ℂ => K q.1 i q.2)
    (hper : ∀ u i t w, K u i (t + 2 * π, w) = K u i (t, w)) (hlev : ∀ u i p, h (K u i p) = 0)
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s,
      Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (K u i) (s, 0)))
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t, K u i (s, 0) = K u j (t, 0) →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * π))
    (h0 : IsTubeSystem {x | h x = 0} (K 0)) (h1 : IsTubeSystem {x | h x = 0} (K 1)) :
    AreIsotopicTubes {x | h x = 0} (K 0) (K 1) := by
  have hZ := isRegularZeroSet_levelFun (c := 0) hh hreg
  let _ := hZ.chartedSpace
  have := hZ.isManifold
  let τ : Fin 0 → ℝ × ℂ → zeroSet (levelFun h 0) := fun a _ => a.elim0
  have hτ : IsTubes τ := ⟨fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
  set L : ℝ → Fin m → ℝ × ℂ → zeroSet (levelFun h 0) := fun u i p =>
    ⟨K u i p, mem_zeroSet_levelFun.2 (hlev u i p)⟩
  have hL : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : ℝ × ℝ × ℂ => L q.1 i q.2 := fun i => contMDiff_levelFamily hZ (T := L) (hK i)
  have hLu : ∀ u i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (L u i) := fun u i =>
    (hL i).comp (contMDiff_const.prodMk contMDiff_id)
  have hcores : ∀ u ∈ Icc (0 : ℝ) 1, IsCores (L u) := fun u hu =>
    ⟨hLu u, fun i t w => Subtype.ext (hper u i t w), fun i s => by
      have hi := hd u hu i s
      rw [show K u i = Subtype.val ∘ L u i from rfl,
        mfderiv_comp (s, 0) ((hZ.contMDiff_val _).mdifferentiableAt (by simp))
          ((hLu u i).mdifferentiable (by simp) _)] at hi
      let D : ℝ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (L u i) (s, 0)).toLinearMap
      have hD : Injective D := Injective.of_comp hi
      exact ⟨hD, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D)
        (by simp [Module.finrank_prod, Complex.finrank_real_complex])).1 hD⟩,
      fun i j s t e => hinj u hu i j s t (congrArg Subtype.val e)⟩
  have hT : ∀ u, IsTubeSystem {x | h x = 0} (K u) → IsTubes (L u) := fun u hu =>
    ((isTubes_iff_isTubeSystem hZ (τ := τ) (T := L u)).2 { hu with
      mem := fun i p => ⟨hu.mem i p, fun h => by
        obtain ⟨a, -⟩ := mem_iUnion.1 h
        exact a.elim0⟩ }).1
  have key := (isGermJoined_of_family hτ hL (fun u i t w => Subtype.ext (hper u i t w)) hcores
    fun _ _ _ a => a.elim0).isJoinedOff (hT 0 h0) (hT 1 h1) (fun _ a => a.elim0) fun _ a => a.elim0
  -- without circles, being joined is being isotopic
  have hstep : ∀ T T', IsJoinedOff τ T T' →
      (IsTubes T ↔ IsTubes T') ∧ (IsTubes T → AreIsotopicTubes {x | h x = 0}
        (fun i p => (T i p : M)) fun i p => (T' i p : M)) := fun T T' H => by
    have hval : ∀ {T : Fin m → ℝ × ℂ → zeroSet (levelFun h 0)}, IsTubes T →
        IsTubeSystem {x | h x = 0} fun i p => (T i p : M) := fun {T} hT =>
      ((isTubes_iff_isTubeSystem hZ (τ := τ)).1 ⟨hT, fun _ a => a.elim0⟩).mono sdiff_subset
    induction H with
    | rel T T' H =>
      obtain ⟨hT, hT', -, -, ⟨H, hs, hH, -, rfl, rfl⟩ | ⟨i, a, -⟩⟩ := H
      · exact ⟨iff_of_true hT hT', fun _ => ⟨fun u i p => (H u i p : M),
          fun i => hZ.contMDiff_val.comp (hs i), fun u => hval (hH u), rfl, rfl⟩⟩
      · exact a.elim0
    | refl T => exact ⟨.rfl, fun hT => .refl (hval hT)⟩
    | symm T T' _ ih => exact ⟨ih.1.symm, fun hT => (ih.2 (ih.1.2 hT)).symm⟩
    | trans T T' T'' _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun hT => (ih.2 hT).trans (ih'.2 (ih.1.1 hT))⟩
  exact (hstep _ _ key).2 (hT 0 h0)

end Links5.Cerf
