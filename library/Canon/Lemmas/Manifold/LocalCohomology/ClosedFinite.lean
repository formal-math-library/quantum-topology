/-
Finite dimension and dual families for de Rham cohomology of closed manifolds.
-/
import Canon.Lemmas.Manifold.LocalCohomology.ClosedDuality

/-!
# De Rham cohomology of closed manifolds

The closed forms on a compact manifold without boundary modulo exact ones form finite-dimensional
spaces.  If the manifold is oriented, there are finitely many closed forms `φ k` and `ψ k` of
complementary degrees such that every closed form `φ` is the sum of the `(∫ ψ k ∧ φ) φ k` up to an
exact form.

## Main results

* `Manifold.LocalCohomology.isFinitelyDetermined_of_isCompact`
* `Manifold.LocalCohomology.exists_dual_family`
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.LocalCohomology

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

open Classical in
/-- **Every compact subset of a closed manifold is finitely determined.** -/
theorem isFinitelyDetermined_of_isCompact {K : Set M} (hK : IsCompact K) :
    IsFinitelyDetermined (unrestricted (I := 𝓡 n) (M := M)) K := by
  refine compact_induction (n := n) (isFinitelyDetermined_empty (P := unrestricted (I := 𝓡 n) (M := M)))
    (fun _ _ h₁ h₂ a b c =>
      IsFinitelyDetermined.union isStableUnderExtDeriv_unrestricted h₁ h₂ a b c)
    (fun _ h => isFinitelyDetermined_of_forall_exists_between h) (fun c l r hsub => ?_) hK
  rcases (closedBox l r).eq_empty_or_nonempty with he | ⟨z₀, hz₀⟩
  · rw [he, image_empty]
    exact isFinitelyDetermined_empty
  intro q U hU hCU
  obtain ⟨G, V, hG, hV, hCV, hVU, hGU, hG0, hG1⟩ := exists_contraction (I := 𝓡 n)
    (isCompact_closedBox l r) (convex_closedBox l r) hz₀ hsub hU hCU
  refine ⟨V, hV, hCV, hVU, ?_⟩
  set x₀ := (extChartAt (𝓡 n) c).symm z₀
  have hpull : ∀ {m : ℕ} (η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin m]→L[ℝ] ℝ), ∀ x ∈ V,
      pullback (𝓡 n) (𝓡 n) (fun y => G (y, 0)) η x = η x := fun η x hx =>
    pullback_apply_of_eventuallyEq_id
      (eventually_of_mem (hV.mem_nhds hx) fun y hy => hG0 y hy) η
  cases q with
  | succ m =>
    refine hasFiniteImage_of_le_sup ⊥ (le_trans (fun η hη => ?_) le_sup_right)
    have hex := pullback_sub_mem_exactForms hη hG hGU
    simp only [hG1] at hex
    rw [pullback_const_eq_zero, sub_zero] at hex
    obtain ⟨α, hα, hαd⟩ := mem_coboundariesOn_of_mem_exactForms hex V
    exact ⟨α, hα, fun x hx => (hαd x hx).trans (hpull η x hx)⟩
  | zero =>
    set one : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin 0]→L[ℝ] ℝ :=
      fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 n) x) (Fin 0) 1
    refine hasFiniteImage_of_le_sup (Submodule.span ℝ {one}) fun η hη => ?_
    have hex := pullback_sub_mem_exactForms hη hG hGU
    simp only [hG1] at hex
    refine Submodule.mem_sup.2 ⟨η x₀ ![] • one,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      η - η x₀ ![] • one, fun x hx => ?_, by abel⟩
    refine ContinuousAlternatingMap.ext fun v => ?_
    have h1 := congrFun (sub_eq_zero.1 ((Submodule.mem_bot ℝ).1 hex)) x
    rw [hpull η x hx] at h1
    show η x v - η x₀ ![] • (one x v) = 0
    rw [h1, pullback_apply]
    simp [one, x₀]
    exact sub_eq_zero.2 (congrArg (η x₀) (Subsingleton.elim _ _))

variable (o : Orientation (𝓡 n) M)

/-- **Dual families.**  Finitely many closed forms of degree `j` and of degree `q = n - j` such
that every closed form of degree `j` is, up to an exact one, the combination of the first with
the pairings with the second as coefficients. -/
theorem exists_dual_family {j q : ℕ} (h : q + j = n) :
    ∃ (m : ℕ) (φ : Fin m → (x : M) → TangentSpace (𝓡 n) x [⋀^Fin j]→L[ℝ] ℝ)
      (ψ : Fin m → (x : M) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ),
      (∀ k, φ k ∈ cocyclesOn unrestricted univ j) ∧ (∀ k, ψ k ∈ cocyclesOn unrestricted univ q) ∧
      ∀ α ∈ cocyclesOn (unrestricted (I := 𝓡 n) (M := M)) univ j,
        α - ∑ k, pairing o (ψ k) α • φ k ∈ coboundariesOn unrestricted univ j := by
  set Z := cocyclesOn (unrestricted (I := 𝓡 n) (M := M)) univ j
  set B := coboundariesOn (unrestricted (I := 𝓡 n) (M := M)) univ j
  have : FiniteDimensional ℝ (Z ⧸ B.comap Z.subtype) :=
    finiteDimensional_cohomology (isFinitelyDetermined_of_isCompact isCompact_univ) j
  set b := finBasis ℝ (Z ⧸ B.comap Z.subtype)
  choose φ hφ using fun k => Submodule.Quotient.mk_surjective (B.comap Z.subtype) (b k)
  have hψ : ∀ k, ∃ ψ ∈ cocyclesOn (unrestricted (I := 𝓡 n) (M := M)) univ q, ∀ α : Z,
      pairing o ψ α.1 = b.coord k (Submodule.Quotient.mk α) := fun k => by
    obtain ⟨lam, hlam⟩ := LinearMap.exists_extend (b.coord k ∘ₗ Submodule.mkQ (B.comap Z.subtype))
    obtain ⟨ψ, hψ, hv⟩ := exists_pairing_eq
      (isDualityDetermined_of_isCompact (o := o) isCompact_univ)
      (h.trans finrank_euclideanSpace_fin.symm) lam fun θ hθ => by
      have hθ' : θ ∈ B ∧ θ ∈ Z := by
        cases j with
        | zero => rw [show θ = 0 from hθ]; exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
        | succ l =>
          obtain ⟨β, hβ, hβd⟩ := hθ
          refine ⟨⟨β, hβ.1, fun x _ => hβd x⟩, ?_⟩
          rw [show θ = Manifold.extDeriv (𝓡 n) β from (funext hβd).symm]
          exact (extDeriv_mem_compactCocyclesIn isStableUnderExtDeriv_unrestricted hβ).2
      refine (LinearMap.congr_fun hlam ⟨θ, hθ'.2⟩).trans ?_
      exact (congrArg (b.coord k) ((Submodule.Quotient.mk_eq_zero _).2 hθ'.1)).trans
        (map_zero (b.coord k))
    exact ⟨ψ, hψ, fun α => (hv α.1 α.2).trans (LinearMap.congr_fun hlam α)⟩
  choose ψ hψZ hψv using hψ
  refine ⟨finrank ℝ (Z ⧸ B.comap Z.subtype), fun k => (φ k).1, ψ, fun k => (φ k).2, hψZ,
    fun α hα => ?_⟩
  have hsum : Submodule.Quotient.mk (p := B.comap Z.subtype)
      ((⟨α, hα⟩ : Z) - ∑ k, pairing o (ψ k) α • φ k) = 0 := by
    rw [← Submodule.mkQ_apply, map_sub, map_sum]
    simp only [map_smul, Submodule.mkQ_apply, hφ, hψv _ ⟨α, hα⟩, Basis.coord_apply]
    exact sub_eq_zero.2 (b.sum_repr _).symm
  have hm := (Submodule.Quotient.mk_eq_zero _).1 hsum
  simpa using hm

end Manifold.LocalCohomology
