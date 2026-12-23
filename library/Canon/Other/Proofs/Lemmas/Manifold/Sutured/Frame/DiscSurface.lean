import Canon.Other.Proofs.Lemmas.Manifold.ConstrainedBand
import Canon.Other.Proofs.Lemmas.Manifold.CorneredLevel
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Discs

/-!
# The ones of a unit map outside cores

Where a map of unit modulus outside disjoint cores is transversal to the cores, its ones there
above the zeros of a further function transversal to it form a surface with boundary.

## Main results

* `Canon.Sutured.isTopologicalManifoldWithBoundary_ones_inter`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [T2Space N]
  [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] {P : Piece N}

/-- The ones of a unit map above the zeros of a function transversal to it and to the cores, the
function not being negative only in the piece, form a surface. -/
theorem isTopologicalManifoldWithBoundary_ones_inter {n : ℕ} {k : Fin n → N → ℝ}
    (hk : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (k i))
    (hdisj : Pairwise fun i j => Disjoint {x | 0 ≤ k i x} {x | 0 ≤ k j x}) {ψ : N → ℂ}
    (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ) (hn : ∀ x ∈ offCores P k, ‖ψ x‖ = 1)
    (hreg : ∀ x ∈ discSet P k ψ, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (ψ y).im) x ≠ 0)
    (hcor : ∀ i, ∀ x ∈ discSet P k ψ, k i x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (k i y, (ψ y).im)) x))
    {f : N → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hside : ∀ y, 0 ≤ f y → 0 ≤ P.height y)
    (htr : ∀ x ∈ discSet P k ψ, f x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, (ψ y).im)) x))
    (htr' : ∀ i, ∀ x ∈ discSet P k ψ, f x = 0 → k i x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (f y, k i y, (ψ y).im)) x)) :
    IsTopologicalManifoldWithBoundary 2 (discSet P k ψ ∩ {y | 0 ≤ f y} : Set N) ∧
      manifoldBoundary 2 (discSet P k ψ ∩ {y | 0 ≤ f y} : Set N) =
        {x : (discSet P k ψ ∩ {y | 0 ≤ f y} : Set N) |
          f x = 0 ∨ ∃ i, k i x = 0} := by
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have ht : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (ψ y).im :=
    Complex.imCLM.contMDiff.comp hψ
  have hmd : ∀ {g : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g → ∀ x,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x := fun hg x => (hg x).mdifferentiableAt (by simp)
  let σ : Option (Fin n) → N → ℝ := fun j => j.elim f fun i y => -k i y
  have hσ : ∀ j, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (σ j) := by
    rintro (_ | i)
    exacts [hf, (hk i).neg]
  refine (isTopologicalManifoldWithBoundary_corneredLevel ht hσ ?_ ?_).imp id fun h => h.trans ?_
  · rintro x ⟨hxD, hxf⟩
    have hre : ∀ᶠ y in 𝓝 x, 0 < (ψ y).re := by
      refine (Complex.continuous_re.comp hψ.continuous).continuousAt.eventually_const_lt ?_
      simp [show ψ x = 1 from hxD.2]
    have hin : ∀ j, ∀ᶠ y in 𝓝 x, σ j x ≠ 0 → 0 < σ j y := fun j => by
      by_cases h : σ j x = 0
      · exact Eventually.of_forall fun _ h' => absurd h h'
      · have hnn : 0 ≤ σ j x := by
          cases j with
          | none => exact hxf
          | some i => exact neg_nonneg.2 (hxD.1.2 i)
        exact ((hσ j).continuous.continuousAt.eventually_const_lt
          (lt_of_le_of_ne hnn (Ne.symm h))).mono fun _ hy _ => hy
    filter_upwards [hre, eventually_all.2 hin] with y hy hy'
    constructor
    · rintro ⟨hD, hyf⟩
      refine ⟨(congrArg Complex.im hD.2).trans Complex.one_im, ?_⟩
      rintro (_ | i) -
      exacts [hyf, neg_nonneg.2 (hD.1.2 i)]
    · rintro ⟨him, hact⟩
      have hall : ∀ j, 0 ≤ σ j y := fun j =>
        (em (σ j x = 0)).elim (hact j) fun h => (hy' j h).le
      have hoff : y ∈ offCores P k :=
        ⟨hside y (hall none), fun i => neg_nonneg.1 (hall (some i))⟩
      have hn := hn y hoff
      have h1 : (ψ y).re * (ψ y).re + (ψ y).im * (ψ y).im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn, one_pow]
      refine ⟨⟨hoff, Complex.ext ?_ (by simpa using him)⟩, hall none⟩
      rw [Complex.one_re]
      nlinarith
  · rintro x ⟨hxD, -⟩ c v
    have hneg : ∀ i w, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (k i) x w = (-v (some i) : ℝ) →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (σ (some i)) x w = (v (some i) : ℝ) := fun i w hw => by
      show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (-k i) x w = _
      rw [mfderiv_neg]
      show -(mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (k i) x w) = _
      rw [hw]
      exact neg_neg (v (some i))
    by_cases hcore : ∃ i, k i x = 0
    · obtain ⟨i, hi⟩ := hcore
      have huniq : ∀ j, k j x = 0 → j = i := fun j hj =>
        by_contra fun h => (hdisj h).le_bot ⟨hj.ge, hi.ge⟩
      by_cases hf0 : f x = 0
      · obtain ⟨w, hwf, hwk, hwt⟩ := exists_mfderiv_triple (hmd hf x) (hmd (hk i) x) (hmd ht x)
          (htr' i x hxD hf0 hi) (v none) (-v (some i)) c
        refine ⟨w, hwt, ?_⟩
        rintro (_ | j) hj
        · exact hwf
        · obtain rfl := huniq j (neg_eq_zero.1 hj)
          exact hneg j w hwk
      · obtain ⟨w, hwk, hwt⟩ := exists_mfderiv_pair (hmd (hk i) x) (hmd ht x)
          (hcor i x hxD hi) (-v (some i)) c
        refine ⟨w, hwt, ?_⟩
        rintro (_ | j) hj
        · exact absurd hj hf0
        · obtain rfl := huniq j (neg_eq_zero.1 hj)
          exact hneg j w hwk
    · by_cases hf0 : f x = 0
      · obtain ⟨w, hwf, hwt⟩ := exists_mfderiv_pair (hmd hf x) (hmd ht x) (htr x hxD hf0)
          (v none) c
        refine ⟨w, hwt, ?_⟩
        rintro (_ | j) hj
        exacts [hwf, absurd ⟨j, neg_eq_zero.1 hj⟩ hcore]
      · obtain ⟨w, hwt⟩ := exists_mfderiv_single (hreg x hxD) c
        refine ⟨w, hwt, ?_⟩
        rintro (_ | j) hj
        exacts [absurd hj hf0, absurd ⟨j, neg_eq_zero.1 hj⟩ hcore]
  · ext x
    simp [σ, Option.exists]

end Canon.Sutured

end
