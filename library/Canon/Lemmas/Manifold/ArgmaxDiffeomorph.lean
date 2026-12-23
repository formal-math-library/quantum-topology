/-
A diffeomorphism between the strata of the largest functions of two families.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.Manifold.ArgmaxIsotopy
import Canon.Lemmas.Manifold.Orientation.Family

/-!
# Two families of functions with the same strata

Let the differentials of the largest functions be affinely independent at every point, for two
finite families of smooth functions and all the families between them.  Then a diffeomorphism that
is isotopic to the identity carries the strata of the largest functions of the first family to those
of the second one.  It fixes the points near which both families are the same.

## Main results

* `Manifold.exists_diffeomorph_keeping_argmax`
* `BordismB.exists_diffeomorph_keeping_argmax`: on a bordism, with fixed collars.
-/

open Set Filter Topology
open scoped Manifold ContDiff

variable {ι : Type*} [Fintype ι]

/-- **Two families of functions have the same strata of largest functions** when the largest
functions have independent differentials for all the families between them. -/
theorem Manifold.exists_diffeomorph_keeping_argmax {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] {l l' : M → ι → ℝ}
    (h : ContMDiff I 𝓘(ℝ, ι → ℝ) ∞ l) (h' : ContMDiff I 𝓘(ℝ, ι → ℝ) ∞ l') {K : Set M}
    (hK : IsCompact K) (hKI : K ⊆ I.interior M) (hl : ∀ x ∉ K, l' x = l x)
    (hind : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, AffineIndependent ℝ (P := E →L[ℝ] ℝ)
      fun i : {i // ∀ j, ((1 - t) • l + t • l') x j ≤ ((1 - t) • l + t • l') x i} =>
        mfderiv I 𝓘(ℝ, ℝ) (fun y => ((1 - t) • l + t • l') y i) x) :
    ∃ ψ : M ≃ₘ^∞⟮I, I⟯ M, (∀ o : Manifold.Orientation I M, o.Preserves o ψ) ∧
      (∀ x ∉ K, ψ x = x) ∧
      (∀ x i, (∀ j, l' (ψ x) j ≤ l' (ψ x) i) ↔ ∀ j, l x j ≤ l x i) ∧
      ∀ x i j, (∀ k, l x k ≤ l x i) → (∀ k, l x k ≤ l x j) →
        ∀ᶠ y in 𝓝 x, l' (ψ y) i - l' (ψ y) j = l y i - l y j := by
  let f : ι → ℝ × M → ℝ := fun i p => (1 - p.1) * l p.2 i + p.1 * l' p.2 i
  have hlv : ∀ {l : M → ι → ℝ}, ContMDiff I 𝓘(ℝ, ι → ℝ) ∞ l → ∀ i,
      ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × M => l p.2 i := fun h i =>
    (contMDiff_pi_space.1 h i).comp contMDiff_snd
  have hf : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (f i) := fun i =>
    ((contMDiff_const.sub contMDiff_fst).mul (hlv h i)).add (contMDiff_fst.mul (hlv h' i))
  obtain ⟨ψ, hψ, hψ0, hψK, hψs, hψd⟩ := Manifold.exists_diffeomorph_family_keeping_argmax hf hK hKI
    (fun i t x hx => by simp only [f, hl x hx]; ring) hind
  have h0 : ∀ x i, f i (0, x) = l x i := fun x i => by simp [f]
  have h1 : ∀ x i, f i (1, x) = l' x i := fun x i => by simp [f]
  refine ⟨ψ 1, fun o => o.preserves_of_family (F := fun t => ψ t) hψ
    (fun t x => ((ψ t).mfderivToContinuousLinearEquiv (by simp) x).bijective) ?_ 1, hψK 1,
    fun x i => ?_, fun x i j hi hj => ?_⟩
  · rw [show ⇑(ψ 0) = id from funext hψ0]
    exact Manifold.Orientation.Preserves.id o
  · simpa only [h0, h1] using hψs 1 ⟨zero_le_one, le_rfl⟩ x i
  · have := hψd x i j (by simpa only [h0] using hi) (by simpa only [h0] using hj)
    simpa only [h0, h1] using this.mono fun y hy => hy 1 ⟨zero_le_one, le_rfl⟩

/-- On a bordism the diffeomorphism fixes the collars up to the height to which both families are
the same on them. -/
theorem BordismB.exists_diffeomorph_keeping_argmax {m : ℕ}
    {X Y : BordismB.ClosedOrientedManifold m} {W : BordismB X Y} {l l' : W.carrier → ι → ℝ}
    (h : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ι → ℝ) ∞ l) (h' : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ι → ℝ) ∞ l')
    {δ : ℝ} (hδ : 0 < δ) (hin : ∀ p, p.1.1 0 < δ → l' (W.inCollar p) = l (W.inCollar p))
    (hout : ∀ p, p.1.1 0 < δ → l' (W.outCollar p) = l (W.outCollar p))
    (hind : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      AffineIndependent ℝ (P := EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)
        fun i : {i // ∀ j, ((1 - t) • l + t • l') x j ≤ ((1 - t) • l + t • l') x i} =>
          mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) (fun y => ((1 - t) • l + t • l') y i) x) :
    ∃ ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W.carrier,
      W.orientation.Preserves W.orientation ψ ∧
      (∀ p, p.1.1 0 < δ → ψ (W.inCollar p) = W.inCollar p) ∧
      (∀ p, p.1.1 0 < δ → ψ (W.outCollar p) = W.outCollar p) ∧
      (∀ x i, (∀ j, l' (ψ x) j ≤ l' (ψ x) i) ↔ ∀ j, l x j ≤ l x i) ∧
      ∀ x i j, (∀ k, l x k ≤ l x i) → (∀ k, l x k ≤ l x j) →
        ∀ᶠ y in 𝓝 x, l' (ψ y) i - l' (ψ y) j = l y i - l y j := by
  let A : Set W.carrier := W.inCollar '' {p | p.1.1 0 < δ} ∪ W.outCollar '' {p | p.1.1 0 < δ}
  have hlt (N : BordismB.ClosedOrientedManifold m) :
      IsOpen {p : EuclideanHalfSpace 1 × N.carrier | p.1.1 0 < δ} :=
    isOpen_lt (by fun_prop) continuous_const
  have hA : IsOpen A := (W.isLocalDiffeomorph_inCollar.isOpenMap _ (hlt X)).union
    (W.isLocalDiffeomorph_outCollar.isOpenMap _ (hlt Y))
  have hint : Aᶜ ⊆ (𝓡∂ (m + 1)).interior W.carrier := by
    rw [← ModelWithCorners.compl_boundary, W.boundary_eq]
    refine compl_subset_compl.2 (union_subset_union (image_mono ?_) (image_mono ?_)) <;>
      exact fun p hp => (show p.1.1 0 = 0 from hp).trans_lt hδ
  obtain ⟨ψ, hψo, hψA, hψs, hψd⟩ := Manifold.exists_diffeomorph_keeping_argmax h h'
    hA.isClosed_compl.isCompact hint (fun x hx => by
      rcases not_not.1 hx with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      exacts [hin p hp, hout p hp]) fun t ht x _ => hind t ht x
  exact ⟨ψ, hψo _, fun p hp => hψA _ fun h => h (Or.inl ⟨p, hp, rfl⟩),
    fun p hp => hψA _ fun h => h (Or.inr ⟨p, hp, rfl⟩), hψs, hψd⟩
