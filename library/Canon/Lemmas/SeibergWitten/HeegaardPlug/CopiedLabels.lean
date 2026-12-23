/-
Monopoles near a generator for isometric copies of a field.
-/
import Canon.Lemmas.MonopoleFloer.Copies.Nondegenerate
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CopyWay
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GeneratorPath

/-!
# Monopoles near a generator for isometric copies

An isotopy carries an exact field to isometric copies of it. If the monopoles near a generator of a
plug are nondegenerate for this field, then they are so for all copies.

## Main results

* `SeibergWitten.HeegaardPlug.IsCopyWay.isCopied`: the copies in the way of a line about a handle.
* `SeibergWitten.HeegaardPlug.exists_forall_isNondegenerate_of_isCopied`
-/

open Filter HeegaardFloer Manifold MonopoleFloer Set SymmetricProductSpace Topology
open FurtherProofs.MonopoleKnot (DataPath IsStationary)
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] {S : Type*} [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}

/-- Data for isometric copies of an exact field, in the opposite frames. -/
theorem isCopied_of_isCopy {Φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hΦ : IsCompactlySupportedIsotopy (𝓡 3) Φ)
    {G : ℝ → ExactField o} (hG : ∀ s, (G 0).IsCopy (G s) (Φ s)) {P : DataPath M}
    (hP : ∀ s, P.frame s = fun k x => -(G s).frame k x) {r : ℝ}
    (hP' : ∀ s, P.form s = r • (G s).field) : P.IsCopied Φ := by
  have h1 (s : ℝ) (v : Fin 3 → ℝ) (x : M) :
      ∑ k, v k • P.frame s k x = (G s).vector (-v) x := by
    simp [hP, ExactField.vector]
  refine ⟨hΦ.1, hΦ.2.1, fun s x v w h => ?_, fun s x => ?_⟩
  · rw [h1, h1] at h
    simpa using (hG s).dotProduct_eq x _ _ h
  · have h2 (s : ℝ) (x : M) : (G s).vector (-(r • (G s).field x)) x =
        (-r) • (G s).vector ((G s).field x) x := by
      simp [ExactField.vector, Finset.smul_sum, smul_smul]
    rw [h1, h1, hP', hP']
    refine (congrArg _ (h2 0 x)).trans ((map_smul _ _ _).trans ?_)
    exact (congrArg (-r • ·) ((hG s).mfderiv_field x)).trans (h2 s (Φ s x)).symm

/-- **The copies** in the way of a line about a handle. -/
theorem IsCopyWay.isCopied {G : ExactField o} {N : Set M} {Φ Θ Θ' : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    {K : ℝ × ℝ → ExactField o} (hK : IsCopyWay G N Φ Θ Θ' K) {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ)
    (hτ0 : τ 0 = 0) (hτ1 : ∀ s, τ s ∈ Icc 0 1) {P : DataPath M}
    (hP : ∀ s, P.frame s = fun k x => -(K (4 - τ s, 0)).frame k x) {r : ℝ}
    (hP' : ∀ s, P.form s = r • (K (4 - τ s, 0)).field) : P.IsCopied fun s => Φ (τ s) := by
  obtain ⟨h1, h2, C, hC, h3⟩ := hK.isIsotopy Φ (.inl rfl)
  have h0 : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓘(ℝ).prod (𝓡 3)) ∞ fun p : ℝ × M => (τ p.1, p.2) :=
    (hτ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  refine isCopied_of_isCopy (Φ := fun s => Φ (τ s)) (G := fun s => K (4 - τ s, 0))
    ⟨h1.comp h0, (congrArg Φ hτ0).trans h2, C, hC, fun s => h3 _⟩ (fun s => ?_) hP hP'
  have h4 := hK.isCopy (4 - τ s) ⟨by linarith [(hτ1 s).2], by linarith [(hτ1 s).1]⟩
  simpa only [hτ0, sub_zero, sub_sub_cancel] using h4

variable [ConnectedSpace M] [RiemannSurface S] [CompactSpace S] [ConnectedSpace S]
  {thin : ℕ → Set (S × ℝ)} {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}

/-- **Isometric copies** of a field whose monopoles near a generator are nondegenerate have this
property, too. -/
theorem exists_forall_isNondegenerate_of_isCopied (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    (hA : IsShrinking F A) {m : M → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m)
    (hm1 : ∀ z, m z ⬝ᵥ m z = 1) : ∃ ε₁ > 0, ∀ ε < ε₁, (F 0).IsFine ε → ∀ᶠ n in atTop,
      ∀ G : ℝ → ExactField o, IsMildPath G → ∀ μ : ℝ,
      (∀ s ∈ Icc (0 : ℝ) 1, (F n).IsVariant (A n) (G s) L μ) → ∀ᶠ r : ℝ in atTop,
      ∀ P : DataPath M, (∀ s, P.frame s = fun k x => -(G s).frame k x) → P.direction = m →
      (∀ s ∈ Icc (0 : ℝ) 1, P.form s = r • (G s).field) → ∀ Φ, P.IsCopied Φ →
      ∀ y ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)), ∀ k : ℕ, k < T →
      (∀ x ∈ (F n).labelSet m ε r y k, IsStationary (P.isLocalFrameOn 0) (P.datum 0).field
        (P.datum 0).perturbation x → (P.datum 0).IsNondegenerate x) →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ (F n).labelSet m ε r y k, IsStationary (P.isLocalFrameOn s)
        (P.datum s).field (P.datum s).perturbation x → (P.datum s).IsNondegenerate x := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_forall_mem_labelSet_of_isStationary hD hF hA hm hm1
  refine ⟨ε₁, hε₁, fun ε hε hfine => ?_⟩
  filter_upwards [h1 ε hε hfine] with n h1 G hG μ hv
  filter_upwards [h1 G hG μ hv] with r h1 P hPf hPm hPr Φ hΦ y hy k hk h₀ s hs x hx hxs
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  exact hΦ.isNondegenerate (fun x hx hx' => PlugField.exists_forall_mem_labelSet_of_lt
    (P.isLocalFrameOn 0) hx' hx) (h1 P hPf hPm hPr y hy k hk) h₀ hs hx hxs

end SeibergWitten.HeegaardPlug
