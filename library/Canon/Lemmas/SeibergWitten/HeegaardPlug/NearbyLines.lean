/-
Solutions that follow a holomorphic disc, with any numbers of points on the short orbit.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FirstLabel
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NearbyDisc

/-!
# Lines that follow a disc

The zeros of solutions that follow a holomorphic disc stay near this disc. There are finitely many
possible numbers of zeros on the short orbit, so how closely the solutions have to follow the disc
does not depend on these numbers.

## Main result

* `SeibergWitten.HeegaardPlug.exists_forall_followDisc`
-/

open Complex Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory Metric Set
open FurtherProofs.MonopoleKnot SymmetricProductSpace Topology Uniformity
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}

/-- The actions of the labels of lines that follow a disc are bounded. -/
theorem PlugField.FollowDisc.action_le {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
    {A : Set M} {d : M → Fin 3 → ℝ} {ε c₀ D : ℝ}
    {E : ℝ → SymmetricProductSpace S g × ℕ → MonopoleFloer.Field M → ℤ} {J : Type*}
    {q : J → SymmetricProductSpace S g} {C : PageFunction c → ℝ}
    {V : Set ((Weight × PageFunction c → ℝ) × (Weight × PageFunction c → ℝ))}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {x y : J × ℕ} {P : PathSequence o}
    (h : F.FollowDisc A d ε c₀ D E q C V u x y P) :
    F.action (q x.1) + x.2 ≤ c₀ ∧ F.action (q y.1) + y.2 ≤ c₀ := by
  obtain ⟨f, hf, κ, h1⟩ := h.exists_isFlowOn
  obtain ⟨-, z, -, -, -, -, ⟨l, m, rfl, rfl, -, hl, hm⟩, -⟩ := h1 0
  exact ⟨hm.exists.choose_spec.1, hl.exists.choose_spec.1⟩

variable [RiemannSurface S] [CompactSpace S] [ConnectedSpace S] {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}

/-- **Lines that follow a disc stay near it**, with any numbers of points on the short orbit. -/
theorem exists_forall_followDisc {J : Type*} {q : J → SymmetricProductSpace S g}
    (hD : IsPlugDiagram a b c T) (hF : IsThinning F) (hA : IsShrinking F A) {d : M → Fin 3 → ℝ}
    (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
    (hqT : ∀ j, q j ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {x y : J}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) (q x) (q y) u)
    (hu' : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u) (C : PageFunction c → ℝ)
    {δ : ℕ → ℝ} (hδ : ∀ᶠ n in atTop, 0 < δ n ∧
      ∀ q ∈ (F 0).page.source, q.2 ∈ Ioo (1 + δ n) (2 - δ n) → (F 0).page q ∉ A n) : ∃ ε₁ > 0,
    ∀ ρ ∈ Ioc (0 : ℝ) 1, ∀ O : Set (SymmetricProductSpace S g × SymmetricProductSpace S g),
      (∀ w, O ∈ 𝓝 (w, w)) → ∀ W : Fin g ⊕ Fin g → Set S,
      (∀ j, IsOpen (W j) ∧ range (Sum.elim a b j) ⊆ W j) → ∃ s₁ > 0, ∀ s₀ ∈ Ioo 0 s₁,
    ∀ Z : Set M, IsCompact Z →
    Z ⊆ (F 0).page.target ∪ (F 0).back '' {q | q.2 ∈ Ioo (5 / 2) (T + 1 / 2)} →
    Disjoint Z (closure {x | ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t, ∃ p ∈ points (stripForm u (s, t)),
      p ≠ c.symm 0 ∧ (F 0).page (p, 2 - s) = x}) →
    ∀ ε < ε₁, (F 0).IsFine ε → ∀ c₀ D : ℝ, (∀ j, ∀ k : ℕ, (F 0).action (q j) + k ≤ c₀ → k < T) →
      ∃ V ∈ 𝓤 (Weight × PageFunction c → ℝ), ∃ R, ∀ᶠ n in atTop, ∀ (k : Fin 2 → ℕ) E P,
        HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
          (fun j => range (b j)) (c.symm 0) (Quot.mk _ ⟨u, hu⟩) ((k 1 : ℤ) - k 0) →
        (F n).FollowDisc (A n) d ε c₀ D E q C V u (x, k 0) (y, k 1) P → (∀ i, k i < T) ∧
          P.StaysNear (F n) u (δ n) ρ s₀ O W Z ∧ ∀ᶠ i in atTop, ∀ t,
            (t < -R → IsNearLabel P (F 0) ε (q x) (k 0) i t) ∧
            (R < t → IsNearLabel P (F 0) ε (q y) (k 1) i t) := by
  let K := {k : Fin 2 → Fin ⌈T⌉₊ // HasClassMultiplicity SymmetricProductSpace.mk
    (fun j => range (a j)) (fun j => range (b j)) (c.symm 0) (Quot.mk _ ⟨u, hu⟩)
      (((k 1 : ℕ) : ℤ) - (k 0 : ℕ))}
  have hev {f : K → ℝ} (hf : ∀ k, 0 < f k) : ∃ e > 0, ∀ k, e ≤ f k := by
    obtain ⟨e, h1, h2⟩ := ((eventually_all.2 fun k => Ioo_mem_nhdsGT (hf k)).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    exact ⟨e, h2, fun k => (h1 k).2.le⟩
  have h1 (k : K) := exists_forall_staysNear hD hF hA hd hd1 hqT (x := (x, (k.1 0 : ℕ)))
    (y := (y, (k.1 1 : ℕ))) hu hu' k.2 C hδ
  have h2 (k : K) := exists_forall_isNearLabel hD hF hA hd hd1 hqT (x := (x, (k.1 0 : ℕ)))
    (y := (y, (k.1 1 : ℕ))) hu hu' k.2 C
  choose ε₁ hε₁ h1 using h1
  choose ε₂ hε₂ h2 using h2
  obtain ⟨e₁, he₁, h3⟩ := hev hε₁
  obtain ⟨e₂, he₂, h4⟩ := hev hε₂
  refine ⟨min e₁ e₂, lt_min he₁ he₂, fun ρ hρ O hO W hW => ?_⟩
  have h1 (k : K) := h1 k ρ hρ O hO W hW
  choose s₁ hs₁ h1 using h1
  obtain ⟨s, hs, h5⟩ := hev hs₁
  refine ⟨s, hs, fun s₀ hs₀ Z hZ hZF hZu ε hε hfine c₀ D hc₀ => ?_⟩
  have h1 (k : K) := h1 k s₀ ⟨hs₀.1, hs₀.2.trans_le (h5 k)⟩ Z hZ hZF hZu ε
    (hε.trans_le ((min_le_left _ _).trans (h3 k))) hfine c₀ D hc₀
  have h2 (k : K) := h2 k ε (hε.trans_le ((min_le_right _ _).trans (h4 k))) hfine c₀ D hc₀
  choose V hV h1 using h1
  choose V' hV' R h2 using h2
  obtain ⟨R₀, hR₀⟩ := Finite.exists_le R
  refine ⟨(⋂ k, V k) ∩ ⋂ k, V' k, inter_mem (iInter_mem.2 hV) (iInter_mem.2 hV'), R₀, ?_⟩
  filter_upwards [eventually_all.2 h1, eventually_all.2 h2] with n h1 h2 k E P hk hP
  have hkT (i) : k i < T := by
    have h6 := hP.action_le
    rw [hF.action_eq] at h6
    fin_cases i
    exacts [hc₀ _ _ h6.1, hc₀ _ _ h6.2]
  let k' : K := ⟨fun i => ⟨k i, Nat.lt_ceil.2 (hkT i)⟩, hk⟩
  refine ⟨hkT, h1 k' E P (hP.mono (inter_subset_left.trans (iInter_subset _ k'))), ?_⟩
  filter_upwards [h2 k' E P (hP.mono (inter_subset_right.trans (iInter_subset _ k')))] with i hi t
  exact ⟨fun ht => (hi t).1 (by linarith [hR₀ k']), fun ht => (hi t).2 (by linarith [hR₀ k'])⟩

end SeibergWitten.HeegaardPlug
