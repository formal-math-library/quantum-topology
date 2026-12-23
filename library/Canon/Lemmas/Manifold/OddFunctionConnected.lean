/-
Anti-invariant functions whose positive part is connected.
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Anti-invariant functions with connected positive part

Let `τ` be a smooth involution of a σ-compact Hausdorff manifold `F` and `K` an invariant set.
A smooth function `φ` with `φ ∘ τ = -φ` whose zeros in `K` are regular and lie in the interior of
`K` cuts `K` into the positive part `P = K ∩ {φ ≥ 0}` and its image `τ P`, which meet in the
zero set.  The positive part need not be connected.  If it has finitely many components and `K`
is not the union of two disjoint nonempty closed invariant sets, for instance if `K` is
connected, the signs of `φ` on some of the components of `P` and on their images can be
exchanged so that it becomes connected: the new function `ψ` is again smooth and anti-invariant,
its zeros in `K` are regular zeros of `φ`, and `ψ = ± φ` near a given closed set `C₀` containing
the frontier of `K` on which `φ` does not vanish.

The exchange on a closed and open part `A` of `P` is made by the formula
`ψ = (1 - v) θ φ + v σ √(φ² + v²)`: the smooth invariant function `θ` is `-1` near `A ∪ τ A` and
`1` near the rest of `P ∪ τ P`, away from the zeros of `φ` between `A` and `τ (P \ A)`, where
the new function has a constant sign `σ`; the invariant bump `v` is `1` near these zeros.

## Main results

* `Manifold.exists_contMDiff_antiInvariant_flip`: the exchange of signs on a closed and open
  part of the positive part.
* `Manifold.exists_contMDiff_antiInvariant_isConnected`: an anti-invariant function with
  connected positive part.
* `Manifold.inter_nonneg_union_preimage_of_antiInvariant`: the positive part and its image cover
  `K` and meet in the zero set.
-/

open scoped Manifold ContDiff Topology
open Set Filter

/-- The image of a compact space with finitely many connected components under a continuous map
to a Hausdorff space is a finite union of closed connected sets. -/
theorem exists_finset_isClosed_isConnected_range {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace X] [Finite (ConnectedComponents X)] {j : X → Y}
    (hj : Continuous j) :
    ∃ S : Finset (Set Y), (∀ C ∈ S, IsClosed C ∧ IsConnected C) ∧ range j = ⋃ C ∈ S, C := by
  classical
  have := Fintype.ofFinite (ConnectedComponents X)
  refine ⟨Finset.univ.image fun c : ConnectedComponents X =>
    j '' (ConnectedComponents.mk ⁻¹' {c}), ?_, ?_⟩
  · intro C hC
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hC
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [connectedComponents_preimage_singleton]
    exact ⟨(isClosed_connectedComponent.isCompact.image hj).isClosed,
      isConnected_connectedComponent.image j hj.continuousOn⟩
  · ext y
    simp only [mem_range, mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and, exists_prop]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨ConnectedComponents.mk x, rfl⟩, x, rfl, rfl⟩
    · rintro ⟨_, ⟨c, rfl⟩, x, -, rfl⟩
      exact ⟨x, rfl⟩

namespace Manifold

/-- An invariant set is the union of the positive part of an anti-invariant function and
of its image under the involution, and the two meet in the zeros of the function. -/
theorem inter_nonneg_union_preimage_of_antiInvariant {F : Type*} {τ : F → F}
    (hinv : ∀ x, τ (τ x) = x) {ψ : F → ℝ} (hanti : ∀ x, ψ (τ x) = -ψ x) {K : Set F}
    (hKτ : ∀ x ∈ K, τ x ∈ K) :
    K ∩ {x | 0 ≤ ψ x} ∪ τ ⁻¹' (K ∩ {x | 0 ≤ ψ x}) = K ∧
      K ∩ {x | 0 ≤ ψ x} ∩ τ ⁻¹' (K ∩ {x | 0 ≤ ψ x}) = K ∩ {x | ψ x = 0} := by
  have hK' : ∀ x, τ x ∈ K → x ∈ K := fun x hx => by
    have h1 := hKτ _ hx
    rwa [hinv] at h1
  constructor
  · ext x
    constructor
    · rintro (hx | hx)
      · exact hx.1
      · exact hK' x hx.1
    · intro hx
      by_cases h : 0 ≤ ψ x
      · exact Or.inl ⟨hx, h⟩
      · refine Or.inr ⟨hKτ x hx, ?_⟩
        show 0 ≤ ψ (τ x)
        rw [hanti]
        linarith [not_le.1 h]
  · ext x
    constructor
    · rintro ⟨⟨hx, h1⟩, -, h2⟩
      have h1' : 0 ≤ ψ x := h1
      have h2' : 0 ≤ ψ (τ x) := h2
      rw [hanti] at h2'
      exact ⟨hx, le_antisymm (by linarith) h1'⟩
    · rintro ⟨hx, h0⟩
      have h0' : ψ x = 0 := h0
      refine ⟨⟨hx, h0'.ge⟩, hKτ x hx, ?_⟩
      show 0 ≤ ψ (τ x)
      rw [hanti, h0', neg_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  [SigmaCompactSpace F]

/-- An invariant smooth bump: for an involution `τ`, a closed invariant set `Z` and an invariant
open set `W` containing it, a smooth invariant function with values in `[0, 1]` that is `1` near
`Z` and whose support is closed in `W`. -/
theorem exists_contMDiff_invariant_one_nhds {τ : F → F} (hτ : ContMDiff I I ∞ τ)
    (hinv : ∀ x, τ (τ x) = x) {Z W : Set F} (hZ : IsClosed Z) (hW : IsOpen W) (hZW : Z ⊆ W)
    (hZτ : ∀ x ∈ Z, τ x ∈ Z) (hWτ : ∀ x ∈ W, τ x ∈ W) :
    ∃ v : F → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ v ∧ (∀ x, v (τ x) = v x) ∧ (∀ x, 0 ≤ v x) ∧
      (∀ x, v x ≤ 1) ∧ (∀ᶠ x in 𝓝ˢ Z, v x = 1) ∧ tsupport v ⊆ W := by
  have : LocallyCompactSpace F := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨U, hU, hZU, hUW⟩ := normal_exists_closure_subset hZ hW hZW
  obtain ⟨f, hf1, hf0, hf01⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := ⊤) hZ
    (t := closure U) (fun x hx => interior_mono subset_closure (hU.interior_eq.symm ▸ hZU hx))
  have hτc : Continuous τ := hτ.continuous
  refine ⟨fun x => (f x + f (τ x)) / 2, ?_, fun x => ?_, fun x => ?_, fun x => ?_, ?_, ?_⟩
  · exact (f.contMDiff.add (f.contMDiff.comp hτ)).div_const _
  · simp only [hinv]
    ring
  · have h1 := (hf01 x).1
    have h2 := (hf01 (τ x)).1
    positivity
  · have h1 := (hf01 x).2
    have h2 := (hf01 (τ x)).2
    linarith
  · have h2 : ∀ᶠ x in 𝓝ˢ Z, f (τ x) = 1 := (hτc.tendsto_nhdsSet hZτ).eventually hf1
    filter_upwards [hf1, h2] with x hx1 hx2
    rw [hx1, hx2]
    norm_num
  · have hsupp : Function.support (fun x => (f x + f (τ x)) / 2) ⊆ closure U ∪ τ ⁻¹' closure U := by
      intro x hx
      by_contra hx'
      rw [mem_union, not_or] at hx'
      have h1 : f x = 0 := hf0 x hx'.1
      have h2 : f (τ x) = 0 := hf0 (τ x) hx'.2
      exact hx (by simp [h1, h2])
    have hcl : IsClosed (closure U ∪ τ ⁻¹' closure U) :=
      isClosed_closure.union (isClosed_closure.preimage hτc)
    refine (closure_minimal hsupp hcl).trans ?_
    rintro x (hx | hx)
    · exact hUW hx
    · have h1 : τ (τ x) ∈ W := hWτ _ (hUW hx)
      rwa [hinv] at h1

/-- An invariant smooth function separating two invariant closed sets: for an involution `τ` and
disjoint closed invariant sets `S₁`, `S₂`, a smooth invariant function that is `-1` near `S₁`
and `1` near `S₂`. -/
theorem exists_contMDiff_invariant_neg_one_one_nhds {τ : F → F} (hτ : ContMDiff I I ∞ τ)
    (hinv : ∀ x, τ (τ x) = x) {S₁ S₂ : Set F} (hS₁ : IsClosed S₁) (hS₂ : IsClosed S₂)
    (hd : Disjoint S₁ S₂) (hS₁τ : ∀ x ∈ S₁, τ x ∈ S₁) (hS₂τ : ∀ x ∈ S₂, τ x ∈ S₂) :
    ∃ θ : F → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ θ ∧ (∀ x, θ (τ x) = θ x) ∧
      (∀ᶠ x in 𝓝ˢ S₁, θ x = -1) ∧ ∀ᶠ x in 𝓝ˢ S₂, θ x = 1 := by
  have : LocallyCompactSpace F := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I (n := ⊤) hS₁ hS₂ hd
  have hτc : Continuous τ := hτ.continuous
  refine ⟨fun x => f x + f (τ x) - 1, ?_, fun x => ?_, ?_, ?_⟩
  · exact (f.contMDiff.add (f.contMDiff.comp hτ)).sub contMDiff_const
  · simp only [hinv]
    ring
  · have h2 : ∀ᶠ x in 𝓝ˢ S₁, f (τ x) = 0 := (hτc.tendsto_nhdsSet hS₁τ).eventually hf0
    filter_upwards [hf0, h2] with x hx1 hx2
    rw [hx1, hx2]
    norm_num
  · have h2 : ∀ᶠ x in 𝓝ˢ S₂, f (τ x) = 1 := (hτc.tendsto_nhdsSet hS₂τ).eventually hf1
    filter_upwards [hf1, h2] with x hx1 hx2
    rw [hx1, hx2]
    norm_num

/-- **Exchange of signs.**  Let `τ` be a smooth involution of a manifold, `K` an invariant set
and `φ` a smooth function with `φ ∘ τ = -φ` whose zeros in `K` are regular and which does not
vanish on a closed subset `C₀` of `K` containing the frontier of `K`.  If the positive part
`K ∩ {φ ≥ 0}` is the union of two disjoint closed sets `A` and `A'`, there is a smooth function
`ψ` with `ψ ∘ τ = -ψ` whose positive part in `K` is `A' ∪ τ A`: its zeros in `K` are regular and
are zeros of `φ`, and `ψ = ± φ` near `C₀`. -/
theorem exists_contMDiff_antiInvariant_flip {τ : F → F} (hτ : ContMDiff I I ∞ τ)
    (hinv : ∀ x, τ (τ x) = x) {φ : F → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hanti : ∀ x, φ (τ x) = -φ x) {K C₀ : Set F} (hKτ : ∀ x ∈ K, τ x ∈ K)
    (hreg : ∀ x ∈ K, φ x = 0 → mfderiv I 𝓘(ℝ, ℝ) φ x ≠ 0) (hC₀ : IsClosed C₀)
    (hfr : frontier K ⊆ C₀) (hC₀K : C₀ ⊆ K) (hne : ∀ x ∈ C₀, φ x ≠ 0)
    {A A' : Set F} (hA : IsClosed A) (hA' : IsClosed A') (hd : Disjoint A A')
    (hAA' : A ∪ A' = K ∩ {x | 0 ≤ φ x}) :
    ∃ ψ : F → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ ∧ (∀ x, ψ (τ x) = -ψ x) ∧
      (∀ x ∈ K, ψ x = 0 → mfderiv I 𝓘(ℝ, ℝ) ψ x ≠ 0) ∧ (∀ x ∈ K, ψ x = 0 → φ x = 0) ∧
      (∀ᶠ x in 𝓝ˢ C₀, ψ x = φ x ∨ ψ x = -φ x) ∧
      K ∩ {x | 0 ≤ ψ x} = A' ∪ τ ⁻¹' A := by
  have : LocallyCompactSpace F := Manifold.locallyCompact_of_finiteDimensional I
  have hτc : Continuous τ := hτ.continuous
  -- the four pieces `A`, `A'`, `τ A`, `τ A'` of `K`
  have hAK : ∀ x ∈ A, x ∈ K ∧ 0 ≤ φ x := fun x hx => hAA'.subset (Or.inl hx)
  have hA'K : ∀ x ∈ A', x ∈ K ∧ 0 ≤ φ x := fun x hx => hAA'.subset (Or.inr hx)
  have hτAK : ∀ x, τ x ∈ A → x ∈ K ∧ φ x ≤ 0 := by
    intro x hx
    obtain ⟨h1, h2⟩ := hAK _ hx
    have h3 := hKτ _ h1
    rw [hinv] at h3
    rw [hanti] at h2
    exact ⟨h3, by linarith⟩
  have hτA'K : ∀ x, τ x ∈ A' → x ∈ K ∧ φ x ≤ 0 := by
    intro x hx
    obtain ⟨h1, h2⟩ := hA'K _ hx
    have h3 := hKτ _ h1
    rw [hinv] at h3
    rw [hanti] at h2
    exact ⟨h3, by linarith⟩
  have hcov : ∀ x ∈ K, x ∈ A ∨ x ∈ A' ∨ τ x ∈ A ∨ τ x ∈ A' := by
    intro x hx
    by_cases h : 0 ≤ φ x
    · rcases hAA'.symm.subset (⟨hx, h⟩ : x ∈ K ∩ {x | 0 ≤ φ x}) with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
    · have h2 : τ x ∈ K ∩ {x | 0 ≤ φ x} := ⟨hKτ x hx, by
        show 0 ≤ φ (τ x)
        rw [hanti]
        linarith [not_le.1 h]⟩
      rcases hAA'.symm.subset h2 with h1 | h1
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr h1))
  have hzero : ∀ x ∈ K, φ x = 0 → (x ∈ A ∨ x ∈ A') ∧ (τ x ∈ A ∨ τ x ∈ A') := by
    intro x hx h0
    refine ⟨hAA'.symm.subset (⟨hx, h0.ge⟩ : x ∈ K ∩ {x | 0 ≤ φ x}), ?_⟩
    have h2 : τ x ∈ K ∩ {x | 0 ≤ φ x} := ⟨hKτ x hx, by
      show 0 ≤ φ (τ x)
      rw [hanti, h0, neg_zero]⟩
    exact hAA'.symm.subset h2
  -- the zeros between `A` and `τ A'`
  set B : Set F := A ∩ τ ⁻¹' A' with hBdef
  have hBcl : IsClosed B := hA.inter (hA'.preimage hτc)
  have hτBcl : IsClosed (τ ⁻¹' B) := hBcl.preimage hτc
  have hBd : Disjoint B (τ ⁻¹' B) := by
    rw [Set.disjoint_left]
    rintro x ⟨hx1, -⟩ ⟨-, hx2⟩
    have hx3 : τ (τ x) ∈ A' := hx2
    rw [hinv] at hx3
    exact Set.disjoint_left.1 hd hx1 hx3
  have hBzero : ∀ x ∈ B, φ x = 0 := by
    rintro x ⟨hx1, hx2⟩
    have h1 := (hAK x hx1).2
    have h2 := (hτA'K x hx2).2
    linarith
  have hBint : B ⊆ interior K := by
    intro x hx
    by_contra h
    exact hne x (hfr ⟨subset_closure (hAK x hx.1).1, h⟩) (hBzero x hx)
  obtain ⟨O₁, O₂, hO₁, hO₂, hBO₁, hBO₂, hO⟩ := normal_separation hBcl hτBcl hBd
  set W₁ : Set F :=
    O₁ ∩ τ ⁻¹' O₂ ∩ (A' ∪ τ ⁻¹' A)ᶜ ∩ interior K ∩ (C₀ᶜ ∩ τ ⁻¹' C₀ᶜ) with hW₁def
  have hW₁o : IsOpen W₁ :=
    (((hO₁.inter (hO₂.preimage hτc)).inter (hA'.union (hA.preimage hτc)).isOpen_compl).inter
      isOpen_interior).inter (hC₀.isOpen_compl.inter (hC₀.isOpen_compl.preimage hτc))
  have hBW₁ : B ⊆ W₁ := by
    intro x hx
    refine ⟨⟨⟨⟨hBO₁ hx, hBO₂ ?_⟩, ?_⟩, hBint hx⟩, fun h => hne x h (hBzero x hx),
      fun h => hne (τ x) h ?_⟩
    · show τ (τ x) ∈ B
      rw [hinv]
      exact hx
    · rintro (h | h)
      · exact Set.disjoint_left.1 hd hx.1 h
      · exact Set.disjoint_left.1 hd h hx.2
    · rw [hanti, hBzero x hx, neg_zero]
  have hW₁A : ∀ x ∈ W₁, x ∉ A' ∪ τ ⁻¹' A := fun x hx => hx.1.1.2
  set W₂ : Set F := τ ⁻¹' W₁ with hW₂def
  have hW₂o : IsOpen W₂ := hW₁o.preimage hτc
  have hW₁₂ : ∀ x ∈ W₁, x ∉ W₂ := fun x hx hx' =>
    Set.disjoint_left.1 hO hx'.1.1.1.1 hx.1.1.1.2
  have hW₁K : W₁ ⊆ K := fun x hx => interior_subset hx.1.2
  have hZW : B ∪ τ ⁻¹' B ⊆ W₁ ∪ W₂ := by
    rintro x (hx | hx)
    · exact Or.inl (hBW₁ hx)
    · exact Or.inr (hBW₁ hx)
  have hZτ : ∀ x ∈ B ∪ τ ⁻¹' B, τ x ∈ B ∪ τ ⁻¹' B := by
    rintro x (hx | hx)
    · right
      show τ (τ x) ∈ B
      rwa [hinv]
    · exact Or.inl hx
  have hWτ : ∀ x ∈ W₁ ∪ W₂, τ x ∈ W₁ ∪ W₂ := by
    rintro x (hx | hx)
    · right
      show τ (τ x) ∈ W₁
      rwa [hinv]
    · exact Or.inl hx
  -- the bump near these zeros
  obtain ⟨v, hv, hvτ, hv0, hv1, hvZ, hvW⟩ := exists_contMDiff_invariant_one_nhds hτ hinv
    (hBcl.union hτBcl) (hW₁o.union hW₂o) hZW hZτ hWτ
  obtain ⟨Q₀, hQ₀o, hZQ₀, hQ₀v⟩ := mem_nhdsSet_iff_exists.1 hvZ
  set Q : Set F := Q₀ ∩ τ ⁻¹' Q₀ with hQdef
  have hQo : IsOpen Q := hQ₀o.inter (hQ₀o.preimage hτc)
  have hZQ : B ∪ τ ⁻¹' B ⊆ Q := fun x hx => ⟨hZQ₀ hx, hZQ₀ (hZτ x hx)⟩
  have hQτ : ∀ x ∈ Q, τ x ∈ Q := fun x hx => ⟨hx.2, by
    show τ (τ x) ∈ Q₀
    rw [hinv]
    exact hx.1⟩
  have hQv : ∀ x ∈ Q, v x = 1 := fun x hx => hQ₀v hx.1
  have hQW : Q ⊆ W₁ ∪ W₂ := by
    intro x hx
    refine hvW (subset_tsupport v ?_)
    rw [Function.mem_support, hQv x hx]
    exact one_ne_zero
  -- the sign away from these zeros
  set S₁ : Set F := (A ∪ τ ⁻¹' A) \ Q with hS₁def
  set S₂ : Set F := (A' ∪ τ ⁻¹' A') \ Q with hS₂def
  have hS₁cl : IsClosed S₁ := (hA.union (hA.preimage hτc)).sdiff hQo
  have hS₂cl : IsClosed S₂ := (hA'.union (hA'.preimage hτc)).sdiff hQo
  have hS₁₂ : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    rintro x ⟨hx1, hxQ⟩ ⟨hx2, -⟩
    apply hxQ
    apply hZQ
    rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2
    · exact absurd h2 (Set.disjoint_left.1 hd h1)
    · exact Or.inl ⟨h1, h2⟩
    · right
      refine ⟨h1, ?_⟩
      show τ (τ x) ∈ A'
      rwa [hinv]
    · exact absurd h2 (Set.disjoint_left.1 hd h1)
  have hS₁τ : ∀ x ∈ S₁, τ x ∈ S₁ := by
    rintro x ⟨hx, hxQ⟩
    refine ⟨?_, fun h => hxQ ?_⟩
    · rcases hx with h | h
      · right
        show τ (τ x) ∈ A
        rwa [hinv]
      · exact Or.inl h
    · have h1 := hQτ _ h
      rwa [hinv] at h1
  have hS₂τ : ∀ x ∈ S₂, τ x ∈ S₂ := by
    rintro x ⟨hx, hxQ⟩
    refine ⟨?_, fun h => hxQ ?_⟩
    · rcases hx with h | h
      · right
        show τ (τ x) ∈ A'
        rwa [hinv]
      · exact Or.inl h
    · have h1 := hQτ _ h
      rwa [hinv] at h1
  obtain ⟨θ, hθ, hθτ, hθ₁, hθ₂⟩ :=
    exists_contMDiff_invariant_neg_one_one_nhds hτ hinv hS₁cl hS₂cl hS₁₂ hS₁τ hS₂τ
  -- the new function
  classical
  set σ : F → ℝ := fun x => if x ∈ W₁ then -1 else 1 with hσdef
  set ψ : F → ℝ := fun x => (1 - v x) * θ x * φ x + v x * σ x * √(φ x ^ 2 + v x ^ 2) with hψdef
  have hW₁zero : ∀ x ∈ W₁, φ x = 0 → x ∈ B := by
    intro x hx h0
    obtain ⟨h1, h2⟩ := hzero x (hW₁K hx) h0
    have hx' : x ∉ A' ∪ τ ⁻¹' A := hW₁A x hx
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · exact absurd (Or.inr h2) hx'
      · exact ⟨h1, h2⟩
    · exact absurd (Or.inl h1) hx'
  have hpos₁ : ∀ x ∈ W₁, φ x ^ 2 + v x ^ 2 ≠ 0 := by
    intro x hx
    by_cases h0 : φ x = 0
    · rw [h0, hQv x (hZQ (Or.inl (hW₁zero x hx h0)))]
      norm_num
    · have h1 : 0 < φ x ^ 2 := by positivity
      have h2 : 0 ≤ v x ^ 2 := sq_nonneg _
      linarith
  have hpos₂ : ∀ x ∈ W₂, φ x ^ 2 + v x ^ 2 ≠ 0 := by
    intro x hx
    have h1 := hpos₁ (τ x) hx
    rwa [hanti, hvτ, neg_sq] at h1
  have hσ₁ : ∀ x ∈ W₁, σ x = -1 := fun x hx => if_pos hx
  have hσ₂ : ∀ x ∈ W₂, σ x = 1 := fun x hx => if_neg fun h => hW₁₂ x h hx
  have hvoff : ∀ x, x ∉ tsupport v → ∀ᶠ y in 𝓝 x, ψ y = θ y * φ y := by
    intro x hx
    filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds hx] with y hy
    have hvy : v y = 0 := by
      by_contra h
      exact hy (subset_tsupport v h)
    show (1 - v y) * θ y * φ y + v y * σ y * √(φ y ^ 2 + v y ^ 2) = θ y * φ y
    rw [hvy]
    ring
  have hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ := by
    intro x
    by_cases hx₁ : x ∈ W₁
    · have hin : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => φ y ^ 2 + v y ^ 2) x :=
        ((hφ x).pow 2).add ((hv x).pow 2)
      have hsq : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => √(φ y ^ 2 + v y ^ 2)) x :=
        ContDiffAt.comp_contMDiffAt (f := fun y => φ y ^ 2 + v y ^ 2) (x := x)
          (Real.contDiffAt_sqrt (hpos₁ x hx₁)) hin
      have h : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
          (fun y => (1 - v y) * θ y * φ y + v y * (-1) * √(φ y ^ 2 + v y ^ 2)) x :=
        (((contMDiffAt_const.sub (hv x)).mul (hθ x)).mul (hφ x)).add
          (((hv x).mul contMDiffAt_const).mul hsq)
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [hW₁o.mem_nhds hx₁] with y hy
      show (1 - v y) * θ y * φ y + v y * σ y * √(φ y ^ 2 + v y ^ 2) = _
      rw [hσ₁ y hy]
    · by_cases hx₂ : x ∈ W₂
      · have hin : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => φ y ^ 2 + v y ^ 2) x :=
          ((hφ x).pow 2).add ((hv x).pow 2)
        have hsq : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => √(φ y ^ 2 + v y ^ 2)) x :=
          ContDiffAt.comp_contMDiffAt (f := fun y => φ y ^ 2 + v y ^ 2) (x := x)
            (Real.contDiffAt_sqrt (hpos₂ x hx₂)) hin
        have h : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
            (fun y => (1 - v y) * θ y * φ y + v y * 1 * √(φ y ^ 2 + v y ^ 2)) x :=
          (((contMDiffAt_const.sub (hv x)).mul (hθ x)).mul (hφ x)).add
            (((hv x).mul contMDiffAt_const).mul hsq)
        refine h.congr_of_eventuallyEq ?_
        filter_upwards [hW₂o.mem_nhds hx₂] with y hy
        show (1 - v y) * θ y * φ y + v y * σ y * √(φ y ^ 2 + v y ^ 2) = _
        rw [hσ₂ y hy]
      · have hx : x ∉ tsupport v := fun h => (hvW h).elim hx₁ hx₂
        exact ((hθ x).mul (hφ x)).congr_of_eventuallyEq (hvoff x hx)
  have hψτ : ∀ x, ψ (τ x) = -ψ x := by
    intro x
    show (1 - v (τ x)) * θ (τ x) * φ (τ x) + v (τ x) * σ (τ x) * √(φ (τ x) ^ 2 + v (τ x) ^ 2) =
      -((1 - v x) * θ x * φ x + v x * σ x * √(φ x ^ 2 + v x ^ 2))
    rw [hvτ, hθτ, hanti, neg_sq]
    have key : v x * σ (τ x) = -(v x * σ x) := by
      by_cases hvx : v x = 0
      · simp [hvx]
      · rcases hvW (subset_tsupport v hvx) with hx | hx
        · have hx' : τ x ∈ W₂ := by
            show τ (τ x) ∈ W₁
            rwa [hinv]
          rw [hσ₁ x hx, hσ₂ _ hx']
          ring
        · rw [hσ₂ x hx, hσ₁ (τ x) hx]
          ring
    rw [key]
    ring
  have hneg : ∀ x ∈ W₁, ψ x < 0 := by
    intro x hx
    have hxK := hW₁K hx
    have hx' : x ∉ A' ∪ τ ⁻¹' A := hW₁A x hx
    show (1 - v x) * θ x * φ x + v x * σ x * √(φ x ^ 2 + v x ^ 2) < 0
    rw [hσ₁ x hx]
    have hsq : 0 < √(φ x ^ 2 + v x ^ 2) :=
      Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) (hpos₁ x hx).symm)
    by_cases hv1x : v x = 1
    · have h2 : (1 - v x) * θ x * φ x + v x * -1 * √(φ x ^ 2 + v x ^ 2) =
          -√(φ x ^ 2 + v x ^ 2) := by
        rw [hv1x]
        ring
      rw [h2]
      linarith
    · have hvlt : v x < 1 := lt_of_le_of_ne (hv1 x) hv1x
      have hxQ : x ∉ Q := fun h => hv1x (hQv x h)
      have hφ0 : φ x ≠ 0 := fun h0 => hxQ (hZQ (Or.inl (hW₁zero x hx h0)))
      rcases hcov x hxK with h | h | h | h
      · have hθx : θ x = -1 := hθ₁.self_of_nhdsSet x ⟨Or.inl h, hxQ⟩
        have hφpos : 0 < φ x := lt_of_le_of_ne (hAK x h).2 hφ0.symm
        rw [hθx]
        nlinarith [mul_pos (sub_pos.2 hvlt) hφpos, mul_nonneg (hv0 x) hsq.le]
      · exact absurd (Or.inl h) hx'
      · exact absurd (Or.inr h) hx'
      · have hθx : θ x = 1 := hθ₂.self_of_nhdsSet x ⟨Or.inr h, hxQ⟩
        have hφneg : φ x < 0 := lt_of_le_of_ne (hτA'K x h).2 hφ0
        rw [hθx]
        nlinarith [mul_pos (sub_pos.2 hvlt) (neg_pos.2 hφneg), mul_nonneg (hv0 x) hsq.le]
  have hposW₂ : ∀ x ∈ W₂, 0 < ψ x := by
    intro x hx
    have h1 := hneg (τ x) hx
    rw [hψτ] at h1
    linarith
  have hoff₁ : ∀ x ∈ S₁, x ∉ tsupport v → ψ =ᶠ[𝓝 x] fun y => -φ y := by
    intro x hx hxv
    filter_upwards [hvoff x hxv, eventually_nhdsSet_iff_forall.1 hθ₁ x hx] with y hy1 hy2
    rw [hy1, hy2]
    ring
  have hoff₂ : ∀ x ∈ S₂, x ∉ tsupport v → ψ =ᶠ[𝓝 x] φ := by
    intro x hx hxv
    filter_upwards [hvoff x hxv, eventually_nhdsSet_iff_forall.1 hθ₂ x hx] with y hy1 hy2
    rw [hy1, hy2]
    ring
  have hoffK : ∀ x ∈ K, x ∉ W₁ → x ∉ W₂ → x ∉ tsupport v ∧ (x ∈ S₁ ∨ x ∈ S₂) := by
    intro x hx hx₁ hx₂
    have hxQ : x ∉ Q := fun h => (hQW h).elim hx₁ hx₂
    refine ⟨fun h => (hvW h).elim hx₁ hx₂, ?_⟩
    rcases hcov x hx with h | h | h | h
    · exact Or.inl ⟨Or.inl h, hxQ⟩
    · exact Or.inr ⟨Or.inl h, hxQ⟩
    · exact Or.inl ⟨Or.inr h, hxQ⟩
    · exact Or.inr ⟨Or.inr h, hxQ⟩
  have hzeroW : ∀ x, ψ x = 0 → x ∉ W₁ ∧ x ∉ W₂ := fun x h0 =>
    ⟨fun h => (hneg x h).ne h0, fun h => (hposW₂ x h).ne' h0⟩
  refine ⟨ψ, hψ, hψτ, ?_, ?_, ?_, ?_⟩
  · intro x hx h0
    obtain ⟨hx₁, hx₂⟩ := hzeroW x h0
    obtain ⟨hxv, hxS | hxS⟩ := hoffK x hx hx₁ hx₂
    · have he := hoff₁ x hxS hxv
      have hφ0 : φ x = 0 := by
        have h1 := he.eq_of_nhds
        linarith
      rw [he.mfderiv_eq]
      have h2 : (fun y => -φ y) = -φ := rfl
      rw [h2, mfderiv_neg]
      exact neg_ne_zero.2 (hreg x hx hφ0)
    · have he := hoff₂ x hxS hxv
      have hφ0 : φ x = 0 := by
        have h1 := he.eq_of_nhds
        linarith
      rw [he.mfderiv_eq]
      exact hreg x hx hφ0
  · intro x hx h0
    obtain ⟨hx₁, hx₂⟩ := hzeroW x h0
    obtain ⟨hxv, hxS | hxS⟩ := hoffK x hx hx₁ hx₂
    · have h1 := (hoff₁ x hxS hxv).eq_of_nhds
      linarith
    · have h1 := (hoff₂ x hxS hxv).eq_of_nhds
      linarith
  · rw [eventually_nhdsSet_iff_forall]
    intro x hx
    have hx₁ : x ∉ W₁ := fun h => h.2.1 hx
    have hx₂ : x ∉ W₂ := fun h => h.2.2 (by
      show τ (τ x) ∈ C₀
      rw [hinv]
      exact hx)
    obtain ⟨hxv, hxS | hxS⟩ := hoffK x (hC₀K hx) hx₁ hx₂
    · filter_upwards [hoff₁ x hxS hxv] with y hy
      exact Or.inr hy
    · filter_upwards [hoff₂ x hxS hxv] with y hy
      exact Or.inl hy
  · ext x
    constructor
    · rintro ⟨hxK, hx0⟩
      have hx0' : 0 ≤ ψ x := hx0
      have hx₁ : x ∉ W₁ := fun h => absurd hx0' (not_le.2 (hneg x h))
      by_cases hx₂ : x ∈ W₂
      · have h' : τ x ∉ A' ∪ τ ⁻¹' A := hW₁A _ hx₂
        rcases hcov (τ x) (hW₁K hx₂) with h | h | h | h
        · exact Or.inr h
        · exact absurd (Or.inl h) h'
        · exact absurd (Or.inr h) h'
        · left
          rwa [hinv] at h
      · obtain ⟨hxv, hxS | hxS⟩ := hoffK x hxK hx₁ hx₂
        · have he := (hoff₁ x hxS hxv).eq_of_nhds
          rcases hxS.1 with h | h
          · have hφ0 : φ x = 0 := by
              have h1 := (hAK x h).2
              linarith
            rcases (hzero x hxK hφ0).2 with h2 | h2
            · exact Or.inr h2
            · exact absurd (hBW₁ ⟨h, h2⟩) hx₁
          · exact Or.inr h
        · have he := (hoff₂ x hxS hxv).eq_of_nhds
          rcases hxS.1 with h | h
          · exact Or.inl h
          · have hφ0 : φ x = 0 := by
              have h1 := (hτA'K x h).2
              linarith
            rcases (hzero x hxK hφ0).1 with h1 | h1
            · exact absurd (hBW₁ ⟨h1, h⟩) hx₁
            · exact Or.inl h1
    · rintro (h | h)
      · refine ⟨(hA'K x h).1, ?_⟩
        have hx₁ : x ∉ W₁ := fun hw => hW₁A x hw (Or.inl h)
        by_cases hx₂ : x ∈ W₂
        · exact (hposW₂ x hx₂).le
        · have hxQ : x ∉ Q := fun hq => (hQW hq).elim hx₁ hx₂
          have hxv : x ∉ tsupport v := fun hv' => (hvW hv').elim hx₁ hx₂
          have he := (hoff₂ x ⟨Or.inl h, hxQ⟩ hxv).eq_of_nhds
          show 0 ≤ ψ x
          rw [he]
          exact (hA'K x h).2
      · refine ⟨(hτAK x h).1, ?_⟩
        have hx₁ : x ∉ W₁ := fun hw => hW₁A x hw (Or.inr h)
        by_cases hx₂ : x ∈ W₂
        · exact (hposW₂ x hx₂).le
        · have hxQ : x ∉ Q := fun hq => (hQW hq).elim hx₁ hx₂
          have hxv : x ∉ tsupport v := fun hv' => (hvW hv').elim hx₁ hx₂
          have he := (hoff₁ x ⟨Or.inr h, hxQ⟩ hxv).eq_of_nhds
          show 0 ≤ ψ x
          rw [he]
          have h1 := (hτAK x h).2
          linarith

/-- The induction for `Manifold.exists_contMDiff_antiInvariant_isConnected`, on the number of
closed connected sets that cover the positive part. -/
theorem exists_contMDiff_antiInvariant_isConnected_aux {τ : F → F} (hτ : ContMDiff I I ∞ τ)
    (hinv : ∀ x, τ (τ x) = x) {K C₀ : Set F} (hKne : K.Nonempty)
    (hKq : ∀ A B : Set F, IsClosed A → IsClosed B → (∀ x ∈ A, τ x ∈ A) → (∀ x ∈ B, τ x ∈ B) →
      A ∪ B = K → A.Nonempty → B.Nonempty → (A ∩ B).Nonempty)
    (hKτ : ∀ x ∈ K, τ x ∈ K) (hC₀ : IsClosed C₀) (hfr : frontier K ⊆ C₀) (hC₀K : C₀ ⊆ K)
    (n : ℕ) :
    ∀ φ : F → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ φ → (∀ x, φ (τ x) = -φ x) →
      (∀ x ∈ K, φ x = 0 → mfderiv I 𝓘(ℝ, ℝ) φ x ≠ 0) → (∀ x ∈ C₀, φ x ≠ 0) →
      ∀ S : Finset (Set F), S.card ≤ n → (∀ C ∈ S, IsClosed C ∧ IsConnected C) →
      K ∩ {x | 0 ≤ φ x} = ⋃ C ∈ S, C →
      ∃ ψ : F → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ ∧ (∀ x, ψ (τ x) = -ψ x) ∧
        (∀ x ∈ K, ψ x = 0 → mfderiv I 𝓘(ℝ, ℝ) ψ x ≠ 0) ∧ (∀ x ∈ K, ψ x = 0 → φ x = 0) ∧
        (∀ᶠ x in 𝓝ˢ C₀, ψ x = φ x ∨ ψ x = -φ x) ∧
        IsConnected (K ∩ {x | 0 ≤ ψ x}) := by
  classical
  induction n with
  | zero =>
    intro φ hφ hanti hreg hne S hS hSc hP
    exfalso
    obtain rfl : S = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hS)
    have hP' : K ∩ {x | 0 ≤ φ x} = ∅ := by simpa using hP
    obtain ⟨x, hx⟩ := hKne
    by_cases h : 0 ≤ φ x
    · exact (hP' ▸ (⟨hx, h⟩ : x ∈ K ∩ {x | 0 ≤ φ x}) : x ∈ (∅ : Set F))
    · have h1 : τ x ∈ K ∩ {x | 0 ≤ φ x} := ⟨hKτ x hx, by
        show 0 ≤ φ (τ x)
        rw [hanti]
        linarith [not_le.1 h]⟩
      exact (hP' ▸ h1 : τ x ∈ (∅ : Set F))
  | succ n ih =>
    intro φ hφ hanti hreg hne S hS hSc hP
    by_cases hS' : S.card ≤ n
    · exact ih φ hφ hanti hreg hne S hS' hSc hP
    have hcard : S.card = n + 1 := le_antisymm hS (Nat.lt_of_not_le hS')
    by_cases hmeet : ∃ C₁ ∈ S, ∃ C₂ ∈ S, C₁ ≠ C₂ ∧ (C₁ ∩ C₂).Nonempty
    · -- two members of the cover meet: their union is connected
      obtain ⟨C₁, hC₁, C₂, hC₂, hC₁₂, hC₁₂'⟩ := hmeet
      have hC₂mem : C₂ ∈ S.erase C₁ := Finset.mem_erase.2 ⟨hC₁₂.symm, hC₂⟩
      refine ih φ hφ hanti hreg hne (insert (C₁ ∪ C₂) ((S.erase C₁).erase C₂)) ?_ ?_ ?_
      · have h1 : ((S.erase C₁).erase C₂).card + 1 = (S.erase C₁).card :=
          Finset.card_erase_add_one hC₂mem
        have h2 : (S.erase C₁).card + 1 = S.card := Finset.card_erase_add_one hC₁
        have h3 := Finset.card_insert_le (C₁ ∪ C₂) ((S.erase C₁).erase C₂)
        omega
      · intro C hC
        rcases Finset.mem_insert.1 hC with rfl | hC
        · exact ⟨(hSc C₁ hC₁).1.union (hSc C₂ hC₂).1,
            (hSc C₁ hC₁).2.union hC₁₂' (hSc C₂ hC₂).2⟩
        · exact hSc C (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hC))
      · rw [hP]
        ext x
        simp only [mem_iUnion, exists_prop, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨C, hC, hx⟩
          by_cases h1 : C = C₁
          · exact ⟨C₁ ∪ C₂, Or.inl rfl, Or.inl (h1 ▸ hx)⟩
          · by_cases h2 : C = C₂
            · exact ⟨C₁ ∪ C₂, Or.inl rfl, Or.inr (h2 ▸ hx)⟩
            · exact ⟨C, Or.inr ⟨h2, h1, hC⟩, hx⟩
        · rintro ⟨C, rfl | ⟨-, -, hC⟩, hx⟩
          · rcases hx with hx | hx
            · exact ⟨C₁, hC₁, hx⟩
            · exact ⟨C₂, hC₂, hx⟩
          · exact ⟨C, hC, hx⟩
    · -- the members of the cover are pairwise disjoint
      have hdisj : ∀ C₁ ∈ S, ∀ C₂ ∈ S, C₁ ≠ C₂ → ∀ x, x ∈ C₁ → x ∉ C₂ :=
        fun C₁ h1 C₂ h2 hne x hx1 hx2 => hmeet ⟨C₁, h1, C₂, h2, hne, x, hx1, hx2⟩
      have hmemP : ∀ C ∈ S, ∀ x ∈ C, x ∈ K ∧ 0 ≤ φ x := by
        intro C hC x hx
        have h1 : x ∈ K ∩ {x | 0 ≤ φ x} := by
          rw [hP]
          exact mem_iUnion₂.2 ⟨C, hC, hx⟩
        exact h1
      by_cases hτmeet : ∃ C ∈ S, ∃ C' ∈ S, C' ≠ C ∧ (C ∩ τ ⁻¹' C').Nonempty
      · -- a member `C` meets the image of another member `C'`: exchange the signs on `C`
        obtain ⟨C, hC, C', hC', hCC', y, hyC, hyC'⟩ := hτmeet
        have hC'mem : C' ∈ S.erase C := Finset.mem_erase.2 ⟨hCC', hC'⟩
        have hA' : IsClosed (⋃ D ∈ S.erase C, D) :=
          isClosed_biUnion_finset fun D hD => (hSc D (Finset.mem_of_mem_erase hD)).1
        have hd : Disjoint C (⋃ D ∈ S.erase C, D) := by
          rw [Set.disjoint_left]
          intro x hx hx'
          obtain ⟨D, hD, hxD⟩ := mem_iUnion₂.1 hx'
          exact hdisj C hC D (Finset.mem_of_mem_erase hD) (Finset.ne_of_mem_erase hD).symm x hx hxD
        have hAA' : C ∪ ⋃ D ∈ S.erase C, D = K ∩ {x | 0 ≤ φ x} := by
          rw [hP]
          ext x
          simp only [mem_union, mem_iUnion, exists_prop, Finset.mem_erase]
          constructor
          · rintro (hx | ⟨D, ⟨-, hD⟩, hx⟩)
            · exact ⟨C, hC, hx⟩
            · exact ⟨D, hD, hx⟩
          · rintro ⟨D, hD, hx⟩
            by_cases h : D = C
            · exact Or.inl (h ▸ hx)
            · exact Or.inr ⟨D, ⟨h, hD⟩, hx⟩
        obtain ⟨ψ₁, hψ₁, hψ₁τ, hψ₁reg, hψ₁zero, hψ₁fr, hψ₁P⟩ :=
          exists_contMDiff_antiInvariant_flip hτ hinv hφ hanti hKτ hreg hC₀ hfr hC₀K hne
            (hSc C hC).1 hA' hd hAA'
        have hne₁ : ∀ x ∈ C₀, ψ₁ x ≠ 0 := fun x hx h0 => hne x hx (hψ₁zero x (hC₀K hx) h0)
        have hτC : IsClosed (τ ⁻¹' C) ∧ IsConnected (τ ⁻¹' C) := by
          refine ⟨(hSc C hC).1.preimage hτ.continuous, ?_⟩
          rw [← Set.image_eq_preimage_of_inverse hinv hinv]
          exact (hSc C hC).2.image τ hτ.continuous.continuousOn
        obtain ⟨ψ, hψ, hψτ, hψreg, hψzero, hψfr, hψc⟩ := ih ψ₁ hψ₁ hψ₁τ hψ₁reg hne₁
          (insert (τ ⁻¹' C ∪ C') ((S.erase C).erase C')) (by
            have h1 : ((S.erase C).erase C').card + 1 = (S.erase C).card :=
              Finset.card_erase_add_one hC'mem
            have h2 : (S.erase C).card + 1 = S.card := Finset.card_erase_add_one hC
            have h3 := Finset.card_insert_le (τ ⁻¹' C ∪ C') ((S.erase C).erase C')
            omega) (by
            intro D hD
            rcases Finset.mem_insert.1 hD with rfl | hD
            · refine ⟨hτC.1.union (hSc C' hC').1, hτC.2.union ⟨τ y, ?_, hyC'⟩ (hSc C' hC').2⟩
              show τ (τ y) ∈ C
              rw [hinv]
              exact hyC
            · exact hSc D (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hD))) (by
            rw [hψ₁P]
            ext x
            simp only [mem_union, mem_iUnion, exists_prop, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro (⟨D, ⟨hDC, hD⟩, hx⟩ | hx)
              · by_cases h : D = C'
                · exact ⟨τ ⁻¹' C ∪ C', Or.inl rfl, Or.inr (h ▸ hx)⟩
                · exact ⟨D, Or.inr ⟨h, hDC, hD⟩, hx⟩
              · exact ⟨τ ⁻¹' C ∪ C', Or.inl rfl, Or.inl hx⟩
            · rintro ⟨D, rfl | ⟨-, hDC, hD⟩, hx⟩
              · rcases hx with hx | hx
                · exact Or.inr hx
                · exact Or.inl ⟨C', ⟨hCC', hC'⟩, hx⟩
              · exact Or.inl ⟨D, ⟨hDC, hD⟩, hx⟩)
        refine ⟨ψ, hψ, hψτ, hψreg, fun x hx h0 => hψ₁zero x hx (hψzero x hx h0), ?_, hψc⟩
        filter_upwards [hψfr, hψ₁fr] with x h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact Or.inl (h1.trans h2)
        · exact Or.inr (h1.trans h2)
        · exact Or.inr (by rw [h1, h2])
        · exact Or.inl (by rw [h1, h2, neg_neg])
      · -- no member meets the image of another: by the hypothesis on `K`, there is one member
        have hS1 : S.card = 1 := by
          by_contra hne1
          have h2 : 1 < S.card := by omega
          obtain ⟨D₀, hD₀, D₁, hD₁, hD₀₁⟩ := Finset.one_lt_card.1 h2
          have hcl : IsClosed (⋃ D ∈ S.erase D₀, D) :=
            isClosed_biUnion_finset fun D hD => (hSc D (Finset.mem_of_mem_erase hD)).1
          have hUcl : IsClosed (D₀ ∪ τ ⁻¹' D₀) :=
            (hSc D₀ hD₀).1.union ((hSc D₀ hD₀).1.preimage hτ.continuous)
          have hVcl : IsClosed ((⋃ D ∈ S.erase D₀, D) ∪ τ ⁻¹' ⋃ D ∈ S.erase D₀, D) :=
            hcl.union (hcl.preimage hτ.continuous)
          have hτinv : ∀ T : Set F, ∀ x ∈ T ∪ τ ⁻¹' T, τ x ∈ T ∪ τ ⁻¹' T := by
            rintro T x (hx | hx)
            · right
              show τ (τ x) ∈ T
              rwa [hinv]
            · exact Or.inl hx
          have hsubK : ∀ T : Set F, T ⊆ K → T ∪ τ ⁻¹' T ⊆ K := by
            rintro T hT x (hx | hx)
            · exact hT hx
            · have h1 := hKτ _ (hT hx)
              rwa [hinv] at h1
          have hmem : ∀ x, x ∈ K ∩ {x | 0 ≤ φ x} →
              x ∈ D₀ ∨ x ∈ ⋃ D ∈ S.erase D₀, D := by
            intro x hx
            rw [hP] at hx
            obtain ⟨D, hD, hxD⟩ := mem_iUnion₂.1 hx
            by_cases h : D = D₀
            · exact Or.inl (h ▸ hxD)
            · exact Or.inr (mem_iUnion₂.2 ⟨D, Finset.mem_erase.2 ⟨h, hD⟩, hxD⟩)
          have hKUV : (D₀ ∪ τ ⁻¹' D₀) ∪
              ((⋃ D ∈ S.erase D₀, D) ∪ τ ⁻¹' ⋃ D ∈ S.erase D₀, D) = K := by
            refine Subset.antisymm (union_subset (hsubK _ fun x hx => (hmemP D₀ hD₀ x hx).1)
              (hsubK _ fun x hx => ?_)) fun x hx => ?_
            · obtain ⟨D, hD, hxD⟩ := mem_iUnion₂.1 hx
              exact (hmemP D (Finset.mem_of_mem_erase hD) x hxD).1
            · by_cases h : 0 ≤ φ x
              · rcases hmem x ⟨hx, h⟩ with h1 | h1
                · exact Or.inl (Or.inl h1)
                · exact Or.inr (Or.inl h1)
              · have h1 : τ x ∈ K ∩ {x | 0 ≤ φ x} := ⟨hKτ x hx, by
                  show 0 ≤ φ (τ x)
                  rw [hanti]
                  linarith [not_le.1 h]⟩
                rcases hmem (τ x) h1 with h1 | h1
                · exact Or.inl (Or.inr h1)
                · exact Or.inr (Or.inr h1)
          have hUne : (D₀ ∪ τ ⁻¹' D₀).Nonempty := by
            obtain ⟨y, hy⟩ := (hSc D₀ hD₀).2.nonempty
            exact ⟨y, Or.inl hy⟩
          have hVne : ((⋃ D ∈ S.erase D₀, D) ∪ τ ⁻¹' ⋃ D ∈ S.erase D₀, D).Nonempty := by
            obtain ⟨y, hy⟩ := (hSc D₁ hD₁).2.nonempty
            exact ⟨y, Or.inl (mem_iUnion₂.2 ⟨D₁, Finset.mem_erase.2 ⟨hD₀₁.symm, hD₁⟩, hy⟩)⟩
          obtain ⟨x, hxU, hxV⟩ := hKq _ _ hUcl hVcl (hτinv _) (hτinv _) hKUV hUne hVne
          rcases hxU with hxU | hxU <;> rcases hxV with hxV | hxV
          · obtain ⟨D, hD, hxD⟩ := mem_iUnion₂.1 hxV
            exact hdisj D₀ hD₀ D (Finset.mem_of_mem_erase hD) (Finset.ne_of_mem_erase hD).symm x
              hxU hxD
          · obtain ⟨D, hD, hxD⟩ := mem_iUnion₂.1 hxV
            exact hτmeet ⟨D₀, hD₀, D, Finset.mem_of_mem_erase hD, Finset.ne_of_mem_erase hD, x,
              hxU, hxD⟩
          · obtain ⟨D, hD, hxD⟩ := mem_iUnion₂.1 hxV
            exact hτmeet ⟨D, Finset.mem_of_mem_erase hD, D₀, hD₀,
              (Finset.ne_of_mem_erase hD).symm, x, hxD, hxU⟩
          · obtain ⟨D, hD, hxD⟩ := mem_iUnion₂.1 hxV
            exact hdisj D₀ hD₀ D (Finset.mem_of_mem_erase hD) (Finset.ne_of_mem_erase hD).symm
              (τ x) hxU hxD
        obtain ⟨C, rfl⟩ := Finset.card_eq_one.1 hS1
        refine ⟨φ, hφ, hanti, hreg, fun _ _ h => h, Eventually.of_forall fun x => Or.inl rfl, ?_⟩
        have hPC : K ∩ {x | 0 ≤ φ x} = C := by simpa using hP
        rw [hPC]
        exact (hSc C (Finset.mem_singleton_self C)).2

/-- **A connected fundamental domain.**  Let `τ` be a smooth involution of a σ-compact Hausdorff
manifold, `K` a nonempty invariant set that is not the union of two disjoint nonempty closed
invariant sets (as is every connected `K`), and `φ` a smooth function with `φ ∘ τ = -φ` whose
zeros in `K` are regular and which does not vanish on a closed subset `C₀` of `K` containing the
frontier of `K`.  If the positive part `K ∩ {φ ≥ 0}` is a finite union of closed connected sets,
there is a smooth function `ψ` with `ψ ∘ τ = -ψ` whose positive part `K ∩ {ψ ≥ 0}` is connected:
its zeros in `K` are regular and are zeros of `φ`, and `ψ = ± φ` near `C₀`.  The set `K` is the
union of the positive part of `ψ` and of its image, which meet in the zeros of `ψ`
(`Manifold.inter_nonneg_union_preimage_of_antiInvariant`). -/
theorem exists_contMDiff_antiInvariant_isConnected {τ : F → F} (hτ : ContMDiff I I ∞ τ)
    (hinv : ∀ x, τ (τ x) = x) {φ : F → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hanti : ∀ x, φ (τ x) = -φ x) {K C₀ : Set F} (hKne : K.Nonempty)
    (hKq : ∀ A B : Set F, IsClosed A → IsClosed B → (∀ x ∈ A, τ x ∈ A) → (∀ x ∈ B, τ x ∈ B) →
      A ∪ B = K → A.Nonempty → B.Nonempty → (A ∩ B).Nonempty)
    (hKτ : ∀ x ∈ K, τ x ∈ K) (hreg : ∀ x ∈ K, φ x = 0 → mfderiv I 𝓘(ℝ, ℝ) φ x ≠ 0)
    (hC₀ : IsClosed C₀) (hfr : frontier K ⊆ C₀) (hC₀K : C₀ ⊆ K) (hne : ∀ x ∈ C₀, φ x ≠ 0)
    (hfin : ∃ S : Finset (Set F), (∀ C ∈ S, IsClosed C ∧ IsConnected C) ∧
      K ∩ {x | 0 ≤ φ x} = ⋃ C ∈ S, C) :
    ∃ ψ : F → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ ∧ (∀ x, ψ (τ x) = -ψ x) ∧
      (∀ x ∈ K, ψ x = 0 → mfderiv I 𝓘(ℝ, ℝ) ψ x ≠ 0) ∧ (∀ x ∈ K, ψ x = 0 → φ x = 0) ∧
      (∀ᶠ x in 𝓝ˢ C₀, ψ x = φ x ∨ ψ x = -φ x) ∧ IsConnected (K ∩ {x | 0 ≤ ψ x}) := by
  obtain ⟨S, hS, hP⟩ := hfin
  exact exists_contMDiff_antiInvariant_isConnected_aux hτ hinv hKne hKq hKτ hC₀ hfr hC₀K S.card φ
    hφ hanti hreg hne S le_rfl hS hP

/-- **A connected fundamental domain**, for a positive part that is the image of a compact space
with finitely many connected components, such as a compact manifold with boundary. -/
theorem exists_contMDiff_antiInvariant_isConnected_of_range {τ : F → F}
    (hτ : ContMDiff I I ∞ τ) (hinv : ∀ x, τ (τ x) = x) {φ : F → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hanti : ∀ x, φ (τ x) = -φ x) {K C₀ : Set F}
    (hKne : K.Nonempty)
    (hKq : ∀ A B : Set F, IsClosed A → IsClosed B → (∀ x ∈ A, τ x ∈ A) → (∀ x ∈ B, τ x ∈ B) →
      A ∪ B = K → A.Nonempty → B.Nonempty → (A ∩ B).Nonempty)
    (hKτ : ∀ x ∈ K, τ x ∈ K) (hreg : ∀ x ∈ K, φ x = 0 → mfderiv I 𝓘(ℝ, ℝ) φ x ≠ 0)
    (hC₀ : IsClosed C₀) (hfr : frontier K ⊆ C₀) (hC₀K : C₀ ⊆ K) (hne : ∀ x ∈ C₀, φ x ≠ 0)
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [Finite (ConnectedComponents X)]
    {j : X → F} (hj : Continuous j) (hP : K ∩ {x | 0 ≤ φ x} = range j) :
    ∃ ψ : F → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ ∧ (∀ x, ψ (τ x) = -ψ x) ∧
      (∀ x ∈ K, ψ x = 0 → mfderiv I 𝓘(ℝ, ℝ) ψ x ≠ 0) ∧ (∀ x ∈ K, ψ x = 0 → φ x = 0) ∧
      (∀ᶠ x in 𝓝ˢ C₀, ψ x = φ x ∨ ψ x = -φ x) ∧ IsConnected (K ∩ {x | 0 ≤ ψ x}) := by
  obtain ⟨S, hS, hr⟩ := exists_finset_isClosed_isConnected_range hj
  exact exists_contMDiff_antiInvariant_isConnected hτ hinv hφ hanti hKne hKq hKτ hreg hC₀ hfr
    hC₀K hne ⟨S, hS, hP.trans hr⟩

end Manifold
