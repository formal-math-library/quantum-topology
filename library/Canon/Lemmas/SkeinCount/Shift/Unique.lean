/-
The numbers of points of a slightly shifted curve on the chain of a brane are determined.
-/
import Canon.Lemmas.SkeinCount.Linking.Radial
import Canon.Lemmas.SkeinCount.Linking.Unique
import Canon.Lemmas.SkeinCount.Shift.Generic

/-!
# The numbers of a shifted curve are determined

A curve transverse to a brane has slight shifts along `Jν` that are transverse to the four-chain,
and all of them have the same numbers of points on its parts.  These are the numbers
`SkeinsOnBranes.NodalMap.shiftNumber`, from which the linking numbers are made.

## Main results

* `SkeinsOnBranes.BraneFamily.IsTransverse.existsUnique_isShiftNumber`: the numbers are determined.
* `SkeinsOnBranes.BraneFamily.IsTransverse.eventually_chainCount_eq`: all slight shifts have them.
* `SkeinsOnBranes.BraneFamily.Film.IsBoundaryNumber.eventually_chainCount_add_eq`: the linking
  numbers with a brane.
* `SkeinsOnBranes.NodalMap.IsTransverse.eventually_chainCount_eq`: those with a radial brane.
-/

open scoped Manifold Topology ContDiff
open Filter Set

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X]
  [SigmaCompactSpace X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] {u : NodalMap E X}
  {K : Set u.carrier} {Φ : ℝ × u.carrier → X}

namespace BraneFamily.IsTransverse

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {σ : P → SymplecticForm 𝓘(ℝ, E) X}
  {B : BraneFamily σ IM M} {s : P} {c : B.Chain → ConnectedComponents M}

/-- All slight shifts of a transverse curve have the same numbers of points on the chain. -/
theorem exists_forall_eventually_chainCount_eq (h : B.IsTransverse s u)
    (hc : IsLocallyConstant c) :
    ∃ N, ∀ K Φ, u.IsShift B s K Φ → ∀ᶠ t in 𝓝[>] (0 : ℝ),
      Manifold.Transverse (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, E) (fun p => Φ (t, p)) (B.chainMap s) →
        u.chainCount B s c (fun p => Φ (t, p)) = N := by
  obtain ⟨Ψ, hΨ, hΨt⟩ := h.exists_isShift_transverse univ_mem
  obtain ⟨δ, hδ, hΨδ⟩ := h.exists_forall_chainCount_eq hΨ hΨ hc
  obtain ⟨t₀, ht₀, hδ₀⟩ := (hΨt.and_eventually (Ioo_mem_nhdsGT hδ)).exists
  refine ⟨u.chainCount B s c fun p => Ψ (t₀, p), fun K Φ hΦ => ?_⟩
  obtain ⟨ε, hε, hΦε⟩ := h.exists_forall_chainCount_eq hΦ hΨ hc
  obtain ⟨t₁, ht₁, hε₁, hδ₁⟩ := (hΨt.and_eventually
    (inter_mem (Ioo_mem_nhdsGT hε) (Ioo_mem_nhdsGT hδ))).exists
  filter_upwards [Ioo_mem_nhdsGT hε] with t ht hΦt
  exact (hΦε t ht t₁ hε₁ hΦt ht₁).trans (hΨδ t₁ hδ₁ t₀ hδ₀ ht₁ ht₀)

/-- **The numbers of a shifted curve are determined**, if the curve is transverse to the brane. -/
theorem existsUnique_isShiftNumber (h : B.IsTransverse s u) (hc : IsLocallyConstant c) :
    ∃! N, u.IsShiftNumber B s c N := by
  obtain ⟨N, hN⟩ := h.exists_forall_eventually_chainCount_eq hc
  refine ⟨N, ⟨univ, univ_mem, hN univ⟩, fun N' ⟨K, hK, hN'⟩ => ?_⟩
  obtain ⟨Φ, hΦ, hΦt⟩ := h.exists_isShift_transverse hK
  obtain ⟨t, ht, h₁, h₂⟩ := (hΦt.and_eventually ((hN' Φ hΦ).and (hN K Φ hΦ))).exists
  exact (h₁ ht).symm.trans (h₂ ht)

/-- **The numbers `u_{Jν} · C_j` of a transverse curve** are those of all its slight shifts along
`Jν` that are transverse to the chain. -/
theorem eventually_chainCount_eq (h : B.IsTransverse s u) (hc : IsLocallyConstant c)
    (hΦ : u.IsShift B s K Φ) : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      Manifold.Transverse (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, E) (fun p => Φ (t, p)) (B.chainMap s) →
        u.chainCount B s c (fun p => Φ (t, p)) = u.shiftNumber B s c := by
  obtain ⟨N, hN⟩ := h.exists_forall_eventually_chainCount_eq hc
  have h' := h.existsUnique_isShiftNumber hc
  rw [show u.shiftNumber B s c = h'.choose from dif_pos h',
    h'.unique h'.choose_spec.1 ⟨univ, univ_mem, hN univ⟩]
  exact hN K Φ hΦ

end BraneFamily.IsTransverse

/-- **The linking numbers of a transverse curve with a brane** are the sums of the numbers of points
on the parts of the chain of any slight shift along `Jν` that is transverse to the chain, and of the
intersection numbers of its boundary with the film. -/
theorem BraneFamily.Film.IsBoundaryNumber.eventually_chainCount_add_eq [T2Space M] [IM.Boundaryless]
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {σ : P → SymplecticForm 𝓘(ℝ, E) X}
    {B : BraneFamily σ IM M} {s : P} {φ : B.Film} {N : ConnectedComponents M →₀ ℤ}
    (hN : φ.IsBoundaryNumber s u N) (h : B.IsTransverse s u) (hΦ : u.IsShift B s K Φ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      Manifold.Transverse (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, E) (fun p => Φ (t, p)) (B.chainMap s) →
        u.chainCount B s φ.chainComponent (fun p => Φ (t, p)) + N = φ.linkingNumber s u := by
  rw [linkingNumber_eq hN]
  exact (h.eventually_chainCount_eq φ.chainComponent.isLocallyConstant hΦ).mono fun t ht hΦt =>
    congrArg (· + N) (ht hΦt)

namespace NodalMap.IsTransverse

variable {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : RadialBraneFamily σ IM M} {s : ℝ}

/-- **The linking numbers of a transverse curve with a radial brane** are the numbers of points on
the parts of the chain of all slight shifts along `Jν` that are transverse to the chain. -/
theorem eventually_chainCount_eq (h : u.IsTransverse B.toBraneFamily s)
    (hΦ : u.IsShift B.toBraneFamily s K Φ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      Manifold.Transverse (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, E) (fun p => Φ (t, p)) (B.chainMap s) →
        u.chainCount B.toBraneFamily s B.chainComponent (fun p => Φ (t, p)) = u.linkingNumber B s :=
  ((B.isTransverse_iff s u).2 h).eventually_chainCount_eq B.chainComponent.isLocallyConstant hΦ

/-- **There are such shifts** in each neighbourhood of the boundary. -/
theorem exists_isShift (h : u.IsTransverse B.toBraneFamily s)
    (hK : K ∈ 𝓝ˢ ((𝓡∂ 2).boundary u.carrier)) :
    ∃ Φ, u.IsShift B.toBraneFamily s K Φ ∧ ∃ᶠ t in 𝓝[>] (0 : ℝ),
      Manifold.Transverse (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, E) (fun p => Φ (t, p)) (B.chainMap s) ∧
        u.chainCount B.toBraneFamily s B.chainComponent (fun p => Φ (t, p)) =
          u.linkingNumber B s := by
  obtain ⟨Φ, hΦ, hΦt⟩ := ((B.isTransverse_iff s u).2 h).exists_isShift_transverse hK
  exact ⟨Φ, hΦ, (hΦt.and_eventually (h.eventually_chainCount_eq hΦ)).mono fun t ht =>
    ⟨ht.1, ht.2 ht.1⟩⟩

end NodalMap.IsTransverse

end SkeinsOnBranes
