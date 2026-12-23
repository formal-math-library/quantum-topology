/-
The first homology of a finite regular covering of a compact surface.
-/
import Canon.Lemmas.Bordism.Covering.Bordism
import Canon.Lemmas.Bordism.CoveringEuler
import Canon.Lemmas.Surface.BordismModel
import Canon.Lemmas.Surface.FirstHomology
import Canon.Lemmas.Surface.KernelCovering
import Canon.Lemmas.Surface.TypeGenus
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# The first homology of a finite regular covering of a compact surface

Let `S` be a compact orientable surface of genus `g` with `n` boundary circles and `β` a
homomorphism of its fundamental group onto a finite group `Q` with `m` elements.  The kernel of
`β` is the fundamental group of a connected covering `E` of `S` with group `Q`
(`Surface.IsOfType.exists_covering_mulEquiv_ker`); `E` is a compact orientable surface whose
Euler characteristic is `m` times that of `S`, and it has boundary exactly when `S` has.  So the
abelianisation of the kernel is free of rank `m (2 g + n - 2) + 1` if `n > 0` and
`m (2 g - 2) + 2` if `n = 0`.

* `TopManifold.apply_mem_boundary_iff_of_isLocalHomeomorph`: local homeomorphisms preserve
  boundary points.
* `BordismB.isOfType_carrier_endCount`, `BordismB.genus_eq_and_endCount_eq_of_isOfType`: the
  type of a connected two-dimensional bordism.
* `Surface.IsOfType.eq_zero_iff_of_isQuotientCoveringMap`: a covering of a surface has boundary
  circles exactly when the surface has.
* `Surface.IsOfType.exists_addEquiv_abelianization_ker`: the abelianised kernel is free, of
  the rank that the Euler characteristic of the covering gives.
-/

open scoped Manifold ContDiff

namespace TopManifold

variable {n : ℕ} [NeZero n] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A local homeomorphism carries boundary points to boundary points and the other points to
points off the boundary. -/
theorem apply_mem_boundary_iff_of_isLocalHomeomorph {f : X → Y} (hf : IsLocalHomeomorph f)
    (x : X) : f x ∈ boundary n Y ↔ x ∈ boundary n X := by
  obtain ⟨ψ, hx, rfl⟩ := hf x
  constructor
  · rintro ⟨Φ, hΦ, h0⟩
    exact ⟨ψ.trans Φ, by simpa [OpenPartialHomeomorph.trans_source] using ⟨hx, hΦ⟩,
      by simpa using h0⟩
  · rintro ⟨Φ, hΦ, h0⟩
    refine ⟨ψ.symm.trans Φ, ?_, ?_⟩
    · rw [OpenPartialHomeomorph.trans_source]
      exact ⟨ψ.map_source hx, by simpa [ψ.left_inv hx] using hΦ⟩
    · simpa [ψ.left_inv hx] using h0

/-- The boundary of the total space of a surjective local homeomorphism is empty exactly when
the boundary of the base is. -/
theorem boundary_eq_empty_iff_of_isLocalHomeomorph {f : X → Y} (hf : IsLocalHomeomorph f)
    (hs : Function.Surjective f) : boundary n X = ∅ ↔ boundary n Y = ∅ := by
  simp only [Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h y hy
    obtain ⟨x, rfl⟩ := hs y
    exact h x ((apply_mem_boundary_iff_of_isLocalHomeomorph hf x).1 hy)
  · intro h x hx
    exact h (f x) ((apply_mem_boundary_iff_of_isLocalHomeomorph hf x).2 hx)

end TopManifold

namespace BordismB

variable {M N : ClosedOrientedManifold 1}

/-- A connected two-dimensional bordism is a compact orientable surface, of the genus of its
component, with as many boundary circles as its component has end circles. -/
theorem isOfType_carrier_endCount (W : BordismB M N) [ConnectedSpace W.carrier]
    (c : ConnectedComponents W.carrier) :
    Surface.IsOfType W.carrier (genus W c) (endCount W c) 0 := by
  rw [endCount_of_connectedSpace]
  exact isOfType_carrier_of_connectedSpace W c

/-- A connected two-dimensional bordism whose carrier is a surface of type `(g, n, 0)` has genus
`g` and `n` end circles. -/
theorem genus_eq_and_endCount_eq_of_isOfType (W : BordismB M N) [ConnectedSpace W.carrier]
    (c : ConnectedComponents W.carrier) {g n : ℕ} (h : Surface.IsOfType W.carrier g n 0) :
    genus W c = g ∧ endCount W c = n := by
  have hfib : (ConnectedComponents.mk ⁻¹' {c} : Set W.carrier) = Set.univ :=
    Set.eq_univ_of_forall fun y => Subsingleton.elim _ _
  refine ⟨(isOfType_carrier_endCount W c).genus_unique h, ?_⟩
  exact (endCount_eq_of_isOfType W c
    (h.of_homeomorph ((Homeomorph.setCongr hfib).trans (Homeomorph.Set.univ _)).symm)).symm

end BordismB

namespace Surface.IsOfType

open BordismB

/-- A quotient covering map for a finite group between compact surfaces of types `(g', n', 0)`
and `(g, n, 0)`: the total space has no boundary circle exactly when the base has none. -/
theorem eq_zero_iff_of_isQuotientCoveringMap {E S : Type*} [TopologicalSpace E]
    [TopologicalSpace S] {Q : Type*} [Group Q] [MulAction Q E] {q : E → S}
    (hq : IsQuotientCoveringMap q Q) {g g' n n' : ℕ} (hE : IsOfType E g' n' 0)
    (hS : IsOfType S g n 0) : n' = 0 ↔ n = 0 := by
  rw [← hE.topManifold_boundary_eq_empty_iff, ← hS.topManifold_boundary_eq_empty_iff]
  exact TopManifold.boundary_eq_empty_iff_of_isLocalHomeomorph
    hq.isCoveringMap.isLocalHomeomorph hq.surjective

/-- **The first homology of a finite regular covering of a compact surface.**  Let `S` be a
surface of type `(g, n, 0)` and `β` a homomorphism of its fundamental group onto a finite group
`Q` with `m` elements.  Then the abelianisation of the kernel of `β`, the first homology of the
connected covering of `S` with group `Q`, is free of rank `r`, where `r = m (2 g + n - 2) + 1`
if `n > 0` and `r = m (2 g - 2) + 2` if `n = 0`: the surface is homeomorphic to a
two-dimensional bordism (`Surface.IsOfType.exists_bordism`), its covering is a bordism
(`BordismB.exists_bordism_of_isQuotientCoveringMap`), hence a surface whose Euler characteristic
is `m` times that of `S` (`BordismB.sum_euler_of_covering`), with boundary exactly when `S` has
boundary, and the first homology of a surface of type `(g', n', 0)` is free of rank
`2 g' + n' - 1` if `n' > 0` and `2 g'` if `n' = 0`
(`Surface.IsOfType.exists_addEquiv_abelianization`). -/
theorem exists_addEquiv_abelianization_ker {S : Type} [TopologicalSpace S] {g n : ℕ}
    (hS : IsOfType S g n 0) (x : S) {Q : Type} [Group Q] [Finite Q]
    (β : FundamentalGroup S x →* Q) (hβ : Function.Surjective β) :
    ∃ r : ℕ, Nonempty (Additive (Abelianization β.ker) ≃+ (Fin r → ℤ)) ∧
      (0 < n → r + 2 * Nat.card Q = Nat.card Q * (2 * g + n) + 1) ∧
      (n = 0 → r + 2 * Nat.card Q = 2 * g * Nat.card Q + 2) := by
  obtain ⟨E, tE, aE, q, hq, e, -, φ, hE, -⟩ := hS.exists_covering_mulEquiv_ker x β hβ
  -- a bordism model of the surface and of its covering
  obtain ⟨N, W, ⟨h⟩⟩ := hS.exists_bordism
  have hp : IsQuotientCoveringMap (h.symm ∘ q) Q := hq.homeomorph_comp h.symm
  obtain ⟨M', N', W', ε, pM, pN, hdiff, -, hin, hout⟩ :=
    exists_bordism_of_isQuotientCoveringMap W hp
  have hSc := hS.connectedSpace
  have hWc : ConnectedSpace W.carrier := h.symm.surjective.connectedSpace h.symm.continuous
  have hEc : ConnectedSpace E := inferInstance
  have hW'c : ConnectedSpace W'.carrier := ε.symm.surjective.connectedSpace ε.symm.continuous
  obtain ⟨w₀⟩ : Nonempty W.carrier := inferInstance
  obtain ⟨w₀'⟩ : Nonempty W'.carrier := inferInstance
  have hU : Unique (ConnectedComponents W.carrier) :=
    ⟨⟨ConnectedComponents.mk w₀⟩, fun c => Subsingleton.elim _ _⟩
  have hU' : Unique (ConnectedComponents W'.carrier) :=
    ⟨⟨ConnectedComponents.mk w₀'⟩, fun c => Subsingleton.elim _ _⟩
  -- the types of the two bordisms
  obtain ⟨hg, hn⟩ := genus_eq_and_endCount_eq_of_isOfType W default (hS.of_homeomorph h.symm)
  have hE' : IsOfType E (genus W' default) (endCount W' default) 0 :=
    (isOfType_carrier_endCount W' default).of_homeomorph ε
  -- the Euler characteristic is multiplicative
  have hm : ∀ y, Nat.card (((h.symm ∘ q) ∘ ε) ⁻¹' {y}) = Nat.card Q := by
    intro y
    obtain ⟨e₀, he₀⟩ := hp.surjective y
    have e₁ : ↥(((h.symm ∘ q) ∘ ε) ⁻¹' {y}) ≃ ↥((h.symm ∘ q) ⁻¹' {y}) :=
      ε.toEquiv.subtypeEquiv fun a => Iff.rfl
    exact (Nat.card_congr e₁).trans (Nat.card_congr (hp.fiberEquivGroup ⟨e₀, he₀⟩))
  have hEuler := sum_euler_of_covering W W' ((h.symm ∘ q) ∘ ε) hdiff hm pM pN hin hout
  rw [finsum_unique, finsum_unique, hg, hn] at hEuler
  -- boundary circles
  have h0 : endCount W' default = 0 ↔ n = 0 := eq_zero_iff_of_isQuotientCoveringMap hq hE' hS
  -- the first homology of the covering
  obtain ⟨r, ⟨ψ⟩, hr1, hr2⟩ := hE'.exists_addEquiv_abelianization e.1
  refine ⟨r, ⟨(MulEquiv.toAdditive (MulEquiv.abelianizationCongr φ.symm)).trans ψ⟩,
    ?_, ?_⟩
  · intro hpos
    have hpos' : 0 < endCount W' default := Nat.pos_of_ne_zero fun h' => hpos.ne' (h0.1 h')
    have h1 := hr1 hpos'
    zify at h1 ⊢
    nlinarith [hEuler]
  · intro hzero
    have h1 := hr2 (h0.2 hzero)
    subst hzero
    rw [h0.2 rfl] at hEuler
    zify at h1 ⊢
    push_cast at hEuler
    linarith [hEuler]

end Surface.IsOfType
