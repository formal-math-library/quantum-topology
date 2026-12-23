/-
Symmetry of the code of a Heegaard diagram under exchanging the two handlebodies.
-/
import Canon.Manifold3.HeegaardCode
import Canon.Lemmas.Manifold.Orientation.EuclideanLinear
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Manifold3.FlatCrossing
import Canon.Lemmas.Manifold3.HeegaardDiagram
import Canon.Lemmas.Manifold3.CliffordChart
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Codes of Heegaard diagrams: exchanging the handlebodies

Turning a Heegaard splitting upside down exchanges the lower and the upper circles of a Heegaard
diagram. The sign of a crossing does not change: the half turn `(x, y, z) ↦ (ε y, ε x, -z)` of
`ℝ³` preserves orientation, exchanges the first two coordinate axes and reverses the third one.

## Main results

* `Manifold3.IsHeegaardDiagram.symm`, `Manifold3.IsHeegaardCrossing.symm`,
  `Manifold3.IsHeegaardCode.symm`: the exchanged diagram, crossing and code.
* `Manifold3.IsHeegaardCode.count_lower`, `Manifold3.IsHeegaardCode.count_upper`: every crossing
  occurs exactly once on the lower circles and exactly once on the upper circles.
* `Manifold3.isHeegaardCrossing_clifford_of_im_eq_zero`,
  `Manifold3.isHeegaardCode_clifford_exp_pi`: the standard diagram of genus one of the 3-sphere
  has one crossing, of sign `1` for the standard orientation of the sphere.
-/

open scoped Manifold ContDiff Real
open Set Module

namespace Manifold3


/-- The matrix of the linear map `(x, y, z) ↦ (c y, c x, -z)`. -/
def crossingSwapMatrix (c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, c, 0; c, 0, 0; 0, 0, -1]

/-- For `c = ±1` the matrix of `(x, y, z) ↦ (c y, c x, -z)` squares to the identity. -/
theorem crossingSwapMatrix_mul_self {c : ℝ} (hc : c * c = 1) :
    crossingSwapMatrix c * crossingSwapMatrix c = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [crossingSwapMatrix, Matrix.mul_apply, Fin.sum_univ_three, hc]

/-- For `c = ±1` the matrix of `(x, y, z) ↦ (c y, c x, -z)` has determinant `1`. -/
theorem det_crossingSwapMatrix {c : ℝ} (hc : c * c = 1) : (crossingSwapMatrix c).det = 1 := by
  rw [crossingSwapMatrix, Matrix.det_fin_three]
  simp [hc]

/-- The linear automorphism `(x, y, z) ↦ (c y, c x, -z)` of `ℝ³`, for `c = ±1`: the half turn
about the line spanned by `(1, c, 0)`. -/
noncomputable def crossingSwap {c : ℝ} (hc : c * c = 1) :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (LinearEquiv.ofInvolutive (Matrix.toEuclideanLin (crossingSwapMatrix c)) (fun v => by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, crossingSwapMatrix_mul_self hc]
    simp)).toContinuousLinearEquiv

/-- The half turn sends `(x, y, z)` to `(c y, c x, -z)`. -/
theorem crossingSwap_apply {c : ℝ} (hc : c * c = 1) (v : EuclideanSpace ℝ (Fin 3)) :
    crossingSwap hc v = !₂[c * v 1, c * v 0, -v 2] := by
  ext i
  fin_cases i <;>
    simp [crossingSwap, crossingSwapMatrix, Matrix.toLpLin_apply, dotProduct,
      Fin.sum_univ_three]

/-- The half turn has determinant `1`. -/
theorem det_crossingSwap {c : ℝ} (hc : c * c = 1) :
    LinearMap.det ((crossingSwap hc).toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) = 1 := by
  have : ((crossingSwap hc).toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) =
      Matrix.toLin (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (crossingSwapMatrix c) := rfl
  rw [this, LinearMap.det_toLin, det_crossingSwapMatrix hc]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- If the lower curve `a` and the upper curve `b` cross with sign `ε`, then, after the two
handlebodies are exchanged, the lower curve `b` and the upper curve `a` cross with the same sign
`ε`, for the same orientation of the manifold. -/
theorem IsHeegaardCrossing.symm {o : Manifold.Orientation I M} {H₁ H₂ : Set M}
    {a b : Circle → M} {s t : Circle} {ε : ℤˣ} (h : IsHeegaardCrossing o H₁ H₂ a b s t ε) :
    IsHeegaardCrossing o H₂ H₁ b a t s ε := by
  obtain ⟨⟨_, g, hsp⟩, hae, hbe, har, hbr, ψ, hψ, hinj, hor, h0a, h0b, hH₁, hH₂, hx, hy⟩ := h
  have hc : (((ε : ℤ) : ℝ)) * (((ε : ℤ) : ℝ)) = 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  have hL : ∀ v, crossingSwap hc v = !₂[((ε : ℤ) : ℝ) * v 1, ((ε : ℤ) : ℝ) * v 0, -v 2] :=
    crossingSwap_apply hc
  have hLs : ContMDiff (𝓡 3) (𝓡 3) ∞ (crossingSwap hc) :=
    ContinuousLinearMap.contMDiff
      (crossingSwap hc : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
  refine ⟨⟨‹_›, g, hsp.symm⟩, hbe, hae, by rwa [inter_comm], by rwa [inter_comm],
    ψ ∘ crossingSwap hc, hψ.comp hLs,
    hinj.comp (crossingSwap hc).injective, fun v => ?_, ?_, ?_, fun v => ?_, fun v => ?_,
    fun x => ?_, fun y => ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (hor _)
      (Manifold.Orientation.euclidean_preserves_of_det_pos _
        (by rw [det_crossingSwap hc]; exact one_pos) v)
      ((hψ.mdifferentiableAt (by simp)))
      (hLs.mdifferentiableAt (by simp))
  · simpa using h0b
  · simpa using h0a
  · rw [Function.comp_apply, hH₂, hL]
    simp
  · rw [Function.comp_apply, hH₁, hL]
    simp
  · obtain ⟨θ, hθ, hs, he⟩ := hy (((ε : ℤ) : ℝ) * x)
    refine ⟨θ, hθ, ?_, ?_⟩
    · have : ((ε : ℤ) : ℝ) * (((ε : ℤ) : ℝ) * x) * θ = x * θ := by
        rw [← mul_assoc, hc, one_mul]
      rwa [this] at hs
    · rw [Function.comp_apply, hL, ← he]
      simp
  · obtain ⟨θ, hθ, hs, he⟩ := hx (((ε : ℤ) : ℝ) * y)
    refine ⟨θ, hθ, hs, ?_⟩
    rw [Function.comp_apply, hL, ← he]
    simp

/-- Exchanging the two handlebodies and the two families of circles of a Heegaard diagram gives
a Heegaard diagram. -/
theorem IsHeegaardDiagram.symm [T2Space M] {g : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M}
    (h : IsHeegaardDiagram g H₁ H₂ α β) : IsHeegaardDiagram g H₂ H₁ β α where
  isHeegaardSplitting := h.isHeegaardSplitting.symm
  lower_isEmbedding := h.upper_isEmbedding
  upper_isEmbedding := h.lower_isEmbedding
  lower_subset j := by
    rw [inter_comm]
    exact h.upper_subset j
  upper_subset i := by
    rw [inter_comm]
    exact h.lower_subset i
  lower_disjoint := h.upper_disjoint
  upper_disjoint := h.lower_disjoint
  lower_bounds := h.upper_bounds
  upper_bounds := h.lower_bounds
  lower_connected := by
    rw [inter_comm]
    exact h.upper_connected
  upper_connected := by
    rw [inter_comm]
    exact h.lower_connected

/-- At a crossing the two curves pass through the same point. -/
theorem IsHeegaardCrossing.eq {o : Manifold.Orientation I M} {H₁ H₂ : Set M}
    {a b : Circle → M} {s t : Circle} {ε : ℤˣ} (h : IsHeegaardCrossing o H₁ H₂ a b s t ε) :
    a s = b t := by
  obtain ⟨-, -, -, -, -, ψ, -, -, -, h0a, h0b, -⟩ := h
  exact h0a.symm.trans h0b

/-- A crossing has a straightening chart: a smooth embedding of `ℝ³` which preserves
orientation, sends the origin to the crossing, the two half spaces to the two handlebodies and
the first two coordinate axes into the two curves, with the directions given by the sign. -/
theorem IsHeegaardCrossing.exists_chart {o : Manifold.Orientation I M} {H₁ H₂ : Set M}
    {a b : Circle → M} {s t : Circle} {ε : ℤˣ} (h : IsHeegaardCrossing o H₁ H₂ a b s t ε) :
    ∃ ψ : EuclideanSpace ℝ (Fin 3) → M,
      ContMDiff (𝓡 3) I ∞ ψ ∧ Function.Injective ψ ∧
      (Manifold.Orientation.euclidean 3).Preserves o ψ ∧
      ψ 0 = a s ∧ ψ 0 = b t ∧
      (∀ v, ψ v ∈ H₁ ↔ v 2 ≤ 0) ∧ (∀ v, ψ v ∈ H₂ ↔ 0 ≤ v 2) ∧
      (∀ x : ℝ, ∃ θ : ℝ, |θ| < π ∧ 0 ≤ x * θ ∧ ψ !₂[x, 0, 0] = a (s * Circle.exp θ)) ∧
      (∀ y : ℝ, ∃ θ : ℝ, |θ| < π ∧ 0 ≤ (ε : ℤ) * y * θ ∧
        ψ !₂[0, y, 0] = b (t * Circle.exp θ)) :=
  h.2.2.2.2.2

/-- A lower circle and an upper circle of a Heegaard diagram cross with sign `ε` at a point as
soon as there is a straightening chart there: the diagram gives the Heegaard splitting and says
that the two circles are simple closed curves on the Heegaard surface. -/
theorem IsHeegaardDiagram.isHeegaardCrossing [T2Space M] {o : Manifold.Orientation I M}
    {g : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M} (hd : IsHeegaardDiagram g H₁ H₂ α β)
    (i j : Fin g) {s t : Circle} {ε : ℤˣ}
    (h : ∃ ψ : EuclideanSpace ℝ (Fin 3) → M,
      ContMDiff (𝓡 3) I ∞ ψ ∧ Function.Injective ψ ∧
      (Manifold.Orientation.euclidean 3).Preserves o ψ ∧
      ψ 0 = α i s ∧ ψ 0 = β j t ∧
      (∀ v, ψ v ∈ H₁ ↔ v 2 ≤ 0) ∧ (∀ v, ψ v ∈ H₂ ↔ 0 ≤ v 2) ∧
      (∀ x : ℝ, ∃ θ : ℝ, |θ| < π ∧ 0 ≤ x * θ ∧ ψ !₂[x, 0, 0] = α i (s * Circle.exp θ)) ∧
      (∀ y : ℝ, ∃ θ : ℝ, |θ| < π ∧ 0 ≤ (ε : ℤ) * y * θ ∧
        ψ !₂[0, y, 0] = β j (t * Circle.exp θ))) :
    IsHeegaardCrossing o H₁ H₂ (α i) (β j) s t ε :=
  ⟨⟨‹_›, g, hd.isHeegaardSplitting⟩, hd.lower_isEmbedding i, hd.upper_isEmbedding j,
    hd.lower_subset i, hd.upper_subset j, h⟩

/-- Exchanging the two handlebodies, the two families of circles and the two families of lists
of a code of a Heegaard diagram gives a code, with the same signs, for the same orientation of
the manifold. -/
theorem IsHeegaardCode.symm [T2Space M] {o : Manifold.Orientation I M} {g : ℕ} {H₁ H₂ : Set M}
    {α β : Fin g → Circle → M} {X : Type*} {lower upper : Fin g → List X} {ε : X → ℤˣ}
    (h : IsHeegaardCode o H₁ H₂ α β lower upper ε) :
    IsHeegaardCode o H₂ H₁ β α upper lower ε := by
  obtain ⟨hd, i, j, s, t, hst, hcr, hinj, hsurj, hlow, hup⟩ := h
  have heq : ∀ x, α (i x) (Circle.exp (s x)) = β (j x) (Circle.exp (t x)) := fun x => (hcr x).eq
  refine ⟨hd.symm, j, i, t, s, fun x => ⟨(hst x).2, (hst x).1⟩, fun x => (hcr x).symm,
    fun x y hxy => hinj x y ?_, fun j₀ i₀ v u huv => ?_, hup, hlow⟩
  · rw [heq, heq, hxy]
  · obtain ⟨x, hx⟩ := hsurj i₀ j₀ u v huv.symm
    exact ⟨x, by rw [← heq, hx, huv]⟩

/-- In a code of a Heegaard diagram every crossing occurs exactly once in the lists of the lower
circles. -/
theorem IsHeegaardCode.count_lower [T2Space M] {o : Manifold.Orientation I M} {g : ℕ}
    {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {X : Type*} [DecidableEq X]
    {lower upper : Fin g → List X} {ε : X → ℤˣ}
    (h : IsHeegaardCode o H₁ H₂ α β lower upper ε) (x : X) :
    (List.ofFn lower).flatten.count x = 1 := by
  obtain ⟨-, i, j, s, t, -, -, -, -, hlow, -⟩ := h
  have hnodup : ∀ i₀, (lower i₀).Nodup := fun i₀ =>
    ((hlow i₀).1.imp (fun h => ne_of_apply_ne s (ne_of_lt h)))
  rw [List.count_flatten, List.map_ofFn, List.sum_ofFn]
  rw [Finset.sum_eq_single (i x)]
  · exact List.count_eq_one_of_mem (hnodup _) (((hlow _).2 x).2 rfl)
  · intro i₀ _ hi
    exact List.count_eq_zero_of_not_mem fun hx => hi (((hlow i₀).2 x).1 hx).symm
  · intro hx
    exact absurd (Finset.mem_univ _) hx

/-- In a code of a Heegaard diagram every crossing occurs exactly once in the lists of the upper
circles. -/
theorem IsHeegaardCode.count_upper [T2Space M] {o : Manifold.Orientation I M} {g : ℕ}
    {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {X : Type*} [DecidableEq X]
    {lower upper : Fin g → List X} {ε : X → ℤˣ}
    (h : IsHeegaardCode o H₁ H₂ α β lower upper ε) (x : X) :
    (List.ofFn upper).flatten.count x = 1 :=
  h.symm.count_lower x

/-- Reversing the direction of the upper curve changes the sign of a crossing. -/
theorem IsHeegaardCrossing.reverse_upper {o : Manifold.Orientation I M} {H₁ H₂ : Set M}
    {a b : Circle → M} {s t : Circle} {ε : ℤˣ} (h : IsHeegaardCrossing o H₁ H₂ a b s t ε) :
    IsHeegaardCrossing o H₁ H₂ a (fun u => b u⁻¹) s t⁻¹ (-ε) := by
  obtain ⟨hsp, hae, hbe, har, hbr, ψ, hψ, hinj, hor, h0a, h0b, hH₁, hH₂, hx, hy⟩ := h
  refine ⟨hsp, hae, hbe.comp (Homeomorph.inv Circle).isEmbedding, har,
    by rintro _ ⟨u, rfl⟩; exact hbr ⟨u⁻¹, rfl⟩,
    ψ, hψ, hinj, hor, h0a, by simpa using h0b, hH₁, hH₂, hx, fun y => ?_⟩
  obtain ⟨θ, hθ, hs, he⟩ := hy y
  refine ⟨-θ, by rwa [abs_neg], ?_, ?_⟩
  · have : (((-ε : ℤˣ) : ℤ) : ℝ) * y * -θ = ((ε : ℤ) : ℝ) * y * θ := by
      push_cast
      ring
    rwa [this]
  · rw [he]
    congr 1
    rw [mul_inv, inv_inv, ← Circle.exp_neg, neg_neg]

/-- Reversing the orientation of the manifold changes the sign of a crossing. -/
theorem IsHeegaardCrossing.neg_orientation {o : Manifold.Orientation I M} {H₁ H₂ : Set M}
    {a b : Circle → M} {s t : Circle} {ε : ℤˣ} (h : IsHeegaardCrossing o H₁ H₂ a b s t ε) :
    IsHeegaardCrossing (-o) H₁ H₂ a b s t (-ε) := by
  obtain ⟨hsp, hae, hbe, har, hbr, ψ, hψ, hinj, hor, h0a, h0b, hH₁, hH₂, hx, hy⟩ := h
  have h1 : (1 : ℝ) * 1 = 1 := one_mul 1
  have hm : (-1 : ℝ) * -1 = 1 := by norm_num
  have hL : ∀ v, axisScale h1 hm v = !₂[1 * v 0, -1 * v 1, v 2] := axisScale_apply h1 hm
  have hLs := contMDiff_axisScale h1 hm
  refine ⟨hsp, hae, hbe, har, hbr,
    ψ ∘ axisScale h1 hm, hψ.comp hLs, hinj.comp (axisScale h1 hm).injective, fun v => ?_,
    ?_, ?_, fun v => ?_, fun v => ?_, fun x => ?_, fun y => ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preservesAt_neg_neg_iff.2 (hor _))
      (axisScale_preservesAt_neg h1 hm (by norm_num) v)
      (hψ.mdifferentiableAt (by simp)) (hLs.mdifferentiableAt (by simp))
  · simpa using h0a
  · simpa using h0b
  · rw [Function.comp_apply, hH₁, hL]
    simp
  · rw [Function.comp_apply, hH₂, hL]
    simp
  · obtain ⟨θ, hθ, hs, he⟩ := hx x
    refine ⟨θ, hθ, hs, ?_⟩
    rw [Function.comp_apply, hL, ← he]
    simp
  · obtain ⟨θ, hθ, hs, he⟩ := hy (-y)
    refine ⟨θ, hθ, ?_, ?_⟩
    · have : (((-ε : ℤˣ) : ℤ) : ℝ) * y * θ = ((ε : ℤ) : ℝ) * -y * θ := by
        push_cast
        ring
      rwa [this]
    · rw [Function.comp_apply, hL, ← he]
      simp

/-- A Heegaard splitting of genus zero carries the Heegaard diagram without circles. -/
theorem IsHeegaardSplitting.isHeegaardDiagram_zero [T2Space M] {H₁ H₂ : Set M}
    (h : IsHeegaardSplitting 0 H₁ H₂) (α β : Fin 0 → Circle → M) :
    IsHeegaardDiagram 0 H₁ H₂ α β where
  isHeegaardSplitting := h
  lower_isEmbedding i := i.elim0
  upper_isEmbedding j := j.elim0
  lower_subset i := i.elim0
  upper_subset j := j.elim0
  lower_disjoint i := i.elim0
  upper_disjoint j := j.elim0
  lower_bounds i := i.elim0
  upper_bounds j := j.elim0
  lower_connected := by
    rw [iUnion_of_empty, sdiff_empty]
    exact h.isConnected_inter
  upper_connected := by
    rw [iUnion_of_empty, sdiff_empty]
    exact h.isConnected_inter

/-- The diagram without circles on a Heegaard splitting of genus zero has the code without
crossings, for every orientation. -/
theorem IsHeegaardSplitting.isHeegaardCode_zero [T2Space M] (o : Manifold.Orientation I M)
    {H₁ H₂ : Set M} (h : IsHeegaardSplitting 0 H₁ H₂) (α β : Fin 0 → Circle → M) {X : Type*}
    [IsEmpty X] (lower upper : Fin 0 → List X) (ε : X → ℤˣ) :
    IsHeegaardCode o H₁ H₂ α β lower upper ε :=
  ⟨h.isHeegaardDiagram_zero α β, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim,
    isEmptyElim, isEmptyElim, isEmptyElim, fun i₀ => i₀.elim0, fun i₀ => i₀.elim0,
    fun j₀ => j₀.elim0⟩

/-- A manifold with a code of a Heegaard diagram is compact. -/
theorem IsHeegaardCode.compactSpace [T2Space M] {o : Manifold.Orientation I M} {g : ℕ}
    {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {X : Type*} {lower upper : Fin g → List X}
    {ε : X → ℤˣ} (h : IsHeegaardCode o H₁ H₂ α β lower upper ε) : CompactSpace M :=
  h.1.isHeegaardSplitting.compactSpace

/-- Reversing the orientation of the manifold changes all signs of a code of a Heegaard
diagram. -/
theorem IsHeegaardCode.neg_orientation [T2Space M] {o : Manifold.Orientation I M} {g : ℕ}
    {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {X : Type*} {lower upper : Fin g → List X}
    {ε : X → ℤˣ} (h : IsHeegaardCode o H₁ H₂ α β lower upper ε) :
    IsHeegaardCode (-o) H₁ H₂ α β lower upper fun x => -ε x := by
  obtain ⟨hd, i, j, s, t, hst, hcr, hinj, hsurj, hlow, hup⟩ := h
  exact ⟨hd, i, j, s, t, hst, fun x => (hcr x).neg_orientation, hinj, hsurj, hlow, hup⟩

/-- In a code of a Heegaard diagram no base point of a lower circle lies on an upper circle. -/
theorem IsHeegaardCode.lower_base_ne [T2Space M] {o : Manifold.Orientation I M} {g : ℕ}
    {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {X : Type*} {lower upper : Fin g → List X}
    {ε : X → ℤˣ} (h : IsHeegaardCode o H₁ H₂ α β lower upper ε) (i₀ j₀ : Fin g) (v : Circle) :
    α i₀ 1 ≠ β j₀ v := by
  obtain ⟨hd, i, j, s, t, hst, hcr, hinj, hsurj, hlow, hup⟩ := h
  intro he
  obtain ⟨x, hx⟩ := hsurj i₀ j₀ 1 v he
  have hi : i x = i₀ := by
    by_contra hne
    exact Set.disjoint_left.1 (hd.lower_disjoint hne) (Set.mem_range_self (Circle.exp (s x)))
      ⟨1, hx.symm⟩
  rw [hi] at hx
  have h1 : Circle.exp (s x) = 1 := (hd.lower_isEmbedding i₀).injective hx
  rw [Circle.exp_eq_one] at h1
  obtain ⟨m, hm⟩ := h1
  have hs := (hst x).1
  rw [hm, Set.mem_Ioo] at hs
  have hπ := Real.pi_pos
  have h0 : (0 : ℝ) < m := by
    by_contra hneg
    have hneg' := not_lt.1 hneg
    nlinarith [hs.1]
  have h2 : (m : ℝ) < 1 := by
    by_contra hneg
    have hneg' := not_lt.1 hneg
    nlinarith [hs.2]
  have h0' : (0 : ℤ) < m := by exact_mod_cast h0
  have h2' : m < (1 : ℤ) := by exact_mod_cast h2
  omega

/-- A code of a Heegaard diagram of genus zero has no crossings. -/
theorem IsHeegaardCode.isEmpty_of_genus_zero [T2Space M] {o : Manifold.Orientation I M}
    {H₁ H₂ : Set M} {α β : Fin 0 → Circle → M} {X : Type*} {lower upper : Fin 0 → List X}
    {ε : X → ℤˣ} (h : IsHeegaardCode o H₁ H₂ α β lower upper ε) : IsEmpty X := by
  obtain ⟨-, i, -⟩ := h
  exact ⟨fun x => (i x).elim0⟩

section Clifford

open Metric

/-- The two circles `u ↦ (u / √2, a / √2)` (lower) and `u ↦ (b / √2, u / √2)` (upper) on the
Clifford torus of the 3-sphere, for real points `a`, `b` of the circle, cross at the parameters
`b` and `a` with sign `1` for the standard orientation of the sphere. -/
theorem isHeegaardCrossing_clifford_of_im_eq_zero (a b : Circle) (ha : (a : ℂ).im = 0)
    (hb : (b : ℂ).im = 0) {α β : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hα : ∀ u, (α u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, (a : ℂ).re / √2, (a : ℂ).im / √2])
    (hβ : ∀ u, (β u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(b : ℂ).re / √2, (b : ℂ).im / √2, (u : ℂ).re / √2, (u : ℂ).im / √2]) :
    IsHeegaardCrossing (Manifold.sphereOrientation 3)
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
      α β b a 1 := by
  obtain ⟨ψ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    exists_clifford_crossing_chart a b ha hb hα hβ
  have hd := isHeegaardDiagram_clifford_sphere a b (α := fun _ : Fin 1 => α)
    (β := fun _ : Fin 1 => β) (fun _ => hα) (fun _ => hβ)
  refine hd.isHeegaardCrossing 0 0 ⟨ψ, h1, h2, h3, h4, h5, h6, h7, h8, fun y => ?_⟩
  obtain ⟨θ, hθ, hyθ, he⟩ := h9 y
  exact ⟨θ, hθ, by simpa using hyθ, he⟩

/-- The standard Heegaard diagram of genus one of the 3-sphere, with the lower circle
`u ↦ (u / √2, -1 / √2)` and the upper circle `u ↦ (-1 / √2, u / √2)` on the Clifford torus, has
the code with one crossing, of sign `1` for the standard orientation of the sphere. -/
theorem isHeegaardCode_clifford_exp_pi
    {α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hα : ∀ i u, (α i u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0])
    (hβ : ∀ j u, (β j u : EuclideanSpace ℝ (Fin 4)) =
      !₂[-1 / √2, 0, (u : ℂ).re / √2, (u : ℂ).im / √2]) {X : Type*} [Unique X] :
    IsHeegaardCode (Manifold.sphereOrientation 3)
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
      α β (fun _ => [(default : X)]) (fun _ => [(default : X)]) (fun _ => 1) := by
  have hα' : ∀ i u, (α i u : EuclideanSpace ℝ (Fin 4)) = !₂[(u : ℂ).re / √2, (u : ℂ).im / √2,
      (Circle.exp π : ℂ).re / √2, (Circle.exp π : ℂ).im / √2] := fun i u => by
    rw [hα, circle_exp_pi_re, circle_exp_pi_im, zero_div]
  have hβ' : ∀ j u, (β j u : EuclideanSpace ℝ (Fin 4)) = !₂[(Circle.exp π : ℂ).re / √2,
      (Circle.exp π : ℂ).im / √2, (u : ℂ).re / √2, (u : ℂ).im / √2] := fun j u => by
    rw [hβ, circle_exp_pi_re, circle_exp_pi_im, zero_div]
  have hπ := Real.pi_pos
  refine ⟨isHeegaardDiagram_clifford_sphere (Circle.exp π) (Circle.exp π) hα' hβ',
    fun _ => 0, fun _ => 0, fun _ => π, fun _ => π,
    fun _ => ⟨⟨hπ, by linarith⟩, hπ, by linarith⟩,
    fun _ => isHeegaardCrossing_clifford_of_im_eq_zero _ _ circle_exp_pi_im circle_exp_pi_im
      (hα' 0) (hβ' 0),
    fun _ _ _ => Subsingleton.elim _ _, fun i₀ j₀ u v huv => ⟨default, ?_⟩,
    fun i₀ => ⟨List.pairwise_singleton _ _, fun x => ?_⟩,
    fun j₀ => ⟨List.pairwise_singleton _ _, fun x => ?_⟩⟩
  · have huv' := (clifford_sphere_lower_eq_upper_iff (Circle.exp π) (Circle.exp π)
      (hα' i₀) (hβ' j₀) u v).1 huv
    rw [huv'.1, Subsingleton.elim i₀ 0]
  · simp [Subsingleton.elim i₀ 0, Subsingleton.elim x default]
  · simp [Subsingleton.elim j₀ 0, Subsingleton.elim x default]

/-- The circles of the standard diagram of genus one of the 3-sphere exist. -/
theorem exists_clifford_circles (a b : Circle) :
    ∃ α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ i u, (α i u : EuclideanSpace ℝ (Fin 4)) =
        !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, (a : ℂ).re / √2, (a : ℂ).im / √2]) ∧
      ∀ j u, (β j u : EuclideanSpace ℝ (Fin 4)) =
        !₂[(b : ℂ).re / √2, (b : ℂ).im / √2, (u : ℂ).re / √2, (u : ℂ).im / √2] :=
  ⟨fun _ => cliffordLower a, fun _ => cliffordUpper b, fun _ u => coe_cliffordLower a u,
    fun _ u => coe_cliffordUpper b u⟩

end Clifford

end Manifold3
