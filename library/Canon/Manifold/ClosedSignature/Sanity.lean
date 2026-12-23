/-
Tests for the signature of a closed oriented manifold.
-/
import Canon.Manifold.ClosedSignature
import Canon.Manifold.Signature.Sanity
import Canon.Lemmas.Kirby.ProjectivePlaneSignature
import Canon.Lemmas.Manifold.Orientation.OpensSummand
import Canon.Lemmas.Manifold.SignatureComponents
import Canon.Lemmas.Manifold.SignatureDiffeomorph
import Canon.Lemmas.Manifold.SignaturePointValue

/-!
# Tests for `Manifold.signature`

* Well defined: on a closed oriented manifold of dimension `4k` an integer is a signature in the
  sense of `Manifold.IsSignature` exactly when it is `Manifold.signature`
  (`isSignature_iff_signature_eq`, `isSignature_signature`, `signature_eq_of_isSignature`); the
  definition names the one integer with that property.
* The intersection form: `sign M` is `b⁺ - b⁻` for every intersection form of the closed manifold
  `M` on `H^{2k}(M; ℝ)`, the largest dimension of a subspace on which the form is positive
  definite minus the largest dimension of a subspace on which it is negative definite
  (`signature_eq_sigPos_sub_sigNeg`).
* Values: the point with its positive orientation has signature `1`, with its negative
  orientation `-1` (`signature_zero_point`, `signature_zero_point_neg`), so that the signature
  tells the two orientations apart (`signature_zero_point_ne`); the flat torus `ℝ⁴ / ℤ⁴` has
  signature `0` (`signature_flatTorus_four`).
* A positive dimension with a value other than zero: the complex projective plane has signature
  `1` for its complex orientation and `-1` for the other (`signature_projectivePlane`,
  `signature_projectivePlane_reverse`).
* Additivity: in dimension `4` the signature of a disjoint union is the sum of the signatures
  (`signature_sum`); two projective planes have signature `2`
  (`signature_two_projectivePlanes`).
* Reversing the orientation changes the sign (`signature_neg`).
* The default: the value is `0` if the dimension is not `4k`, as for the point and `k = 1`
  (`signature_eq_zero_of_finrank_ne`, `signature_one_point`).
-/

namespace Manifold

namespace ClosedSignatureTest

open scoped Manifold
open Module AlgebraicTopology

section Default

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {W : Type} [TopologicalSpace W] [ChartedSpace H W] [IsManifold J 1 W]
  [T2Space W] [CompactSpace W] [BoundarylessManifold J W] {o : Orientation J W} {k : ℕ}

/-- The default: a closed manifold whose dimension is not `4k` is given the signature `0`. -/
theorem signature_eq_zero_of_finrank_ne (hE : finrank ℝ E ≠ 2 * k + 2 * k) :
    signature k o = 0 :=
  dif_neg hE

/-- Where a signature exists, `Manifold.signature` is one. -/
theorem isSignature_signature_of_exists (h : ∃ s, IsSignature k o s) :
    IsSignature k o (signature k o) := by
  obtain ⟨s, hs⟩ := h
  rw [signature, dif_pos hs.finrank_eq_add]
  exact Exists.choose_spec _

end Default

section Closed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {W : Type} [TopologicalSpace W] [ChartedSpace H W] [IsManifold J 1 W]
  [T2Space W] [CompactSpace W] [BoundarylessManifold J W] {o : Orientation J W} {k : ℕ}

/-- **The signature is the signature of the intersection form.**  On a closed oriented manifold
of dimension `4k` the integer `Manifold.signature k o` is a signature in the sense of
`Manifold.IsSignature`. -/
theorem isSignature_signature (hE : finrank ℝ E = 2 * k + 2 * k) :
    IsSignature k o (signature k o) :=
  isSignature_signature_of_exists
    (SignatureTest.existsUnique_isSignature_of_compactSpace hE o).exists

/-- **The signature is well defined**: on a closed oriented manifold of dimension `4k` an
integer is a signature exactly when it is `Manifold.signature k o`. -/
theorem isSignature_iff_signature_eq (hE : finrank ℝ E = 2 * k + 2 * k) (s : ℤ) :
    IsSignature k o s ↔ signature k o = s :=
  ⟨fun h => SignatureTest.IsSignature.unique_of_compactSpace (isSignature_signature hE) h,
    fun h => h ▸ isSignature_signature hE⟩

/-- An integer that is a signature of a closed manifold, for whatever fundamental cycle and
basis, is `Manifold.signature`: no hypothesis on the dimension is needed, since a manifold with
a signature of index `k` has dimension `4k`. -/
theorem signature_eq_of_isSignature {s : ℤ} (h : IsSignature k o s) : signature k o = s :=
  (isSignature_iff_signature_eq h.finrank_eq_add s).1 h

/-- Reversing the orientation changes the sign of the signature. -/
theorem signature_neg (hE : finrank ℝ E = 2 * k + 2 * k) :
    signature k (-o) = -signature k o := by
  rw [← isSignature_iff_signature_eq hE, SignatureTest.isSignature_neg_iff, neg_neg]
  exact isSignature_signature hE

end Closed

section IntersectionForm

/-- **The signature of the intersection form.**  For a closed oriented manifold `M` of dimension
`4k` and an intersection form `β` of `M` on `H^{2k}(M; ℝ)`, in the sense of
`BordismB.ClosedOrientedManifold.IsCupPairing`, the signature of `M` is `b⁺ - b⁻`: the
largest dimension of a subspace on which `β` is positive definite minus the largest dimension
of a subspace on which it is negative definite. -/
theorem signature_eq_sigPos_sub_sigNeg {k : ℕ}
    (M : BordismB.ClosedOrientedManifold (2 * k + 2 * k))
    (β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ M.carrier ℝ (2 * k)))
    (hβ : M.IsCupPairing ℝ β) :
    signature k M.orientation =
      (sigPos β.toQuadraticMap : ℤ) - (sigNeg β.toQuadraticMap : ℤ) :=
  (isSignature_iff_signature_eq (by simp) _).1
    ((SignatureTest.isSignature_closed_iff M _).2 ⟨β, hβ, rfl⟩)

end IntersectionForm

section Point

/-- **The signature of a point.**  The point `ℝ⁰` with its positive orientation, that of the
empty basis, has signature `1`. -/
theorem signature_zero_point
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ (EuclideanSpace ℝ (Fin 0))) :
    signature 0 (Orientation.ofModel (𝓡 0) b.orientation) = 1 :=
  (isSignature_iff_signature_eq (by simp) 1).1 ((isSignature_euclidean_zero_iff b 1).2 rfl)

/-- The point `ℝ⁰` with its negative orientation has signature `-1`. -/
theorem signature_zero_point_neg
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ (EuclideanSpace ℝ (Fin 0))) :
    signature 0 (Orientation.ofModel (𝓡 0) (-b.orientation)) = -1 :=
  (isSignature_iff_signature_eq (by simp) (-1)).1
    ((SignatureTest.isSignature_zero_point_neg_iff b (-1)).2 rfl)

/-- The signature tells the two orientations of a point apart. -/
theorem signature_zero_point_ne
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ (EuclideanSpace ℝ (Fin 0))) :
    signature 0 (Orientation.ofModel (𝓡 0) b.orientation) ≠
      signature 0 (Orientation.ofModel (𝓡 0) (-b.orientation)) := by
  rw [signature_zero_point, signature_zero_point_neg]
  decide

/-- The default, on the point: it is not a 4-manifold, and its signature of index `1` is `0`. -/
theorem signature_one_point (o : Orientation (𝓡 0) (EuclideanSpace ℝ (Fin 0))) :
    signature 1 o = 0 :=
  signature_eq_zero_of_finrank_ne (by simp)

end Point

section Torus

/-- **The signature of the 4-torus is zero**: the flat torus `ℝ⁴ / ℤ⁴`, a closed 4-manifold,
with its standard orientation. -/
theorem signature_flatTorus_four : signature 1 (FlatTorus.orientation 4) = 0 :=
  (isSignature_iff_signature_eq (by simp) 0).1 SignatureTest.isSignature_flatTorus_four

end Torus

section Sum

open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold J M]
  {M' : Type} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold J ∞ M']
  [T2Space M'] [CompactSpace M'] [BoundarylessManifold J M']

/-- **The signature is additive** under disjoint union. -/
theorem signature_sum (hE : finrank ℝ E = 4) (o : Orientation J M) (o' : Orientation J M') :
    signature 1 (o.sum o') = signature 1 o + signature 1 o' := by
  have hd : Disjoint (opensRangeInl M M' : Set (M ⊕ M')) (opensRangeInr M M') := by
    simp only [coe_opensRangeInl, coe_opensRangeInr]
    exact Set.isCompl_range_inl_range_inr.disjoint
  refine ((isSignature_signature (k := 1) (o := o.sum o') hE).eq_sum_restrictOpens
    (fun b : Bool => cond b (opensRangeInl M M') (opensRangeInr M M')) ?_ ?_
    (t := fun b : Bool => cond b (signature 1 o) (signature 1 o')) ?_).trans
    (Fintype.sum_bool _)
  · intro b b' hb
    cases b <;> cases b'
    exacts [absurd rfl hb, hd.symm, hd, absurd rfl hb]
  · rintro (x | x)
    exacts [⟨true, Set.mem_range_self x⟩, ⟨false, Set.mem_range_self x⟩]
  · intro b
    cases b
    · exact (isSignature_signature hE).map_diffeomorph (diffeomorphOpensRangeInr J M M')
        (o.preserves_diffeomorphOpensRangeInr o') rfl
    · exact (isSignature_signature hE).map_diffeomorph (diffeomorphOpensRangeInl J M M')
        (o.preserves_diffeomorphOpensRangeInl o') rfl

end Sum

section ProjectivePlane

open scoped ContDiff

/-- **The signature of the projective plane is `1`**, for its complex orientation: its
intersection form is the form `(1)`. -/
theorem signature_projectivePlane : signature 1 Kirby.ProjectivePlane.orientation = 1 :=
  signature_eq_of_isSignature Kirby.ProjectivePlane.isSignature_orientation

/-- With the orientation opposite to the complex one the projective plane has signature `-1`. -/
theorem signature_projectivePlane_reverse :
    signature 1 (-Kirby.ProjectivePlane.orientation) = -1 := by
  rw [signature_neg (by simp), signature_projectivePlane]

/-- Two projective planes side by side have signature `2`. -/
theorem signature_two_projectivePlanes :
    signature 1 (Kirby.ProjectivePlane.orientation.sum Kirby.ProjectivePlane.orientation) = 2 := by
  rw [signature_sum (by simp), signature_projectivePlane]
  rfl

end ProjectivePlane

end ClosedSignatureTest

end Manifold
