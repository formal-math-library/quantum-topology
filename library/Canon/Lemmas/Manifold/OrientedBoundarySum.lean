/-
Oriented boundaries that are disjoint unions, and the end points of a segment as its oriented
boundary.
-/
import Canon.Manifold.OrientedBoundary
import Canon.Manifold.Orientation.Sum
import Canon.Manifold.Orientation.Interval
import Canon.Manifold.Orientation.Euclidean
import Canon.Lemmas.Manifold.OrientedBoundary
import Canon.Lemmas.Manifold.OrientedBoundaryEdge
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.Orientation.Interval

/-!
# Oriented boundaries: disjoint unions and segments

Facts about `Manifold.Orientation.IsBoundary` that are used to test oriented cobordisms.

## Main results

* `Manifold.Orientation.isBoundary_sumElim_iff_of_isEmpty_left`,
  `Manifold.Orientation.isBoundary_sumElim_iff_of_isEmpty_right`: a disjoint union with an empty
  manifold is the oriented boundary of `W` exactly when the other summand is.
* `Manifold.Orientation.IsBoundary.comp_sumSwap`: exchanging the two summands of a disjoint
  union that is an oriented boundary.
* `Manifold.Orientation.isBoundary_endpoints_icc`: the end points of a segment, the left one
  with the negative sign and the right one with the positive sign, are its oriented boundary.
-/

open scoped Manifold ContDiff
open Module Set Fact.Manifold

namespace Manifold

namespace Orientation

section Sum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H M₀] [IsManifold I 1 M₀]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H' W] [IsManifold J 1 W]

/-- The disjoint union `M₀ ⊕ M` of an empty manifold `M₀` and a manifold `M` is the oriented
boundary of `W` exactly when `M` is. -/
theorem isBoundary_sumElim_iff_of_isEmpty_left [IsEmpty M₀] (o₀ : Orientation I M₀)
    (o : Orientation I M) (f : M₀ → W) (j : M → W) (oW : Orientation J W) :
    (o₀.sum o).IsBoundary (Sum.elim f j) oW ↔ o.IsBoundary j oW := by
  have hmf : ∀ x : M, mfderiv I J (Sum.elim f j) (Sum.inr x) = mfderiv I J j x := fun x => by
    rw [← mfderiv_comp_inr, Sum.elim_comp_inr]
  have hrange : range (Sum.elim f j) = range j := by
    rw [Sum.elim_range, range_eq_empty f, empty_union]
  constructor
  · rintro ⟨hj, hemb, hr, hinj, hd, hor⟩
    refine ⟨?_, ?_, hrange ▸ hr, fun x => ?_, hd, fun x b c hc0 hci => ?_⟩
    · have h := hj.comp (ContMDiff.inr (M := M₀) (M' := M))
      rwa [Sum.elim_comp_inr] at h
    · have h := hemb.comp (Topology.IsEmbedding.inr (X := M₀) (Y := M))
      rwa [Sum.elim_comp_inr] at h
    · have h := hinj (Sum.inr x)
      rwa [hmf] at h
    · exact hor (Sum.inr x) b c hc0 fun i =>
        (hci i).trans (congrArg (fun L : E →L[ℝ] E' => L (b i)) (hmf x).symm)
  · rintro ⟨hj, hemb, hr, hinj, hd, hor⟩
    refine ⟨ContMDiff.sumElim (fun x => isEmptyElim x) hj, ?_, hrange.trans hr, ?_, hd, ?_⟩
    · have h : Sum.elim f j = j ∘ (Homeomorph.emptySum M M₀) := by
        funext p
        rcases p with x | x
        · exact isEmptyElim x
        · rfl
      rw [h]
      exact hemb.comp (Homeomorph.emptySum M M₀).isEmbedding
    · rintro (x | x)
      · exact isEmptyElim x
      · rw [hmf]
        exact hinj x
    · rintro (x | x) b c hc0 hci
      · exact isEmptyElim x
      · exact hor x b c hc0 fun i =>
          (hci i).trans (congrArg (fun L : E →L[ℝ] E' => L (b i)) (hmf x))

/-- The disjoint union `M ⊕ M₀` of a manifold `M` and an empty manifold `M₀` is the oriented
boundary of `W` exactly when `M` is. -/
theorem isBoundary_sumElim_iff_of_isEmpty_right [IsEmpty M₀] (o : Orientation I M)
    (o₀ : Orientation I M₀) (j : M → W) (f : M₀ → W) (oW : Orientation J W) :
    (o.sum o₀).IsBoundary (Sum.elim j f) oW ↔ o.IsBoundary j oW := by
  have hmf : ∀ x : M, mfderiv I J (Sum.elim j f) (Sum.inl x) = mfderiv I J j x := fun x => by
    rw [← mfderiv_comp_inl, Sum.elim_comp_inl]
  have hrange : range (Sum.elim j f) = range j := by
    rw [Sum.elim_range, range_eq_empty f, union_empty]
  constructor
  · rintro ⟨hj, hemb, hr, hinj, hd, hor⟩
    refine ⟨?_, ?_, hrange ▸ hr, fun x => ?_, hd, fun x b c hc0 hci => ?_⟩
    · have h := hj.comp (ContMDiff.inl (M := M) (M' := M₀))
      rwa [Sum.elim_comp_inl] at h
    · have h := hemb.comp (Topology.IsEmbedding.inl (X := M) (Y := M₀))
      rwa [Sum.elim_comp_inl] at h
    · have h := hinj (Sum.inl x)
      rwa [hmf] at h
    · exact hor (Sum.inl x) b c hc0 fun i =>
        (hci i).trans (congrArg (fun L : E →L[ℝ] E' => L (b i)) (hmf x).symm)
  · rintro ⟨hj, hemb, hr, hinj, hd, hor⟩
    refine ⟨ContMDiff.sumElim hj (fun x => isEmptyElim x), ?_, hrange.trans hr, ?_, hd, ?_⟩
    · have h : Sum.elim j f = j ∘ (Homeomorph.sumEmpty M M₀) := by
        funext p
        rcases p with x | x
        · rfl
        · exact isEmptyElim x
      rw [h]
      exact hemb.comp (Homeomorph.sumEmpty M M₀).isEmbedding
    · rintro (x | x)
      · rw [hmf]
        exact hinj x
      · exact isEmptyElim x
    · rintro (x | x) b c hc0 hci
      · exact hor x b c hc0 fun i =>
          (hci i).trans (congrArg (fun L : E →L[ℝ] E' => L (b i)) (hmf x))
      · exact isEmptyElim x

/-- If the disjoint union `M ⊕ M'` is the oriented boundary of `W` by `j`, then the disjoint
union `M' ⊕ M`, with the summands exchanged, is the oriented boundary of `W` by `j` composed
with the exchange. -/
theorem IsBoundary.comp_sumSwap {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
    [IsManifold I 1 M'] {o : Orientation I M} {o' : Orientation I M'} {j : M ⊕ M' → W}
    {oW : Orientation J W} (h : (o.sum o').IsBoundary j oW) :
    (o'.sum o).IsBoundary (j ∘ Sum.swap) oW := by
  obtain ⟨hj, hemb, hr, hinj, hd, hor⟩ := h
  have hl : ∀ x : M', mfderiv I J (j ∘ Sum.swap) (Sum.inl x) = mfderiv I J j (Sum.inr x) :=
    fun x => by
      rw [← mfderiv_comp_inl, ← mfderiv_comp_inr]
      rfl
  have hr' : ∀ x : M, mfderiv I J (j ∘ Sum.swap) (Sum.inr x) = mfderiv I J j (Sum.inl x) :=
    fun x => by
      rw [← mfderiv_comp_inr, ← mfderiv_comp_inl]
      rfl
  refine ⟨hj.comp ContMDiff.swap, hemb.comp (Homeomorph.sumComm M' M).isEmbedding, ?_, ?_, hd, ?_⟩
  · rw [Sum.swap_leftInverse.surjective.range_comp]
    exact hr
  · rintro (x | x)
    · rw [hl]
      exact hinj (Sum.inr x)
    · rw [hr']
      exact hinj (Sum.inl x)
  · rintro (x | x) b c hc0 hci
    · exact hor (Sum.inr x) b c hc0 fun i =>
        (hci i).trans (congrArg (fun L : E →L[ℝ] E' => L (b i)) (hl x))
    · exact hor (Sum.inl x) b c hc0 fun i =>
        (hci i).trans (congrArg (fun L : E →L[ℝ] E' => L (b i)) (hr' x))

end Sum

section Segment

/-- The dimension of the line is one more than that of the point. -/
theorem finrank_point_add_one :
    finrank ℝ (EuclideanSpace ℝ (Fin 0)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 1)) := by
  rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]

/-- The standard orientation of the line, at any point, is the orientation of its basis
vector. -/
theorem euclidean_one_toFun (u : EuclideanSpace ℝ (Fin 1)) :
    (Orientation.euclidean 1).toFun u = Orientation.line := by
  unfold Orientation.euclidean Orientation.line
  rw [Basis.orientation_reindex]
  rfl

/-- Every basis of the tangent space of the point has the standard orientation. -/
theorem orientation_eq_euclidean_zero
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ (EuclideanSpace ℝ (Fin 0)))
    (u : EuclideanSpace ℝ (Fin 0)) : b.orientation = (Orientation.euclidean 0).toFun u := by
  have : IsEmpty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) := by
    rw [finrank_euclideanSpace_fin]
    infer_instance
  rw [Basis.orientation_isEmpty]
  exact (Basis.orientation_isEmpty ((EuclideanSpace.basisFun (Fin 0) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 0)).symm))).symm.trans
      (Basis.orientation_reindex _ _)

variable (x y : ℝ) [hxy : Fact (x < y)]

/-- The end points of a segment `[x, y]` with its standard orientation are its oriented
boundary, the left end point `x` with the negative sign and the right end point `y` with the
positive sign. -/
theorem isBoundary_endpoints_icc {z₀ z₁ : Icc x y} (h₀ : (z₀ : ℝ) = x) (h₁ : (z₁ : ℝ) = y) :
    ((-Orientation.euclidean 0).sum (Orientation.euclidean 0)).IsBoundary
      (Sum.elim (fun _ => z₀) (fun _ => z₁)) (Orientation.icc x y) := by
  have hj : ContMDiff (𝓡 0) (𝓡∂ 1) 1
      (Sum.elim (fun _ : EuclideanSpace ℝ (Fin 0) => z₀)
        (fun _ : EuclideanSpace ℝ (Fin 0) => z₁)) :=
    ContMDiff.sumElim contMDiff_const contMDiff_const
  have hne : z₀ ≠ z₁ := fun h => hxy.out.ne (h₀.symm.trans ((congrArg Subtype.val h).trans h₁))
  have hinj : Function.Injective
      (Sum.elim (fun _ : EuclideanSpace ℝ (Fin 0) => z₀)
        (fun _ : EuclideanSpace ℝ (Fin 0) => z₁)) := by
    rintro (u | u) (v | v) h
    · exact congrArg Sum.inl (Subsingleton.elim u v)
    · exact absurd h hne
    · exact absurd h.symm hne
    · exact congrArg Sum.inr (Subsingleton.elim u v)
  refine ⟨hj, (hj.continuous.isClosedEmbedding hinj).isEmbedding, ?_, fun p => ?_,
    finrank_point_add_one, ?_⟩
  · rw [Sum.elim_range, range_const, range_const, boundary_Icc]
    have e₀ : z₀ = ⊥ := Subtype.ext h₀
    have e₁ : z₁ = ⊤ := Subtype.ext h₁
    rw [e₀, e₁]
    rfl
  · exact Function.injective_of_subsingleton (α := EuclideanSpace ℝ (Fin 0)) _
  · rintro (u | u) b c hc0 -
    · have hneg := ((isOutwardPointing_iff_apply_zero_neg _ _).1 hc0).2
      have hz : ((Sum.elim (fun _ : EuclideanSpace ℝ (Fin 0) => z₀)
          (fun _ : EuclideanSpace ℝ (Fin 0) => z₁) (Sum.inl u) : Icc x y) : ℝ) < y := by
        show (z₀ : ℝ) < y
        rw [h₀]
        exact hxy.out
      have hL : ¬ b.orientation = ((-Orientation.euclidean 0).sum (Orientation.euclidean 0)).toFun
          (Sum.inl u) := by
        intro hb
        have h1 : b.orientation = -(Orientation.euclidean 0).toFun u := hb
        exact Module.Ray.ne_neg_self _ ((orientation_eq_euclidean_zero b u).symm.trans h1)
      have hR : ¬ c.orientation = (Orientation.icc x y).toFun
          (Sum.elim (fun _ : EuclideanSpace ℝ (Fin 0) => z₀)
            (fun _ : EuclideanSpace ℝ (Fin 0) => z₁) (Sum.inl u)) := by
        intro hc
        have h2 : c.orientation = (Orientation.euclidean 1).toFun 0 :=
          hc.trans ((Orientation.icc_toFun_of_lt hz).trans (euclidean_one_toFun 0).symm)
        exact absurd ((basis_orientation_eq_euclidean_one_iff c 0).1 h2) (not_lt.2 hneg.le)
      exact iff_of_false hL hR
    · have hneg := ((isOutwardPointing_iff_apply_zero_neg _ _).1 hc0).2
      have hz : y ≤ ((Sum.elim (fun _ : EuclideanSpace ℝ (Fin 0) => z₀)
          (fun _ : EuclideanSpace ℝ (Fin 0) => z₁) (Sum.inr u) : Icc x y) : ℝ) := by
        show y ≤ (z₁ : ℝ)
        rw [h₁]
      have hL : b.orientation = ((-Orientation.euclidean 0).sum (Orientation.euclidean 0)).toFun
          (Sum.inr u) := orientation_eq_euclidean_zero b u
      have hR : c.orientation = (Orientation.icc x y).toFun
          (Sum.elim (fun _ : EuclideanSpace ℝ (Fin 0) => z₀)
            (fun _ : EuclideanSpace ℝ (Fin 0) => z₁) (Sum.inr u)) := by
        have h2 : c.orientation = (-Orientation.euclidean 1).toFun 0 :=
          (orientation_eq_neg_euclidean_one_iff c 0).2 hneg
        exact h2.trans ((congrArg (fun o => -o) (euclidean_one_toFun 0)).trans
          (Orientation.icc_toFun_of_le hz).symm)
      exact iff_of_true hL hR

end Segment

end Orientation

end Manifold
