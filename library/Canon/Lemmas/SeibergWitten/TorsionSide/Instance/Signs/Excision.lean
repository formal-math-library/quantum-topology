/-
Excision of the parities of fields on closed pieces.
-/
import Canon.Lemmas.Manifold.FrameIdentification.Embedding
import Canon.Lemmas.Manifold.FrameIdentification.LocalPullback
import Canon.Lemmas.SeibergWitten.Cylinder.CutOff.Symbol
import Canon.Lemmas.SeibergWitten.RestrictedPerturbationsRotation
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.ParityNatural
import Canon.Lemmas.SeibergWitten.TurnDefect.Excision
import Canon.Lemmas.SeibergWitten.TurnDefect.ExcisionFrame

/-!
# Excision of parities

Two pairs of fields on two closed pieces which are carried into each other by an orientation
preserving embedding of an open set, and agree off a compact subset of it, have one product of
parities: near the compact set a frame of the first piece is a rotation of the frame pulled back
from the second, so the excision of turn parities applies.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.closedParity_mul_closedParity_eq_of_frame`: excision,
  for pieces with positive frames.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Function Manifold Module TopologicalSpace VectorField

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold

variable {Y Y' : TorusManifold} {G : Y.carrier → Y'.carrier} {U : Set Y.carrier}
  {e : Fin 3 → Y.Field} {e' : Fin 3 → Y'.Field}

/-- A frame pulled back along a local diffeomorphism of an open set is a frame there. -/
private theorem isLocalFrameOn_pullback
    (hd : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G x)
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ) :
    IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i => mpullback (𝓡 3) (𝓡 3) G (e' i)) U := by
  have hbij : ∀ x ∈ U, Bijective (mfderiv (𝓡 3) (𝓡 3) G x) := fun x hx =>
    ((hd x hx).mfderivToContinuousLinearEquiv (by simp)).bijective
  have happly : ∀ x ∈ U, ∀ i,
      mfderiv (𝓡 3) (𝓡 3) G x (mpullback (𝓡 3) (𝓡 3) G (e' i) x) = e' i (G x) :=
    fun x hx i => mfderiv_mpullback_of_bijective (hbij x hx) (e' i)
  refine ⟨fun {x} hx => ?_, fun {x} hx => ?_, fun i x hx => ?_⟩
  · refine LinearIndependent.of_comp (mfderiv (𝓡 3) (𝓡 3) G x).toLinearMap ?_
    convert he'.linearIndependent (mem_univ (G x)) using 1
    exact funext (happly x hx)
  · rintro v -
    obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.1
      (he'.generating (mem_univ (G x))
        (Submodule.mem_top (x := mfderiv (𝓡 3) (𝓡 3) G x v)))
    refine Submodule.mem_span_range_iff_exists_fun ℝ |>.2 ⟨c, (hbij x hx).1 ?_⟩
    rw [map_sum, ← hc]
    simp [map_smul, happly x hx]
  · exact (ContMDiffAt.mpullback_vectorField_preimage
      ((contMDiffOn_univ.1 (he'.contMDiffOn i)) (G x)) (hd x hx).contMDiffAt
      (isInvertible_mfderiv_of_bijective (hbij x hx)) le_rfl).contMDiffWithinAt

/-- Pulled back along an orientation preserving map a positive frame has positive determinant in
a positive frame. -/
private theorem det_pullback_pos {x : Y.carrier}
    (hG : Y.orientation.PreservesAt Y'.orientation G x)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hpos : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = Y.orientation.toFun x)
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
    (hpos' : ∀ y, ((he'.toBasisAt (mem_univ y)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = Y'.orientation.toFun y) :
    0 < (frameMatrix he (fun i => mpullback (𝓡 3) (𝓡 3) G (e' i)) x).det := by
  obtain ⟨A, hA, hAo⟩ := hG
  set b := he.toBasisAt (mem_univ x)
  set b' := he'.toBasisAt (mem_univ (G x))
  have hbij : Bijective (mfderiv (𝓡 3) (𝓡 3) G x) := by
    rw [show ⇑(mfderiv (𝓡 3) (𝓡 3) G x) = ⇑A from funext fun v => (hA v).symm]
    exact A.bijective
  have h1 : 0 < b'.det fun i => A (b i) :=
    (reindex_map_orientation_eq_iff finrank_euclideanSpace_fin finrank_euclideanSpace_fin
      A.finrank_eq b b' A).1 (by rw [hpos x, hpos' (G x)]; exact hAo)
  have hsymm : (A.symm ∘ b') = fun i => mpullback (𝓡 3) (𝓡 3) G (e' i) x := by
    funext i
    refine A.symm_apply_eq.2 ?_
    rw [hA, mfderiv_mpullback_of_bijective hbij, IsLocalFrameOn.toBasisAt_coe]
  have h2 : (b.map A).det b' = b.det fun i => mpullback (𝓡 3) (𝓡 3) G (e' i) x := by
    rw [Basis.det_map, hsymm]
  have h3 : 0 < (b.map A).det b' := by
    have h4 := (b.map A).det_mul_det b' (b.map A)
    rw [Basis.det_self, show (⇑(b.map A)) = fun i => A (b i) from funext fun i => b.map_apply A i]
      at h4
    rcases lt_trichotomy 0 ((b.map A).det b') with h | h | h
    · exact h
    · rw [← h, zero_mul] at h4
      exact absurd h4 zero_ne_one
    · nlinarith [mul_neg_of_neg_of_pos h h1]
  have h5 : frameMatrix he (fun i => mpullback (𝓡 3) (𝓡 3) G (e' i)) x =
      (b.toMatrix fun i => mpullback (𝓡 3) (𝓡 3) G (e' i) x)ᵀ := by
    ext i j
    rw [Matrix.transpose_apply, Basis.toMatrix_apply]
    exact he.coeff_apply_of_mem (mem_univ x) _ j
  rwa [h5, Matrix.det_transpose, ← Basis.det_apply, ← h2]

/-- **Excision of parities**, for pieces with positive frames. -/
theorem closedParity_mul_closedParity_eq_of_frame [CompactSpace Y.carrier]
    [CompactSpace Y'.carrier]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hpos : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = Y.orientation.toFun x)
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
    (hpos' : ∀ y, ((he'.toBasisAt (mem_univ y)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = Y'.orientation.toFun y)
    {K : Set Y.carrier} (hU : IsOpen U) (hinj : InjOn G U)
    (hd : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G x)
    (hG : ∀ x ∈ U, Y.orientation.PreservesAt Y'.orientation G x) (hK : IsCompact K) (hKU : K ⊆ U)
    (X₁ X₂ : Y.Field) (X₁' X₂' : Y'.Field)
    (hX : ∀ X ∈ [X₁, X₂], ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) Y.carrier)) ∧ ∀ x, X x ≠ 0)
    (hX' : ∀ X ∈ [X₁', X₂'], ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) Y'.carrier)) ∧ ∀ x, X x ≠ 0)
    (hoff : ∀ x ∉ K, X₁ x = X₂ x) (hoff' : ∀ y ∉ G '' K, X₁' y = X₂' y)
    (hcorr : ∀ x ∈ U, mfderiv (𝓡 3) (𝓡 3) G x (X₁ x) = X₁' (G x) ∧
      mfderiv (𝓡 3) (𝓡 3) G x (X₂ x) = X₂' (G x)) :
    Y.closedParity X₁ * Y.closedParity X₂ = Y'.closedParity X₁' * Y'.closedParity X₂' := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · rw [funext fun x => hoff x (notMem_empty x),
      funext fun y => hoff' y (by simp), Int.units_mul_self, Int.units_mul_self]
  -- a frame of the first piece which is a rotation of the pulled back one near the compact set
  obtain ⟨e₁, he₁, hpd, W, hW, hKW, hWU, hrot⟩ := exists_frame_rotation_near he hU
    (isLocalFrameOn_pullback hd he')
    (fun x hx => det_pullback_pos (hG x hx) he hpos he' hpos') hK hKU
  have hpos₁ : ∀ x, ((he₁.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = Y.orientation.toFun x := fun x =>
    (orientation_eq_of_det_frameMatrix_pos _ he he₁ (hpd x).det_pos).trans (hpos x)
  -- the common piece
  let S : Opens Y.carrier := ⟨W, hW⟩
  have hSne : Nonempty S := ⟨⟨hKne.some, hKW hKne.some_mem⟩⟩
  have hvd : ∀ x : S, mfderiv (𝓡 3) (𝓡 3) (Subtype.val : S → Y.carrier) x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := mfderiv_opens_subtype_val S
  have hvb : ∀ x : S, Bijective (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : S → Y.carrier) x) :=
    fun x => by rw [hvd]; exact bijective_id
  let φ : S → Y'.carrier := fun x => G x
  have hGs : ∀ x : S, ContMDiffAt (𝓡 3) (𝓡 3) ∞ G (x : Y.carrier) := fun x =>
    (hd _ (hWU x.2)).contMDiffAt
  have hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ := fun x => (hGs x).comp x (contMDiff_subtype_val x)
  have hφd : ∀ (x : S) v, mfderiv (𝓡 3) (𝓡 3) φ x v = mfderiv (𝓡 3) (𝓡 3) G (x : Y.carrier) v :=
    fun x v => by
    rw [show φ = G ∘ Subtype.val from rfl, mfderiv_comp x ((hGs x).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val x).mdifferentiableAt (n := ∞) (by simp)), hvd]
    rfl
  have hφb : ∀ x : S, Bijective (mfderiv (𝓡 3) (𝓡 3) φ x) := fun x => by
    rw [show ⇑(mfderiv (𝓡 3) (𝓡 3) φ x) = ⇑(mfderiv (𝓡 3) (𝓡 3) G (x : Y.carrier)) from
      funext (hφd x)]
    exact ((hd _ (hWU x.2)).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hφo : Topology.IsOpenEmbedding φ := by
    refine .of_continuous_injective_isOpenMap hφ.continuous
      (fun a b h => Subtype.ext (hinj (hWU a.2) (hWU b.2) h)) fun O hO => ?_
    rw [show φ '' O = G '' (Subtype.val '' O) by rw [image_image]]
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha, rfl⟩ := hx
    have hl : IsLocalHomeomorphOn G U :=
      IsLocalDiffeomorphOn.isLocalHomeomorphOn (I := 𝓡 3) (J := 𝓡 3) (n := ∞) fun x => hd x x.2
    rw [← hl.map_nhds_eq (hWU a.2)]
    exact Filter.image_mem_map
      ((hW.isOpenEmbedding_subtypeVal.isOpenMap O hO).mem_nhds ⟨a, ha, rfl⟩)
  obtain ⟨j, hj, hjs, -, hji⟩ := exists_identification_of_isOpenEmbedding (e := e₁)
    contMDiff_subtype_val hW.isOpenEmbedding_subtypeVal hvb
  obtain ⟨j', hj', hjs', -, hji'⟩ := exists_identification_of_isOpenEmbedding (e := e') hφ hφo hφb
  have hf := isLocalFrameOn_mpullback_of_bijective he₁ contMDiff_subtype_val hvb
  have hf' := isLocalFrameOn_mpullback_of_bijective he' hφ hφb
  set f := fun i => mpullback (𝓡 3) (𝓡 3) (Subtype.val : S → Y.carrier) (e₁ i)
  set f' := fun i => mpullback (𝓡 3) (𝓡 3) φ (e' i)
  have hR : ∀ x : S, ∃ R : Matrix (Fin 3) (Fin 3) ℝ, R * Rᵀ = 1 ∧ R.det = 1 ∧
      frameMatrix hf' f x = R := fun x => by
    obtain ⟨R, hR1, hR2, hR3⟩ := hrot x x.2
    refine ⟨R, hR1, hR2, frameMatrix_eq_of_forall_eq_sum_smul hf' fun i => (hφb x).1 ?_⟩
    have h1 : f i x = e₁ i (x : Y.carrier) := by
      have := mfderiv_mpullback_of_bijective (hvb x) (e₁ i)
      rwa [hvd] at this
    rw [hφd, h1, hR3 i, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, map_smul, mfderiv_mpullback_of_bijective (hφb x),
      mfderiv_mpullback_of_bijective
        ((hd _ (hWU x.2)).mfderivToContinuousLinearEquiv (by simp)).bijective]
  have h : IsFrameOverlap hf' f e₁ e' j j' :=
    ⟨hji, hji', hjs, hjs', fun x => by obtain ⟨R, h1, -, h3⟩ := hR x; rw [h3]; exact h1,
      fun x => by obtain ⟨R, -, h2, h3⟩ := hR x; rw [h3]; exact h2⟩
  -- directions correspond
  have hdir : ∀ (X : Y.Field) (X' : Y'.Field),
      (∀ x ∈ U, mfderiv (𝓡 3) (𝓡 3) G x (X x) = X' (G x)) →
      ∀ x : S, direction he₁ X (j x) = frameMatrix hf' f x *ᵥ direction he' X' (j' x) := by
    intro X X' hXX x
    set v := mpullback (𝓡 3) (𝓡 3) (Subtype.val : S → Y.carrier) X
    have hv : mfderiv (𝓡 3) (𝓡 3) (Subtype.val : S → Y.carrier) x (v x) = X x :=
      mfderiv_mpullback_of_bijective (hvb x) X
    rw [← Cylinder.direction_eq_of_identification (he := he₁) (he' := hf) (u' := v) hji
        (hjs ▸ mem_univ x) (by rw [hj]; exact hv),
      ← Cylinder.direction_eq_of_identification (he := he') (he' := hf') (u' := v) hji'
        (hjs' ▸ mem_univ x) (by
          rw [hj']
          show mfderiv (𝓡 3) (𝓡 3) φ x (v x) = X' (G x)
          rw [hφd, ← hXX x (hWU x.2)]
          rw [hvd] at hv
          exact congrArg _ hv),
      direction_eq_mulVec hf' hf (h.orthogonal x) v]
  have : LocallyCompactSpace S :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) S
  have hKS : IsCompact (Subtype.val ⁻¹' K : Set S) :=
    hW.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage' hK
      (fun x hx => ⟨⟨x, hKW hx⟩, rfl⟩)
  have hoffj : ∀ y ∉ j '' (Subtype.val ⁻¹' K), direction he₁ X₁ y = direction he₁ X₂ y :=
    fun y hy => by
      have hyK : y ∉ K := fun hyK => hy ⟨⟨y, hKW hyK⟩, hyK, by rw [hj]⟩
      simp only [direction, hoff y hyK]
  have hoffj' : ∀ y ∉ j' '' (Subtype.val ⁻¹' K), direction he' X₁' y = direction he' X₂' y :=
    fun y hy => by
      have hyK : y ∉ G '' K := by
        rintro ⟨a, ha, rfl⟩
        exact hy ⟨⟨a, hKW ha⟩, ha, by rw [hj']⟩
      simp only [direction, hoff' y hyK]
  have h₁ := hX X₁ (by simp)
  have h₂ := hX X₂ (by simp)
  have h₁' := hX' X₁' (by simp)
  have h₂' := hX' X₂' (by simp)
  rw [closedParity_eq_turnParity he₁ hpos₁ h₁ h₁.1 h₁.2,
    closedParity_eq_turnParity he₁ hpos₁ h₁ h₂.1 h₂.2,
    closedParity_eq_turnParity he' hpos' h₁' h₁'.1 h₁'.2,
    closedParity_eq_turnParity he' hpos' h₁' h₂'.1 h₂'.2]
  have hd₁ := hdir X₁ X₁' fun x hx => (hcorr x hx).1
  exact h.turnParity_mul_eq finrank_euclideanSpace_fin hf he₁ he' h₁ h₁' hd₁ _ _ _ _
    (fun y => dotProduct_direction_self he₁ X₁ (h₁.2 y))
    (fun y => dotProduct_direction_self he₁ X₂ (h₂.2 y))
    (fun y => dotProduct_direction_self he' X₁' (h₁'.2 y))
    (fun y => dotProduct_direction_self he' X₂' (h₂'.2 y))
    hd₁ (hdir X₂ X₂' fun x hx => (hcorr x hx).2) hKS hoffj hoffj'

end SeibergWitten.TorsionSide.TorusManifold

end
