/-
Parities of fields on closed pieces along diffeomorphisms and segments.
-/
import Canon.Lemmas.Manifold.FrameDiffeomorph
import Canon.Lemmas.SeibergWitten.Pullback.Configuration
import Canon.Lemmas.SeibergWitten.Reduction.Main
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.Matching
import Canon.Lemmas.SeibergWitten.TurnDefect.Naturality
import Canon.Lemmas.SeibergWitten.TurnDefect.VectorField

/-!
# The parity of a field on a closed piece

The parity of a field is that read in any positive frame with any field of the spinor bundle.  So
it is natural along orientation preserving diffeomorphisms and constant along segments of fields
without zeros.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.closedParity_eq_turnParity`: the parity in any frame.
* `SeibergWitten.TorsionSide.TorusManifold.closedParity_pushField`: naturality.
* `SeibergWitten.TorsionSide.TorusManifold.closedParity_eq_of_segment`: constancy along segments.
-/

open scoped Manifold ContDiff
open Set Function Manifold Module

noncomputable section

namespace SeibergWitten.TorsionSide

namespace TorusManifold

variable {Y Y' : TorusManifold}

/-- A compact manifold with torus ends has none: the closed half of an end is not compact. -/
theorem numEnds_eq_zero_of_compactSpace (Y : TorusManifold) [CompactSpace Y.carrier] :
    Y.numEnds = 0 := by
  by_contra h
  let i : Fin Y.numEnds := ⟨0, Nat.pos_of_ne_zero h⟩
  have hK : IsCompact {p : Torus × ℝ | 0 ≤ p.2} :=
    (Y.isOpenEmbedding_torusEnd i).isInducing.isCompact_iff.2
      (Y.isClosed_image_torusEnd i).isCompact
  have hs : Prod.snd '' {p : Torus × ℝ | 0 ≤ p.2} = Ici (0 : ℝ) :=
    Subset.antisymm (image_subset_iff.2 fun p hp => hp) fun t ht => ⟨(((1, 1) : Torus), t), ht, rfl⟩
  have h3 := hK.image continuous_snd
  rw [hs] at h3
  exact not_bddAbove_Ici _ h3.bddAbove

/-- The joint smoothness of a segment of fields. -/
private theorem contMDiff_segment {X X' : Y.Field}
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) Y.carrier))
    (hX' : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X' x⟩ : TangentBundle (𝓡 3) Y.carrier)) :
    ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3).tangent ∞ fun p : ℝ × Y.carrier =>
      (⟨p.2, (1 - p.1) • X p.2 + p.1 • X' p.2⟩ : TangentBundle (𝓡 3) Y.carrier) := by
  intro p
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_snd, ?_⟩
  set T := trivializationAt (EuclideanSpace ℝ (Fin 3))
    (TangentSpace (𝓡 3) : Y.carrier → Type _) p.2
  have h : ∀ {Z : Y.Field},
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 3) Y.carrier)) →
      ContMDiffAt (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (fun q : ℝ × Y.carrier => (T ⟨q.2, Z q.2⟩).2) p := fun {Z} hZ =>
    ContMDiffAt.comp (g := fun x => (T ⟨x, Z x⟩).2) p
      (Bundle.contMDiffAt_totalSpace.1 (hZ p.2)).2 contMDiffAt_snd
  refine ((((contMDiffAt_const (c := (1 : ℝ))).sub contMDiffAt_fst).smul (h hX)).add
    (contMDiffAt_fst.smul (h hX'))).congr_of_eventuallyEq ?_
  filter_upwards [(T.open_baseSet.preimage continuous_snd).mem_nhds
    (mem_baseSet_trivializationAt (EuclideanSpace ℝ (Fin 3))
      (TangentSpace (𝓡 3) : Y.carrier → Type _) p.2 :)] with q hq
  show (T ⟨q.2, (1 - q.1) • X q.2 + q.1 • X' q.2⟩).2 = _
  rw [(T.linear ℝ hq).map_add, (T.linear ℝ hq).map_smul, (T.linear ℝ hq).map_smul]
  rfl

variable {e : Fin 3 → Y.Field}

/-- **The parity of a field in any positive frame**, with any field of the spinor bundle. -/
theorem closedParity_eq_turnParity [CompactSpace Y.carrier]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hpos : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = Y.orientation.toFun x)
    {u : Y.Field}
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y.carrier)) ∧ ∀ x, u x ≠ 0)
    {X : Y.Field}
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) Y.carrier))
    (hX0 : ∀ x, X x ≠ 0) :
    Y.closedParity X = turnParity finrank_euclideanSpace_fin he hu (q := direction he X)
      (contMDiff_direction he X hX hX0) := by
  have h : ((Y.numEnds = 0 ∧
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) Y.carrier)) ∧
      ∀ x, X x ≠ 0) ∧
      ∃ (e : Fin 3 → Y.Field)
        (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ),
        ∀ x, ((he.toBasisAt (mem_univ x)).reindex
          (finCongr finrank_euclideanSpace_fin.symm)).orientation = Y.orientation.toFun x :=
    ⟨⟨⟨numEnds_eq_zero_of_compactSpace Y, hX⟩, hX0⟩, e, he, hpos⟩
  have hpos' := h.2.choose_spec.choose_spec
  rw [closedParity, dif_pos h]
  exact turnParity_eq_of_vectorField finrank_euclideanSpace_fin h.2.choose_spec.choose he
    (fun x => det_frameMatrix_pos_of_orientation_eq h.2.choose_spec.choose he _ x
      ((hpos' x).trans (hpos x).symm))
    _ hu (Q := fun _ => X) (hX.comp contMDiff_snd) (fun _ => hX0) _ _

/-- Naturality, where the parity of the field is read in a frame. -/
private theorem closedParity_pushField_of_frame [CompactSpace Y.carrier]
    (Ψ : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y'.carrier)
    (hΨ : Y.orientation.Preserves Y'.orientation Ψ)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hpos : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = Y.orientation.toFun x)
    {X : Y.Field}
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) Y.carrier))
    (hX0 : ∀ x, X x ≠ 0) : Y'.closedParity (pushField Ψ X) = Y.closedParity X := by
  have hcpt : CompactSpace Y'.carrier := Ψ.toHomeomorph.compactSpace
  have he' := isLocalFrameOn_pushFrame Ψ he
  have hF : ∀ x i, mfderiv (𝓡 3) (𝓡 3) Ψ x (e i x) = pushFrame Ψ e i (Ψ x) := fun x i =>
    (pushFrame_apply Ψ e i x).symm
  have hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, e 0 x⟩ : TangentBundle (𝓡 3) Y.carrier)) ∧ ∀ x, e 0 x ≠ 0 :=
    ⟨contMDiff_totalSpace_of_isLocalFrameOn he 0,
      fun x => (he.linearIndependent (mem_univ x)).ne_zero 0⟩
  have hu' : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun y => (⟨y, pushFrame Ψ e 0 y⟩ : TangentBundle (𝓡 3) Y'.carrier)) ∧
        ∀ y, pushFrame Ψ e 0 y ≠ 0 :=
    ⟨contMDiff_totalSpace_of_isLocalFrameOn he' 0,
      fun y => (he'.linearIndependent (mem_univ y)).ne_zero 0⟩
  rw [closedParity_eq_turnParity he hpos hu hX hX0,
    closedParity_eq_turnParity he' (orientation_pushFrame finrank_euclideanSpace_fin
      finrank_euclideanSpace_fin Ψ hΨ he he' hpos) hu' (contMDiff_pushField Ψ hX)
      (pushField_ne_zero Ψ hX0)]
  exact (turnParity_eq_of_diffeomorph finrank_euclideanSpace_fin he' he hF hu' hu _
    (fun y => dotProduct_direction_self he' _ (pushField_ne_zero Ψ hX0 y)) _
    fun x => direction_eq_of_diffeomorph hF (fun z => (pushField_apply Ψ X z).symm) x).symm

/-- Either the parity of a field is read in a positive frame, or it is `1`. -/
private theorem exists_frame_or_closedParity_eq_one (Z : TorusManifold) (X : Z.Field) :
    (∃ (e : Fin 3 → Z.Field) (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ),
      (∀ x, ((he.toBasisAt (mem_univ x)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation = Z.orientation.toFun x) ∧
      CompactSpace Z.carrier ∧
      (ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) Z.carrier)) ∧
      ∀ x, X x ≠ 0) ∨ Z.closedParity X = 1 := by
  unfold closedParity
  split_ifs with h
  · obtain ⟨⟨⟨hZ, hX⟩, hX0⟩, e, he, hpos⟩ := h
    exact Or.inl ⟨e, he, hpos, Z.compactSpace_of_numEnds_eq_zero hZ, hX, hX0⟩
  · exact Or.inr rfl

/-- **Parities are natural along orientation preserving diffeomorphisms.** -/
theorem closedParity_pushField (Ψ : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y'.carrier)
    (hΨ : Y.orientation.Preserves Y'.orientation Ψ) (X : Y.Field) :
    Y'.closedParity (pushField Ψ X) = Y.closedParity X := by
  rcases exists_frame_or_closedParity_eq_one Y X with ⟨e, he, hpos, hcpt, hX, hX0⟩ | h
  · exact closedParity_pushField_of_frame Ψ hΨ he hpos hX hX0
  rcases exists_frame_or_closedParity_eq_one Y' (pushField Ψ X) with
    ⟨e, he, hpos, hcpt, hX, hX0⟩ | h'
  · have := closedParity_pushField_of_frame Ψ.symm hΨ.diffeomorph_symm he hpos hX hX0
    rw [pushField_symm_pushField] at this
    exact this.symm
  · rw [h, h']

/-- **Parities are constant along segments of smooth fields without zeros**, the parameter
running from zero to one. -/
theorem closedParity_eq_of_segment_Icc (X X' : Y.Field)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) Y.carrier))
    (hX' : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X' x⟩ : TangentBundle (𝓡 3) Y.carrier))
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, (1 - s) • X x + s • X' x ≠ 0) :
    Y.closedParity X = Y.closedParity X' := by
  have hX0 : ∀ x, X x ≠ 0 := fun x h => h0 0 (left_mem_Icc.2 zero_le_one) x (by simp [h])
  have hX0' : ∀ x, X' x ≠ 0 := fun x h => h0 1 (right_mem_Icc.2 zero_le_one) x (by simp [h])
  by_cases hc : Y.numEnds = 0 ∧ ∃ (e : Fin 3 → Y.Field)
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ),
      ∀ x, ((he.toBasisAt (mem_univ x)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation = Y.orientation.toFun x
  · obtain ⟨hY, e, he, hpos⟩ := hc
    have hcpt := Y.compactSpace_of_numEnds_eq_zero hY
    obtain ⟨θ, hθ⟩ : ∃ θ : ℝ → ℝ, θ = Real.smoothTransition := ⟨_, rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ Q : ℝ → Y.Field, Q = fun s x => (1 - θ s) • X x + θ s • X' x := ⟨_, rfl⟩
    have hQ0 : Q 0 = X := by funext x; simp [hQ, hθ, Real.smoothTransition.zero]
    have hQ1 : Q 1 = X' := by funext x; simp [hQ, hθ, Real.smoothTransition.one]
    have hQs : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3).tangent ∞
        fun p : ℝ × Y.carrier => (⟨p.2, Q p.1 p.2⟩ : TangentBundle (𝓡 3) Y.carrier) := by
      rw [hQ, hθ]
      exact (contMDiff_segment hX hX').comp
        ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
    have hQne : ∀ s x, Q s x ≠ 0 := fun s x => by
      rw [hQ, hθ]
      exact h0 _ ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩ x
    have hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        (fun x => (⟨x, e 0 x⟩ : TangentBundle (𝓡 3) Y.carrier)) ∧ ∀ x, e 0 x ≠ 0 :=
      ⟨contMDiff_totalSpace_of_isLocalFrameOn he 0,
        fun x => (he.linearIndependent (mem_univ x)).ne_zero 0⟩
    clear hQ
    subst hQ0 hQ1
    rw [closedParity_eq_turnParity he hpos hu hX hX0,
      closedParity_eq_turnParity he hpos hu hX' hX0']
    exact turnParity_eq_of_vectorField finrank_euclideanSpace_fin he he
      (fun x => det_frameMatrix_pos_of_orientation_eq he he
        (Equiv.refl (Fin 3)) x rfl) hu hu
      hQs hQne _ _
  · rw [closedParity, closedParity, dif_neg fun h => hc ⟨h.1.1.1, h.2⟩,
      dif_neg fun h => hc ⟨h.1.1.1, h.2⟩]

/-- **Parities are constant along segments of smooth fields without zeros.** -/
theorem closedParity_eq_of_segment (X X' : Y.Field)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) Y.carrier))
    (hX' : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X' x⟩ : TangentBundle (𝓡 3) Y.carrier))
    (h0 : ∀ (s : ℝ) x, (1 - s) • X x + s • X' x ≠ 0) :
    Y.closedParity X = Y.closedParity X' :=
  closedParity_eq_of_segment_Icc X X' hX hX' fun s _ => h0 s

end TorusManifold

end SeibergWitten.TorsionSide

end
