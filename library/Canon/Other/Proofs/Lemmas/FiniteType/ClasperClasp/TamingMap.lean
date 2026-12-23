import Canon.Other.Proofs.Lemmas.FiniteType.ClasperClasp.Placement
import Canon.Other.Proofs.Lemmas.FiniteType.ClasperClasp.Tubes

/-!
# The placed exchange

The exchange of the clasp, carried into the box by the placement and continued by the identity,
is the gluing map of a surgery on the two ovals which gives space back.

## Main results

* `Canon.ClaspModel.exists_placed_gluing`
-/

noncomputable section

open Set Topology Function Module Filter
open scoped Manifold ContDiff

namespace Canon.ClaspModel

open UnknotTube (V contDiff_coord)
open ClasperCharts (flipLinear flipLinear_apply)

open scoped Classical in
/-- The exchange in the box, continued by the identity. -/
def placedExchange (x : V) : V :=
  if x ∈ range place then place (spaceExchange (invFun place x)) else x

/-- The placed exchange on the image of the placement. -/
lemma placedExchange_place (v : V) : placedExchange (place v) = place (spaceExchange v) := by
  rw [placedExchange, if_pos (mem_range_self v), leftInverse_invFun injective_place v]

/-- The right oval. -/
def rightOval : Set V := flipLinear '' leftOval

/-- The placement carries the clasp onto the two ovals. -/
lemma place_image_clasp : place '' (circleA ∪ circleB) = leftOval ∪ rightOval := by
  rw [image_union, place_image_circleA, ← flipLinear_image_circleA, rightOval,
    ← place_image_circleA, image_image, image_image]
  simp only [place_flipLinear]

/-- The placed exchange is the identity outside the image of a ball. -/
lemma placedExchange_eq_self {x : V} (hx : x ∉ place '' {v | sq3 v ≤ 10000}) :
    placedExchange x = x := by
  by_cases h : x ∈ range place
  · obtain ⟨v, rfl⟩ := h
    have hv : 10000 ≤ sq3 v := le_of_not_ge fun h => hx ⟨v, h, rfl⟩
    rw [placedExchange_place, (spaceExchange_eq_self hv).2]
  · rw [placedExchange, if_neg h]

/-- The image of the ball is closed. -/
lemma isClosed_place_ball : IsClosed (place '' {v | sq3 v ≤ 10000}) := by
  refine (IsCompact.image ?_ place_props.1.continuous).isClosed
  refine (isCompact_closedBall (0 : V) 100).of_isClosed_subset
    (isClosed_le (by unfold sq3; fun_prop) continuous_const) fun v hv => ?_
  rw [mem_closedBall_zero_iff, ← pow_le_pow_iff_left₀ (norm_nonneg v) (by norm_num) two_ne_zero,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  have : sq3 v ≤ 10000 := hv
  rw [sq3] at this
  linarith

/-- Near a point of the complement of the ovals the placed exchange is either the identity or
the exchange in the coordinates of the placement. -/
lemma eventually_placedExchange {x : V} (hx : x ∉ leftOval ∪ rightOval) :
    placedExchange =ᶠ[𝓝 x] id ∨ ∃ v, v ∈ claspComplement ∧ place v = x := by
  by_cases h : x ∈ range place
  · obtain ⟨v, rfl⟩ := h
    exact .inr ⟨v, fun hv => hx (place_image_clasp ▸ mem_image_of_mem place hv), rfl⟩
  · refine .inl ?_
    filter_upwards [isClosed_place_ball.isOpen_compl.mem_nhds
      (fun hm => h (image_subset_range _ _ hm))] with y hy
    exact placedExchange_eq_self hy

/-- The placed exchange is smooth off the ovals. -/
lemma contMDiffAt_placedExchange {x : V} (hx : x ∉ leftOval ∪ rightOval) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ placedExchange x := by
  rcases eventually_placedExchange hx with h | ⟨v, hv, rfl⟩
  · exact contMDiffAt_id.congr_of_eventuallyEq h
  obtain ⟨Φ, hvΦ, hΦ⟩ := place_props.2.1 v
  have hmem : place v ∈ Φ.target := hΦ hvΦ ▸ Φ.map_source hvΦ
  have hsymm : Φ.symm (place v) = v := by rw [hΦ hvΦ]; exact Φ.left_inv hvΦ
  have hs : ContMDiffAt (𝓡 3) (𝓡 3) ∞ Φ.symm (place v) :=
    Φ.symm.contMDiffOn_toFun.contMDiffAt (Φ.open_target.mem_nhds hmem)
  have hc : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (place ∘ spaceExchange) (Φ.symm (place v)) := by
    rw [hsymm]
    exact (contDiff_place.contDiffAt.comp v (contDiffAt_spaceExchange hv).1).contMDiffAt
  refine (hc.comp (place v) hs).congr_of_eventuallyEq ?_
  filter_upwards [Φ.open_target.mem_nhds hmem] with y hy
  have hy' : Φ.symm y ∈ Φ.source := Φ.map_target hy
  have e : place (Φ.symm y) = y := by rw [hΦ hy']; exact Φ.right_inv hy
  conv_lhs => rw [← e, placedExchange_place]
  rfl

/-- The placed exchange preserves orientation off the ovals. -/
lemma preserves_placedExchange {x : V} (hx : x ∉ leftOval ∪ rightOval) :
    PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) placedExchange x := by
  rcases eventually_placedExchange hx with h | ⟨v, hv, rfl⟩
  · exact (preservesOrientationAt_id x).congr h
  refine (place_props.2.2 v).of_comp_right ?_
    ((contMDiffAt_placedExchange hx).mdifferentiableAt (by simp))
    (contDiff_place.contMDiff.mdifferentiable (by simp) v)
  refine PreservesOrientationAt.congr ((place_props.2.2 (spaceExchange v)).comp
    (preserves_spaceExchange hv) (contDiff_place.contMDiff.mdifferentiable (by simp) _)
    ((contDiffAt_spaceExchange hv).1.contMDiffAt.mdifferentiableAt (by simp))) ?_
  exact .of_forall placedExchange_place

/-- The placed exchange is injective off the ovals and maps their complement onto itself. -/
lemma bijOn_placedExchange :
    BijOn placedExchange (leftOval ∪ rightOval)ᶜ (leftOval ∪ rightOval)ᶜ := by
  rw [← place_image_clasp]
  have hoff : ∀ v, place v ∈ (place '' (circleA ∪ circleB))ᶜ ↔ v ∈ claspComplement := fun v => by
    simp [claspComplement, injective_place.mem_set_image]
  refine ⟨fun x hx => ?_, fun x hx y hy e => ?_, fun x hx => ?_⟩
  · by_cases h : x ∈ range place
    · obtain ⟨v, rfl⟩ := h
      rw [placedExchange_place, hoff]
      exact (spaceExchange_mem ((hoff v).1 hx)).1
    · rwa [placedExchange, if_neg h]
  · by_cases h : x ∈ range place <;> by_cases h' : y ∈ range place
    · obtain ⟨v, rfl⟩ := h
      obtain ⟨w, rfl⟩ := h'
      rw [placedExchange_place, placedExchange_place] at e
      rw [bijOn_spaceExchange.injOn ((hoff v).1 hx) ((hoff w).1 hy) (injective_place e)]
    · obtain ⟨v, rfl⟩ := h
      rw [placedExchange_place, placedExchange, if_neg h'] at e
      exact absurd ⟨_, e⟩ h'
    · obtain ⟨w, rfl⟩ := h'
      rw [placedExchange_place, placedExchange, if_neg h] at e
      exact absurd ⟨_, e.symm⟩ h
    · rwa [placedExchange, if_neg h, placedExchange, if_neg h'] at e
  · by_cases h : x ∈ range place
    · obtain ⟨v, rfl⟩ := h
      obtain ⟨w, hw, hwv⟩ := bijOn_spaceExchange.surjOn ((hoff v).1 hx)
      exact ⟨place w, (hoff w).2 hw, by rw [placedExchange_place, hwv]⟩
    · exact ⟨x, hx, by rw [placedExchange, if_neg h]⟩

/-- The half turn preserves the orientation of space. -/
lemma preserves_flipLinear (v : V) :
    PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) flipLinear v := by
  refine Clasper.preservesOrientationAt_affine
    (flipLinear : V →L[ℝ] V).hasFDerivAt ?_
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, flipLinear_apply]

/-- In any neighbourhood of the left oval, and its half turn, there are tubes about the ovals,
each with its real annulus in the plane of its oval, for which the placed exchange is the gluing
map of a surgery giving space back. -/
theorem exists_placed_gluing {U : Set V} (hU : IsOpen U) (hsub : leftOval ⊆ U) :
    ∃ τ σ : Fin 1 × Bool → Circle × ℂ → V,
      IsFramedSurgeryGluing (standardOrientation 3) (standardOrientation 3) τ σ placedExchange ∧
      coreCircle (τ (0, false)) = leftOval ∧ coreCircle (τ (0, true)) = rightOval ∧
      range (τ (0, false)) ⊆ U ∧ range (τ (0, true)) ⊆ flipLinear '' U ∧
      ∀ z (t : ℝ), τ (0, false) (z, (t : ℂ)) 2 = 0 ∧ τ (0, true) (z, (t : ℂ)) 1 = 0 := by
  obtain ⟨hpe, hpl, hpo⟩ := place_props
  obtain ⟨δ, hδ, hδ', hrange⟩ := exists_tubeA_subset (hU.preimage hpe.continuous)
    (image_subset_iff.1 (place_image_circleA.trans_subset hsub))
  have hA := isOrientedTube_tubeA hδ hδ'
  have hB := hA.comp_of_subset (o₁ := standardOrientation 3) (ψ := flipLinear) (subset_univ _)
    flipLinear.injective.injOn (fun p _ => flipLinear.toDiffeomorph.isLocalDiffeomorph p)
    (fun p _ => preserves_flipLinear p)
  have hcore : ∀ (f : V → V) (t : Circle × ℂ → V), coreCircle (f ∘ t) = f '' coreCircle t :=
    fun f t => by rw [coreCircle, coreCircle, ← range_comp]; rfl
  have hcA : coreCircle (place ∘ tubeA δ) = leftOval := by
    rw [hcore, coreCircle_tubeA hδ hδ', place_image_circleA]
  have hcB : coreCircle (place ∘ flipLinear ∘ tubeA δ) = rightOval := by
    rw [hcore, hcore, coreCircle_tubeA hδ hδ', image_image, rightOval, ← place_image_circleA,
      image_image]
    simp only [place_flipLinear]
  obtain ⟨⟨eA, lA, cA⟩, eB, lB, cB⟩ := newTube_props hδ hδ'
  let τ : Fin 1 × Bool → Circle × ℂ → V := fun i =>
    place ∘ cond i.2 (flipLinear ∘ tubeA δ) (tubeA δ)
  let σ : Fin 1 × Bool → Circle × ℂ → V := fun i =>
    place ∘ cond i.2 (newTubeB δ) (newTubeA δ)
  have hsA : coreCircle (place ∘ newTubeA δ) = rightOval := by
    rw [hcore, cA, ← flipLinear_image_circleA, image_image, rightOval, ← place_image_circleA,
      image_image]
    simp only [place_flipLinear]
  have hsB : coreCircle (place ∘ newTubeB δ) = leftOval := by
    rw [hcore, cB, place_image_circleA]
  have hU' : (⋃ i, coreCircle (τ i)) = leftOval ∪ rightOval := by
    ext x
    simp only [τ, mem_iUnion, mem_union, Prod.exists, Bool.exists_bool, Fin.exists_fin_one,
      cond_false, cond_true, hcA, hcB]
  have hU'' : (⋃ i, coreCircle (σ i)) = leftOval ∪ rightOval := by
    ext x
    simp only [σ, mem_iUnion, mem_union, Prod.exists, Bool.exists_bool, Fin.exists_fin_one,
      cond_false, cond_true, hsA, hsB, or_comm]
  refine ⟨τ, σ, ?_, hcA, hcB, ?_, ?_, fun z t => ⟨?_, ?_⟩⟩
  · refine ⟨⟨?_, ?_, inferInstance⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun p _ h => absurd h (not_isBoundaryPoint p)⟩
    · rintro ⟨i, _ | _⟩
      · exact hA.comp_of_subset (subset_univ _) hpe.injective.injOn (fun p _ => hpl p)
          fun p _ => hpo p
      · exact hB.comp_of_subset (subset_univ _) hpe.injective.injOn (fun p _ => hpl p)
          fun p _ => hpo p
    · rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩ hne <;>
        simp only [τ, cond_false, cond_true, range_comp place]
      · exact absurd (by rw [Subsingleton.elim i j]) hne
      · exact (disjoint_image_iff hpe.injective).2 (disjoint_tubeA_flip hδ hδ')
      · exact (disjoint_image_iff hpe.injective).2 (disjoint_tubeA_flip hδ hδ').symm
      · exact absurd (by rw [Subsingleton.elim i j]) hne
    · rintro ⟨i, _ | _⟩
      exacts [hpe.comp eA, hpe.comp eB]
    · rintro ⟨i, _ | _⟩ p
      exacts [(lA p).comp _ _ (hpl _), (lB p).comp _ _ (hpl _)]
    · have hd : Disjoint leftOval rightOval := by
        rw [← hcA, ← hcB, hcore, hcore, coreCircle_tubeA hδ hδ', ← coreCircle_tubeA hδ hδ']
        exact (disjoint_image_iff hpe.injective).2 ((disjoint_tubeA_flip hδ hδ').mono
          (coreCircle_subset_range _) (coreCircle_subset_range _))
      rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩ hne <;>
        simp only [σ, cond_false, cond_true, hsA, hsB]
      · exact absurd (by rw [Subsingleton.elim i j]) hne
      · exact hd.symm
      · exact hd
      · exact absurd (by rw [Subsingleton.elim i j]) hne
    · rw [hU']
      exact fun x hx => (contMDiffAt_placedExchange hx).contMDiffWithinAt
    · rw [hU']; exact bijOn_placedExchange.injOn
    · rw [hU', hU'']; exact bijOn_placedExchange.image_eq
    · intro p hp
      refine preserves_placedExchange fun hm => ?_
      rw [← hU'] at hm
      obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      exact hp i hi
    · rintro ⟨i, _ | _⟩ z x hx <;>
        simp only [τ, σ, cond_false, cond_true, comp_apply, placedExchange_place]
      · rw [(spaceExchange_tubeA hδ hδ' z hx).1]
      · rw [(spaceExchange_tubeA hδ hδ' z hx).2]
  · rintro _ ⟨p, rfl⟩
    exact hrange (mem_range_self p)
  · rintro _ ⟨p, rfl⟩
    exact ⟨place (tubeA δ p), hrange (mem_range_self p), (place_flipLinear _).symm⟩
  · exact place_two_eq_zero (tubeA_ofReal_two z t)
  · show place (flipLinear (tubeA δ (z, t))) 1 = 0
    rw [place_flipLinear, flipLinear_apply]
    simpa using place_two_eq_zero (tubeA_ofReal_two z t)

end Canon.ClaspModel

end
