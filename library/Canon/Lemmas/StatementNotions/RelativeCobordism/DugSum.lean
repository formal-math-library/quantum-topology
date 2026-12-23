/-
The sum of two dug cobordisms is dug from the tangles side by side.
-/
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.Juxtaposition
import Canon.Lemmas.StatementNotions.FrontSurgery.DugFrom

/-!
# Digging along juxtaposed tangles

When two tangles are put side by side, digging along all arcs gives the sum along the side of the
cobordisms that are dug from the two.

## Main results

* `StatementNotions.RelativeCobordism.isDugFrom_of_isJuxtaposition`.
-/

open Set Topology FiniteTypeFoundations
open scoped unitInterval

noncomputable section

namespace StatementNotions.RelativeCobordism

variable {s t s' t' : ℕ}

/-- The coordinates of a flat point of a surface. -/
theorem coe_flat {n : ℕ} {q : standardSurface n} (hq : (q : Space) 2 = 0) :
    (squarePoint ((q : Space) 0) ((q : Space) 1) : Space) = q :=
  (BottomTopTangle.coe_squarePoint (abs_le.1 q.2.1) (abs_le.1 q.2.2.1)).trans
    (space_ext rfl rfl hq.symm)

/-- A point of a surface in the square is given by its coordinates. -/
theorem eq_squarePoint {n : ℕ} {q : standardSurface n} {q' : standardSurface 0}
    (e : (q' : Space) = q) : q' = squarePoint ((q : Space) 0) ((q : Space) 1) :=
  Subtype.ext (e.trans (coe_flat
    ((congrArg (fun p : Space => p 2) e).symm.trans (apply_two_eq_zero_of_square q'))).symm)

/-- **The sum of dug cobordisms is dug from the juxtaposed tangles.** -/
theorem isDugFrom_of_isJuxtaposition {B : BottomTopTangle t s} {B' : BottomTopTangle t' s'}
    {R : BottomTopTangle (t + t') (s + s')} {ι : C(B.carrier, R.carrier)}
    {κ : C(B'.carrier, R.carrier)} (H : BottomTopTangle.IsJuxtaposition B B' R ι κ)
    {M : Cobordism t s} {N : Cobordism t' s'} {P : Cobordism (t + t') (s + s')}
    (hM : IsDugFrom M B) (hN : IsDugFrom N B') (hP : Cobordism.IsTensor M N P) :
    IsDugFrom P R := by
  obtain ⟨jM, hjM, hrM, hsM, hbM, htM, hlM, huM⟩ := hM
  obtain ⟨jN, hjN, hrN, hsN, hbN, htN, hlN, huN⟩ := hN
  obtain ⟨i, j, hi, hj, hc, hm, t1, t2, b1, b2, s1, s2⟩ := hP
  have := M.compactSpace
  have := N.compactSpace
  have := P.compactSpace
  have := P.isTopologicalManifold.t2Space
  obtain ⟨J, hJi, hJj⟩ := exists_map_of_two_pieces hi.injective hj.injective hc (ι.comp jM)
    (κ.comp jN) fun a b e => by
      obtain ⟨y, z, rfl, rfl⟩ := (hm a b).1 e
      exact (H.meet _ _).2 ⟨y, z, hsM _, hsN _⟩
  have hmix : ∀ a b, ι (jM a) = κ (jN b) → i a = j b := fun a b e => by
    obtain ⟨y, z, ha, hb⟩ := (H.meet _ _).1 e
    exact (hm a b).2 ⟨y, z, hjM.injective (ha.trans (hsM _).symm),
      hjN.injective (hb.trans (hsN _).symm)⟩
  have hinj : Function.Injective J := fun u v e => by
    rcases hc.symm.subset (mem_univ u) with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases hc.symm.subset (mem_univ v) with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
      simp only [hJi, hJj, ContinuousMap.comp_apply] at e
    · rw [hjM.injective (H.injective_left e)]
    · exact hmix a b e
    · exact (hmix b a e.symm).symm
    · rw [hjN.injective (H.injective_right e)]
  have hJr : range J = R.exterior := by
    rw [← H.image_exterior, ← hrM, ← hrN, ← range_comp, ← range_comp]
    refine Subset.antisymm (fun y => ?_) ?_
    · rintro ⟨u, rfl⟩
      rcases hc.symm.subset (mem_univ u) with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · exact Or.inl ⟨a, (hJi a).symm⟩
      · exact Or.inr ⟨a, (hJj a).symm⟩
    · rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
      · exact ⟨i a, hJi a⟩
      · exact ⟨j a, hJj a⟩
  refine ⟨J, (J.continuous.isClosedEmbedding hinj).isEmbedding, hJr, fun p => ?_,
    fun q q' e => ?_, fun q q' e => ?_, fun b x θ q hq => ?_, fun b x θ q hq => ?_⟩
  · rcases exists_sideLeftCoord_or_sideRightCoord t s t' s' p with
      ⟨q, h0, h1, h2⟩ | ⟨q, h0, h1, h2⟩
    · rw [s1 p q h0 h1 h2, hJi, H.side_left p q h0 h1 h2]
      exact congrArg ι (hsM q)
    · rw [s2 p q h0 h1 h2, hJj, H.side_right p q h0 h1 h2]
      exact congrArg κ (hsN q)
  · have hq : (q : Space) 2 = 0 :=
      (congrArg (fun p : Space => p 2) e).symm.trans (apply_two_eq_zero_of_square q')
    rw [eq_squarePoint e]
    show _ = R.param (facePoint false _ _)
    rcases (range_sumLeft_union_range_sumRight s s').symm.subset (mem_univ q) with
      ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [b1, hJi, ContinuousMap.comp_apply, hbM y _ (coe_flat hq)]
      exact (H.bottom_left _ _ (abs_le.1 y.2.1) (abs_le.1 y.2.2.1)).symm
    · rw [b2, hJj, ContinuousMap.comp_apply, hbN y _ (coe_flat hq)]
      exact (H.bottom_right _ _ (abs_le.1 y.2.1) (abs_le.1 y.2.2.1)).symm
  · have hq : (q : Space) 2 = 0 :=
      (congrArg (fun p : Space => p 2) e).symm.trans (apply_two_eq_zero_of_square q')
    rw [eq_squarePoint e]
    show _ = R.param (facePoint true _ _)
    rcases (range_sumLeft_union_range_sumRight t t').symm.subset (mem_univ q) with
      ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [t1, hJi, ContinuousMap.comp_apply, htM y _ (coe_flat hq)]
      exact (H.top_left _ _ (abs_le.1 y.2.1) (abs_le.1 y.2.2.1)).symm
    · rw [t2, hJj, ContinuousMap.comp_apply, htN y _ (coe_flat hq)]
      exact (H.top_right _ _ (abs_le.1 y.2.1) (abs_le.1 y.2.2.1)).symm
  · induction b using Fin.addCases with
    | left a =>
      rw [show q = sumLeft s s' ⟨_, handleTubePoint_mem a x θ⟩ from Subtype.ext
        (hq.trans ((isSummandMap_sumLeft s s').handleTubePoint_eq a x θ _ rfl).symm), b1, hJi,
        ContinuousMap.comp_apply, hlM a x θ _ rfl]
      exact (H.tube_left (.inr a) (x, _)).symm
    | right a =>
      rw [show q = sumRight s s' ⟨_, handleTubePoint_mem a x θ⟩ from Subtype.ext
        (hq.trans ((isSummandMap_sumRight s s').handleTubePoint_eq a x θ _ rfl).symm), b2, hJj,
        ContinuousMap.comp_apply, hlN a x θ _ rfl]
      exact (H.tube_right (.inr a) (x, _)).symm
  · induction b using Fin.addCases with
    | left a =>
      rw [show q = sumLeft t t' ⟨_, handleTubePoint_mem a x θ⟩ from Subtype.ext
        (hq.trans ((isSummandMap_sumLeft t t').handleTubePoint_eq a x θ _ rfl).symm), t1, hJi,
        ContinuousMap.comp_apply, huM a x θ _ rfl]
      exact (H.tube_left (.inl a) (σ x, _)).symm
    | right a =>
      rw [show q = sumRight t t' ⟨_, handleTubePoint_mem a x θ⟩ from Subtype.ext
        (hq.trans ((isSummandMap_sumRight t t').handleTubePoint_eq a x θ _ rfl).symm), t2, hJj,
        ContinuousMap.comp_apply, huN a x θ _ rfl]
      exact (H.tube_right (.inl a) (σ x, _)).symm

end StatementNotions.RelativeCobordism

end
