import Canon.Other.Proofs.Lemmas.LinkHomology.Lee.DegreeBound
import Canon.Other.Proofs.Lemmas.LinkHomology.Lee.Monomial
import Canon.Other.Proofs.Lemmas.LinkHomology.ReidemeisterTwo.Homology

/-!
# Lee homology at a second Reidemeister move

The splitting of the bracket at a second move holds for every Frobenius algebra of the family, in
particular for Lee's, and the maps to and from the surviving summand do not lower the quantum
degree. So the two Lee homologies are isomorphic as filtered spaces. The maps commute with the
exchange of the label at points off the bigon, so the canonical classes correspond.
-/

namespace Canon.LinkHomology

open KhovanovGenerator

namespace ReidemeisterTwoData

open UnorientedDiagram

variable {R : Type*} [CommRing R] {D D' : LinkDiagram} (M : ReidemeisterTwoData D D')

/-- In the resolution `01` every point shares its circle with one off the bigon. -/
theorem exists_not_inner (x : MarkedPoint D'.toUnorientedDiagram) :
    ∃ q, ¬ M.IsInnerPoint q ∧ ∀ B, M.crossingA ∉ B → markedCircle q B = markedCircle x B := by
  by_cases hx : M.IsInnerPoint x
  swap
  · exact ⟨x, hx, fun _ _ => rfl⟩
  obtain ⟨y, rfl, hy⟩ := hx
  have hn : ∀ u, ¬ M.IsInner (M.crossingA, u) →
      ¬ M.IsInnerPoint (.inl (M.crossingA, u)) := fun u hu ⟨z, hz, h⟩ =>
    hu (Sum.inl.inj hz ▸ h)
  have key : ∀ B, M.crossingA ∉ B →
      D'.stateSetoid B (M.crossingA, M.s + 1) (M.crossingA, M.s) ∧
      D'.stateSetoid B (M.crossingA, M.s + 2) (M.crossingA, M.s + 3) ∧
      D'.stateSetoid B (M.crossingA, M.s + 1) (M.crossingB, M.t) ∧
      D'.stateSetoid B (M.crossingA, M.s + 2) (M.crossingB, M.t + 1) := fun B ha => by
    have pa := (smoothPartner_even B M.crossingA M.s_even).2 ha
    exact ⟨.rel _ _ (Or.inr pa.2.1), .rel _ _ (Or.inr pa.2.2.1),
      .trans _ _ _ (.rel _ _ (Or.inr pa.2.1)) (.rel _ _ (Or.inl M.edge_s)),
      .trans _ _ _ (.rel _ _ (Or.inr pa.2.2.1)) (.rel _ _ (Or.inl M.edge_s_add_three))⟩
  rcases hy with rfl | rfl | rfl | rfl
  exacts [⟨_, hn _ M.not_isInner_a₁, fun B ha => (markedCircle_inl_eq_iff B).2 (key B ha).1⟩,
    ⟨_, hn _ M.not_isInner_a₂, fun B ha => (markedCircle_inl_eq_iff B).2 (key B ha).2.1⟩,
    ⟨_, hn _ M.not_isInner_a₁, fun B ha => (markedCircle_inl_eq_iff B).2 (key B ha).2.2.1⟩,
    ⟨_, hn _ M.not_isInner_a₂, fun B ha => (markedCircle_inl_eq_iff B).2 (key B ha).2.2.2⟩]

variable (hD' : D'.IsPlanar)
include hD'

/-- The map onto the surviving summand intertwines every marked point of `D` with one of `D'`. -/
theorem exists_intertwines_survivor (p : MarkedPoint D.toUnorientedDiagram) :
    ∃ q, Intertwines (IsCancellableSquare.survivor
        (bracketDifferential ℚ D'.toUnorientedDiagram 0 1) (M.onSmallCircle ℚ .one)
        (M.project ℚ) ∘ₗ M.transfer ℚ) p q := by
  obtain ⟨q, hq, hqp⟩ := M.exists_not_inner (M.identify p)
  refine ⟨q, Intertwines.comp (q := M.identify p) ?_ ?_⟩
  · have h01 : Intertwines (M.project ℚ (false, true)) (M.identify p) q := by
      refine intertwines_supportProjection (fun g => Iff.rfl) fun g hg => (hqp g.state ?_).symm
      simpa [resolution] using (Prod.ext_iff.1 hg).1
    refine Intertwines.sub h01 (Intertwines.comp (q := q) ?_ (Intertwines.comp (q := q)
      (intertwines_supportProjection (fun g => Iff.rfl) fun _ _ => rfl)
      (Intertwines.comp (intertwines_bracketDifferential hD' q) h01)))
    refine intertwines_adjoinCircle fun B B' h₁ h₂ h₃ => ?_
    obtain ⟨ha, hb⟩ := M.inter_eq_singleton_iff.1 h₂
    have hB : B = insert M.crossingB B' := by
      refine eq_of_inter_sdiff h₁ h₃.symm ?_
        (Finset.insert_sdiff_of_mem _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      rw [Finset.insert_inter_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), h₂]
      exact Finset.pair_comm _ _
    refine ⟨fun e => hq ((M.markedCircle_small ha hb).1 e), fun x hx => ?_⟩
    rw [hB]
    exact M.markedCircle_iff₁₁ hD' ha hb (fun h => hx ((M.markedCircle_small ha hb).2 h)) hq
  · refine intertwines_transferChains fun B B' _ h₂ h₃ x => ?_
    obtain rfl : B' = M.liftState B := eq_of_inter_sdiff h₂ h₃ (M.inter_liftState B).1
      (by rw [(M.inter_liftState B).2, Finset.sdiff_empty])
    exact M.circlesAgree_identify B x p

include M in
/-- The second Reidemeister move gives a filtered isomorphism of Lee homology that respects the
canonical classes. -/
theorem monomialEquivalent (hD : D.IsPlanar) : MonomialEquivalent D D' := by
  classical
  have hint := M.exists_intertwines_survivor hD'
  have hsq := M.isCancellableSquare (R := ℚ) (η := 0) (τ := 1) hD'
  set d := leeDifferential D'
  replace hsq : IsCancellableSquare d (M.onSmallCircle ℚ .one) (M.retraction ℚ) (M.project ℚ) :=
    hsq
  choose k hk _hT using fun g => M.exists_isIdentified (R := ℚ) g
  set back := LinearMap.funLeft ℚ ℚ k
  set S := IsCancellableSquare.survivor d (M.onSmallCircle ℚ .one) (M.project ℚ)
  set P := IsCancellableSquare.retractSurvivor d (M.retraction ℚ) (M.project ℚ)
  have hback : ∀ v, back (M.transfer ℚ v) = v := fun v => funext fun g => M.transfer_apply v (hk g)
  have hto : ∀ v, M.transfer ℚ (back v) = M.project ℚ (false, true) v :=
    fun v => funext fun k' => by
    rw [project_apply]
    split_ifs with hk'
    · obtain ⟨g, hg⟩ := M.exists_isIdentified_of_resolution k' hk'
      rw [M.transfer_apply _ hg]
      exact congrArg v ((hk g).eq hg)
    · exact M.transfer_apply_eq_zero _ hk'
  have hbackdeg : RaisesDegreeBy ℚ back (-1) := fun k' g hg => by
    show (Pi.single k' (1 : ℚ) : _ → ℚ) (k g) = 0
    refine Pi.single_eq_of_ne (fun e => hg ?_) _
    have := (hk g).degree_eq.2
    rw [e] at this
    omega
  have hd := raisesDegreeBy_leeDifferential hD'
  have hu := (M.raisesBidegree_onSmallCircle_one (R := ℚ) hD').raisesDegreeBy
  have hr := (M.raisesBidegree_retraction (R := ℚ) hD').raisesDegreeBy
  have hpr : ∀ i, RaisesDegreeBy ℚ (M.project ℚ i) 0 := fun i =>
    raisesDegreeBy_supportProjection _
  have hS : RaisesDegreeBy ℚ S 0 :=
    (hpr _).sub (by simpa [LinearMap.comp_assoc] using
      (((hpr (false, true)).comp hd).comp (hpr (true, true))).comp hu)
  have hP : RaisesDegreeBy ℚ P 0 := by
    have hid : RaisesDegreeBy ℚ
        (LinearMap.id : (KhovanovGenerator D'.toUnorientedDiagram → ℚ) →ₗ[ℚ] _) 0 :=
      raisesBidegree_id.raisesDegreeBy
    have h : RaisesDegreeBy ℚ (d ∘ₗ M.retraction ℚ) 0 := zero_add (0 : ℤ) ▸ hr.comp hd
    exact zero_add (0 : ℤ) ▸ (hid.sub h).comp (hpr (false, true))
  obtain ⟨hp, hn⟩ := M.numCrossings_signs
  refine MonomialEquivalent.of_chainMaps hD hD' (S ∘ₗ M.transfer ℚ) (back ∘ₗ P)
    (c := -1) (c' := -1) (by norm_num) (by norm_num) (fun v => ?_) (fun v => ?_)
    (fun j v hv => ((M.raisesBidegree_transfer (R := ℚ)).raisesDegreeBy.comp hS).mem_leeFiltration
      (by simp [hp, hn]; ring) hv)
    (fun j v hv => (hP.comp hbackdeg).mem_leeFiltration (by simp [hp, hn]; ring) hv)
    (fun v _ => ⟨0, ?_⟩) (fun z hz => ?_)
    fun i j hij => SurvivingState.ext_colourAt fun p => hij p (hint p)
  · show d (S (M.transfer ℚ v)) = _
    rw [hsq.d_survivor, M.project_transfer,
      show M.project ℚ (false, true) (d (M.transfer ℚ v)) =
        -M.transfer ℚ (leeDifferential D v) from M.differential_transfer v, map_neg]
    simp [S]
  · refine M.transfer_injective ?_
    have h := M.differential_transfer (η := (0 : ℚ)) (τ := 1) (back (P v))
    rw [hto, show M.project ℚ (false, true) (P v) = P v from hsq.pr_self _ _] at h
    show M.transfer ℚ (leeDifferential D (back (P v))) = _
    rw [map_smul, LinearMap.comp_apply, hto, neg_one_smul, ← hsq.retractSurvivor_d]
    rw [show M.project ℚ (false, true) (M.project ℚ (false, true) (d (P v))) =
      M.project ℚ (false, true) (d (P v)) from hsq.pr_self _ _]
    exact (neg_eq_iff_eq_neg.2 h).symm
  · show v - back (P (S (M.transfer ℚ v))) = _
    rw [hsq.retractSurvivor_survivor, M.project_transfer, hback, sub_self, map_zero]
  · obtain ⟨y, hy⟩ := hsq.exists_sub_survivor_eq hz
    refine ⟨y, ?_⟩
    show z - S (M.transfer ℚ (back (P z))) = _
    rw [hto, hsq.survivor_pr₀₁]
    exact hy

end ReidemeisterTwoData

end Canon.LinkHomology
