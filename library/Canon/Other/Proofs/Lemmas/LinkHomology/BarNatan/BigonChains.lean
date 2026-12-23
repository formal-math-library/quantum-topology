import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.EntryClasses
import Canon.Other.Proofs.Lemmas.LinkHomology.MoveMaps.HeightSign
import Canon.Other.Proofs.Lemmas.LinkHomology.ReidemeisterTwo.Homology

/-!
# The formal map of a second move on Khovanov chains

The entries of Bar-Natan's map of a second move give `(-1)^n ρ₂`, `n` the number of negative
crossings: the saddle with a disc on the small circle is the edge followed by the unit there.
-/

noncomputable section

namespace Canon.LinkHomology.ReidemeisterTwoData

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory KhovanovGenerator

variable {R : Type*} [CommRing R] {D D' : LinkDiagram} (M : ReidemeisterTwoData D D')
  {hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar}
  {hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar}

theorem liftState_eq (B : Finset (Fin D.numCrossings)) :
    M.liftState B = insert M.crossingB (B.image M.old) :=
  Finset.union_singleton ..

/-- A point of the bigon moves off it along the one arc that it lies on where `b` has the
`1`-smoothing. -/
theorem exists_not_inner_of_mem (q : MarkedPoint D'.toUnorientedDiagram) :
    ∃ q', ¬ M.IsInnerPoint q' ∧ ∀ B, M.crossingB ∈ B → markedCircle q' B = markedCircle q B := by
  by_cases hq : M.IsInnerPoint q
  swap
  · exact ⟨q, hq, fun _ _ => rfl⟩
  obtain ⟨x, rfl, hx⟩ := hq
  have h₂ : ¬ M.IsInnerPoint (.inl (M.crossingB, M.t + 2)) := fun ⟨y, hy, h⟩ =>
    M.not_isInner_b₂ (Sum.inl.inj hy ▸ h)
  have h₃ : ¬ M.IsInnerPoint (.inl (M.crossingB, M.t + 3)) := fun ⟨y, hy, h⟩ => by
    have := (M.isInner_crossingB_iff _).1 (Sum.inl.inj hy ▸ h)
    revert this
    generalize M.t = u
    revert u; decide
  have hrel : ∀ B, M.crossingB ∈ B →
      D'.stateSetoid B (M.crossingB, M.t + 3) (M.crossingB, M.t) ∧
      D'.stateSetoid B (M.crossingB, M.t + 3) (M.crossingA, M.s) ∧
      D'.stateSetoid B (M.crossingB, M.t + 2) (M.crossingB, M.t + 1) ∧
      D'.stateSetoid B (M.crossingB, M.t + 2) (M.crossingA, M.s + 3) := fun B hb => by
    have pb := (smoothPartner_even B M.crossingB M.t_even).1 hb
    have ha : D'.stateSetoid B (M.crossingB, M.t + 3) (M.crossingB, M.t) :=
      .rel _ _ (Or.inr pb.2.2.2)
    have hc : D'.stateSetoid B (M.crossingB, M.t + 2) (M.crossingB, M.t + 1) :=
      .rel _ _ (Or.inr pb.2.2.1)
    exact ⟨ha, .trans _ _ _ ha (.rel _ _ (Or.inl M.edge_t)), hc,
      .trans _ _ _ hc (.rel _ _ (Or.inl M.edge_t_add_one))⟩
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨_, h₃, fun B hb => (markedCircle_inl_eq_iff B).2 (hrel B hb).2.1⟩
  · exact ⟨_, h₂, fun B hb => (markedCircle_inl_eq_iff B).2 (hrel B hb).2.2.2⟩
  · exact ⟨_, h₃, fun B hb => (markedCircle_inl_eq_iff B).2 (hrel B hb).1⟩
  · exact ⟨_, h₂, fun B hb => (markedCircle_inl_eq_iff B).2 (hrel B hb).2.2.1⟩

theorem inter_insert_crossingA (B : Finset (Fin D.numCrossings)) :
    insert M.crossingA (B.image M.old) ∩ {M.crossingA, M.crossingB} = {M.crossingA} ∧
      insert M.crossingA (B.image M.old) \ {M.crossingA, M.crossingB} = B.image M.old := by
  have h : ∀ c ∈ B.image M.old, c ≠ M.crossingA ∧ c ≠ M.crossingB := fun c hc => by
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hc
    exact ⟨M.old_ne_crossingA d, M.old_ne_crossingB d⟩
  constructor <;> ext c <;>
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] <;>
    have := h c <;> tauto

/-- Out of `01` the component of the differential into `11` is minus the edge at `a`. -/
theorem differentialComponent_straight {g : KhovanovGenerator D.toUnorientedDiagram}
    {k₁ k : KhovanovGenerator D'.toUnorientedDiagram} (hk₁ : M.IsIdentified g k₁)
    (hk : k.state ∩ {M.crossingA, M.crossingB} = {M.crossingA, M.crossingB}) :
    differentialComponent R D'.toUnorientedDiagram {M.crossingA, M.crossingB} {M.crossingB}
        {M.crossingA, M.crossingB} (Pi.single k₁ 1) k =
      if k.state = insert M.crossingA k₁.state then -edgeCoeff (0 : R) 0 M.crossingA k₁ k
      else 0 := by
  classical
  have haS : M.crossingA ∉ k₁.state := hk₁.state_eq ▸ M.crossingA_not_mem_liftState _
  simp only [differentialComponent, LinearMap.comp_apply]
  rw [supportProjection_single, if_pos (hk₁.state_eq ▸ (M.inter_liftState _).1),
    supportProjection_apply, if_pos hk, bracketDifferential_single]
  split_ifs with hst
  · rw [differentialCoeff_of_insert haS hst, show k₁.state.filter (fun b => M.crossingA < b) =
      {M.crossingB} from ?_, Finset.card_singleton, pow_one, neg_one_mul]
    ext b
    simp only [hk₁.state_eq, M.liftState_eq, Finset.mem_filter, Finset.mem_insert, Finset.mem_image,
      Finset.mem_singleton]
    refine ⟨?_, fun h => ⟨.inl h, h ▸ M.crossingA_lt_crossingB⟩⟩
    rintro ⟨h | ⟨d, -, rfl⟩, hlt⟩
    exacts [h, absurd hlt (lt_asymm (M.old_lt_crossingA d))]
  · refine differentialCoeff_eq_zero_of_forall fun c hc hkc => ?_
    have ha : M.crossingA ∈ k.state :=
      Finset.mem_of_mem_inter_left (hk.symm ▸ Finset.mem_insert_self _ _)
    rw [hkc, Finset.mem_insert, or_iff_left haS] at ha
    exact hst (ha ▸ hkc)

/-- The saddle with a disc on the small circle is the edge at `a` followed by the unit. -/
theorem entryValue_crossingA {g : KhovanovGenerator D.toUnorientedDiagram}
    {k₁ g' : KhovanovGenerator D'.toUnorientedDiagram} (hk₁ : M.IsIdentified g k₁)
    (hA : g'.state = insert M.crossingA (g.state.image M.old)) :
    ((entryValue (hD := hD) (hD' := hD') (pointSurface ℤ hD hD' g.state g'.state fun p q =>
        markedCircle (M.identify p) (insert M.crossingB (g.state.image M.old)) =
            markedCircle q (insert M.crossingB (g.state.image M.old)) ∧
          markedCircle q g'.state ≠ markedCircle (.inl (M.crossingA, M.s)) g'.state)
      g.label g'.label : ℤ) : R) =
      adjoinCircle R D'.toUnorientedDiagram {M.crossingA, M.crossingB}
        {M.crossingA, M.crossingB} {M.crossingA} (.inl (M.crossingA, M.s)) .one
        (-differentialComponent R D'.toUnorientedDiagram {M.crossingA, M.crossingB} {M.crossingB}
          {M.crossingA, M.crossingB} (Pi.single k₁ 1)) g' := by
  classical
  have hP' := isPlanar_of_ofLinkDiagram hD'
  have hS : k₁.state = insert M.crossingB (g.state.image M.old) :=
    hk₁.state_eq.trans (M.liftState_eq _)
  have haS : M.crossingA ∉ k₁.state := hk₁.state_eq ▸ M.crossingA_not_mem_liftState _
  have hb : M.crossingB ∉ g'.state := by
    simp [hA, M.old_ne_crossingB, M.crossingA_ne_crossingB.symm]
  have ha : M.crossingA ∈ g'.state := hA ▸ Finset.mem_insert_self _ _
  have hU : insert M.crossingA k₁.state = insert M.crossingB g'.state := by
    rw [hS, hA, Finset.insert_comm]
  have hUE : insert M.crossingA k₁.state ∩ {M.crossingA, M.crossingB} =
      {M.crossingA, M.crossingB} :=
    Finset.inter_eq_right.2 (by simp [Finset.insert_subset_iff, hS])
  have hoff : ∀ q, markedCircle q g'.state ≠ markedCircle (.inl (M.crossingA, M.s)) g'.state ↔
      ¬ M.IsInnerPoint q := fun q => not_congr (M.markedCircle_small ha hb)
  refine entryValue_saddle_disc (hD := hD) (hD' := hD') R hP' g k₁ g' (φ := M.identify)
    (hk₁.state_eq ▸ M.circlesAgree_identify g.state)
    (fun q => hk₁.state_eq ▸ M.exists_identify_state g.state q) hk₁.label_eq haS hUE
    (hA ▸ (M.inter_insert_crossingA g.state).1) ?_ ?_ ?_
    (fun p q h => hS ▸ h) ?_ _ fun k hk => ?_
  · rw [hU, Finset.insert_sdiff_of_mem _ (by simp)]
  · intro q q' hq hq'
    rw [hU]
    exact M.markedCircle_iff₁₁ hP' ha hb ((hoff q).1 hq) ((hoff q').1 hq')
  · intro q
    obtain ⟨q', hq', hB⟩ := M.exists_not_inner_of_mem q
    have hbS : M.crossingB ∈ k₁.state := hS ▸ Finset.mem_insert_self _ _
    exact ⟨q', (hoff q').2 hq', hB _ hbS, hB _ (Finset.mem_insert_of_mem hbS)⟩
  · intro q hq
    obtain ⟨p, hp⟩ := M.exists_identify_state g.state q
    exact ⟨p, (M.liftState_eq g.state ▸ hp).symm, hq⟩
  · rw [Pi.neg_apply, M.differentialComponent_straight hk₁ (hk ▸ hUE), if_pos hk, neg_neg]

/-- The entries of the formal map of a second move give `(-1)^n ρ₂`. -/
theorem entryChains_formalEntry {v : KhovanovGenerator D.toUnorientedDiagram → R}
    {w : KhovanovGenerator D'.toUnorientedDiagram → R} (h : M.Corresponds R v w) :
    entryChains R (M.formalEntry ℤ hD hD') v = (-1 : R) ^ D.numNegative • w := by
  classical
  set L : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D'.toUnorientedDiagram → R) :=
    (LinearMap.id - M.onSmallCircle R .one ∘ₗ differentialComponent R D'.toUnorientedDiagram
      {M.crossingA, M.crossingB} {M.crossingB} {M.crossingA, M.crossingB}) ∘ₗ
        M.transfer R ∘ₗ heightSign R D
  obtain rfl : w = L v := h
  suffices entryChains R (M.formalEntry ℤ hD hD') = (-1 : R) ^ D.numNegative • L from
    LinearMap.congr_fun this v
  refine chains_ext R fun g g' => ?_
  obtain ⟨k₁, hk₁, hT⟩ := M.exists_isIdentified (R := R) g
  have hS : k₁.state = insert M.crossingB (g.state.image M.old) :=
    hk₁.state_eq.trans (M.liftState_eq _)
  set w₀ := differentialComponent R D'.toUnorientedDiagram {M.crossingA, M.crossingB}
    {M.crossingB} {M.crossingA, M.crossingB} (Pi.single k₁ 1) with hw₀
  have hL : L (Pi.single g 1) g' = (-1 : R) ^ (g.state.card + D.numNegative) *
      ((if g' = k₁ then 1 else 0) +
        adjoinCircle R D'.toUnorientedDiagram {M.crossingA, M.crossingB}
          {M.crossingA, M.crossingB} {M.crossingA} (.inl (M.crossingA, M.s)) .one (-w₀) g') := by
    have hs : heightSign R D (Pi.single g 1) =
        (-1 : R) ^ (g.state.card + D.numNegative) • Pi.single g 1 := by
      funext k
      by_cases hk : k = g
      · subst hk; simp [heightSign_apply]
      · simp [heightSign_apply, hk]
    simp only [L, LinearMap.comp_apply, hs, map_smul, hT, LinearMap.sub_apply, LinearMap.id_apply,
      Pi.smul_apply, Pi.sub_apply, Pi.single_apply, map_neg, Pi.neg_apply, smul_eq_mul,
      ← sub_eq_add_neg, w₀, onSmallCircle]
  have hss : (-1 : R) ^ D.numNegative * (-1) ^ (g.state.card + D.numNegative) =
      (-1) ^ g.state.card := by
    rw [← pow_add]
    exact neg_one_pow_congr (by simp [parity_simps]; tauto)
  rw [LinearMap.smul_apply, Pi.smul_apply, hL, entryChains_single, smul_eq_mul, ← mul_assoc, hss]
  have hdeg : g.homologicalDegree = g'.homologicalDegree ↔ g'.state.card = g.state.card + 1 := by
    show (g.state.card : ℤ) - D.numNegative = g'.state.card - D'.numNegative ↔ _
    rw [M.numCrossings_signs.2]
    omega
  have hentry : ∀ {e : StateHom ℤ hD hD' g.state g'.state} (c : Fin D'.numCrossings),
      (∀ d, M.old d ≠ c) → g'.state = insert c (g.state.image M.old) →
      M.formalEntry ℤ hD hD' g.state g'.state = e →
      (if g.homologicalDegree = g'.homologicalDegree then
        (((-1) ^ (g.state.card.choose 2 + g'.state.card.choose 2) *
          entryValue (hD := hD) (hD' := hD') (M.formalEntry ℤ hD hD' g.state g'.state)
            g.label g'.label : ℤ) : R) else 0) =
        (-1 : R) ^ g.state.card *
          ((entryValue (hD := hD) (hD' := hD') e g.label g'.label : ℤ) : R) := by
    intro e c hc hg' he
    have hcard : g'.state.card = g.state.card + 1 := by
      rw [hg', Finset.card_insert_of_notMem (by simpa using fun d _ => hc d),
        Finset.card_image_of_injective _ M.old_injective]
    rw [if_pos (hdeg.2 hcard), he, hcard, Nat.choose_succ_succ', Nat.choose_one_right,
      Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    congr 1
    exact neg_one_pow_congr (by simp [parity_simps]; tauto)
  by_cases hstraight : g'.state = insert M.crossingB (g.state.image M.old)
  · rw [hentry _ M.old_ne_crossingB hstraight (if_pos hstraight),
      adjoinCircle_apply_eq_zero _ fun k _ hF _ => absurd (Finset.mem_of_mem_inter_left
        (hF.symm ▸ Finset.mem_singleton_self M.crossingA))
          (by simp [hstraight, M.crossingA_ne_crossingB, M.old_ne_crossingA]), add_zero]
    refine congrArg (_ * ·) ?_
    refine (congrArg (fun n : ℤ => (n : R)) (entryValue_pointSurface_transfer
      ((hstraight.trans (M.liftState_eq _).symm) ▸ M.circlesAgree_identify g.state)
      (fun q => (hstraight.trans (M.liftState_eq _).symm) ▸ M.exists_identify_state g.state q)
      g.label g'.label)).trans ?_
    have hiff : (∀ p, g'.label (markedCircle (M.identify p) g'.state) =
        g.label (markedCircle p g.state)) ↔ g' = k₁ :=
      ⟨fun hl => IsIdentified.eq ⟨hstraight.trans (M.liftState_eq _).symm, hl⟩ hk₁,
        fun e => e ▸ hk₁.label_eq⟩
    refine (congrArg _ (if_congr hiff rfl rfl)).trans
        ((apply_ite (Int.cast : ℤ → R) _ _ _).trans ?_)
    rw [Int.cast_one, Int.cast_zero]
  have hne : g' ≠ k₁ := fun e => hstraight (e ▸ hS)
  rw [if_neg hne, zero_add]
  by_cases hA : g'.state = insert M.crossingA (g.state.image M.old)
  · rw [hentry _ M.old_ne_crossingA hA ((if_neg hstraight).trans (if_pos hA))]
    exact congrArg (_ * ·) (M.entryValue_crossingA hk₁ hA)
  rw [adjoinCircle_apply_eq_zero _ fun k hE hF hsd => ?_, mul_zero]
  · by_cases hh : g.homologicalDegree = g'.homologicalDegree
    · rw [if_pos hh, show M.formalEntry ℤ hD hD' g.state g'.state = 0 from
        (if_neg hstraight).trans (if_neg hA), entryValue_zero, mul_zero, Int.cast_zero]
    · rw [if_neg hh]
  · rw [Pi.neg_apply, hw₀, M.differentialComponent_straight hk₁ hE, if_neg fun hk => hA ?_,
      neg_zero]
    refine eq_of_inter_sdiff hF hsd (M.inter_insert_crossingA _).1 ?_
    rw [(M.inter_insert_crossingA _).2, hk, hS, Finset.insert_sdiff_of_mem _ (by simp),
      ← M.liftState_eq, (M.inter_liftState _).2]

end Canon.LinkHomology.ReidemeisterTwoData

end
