import Canon.Other.Proofs.Lemmas.LinkHomology.ReidemeisterTwo.SmallCircle

/-!
# The bracket of a diagram inside that of a second Reidemeister move

The generators of the resolution `01` correspond to those of the diagram before the move, with
height and degree one higher, and the differential of the part is minus that of the diagram.
-/

namespace Canon.LinkHomology

open KhovanovGenerator

variable {R : Type*} [CommRing R] {η τ : R} {D : UnorientedDiagram}

theorem differentialCoeff_of_insert {h t : R} {g k : KhovanovGenerator D}
    {c : Fin D.numCrossings} (hc : c ∉ g.state) (hk : k.state = insert c g.state) :
    differentialCoeff h t g k =
      (-1) ^ (g.state.filter fun b => c < b).card * edgeCoeff h t c g k := by
  rw [differentialCoeff, Finset.sum_eq_single c ?_ (by simp), if_pos ⟨hc, hk⟩]
  intro a _ hac
  refine if_neg fun ⟨ha, hka⟩ => hac ?_
  have : a ∈ insert c g.state := hk ▸ hka ▸ Finset.mem_insert_self a _
  exact (Finset.mem_insert.1 this).resolve_right ha

theorem differentialCoeff_eq_zero_of_forall {h t : R} {g k : KhovanovGenerator D}
    (H : ∀ c, c ∉ g.state → k.state ≠ insert c g.state) : differentialCoeff h t g k = 0 :=
  Finset.sum_eq_zero fun c _ => if_neg fun ⟨hc, hk⟩ => H c hc hk

namespace ReidemeisterTwoData

open UnorientedDiagram

variable {D D' : LinkDiagram} (M : ReidemeisterTwoData D D')

/-- `k` is the generator of the resolution `01` that corresponds to `g`. -/
structure IsIdentified (g : KhovanovGenerator D.toUnorientedDiagram)
    (k : KhovanovGenerator D'.toUnorientedDiagram) : Prop where
  state_eq : k.state = M.liftState g.state
  label_eq : ∀ p, k.label (markedCircle (M.identify p) k.state) =
    g.label (markedCircle p g.state)

theorem inter_liftState (B : Finset (Fin D.numCrossings)) :
    M.liftState B ∩ {M.crossingA, M.crossingB} = {M.crossingB} ∧
      M.liftState B \ {M.crossingA, M.crossingB} = B.image M.old := by
  constructor <;> ext c
  · simp only [liftState, Finset.mem_inter, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨?_, fun h => ⟨Or.inr h, Or.inr h⟩⟩
    rintro ⟨⟨d, -, rfl⟩ | h, hS⟩
    · exact hS.elim (fun h => absurd h (M.old_ne_crossingA d)) id
    · exact h
  · simp only [liftState, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨⟨d, hd, rfl⟩ | rfl, -, hb⟩
      exacts [⟨d, hd, rfl⟩, absurd rfl hb]
    · rintro ⟨d, hd, rfl⟩
      exact ⟨Or.inl ⟨d, hd, rfl⟩, M.old_ne_crossingA d, M.old_ne_crossingB d⟩

theorem exists_identify_state (B : Finset (Fin D.numCrossings))
    (q : MarkedPoint D'.toUnorientedDiagram) :
    ∃ p, markedCircle q (M.liftState B) = markedCircle (M.identify p) (M.liftState B) :=
  (M.exists_identify q).imp fun _ h =>
    h _ (M.crossingA_not_mem_liftState B) (M.crossingB_mem_liftState B)

/-- The identification on generators. -/
theorem exists_isIdentified (g : KhovanovGenerator D.toUnorientedDiagram) :
    ∃ k, M.IsIdentified g k ∧ M.transfer R (Pi.single g 1) = Pi.single k 1 := by
  obtain ⟨k, hs, hl, hT⟩ := exists_transferChains_single (R := R) (S := ∅) (E := ∅)
    (e := M.old) (φ := mapPoint M.old M.freeCircle) g (Finset.inter_empty _)
    (M.inter_liftState g.state).1 (by rw [(M.inter_liftState g.state).2, Finset.sdiff_empty])
    (fun p q => (M.circlesAgree_identify g.state p q).1) (M.exists_identify_state g.state)
  exact ⟨k, ⟨hs, hl⟩, hT⟩

variable {M}

theorem IsIdentified.resolution_eq {g : KhovanovGenerator D.toUnorientedDiagram}
    {k : KhovanovGenerator D'.toUnorientedDiagram} (h : M.IsIdentified g k) :
    M.resolution k = (false, true) := by
  simp [resolution, h.state_eq, M.crossingA_not_mem_liftState, M.crossingB_mem_liftState]

theorem IsIdentified.eq {g : KhovanovGenerator D.toUnorientedDiagram}
    {k k' : KhovanovGenerator D'.toUnorientedDiagram} (h : M.IsIdentified g k)
    (h' : M.IsIdentified g k') : k = k' := by
  obtain ⟨B, l⟩ := k
  obtain ⟨B', l'⟩ := k'
  obtain rfl : B = M.liftState g.state := h.state_eq
  obtain rfl : B' = M.liftState g.state := h'.state_eq
  refine generator_ext rfl fun q => ?_
  obtain ⟨p, hp⟩ := M.exists_identify_state g.state q
  show l _ = l' _
  rw [hp]
  exact (h.label_eq p).trans (h'.label_eq p).symm

theorem IsIdentified.eq_left {g g' : KhovanovGenerator D.toUnorientedDiagram}
    {k : KhovanovGenerator D'.toUnorientedDiagram} (h : M.IsIdentified g k)
    (h' : M.IsIdentified g' k) : g = g' := by
  have hs : g.state = g'.state := by
    ext c
    rw [← M.old_mem_liftState, ← M.old_mem_liftState, ← h.state_eq, h'.state_eq]
  exact generator_ext hs fun p => (h.label_eq p).symm.trans (h'.label_eq p)

variable (M)

theorem exists_isIdentified_of_resolution (k : KhovanovGenerator D'.toUnorientedDiagram)
    (hk : M.resolution k = (false, true)) : ∃ g, M.IsIdentified g k := by
  simp [resolution] at hk
  let B := Finset.univ.filter fun c => M.old c ∈ k.state
  have hB : k.state = M.liftState B := by
    ext c
    by_cases ha : c = M.crossingA
    · subst ha; simp [hk.1, M.crossingA_not_mem_liftState]
    · by_cases hb : c = M.crossingB
      · subst hb; simp [hk.2, M.crossingB_mem_liftState]
      · obtain ⟨c₀, rfl⟩ := M.exists_old_of_ne ha hb
        simp [M.old_mem_liftState, B]
  obtain ⟨g, hs, hl⟩ := exists_generator B
    (fun p => k.label (markedCircle (M.identify p) k.state))
    fun p q hpq => congrArg k.label (hB ▸ (M.circlesAgree_identify B p q).2 hpq)
  exact ⟨g, ⟨hs ▸ hB, fun p => (hl p).symm⟩⟩

theorem transfer_single_apply (g : KhovanovGenerator D.toUnorientedDiagram)
    (k : KhovanovGenerator D'.toUnorientedDiagram) [Decidable (M.IsIdentified g k)] :
    M.transfer R (Pi.single g 1) k = if M.IsIdentified g k then 1 else 0 := by
  obtain ⟨k₀, hk₀, hT⟩ := M.exists_isIdentified (R := R) g
  rw [hT, Pi.single_apply]
  exact if_congr ⟨fun h => h ▸ hk₀, fun h => h.eq hk₀⟩ rfl rfl

theorem transfer_apply (v : KhovanovGenerator D.toUnorientedDiagram → R)
    {g : KhovanovGenerator D.toUnorientedDiagram} {k : KhovanovGenerator D'.toUnorientedDiagram}
    (h : M.IsIdentified g k) : M.transfer R v k = v g := by
  classical
  refine apply_eq_of_single ?_ (fun g' hg' => ?_) v
  · rw [M.transfer_single_apply, if_pos h]
  · rw [M.transfer_single_apply, if_neg fun h' => hg' (h'.eq_left h)]

theorem transfer_apply_eq_zero (v : KhovanovGenerator D.toUnorientedDiagram → R)
    {k : KhovanovGenerator D'.toUnorientedDiagram} (hk : M.resolution k ≠ (false, true)) :
    M.transfer R v k = 0 := by
  classical
  refine apply_eq_zero_of_single (fun g => ?_) v
  rw [M.transfer_single_apply, if_neg fun h => hk h.resolution_eq]

theorem transfer_injective : Function.Injective (M.transfer R) := fun v w hvw => funext fun g => by
  obtain ⟨k, hk, -⟩ := M.exists_isIdentified (R := R) g
  rw [← M.transfer_apply v hk, ← M.transfer_apply w hk, hvw]

/-- The differential of the part `01` is minus that of `D`. -/
theorem differential_transfer (v : KhovanovGenerator D.toUnorientedDiagram → R) :
    supportProjection R D'.toUnorientedDiagram (fun k => M.resolution k = (false, true))
        (bracketDifferential R D'.toUnorientedDiagram η τ (M.transfer R v)) =
      -M.transfer R (bracketDifferential R D.toUnorientedDiagram η τ v) := by
  refine eqOn_supportedChains (P := fun _ => True)
    (T := supportProjection R D'.toUnorientedDiagram (fun k => M.resolution k = (false, true)) ∘ₗ
      bracketDifferential R D'.toUnorientedDiagram η τ ∘ₗ M.transfer R)
    (T' := -(M.transfer R ∘ₗ bracketDifferential R D.toUnorientedDiagram η τ))
    (fun g _ => ?_) (fun g hg => absurd trivial hg)
  obtain ⟨k, hk, hT⟩ := M.exists_isIdentified (R := R) g
  funext k'
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, hT, supportProjection_apply,
    Pi.neg_apply]
  by_cases hk' : M.resolution k' = (false, true)
  swap
  · rw [if_neg hk', M.transfer_apply_eq_zero _ hk', neg_zero]
  obtain ⟨g', hg'⟩ := M.exists_isIdentified_of_resolution k' hk'
  rw [if_pos hk', M.transfer_apply _ hg', bracketDifferential_single, bracketDifferential_single]
  have hmem : ∀ {c}, M.old c ∈ k.state ↔ c ∈ g.state := fun {c} => by
    rw [hk.state_eq, M.old_mem_liftState]
  by_cases H : ∃ c, c ∉ g.state ∧ g'.state = insert c g.state
  · obtain ⟨c, hc, hgc⟩ := H
    have hkc : k'.state = insert (M.old c) k.state := by
      rw [hg'.state_eq, hk.state_eq, hgc, liftState, Finset.image_insert, Finset.insert_union]
      rfl
    rw [differentialCoeff_of_insert (fun h => hc (hmem.1 h)) hkc,
      differentialCoeff_of_insert hc hgc]
    have hedge : edgeCoeff η τ (M.old c) k k' = edgeCoeff η τ c g g' :=
      edgeCoeff_transport (φ := M.identify) (hk.state_eq ▸ M.circlesAgree_identify g.state)
        (hg'.state_eq ▸ M.circlesAgree_identify g'.state) hk.label_eq hg'.label_eq (fun _ => rfl)
        fun q => Or.inl ((M.exists_identify q).imp fun p hp =>
          ⟨hk.state_eq ▸ hp _ (M.crossingA_not_mem_liftState _) (M.crossingB_mem_liftState _),
            hg'.state_eq ▸ hp _ (M.crossingA_not_mem_liftState _) (M.crossingB_mem_liftState _)⟩)
    have hcard : (k.state.filter fun b => M.old c < b).card =
        (g.state.filter fun b => c < b).card + 1 := by
      rw [hk.state_eq, liftState, Finset.filter_union, Finset.filter_singleton,
        if_pos ((M.old_lt_crossingA c).trans M.crossingA_lt_crossingB), Finset.filter_image,
        Finset.card_union_of_disjoint, Finset.card_image_of_injective _ M.old_injective,
        Finset.card_singleton]
      · rfl
      · simp [M.old_ne_crossingB]
    rw [hedge, hcard, pow_succ]
    ring
  · push Not at H
    rw [differentialCoeff_eq_zero_of_forall H, neg_zero]
    refine differentialCoeff_eq_zero_of_forall fun c hc hkc => ?_
    have hA : M.crossingA ∉ k'.state := hg'.state_eq ▸ M.crossingA_not_mem_liftState _
    have hB : M.crossingB ∈ k.state := hk.state_eq ▸ M.crossingB_mem_liftState _
    have hca : c ≠ M.crossingA := fun h => hA (hkc ▸ h ▸ Finset.mem_insert_self c k.state)
    obtain ⟨c₀, rfl⟩ := M.exists_old_of_ne hca fun h => hc (h ▸ hB)
    refine H c₀ (fun h => hc (hmem.2 h)) ?_
    ext d
    rw [← M.old_mem_liftState, ← hg'.state_eq, hkc, Finset.mem_insert, hmem, Finset.mem_insert,
      M.old_injective.eq_iff]

variable {M}

theorem IsIdentified.degree_eq {g : KhovanovGenerator D.toUnorientedDiagram}
    {k : KhovanovGenerator D'.toUnorientedDiagram} (h : M.IsIdentified g k) :
    k.bracketHeight = g.bracketHeight + 1 ∧ k.bracketDegree = g.bracketDegree + 1 := by
  obtain ⟨B', l'⟩ := k
  obtain rfl : B' = M.liftState g.state := h.state_eq
  have hcard : ((M.liftState g.state).card : ℤ) = g.state.card + 1 := by
    rw [liftState, Finset.card_union_of_disjoint (by simp [M.old_ne_crossingB]),
      Finset.card_image_of_injective _ M.old_injective, Finset.card_singleton]
    norm_cast
  refine ⟨hcard, ?_⟩
  choose π hπ using markedCircle_surjective (D := D.toUnorientedDiagram) g.state
  let F : D.Circle g.state → D'.Circle (M.liftState g.state) := fun C =>
    markedCircle (M.identify (π C)) (M.liftState g.state)
  have hinj : Function.Injective F := fun C C' hCC => by
    rw [← hπ C, ← hπ C']
    exact (M.circlesAgree_identify g.state _ _).1 hCC
  have hsurj : Function.Surjective F := fun C' => by
    obtain ⟨q, rfl⟩ := markedCircle_surjective _ C'
    obtain ⟨p, hp⟩ := M.exists_identify_state g.state q
    refine ⟨markedCircle p g.state, ?_⟩
    rw [hp]
    exact (M.circlesAgree_identify g.state _ p).2 (hπ _)
  have hsum : ∑ C', (l' C').degree = ∑ C, (g.label C).degree :=
    (Fintype.sum_bijective F ⟨hinj, hsurj⟩ _ _ fun C => by
      have := h.label_eq (π C)
      rw [hπ] at this
      exact (congrArg KhovanovLabel.degree this).symm).symm
  show (∑ C', (l' C').degree) + ((M.liftState g.state).card : ℤ) = _
  rw [hsum, hcard, KhovanovGenerator.bracketDegree]
  ring

variable (M)

theorem raisesBidegree_transfer : RaisesBidegree R (M.transfer R) (1, 1) := fun g => by
  obtain ⟨k, hk, hT⟩ := M.exists_isIdentified (R := R) g
  rw [hT]
  exact single_mem_supportedChains ⟨hk.degree_eq.1, hk.degree_eq.2⟩ 1

theorem range_transfer :
    LinearMap.range (M.transfer R) = supportedChains R D'.toUnorientedDiagram
      (fun k => M.resolution k = (false, true)) := by
  classical
  refine le_antisymm ?_ fun w hw => ?_
  · rintro _ ⟨v, rfl⟩ k hk
    exact M.transfer_apply_eq_zero v hk
  · choose k hk _hT using fun g => M.exists_isIdentified (R := R) g
    refine ⟨fun g => w (k g), funext fun k' => ?_⟩
    by_cases hk' : M.resolution k' = (false, true)
    · obtain ⟨g, hg⟩ := M.exists_isIdentified_of_resolution k' hk'
      rw [M.transfer_apply _ hg, (hk g).eq hg]
    · rw [M.transfer_apply_eq_zero _ hk', hw k' hk']

end ReidemeisterTwoData

end Canon.LinkHomology
