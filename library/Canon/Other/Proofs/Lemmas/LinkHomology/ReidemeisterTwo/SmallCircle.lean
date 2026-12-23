import Canon.Other.Proofs.Lemmas.LinkHomology.ReidemeisterTwo.Circles

/-!
# Generators with a label on the small circle

A labelled generator of the resolution `00` or `11` and a label for the small circle give a
generator of the resolution `10`, and every generator of `10` comes in this way from one of each.
-/

namespace Canon.LinkHomology

variable {R : Type*} [CommRing R] {D D' : UnorientedDiagram}

theorem range_supportProjection (P : KhovanovGenerator D → Prop) [DecidablePred P] :
    LinearMap.range (supportProjection R D P) = supportedChains R D P :=
  le_antisymm (by rintro _ ⟨v, rfl⟩; exact supportProjection_mem v)
    fun v hv => ⟨v, supportProjection_of_mem hv⟩

/-- The value of a linear map at a generator that only one generator hits, with coefficient `1`. -/
theorem apply_eq_of_single {T : (KhovanovGenerator D → R) →ₗ[R] (KhovanovGenerator D' → R)}
    {h : KhovanovGenerator D} {k : KhovanovGenerator D'} (hh : T (Pi.single h 1) k = 1)
    (hne : ∀ g, g ≠ h → T (Pi.single g 1) k = 0) (v : KhovanovGenerator D → R) : T v k = v h := by
  conv_lhs => rw [← sum_single_smul v, map_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single h (fun g _ hg => by simp [hne g hg]) (by simp)]
  simp [hh]

theorem apply_eq_zero_of_single {T : (KhovanovGenerator D → R) →ₗ[R] (KhovanovGenerator D' → R)}
    {k : KhovanovGenerator D'} (hne : ∀ g, T (Pi.single g 1) k = 0)
    (v : KhovanovGenerator D → R) : T v k = 0 := by
  conv_lhs => rw [← sum_single_smul v, map_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun g _ => by simp [hne g]

namespace ReidemeisterTwoData

open UnorientedDiagram

variable {D D' : LinkDiagram} (M : ReidemeisterTwoData D D')

/-- How the new crossings are smoothed in a generator: `true` for the `1`-smoothing. -/
def resolution (g : KhovanovGenerator D'.toUnorientedDiagram) : Bool × Bool :=
  (decide (M.crossingA ∈ g.state), decide (M.crossingB ∈ g.state))

/-- The new crossings with the `1`-smoothing in a resolution. -/
def resolved (i : Bool × Bool) : Finset (Fin D'.numCrossings) :=
  ({M.crossingA, M.crossingB} : Finset _).filter fun c =>
    c = M.crossingA ∧ i.1 = true ∨ c = M.crossingB ∧ i.2 = true

theorem resolved_ff : M.resolved (false, false) = ∅ := by
  simp [resolved]

theorem resolved_tf : M.resolved (true, false) = {M.crossingA} := by
  ext c; simp [resolved]
  rintro rfl; exact Or.inl rfl

theorem resolved_ft : M.resolved (false, true) = {M.crossingB} := by
  ext c; simp [resolved]
  rintro rfl; exact Or.inr rfl

theorem resolved_tt : M.resolved (true, true) = {M.crossingA, M.crossingB} := by
  ext c; simp [resolved]

theorem inter_eq_resolved_iff (g : KhovanovGenerator D'.toUnorientedDiagram) (i : Bool × Bool) :
    g.state ∩ {M.crossingA, M.crossingB} = M.resolved i ↔ M.resolution g = i := by
  obtain ⟨i₁, i₂⟩ := i
  have hne := M.crossingA_ne_crossingB
  constructor
  · intro h
    have ha := congrArg (fun s => decide (M.crossingA ∈ s)) h
    have hb := congrArg (fun s => decide (M.crossingB ∈ s)) h
    simp [resolved, hne, hne.symm] at ha hb
    cases i₁ <;> cases i₂ <;> simp_all [resolution]
  · intro h
    simp only [resolution, Prod.mk.injEq] at h
    ext c
    simp only [resolved, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_filter]
    by_cases hca : c = M.crossingA
    · subst hca; cases i₁ <;> simp_all
    · by_cases hcb : c = M.crossingB
      · subst hcb; cases i₂ <;> simp_all
      · simp [hca, hcb]

theorem inter_eq_singleton_iff {B : Finset (Fin D'.numCrossings)} :
    B ∩ {M.crossingA, M.crossingB} = {M.crossingA} ↔ M.crossingA ∈ B ∧ M.crossingB ∉ B := by
  constructor
  · intro h
    refine ⟨?_, fun hb => ?_⟩
    · exact (Finset.mem_inter.1 (h.symm ▸ Finset.mem_singleton_self M.crossingA)).1
    · have : M.crossingB ∈ B ∩ {M.crossingA, M.crossingB} := by simp [hb]
      rw [h, Finset.mem_singleton] at this
      exact M.crossingA_ne_crossingB this.symm
  · rintro ⟨ha, hb⟩
    ext c
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h => h.2.resolve_right fun hc => hb (hc ▸ h.1), ?_⟩
    rintro rfl
    exact ⟨ha, Or.inl rfl⟩

/-- `k` is `g` with one more circle, the small one, labelled `ℓ`. -/
structure IsSmallLift (ℓ : KhovanovLabel) (g k : KhovanovGenerator D'.toUnorientedDiagram) :
    Prop where
  resolution_eq : M.resolution k = (true, false)
  sdiff_eq : k.state \ {M.crossingA, M.crossingB} = g.state \ {M.crossingA, M.crossingB}
  label_small : k.label (markedCircle (.inl (M.crossingA, M.s)) k.state) = ℓ
  label_eq : ∀ q, ¬ M.IsInnerPoint q →
    k.label (markedCircle q k.state) = g.label (markedCircle q g.state)

variable {M}

theorem IsSmallLift.mem {ℓ : KhovanovLabel} {g k : KhovanovGenerator D'.toUnorientedDiagram}
    (h : M.IsSmallLift ℓ g k) : M.crossingA ∈ k.state ∧ M.crossingB ∉ k.state := by
  simpa [resolution] using h.resolution_eq

theorem IsSmallLift.eq {ℓ : KhovanovLabel} {g k k' : KhovanovGenerator D'.toUnorientedDiagram}
    (h : M.IsSmallLift ℓ g k) (h' : M.IsSmallLift ℓ g k') : k = k' := by
  have hs : k.state = k'.state := eq_of_inter_sdiff (M.inter_eq_singleton_iff.2 h.mem) h.sdiff_eq
    (M.inter_eq_singleton_iff.2 h'.mem) h'.sdiff_eq
  refine generator_ext hs fun q => ?_
  by_cases hq : M.IsInnerPoint q
  · rw [(M.markedCircle_small h.mem.1 h.mem.2).2 hq, h.label_small,
      (M.markedCircle_small h'.mem.1 h'.mem.2).2 hq, h'.label_small]
  · rw [h.label_eq q hq, h'.label_eq q hq]

variable (M)

/-- A resolution in which no small circle appears and which has the circles of `10` off the
bigon: `00` or `11`. -/
def IsLiftable (g : KhovanovGenerator D'.toUnorientedDiagram) : Prop :=
  M.resolution g = (false, false) ∨ M.resolution g = (true, true)

/-- Moves points off the bigon along their circles, in the resolutions `00` and `11`. -/
noncomputable def retract (g : KhovanovGenerator D'.toUnorientedDiagram) :
    MarkedPoint D'.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram :=
  if M.crossingA ∈ g.state then M.retractB else M.retractA

theorem retract_of_not (g : KhovanovGenerator D'.toUnorientedDiagram)
    {p : MarkedPoint D'.toUnorientedDiagram} (hp : ¬ M.IsInnerPoint p) : M.retract g p = p := by
  rw [retract]; split_ifs
  exacts [M.retractB_of_not hp, M.retractA_of_not hp]

theorem retract_not_inner (g : KhovanovGenerator D'.toUnorientedDiagram)
    (p : MarkedPoint D'.toUnorientedDiagram) : ¬ M.IsInnerPoint (M.retract g p) := by
  rw [retract]; split_ifs
  exacts [M.retractB_not_inner p, M.retractA_not_inner p]

theorem markedCircle_retract {g : KhovanovGenerator D'.toUnorientedDiagram}
    (hg : M.IsLiftable g) (p : MarkedPoint D'.toUnorientedDiagram) :
    markedCircle (M.retract g p) g.state = markedCircle p g.state := by
  rcases hg with h | h <;> simp [resolution] at h <;> simp [retract, h.1]
  · exact M.markedCircle_retractA h.1 h.2 p
  · exact M.markedCircle_retractB h.1 h.2 p

theorem circlesAgree_retract (hD' : D'.IsPlanar) {g k : KhovanovGenerator D'.toUnorientedDiagram}
    (hg : M.IsLiftable g) (hk : M.resolution k = (true, false))
    (hs : k.state \ {M.crossingA, M.crossingB} = g.state \ {M.crossingA, M.crossingB}) :
    CirclesAgree (M.retract g) g.state k.state := by
  simp [resolution] at hk
  have hne := M.crossingA_ne_crossingB
  rcases hg with h | h <;> simp [resolution] at h <;> simp [retract, h.1]
  · have : k.state = insert M.crossingA g.state := by
      refine eq_of_inter_sdiff (M.inter_eq_singleton_iff.2 hk) hs
        (M.inter_eq_singleton_iff.2 ⟨Finset.mem_insert_self _ _, by simp [h.2, hne.symm]⟩) ?_
      exact Finset.insert_sdiff_of_mem _ (Finset.mem_insert_self _ _)
    rw [this]
    exact M.circlesAgree_retractA hD' h.1 h.2
  · have : g.state = insert M.crossingB k.state := by
      have hk' : k.state = g.state.erase M.crossingB := by
        refine eq_of_inter_sdiff (M.inter_eq_singleton_iff.2 hk) hs
          (M.inter_eq_singleton_iff.2 ⟨Finset.mem_erase.2 ⟨hne, h.1⟩, by simp⟩) ?_
        ext c; simp; tauto
      rw [hk', Finset.insert_erase h.2]
    rw [this]
    exact M.circlesAgree_retractB hD' hk.1 hk.2

/-- Every generator of `00` or `11` has a lift for each label of the small circle, and tensoring
sends it there. -/
theorem exists_isSmallLift (hD' : D'.IsPlanar) (ℓ : KhovanovLabel)
    (g : KhovanovGenerator D'.toUnorientedDiagram) (hg : M.IsLiftable g) :
    ∃ k, M.IsSmallLift ℓ g k ∧
      adjoinCircle R D'.toUnorientedDiagram {M.crossingA, M.crossingB}
        (M.resolved (M.resolution g)) {M.crossingA} (.inl (M.crossingA, M.s)) ℓ (Pi.single g 1) =
        Pi.single k 1 := by
  let B := insert M.crossingA (g.state.erase M.crossingB)
  have hne := M.crossingA_ne_crossingB
  have hB : M.crossingA ∈ B ∧ M.crossingB ∉ B := ⟨by simp [B], by simp [B, hne.symm]⟩
  have hsdiff : B \ {M.crossingA, M.crossingB} = g.state \ {M.crossingA, M.crossingB} := by
    ext c; simp [B]; tauto
  let k₀ : KhovanovGenerator D'.toUnorientedDiagram := ⟨B, fun _ => .one⟩
  have hagree := M.circlesAgree_retract hD' (k := k₀) hg (by simp [resolution, k₀, hB]) hsdiff
  obtain ⟨k, hs, hsmall, hlab, hT⟩ := exists_adjoinCircle_single (R := R) (ℓ := ℓ)
    (p₀ := .inl (M.crossingA, M.s)) g ((M.inter_eq_resolved_iff g _).2 rfl)
    (M.inter_eq_singleton_iff.2 hB) hsdiff fun p q hp hpq => by
      have hp' : ¬ M.IsInnerPoint p := fun h => hp ((M.markedCircle_small hB.1 hB.2).2 h)
      have hq' : ¬ M.IsInnerPoint q := fun h =>
        hp (hpq.trans ((M.markedCircle_small hB.1 hB.2).2 h))
      refine (hagree p q).1 ?_
      rwa [M.retract_of_not g hp', M.retract_of_not g hq']
  refine ⟨k, ⟨by simp [resolution, hs, hB], hs ▸ hsdiff, hsmall,
    fun q hq => hlab q fun h => hq ?_⟩, hT⟩
  rw [hs] at h
  exact (M.markedCircle_small hB.1 hB.2).1 h

/-- Every generator of `10` is a lift of a generator of `00` and of one of `11`. -/
theorem exists_isSmallLift_of_resolution (hD' : D'.IsPlanar) {i : Bool × Bool}
    (hi : i = (false, false) ∨ i = (true, true))
    (k : KhovanovGenerator D'.toUnorientedDiagram) (hk : M.resolution k = (true, false)) :
    ∃ g, M.resolution g = i ∧
      M.IsSmallLift (k.label (markedCircle (.inl (M.crossingA, M.s)) k.state)) g k := by
  let B := k.state \ {M.crossingA, M.crossingB} ∪ M.resolved i
  let g₀ : KhovanovGenerator D'.toUnorientedDiagram := ⟨B, fun _ => .one⟩
  have hres : M.resolution g₀ = i := by
    obtain ⟨i₁, i₂⟩ := i
    simp [resolution, g₀, B, resolved, M.crossingA_ne_crossingB, M.crossingA_ne_crossingB.symm]
  have hsdiff : k.state \ {M.crossingA, M.crossingB} = B \ {M.crossingA, M.crossingB} := by
    ext c; simp [B, resolved]; tauto
  have hagree := M.circlesAgree_retract hD' (g := g₀) (hi.imp hres.trans hres.trans) hk hsdiff
  obtain ⟨g, hs, hlab⟩ := exists_generator B
    (fun q => k.label (markedCircle (M.retract g₀ q) k.state))
    fun p q hpq => congrArg k.label ((hagree p q).2 hpq)
  refine ⟨g, by rw [← hres]; simp [resolution, hs, g₀], ⟨hk, hs ▸ hsdiff, rfl, fun q hq => ?_⟩⟩
  rw [hlab, M.retract_of_not g₀ hq]

variable {M}

theorem IsSmallLift.eq_left {ℓ ℓ' : KhovanovLabel}
    {g g' k : KhovanovGenerator D'.toUnorientedDiagram}
    (h : M.IsSmallLift ℓ g k) (h' : M.IsSmallLift ℓ' g' k) (hg : M.IsLiftable g)
    (hres : M.resolution g' = M.resolution g) : g = g' := by
  have hs : g.state = g'.state := eq_of_inter_sdiff ((M.inter_eq_resolved_iff g _).2 rfl)
    h.sdiff_eq.symm ((M.inter_eq_resolved_iff g' _).2 hres) h'.sdiff_eq.symm
  refine generator_ext hs fun q => ?_
  have hg' : M.IsLiftable g' := by unfold IsLiftable; rw [hres]; exact hg
  have hr : M.retract g' q = M.retract g q := by simp [retract, hs]
  rw [← M.markedCircle_retract hg q, ← M.markedCircle_retract hg' q, hr,
    ← h.label_eq _ (M.retract_not_inner g q), h'.label_eq _ (M.retract_not_inner g q)]

theorem IsSmallLift.label_retract {ℓ : KhovanovLabel}
    {g k : KhovanovGenerator D'.toUnorientedDiagram} (h : M.IsSmallLift ℓ g k)
    (hg : M.IsLiftable g) (q : MarkedPoint D'.toUnorientedDiagram) :
    k.label (markedCircle (M.retract g q) k.state) = g.label (markedCircle q g.state) := by
  rw [h.label_eq _ (M.retract_not_inner g q)]
  exact congrArg g.label (M.markedCircle_retract hg q)

end ReidemeisterTwoData

end Canon.LinkHomology
