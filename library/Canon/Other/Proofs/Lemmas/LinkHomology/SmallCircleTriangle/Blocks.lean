import Canon.Other.Proofs.Lemmas.LinkHomology.ReidemeisterTwo.Square
import Canon.Other.Proofs.Lemmas.LinkHomology.SmallCircleTriangle
import Canon.Other.Proofs.Lemmas.LinkHomology.TriangleSplitting

/-!
# The blocks of the bracket at a small circle of a triangle

The generators are sorted by the smoothings of the three crossings. With the unit on the small
circle, signed so that the differential followed by the projection inverts it up to sign, the
bracket satisfies the axioms of `TriangleBlocks`.
-/

namespace Canon.LinkHomology

variable {R : Type*} [CommRing R] {η τ : R} {D : UnorientedDiagram}

namespace SmallCircleTriangle

open KhovanovGenerator

variable (T : SmallCircleTriangle D)

/-- The block of a state: `0` without `1`-smoothing among the three crossings, `1` and `2` with
one at `p` and at `q`, `3` with both, `4` with one at `r`. -/
def block (B : Finset (Fin D.numCrossings)) : Fin 5 :=
  if T.r ∈ B then 4 else if T.p ∈ B then (if T.q ∈ B then 3 else 1)
  else if T.q ∈ B then 2 else 0

theorem block_eq_iff (B : Finset (Fin D.numCrossings)) :
    (T.block B = 0 ↔ T.p ∉ B ∧ T.q ∉ B ∧ T.r ∉ B) ∧
      (T.block B = 1 ↔ T.p ∈ B ∧ T.q ∉ B ∧ T.r ∉ B) ∧
      (T.block B = 2 ↔ T.p ∉ B ∧ T.q ∈ B ∧ T.r ∉ B) ∧
      (T.block B = 3 ↔ T.p ∈ B ∧ T.q ∈ B ∧ T.r ∉ B) ∧ (T.block B = 4 ↔ T.r ∈ B) := by
  by_cases hp : T.p ∈ B <;> by_cases hq : T.q ∈ B <;> by_cases hr : T.r ∈ B <;>
    simp [block, hp, hq, hr]

theorem inter_crossings_eq (B : Finset (Fin D.numCrossings)) :
    (T.block B = 0 ↔ B ∩ T.crossings = ∅) ∧ (T.block B = 1 ↔ B ∩ T.crossings = {T.p}) ∧
      (T.block B = 2 ↔ B ∩ T.crossings = {T.q}) ∧
      (T.block B = 3 ↔ B ∩ T.crossings = {T.p, T.q}) ∧ (T.block B = 4 ↔ T.r ∈ B) := by
  obtain ⟨e0, e1, e2, e3, e4⟩ := T.block_eq_iff B
  rw [e0, e1, e2, e3, e4]
  have h1 := T.p_ne_q
  have h2 := T.p_ne_r
  have h3 := T.q_ne_r
  refine ⟨?_, ?_, ?_, ?_, Iff.rfl⟩ <;>
  · simp only [Finset.ext_iff, Finset.mem_inter, crossings, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false, not_and, not_or]
    constructor
    · rintro ⟨hp, hq, hr⟩ c
      grind
    · intro h
      have := h T.p
      have := h T.q
      have := h T.r
      grind

variable (R) in
/-- The sign that makes `d` after the unit equal to minus the identity. -/
def unitSign : R := if T.q < T.p then 1 else -1

theorem unitSign_mul_self : T.unitSign R * T.unitSign R = 1 := by
  rw [unitSign]; split_ifs <;> ring

variable (R) in
/-- The signed unit on the small circle. -/
def unit : (KhovanovGenerator D → R) →ₗ[R] (KhovanovGenerator D → R) :=
  T.unitSign R • adjoinCircle R D T.crossings {T.p, T.q} {T.p} T.small .one

theorem unit_single_of_ne {g : KhovanovGenerator D} (h : T.block g.state ≠ 3) :
    T.unit R (Pi.single g 1) = 0 := by
  funext k
  simp only [unit, LinearMap.smul_apply, Pi.smul_apply, adjoinCircle, mulVecLin_single,
    Pi.zero_apply]
  rw [if_neg fun h' => h ((T.inter_crossings_eq _).2.2.2.1.2 h'.1), smul_zero]

theorem absorbs_erase {B : Finset (Fin D.numCrossings)} (h : T.block B = 3) :
    T.Absorbs T.q (B.erase T.q) B := by
  obtain ⟨hp, hq, hr⟩ := (T.block_eq_iff B).2.2.2.1.1 h
  exact ⟨by simp [hp, hr, T.p_ne_q], Or.inr ⟨Or.inl rfl, (Finset.insert_erase hq).symm⟩⟩

theorem exists_unit_single (hD : D.IsPlanar) {g : KhovanovGenerator D}
    (h : T.block g.state = 3) :
    ∃ k, k.state = g.state.erase T.q ∧ k.label (markedCircle T.small k.state) = .one ∧
      T.Restricts k g ∧ T.unit R (Pi.single g 1) = T.unitSign R • Pi.single k 1 := by
  have hB := T.absorbs_erase h
  obtain ⟨k, hs, hsmall, hlab, hT⟩ := exists_adjoinCircle_single (R := R) (ℓ := .one)
    (S := T.crossings) (F₁ := {T.p, T.q}) (F₂ := {T.p}) (p₀ := T.small) g
    ((T.inter_crossings_eq _).2.2.2.1.1 h) (B' := g.state.erase T.q)
    ((T.inter_crossings_eq _).2.1.1 ((T.block_eq_iff _).2.1.2 hB.1))
    (by
      ext c
      simp only [crossings, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_singleton]
      tauto)
    fun u v _ e => hB.circle_le hD e
  refine ⟨k, hs, hsmall, fun u hu => (hlab u fun e => hu ?_).symm, by simp [unit, hT]⟩
  rw [hs] at e
  exact (T.markedCircle_small _ hB.1.1 hB.1.2.1 hB.1.2.2 u).1 e

/-- The image of the unit: the chains with the label `1` on the small circle. -/
theorem range_unit (hD : D.IsPlanar) :
    LinearMap.range (T.unit R) = supportedChains R D fun k =>
      T.block k.state = 1 ∧ k.label (markedCircle T.small k.state) = .one := by
  refine le_antisymm ?_ fun v hv => ?_
  · rintro _ ⟨v, rfl⟩
    refine map_mem_of_mem_supportedChains (P := fun _ => True) (fun g _ => ?_)
      (fun _ h => absurd trivial h)
    by_cases h : T.block g.state = 3
    · obtain ⟨k, hs, hl, -, hT⟩ := T.exists_unit_single (R := R) hD h
      rw [hT]
      exact Submodule.smul_mem _ _ (single_mem_supportedChains
        ⟨(T.block_eq_iff _).2.1.2 (hs ▸ (T.absorbs_erase h).1), hl⟩ 1)
    · rw [T.unit_single_of_ne h]
      exact Submodule.zero_mem _
  · refine map_mem_of_mem_supportedChains (T := LinearMap.id) (fun k hk => ?_) hv
    obtain ⟨hp, hq, hr⟩ := (T.block_eq_iff _).2.1.1 hk.1
    have hB : T.Absorbs T.q k.state (insert T.q k.state) :=
      ⟨⟨hp, hq, hr⟩, Or.inr ⟨Or.inl rfl, rfl⟩⟩
    obtain ⟨z, hz, hres⟩ := exists_restricts hD k hB
    have h3 : T.block z.state = 3 :=
      (T.block_eq_iff _).2.2.2.1.2 (by simp [hz, hp, hr, T.q_ne_r.symm])
    obtain ⟨k', hs, hl, hres', hT⟩ := T.exists_unit_single (R := R) hD h3
    have hkk : k' = k := by
      refine Restricts.eq_left ?_ (hs ▸ (T.absorbs_erase h3).1) hres' hres (hl.trans hk.2.symm)
      rw [hs, hz, Finset.erase_insert hq]
    refine ⟨T.unitSign R • Pi.single z 1, ?_⟩
    rw [map_smul, hT, hkk, smul_smul, T.unitSign_mul_self, one_smul]
    rfl

variable (R) in
/-- The projection to a block. -/
def proj (i : Fin 5) : (KhovanovGenerator D → R) →ₗ[R] (KhovanovGenerator D → R) :=
  supportProjection R D fun g => T.block g.state = i

theorem proj_apply (i : Fin 5) (v : KhovanovGenerator D → R) (g : KhovanovGenerator D) :
    T.proj R i v g = if T.block g.state = i then v g else 0 :=
  supportProjection_apply _ _

/-- The differential has no component from block `i` to block `j` unless one change leads there. -/
theorem proj_d_proj {i j : Fin 5}
    (h : ∀ B c, c ∉ B → T.block B = i → T.block (insert c B) ≠ j)
    (v : KhovanovGenerator D → R) :
    T.proj R j (bracketDifferential R D η τ (T.proj R i v)) = 0 := by
  refine eqOn_supportedChains (T := T.proj R j ∘ₗ bracketDifferential R D η τ) (T' := 0)
    (fun g hg => funext fun k => ?_) (supportProjection_mem v)
  simp only [LinearMap.comp_apply, T.proj_apply, bracketDifferential_single,
    LinearMap.zero_apply, Pi.zero_apply]
  refine ite_eq_right_iff.2 fun hk => differentialCoeff_eq_zero_of_forall fun c hc hkc => ?_
  exact h _ c hc hg (hkc ▸ hk)

theorem block_insert (B : Finset (Fin D.numCrossings)) (c : Fin D.numCrossings) :
    T.block (insert c B) = if c = T.r then 4 else if c = T.p then
      (if T.r ∈ B then 4 else if T.q ∈ B then 3 else 1) else if c = T.q then
      (if T.r ∈ B then 4 else if T.p ∈ B then 3 else 2) else T.block B := by
  have h1 := T.p_ne_q
  have h2 := T.p_ne_r
  have h3 := T.q_ne_r
  by_cases hr : c = T.r
  · simp [block, hr]
  by_cases hp : c = T.p
  · simp [block, hp, h2, h2.symm, h1.symm]
  by_cases hq : c = T.q
  · simp [block, hq, h3, h1, h3.symm, h1.symm]
  simp [block, Ne.symm hr, Ne.symm hp, Ne.symm hq, hr, hp, hq]

theorem edge_to_block_one {B : Finset (Fin D.numCrossings)} {c : Fin D.numCrossings} (hc : c ∉ B)
    (hB : T.block B = 1) (h : T.block (insert c B) = 1) :
    c ≠ T.p ∧ c ≠ T.q ∧ c ≠ T.r := by
  obtain ⟨hp, hq, hr⟩ := (T.block_eq_iff B).2.1.1 hB
  obtain ⟨-, hq', hr'⟩ := (T.block_eq_iff _).2.1.1 h
  exact ⟨fun e => hc (e ▸ hp), fun e => hq' (e ▸ Finset.mem_insert_self c B),
    fun e => hr' (e ▸ Finset.mem_insert_self c B)⟩

theorem card_later_q {B : Finset (Fin D.numCrossings)} (hp : T.p ∈ B) (hr : T.r ∉ B) :
    (B.filter fun b => T.q < b).card = if T.q < T.p then 1 else 0 := by
  have : B.filter (fun b => T.q < b) = if T.q < T.p then {T.p} else ∅ := by
    ext b
    have hold := T.old_lt b
    split_ifs with hlt
    · simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨hb, hqb⟩ => ?_, by rintro rfl; exact ⟨hp, hlt⟩⟩
      by_contra hbp
      exact lt_asymm hqb (hold hbp hqb.ne' fun e => hr (e ▸ hb)).2
    · simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hb hqb
      by_cases hbp : b = T.p
      · exact hlt (hbp ▸ hqb)
      · exact lt_asymm hqb (hold hbp hqb.ne' fun e => hr (e ▸ hb)).2
  rw [this]
  split_ifs <;> rfl

theorem card_later_p {B : Finset (Fin D.numCrossings)} (hq : T.q ∉ B) (hr : T.r ∉ B) :
    (B.filter fun b => T.p < b).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro b hb hpb
  exact lt_asymm hpb (T.old_lt b hpb.ne' (fun e => hq (e ▸ hb)) fun e => hr (e ▸ hb)).1

/-- The component in `E` of `d` after the unit is minus the identity. -/
theorem proj_d_unit (hD : D.IsPlanar) (v : KhovanovGenerator D → R) :
    T.proj R 3 (bracketDifferential R D η τ (T.unit R v)) = -T.proj R 3 v := by
  have : T.proj R 3 ∘ₗ bracketDifferential R D η τ ∘ₗ T.unit R = -T.proj R 3 := by
    refine linearMap_ext_single fun g => funext fun z => ?_
    by_cases hg : T.block g.state = 3
    swap
    · simp only [LinearMap.comp_apply, T.unit_single_of_ne hg, map_zero, LinearMap.neg_apply,
        proj, supportProjection_single, if_neg hg, neg_zero]
    obtain ⟨k, hs, hl, hres, hT⟩ := T.exists_unit_single (R := R) hD hg
    have hB := T.absorbs_erase hg
    rw [← hs] at hB
    obtain ⟨hp, hq, hr⟩ := hB.1
    simp only [LinearMap.comp_apply, hT, map_smul, LinearMap.neg_apply, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul, T.proj_apply, bracketDifferential_single]
    by_cases hz : T.block z.state = 3
    swap
    · simp [hz]
    rw [if_pos hz, if_pos hz, Pi.single_apply]
    by_cases hzk : z.state = insert T.q k.state
    · classical
      rw [differentialCoeff_of_insert hq hzk, edgeCoeff_merge hD hB.1 (Or.inl rfl) hzk hl,
        T.card_later_q hp hr]
      by_cases hzg : z = g
      · subst hzg
        rw [if_pos hres, if_pos rfl, unitSign]
        split_ifs <;> ring
      · have hnot : ¬ T.Restricts k z := fun hres' => hzg (Restricts.eq_right hD hB (by
          rw [hzk, hs, Finset.insert_erase ((T.block_eq_iff _).2.2.2.1.1 hg).2.1]) hres hres').symm
        simp [hzg, hnot]
    · rw [if_neg fun e => hzk (by rw [e, hs, Finset.insert_erase
        ((T.block_eq_iff _).2.2.2.1.1 hg).2.1]), neg_zero,
        differentialCoeff_eq_zero_of_forall, mul_zero]
      intro c hc hzc
      have hcq : c = T.q := by
        by_contra hne
        have := ((T.block_eq_iff _).2.2.2.1.1 hz).2.1
        rw [hzc, Finset.mem_insert] at this
        exact this.elim (fun e => hne e.symm) hq
      exact hzk (hcq ▸ hzc)
  exact congr($this v)

theorem proj_d_unit_mem (hD : D.IsPlanar) (v : KhovanovGenerator D → R) :
    T.proj R 1 (bracketDifferential R D η τ (T.unit R v)) ∈ LinearMap.range (T.unit R) := by
  have hv : T.unit R v ∈ LinearMap.range (T.unit R) := ⟨v, rfl⟩
  rw [T.range_unit hD] at hv ⊢
  refine map_mem_of_mem_supportedChains (T := T.proj R 1 ∘ₗ bracketDifferential R D η τ) ?_ hv
  intro k hk k' hk'
  simp only [LinearMap.comp_apply, T.proj_apply, bracketDifferential_single]
  refine ite_eq_right_iff.2 fun h1 => ?_
  by_contra hne
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨⟨hck, hkc⟩, hne'⟩ := ite_ne_right_iff.1 hc
  refine hk' ⟨h1, (label_small_of_edgeCoeff_ne_zero (η := η) (τ := τ)
    ((T.block_eq_iff _).2.1.1 hk.1) (T.edge_to_block_one hck hk.1 (hkc ▸ h1))
    fun e => hne' ?_).trans hk.2⟩
  rw [e, mul_zero]

/-- The entry at a generator with the label `x` on the small circle of the edge from `A`. -/
theorem proj_d_proj_apply (hD : D.IsPlanar) {k z : KhovanovGenerator D}
    (hz : T.block z.state = 0) (hk : k.state = insert T.p z.state)
    (hx : k.label (markedCircle T.small k.state) = .x) (hres : T.Restricts k z)
    (v : KhovanovGenerator D → R) :
    T.proj R 1 (bracketDifferential R D η τ (T.proj R 0 v)) k = v z := by
  classical
  obtain ⟨hp, hq, hr⟩ := (T.block_eq_iff _).1.1 hz
  have hB : T.Absorbs T.p k.state z.state :=
    ⟨by simp [hk, hq, hr, T.p_ne_q.symm, T.p_ne_r.symm], Or.inl ⟨rfl, hp, hk⟩⟩
  have h1 : T.block k.state = 1 := (T.block_eq_iff _).2.1.2 hB.1
  refine apply_eq_of_single (T := T.proj R 1 ∘ₗ bracketDifferential R D η τ ∘ₗ T.proj R 0) ?_
    (fun g hg => ?_) v
  · simp only [LinearMap.comp_apply, proj, supportProjection_single, if_pos hz,
      supportProjection_apply, if_pos h1, bracketDifferential_single,
      differentialCoeff_of_insert hp hk, edgeCoeff_split hD ⟨hp, hq, hr⟩ hk hx, if_pos hres,
      T.card_later_p hq hr, pow_zero, one_mul]
  · simp only [LinearMap.comp_apply, proj, supportProjection_single]
    split_ifs with hg0
    swap
    · simp
    simp only [supportProjection_apply, if_pos h1, bracketDifferential_single]
    obtain ⟨gp, gq, gr⟩ := (T.block_eq_iff _).1.1 hg0
    by_cases hgs : g.state = z.state
    · rw [differentialCoeff_of_insert gp (hgs ▸ hk), edgeCoeff_split hD ⟨gp, gq, gr⟩ (hgs ▸ hk) hx,
        if_neg fun hres' => hg (Restricts.eq_right hD hB hgs hres hres').symm, mul_zero]
    · refine differentialCoeff_eq_zero_of_forall fun c hc hkc => hgs ?_
      have hcp : c = T.p := by
        have := hB.1.1
        rw [hkc, Finset.mem_insert] at this
        exact (this.resolve_right gp).symm
      subst hcp
      rw [← Finset.erase_insert hc, ← hkc, hk, Finset.erase_insert hp]

/-- The generator of `A` below one with the label `x` on the small circle. -/
theorem exists_below (hD : D.IsPlanar) {k : KhovanovGenerator D} (hk : T.block k.state = 1) :
    ∃ z, T.block z.state = 0 ∧ k.state = insert T.p z.state ∧ T.Restricts k z := by
  obtain ⟨hp, hq, hr⟩ := (T.block_eq_iff _).2.1.1 hk
  have hB : T.Absorbs T.p k.state (k.state.erase T.p) :=
    ⟨⟨hp, hq, hr⟩, Or.inl ⟨rfl, Finset.notMem_erase _ _, (Finset.insert_erase hp).symm⟩⟩
  obtain ⟨z, hz, hres⟩ := exists_restricts hD k hB
  exact ⟨z, (T.block_eq_iff _).1.2 (by simp [hz, hq, hr]),
    by rw [hz, Finset.insert_erase hp], hres⟩

theorem exists_above (hD : D.IsPlanar) {z : KhovanovGenerator D} (hz : T.block z.state = 0) :
    ∃ k, T.block k.state = 1 ∧ k.state = insert T.p z.state ∧
      k.label (markedCircle T.small k.state) = .x ∧ T.Restricts k z := by
  obtain ⟨hp, hq, hr⟩ := (T.block_eq_iff _).1.1 hz
  have hB : T.Absorbs T.p (insert T.p z.state) z.state :=
    ⟨by simp [hq, hr, T.p_ne_q.symm, T.p_ne_r.symm], Or.inl ⟨rfl, hp, rfl⟩⟩
  obtain ⟨k, hs, hl, hres⟩ := exists_lift hD z hB .x
  exact ⟨k, (T.block_eq_iff _).2.1.2 (hs ▸ hB.1), hs, hl, hres⟩

theorem unit_apply_eq_zero (hD : D.IsPlanar) (v : KhovanovGenerator D → R)
    {k : KhovanovGenerator D} (hk : k.label (markedCircle T.small k.state) = .x) :
    T.unit R v k = 0 := by
  have hv : T.unit R v ∈ LinearMap.range (T.unit R) := ⟨v, rfl⟩
  rw [T.range_unit hD] at hv
  exact hv k fun h => by simp [h.2] at hk

/-- The second block is split by chains that come from the generators below those that occur in
it. -/
theorem exists_split (hD : D.IsPlanar) (b : KhovanovGenerator D → R) :
    ∃ w, (∃ x, T.proj R 1 b =
        T.proj R 1 (bracketDifferential R D η τ (T.proj R 0 w)) + T.unit R x) ∧
      ∀ z, w z ≠ 0 → ∃ k, b k ≠ 0 ∧ T.block z.state = 0 ∧ k.state = insert T.p z.state ∧
        k.label (markedCircle T.small k.state) = .x ∧ T.Restricts k z := by
  classical
  let w : KhovanovGenerator D → R := fun z =>
    if hz : T.block z.state = 0 then b (T.exists_above hD hz).choose else 0
  refine ⟨w, ?_, fun z hwz => ?_⟩
  swap
  · obtain ⟨hz, hne⟩ : ∃ hz : T.block z.state = 0, b (T.exists_above hD hz).choose ≠ 0 :=
      dite_ne_right_iff.1 hwz
    exact ⟨_, hne, hz, (T.exists_above hD hz).choose_spec.2⟩
  have hv : T.proj R 1 b - T.proj R 1 (bracketDifferential R D η τ (T.proj R 0 w)) ∈
      LinearMap.range (T.unit R) := by
    rw [T.range_unit hD]
    intro k hk
    rw [Pi.sub_apply]
    by_cases h1 : T.block k.state = 1
    swap
    · simp [T.proj_apply, h1]
    have hx : k.label (markedCircle T.small k.state) = .x := by
      cases h : k.label (markedCircle T.small k.state)
      · exact absurd ⟨h1, h⟩ hk
      · rfl
    obtain ⟨z, hz, hs, hres⟩ := T.exists_below hD h1
    obtain ⟨-, hs', hx', hres'⟩ := (T.exists_above hD hz).choose_spec
    have hkk : (T.exists_above hD hz).choose = k :=
      Restricts.eq_left (hs'.trans hs.symm)
        (by rw [hs', ← hs]; exact (T.block_eq_iff _).2.1.1 h1) hres' hres (hx'.trans hx.symm)
    rw [T.proj_d_proj_apply hD hz hs hx hres, T.proj_apply, if_pos h1]
    simp only [w, dif_pos hz, hkk, sub_self]
  obtain ⟨x, hx⟩ := hv
  exact ⟨x, by rw [hx]; abel⟩

variable (R) in
/-- The bracket of a planar diagram with such a triangle, deformed by any parameters (by none, if
they are not given), has triangle blocks. -/
def blocks (hD : D.IsPlanar) (η τ : R := 0) :
    TriangleBlocks (bracketDifferential R D η τ) where
  proj := T.proj R
  unit := T.unit R
  sum_proj x := funext fun g => by
    simp only [Pi.add_apply, T.proj_apply]
    generalize T.block g.state = b
    fin_cases b <;> simp
  proj_proj i j x := funext fun g => by
    simp only [T.proj_apply]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, T.proj_apply]
      split_ifs <;> rfl
    · rw [if_neg hij]
      split_ifs with h h'
      exacts [absurd (h.symm.trans h') hij, rfl, rfl]
  d_d x := congr($(bracketDifferential_comp_self η τ hD) x)
  d_A := T.proj_d_proj fun B c _ hB => by
    obtain ⟨hp, hq, hr⟩ := (T.block_eq_iff B).1.1 hB
    rw [T.block_insert, hB]; split_ifs <;> decide
  d_B x := ⟨T.proj_d_proj (fun B c _ hB => by
      obtain ⟨hp, hq, hr⟩ := (T.block_eq_iff B).2.1.1 hB
      rw [T.block_insert, hB]; split_ifs <;> decide) x,
    T.proj_d_proj (fun B c _ hB => by
      obtain ⟨hp, hq, hr⟩ := (T.block_eq_iff B).2.1.1 hB
      rw [T.block_insert, hB]; simp only [hp, if_true]; split_ifs <;> decide) x⟩
  d_C x := ⟨T.proj_d_proj (fun B c _ hB => by
      obtain ⟨hp, hq, hr⟩ := (T.block_eq_iff B).2.2.1.1 hB
      rw [T.block_insert, hB]; split_ifs <;> decide) x,
    T.proj_d_proj (fun B c _ hB => by
      obtain ⟨hp, hq, hr⟩ := (T.block_eq_iff B).2.2.1.1 hB
      rw [T.block_insert, hB]; simp only [hq, if_true]; split_ifs <;> decide) x⟩
  d_E x := by
    refine ⟨T.proj_d_proj (fun B c _ hB => ?_) x, T.proj_d_proj (fun B c _ hB => ?_) x,
      T.proj_d_proj (fun B c _ hB => ?_) x⟩ <;>
    · obtain ⟨hp, hq, hr⟩ := (T.block_eq_iff B).2.2.2.1.1 hB
      rw [T.block_insert, hB]; simp only [hp, hq, if_true]; split_ifs <;> decide
  d_L x i hi := T.proj_d_proj (fun B c _ hB e => by
    rw [(T.block_eq_iff _).2.2.2.2.2
      (Finset.mem_insert_of_mem ((T.block_eq_iff B).2.2.2.2.1 hB))] at e
    exact hi e.symm) x
  proj_unit x := by
    have hx : T.unit R x ∈ LinearMap.range (T.unit R) := ⟨x, rfl⟩
    rw [T.range_unit hD] at hx
    exact supportProjection_of_mem fun g hg => hx g fun h => hg h.1
  unit_proj x := by
    refine congr($(linearMap_ext_single (T := T.unit R ∘ₗ T.proj R 3) (T' := T.unit R)
      fun g => ?_) x)
    simp only [LinearMap.comp_apply, proj, supportProjection_single]
    split_ifs with h
    · rfl
    · rw [T.unit_single_of_ne h, map_zero]
  d_unit := T.proj_d_unit hD
  unit_stable x := by
    obtain ⟨y, hy⟩ := T.proj_d_unit_mem hD x
    exact ⟨y, hy.symm⟩
  split_injective w x h := funext fun z => by
    rw [T.proj_apply, Pi.zero_apply]
    refine ite_eq_right_iff.2 fun hz => ?_
    obtain ⟨k, -, hk, hx, hres⟩ := T.exists_above hD hz
    have := congr($h k)
    rwa [Pi.add_apply, T.proj_d_proj_apply hD hz hk hx hres, T.unit_apply_eq_zero hD x hx,
      add_zero] at this
  split_surjective b :=
    (T.exists_split hD b).imp fun _ ⟨⟨x, hx⟩, _⟩ => ⟨x, hx⟩

theorem card_later_r (B : Finset (Fin D.numCrossings)) :
    (B.filter fun b => T.r < b).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro b _ hb
  exact lt_asymm hb ((T.old_lt b (fun e => lt_asymm hb (e ▸ T.p_lt_r))
    (fun e => lt_asymm hb (e ▸ T.q_lt_r)) hb.ne').1.trans T.p_lt_r)

theorem absorbs_last {B : Finset (Fin D.numCrossings)} (hp : T.p ∈ B) (hq : T.q ∉ B)
    (hr : T.r ∈ B) : T.Absorbs T.r (B.erase T.r) B :=
  ⟨⟨Finset.mem_erase.2 ⟨T.p_ne_r, hp⟩, fun h => hq (Finset.mem_of_mem_erase h),
    Finset.notMem_erase _ _⟩, Or.inr ⟨Or.inr rfl, (Finset.insert_erase hr).symm⟩⟩

/-- The generator of `E` that agrees off the small circle with one that has `1`-smoothings at `p`
and the last crossing. -/
theorem exists_of_last (hD : D.IsPlanar) {z : KhovanovGenerator D} (hp : T.p ∈ z.state)
    (hq : T.q ∉ z.state) (hr : T.r ∈ z.state) :
    ∃ y : KhovanovGenerator D, T.block y.state = 3 ∧ y.state = insert T.q (z.state.erase T.r) ∧
      ∀ u, ¬ T.inner u → z.label (markedCircle u z.state) = y.label (markedCircle u y.state) := by
  have hB := T.absorbs_last hp hq hr
  obtain ⟨k, hk, -, hres⟩ := exists_lift hD z hB .one
  have hq' : T.Absorbs T.q k.state (insert T.q k.state) :=
    ⟨by rw [hk]; exact hB.1, Or.inr ⟨Or.inl rfl, rfl⟩⟩
  obtain ⟨y, hy, hres'⟩ := exists_restricts hD k hq'
  exact ⟨y, (T.block_eq_iff _).2.2.2.1.2 (by simp [hy, hk, hp, T.p_ne_r, T.q_ne_r.symm]),
    by rw [hy, hk], fun u hu => (hres u hu).trans (hres' u hu).symm⟩

/-- After the unit, the edge at the last crossing returns the old labels. -/
theorem d_unit_apply (hD : D.IsPlanar) {y z : KhovanovGenerator D} (hy : T.block y.state = 3)
    (hz : z.state = insert T.r (y.state.erase T.q))
    (hlab : ∀ u, ¬ T.inner u →
      z.label (markedCircle u z.state) = y.label (markedCircle u y.state))
    (v : KhovanovGenerator D → R) :
    bracketDifferential R D η τ (T.unit R v) z = T.unitSign R * v y := by
  classical
  have key : (T.unitSign R • (bracketDifferential R D η τ ∘ₗ T.unit R)) v z = v y := by
    refine apply_eq_of_single ?_ (fun h hh => ?_) v
    · obtain ⟨k, hs, hl, hres, hT⟩ := T.exists_unit_single (R := R) hD hy
      have hB := hs ▸ (T.absorbs_erase hy).1
      have hzk : z.state = insert T.r k.state := by rw [hz, hs]
      have hzr : T.Restricts k z := fun u hu => (hlab u hu).trans (hres u hu)
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, hT, map_smul, Pi.smul_apply,
        smul_eq_mul, bracketDifferential_single, differentialCoeff_of_insert hB.2.2 hzk,
        edgeCoeff_merge hD hB (Or.inr rfl) hzk hl, if_pos hzr, T.card_later_r, pow_zero, mul_one,
        T.unitSign_mul_self]
    · simp only [LinearMap.smul_apply, LinearMap.comp_apply, Pi.smul_apply, smul_eq_mul]
      by_cases h3 : T.block h.state = 3
      swap
      · simp [T.unit_single_of_ne h3]
      obtain ⟨k, hs, hl, hres, hT⟩ := T.exists_unit_single (R := R) hD h3
      have hB := hs ▸ (T.absorbs_erase h3).1
      simp only [hT, map_smul, Pi.smul_apply, smul_eq_mul, bracketDifferential_single]
      obtain ⟨hp, hq, hr⟩ := (T.block_eq_iff _).2.2.2.1.1 hy
      by_cases hzk : z.state = insert T.r k.state
      · have hhs : h.state = y.state := by
          have e : k.state = y.state.erase T.q := by
            rw [← Finset.erase_insert hB.2.2, ← hzk, hz,
              Finset.erase_insert fun h' => hr (Finset.mem_of_mem_erase h')]
          rw [hs] at e
          rw [← Finset.insert_erase ((T.block_eq_iff _).2.2.2.1.1 h3).2.1, e,
            Finset.insert_erase hq]
        rw [differentialCoeff_of_insert hB.2.2 hzk, edgeCoeff_merge hD hB (Or.inr rfl) hzk hl,
          if_neg fun hzr => hh ?_]
        · ring
        have habs : T.Absorbs T.q k.state h.state := hs ▸ T.absorbs_erase h3
        exact Restricts.eq_right hD habs hhs.symm hres
          fun u hu => (hlab u hu).symm.trans (hzr u hu)
      · rw [differentialCoeff_eq_zero_of_forall fun c hc hzc => hzk ?_]
        · ring
        · have hcr : c = T.r := by
            have := hz ▸ Finset.mem_insert_self T.r (y.state.erase T.q)
            rw [hzc, Finset.mem_insert] at this
            exact (this.resolve_right hB.2.2).symm
          rw [hzc, hcr]
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, Pi.smul_apply, smul_eq_mul] at key
  calc bracketDifferential R D η τ (T.unit R v) z
      = T.unitSign R * T.unitSign R * bracketDifferential R D η τ (T.unit R v) z := by
        rw [T.unitSign_mul_self, one_mul]
    _ = T.unitSign R * v y := by rw [mul_assoc, key]

end SmallCircleTriangle

end Canon.LinkHomology
