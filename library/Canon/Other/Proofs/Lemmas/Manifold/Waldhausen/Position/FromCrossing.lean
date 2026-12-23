import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.EdgeAdapted
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.SideCrossing

/-!
# The crossing seen in the side

An edge adapted crossing, shrunk so that its tubes at the circles inside stay inside the side and
turned so that at the edge the side is above the antidiagonal, is a crossing with edge of the parts
of the two sets in the side.

## Main definitions

* `Canon.Crossing.IsSideTube`

## Main results

* `Canon.Crossing.exists_sideCrossing`
-/

noncomputable section

open Set Function Topology Filter

namespace Canon

variable {X : Type*} [TopologicalSpace X] {S T O : Set X}

/-- The tube of a crossing with edge of two sets in the side is that of the crossing shrunk by a
factor and turned by signs that at the edge read off the side. -/
def Crossing.IsSideTube (C : Crossing S T O) {h : X → ℝ} {S₀ T₀ E : Set {x // 0 ≤ h x}}
    (C₁ : SideCrossing S₀ T₀ E) : Prop :=
  ∃ (η : ℝ) (σ τ : (S ∩ T ∩ O : Set X) → ℝ), 0 < η ∧ Continuous σ ∧ Continuous τ ∧
    (∀ p, σ p = 1 ∨ σ p = -1) ∧ (∀ p, τ p = 1 ∨ τ p = -1) ∧
    (∀ p : (S ∩ T ∩ O : Set X), h p = 0 → ∀ a b,
      (0 ≤ h (C.tube (p, a, b)) ↔ 0 ≤ σ p * a + τ p * b)) ∧
    ∀ (q : SideCrossingDomain S₀ T₀ E) (p : (S ∩ T ∩ O : Set X)) (a b : Ioo (-1 : ℝ) 1),
      (p : X) = q.1.1.1.1 → (a : ℝ) = η * (σ p * q.1.2.1) → (b : ℝ) = η * (τ p * q.1.2.2) →
        (C₁.tube q : X) = C.tube (p, a, b)

/-- An edge adapted crossing in an open set around the side gives a crossing with edge of the parts
of the two sets in the side, the tube being the given one shrunk and turned. -/
theorem Crossing.exists_sideCrossing (C : Crossing S T O) {h : X → ℝ} (hh : Continuous h)
    (hC : C.IsEdgeAdapted h) (hO : {x | 0 ≤ h x} ⊆ O) {S₀ T₀ : Set {x // 0 ≤ h x}}
    (hS : Subtype.val ⁻¹' S = S₀) (hT : Subtype.val ⁻¹' T = T₀) :
    ∃ C₁ : SideCrossing S₀ T₀ {x : {x // 0 ≤ h x} | h x.1 = 0}, C.IsSideTube C₁ := by
  subst hS hT
  classical
  let P : Type _ := (S ∩ T ∩ O : Set X)
  let Q : Type _ := ↥(Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' T : Set {x // 0 ≤ h x})
  let ι : Q ≃ₜ P :=
    { toFun := fun z => ⟨z.1.1, ⟨z.2.1, z.2.2⟩, hO z.1.2⟩
      invFun := fun p => ⟨⟨p.1, hC.nonneg p⟩, p.2.1.1, p.2.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have : CompactSpace P := isCompact_iff_compactSpace.1 C.isCompact_inter
  let o : Ioo (-1 : ℝ) 1 := ⟨0, by simp⟩
  -- the scale
  obtain ⟨η, hη, hη1, hin⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ p : P, h p.1 ≠ 0 →
      ∀ a b : Ioo (-1 : ℝ) 1, |(a : ℝ)| ≤ η → |(b : ℝ)| ≤ η → 0 < h (C.tube (p, a, b)) := by
    let u : Set (Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1) :=
      {ab | ∀ p : P, h p.1 ≠ 0 → 0 < h (C.tube (p, ab.1, ab.2))}
    have hu : u ∈ 𝓝 (o, o) := by
      have hK : IsCompact {p : P | h p.1 ≠ 0} := hC.isClopen_edge.compl.isClosed.isCompact
      refine hK.eventually_forall_of_forall_eventually fun p hp => ?_
      have hc : Continuous fun z : (Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1) × P =>
          h (C.tube (z.2, z.1.1, z.1.2)) :=
        hh.comp (C.isOpenEmbedding_tube.continuous.comp (continuous_snd.prodMk continuous_fst))
      refine (hc.tendsto _).eventually (lt_mem_nhds ?_)
      show 0 < h (C.tube (p, o, o))
      rw [C.tube_zero]
      exact (hC.nonneg p).lt_of_ne (Ne.symm hp)
    obtain ⟨r, hr, hru⟩ := Metric.mem_nhds_iff.1 hu
    refine ⟨min r 1 / 2, half_pos (lt_min hr one_pos), by linarith [min_le_right r 1],
      fun p hp a b ha hb => @hru (a, b) ?_ p hp⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq,
      Real.dist_eq]
    simp only [o, sub_zero]
    have := min_le_left r 1
    constructor <;> linarith
  -- the signs at the edge
  have hsgn : ∀ v : P → Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1, Continuous v →
      (∀ p : P, h p.1 = 0 → h (C.tube (p, v p)) ≠ 0) →
      ∃ σ : P → ℝ, Continuous σ ∧ (∀ p, σ p = 1 ∨ σ p = -1) ∧
        ∀ p : P, h p.1 = 0 → (0 ≤ h (C.tube (p, v p)) ↔ σ p = 1) := by
    intro v hv hne
    have hg : Continuous fun p : P => h (C.tube (p, v p)) :=
      hh.comp (C.isOpenEmbedding_tube.continuous.comp (continuous_id.prodMk hv))
    refine ⟨fun p => if h p.1 = 0 ∧ h (C.tube (p, v p)) < 0 then -1 else 1,
      continuous_const.if (fun p hp => ?_) continuous_const,
      fun p => by dsimp only; split_ifs <;> simp,
      fun p hp => ?_⟩
    · have hcl : IsClopen {p : P | h p.1 = 0 ∧ h (C.tube (p, v p)) < 0} := by
        refine ⟨?_, hC.isClopen_edge.isOpen.inter (isOpen_lt hg continuous_const)⟩
        rw [show {p : P | h p.1 = 0 ∧ h (C.tube (p, v p)) < 0} =
            {p : P | h p.1 = 0} ∩ {p | h (C.tube (p, v p)) ≤ 0} from Set.ext fun p =>
          ⟨fun h' => ⟨h'.1, h'.2.le⟩, fun h' => ⟨h'.1, h'.2.lt_of_ne (hne p h'.1)⟩⟩]
        exact hC.isClopen_edge.isClosed.inter (isClosed_le hg continuous_const)
      rw [hcl.frontier_eq] at hp
      exact absurd hp (notMem_empty p)
    · dsimp only
      simp only [hp, true_and]
      split_ifs with hlt
      · norm_num [not_le.2 hlt]
      · simp [not_lt.1 hlt]
  let half : Ioo (-1 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have hne : ∀ p : P, h p.1 = 0 →
      h (C.tube (p, half, o)) ≠ 0 ∧ h (C.tube (p, o, half)) ≠ 0 := by
    intro p hp
    obtain ⟨sl, sr, hl, hr, hst⟩ := hC.exists_signs p hp
    constructor <;> intro h0
    · have := (hst half o).2.1 h0
      rcases hl with rfl | rfl <;> norm_num [half, o] at this
    · have := (hst o half).2.1 h0
      rcases hr with rfl | rfl <;> norm_num [half, o] at this
  obtain ⟨σ, hσc, hσ, hσe⟩ := hsgn (fun _ => (half, o)) continuous_const fun p hp => (hne p hp).1
  obtain ⟨τ, hτc, hτ, hτe⟩ := hsgn (fun _ => (o, half)) continuous_const fun p hp => (hne p hp).2
  have hread : ∀ p : P, h p.1 = 0 → ∀ a b : Ioo (-1 : ℝ) 1,
      (0 ≤ h (C.tube (p, a, b)) ↔ 0 ≤ σ p * a + τ p * b) ∧
        (h (C.tube (p, a, b)) = 0 ↔ σ p * a + τ p * b = 0) := by
    intro p hp
    obtain ⟨sl, sr, hl, hr, hst⟩ := hC.exists_signs p hp
    have heq : ∀ {x y : ℝ}, (x = 1 ∨ x = -1) → (y = 1 ∨ y = -1) → (x = 1 ↔ y = 1) → x = y :=
      fun hx hy hxy => hx.elim (fun e => e.trans (hxy.1 e).symm) fun e =>
        hy.elim (fun e' => (hxy.2 e').trans e'.symm) fun e' => e.trans e'.symm
    have h1 : (0 ≤ sl * (half : ℝ) + sr * (o : ℝ)) ↔ sl = 1 := by
      rcases hl with rfl | rfl <;> norm_num [half, o]
    have h2 : (0 ≤ sl * (o : ℝ) + sr * (half : ℝ)) ↔ sr = 1 := by
      rcases hr with rfl | rfl <;> norm_num [half, o]
    have hσ' : σ p = sl :=
      heq (hσ p) hl ((hσe p hp).symm.trans ((hst half o).1.trans h1))
    have hτ' : τ p = sr :=
      heq (hτ p) hr ((hτe p hp).symm.trans ((hst o half).1.trans h2))
    rw [hσ', hτ']
    exact hst
  -- the turned tube
  have hmem : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ a : Ioo (-1 : ℝ) 1, s * a ∈ Ioo (-1 : ℝ) 1 := by
    rintro s (rfl | rfl) a <;> constructor <;> linarith [a.2.1, a.2.2]
  let turn : P × Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1 → P × Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1 :=
    fun q => (q.1, ⟨σ q.1 * q.2.1, hmem _ (hσ _) _⟩, ⟨τ q.1 * q.2.2, hmem _ (hτ _) _⟩)
  have hturn : Continuous turn := continuous_fst.prodMk ((Continuous.subtype_mk
    ((hσc.comp continuous_fst).mul (continuous_subtype_val.comp
      (continuous_fst.comp continuous_snd))) _).prodMk (Continuous.subtype_mk
    ((hτc.comp continuous_fst).mul (continuous_subtype_val.comp
      (continuous_snd.comp continuous_snd))) _))
  have hinv : ∀ q, turn (turn q) = q := fun q => by
    rcases hσ q.1 with e | e <;> rcases hτ q.1 with e' | e' <;> simp [turn, e, e']
  let turn' : P × Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1 ≃ₜ P × Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1 :=
    { toFun := turn
      invFun := turn
      left_inv := hinv
      right_inv := hinv
      continuous_toFun := hturn
      continuous_invFun := hturn }
  let Φ : Q × Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1 → X := fun q =>
    C.tube (Prod.map id (Prod.map (shrinkIoo hη hη1) (shrinkIoo hη hη1)) (turn (ι q.1, q.2)))
  have hΦ : IsOpenEmbedding Φ := C.isOpenEmbedding_tube.comp
    ((IsOpenEmbedding.id.prodMap ((isOpenEmbedding_shrinkIoo hη hη1).prodMap
      (isOpenEmbedding_shrinkIoo hη hη1))).comp
      (turn'.isOpenEmbedding.comp (ι.isOpenEmbedding.prodMap IsOpenEmbedding.id)))
  have hval : ∀ z a b, Φ (z, a, b) = C.tube (ι z,
      shrinkIoo hη hη1 ⟨σ (ι z) * (a : ℝ), hmem _ (hσ _) _⟩,
      shrinkIoo hη hη1 ⟨τ (ι z) * (b : ℝ), hmem _ (hτ _) _⟩) := fun z a b => rfl
  have hΦside : ∀ z a b, (0 ≤ h (Φ (z, a, b)) ↔ (h z.1.1 = 0 → (0 : ℝ) ≤ (a : ℝ) + b)) ∧
      (h (Φ (z, a, b)) = 0 ↔ h z.1.1 = 0 ∧ (a : ℝ) + b = 0) := by
    intro z a b
    rw [hval]
    by_cases hz : h z.1.1 = 0
    · obtain ⟨h1, h2⟩ := hread (ι z) hz (shrinkIoo hη hη1 ⟨σ (ι z) * a, hmem _ (hσ _) _⟩)
        (shrinkIoo hη hη1 ⟨τ (ι z) * b, hmem _ (hτ _) _⟩)
      have e : σ (ι z) * (η * (σ (ι z) * a)) + τ (ι z) * (η * (τ (ι z) * b)) =
          η * ((a : ℝ) + b) := by
        rcases hσ (ι z) with e | e <;> rcases hτ (ι z) with e' | e' <;> rw [e, e'] <;> ring
      simp only [coe_shrinkIoo] at h1 h2
      rw [h1, h2, e, mul_nonneg_iff_of_pos_left hη, mul_eq_zero, or_iff_right hη.ne']
      exact ⟨⟨fun h' _ => h', fun h' => h' hz⟩, ⟨fun h' => ⟨hz, h'⟩, And.right⟩⟩
    · have := hin (ι z) hz (shrinkIoo hη hη1 ⟨σ (ι z) * a, hmem _ (hσ _) _⟩)
        (shrinkIoo hη hη1 ⟨τ (ι z) * b, hmem _ (hτ _) _⟩) ?_ ?_
      · exact ⟨iff_of_true this.le fun h' => absurd h' hz,
          iff_of_false this.ne' fun h' => hz h'.1⟩
      all_goals
        rw [coe_shrinkIoo, abs_mul, abs_of_pos hη]
        refine mul_le_of_le_one_right hη.le (abs_le.2 ⟨?_, ?_⟩)
      · exact (hmem _ (hσ _) a).1.le
      · exact (hmem _ (hσ _) a).2.le
      · exact (hmem _ (hτ _) b).1.le
      · exact (hmem _ (hτ _) b).2.le
  let D := SideCrossingDomain (Subtype.val ⁻¹' S) (Subtype.val ⁻¹' T)
    {x : {x // 0 ≤ h x} | h x.1 = 0}
  let dom : D ≃ₜ ↥(Φ ⁻¹' {x | 0 ≤ h x}) :=
    { toFun := fun q => ⟨(q.1.1, ⟨q.1.2.1, abs_lt.1 q.2.1⟩, ⟨q.1.2.2, abs_lt.1 q.2.2.1⟩),
        ((hΦside _ _ _).1).2 q.2.2.2⟩
      invFun := fun q => ⟨(q.1.1, q.1.2.1, q.1.2.2), abs_lt.2 q.1.2.1.2, abs_lt.2 q.1.2.2.2,
        (hΦside _ _ _).1.1 q.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((continuous_fst.comp continuous_subtype_val).prodMk
        (((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _).prodMk
          ((continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _))
        ).subtype_mk _
      continuous_invFun := ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp
          continuous_subtype_val))).prodMk (continuous_subtype_val.comp (continuous_snd.comp
          (continuous_snd.comp continuous_subtype_val))))).subtype_mk _ }
  have hz : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ x : ℝ, η * (s * x) = 0 ↔ x = 0 := by
    rintro s (rfl | rfl) x <;> simp [hη.ne']
  refine ⟨{
    tube := fun q => Set.restrictPreimage {x | 0 ≤ h x} Φ (dom q)
    isCompact_inter := isCompact_iff_compactSpace.2 ι.symm.compactSpace
    isOpenEmbedding_tube := (hΦ.restrictPreimage _).comp dom.isOpenEmbedding
    tube_zero := fun p => Subtype.ext (by
      show Φ (p, ⟨0, _⟩, ⟨0, _⟩) = _
      rw [hval]
      refine Eq.trans ?_ (C.tube_zero (ι p))
      congr 3 <;> exact Subtype.ext (by simp))
    mem_left := fun q => by
      show Φ _ ∈ S ↔ _
      rw [hval, C.tube_mem_left, coe_shrinkIoo]
      exact hz _ (hσ _) _
    mem_right := fun q => by
      show Φ _ ∈ T ↔ _
      rw [hval, C.tube_mem_right, coe_shrinkIoo]
      exact hz _ (hτ _) _
    mem_edge := fun q => (hΦside _ _ _).2
    isClopen_edge := hC.isClopen_edge.preimage ι.continuous },
    η, σ, τ, hη, hσc, hτc, hσ, hτ, fun p hp a b => (hread p hp a b).1, fun q p a b hp ha hb => ?_⟩
  show Φ _ = _
  rw [hval]
  obtain rfl : p = ι q.1.1 := Subtype.ext hp
  congr 3 <;> exact Subtype.ext (by simp [ha, hb, dom])

end Canon

end
