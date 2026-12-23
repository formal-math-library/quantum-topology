import Canon.Other.Proofs.Lemmas.Analysis.EquivariantZeroCount.Perturbation
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Independent.Fields
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Independent.MeetingRegion
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Transverse.Relator
import Canon.Other.Proofs.Lemmas.Manifold.Casson.LocalSign

/-!
# The signed count of meeting classes is invariant

Let two smooth equivariant families of maps of tuples meet, for times in the unit interval, in a
compact subset of an invariant open set `W` of pairs of irreducible tuples. If at both ends the
classes of meetings in `W` are transverse, their signs have the same sum. The meetings are the
orbits of zeros of the equation of `Canon.CassonHeegaard.meetingEquation` in a region with compact
closure, with signs equal to the local ones up to one sign for each genus.

## Main definitions

* `Canon.CassonHeegaard.HasClassSum`

## Main results

* `Canon.CassonHeegaard.IsEquivariantFamily.classSum_eq`
-/

noncomputable section

open Matrix Set Function
open scoped ContDiff

namespace Canon.CassonHeegaard

variable {g : ℕ}

/-- The classes of meetings in `W` of the two maps are transverse, with signs adding up to `n`. -/
def HasClassSum (f h : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2))
    (W : Set (SUTwoTuple (Fin g) × SUTwoTuple (Fin g))) (n : ℤ) : Prop :=
  ∃ (R : Finset (SUTwoTuple (Fin g) × SUTwoTuple (Fin g)))
    (s : SUTwoTuple (Fin g) × SUTwoTuple (Fin g) → ℤ),
    (∀ p ∈ R, p ∈ W ∧ HasLocalSign f h p.1 p.2 (s p)) ∧
    (∀ u v, (u, v) ∈ W → f u = h v →
      ∃! p, p ∈ R ∧ ∃ k, conjugate k p.1 = u ∧ conjugate k p.2 = v) ∧
    n = ∑ p ∈ R, s p

variable {f h : ℝ → SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)}
  {W : Set (SUTwoTuple (Fin g) × SUTwoTuple (Fin g))} {Ω : Set (Unknown g → ℝ)}

/-- The equation of two equivariant maps commutes with conjugation. -/
theorem IsEquivariantFamily.commutes_meetingEquation (hf : IsEquivariantFamily f)
    (hh : IsEquivariantFamily h) (t : ℝ) :
    (systemAction g).Commutes (meetingEquation (f t) (h t)) (systemDomain g) := fun k _ hz =>
  meetingEquation_systemAct hz.1 k (hf.map_conjugate t _ (isIrreducible_directions hz).1 k)
    (hh.map_conjugate t _ (isIrreducible_directions hz).2 k)

/-- The sign of the zero of a transverse meeting. -/
theorem zeroSign_meetingVector (hf : IsEquivariantFamily f) (hh : IsEquivariantFamily h) {ε : ℤ}
    (hε : ∀ (D E : Matrix ((Fin g × Fin 2) × Fin 3) (Fin g × Fin 3) ℝ)
      (Ju Jv : Matrix (Fin g × Fin 3) (Fin 3) ℝ)
      (J : Matrix ((Fin g × Fin 2) × Fin 3) (Fin 3) ℝ)
      (R : Matrix (Fin 3) ((Fin g × Fin 2) × Fin 3) ℝ) (s : ℤ),
      D * Ju = J → E * Jv = J → R * D = 0 → R * E = 0 → R * J = 0 → 0 < (R * Rᵀ).det →
      IsFrameSign D E Ju Jv J R s →
      (SignType.sign ((systemJacobian D E Rᵀ Ju Jv).submatrix (systemFrame g).symm id).det : ℤ) =
        ε * s)
    {t : ℝ} {u v : SUTwoTuple (Fin g)} (hu : IsIrreducibleTuple u) (hv : IsIrreducibleTuple v)
    {s : ℤ} (H : HasLocalSign (f t) (h t) u v s) :
    (systemAction g).zeroSign (meetingEquation (f t) (h t)) (meetingVector u v) = ε * s := by
  obtain ⟨hm, ⟨⟨-, hfu, hRD, hDJ⟩, ⟨-, hhv, hRE, hEJ⟩⟩, hF⟩ := H
  rw [hm] at hRD hDJ
  rw [← hε _ _ _ _ _ _ _ hDJ hEJ hRD hRE (relatorDifferential_mul_orbitMatrix hhv) ?_ hF]
  · exact congrArg _ (sign_det_completed_meetingEquation hf hh t hu hv hm)
  · have h1 := (Matrix.PosDef.mul_conjTranspose_self (relatorDifferential (h t v))
      (vecMul_relatorDifferential_injective (hh.mem t v hv).2)).det_pos
    rwa [conjTranspose_eq_transpose_of_trivial] at h1

/-- In a region which holds the vectors of the meetings and no other zero, the orbits of zeros
count as the classes of meetings, up to one sign for each genus. -/
theorem HasClassSum.isRegularOn_and_orbitCount_eq (hf : IsEquivariantFamily f)
    (hh : IsEquivariantFamily h) {ε : ℤ} (hε0 : ε ≠ 0)
    (hε : ∀ (D E : Matrix ((Fin g × Fin 2) × Fin 3) (Fin g × Fin 3) ℝ)
      (Ju Jv : Matrix (Fin g × Fin 3) (Fin 3) ℝ)
      (J : Matrix ((Fin g × Fin 2) × Fin 3) (Fin 3) ℝ)
      (R : Matrix (Fin 3) ((Fin g × Fin 2) × Fin 3) ℝ) (s : ℤ),
      D * Ju = J → E * Jv = J → R * D = 0 → R * E = 0 → R * J = 0 → 0 < (R * Rᵀ).det →
      IsFrameSign D E Ju Jv J R s →
      (SignType.sign ((systemJacobian D E Rᵀ Ju Jv).submatrix (systemFrame g).symm id).det : ℤ) =
        ε * s)
    (hWi : ∀ p ∈ W, IsIrreducibleTuple p.1 ∧ IsIrreducibleTuple p.2)
    (hΩD : closure Ω ⊆ systemDomain g) {t : ℝ}
    (hzero : ∀ z ∈ closure Ω, meetingEquation (f t) (h t) z = 0 →
      z ∈ Ω ∧ ∃ p ∈ W, f t p.1 = h t p.2 ∧ z = meetingVector p.1 p.2)
    (hmeet : ∀ p ∈ W, f t p.1 = h t p.2 →
      meetingVector p.1 p.2 ∈ Ω ∧ meetingEquation (f t) (h t) (meetingVector p.1 p.2) = 0)
    {n : ℤ} (H : HasClassSum (f t) (h t) W n) :
    (systemAction g).IsRegularOn (systemDomain g) Ω (meetingEquation (f t) (h t)) ∧
      (systemAction g).orbitCount (meetingEquation (f t) (h t)) Ω = ε * n := by
  obtain ⟨R, s, hR, huniq, rfl⟩ := H
  set A := systemAction g
  set Φ := meetingEquation (f t) (h t)
  have hΦ : ContDiffOn ℝ 2 Φ (systemDomain g) :=
    ((hf.contDiffOn_meetingEquation hh).comp (f := fun z => (t, z))
      (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hz => ⟨trivial, hz⟩).of_le
        (WithTop.coe_le_coe.2 le_top)
  have hc : A.Commutes Φ (systemDomain g) := hf.commutes_meetingEquation hh t
  have hmem : ∀ p ∈ R, meetingVector p.1 p.2 ∈ Ω ∧ Φ (meetingVector p.1 p.2) = 0 := fun p hp =>
    hmeet p (hR p hp).1 (hR p hp).2.1
  have hsign : ∀ p ∈ R, ∀ k, A.zeroSign Φ (A.act k *ᵥ meetingVector p.1 p.2) = ε * s p :=
    fun p hp k => by
      rw [A.zeroSign_act isOpen_systemDomain (systemAtlas g).act_mem hc
          (hΦ.differentiableOn (by norm_num)) k (hΩD (subset_closure (hmem p hp).1)),
        zeroSign_meetingVector hf hh hε (hWi p (hR p hp).1).1 (hWi p (hR p hp).1).2 (hR p hp).2]
  have hne : ∀ p ∈ R, s p ≠ 0 := fun p hp => by
    obtain ⟨-, -, A, B, N, -, -, -, -, -, ⟨-, e⟩ | ⟨-, e⟩⟩ := (hR p hp).2 <;> simp [e]
  have hrep : ∀ z ∈ closure Ω, Φ z = 0 →
      ∃ p ∈ R, ∃ k, z = A.act k *ᵥ meetingVector p.1 p.2 := by
    intro z hz h0
    obtain ⟨-, q, hq, hm, rfl⟩ := hzero z hz h0
    obtain ⟨p, ⟨hp, k, hk1, hk2⟩, -⟩ := huniq q.1 q.2 hq hm
    exact ⟨p, hp, k, by rw [← hk1, ← hk2]; exact (systemAct_meetingVector k p.1 p.2).symm⟩
  have hreg : A.IsRegularOn (systemDomain g) Ω Φ :=
    ⟨hΦ, hc, fun z hz h0 => (hzero z hz h0).1, fun z hz h0 hd => by
      obtain ⟨p, hp, k, rfl⟩ := hrep z (subset_closure hz) h0
      refine mul_ne_zero hε0 (hne p hp) ((hsign p hp k).symm.trans ?_)
      rw [OrbitAction.zeroSign, hd, sign_zero]
      rfl⟩
  refine ⟨hreg, ?_⟩
  let e : SUTwoTuple (Fin g) × SUTwoTuple (Fin g) → Quotient A.orbitRel :=
    fun p => A.orbitClass (meetingVector p.1 p.2)
  have hbij : BijOn e R (A.zeroOrbits Φ Ω) := by
    refine ⟨fun p hp => ⟨_, hmem p hp, rfl⟩, fun p hp q hq hpq => ?_, ?_⟩
    · obtain ⟨k, hk⟩ := A.orbitClass_eq_iff.1 hpq
      have hd : (conjugate k p.1, conjugate k p.2) = q := by
        rw [← directions_meetingVector (conjugate k p.1), ← systemAct_meetingVector]
        exact (congrArg directions hk).trans (directions_meetingVector q.1 q.2)
      refine (huniq q.1 q.2 (hR q hq).1 (hR q hq).2.1).unique
        ⟨hp, k, congrArg Prod.fst hd, congrArg Prod.snd hd⟩ ⟨hq, 1, ?_, ?_⟩ <;>
        exact funext fun i => by simp [conjugate]
    · rintro _ ⟨z, ⟨hz, h0⟩, rfl⟩
      obtain ⟨p, hp, k, rfl⟩ := hrep z (subset_closure hz) h0
      exact ⟨p, hp, (A.orbitClass_act k _).symm⟩
  rw [OrbitAction.orbitCount,
    ← finsum_mem_eq_of_bijOn e hbij (f := fun p => ε * s p) fun p hp => ?_,
    finsum_mem_coe_finset, Finset.mul_sum]
  rw [(systemAtlas g).zeroSign_out hreg hΩD (hmem p hp).1]
  simpa using (hsign p hp 1).symm

/-- For smooth equivariant families whose meetings in an invariant open set of pairs of irreducible
tuples stay in a compact set over the unit interval, the two ends have the same sum of signs. -/
theorem IsEquivariantFamily.classSum_eq (hf : IsEquivariantFamily f) (hh : IsEquivariantFamily h)
    (hW : IsOpen W) (hWc : ∀ p ∈ W, ∀ k, (conjugate k p.1, conjugate k p.2) ∈ W)
    (hWi : ∀ p ∈ W, IsIrreducibleTuple p.1 ∧ IsIrreducibleTuple p.2)
    (hK : IsCompact {q : ℝ × (SUTwoTuple (Fin g) × SUTwoTuple (Fin g)) |
      q.1 ∈ Icc 0 1 ∧ q.2 ∈ W ∧ f q.1 q.2.1 = h q.1 q.2.2})
    {n m : ℤ} (h0 : HasClassSum (f 0) (h 0) W n) (h1 : HasClassSum (f 1) (h 1) W m) : n = m := by
  obtain ⟨ε, hε0, hε⟩ := exists_sign_systemJacobian g
  obtain ⟨Ω, hΩo, hΩi, hΩc, hΩD, hzero, hmeet⟩ := exists_meetingRegion hf hh hW hWc hWi hK
  obtain ⟨hr0, hn⟩ := h0.isRegularOn_and_orbitCount_eq hf hh hε0 hε hWi hΩD
    (hzero 0 (left_mem_Icc.2 zero_le_one)) (hmeet 0 (left_mem_Icc.2 zero_le_one))
  obtain ⟨hr1, hm⟩ := h1.isRegularOn_and_orbitCount_eq hf hh hε0 hε hWi hΩD
    (hzero 1 (right_mem_Icc.2 zero_le_one)) (hmeet 1 (right_mem_Icc.2 zero_le_one))
  have h := (systemAtlas g).orbitCount_eq (η := systemFields g)
    (fun r p => (contDiff_systemFields r p).contDiffOn)
    (fun k z _ => systemFields_systemAct k z) (fun z hz => surjective_systemFields hz)
    (fun i l => (continuous_systemOrbit i l).continuousOn) hΩo hΩi hΩc hΩD
    (H := fun t => meetingEquation (f t) (h t))
    ((hf.contDiffOn_meetingEquation hh).of_le (WithTop.coe_le_coe.2 le_top))
    (hf.commutes_meetingEquation hh) (fun t ht z hz h0 => (hzero t ht z hz h0).1) hr0 hr1
  exact mul_left_cancel₀ hε0 (by rw [← hn, ← hm]; exact h)

end Canon.CassonHeegaard

end
