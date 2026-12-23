/-
The bottom of the tower of spinor groups, and stabilizations from lifted plane rotations.
-/
import Canon.Lemmas.SymmetryType.SpinCover.CoverPairs
import Canon.Lemmas.SymmetryType.SpinCover.SpinorTower

/-!
# Stabilizations from systems of lifted plane rotations

Let `T` be a system of lifted plane rotations on a compact group `H` over `O(n)`, `n ≥ 3`, and
`η` a faithful orthogonal representation of `H`.  The twisted cover of `T` and of the rotations
lifted to the pin matrices projects onto `H` and onto the group of the spinor tower in dimension
`n`, with one kernel; this identifies the two, and the tower stabilizes every symmetry type with
such a system.
-/

noncomputable section

open Matrix
open scoped Kronecker

namespace TurnSystem

variable {n : ℕ} {H : Type*} [Group H] (T : TurnSystem n H) (hn : 3 ≤ n) {N : ℕ}
  (η : H →* orthogonalGroup (Fin N) ℝ)

/-- The sign group and the reflection in the first axis twist the common cover. -/
theorem isTwist_firstReflection :
    IsTwist T (SymmetryType.gammaTurnSystem n) (T.signGroup hn) (firstReflection hn) :=
  ⟨fun _ => Iff.rfl, SymmetryType.reflectionPair_mul_self _, det_firstReflection hn⟩

/-- The twists are pin matrices. -/
theorem twist_firstReflection_mem (e : H) :
    T.twist (firstReflection hn) e ∈ SymmetryType.pinMatrices n := by
  unfold twist
  split
  · exact one_mem _
  · exact SymmetryType.reflectionPair_mem _

/-- The twisted cover maps to the pairs that define the spinor group. -/
theorem mem_signPairs_of_twistedCover {q : H × SymmetryType.gammaPairs n × H}
    (hq : q ∈ twistedCover hn (T.isTwist_firstReflection hn)) : q.2 ∈ T.signPairs hn n := by
  refine ⟨?_, hq.1, (T.isTwist_firstReflection hn).det_eq_det hn hq⟩
  have h := mul_mem (SymmetryType.turnGroup_le_pinMatrices hn
    ((T.isTwist_firstReflection hn).untwist_mem hn hq)) (T.twist_firstReflection_mem hn q.2.2)
  rwa [inv_mul_cancel_right] at h

/-- A representation in the tensor product with an identity is faithful. -/
theorem one_kronecker_eq_one_iff (m : ℕ) (hηi : Function.Injective η) (a : H) :
    (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ) ⊗ₖ (η a : Matrix (Fin N) (Fin N) ℝ) = 1 ↔
      a = 1 := by
  refine ⟨fun ha => hηi ?_, fun ha => by simp [ha]⟩
  rw [map_one]
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  have := congrFun (congrFun ha (⟨0, Nat.two_pow_pos m⟩, i)) (⟨0, Nat.two_pow_pos m⟩, j)
  simpa [Matrix.one_apply] using this

/-- The two projections of the twisted cover have one kernel. -/
theorem spinorMap_eq_one_iff (hηi : Function.Injective η)
    {q : H × SymmetryType.gammaPairs n × H}
    (hq : q ∈ twistedCover hn (T.isTwist_firstReflection hn)) :
    T.spinorMap hn η n q.2 = 1 ↔ q.1 = 1 := by
  have key : T.π q.1 = 1 →
      T.spinorMatrix hn η n q.2 = 1 ⊗ₖ (η q.1 : Matrix (Fin N) (Fin N) ℝ) := by
    intro h
    rcases (T.isTwist_firstReflection hn).cases_of_π_eq_one hn hq h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1]
      exact T.spinorMatrix_of_gammaPart_eq_one hn η (x := q.2.1) (by rw [h2]; rfl) q.2.2
    · rw [h1]
      exact T.spinorMatrix_of_gammaPart_eq_neg_one hn η (x := q.2.1)
        (by rw [h2]; exact SymmetryType.gammaPart_fullTurn hn) q.2.2
  constructor
  · intro h
    have hπ : T.π q.1 = 1 :=
      ((T.isTwist_firstReflection hn).π_eq hn hq).trans (congrArg Prod.fst h)
    exact (one_kronecker_eq_one_iff η n hηi _).1
      ((key hπ).symm.trans (congrArg (fun z => Units.val z.2) h))
  · intro h
    refine Prod.ext
        (((T.isTwist_firstReflection hn).π_eq hn hq).symm.trans (by rw [h, map_one]; rfl))
      (Units.ext ((key (by rw [h, map_one])).trans ?_))
    exact (one_kronecker_eq_one_iff η n hηi _).2 h

/-- Every element of the bottom group comes from the twisted cover. -/
theorem exists_twistedCover_spinorMap_eq {g} (hg : g ∈ T.spinorGroup hn η n) :
    ∃ q ∈ twistedCover hn (T.isTwist_firstReflection hn), T.spinorMap hn η n q.2 = g := by
  obtain ⟨⟨x, e⟩, ⟨hx, he, hd⟩, rfl⟩ := hg
  obtain ⟨h, hh⟩ := (T.isTwist_firstReflection hn).exists_mem_snd hn he (x := x) (by
    refine SymmetryType.mem_turnGroup_of_det hn
      (mul_mem hx (inv_mem (T.twist_firstReflection_mem hn e))) ?_
    have hπ : SymmetryType.gammaPairsHom n (T.twist (firstReflection hn) e) = T.π e :=
      ((T.isTwist_firstReflection hn).π_twist he).symm
    rw [map_mul, map_inv, hπ, ← map_inv, Submonoid.coe_mul, det_mul, hd]
    exact (congrArg (_ * ·) (T.det_mat_inv e)).trans
      (SymmetryType.det_mul_det_of_orthogonal (T.π e)))
  exact ⟨(h, x, e), hh, rfl⟩

variable [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
  (hη : Continuous η) (hπ : Continuous T.π)
  (hT : Continuous fun p : {q : (Fin n → ℝ) × (Fin n → ℝ) // IsOrthoPair q.1 q.2} × ℝ =>
    T.turn p.1.1.1 p.1.1.2 p.2)

include hη hπ hT in
/-- An isomorphism of topological groups from `H` to the bottom group of the tower, over
`O(n)`. -/
theorem exists_bottomEquiv (hηi : Function.Injective η) :
    ∃ Φ : H ≃* T.spinorGroup hn η n, Continuous Φ ∧
      ∀ h, T.spinorHom hn η n (Φ h) = T.π h := by
  let hr := T.isTwist_firstReflection hn
  let j := (MonoidHom.id H).prodMap (T.spinorMap hn η n)
  let L := (twistedCover hn hr).map j
  have hj : Continuous j := continuous_id.prodMap (T.continuous_spinorMap hn η hη n)
  let p1 : L →* H := (MonoidHom.fst _ _).comp L.subtype
  let p2 : L →* T.spinorGroup hn η n :=
    ((MonoidHom.snd _ _).comp L.subtype).codRestrict _ fun l => by
      obtain ⟨q, hq, hql⟩ := l.2
      exact ⟨q.2, T.mem_signPairs_of_twistedCover hn hq, congrArg Prod.snd hql⟩
  have b1 : Function.Bijective p1 := by
    refine ⟨(injective_iff_map_eq_one p1).2 ?_, fun h => ?_⟩
    · rintro ⟨_, q, hq, rfl⟩ hp
      exact Subtype.ext (Prod.ext hp ((T.spinorMap_eq_one_iff hn η hηi hq).2 hp))
    · obtain ⟨x, e, hq⟩ := hr.exists_mem_fst hn h
      exact ⟨⟨_, (h, x, e), hq, rfl⟩, rfl⟩
  have b2 : Function.Bijective p2 := by
    refine ⟨(injective_iff_map_eq_one p2).2 ?_, fun g => ?_⟩
    · rintro ⟨_, q, hq, rfl⟩ hp
      have hp' : T.spinorMap hn η n q.2 = 1 := congrArg Subtype.val hp
      exact Subtype.ext (Prod.ext ((T.spinorMap_eq_one_iff hn η hηi hq).1 hp') hp')
    · obtain ⟨q, hq, hqg⟩ := T.exists_twistedCover_spinorMap_eq hn η g.2
      exact ⟨⟨_, q, hq, rfl⟩, Subtype.ext hqg⟩
  refine ⟨(MulEquiv.ofBijective p1 b1).symm.trans (MulEquiv.ofBijective p2 b2), ?_, fun h => ?_⟩
  · have hK := hr.isCompact_twistedCover hn hπ hT SymmetryType.continuous_gammaTurn
    have hL : CompactSpace L :=
      isCompact_iff_compactSpace.mp ((Subgroup.coe_map j _).symm ▸ hK.image hj)
    have c1 : Continuous p1 := continuous_fst.comp continuous_subtype_val
    have c2 : Continuous p2 :=
      continuous_induced_rng.2 (continuous_snd.comp continuous_subtype_val)
    exact c2.comp (Continuous.continuous_symm_of_equiv_compact_to_t2
      (f := (MulEquiv.ofBijective p1 b1).toEquiv) c1)
  · obtain ⟨l, rfl⟩ := b1.surjective h
    have e : (MulEquiv.ofBijective p1 b1).symm (p1 l) = l :=
      (MulEquiv.ofBijective p1 b1).symm_apply_apply l
    rw [MulEquiv.trans_apply, e]
    obtain ⟨q, hq, hql⟩ := l.2
    exact (congrArg (fun z => z.2.1) hql).symm.trans
      ((hr.π_eq hn hq).symm.trans (congrArg (fun z => T.π z.1) hql))

end TurnSystem

namespace SymmetryType

/-- Freed–Hopkins, Theorem 2.19, from the lifts of the plane rotations: a symmetry type in
dimension `n ≥ 3` with a continuous system of such lifts and a faithful orthogonal representation
has a stabilization. -/
theorem nonempty_stabilization_of_turnSystem {n : ℕ} {H : Type} [Group H] [TopologicalSpace H]
    (S : SymmetryType n H) (hn : 3 ≤ n) (T : TurnSystem n H) (hTπ : T.π = S.ρ)
    (hT : Continuous fun p : {q : (Fin n → ℝ) × (Fin n → ℝ) // IsOrthoPair q.1 q.2} × ℝ =>
      T.turn p.1.1.1 p.1.1.2 p.2)
    {N : ℕ} (η : H →* orthogonalGroup (Fin N) ℝ) (hη : Continuous η)
    (hηi : Function.Injective η) : Nonempty S.Stabilization := by
  have := S.isTopologicalGroup
  have := S.compactSpace
  have := t2Space S
  have hπ : Continuous T.π := hTπ ▸ S.continuous_ρ
  obtain ⟨Φ, hΦ, hΦρ⟩ := T.exists_bottomEquiv hn η hη hπ hT hηi
  have h3 : ∀ k, 3 ≤ n + k := fun k => by omega
  have hc : ∀ k, CompactSpace (T.spinorGroup hn η (n + k)) := fun k =>
    isCompact_iff_compactSpace.mp (T.isCompact_spinorGroup hn η hη hπ (h3 k))
  exact ⟨{
    group := fun k => T.spinorGroup hn η (n + k)
    ρ := fun k => T.spinorHom hn η (n + k)
    equiv := Φ
    incl := fun k => T.spinorIncl hn η (n + k)
    ρ_equiv := fun h => (hΦρ h).trans (DFunLike.congr_fun hTπ h)
    ρ_incl := fun k h => T.spinorHom_spinorIncl hn η (n + k) h
    existsUnique_incl_eq := fun k g A h => T.existsUnique_spinorIncl_eq hn η (h3 k) g A h
    isTopologicalGroup := fun k => by
      have : ContinuousInv (orthogonalGroup (Fin (n + k)) ℝ) :=
        ⟨((continuous_id.matrix_transpose).comp continuous_subtype_val).subtype_mk _⟩
      have : IsTopologicalGroup (orthogonalGroup (Fin (n + k)) ℝ) := { }
      infer_instance
    compactSpace := hc
    exists_faithful := fun k => TurnSystem.exists_faithful_of_subgroup _
    continuous_ρ := fun k => continuous_fst.comp continuous_subtype_val
    specialOrthogonal_le := fun k A hA => by
      obtain ⟨hA1, hA2⟩ := mem_specialOrthogonalGroup_iff.1 hA
      obtain ⟨g, hg⟩ := T.exists_spinorHom_eq hn η (h3 k) ⟨A, hA1⟩ hA2
      exact ⟨g, congrArg Subtype.val hg⟩
    continuous_equiv := hΦ
    continuous_incl := fun k => T.continuous_spinorIncl hn η (n + k) }⟩

end SymmetryType

end
