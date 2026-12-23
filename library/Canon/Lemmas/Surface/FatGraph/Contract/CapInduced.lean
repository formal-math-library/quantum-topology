/-
Shrinking monogons to punctures is induced by a homeomorphism of the thickenings.
-/
import Canon.Lemmas.Surface.FatGraph.Contract.CapWalk
import Canon.Lemmas.Surface.FatGraph.Collapse.Forest

/-!
# Monogons and circles

The new circle at the vertex of a monogon is carried round the loop by its one segment which
passes the loop; its other segments form a tree and are collapsed.

* `Surface.FatGraph.IsMonogonSet.exists_isInducedBy`: the map of blown up graphs is induced by a
  homeomorphism of the thickenings.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G : FatGraph}

namespace IsMonogonSet

variable {L : Set G.Dart} (hL : G.IsMonogonSet L) {c : G.Dart}

include hL

/-- The rotation comes to every loop from a dart off the loops. -/
theorem exists_loop_pred (hc : c ∈ L) : ∃ x, ¬ G.OnLoop L x ∧ G.σ x = G.τ c := by
  refine ⟨G.σ.symm (G.τ c), ?_, G.σ.apply_symm_apply _⟩
  set x := G.σ.symm (G.τ c) with hx
  have hσ : G.σ x = G.τ c := G.σ.apply_symm_apply _
  have hne : x ≠ c := fun e => hL.σ_ne c hc (e ▸ hσ)
  rintro (k | k)
  · exact hne (hL.eq_of_sameVertex x k c hc
      ((hσ ▸ sameVertex_σ x).trans (hL.sameVertex_τ hc).symm))
  · have h := hL.σ_τ k
    rw [G.τ_τ, hσ] at h
    exact hne (by rw [← G.τ_τ x, ← h, G.τ_τ])

/-- The segment which passes a loop ends at the dart after it. -/
theorem σ_val_of_wrap {a : (G.capLoops hL).Dart} (hc : c ∈ L) (h : G.σ a.1 = G.τ c) :
    ((G.capLoops hL).σ a).1 = G.σ c := by
  show G.skipLoop L G.σ a.1 = _
  rw [skipLoop, if_pos (h ▸ onLoop_τ_iff.2 (Or.inl hc)), h, hL.σ_τ hc]

/-- The segments with non-empty images. -/
theorem segmentWord_eq_singleton {a : (G.capLoops hL).Dart} {q : G.blowUp.Dart}
    (h : segmentWord (L := L) a.1 = [q]) :
    (∃ ha : a.1 ∈ G.marked, q = .inr (⟨a.1, ha⟩, true)) ∨
      ∃ c ∈ L, G.σ a.1 = G.τ c ∧ q = .inl (G.τ c) := by
  by_cases ha : a.1 ∈ G.marked
  · rw [segmentWord_of_marked ha] at h
    exact Or.inl ⟨ha, (List.singleton_inj.1 h).symm⟩
  · by_cases hon : G.OnLoop L (G.σ a.1)
    · obtain ⟨c, hc, h₁, -⟩ := hL.exists_of_onLoop_σ a.2 hon
      rw [hL.segmentWord_wrap hc h₁] at h
      exact Or.inr ⟨c, hc, h₁, (List.singleton_inj.1 h).symm⟩
    · rw [segmentWord_stay ha hon] at h
      cases h

/-- The segments read backwards with non-empty images. -/
theorem revWalk_segmentWord_eq_singleton {a : (G.capLoops hL).Dart} {q : G.blowUp.Dart}
    (h : G.blowUp.revWalk (segmentWord (L := L) a.1) = [q]) :
    (∃ ha : a.1 ∈ G.marked, q = .inr (⟨a.1, ha⟩, false)) ∨
      ∃ c ∈ L, G.σ a.1 = G.τ c ∧ q = .inl c := by
  have h' := congrArg G.blowUp.revWalk h
  rw [revWalk_revWalk] at h'
  rcases hL.segmentWord_eq_singleton (q := G.blowUp.τ q) h' with ⟨ha, e⟩ | ⟨c, hc, h₁, e⟩
  · refine Or.inl ⟨ha, ?_⟩
    rw [← G.blowUp.τ_τ q, e]
    rfl
  · refine Or.inr ⟨c, hc, h₁, ?_⟩
    rw [← G.blowUp.τ_τ q, e]
    exact congrArg Sum.inl (G.τ_τ c)

theorem capWalk_surjective (q : G.blowUp.Dart) : ∃ p, hL.capWalk.word p = [q] := by
  rcases q with d | ⟨⟨a, ha⟩, b⟩
  · by_cases hd : G.OnLoop L d
    · rcases hd with hc | hc
      all_goals
        obtain ⟨x, hx, hσ⟩ := hL.exists_loop_pred hc
        have hm : (⟨x, hx⟩ : (G.capLoops hL).Dart) ∈ (G.capLoops hL).marked :=
          Or.inr ⟨_, hc, (hL.sameVertex_τ hc).trans (hσ ▸ sameVertex_σ x).symm⟩
      · refine ⟨.inr (⟨⟨x, hx⟩, hm⟩, false), ?_⟩
        show G.blowUp.revWalk (segmentWord (L := L) x) = _
        rw [hL.segmentWord_wrap hc hσ]
        exact congrArg (fun z => ([Sum.inl z] : List G.blowUp.Dart)) (G.τ_τ d)
      · refine ⟨.inr (⟨⟨x, hx⟩, hm⟩, true), ?_⟩
        show segmentWord (L := L) x = _
        rw [hL.segmentWord_wrap hc hσ, G.τ_τ]
    · exact ⟨.inl ⟨d, hd⟩, rfl⟩
  · refine ⟨.inr (⟨⟨a, hL.not_onLoop_of_marked ha⟩, Or.inl ha⟩, b), ?_⟩
    cases b
    · show G.blowUp.revWalk (segmentWord (L := L) a) = _
      rw [segmentWord_of_marked ha]
      rfl
    · exact segmentWord_of_marked ha

/-- The darts with non-empty images are of three kinds. -/
theorem capWalk_cases {p : (G.capLoops hL).blowUp.Dart} {q : G.blowUp.Dart}
    (h : hL.capWalk.word p = [q]) :
    (∃ x, p = .inl x ∧ q = .inl x.1) ∨
      (∃ a b, ∃ ha : a.1.1 ∈ G.marked, p = .inr (a, b) ∧ q = .inr (⟨a.1.1, ha⟩, b)) ∨
      ∃ a b, ∃ c ∈ L, G.σ a.1.1 = G.τ c ∧ p = .inr (a, b) ∧
        q = .inl (if b then G.τ c else c) := by
  rcases p with x | ⟨a, _ | _⟩
  · exact Or.inl ⟨x, rfl, (List.singleton_inj.1 h).symm⟩
  · rcases hL.revWalk_segmentWord_eq_singleton h with ⟨ha, e⟩ | ⟨c, hc, h₁, e⟩
    · exact Or.inr (Or.inl ⟨a, false, ha, rfl, e⟩)
    · exact Or.inr (Or.inr ⟨a, false, c, hc, h₁, rfl, e⟩)
  · rcases hL.segmentWord_eq_singleton h with ⟨ha, e⟩ | ⟨c, hc, h₁, e⟩
    · exact Or.inr (Or.inl ⟨a, true, ha, rfl, e⟩)
    · exact Or.inr (Or.inr ⟨a, true, c, hc, h₁, rfl, e⟩)

theorem capWalk_injective {p p' : (G.capLoops hL).blowUp.Dart} {q : G.blowUp.Dart}
    (h : hL.capWalk.word p = [q]) (h' : hL.capWalk.word p' = [q]) : p = p' := by
  have hx : ∀ (x : (G.capLoops hL).Dart) {c : G.Dart} (b : Bool),
      c ∈ L → x.1 ≠ if b then G.τ c else c := by
    intro x c b hc e
    cases b
    · exact x.2 (e ▸ Or.inl hc)
    · exact x.2 (e ▸ onLoop_τ_iff.2 (Or.inl hc))
  rcases hL.capWalk_cases h with ⟨x, rfl, rfl⟩ | ⟨a, b, ha, rfl, rfl⟩ |
      ⟨a, b, c, hc, h₁, rfl, rfl⟩ <;>
    rcases hL.capWalk_cases h' with ⟨x', rfl, e⟩ | ⟨a', b', ha', rfl, e⟩ |
      ⟨a', b', c', hc', h₁', rfl, e⟩
  · exact congrArg Sum.inl (Subtype.ext (Sum.inl_injective e))
  · cases e
  · exact absurd (Sum.inl_injective e) (hx x b' hc')
  · cases e
  · obtain ⟨e₁, rfl⟩ := Prod.ext_iff.1 (Sum.inr_injective e)
    have k : a.1.1 = a'.1.1 := congrArg (fun z : {d // d ∈ G.marked} => z.1) e₁
    obtain rfl : a = a' := Subtype.ext (Subtype.ext k)
    rfl
  · cases e
  · exact absurd (Sum.inl_injective e).symm (hx x' b hc)
  · cases e
  · have k := Sum.inl_injective e
    cases b <;> cases b' <;> simp only [Bool.false_eq_true, ↓reduceIte] at k
    · subst k
      obtain rfl : a = a' := Subtype.ext (Subtype.ext (G.σ.injective (h₁.trans h₁'.symm)))
      rfl
    · exact absurd (k ▸ hc) (hL.τ_notMem hc')
    · exact absurd (k.symm ▸ hc') (hL.τ_notMem hc)
    · obtain rfl : a = a' := Subtype.ext (Subtype.ext (G.σ.injective
        (h₁.trans (k.trans h₁'.symm))))
      rfl

/-- A segment with empty image has neither old puncture nor loop. -/
theorem capWalk_inr_eq_nil {a : {x // x ∈ (G.capLoops hL).marked}} {b : Bool}
    (h : hL.capWalk.word (.inr (a, b)) = []) : a.1.1 ∉ G.marked ∧ ¬ G.OnLoop L (G.σ a.1.1) := by
  have h' : segmentWord (L := L) a.1.1 = [] := by
    cases b
    · have := congrArg G.blowUp.revWalk (show G.blowUp.revWalk
          (segmentWord (L := L) a.1.1) = [] from h)
      rwa [revWalk_revWalk] at this
    · exact h
  constructor
  · intro ha
    rw [segmentWord_of_marked ha] at h'
    cases h'
  · intro k
    obtain ⟨c, hc, h₁, -⟩ := hL.exists_of_onLoop_σ a.1.2 k
    rw [hL.segmentWord_wrap hc h₁] at h'
    cases h'

/-- Along a new circle against its direction every step leads to the segment before. -/
theorem exists_iterate_next_circle (a : {x // x ∈ (G.capLoops hL).marked}) (i : ℕ) :
    ∃ b : {x // x ∈ (G.capLoops hL).marked},
      (G.capLoops hL).blowUp.next^[i] (.inr (a, false)) = .inr (b, false) ∧
        ((G.capLoops hL).σ ^ i) b.1 = a.1 := by
  induction i with
  | zero => exact ⟨a, rfl, rfl⟩
  | succ i ih =>
    obtain ⟨b, hb, hb'⟩ := ih
    have hm : (G.capLoops hL).σ⁻¹ b.1 ∈ (G.capLoops hL).marked := by
      rw [← (G.capLoops hL).σ_mem_marked, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      exact b.2
    refine ⟨⟨_, hm⟩, ?_, ?_⟩
    · exact (Function.iterate_succ_apply' _ _ _).trans ((congrArg _ hb).trans rfl)
    · show ((G.capLoops hL).σ ^ (i + 1)) ((G.capLoops hL).σ⁻¹ b.1) = a.1
      rw [pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply, hb']

theorem capWalk_chain (p : (G.capLoops hL).blowUp.Dart) (q : G.blowUp.Dart)
    (h : hL.capWalk.word p = [q]) :
    ∃ n, 0 < n ∧
      (∀ i, 0 < i → i < n → hL.capWalk.word ((G.capLoops hL).blowUp.next^[i] p) = []) ∧
      hL.capWalk.word ((G.capLoops hL).blowUp.next^[n] p) = [G.blowUp.next q] := by
  rcases hL.capWalk_cases h with
    ⟨x, rfl, rfl⟩ | ⟨a, b, ha, rfl, rfl⟩ | ⟨a, b, c, hc, h₁, rfl, rfl⟩
  · set y := (G.capLoops hL).τ x with hy
    have hp : (G.capLoops hL).blowUp.next (.inl x) = (G.capLoops hL).blowUp.σ (.inl y) := rfl
    have hq : G.blowUp.next (.inl x.1) = G.blowUp.σ (.inl y.1) := rfl
    by_cases hm : y ∈ (G.capLoops hL).marked
    · rw [(G.capLoops hL).blowUp_σ_inl hm] at hp
      by_cases hym : y.1 ∈ G.marked
      · refine ⟨1, Nat.one_pos, fun i h0 hi => by omega, ?_⟩
        rw [Function.iterate_one, hp, hq, G.blowUp_σ_inl hym]
        exact segmentWord_of_marked hym
      · rw [show G.blowUp.σ (.inl y.1) = .inl (G.σ y.1) from dif_neg hym] at hq
        by_cases hon : G.OnLoop L (G.σ y.1)
        · refine ⟨1, Nat.one_pos, fun i h0 hi => by omega, ?_⟩
          rw [Function.iterate_one, hp, hq]
          show segmentWord (L := L) y.1 = _
          rw [segmentWord, dif_neg hym, if_pos hon]
        · refine ⟨2, Nat.two_pos, fun i h0 hi => ?_, ?_⟩
          · obtain rfl : i = 1 := by omega
            rw [Function.iterate_one, hp]
            exact segmentWord_stay hym hon
          · show hL.capWalk.word
              ((G.capLoops hL).blowUp.next ((G.capLoops hL).blowUp.next (.inl x))) = _
            rw [hp, hq]
            show [Sum.inl ((G.capLoops hL).σ y).1] = _
            rw [show ((G.capLoops hL).σ y).1 = G.σ y.1 from if_neg hon]
            rfl
    · have hym : y.1 ∉ G.marked := fun k => hm (Or.inl k)
      have hon : ¬ G.OnLoop L (G.σ y.1) := fun k =>
        hm (Or.inr ((atLoop_congr (sameVertex_σ y.1)).2 (hL.atLoop_of_onLoop k)))
      refine ⟨1, Nat.one_pos, fun i h0 hi => by omega, ?_⟩
      rw [Function.iterate_one, hp, hq,
        show (G.capLoops hL).blowUp.σ (.inl y) = .inl ((G.capLoops hL).σ y) from dif_neg hm,
        show G.blowUp.σ (.inl y.1) = .inl (G.σ y.1) from dif_neg hym]
      show [Sum.inl ((G.capLoops hL).σ y).1] = _
      rw [show ((G.capLoops hL).σ y).1 = G.σ y.1 from if_neg hon]
      rfl
  · refine ⟨1, Nat.one_pos, fun i h0 hi => by omega, ?_⟩
    cases b
    · set z := (G.capLoops hL).σ⁻¹ a.1 with hz
      have hσz : (G.capLoops hL).σ z = a.1 := (G.capLoops hL).σ.apply_symm_apply _
      have hzm : z ∈ (G.capLoops hL).marked :=
        ((G.capLoops hL).σ_mem_marked z).1 (hσz.symm ▸ a.2)
      have hzG : z.1 ∈ G.marked :=
        ((sameVertex_skipLoop (L := L) z.1).mem_marked).2
          (show ((G.capLoops hL).σ z).1 ∈ G.marked from hσz.symm ▸ ha)
      have e : G.σ z.1 = a.1.1 := by rw [← hL.σ_val_of_marked hzG, hσz]
      show hL.capWalk.word (.inr (⟨z, hzm⟩, false)) = [.inr (⟨G.σ⁻¹ a.1.1, _⟩, false)]
      show G.blowUp.revWalk (segmentWord (L := L) z.1) = _
      rw [segmentWord_of_marked hzG]
      refine congrArg (fun z => ([Sum.inr (z, false)] : List G.blowUp.Dart)) (Subtype.ext ?_)
      exact (G.σ.symm_apply_eq.2 e.symm).symm
    · show [Sum.inl ((G.capLoops hL).σ a.1).1] = [Sum.inl (G.σ a.1.1)]
      rw [hL.σ_val_of_marked ha]
  · have hcm : c ∉ G.marked := hL.notMem_marked c hc
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hn := steps_pos (SameVertex.refl (G.capLoops hL) a.1)
      refine ⟨(G.capLoops hL).steps a.1 a.1, hn, fun i h0 hi => ?_, ?_⟩
      · obtain ⟨b, hb, hb'⟩ := hL.exists_iterate_next_circle a i
        rw [hb]
        have hv : G.SameVertex b.1.1 a.1.1 :=
          hL.sameVertex_iff.1 (hb' ▸ sameVertex_σ_pow b.1 i)
        have hva : G.SameVertex a.1.1 c :=
          (h₁ ▸ sameVertex_σ a.1.1).trans (hL.sameVertex_τ hc).symm
        have hne : b.1 ≠ a.1 := fun k => by
          rw [k] at hb'
          exact absurd (steps_le (G := G.capLoops hL) h0 hb') (by omega)
        have hbm : b.1.1 ∉ G.marked := fun k => hcm ((hv.trans hva).mem_marked.1 k)
        have hbo : ¬ G.OnLoop L (G.σ b.1.1) := fun k => by
          obtain ⟨c', hc', h₂, -⟩ := hL.exists_of_onLoop_σ b.1.2 k
          have hvb : G.SameVertex b.1.1 c' :=
            (h₂ ▸ sameVertex_σ b.1.1).trans (hL.sameVertex_τ hc').symm
          obtain rfl := hL.eq_of_sameVertex c' hc' c hc ((hvb.symm.trans hv).trans hva)
          exact hne (Subtype.ext (G.σ.injective (h₂.trans h₁.symm)))
        show G.blowUp.revWalk (segmentWord (L := L) b.1.1) = []
        rw [segmentWord_stay hbm hbo]
        rfl
      · obtain ⟨b, hb, hb'⟩ := hL.exists_iterate_next_circle a ((G.capLoops hL).steps a.1 a.1)
        obtain rfl : b = a := Subtype.ext ((((G.capLoops hL).σ ^ _).injective
          (hb'.trans (pow_steps (SameVertex.refl _ a.1)).symm)))
        rw [hb, h, show G.blowUp.next (.inl c) = G.blowUp.σ (.inl (G.τ c)) from rfl,
          show G.blowUp.σ (.inl (G.τ c)) = .inl (G.σ (G.τ c)) from
            dif_neg fun k => hcm ((hL.sameVertex_τ hc).mem_marked.2 k), hL.σ_τ hc]
        rfl
    · refine ⟨1, Nat.one_pos, fun i h0 hi => by omega, ?_⟩
      show [Sum.inl ((G.capLoops hL).σ a.1).1] = _
      rw [hL.σ_val_of_wrap hc h₁, if_pos rfl]
      show _ = [G.blowUp.σ (.inl (G.τ (G.τ c)))]
      rw [G.τ_τ, show G.blowUp.σ (.inl c) = .inl (G.σ c) from dif_neg hcm]
      rfl

/-- The place of a dart on its new circle, counted up to the segment which passes the loop. -/
def capHeight (x : (G.capLoops hL).Dart) : ℕ :=
  if h : G.AtLoop L x.1 then
    (G.capLoops hL).steps ⟨(hL.exists_loop_pred h.choose_spec.1).choose,
      (hL.exists_loop_pred h.choose_spec.1).choose_spec.1⟩ x
  else 0

/-- The dart at the vertex of a blown up dart on a new or old circle, if there is one. -/
def circleDart : (G.capLoops hL).blowUp.Dart → Option (G.capLoops hL).Dart
  | .inl x => if x ∈ (G.capLoops hL).marked then some x else none
  | .inr (a, true) => some a.1
  | .inr (a, false) => some ((G.capLoops hL).σ a.1)

/-- The height of a vertex of the blown up graph. -/
def blowUpHeight (p : (G.capLoops hL).blowUp.Dart) : ℕ :=
  (hL.circleDart p).elim 0 hL.capHeight

theorem circleDart_congr {p q : (G.capLoops hL).blowUp.Dart}
    (h : (G.capLoops hL).blowUp.SameVertex p q) : hL.circleDart q = hL.circleDart p := by
  have step : ∀ p, hL.circleDart ((G.capLoops hL).blowUp.σ p) = hL.circleDart p := by
    rintro (x | ⟨a, _ | _⟩)
    · by_cases hx : x ∈ (G.capLoops hL).marked
      · rw [(G.capLoops hL).blowUp_σ_inl hx]
        exact (if_pos hx).symm
      · rw [show (G.capLoops hL).blowUp.σ (.inl x) = .inl ((G.capLoops hL).σ x) from dif_neg hx]
        exact (if_neg fun k => hx (((G.capLoops hL).σ_mem_marked x).1 k)).trans (if_neg hx).symm
    · exact if_pos (((G.capLoops hL).σ_mem_marked _).2 a.2)
    · exact congrArg some ((G.capLoops hL).σ.apply_symm_apply a.1)
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, step, ih]

/-- On the new circle of an empty segment lies one which passes a loop. -/
theorem exists_wrap {a : {x // x ∈ (G.capLoops hL).marked}} (ha : a.1.1 ∉ G.marked) :
    ∃ b : {x // x ∈ (G.capLoops hL).marked}, G.OnLoop L (G.σ b.1.1) ∧
      (G.capLoops hL).SameVertex b.1 a.1 ∧
      hL.capHeight a.1 = (G.capLoops hL).steps b.1 a.1 ∧
      hL.capHeight ((G.capLoops hL).σ a.1) =
        (G.capLoops hL).steps b.1 ((G.capLoops hL).σ a.1) := by
  have h : G.AtLoop L a.1.1 :=
    (show a.1.1 ∈ G.marked ∨ G.AtLoop L a.1.1 from a.2).resolve_left ha
  have hspec := hL.exists_loop_pred h.choose_spec.1
  let b : (G.capLoops hL).Dart := ⟨hspec.choose, hspec.choose_spec.1⟩
  have hbc : G.SameVertex h.choose b.1 :=
    (hL.sameVertex_τ h.choose_spec.1).trans
      (hspec.choose_spec.2 ▸ sameVertex_σ hspec.choose).symm
  have hv : (G.capLoops hL).SameVertex b a.1 :=
    hL.sameVertex_iff.2 (hbc.symm.trans h.choose_spec.2)
  refine ⟨⟨b, hv.mem_marked.2 a.2⟩, ?_, hv, dif_pos h, ?_⟩
  · show G.OnLoop L (G.σ hspec.choose)
    rw [hspec.choose_spec.2]
    exact onLoop_τ_iff.2 (Or.inl h.choose_spec.1)
  · have hvσ : G.SameVertex a.1.1 ((G.capLoops hL).σ a.1).1 := sameVertex_skipLoop a.1.1
    have h' : G.AtLoop L ((G.capLoops hL).σ a.1).1 := (atLoop_congr hvσ).1 h
    have e : h'.choose = h.choose := hL.eq_of_sameVertex _ h'.choose_spec.1 _ h.choose_spec.1
      ((h'.choose_spec.2.trans hvσ.symm).trans h.choose_spec.2.symm)
    have hspec' := hL.exists_loop_pred h'.choose_spec.1
    rw [capHeight, dif_pos h']
    refine congrArg (fun z => (G.capLoops hL).steps z ((G.capLoops hL).σ a.1)) (Subtype.ext ?_)
    exact G.σ.injective (hspec'.choose_spec.2.trans
        ((congrArg G.τ e).trans hspec.choose_spec.2.symm))

/-- Along a segment with empty image the height goes up by one. -/
theorem capHeight_succ {a : {x // x ∈ (G.capLoops hL).marked}} (ha : a.1.1 ∉ G.marked)
    (hσ : ¬ G.OnLoop L (G.σ a.1.1)) :
    hL.capHeight ((G.capLoops hL).σ a.1) = hL.capHeight a.1 + 1 := by
  obtain ⟨b, hb, hv, e₁, e₂⟩ := hL.exists_wrap ha
  have hne : b.1 ≠ a.1 := fun k => hσ (k ▸ hb)
  rw [e₁, e₂, steps_σ_right hv, Nat.mod_eq_of_lt (steps_lt_self hv hne)]

/-- **Shrinking monogons to punctures is induced by a homeomorphism.** -/
theorem exists_isInducedBy : ∃ Φ, hL.capWalk.IsInducedBy Φ := by
  have hle : ∀ p, (hL.capWalk.word p).length ≤ 1 := by
    have h : ∀ a, (segmentWord (L := L) a).length ≤ 1 := fun a => by
      unfold segmentWord
      split_ifs <;> first | exact le_rfl | exact Nat.zero_le _
    rintro (x | ⟨a, _ | _⟩)
    · exact le_rfl
    · exact (length_revWalk _).trans_le (h a.1.1)
    · exact h a.1.1
  have hone : ∀ p (h : hL.capWalk.word p ≠ []), hL.capWalk.word p = [(hL.capWalk.word p).head h] :=
    fun p h => by
      have := hle p
      have := List.length_pos_of_ne_nil h
      obtain ⟨q, hq⟩ := List.length_eq_one_iff.1 (show (hL.capWalk.word p).length = 1 by omega)
      simp [hq]
  have hsucc : ∀ (a : {x // x ∈ (G.capLoops hL).marked}) (b : Bool),
      hL.capWalk.word (.inr (a, b)) = [] →
        hL.capHeight ((G.capLoops hL).σ a.1) = hL.capHeight a.1 + 1 := fun a b h =>
    hL.capHeight_succ (hL.capWalk_inr_eq_nil h).1 (hL.capWalk_inr_eq_nil h).2
  refine WalkMap.IsForestCollapse.exists_isInducedBy (φ := hL.blowUpHeight)
    ⟨fun p => Set.notMem_empty p, fun h =>
        (congrArg (Option.elim · 0 hL.capHeight) (hL.circleDart_congr h)).symm, ?_, ?_, ?_,
      fun p i h => absurd (hle p) (by omega), fun p h => ?_, ?_⟩
  · rintro (x | ⟨a, b⟩) h
    · exact (List.cons_ne_nil _ _ h).elim
    · have := hsucc a b h
      cases b
      · show hL.capHeight ((G.capLoops hL).σ a.1) ≠ hL.capHeight a.1
        omega
      · show hL.capHeight a.1 ≠ hL.capHeight ((G.capLoops hL).σ a.1)
        omega
  · rintro (x | ⟨a, _ | _⟩) (y | ⟨b, _ | _⟩) h h' hv l l'
    case inr.false.inr.true | inr.false.inl | inr.false.inr.false =>
      have := hsucc a _ h
      change hL.capHeight ((G.capLoops hL).σ a.1) < hL.capHeight a.1 at l
      omega
    case inl.inl | inl.inr.false | inl.inr.true => exact (List.cons_ne_nil _ _ h).elim
    case inr.true.inl => exact (List.cons_ne_nil _ _ h').elim
    case inr.true.inr.false =>
      have := hsucc b _ h'
      change hL.capHeight ((G.capLoops hL).σ b.1) < hL.capHeight b.1 at l'
      omega
    case inr.true.inr.true =>
      obtain rfl : a = b :=
        Subtype.ext (Option.some_injective _ (hL.circleDart_congr hv)).symm
      rfl
  · refine ⟨?_, fun q => ?_⟩
    · rintro ⟨p, i⟩ ⟨p', i'⟩ k
      have hp := hone p (List.ne_nil_of_length_pos (Nat.zero_lt_of_lt i.2))
      have hp' := hone p' (List.ne_nil_of_length_pos (Nat.zero_lt_of_lt i'.2))
      have hi : (i : ℕ) = 0 := by have := hle p; have := i.2; omega
      have hi' : (i' : ℕ) = 0 := by have := hle p'; have := i'.2; omega
      obtain rfl : p = p' := hL.capWalk_injective hp (by
        rw [hp']
        simpa [Strand.over, hi, hi', List.head_eq_getElem] using k.symm)
      exact congrArg (Sigma.mk p) (Fin.ext (hi.trans hi'.symm))
    · obtain ⟨p, hp⟩ := hL.capWalk_surjective q
      exact ⟨⟨p, ⟨0, by simp [hp]⟩⟩, by simp [Strand.over, hp]⟩
  · obtain ⟨n, hn, hnil, hb⟩ := hL.capWalk_chain p _ (hone p h)
    refine ⟨n, hn, hnil, ?_⟩
    have e : (hL.capWalk.word p).getLast h = (hL.capWalk.word p).head h := by
      simp [List.getLast_eq_getElem, List.head_eq_getElem, show (hL.capWalk.word p).length = 1 by
        rw [hone p h]; rfl]
    rw [hb, e]
    rfl
  · rintro (x | ⟨a, _ | _⟩) h
    · exact (List.cons_ne_nil _ _ h).elim
    · obtain ⟨w, hw, hv, -⟩ := hL.exists_wrap (hL.capWalk_inr_eq_nil h).1
      obtain ⟨b, hb, hb'⟩ := hL.exists_iterate_next_circle a ((G.capLoops hL).steps w.1 a.1)
      refine ⟨(G.capLoops hL).steps w.1 a.1, fun k => ?_⟩
      rw [hb] at k
      obtain rfl : b = w := Subtype.ext (((G.capLoops hL).σ ^ _).injective
        (hb'.trans (pow_steps hv).symm))
      exact (hL.capWalk_inr_eq_nil k).2 hw
    · exact ⟨1, List.cons_ne_nil _ _⟩

end IsMonogonSet

end FatGraph

end Surface

end
