/-
The arcs in which a piece meets a face.
-/
import Canon.Lemmas.NormalSurface.Skeleton.Graph
import Canon.Lemmas.NormalSurface.Gluing.MatchingEquations

/-!
# The trace of a piece on a face

A piece of one of the ten types meets a face in corner arcs, one at each corner at which
`NormalSurface.arcNumber` counts one, and in nothing else.

## Main results

* `NormalSurface.IsPieceOfType.exists_trace`: the arcs.
-/

open Set Function

namespace NormalSurface

/-- A face-preserving map carries corner arcs to corner arcs. -/
theorem IsCornerArc.image {a b : Fin 4} {A : Set (stdSimplex ℝ (Fin 4))} (h : IsCornerArc a b A)
    {φ : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4)} (hφ : IsFacePreserving φ) :
    IsCornerArc a b (φ '' A) := by
  obtain ⟨hba, ψ, c, hψ, hb, hc, rfl⟩ := h
  have hφa := hφ.isFaceMap a
  refine ⟨hba, φ ∘ ψ, c, ⟨hφa.continuousOn.comp hψ.continuousOn hψ.bijOn.mapsTo,
    hφa.bijOn.comp hψ.bijOn, fun x hx i => (hφ (ψ x) i).trans (hψ.apply_eq_zero_iff x hx i)⟩,
    hb, hc, ?_⟩
  rw [image_comp]

/-- The image of a set meets a face in the image of its trace there. -/
theorem IsFacePreserving.image_inter_faceSet {φ : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4)}
    (h : IsFacePreserving φ) (Z : Set (stdSimplex ℝ (Fin 4))) (a : Fin 4) :
    φ '' Z ∩ faceSet a = φ '' (Z ∩ faceSet a) := by
  rw [image_inter φ.injective, (h.isFaceMap a).bijOn.image_eq]

/-- On a face an affine function is positive if it is so at the corners of the face. -/
theorem affineValue_pos_of_mem_faceSet {c : Fin 4 → ℝ} {a : Fin 4} (hc : ∀ i, i ≠ a → 0 < c i)
    {x : stdSimplex ℝ (Fin 4)} (hx : x ∈ faceSet a) : 0 < affineValue c x := by
  obtain ⟨i, hi⟩ : ∃ i, 0 < (x : Fin 4 → ℝ) i := by
    by_contra hle
    push Not at hle
    linarith [coord_sum x, Finset.sum_nonpos (s := Finset.univ) fun i _ => hle i]
  have hia : i ≠ a := fun e => hi.ne' (e ▸ hx)
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ i, mul_pos (hc i hia) hi⟩
  rcases eq_or_ne j a with rfl | hj
  · rw [show (x : Fin 4 → ℝ) j = 0 from hx, mul_zero]
  · exact mul_nonneg (hc j hj).le (coord_nonneg x j)

/-- Negating the values negates the function. -/
theorem affineValue_neg (c : Fin 4 → ℝ) (x : stdSimplex ℝ (Fin 4)) :
    affineValue (-c) x = -affineValue c x := by
  simp [affineValue, Finset.sum_neg_distrib]

/-- The three coordinates off a face add up to one. -/
theorem sum_three_of_mem_faceSet {a b c m : Fin 4} (hba : b ≠ a) (hca : c ≠ a) (hma : m ≠ a)
    (hcb : c ≠ b)
    (hmb : m ≠ b) (hmc : m ≠ c) {x : stdSimplex ℝ (Fin 4)} (hx : x ∈ faceSet a) :
    (x : Fin 4 → ℝ) b + (x : Fin 4 → ℝ) c + (x : Fin 4 → ℝ) m = 1 := by
  rw [← coord_sum x, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    show (x : Fin 4 → ℝ) a = 0 from hx, zero_add,
    show Finset.univ.erase a = {b, c, m} from (Finset.eq_of_subset_of_card_le
      (fun i hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> simp [hba, hca, hma])
      (by simp [hcb.symm, hmb.symm, hmc.symm, Finset.card_erase_of_mem])).symm,
    Finset.sum_insert (by simp [hcb.symm, hmb.symm]), Finset.sum_pair hmc.symm, add_assoc]

/-- The corners at which an octagon leaves arcs in a face, and its saddle there. -/
theorem octagonValue_eq_zero_iff_on_face (π : Equiv.Perm (Fin 4)) {l i : Fin 4}
    (h : l.val < 2 ↔ ¬i.val < 2) :
    ∃ c m, π i ≠ π l ∧ c ≠ π l ∧ m ≠ π l ∧ c ≠ π i ∧ m ≠ π i ∧ m ≠ c ∧
      (l.val < 2 ↔ ¬(π.symm c).val < 2) ∧
      ∀ x ∈ faceSet (π l), (octagonValue π x = 0 ↔
        (x : Fin 4 → ℝ) (π i) ^ 2 + (x : Fin 4 → ℝ) c ^ 2 -
          3 * ((x : Fin 4 → ℝ) (π i) * (x : Fin 4 → ℝ) c) - (x : Fin 4 → ℝ) m ^ 2 = 0) := by
  refine ⟨π (![1, 0, 3, 2] i), π (![1, 0, 3, 2] l), ?_⟩
  fin_cases l <;> fin_cases i <;> simp_all [π.injective.eq_iff, faceSet, octagonValue] <;>
    intro y hy hy0 <;> constructor <;> intro e <;> linarith

/-- The branches of the curve of an octagon in a face do not meet and exhaust it. -/
theorem octagon_branch_iff {b c m : ℝ} (h : b ^ 2 + c ^ 2 - 3 * (b * c) - m ^ 2 = 0)
    (hs : b + c + m = 1) : 2 / 5 < b ↔ ¬2 / 5 < c := by
  have key : (5 * b - 2) * (5 * c - 2) = -1 := by
    rw [show m = 1 - b - c by linarith] at h
    nlinarith
  constructor
  · intro hb' hc'
    nlinarith [mul_pos (sub_pos.2 hb') (sub_pos.2 hc')]
  · intro hc'
    by_contra hb'
    nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 hb')) (sub_nonneg.2 (not_lt.1 hc'))]

/-- **The trace of a piece on a face.** -/
theorem IsPieceOfType.exists_trace {k : Fin 10} {D : Set (stdSimplex ℝ (Fin 4))}
    (h : IsPieceOfType k D) (a : Fin 4) :
    ∃ A : Fin 4 → Set (stdSimplex ℝ (Fin 4)),
      (∀ b, arcNumber k a b = 1 → IsCornerArc a b (A b)) ∧
        (∀ b, arcNumber k a b ≠ 1 → A b = ∅) ∧ Pairwise (Disjoint on A) ∧
          D ∩ faceSet a = ⋃ b, A b := by
  classical
  induction k using Fin.addCases (m := 7) (n := 3) with
  | left k =>
    rw [show Fin.castAdd 3 k = k.castLE (Nat.le_add_right 7 3) from rfl, isPieceOfType_disc] at h
    rw [show Fin.castAdd 3 k = k.castLE (Nat.le_add_right 7 3) from rfl]
    obtain ⟨φ, c, hφ, hneg, hpos, rfl⟩ := h
    set P := separatedCorners k with hP
    have hone : ∀ b b', arcNumber (k.castLE (Nat.le_add_right 7 3)) a b = 1 →
        arcNumber (k.castLE (Nat.le_add_right 7 3)) a b' = 1 → b = b' :=
      (by decide : ∀ (k : Fin 7) (a b b' : Fin 4), arcNumber (k.castLE (Nat.le_add_right 7 3)) a b =
          1 →
        arcNumber (k.castLE (Nat.le_add_right 7 3)) a b' = 1 → b = b') k a
    refine ⟨fun b => if arcNumber (k.castLE (Nat.le_add_right 7 3)) a b = 1
        then φ '' {x | affineValue c x = 0} ∩ faceSet a
      else ∅, fun b hb => ?_, fun b hb => if_neg hb, fun b b' hne => ?_, ?_⟩
    · dsimp only
      rw [if_pos hb, hφ.image_inter_faceSet, inter_comm]
      refine IsCornerArc.image ?_ hφ
      obtain ⟨hba, hlone⟩ := (by decide : ∀ (k : Fin 7) (a b : Fin 4),
        arcNumber (k.castLE (Nat.le_add_right 7 3)) a b = 1 → b ≠ a ∧
          ∀ i, i ≠ a → i ≠ b → (i ∈ separatedCorners k ↔ b ∉ separatedCorners k)) k a b hb
      have hid : IsFaceMap a id := (isFacePreserving_refl.isFaceMap a)
      by_cases hbP : b ∈ P
      · refine ⟨hba, id, c, hid, hneg b hbP,
          fun i hia hib => hpos i fun hiP => (hlone i hia hib).1 hiP hbP, ?_⟩
        rw [image_id]
      · refine ⟨hba, id, -c, hid, by simpa using hpos b hbP,
          fun i hia hib => by simpa using hneg i ((hlone i hia hib).2 hbP), ?_⟩
        simp only [image_id, affineValue_neg, neg_eq_zero]
    · simp only [Function.onFun]
      split_ifs with hb hb'
      · exact absurd (hone b b' hb hb') hne
      all_goals first | exact disjoint_empty _ | exact empty_disjoint _
    · refine subset_antisymm (fun y hy => ?_) (iUnion_subset fun b => ?_)
      · by_cases hex : ∃ b, arcNumber (k.castLE (Nat.le_add_right 7 3)) a b = 1
        · obtain ⟨b, hb⟩ := hex
          exact mem_iUnion.2 ⟨b, by rw [if_pos hb]; exact hy⟩
        · exfalso
          rw [hφ.image_inter_faceSet] at hy
          obtain ⟨x, ⟨hx0, hxa⟩, -⟩ := hy
          rcases (by decide : ∀ (k : Fin 7) (a : Fin 4),
            (∀ b, arcNumber (k.castLE (Nat.le_add_right 7 3)) a b ≠ 1) →
              (∀ i, i ≠ a → i ∈ separatedCorners k) ∨ ∀ i, i ≠ a → i ∉ separatedCorners k) k a
              (fun b hb => hex ⟨b, hb⟩) with hall | hall
          · have h1 := affineValue_pos_of_mem_faceSet (c := -c)
              (fun i hi => by simpa using hneg i (hall i hi)) hxa
            rw [affineValue_neg, show affineValue c x = 0 from hx0, neg_zero] at h1
            exact lt_irrefl _ h1
          · exact (affineValue_pos_of_mem_faceSet (fun i hi => hpos i (hall i hi)) hxa).ne' hx0
      · split_ifs
        exacts [subset_rfl, empty_subset _]
  | right j =>
    rw [isPieceOfType_octagon] at h
    obtain ⟨φ, hφ, rfl⟩ := h
    set π := octagonPerm j with hπ
    obtain ⟨l, rfl⟩ := π.surjective a
    have hiff : ∀ i, arcNumber (j.natAdd 7) (π l) (π i) = 1 ↔ (l.val < 2 ↔ ¬i.val < 2) :=
      (by decide : ∀ (j : Fin 3) (l i : Fin 4), arcNumber (j.natAdd 7)
        (octagonPerm j l) (octagonPerm j i) = 1 ↔ (l.val < 2 ↔ ¬i.val < 2)) j l
    refine ⟨fun b => if arcNumber (j.natAdd 7) (π l) b = 1 then
      φ '' {x ∈ faceSet (π l) | octagonValue π x = 0 ∧ 2 / 5 < (x : Fin 4 → ℝ) b} else ∅,
      fun b hb => ?_, fun b hb => if_neg hb, fun b b' hne => ?_, ?_⟩
    · dsimp only
      rw [if_pos hb]
      refine IsCornerArc.image ?_ hφ
      obtain ⟨i, rfl⟩ := π.surjective b
      obtain ⟨c, m, hba, hca, hma, hcb, hmb, hmc, -, hq⟩ :=
        octagonValue_eq_zero_iff_on_face π ((hiff i).1 hb)
      convert isCornerArc_octagon_branch hba hca hma hcb hmb hmc using 1
      ext x
      exact and_congr_right fun hx => and_congr_left fun _ => hq x hx
    · simp only [Function.onFun]
      split_ifs with hb hb'
      · refine disjoint_image_of_injective φ.injective (Set.disjoint_left.2 ?_)
        rintro x ⟨hxa, hx0, hxb⟩ ⟨-, -, hxb'⟩
        obtain ⟨i, rfl⟩ := π.surjective b
        obtain ⟨i', rfl⟩ := π.surjective b'
        obtain ⟨c, m, hba, hca, hma, hcb, hmb, hmc, hc2, hq⟩ :=
          octagonValue_eq_zero_iff_on_face π ((hiff i).1 hb)
        obtain rfl : π i' = c := by
          have hi := (hiff i).1 hb
          have hi' := (hiff i').1 hb'
          obtain ⟨p, rfl⟩ := π.surjective c
          rw [π.symm_apply_apply] at hc2
          exact congrArg π ((by decide : ∀ l i i' p : Fin 4, (l.val < 2 ↔ ¬i.val < 2) →
            (l.val < 2 ↔ ¬i'.val < 2) → (l.val < 2 ↔ ¬p.val < 2) → i' ≠ i → p ≠ i → i' = p)
            l i i' p hi hi' hc2 (fun e => hne (by rw [e])) (fun e => hcb (by rw [e])))
        exact (octagon_branch_iff ((hq x hxa).1 hx0)
            (sum_three_of_mem_faceSet hba hca hma hcb hmb hmc hxa)).1 hxb hxb'
      all_goals first | exact disjoint_empty _ | exact empty_disjoint _
    · rw [hφ.image_inter_faceSet]
      refine subset_antisymm ?_ (iUnion_subset fun b => ?_)
      · rintro _ ⟨x, ⟨hx0, hxa⟩, rfl⟩
        obtain ⟨i, hi⟩ : ∃ i, arcNumber (j.natAdd 7) (π l) (π i) = 1 :=
          ⟨if l.val < 2 then 2 else 0, (hiff _).2 ((by decide : ∀ l : Fin 4,
            (l.val < 2 ↔ ¬(if l.val < 2 then (2 : Fin 4) else 0).val < 2)) l)⟩
        obtain ⟨c, m, hba, hca, hma, hcb, hmb, hmc, hc2, hq⟩ :=
          octagonValue_eq_zero_iff_on_face π ((hiff i).1 hi)
        have hbr := octagon_branch_iff ((hq x hxa).1 hx0)
          (sum_three_of_mem_faceSet hba hca hma hcb hmb hmc hxa)
        by_cases hxb : 2 / 5 < (x : Fin 4 → ℝ) (π i)
        · exact mem_iUnion.2 ⟨π i, by rw [if_pos hi]; exact ⟨x, ⟨hxa, hx0, hxb⟩, rfl⟩⟩
        · refine mem_iUnion.2 ⟨c, ?_⟩
          obtain ⟨p, rfl⟩ := π.surjective c
          rw [π.symm_apply_apply] at hc2
          rw [if_pos ((hiff p).2 hc2)]
          exact ⟨x, ⟨hxa, hx0, not_not.1 fun hn => hxb (hbr.2 hn)⟩, rfl⟩
      · split_ifs
        · exact image_mono fun x hx => ⟨hx.2.1, hx.1⟩
        · exact empty_subset _

end NormalSurface
