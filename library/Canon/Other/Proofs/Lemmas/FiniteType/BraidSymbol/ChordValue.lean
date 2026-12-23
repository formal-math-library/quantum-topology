import Canon.Other.Proofs.Lemmas.FiniteType.BraidSymbol.Invariance
import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.SwitchingSum
import Canon.Other.Proofs.Lemmas.FiniteType.SingularKnot.BraidWord
import Canon.Other.Proofs.Braid.Markov

/-!
# The value of a Vassiliev invariant on closed-up chord lists

Let `f` be a function of braids which, on braids whose closure is a knot, is unchanged by
conjugation and stabilisation and kills resolutions with more than `n` double points. Its value on
the resolution of a singular braid word with `n` double points depends only on the permutation and
on the product of the chords, as resolutions realise chord products in the graded group algebra of
pure braids. So it is a closure invariant of lists of chords.

## Main statements

* `Canon.FiniteType.isClosureInvariant_chordValue`: the induced function is a closure invariant.
-/

noncomputable section

namespace Canon

open BraidGroup FiniteType
open MonoidAlgebra (single)

variable {A : Type*} [AddCommGroup A] {m : ℕ}

namespace BraidGroup

/-- Every permutation is that of a braid. -/
theorem exists_toPerm_eq (π : Equiv.Perm (Fin m)) : ∃ b : BraidGroup m, toPerm b = π := by
  obtain ⟨u, hu⟩ := exists_toPerm_apply le_rfl π π.injective
  exact ⟨u, Equiv.ext fun i => by simpa using hu i⟩

end BraidGroup

namespace SingularWord

/-- The chords of a word with a piece below it: those of the upper piece are renumbered by the
bottom ends of their strands. -/
theorem chordList_append : ∀ u w : SingularWord m, chordList (u ++ w) =
    (chordList u).map (Prod.map (permutation w).symm (permutation w).symm) ++ chordList w
  | [], w => by simp [chordList]
  | (i, some b) :: u, w => by
    rw [List.cons_append, chordList, chordList, chordList_append u w]
  | (i, none) :: u, w => by
    rw [List.cons_append, chordList, chordList, chordList_append u w, permutation_append]
    rfl

/-- A word without double points has no chords. -/
theorem chordList_of_classical {u : SingularWord m} (h : u.doublePoints = 0) :
    u.chordList = [] :=
  List.length_eq_zero_iff.1 (by rw [length_chordList, h])

/-- Prescribed permutation and product of chords are shown by a word. -/
theorem exists_word_prod (π : Equiv.Perm (Fin m)) (l : List (Fin m × Fin m))
    (hl : ∀ p ∈ l, p.1 ≠ p.2) : ∃ u : SingularWord m, u.permutation = π ∧
      u.doublePoints = l.length ∧ u.chordDiagram ℤ = (l.map fun p => chord p.1 p.2).prod := by
  obtain ⟨b, rfl⟩ := exists_toPerm_eq π
  obtain ⟨x, x₁, x₂, -⟩ := exists_word b
  obtain ⟨w, w₁, w₂, w₃⟩ := exists_word_chordDiagram ℤ l hl
  exact ⟨x ++ w, by rw [permutation_append, x₂, w₁, mul_one],
    by rw [doublePoints_append, x₁, w₂, zero_add],
    by rw [chordDiagram_append_of_classical ℤ x w x₁, w₃]⟩

/-- A word read on one strand more. -/
def widen (u : SingularWord m) : SingularWord (m + 1) :=
  u.map fun x => (⟨x.1, by omega⟩, x.2)

/-- The new strand stays on the right. -/
theorem permutation_widen_last : ∀ u : SingularWord m,
    (widen u).permutation (Fin.last m) = Fin.last m
  | [] => rfl
  | (i, b) :: u => by
    show Equiv.swap _ _ (permutation (widen u) (Fin.last m)) = _
    rw [permutation_widen_last u]
    refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;>
      · intro h
        have := congrArg Fin.val h
        have := i.2
        simp [left, right] at *
        omega

/-- The old strands move as before. -/
theorem permutation_widen_castSucc : ∀ (u : SingularWord m) (p : Fin m),
    (widen u).permutation p.castSucc = (u.permutation p).castSucc
  | [], _ => rfl
  | (i, b) :: u, p => by
    show Equiv.swap _ _ (permutation (widen u) p.castSucc) =
      (Equiv.swap _ _ (permutation u p)).castSucc
    rw [permutation_widen_castSucc u p,
      ← (Fin.castSucc_injective m).swap_apply]
    rfl

/-- The chords join the old strands. -/
theorem chordList_widen : ∀ u : SingularWord m,
    (widen u).chordList = u.chordList.map (Prod.map Fin.castSucc Fin.castSucc)
  | [] => rfl
  | (i, some b) :: u => chordList_widen u
  | (i, none) :: u => by
    show _ :: chordList (widen u) = _ :: (chordList u).map _
    rw [chordList_widen u]
    congr 1
    refine Prod.ext ?_ ?_ <;>
      · show (permutation (widen u)).symm _ = Fin.castSucc _
        rw [Equiv.symm_apply_eq, permutation_widen_castSucc, Equiv.apply_symm_apply]
        exact Fin.ext rfl

/-- The double points stay. -/
theorem doublePoints_widen (u : SingularWord m) :
    (widen u).doublePoints = u.doublePoints := by
  simp [doublePoints, widen, List.countP_map, Function.comp_def]

/-- The resolutions are widened. -/
theorem resolution_widen : ∀ u : SingularWord m, (widen u).resolution ℤ =
    MonoidAlgebra.mapDomainAlgHom ℤ ℤ (inclusion m.le_succ) (u.resolution ℤ)
  | [] => (map_one (MonoidAlgebra.mapDomainAlgHom ℤ ℤ (inclusion m.le_succ))).symm
  | (i, b) :: u => by
    show resolution ℤ ((_, b) :: widen u) = _
    rw [resolution_cons, resolution_cons, map_mul, resolution_widen u]
    congr 1
    rcases b with _ | _ | _
    · rw [letterResolution, letterResolution, map_sub]
      simp
    all_goals simp [letterResolution]

end SingularWord

namespace FiniteType

open SingularWord

/-- The extension of a function of braids to combinations of braids. -/
def braidExtend (f : BraidGroup m → A) : MonoidAlgebra ℤ (BraidGroup m) →ₗ[ℤ] A :=
  groupAlgebraExtend f

/-- The extension of a function on braids at a multiple of one braid. -/
theorem braidExtend_single (f : BraidGroup m → A) (g : BraidGroup m) (r : ℤ) :
    braidExtend f (single g r) = r • f g :=
  groupAlgebraExtend_single f g r

/-- Two functions that agree after a map on one class of braids agree on its combinations. -/
theorem braidExtend_congr {k : ℕ} {f : BraidGroup m → A} {f' : BraidGroup k → A}
    (b : BraidGroup m) (φ : MonoidAlgebra ℤ (BraidGroup m) →ₗ[ℤ] MonoidAlgebra ℤ (BraidGroup k))
    (h : ∀ g, toPerm g = toPerm b → braidExtend f' (φ (single g 1)) = f g)
    (y : MonoidAlgebra ℤ (pureBraidGroup m)) :
    braidExtend f' (φ (single b 1 * pureAlgHom m ℤ y)) =
      braidExtend f (single b 1 * pureAlgHom m ℤ y) := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a c ha hc => simp only [map_add, mul_add, ha, hc]
  | single p r =>
    have e : single b (1 : ℤ) * pureAlgHom m ℤ (single p r) =
        r • single (b * (p : BraidGroup m)) (1 : ℤ) := by
      simp [pureAlgHom, MonoidAlgebra.single_mul_single]
    rw [e, map_smul, map_smul, map_smul, h _ (by
      rw [map_mul, MonoidHom.mem_ker.1 p.2, mul_one]), braidExtend_single, one_smul]

/-- The value of a function of braids on closed-up chords: on the resolution of a singular word
with that permutation and product of chords, if there is one. -/
def chordValue (f : ∀ m, BraidGroup m → A) (n : ℕ) (m : ℕ) (π : Equiv.Perm (Fin m))
    (l : List (Fin m × Fin m)) : A :=
  open scoped Classical in
  if h : ∃ u : SingularWord m, u.permutation = π ∧ u.doublePoints = n ∧
      u.chordDiagram ℤ = (l.map fun p => chord p.1 p.2).prod
    then braidExtend (f m) (h.choose.resolution ℤ) else 0

/-- What is asked of a function of braids to be the value of an invariant of order at most `n`
on closures that are knots. -/
structure IsClosureFunction (n : ℕ) (f : ∀ m, BraidGroup m → A) : Prop where
  /-- Conjugation keeps the value. -/
  conj {m : ℕ} (a b : BraidGroup m) :
    (∀ i j, (toPerm b).SameCycle i j) → f m (a * b * a⁻¹) = f m b
  /-- Stabilisation keeps the value. -/
  stabilization {m : ℕ} (hm : 0 < m) (b : BraidGroup m) :
    (∀ i j, (toPerm b).SameCycle i j) →
      f (m + 1) (BraidGroup.stabilization hm b true) = f m b
  /-- Resolutions with more than `n` double points go to zero. -/
  vanishes {m : ℕ} (u : SingularWord m) :
    (∀ i j, u.permutation.SameCycle i j) → n < u.doublePoints →
      braidExtend (f m) (u.resolution ℤ) = 0

variable {n : ℕ} {f : ∀ m, BraidGroup m → A} (hf : IsClosureFunction n f)
include hf

/-- On the class of a braid the extension kills the power `n + 1` of the augmentation ideal. -/
theorem IsClosureFunction.translate_eq_zero {b : BraidGroup m}
    (hb : ∀ i j, (toPerm b).SameCycle i j) {y : MonoidAlgebra ℤ (pureBraidGroup m)}
    (hy : y ∈ augmentationPower ℤ (pureBraidGroup m) (n + 1)) :
    braidExtend (f m) (single b 1 * pureAlgHom m ℤ y) = 0 := by
  rw [augmentationPower_eq_span] at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, w₁, w₂, rfl⟩ := hy
    obtain ⟨x, x₁, x₂, x₃⟩ := exists_word b
    have := hf.vanishes (x ++ w) (by simpa [permutation_append, x₂, w₁] using hb)
      (by rw [doublePoints_append, x₁, w₂]; omega)
    rwa [resolution_append, x₃ ℤ, ← pureAlgHom_pureResolution ℤ w₁] at this
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, mul_add, map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, mul_smul_comm, map_smul, hx, smul_zero]

/-- A vanishing combination of products of chords has a vanishing combination of values on the
resolutions of words with one permutation. -/
theorem IsClosureFunction.sum_resolution_eq_zero {π : Equiv.Perm (Fin m)}
    (hπ : ∀ i j, π.SameCycle i j) (s : List (ℤ × SingularWord m))
    (hs : ∀ x ∈ s, x.2.permutation = π ∧ x.2.doublePoints = n)
    (h0 : (s.map fun x => x.1 • x.2.chordDiagram ℤ).sum = 0) :
    (s.map fun x => x.1 • braidExtend (f m) (x.2.resolution ℤ)).sum = 0 := by
  obtain ⟨b, hb⟩ := exists_toPerm_eq π
  have key : ∀ t : List (ℤ × SingularWord m),
      (∀ x ∈ t, x.2.permutation = π ∧ x.2.doublePoints = n) →
      ∃ y, Realizes n (t.map fun x => x.1 • x.2.chordDiagram ℤ).sum y ∧
        (t.map fun x => x.1 • braidExtend (f m) (x.2.resolution ℤ)).sum =
          braidExtend (f m) (single b 1 * pureAlgHom m ℤ y) := by
    intro t ht
    induction t with
    | nil => exact ⟨0, Realizes.zero n, by simp⟩
    | cons x t ih =>
      obtain ⟨hp, hd⟩ := ht x List.mem_cons_self
      obtain ⟨y, hy, hval⟩ := ih fun z hz => ht z (List.mem_cons_of_mem _ hz)
      have hmem : b⁻¹ * underlyingBraid x.2 ∈ pureBraidGroup m := by
        rw [pureBraidGroup, MonoidHom.mem_ker, map_mul, map_inv, toPerm_underlyingBraid, hp, hb,
          inv_mul_cancel]
      have hx := hd ▸ realizes_correction ℤ x.2
      refine ⟨x.1 • (single ⟨_, hmem⟩ 1 * correction ℤ x.2) + y, ?_, ?_⟩
      · rw [List.map_cons, List.sum_cons]
        refine ((hx.congr (mul_mem_augmentationPower_of_mem _ hx.mem) ?_).smul x.1).add hy
        rw [← Submodule.neg_mem_iff, neg_sub]
        exact single_mul_sub_mem _ hx.mem
      · rw [List.map_cons, List.sum_cons, hval, resolution_eq, map_add, mul_add, map_add]
        congr 1
        rw [← map_smul, map_smul (pureAlgHom m ℤ), mul_smul_comm]
        congr 2
        rw [map_mul]
        simp [pureAlgHom, ← mul_assoc, MonoidAlgebra.single_mul_single]
  obtain ⟨y, hy, hval⟩ := key s hs
  rw [hval]
  refine hf.translate_eq_zero (hb ▸ hπ) ?_
  rw [h0] at hy
  simpa using hy.sub_mem (Realizes.zero n)

/-- The chord value is read on any word with the permutation and product of chords. -/
theorem IsClosureFunction.chordValue_eq {π : Equiv.Perm (Fin m)} {l : List (Fin m × Fin m)}
    (hπ : ∀ i j, π.SameCycle i j) (u : SingularWord m) (hp : u.permutation = π)
    (hd : u.doublePoints = n) (hc : u.chordDiagram ℤ = (l.map fun p => chord p.1 p.2).prod) :
    chordValue f n m π l = braidExtend (f m) (u.resolution ℤ) := by
  have h : ∃ u : SingularWord m, u.permutation = π ∧ u.doublePoints = n ∧
      u.chordDiagram ℤ = (l.map fun p => chord p.1 p.2).prod := ⟨u, hp, hd, hc⟩
  rw [chordValue, dif_pos h]
  obtain ⟨h₁, h₂, h₃⟩ := h.choose_spec
  have := hf.sum_resolution_eq_zero hπ [(1, h.choose), (-1, u)]
    (by simp [h₁, h₂, hp, hd]) (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h₃, hc]
      abel)
  simpa [sub_eq_zero, ← sub_eq_add_neg] using this

/-- Conjugating a class of braids does not change the extension. -/
theorem IsClosureFunction.braidExtend_conj {b : BraidGroup m}
    (hb : ∀ i j, (toPerm b).SameCycle i j) (a : BraidGroup m)
    (y : MonoidAlgebra ℤ (pureBraidGroup m)) :
    braidExtend (f m) (single a 1 * (single b 1 * pureAlgHom m ℤ y) * single a⁻¹ 1) =
      braidExtend (f m) (single b 1 * pureAlgHom m ℤ y) :=
  braidExtend_congr b ((LinearMap.mulRight ℤ (single a⁻¹ 1)).comp
    (LinearMap.mulLeft ℤ (single a 1))) (fun g hg => by
      simp [braidExtend_single, MonoidAlgebra.single_mul_single, hf.conj a g (hg ▸ hb)]) y

/-- A braid on one side of a resolution can be moved to the other side. -/
theorem IsClosureFunction.braidExtend_single_mul_comm (a : BraidGroup m) (u : SingularWord m)
    (hu : ∀ i j, (toPerm a * u.permutation).SameCycle i j) :
    braidExtend (f m) (single a 1 * u.resolution ℤ) =
      braidExtend (f m) (u.resolution ℤ * single a 1) := by
  rw [resolution_eq, ← mul_assoc (single a 1), MonoidAlgebra.single_mul_single, one_mul]
  have h := hf.braidExtend_conj (b := a * underlyingBraid u)
    (by rwa [map_mul, toPerm_underlyingBraid]) a⁻¹ (correction ℤ u)
  rw [← h]
  simp [← mul_assoc, MonoidAlgebra.single_mul_single]

/-- Renumbering the strands keeps the chord value. -/
theorem IsClosureFunction.chordValue_relabel (π τ : Equiv.Perm (Fin m))
    (l : List (Fin m × Fin m)) (hl : IsClosableList n π l) :
    chordValue f n m (τ * π * τ⁻¹) (l.map (Prod.map τ τ)) = chordValue f n m π l := by
  obtain ⟨hπ, hlen, hne⟩ := hl
  obtain ⟨u, u₁, u₂, u₃⟩ := exists_word_prod π l hne
  obtain ⟨a, rfl⟩ := exists_toPerm_eq τ
  obtain ⟨x, x₁, x₂, x₃⟩ := exists_word a
  obtain ⟨z, z₁, z₂, z₃⟩ := exists_word a⁻¹
  rw [hf.chordValue_eq hπ u u₁ (u₂.trans hlen) u₃,
    hf.chordValue_eq (fun i j => by simpa [Equiv.Perm.sameCycle_conj] using hπ _ _)
      (x ++ u ++ z) (by simp [permutation_append, x₂, u₁, z₂, mul_assoc])
      (by simp [doublePoints_append, x₁, u₂, z₁, hlen]) ?_]
  · rw [resolution_append, resolution_append, x₃ ℤ, z₃ ℤ, resolution_eq,
      hf.braidExtend_conj (by rwa [toPerm_underlyingBraid, u₁])]
  · rw [chordDiagram_eq_prod, chordList_append, chordList_append, chordList_of_classical x₁,
      chordList_of_classical z₁, z₂, List.map_nil, List.nil_append, List.append_nil, map_inv,
      Equiv.Perm.inv_def, Equiv.symm_symm]
    rw [chordDiagram_eq_prod] at u₃
    have := congrArg (HorizontalChordAlgebra.strandMap (R := ℤ)
      fun i => some ((toPerm a).symm i)) u₃
    simp only [map_list_prod, List.map_map, Function.comp_def,
        HorizontalChordAlgebra.strandMap_symm_chord] at this
    simpa [List.map_map, Function.comp_def] using this

/-- The chord value of a closure function is a closure invariant. -/
theorem isClosureInvariant_chordValue : IsClosureInvariant n (chordValue f n) where
  linear {m} π s hs h0 := by
    rcases s.eq_nil_or_concat' with rfl | ⟨s₀, x₀, hx₀⟩
    · simp
    have hπ := (hs x₀ (by simp [hx₀])).1
    have hex : ∀ x ∈ s, ∃ u : SingularWord m, u.permutation = π ∧ u.doublePoints = n ∧
        u.chordDiagram ℤ = (x.2.map fun p => chord p.1 p.2).prod := fun x hx => by
      obtain ⟨-, hlen, hne⟩ := hs x hx
      obtain ⟨u, h₁, h₂, h₃⟩ := exists_word_prod π x.2 hne
      exact ⟨u, h₁, h₂.trans hlen, h₃⟩
    choose U h₁ h₂ h₃ using hex
    have := hf.sum_resolution_eq_zero hπ (s.attach.map fun x => (x.1.1, U x.1 x.2))
      (by simp only [List.forall_mem_map]; exact fun x _ => ⟨h₁ x.1 x.2, h₂ x.1 x.2⟩)
      (by
        rw [List.map_map, ← h0]
        conv_rhs => rw [← s.attach_map_subtype_val, List.map_map]
        exact congrArg List.sum (List.map_congr_left fun x _ => by simp [h₃]))
    rw [List.map_map] at this
    rw [← this]
    conv_lhs => rw [← s.attach_map_subtype_val, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
    simp [hf.chordValue_eq hπ _ (h₁ x.1 x.2) (h₂ x.1 x.2) (h₃ x.1 x.2)]
  relabel {m} π τ l hl := hf.chordValue_relabel π τ l hl
  rotate {m} π p l hl := by
    obtain ⟨hπ, hlen, hne⟩ := hl
    have hp := hne p List.mem_cons_self
    have hm : 2 ≤ m := by have := p.1.2; have := p.2.2; have := Fin.val_ne_of_ne hp; omega
    let i : Fin (m - 1) := ⟨0, by omega⟩
    obtain ⟨a₀, ha₀⟩ := exists_toPerm_apply hm ![π p.2, π p.1] (by
      intro j k; fin_cases j <;> fin_cases k <;> simp [hp, hp.symm])
    obtain ⟨a, rfl⟩ : ∃ a, a₀ = a⁻¹ := ⟨a₀⁻¹, (inv_inv _).symm⟩
    have hl' : toPerm a⁻¹ (left i) = π p.2 := (congrArg _ (Fin.ext rfl)).trans (ha₀ 0)
    have hr' : toPerm a⁻¹ (right i) = π p.1 := (congrArg _ (Fin.ext rfl)).trans (ha₀ 1)
    obtain ⟨x, x₁, x₂, x₃⟩ := exists_word a⁻¹
    set s : Equiv.Perm (Fin m) := Equiv.swap (left i) (right i) with hs
    obtain ⟨w, w₁, w₂, w₃⟩ := exists_word_prod (s * toPerm a * π) l
      fun q hq => hne q (List.mem_cons_of_mem _ hq)
    have hwl : w.doublePoints + 1 = n := by rw [w₂, ← hlen, List.length_cons]
    have hdel : SingularWord.doublePoints
        ((i, (none : Option Bool)) :: w) = w.doublePoints + 1 := by simp [doublePoints]
    have hperm : SingularWord.permutation (x ++ (i, none) :: w) = π := by
      rw [permutation_append, permutation, x₂, w₁, ← hs, map_inv]
      simp [hs, ← mul_assoc]
    have hone : SingularWord.chordDiagram ℤ ((i, none) :: w) =
        ((p :: l).map fun q => chord q.1 q.2).prod := by
      rw [chordDiagram, List.map_cons, List.prod_cons, w₃]
      congr 1
      have e₁ : (toPerm a) (π p.1) = right i := by rw [← hr', map_inv]; simp
      have e₂ : (toPerm a) (π p.2) = left i := by rw [← hl', map_inv]; simp
      congr 1 <;> rw [w₁, Equiv.symm_apply_eq] <;> simp [hs, e₁, e₂]
    rw [hf.chordValue_eq hπ (x ++ (i, none) :: w) hperm
      (by rw [doublePoints_append, x₁, hdel, hwl, zero_add])
      (by rw [chordDiagram_append_of_classical ℤ _ _ x₁, hone])]
    have hcyc : ∀ j k, (s * toPerm a * π * (toPerm a)⁻¹ * s⁻¹).SameCycle j k := fun j k => by
      rw [show s * toPerm a * π * (toPerm a)⁻¹ * s⁻¹ = (s * toPerm a) * π * (s * toPerm a)⁻¹ by
        group, Equiv.Perm.sameCycle_conj]
      exact hπ _ _
    have hval : chordValue f n m π (l ++ [(π p.1, π p.2)]) =
        braidExtend (f m) (SingularWord.resolution ℤ (w ++ (x ++ [(i, none)]))) := by
      have hrel := (hf.chordValue_relabel π (s * toPerm a) (l ++ [(π p.1, π p.2)])
        ⟨hπ, by simp [← hlen], fun q hq => by
          rcases List.mem_append.1 hq with hq | hq
          · exact hne q (List.mem_cons_of_mem _ hq)
          · rw [List.mem_singleton.1 hq]; exact π.injective.ne hp⟩)
      rw [← hrel, hf.chordValue_eq (fun j k => by rw [Equiv.Perm.sameCycle_conj]; exact hπ _ _)
        (w ++ (x ++ [(i, none)]))]
      · have hsinv : s⁻¹ = s := by rw [hs, Equiv.swap_inv]
        rw [permutation_append, permutation_append, w₁, x₂, permutation, permutation, mul_one,
          ← hs, mul_inv_rev, hsinv, map_inv]
      · rw [doublePoints_append, doublePoints_append, x₁, zero_add, ← hwl]
        simp [doublePoints]
      · have hsinv : s⁻¹ = s := by rw [hs, Equiv.swap_inv]
        have e₁ : (toPerm a) (π p.1) = right i := by rw [← hr', map_inv]; simp
        have e₂ : (toPerm a) (π p.2) = left i := by rw [← hl', map_inv]; simp
        have hx : (SingularWord.permutation (x ++ [(i, none)])).symm = s * toPerm a := by
          rw [← Equiv.Perm.inv_def, permutation_append, x₂, permutation, permutation, mul_one,
            ← hs, mul_inv_rev, hsinv, map_inv, inv_inv]
        rw [chordDiagram_eq_prod, chordList_append, hx, chordList_append,
          chordList_of_classical x₁, List.map_nil, List.nil_append]
        rw [chordDiagram_eq_prod] at w₃
        have := congrArg (HorizontalChordAlgebra.strandMap (R := ℤ)
          fun j => some ((s * toPerm a).symm j)) w₃
        simp only [List.map_append, List.prod_append, List.map_map, Function.comp_def,
          Prod.map_fst, Prod.map_snd, map_list_prod,
              HorizontalChordAlgebra.strandMap_symm_chord] at this ⊢
        rw [this]
        simp [chordList, permutation, Equiv.Perm.one_def, hs, e₁, e₂]
    rw [hval, resolution_append, resolution_append, resolution_append, resolution_cons, x₃ ℤ]
    simp only [resolution, List.map_cons, List.map_nil, List.prod_nil, mul_one, List.prod_cons]
    rw [← resolution, letterResolution]
    simp only [mul_sub, sub_mul, map_sub, ← mul_assoc, MonoidAlgebra.single_mul_single, one_mul]
    have hsw : ∀ g, toPerm g = s → ∀ j k,
        (toPerm (a⁻¹ * g) * w.permutation).SameCycle j k := fun g hg j k => by
      rw [map_mul, hg, w₁, map_inv, show (toPerm a)⁻¹ * s * (s * toPerm a * π) =
        (toPerm a)⁻¹ * (s * s) * toPerm a * π by group, hs, Equiv.swap_mul_self]
      simpa using hπ j k
    rw [hf.braidExtend_single_mul_comm _ w (hsw _ (toPerm_σ i)),
      hf.braidExtend_single_mul_comm _ w (hsw _ (by rw [map_inv, toPerm_σ, Equiv.swap_inv]))]
  stabilize {k} π π' l hl hπ' hlast := by
    obtain ⟨hπ, hlen, hne⟩ := hl
    obtain ⟨u, u₁, u₂, u₃⟩ := exists_word_prod π l hne
    let c : Fin (k + 2 - 1) := ⟨k, by omega⟩
    set t : Equiv.Perm (Fin (k + 2)) := Equiv.swap (Fin.last k).castSucc (Fin.last (k + 1))
      with ht
    have hperm : (widen u).permutation * t = π' := by
      ext1 j
      obtain ⟨j, rfl⟩ := t.surjective j
      rw [Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply t t, ht, Equiv.swap_mul_self,
        Equiv.Perm.one_apply, ← ht]
      induction j using Fin.lastCases with
      | last =>
        rw [permutation_widen_last]
        exact hlast.symm.trans (congrArg π' (by rw [ht, Equiv.swap_apply_right]))
      | cast j => rw [permutation_widen_castSucc, u₁]; exact (hπ' j).symm
    have hcyc : ∀ i j, π'.SameCycle i j := fun i j => by
      have hstep : ∀ a, π'.SameCycle (stabilizeStrand a) (stabilizeStrand (π a)) := fun a => by
        by_cases ha : π a = Fin.last k
        · have h := hπ' a
          rw [ha] at h
          refine ⟨2, ?_⟩
          show π' (π' (stabilizeStrand a)) = _
          rw [h, hlast, ha]
          simp [stabilizeStrand]
        · refine ⟨1, ?_⟩
          rw [zpow_one, hπ']
          refine (Equiv.swap_apply_of_ne_of_ne ?_ ?_).symm
          · exact fun e => ha (Fin.castSucc_injective _ e)
          · exact Fin.castSucc_ne_last _
      have hnat : ∀ (N : ℕ) a, π'.SameCycle (stabilizeStrand a) (stabilizeStrand ((π ^ N) a)) := by
        intro N
        induction N with
        | zero => exact fun a => Equiv.Perm.SameCycle.refl _ _
        | succ N ih =>
          intro a
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact (ih a).trans (hstep _)
      have hall : ∀ x, π'.SameCycle (stabilizeStrand 0) x := fun x => by
        obtain ⟨y, rfl⟩ : ∃ y, t y = x := t.surjective x
        induction y using Fin.lastCases with
        | last =>
          obtain ⟨N, hN⟩ := (hπ 0 (π.symm (Fin.last k))).exists_nat_pow_eq
          refine (hnat N 0).trans ?_
          rw [hN]
          refine ⟨1, ?_⟩
          rw [zpow_one, hπ', Equiv.apply_symm_apply, ht]
          simp
        | cast y =>
          obtain ⟨N, hN⟩ := (hπ 0 y).exists_nat_pow_eq
          have := hnat N 0
          rw [hN] at this
          exact this
      exact (hall i).symm.trans (hall j)
    rw [hf.chordValue_eq hπ u u₁ (u₂.trans hlen) u₃,
      hf.chordValue_eq hcyc (widen u ++ [(c, some true)])
        (by rw [permutation_append, ← hperm, ht]; congr 1)
        (by rw [doublePoints_append, doublePoints_widen, u₂, hlen]; simp [doublePoints]) ?_]
    · rw [resolution_append, resolution_widen, resolution_eq ℤ u]
      refine braidExtend_congr (underlyingBraid u)
        ((LinearMap.mulRight ℤ (resolution ℤ [(c, some true)])).comp
          (MonoidAlgebra.mapDomainAlgHom ℤ ℤ (inclusion (k + 1).le_succ)).toLinearMap)
              (fun g hg => ?_) _
      rw [toPerm_underlyingBraid, u₁] at hg
      simpa [resolution, letterResolution, MonoidAlgebra.single_mul_single, braidExtend_single,
        BraidGroup.stabilization] using hf.stabilization k.succ_pos g (hg ▸ hπ)
    · have hsymm : (SingularWord.permutation [(c, some true)]).symm = t := by
        rw [← Equiv.Perm.inv_def, permutation, permutation, mul_one, Equiv.swap_inv]
        rfl
      rw [chordDiagram_eq_prod, chordList_append, chordList_widen, hsymm]
      rw [chordDiagram_eq_prod] at u₃
      have := congrArg (HorizontalChordAlgebra.strandMap (R := ℤ) fun i : Fin (k + 2) =>
        (Fin.lastCases none some i : Option (Fin (k + 1)))) u₃
      have h₂ := congrArg (HorizontalChordAlgebra.strandMap (R := ℤ)
        fun j => some (t.symm j)) this
      have hch : ∀ a b : Fin (k + 1), a ≠ b →
          HorizontalChordAlgebra.strandMap (R := ℤ) (fun i : Fin (k + 2) =>
            (Fin.lastCases none some i : Option (Fin (k + 1)))) (chord a b) =
            chord a.castSucc b.castSucc := fun a b hab => by
        rw [HorizontalChordAlgebra.strandMap_chord, HorizontalChordAlgebra.blockChord, if_neg hab]
        simp only [Finset.sum_filter]
        rw [Finset.sum_eq_single a.castSucc, Finset.sum_eq_single b.castSucc] <;>
          simp +contextual [Fin.forall_fin_succ', Fin.castSucc_inj]
      have hmap : ∀ L : List (Fin (k + 1) × Fin (k + 1)), (∀ q ∈ L, q.1 ≠ q.2) →
          HorizontalChordAlgebra.strandMap (R := ℤ) (fun j => some (t.symm j))
            (HorizontalChordAlgebra.strandMap (fun i : Fin (k + 2) =>
              (Fin.lastCases none some i : Option (Fin (k + 1))))
              (L.map fun q => chord q.1 q.2).prod) =
            (L.map fun q => chord (t q.1.castSucc) (t q.2.castSucc)).prod := fun L hL => by
        simp only [map_list_prod, List.map_map]
        refine congrArg List.prod (List.map_congr_left fun q hq => ?_)
        simp only [Function.comp_apply]
        rw [hch _ _ (hL q hq), HorizontalChordAlgebra.strandMap_symm_chord]
      rw [hmap _ (ne_of_mem_chordList u), hmap _ hne] at h₂
      simpa [chordList, List.map_map, Function.comp_def, stabilizeStrand, ← ht] using h₂

end FiniteType

end Canon

end
