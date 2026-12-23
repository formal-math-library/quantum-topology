/-
Unimodularity for two vertices with two contracted pairs.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.WeakHypotheses.PairBracket

/-!
# A loop next to another pair

When both fields of the second pair lie at the first vertex they form a short loop there.  For
fixed numbers at the second vertex and a fixed component of the first pair the Koszul sign is that
of the loop up to a constant, so these numberings sum to zero by unimodularity.

## Main definitions

* `QuantisationTheory.BVBFV.IsLoopNumbering`: the numberings in such a fibre.
* `QuantisationTheory.BVBFV.loopSign`: the sign of their loop.

## Main results

* `QuantisationTheory.BVBFV.pairSum_loop_eq_zero`: the relation of unimodularity.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n r : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N} {s t : V.Monomial}

variable (G) in
/-- A field of the first of two given monomials. -/
def firstField (s t : V.Monomial) (a : Fin (V.arity s)) : PairSlot V G ![s, t] :=
  Sum.inl ⟨(0 : Fin (0 + 2)), a⟩

variable (G) in
/-- A field of the second of two given monomials. -/
def secondField (s t : V.Monomial) (b : Fin (V.arity t)) : PairSlot V G ![s, t] :=
  Sum.inl ⟨(1 : Fin (0 + 2)), b⟩

theorem firstField_injective : Function.Injective (firstField G s t) := fun _ _ h =>
  eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2

theorem secondField_injective : Function.Injective (secondField G s t) := fun _ _ h =>
  eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2

theorem exists_field_eq (h : PairSlot V G ![s, t]) :
    (∃ a, firstField G s t a = h) ∨ ∃ b, secondField G s t b = h :=
  forall_pairSlot (C := fun h => (∃ a, firstField G s t a = h) ∨ ∃ b, secondField G s t b = h)
    (fun a => Or.inl ⟨a, rfl⟩) (fun b => Or.inr ⟨b, rfl⟩) h

theorem firstField_ne_secondField (a : Fin (V.arity s)) (b : Fin (V.arity t)) :
    firstField G s t a ≠ secondField G s t b := fun h =>
  Fin.zero_ne_one (congrArg slotVertex h)

/-- The numbers of the second pair. -/
def tailPair (r : ℕ) : Fin (4 + r) × Fin (4 + r) :=
  (Fin.castAdd r 2, Fin.castAdd r 3)

theorem tailPair_ne (r : ℕ) : (tailPair r).1 ≠ (tailPair r).2 := fun h => by
  simp [tailPair, Fin.ext_iff] at h

/-- Away from the second pair the letters do not depend on its component. -/
theorem pairWord_congr {i c c' : ι} {w : Fin r → ι ⊕ ι} {k : Fin (4 + r)}
    (h2 : k ≠ (tailPair r).1) (h3 : k ≠ (tailPair r).2) :
    pairWord i c w k = pairWord i c' w k := by
  induction k using Fin.addCases with
  | left k =>
    simp only [pairWord, Fin.append_left]
    fin_cases k <;> first | rfl | exact absurd rfl h2 | exact absurd rfl h3
  | right k => simp [pairWord]

/-- The degrees of the letters do not depend on the components. -/
theorem fieldDegree_pairWord (i c c' : ι) (w : Fin r → ι ⊕ ι) (k : Fin (4 + r)) :
    fieldDegree n (pairWord i c w k) = fieldDegree n (pairWord i c' w k) := by
  induction k using Fin.addCases with
  | left k =>
    simp only [pairWord, Fin.append_left]
    fin_cases k <;> rfl
  | right k => simp [pairWord]

variable (g : Fin (V.arity t) → Fin (4 + r)) (i : ι) (w : Fin r → ι ⊕ ι)

open Classical in
/-- The numbers of the external fields of a loop at the first vertex. -/
def loopPlaces : Finset (Fin (4 + r)) :=
  Finset.univ.filter fun k => k ∉ Set.range g ∧ k ≠ (tailPair r).1 ∧ k ≠ (tailPair r).2

/-- The word of a loop at the first vertex. -/
def loopWord : List (ι ⊕ ι) :=
  List.ofFn fun k => pairWord i i w ((loopPlaces g).orderIsoOfFin rfl k)

/-- The places of the letters of this word. -/
def loopPlace : Fin (loopWord g i w).length ≃ loopPlaces g :=
  (finCongr List.length_ofFn).trans ((loopPlaces g).orderIsoOfFin rfl).toEquiv

/-- The key of a number in the loop. -/
def loopKey (k : Fin (4 + r)) : WithBot (WithBot (WithBot (Fin (loopWord g i w).length))) :=
  if k = (tailPair r).1 then ⊥ else
    if hk : k ∈ loopPlaces g then
      WithBot.some (WithBot.some (WithBot.some ((loopPlace g i w).symm ⟨k, hk⟩)))
    else WithBot.some ⊥

variable (G) in
/-- The sign of a loop at the first vertex in a numbering. -/
def loopSign (z : Σ s : V.Monomial, PairSlot V G ![s, t] ≃ Fin (4 + r)) : ℤˣ :=
  sortingSign (((V.coeffDegree z.1 : ℤ), WithBot.some (WithBot.some ⊥)) ::
    (List.finRange (V.arity z.1)).map fun a =>
      (fieldDegree n (V.field z.1 a), loopKey g i w (z.2 (firstField G z.1 t a))))

variable (G) in
/-- The numberings with these numbers at the second vertex and this first component. -/
def IsLoopNumbering (z : Σ s : V.Monomial, PairSlot V G ![s, t] ≃ Fin (4 + r)) : Prop :=
  (∀ b, z.2 (secondField G z.1 t b) = g b) ∧ ∃ c, ∀ h, h.field = pairWord i c w (z.2 h)

variable {g i w}

theorem mem_loopPlaces {k : Fin (4 + r)} :
    k ∈ loopPlaces g ↔ k ∉ Set.range g ∧ k ≠ (tailPair r).1 ∧ k ≠ (tailPair r).2 := by
  simp [loopPlaces]

theorem get_loopWord (k : Fin (loopWord g i w).length) :
    (loopWord g i w).get k = pairWord i i w (loopPlace g i w k) :=
  (List.get_ofFn _ k).trans rfl

theorem loopKey_fst : loopKey g i w (tailPair r).1 = ⊥ :=
  if_pos rfl

theorem loopKey_snd : loopKey g i w (tailPair r).2 = WithBot.some ⊥ :=
  (if_neg (tailPair_ne r).symm).trans (dif_neg fun h => (mem_loopPlaces.1 h).2.2 rfl)

theorem loopKey_place (k : Fin (loopWord g i w).length) :
    loopKey g i w (loopPlace g i w k : Fin (4 + r)) =
      WithBot.some (WithBot.some (WithBot.some k)) :=
  (if_neg (mem_loopPlaces.1 (loopPlace g i w k).2).2.1).trans ((dif_pos (loopPlace g i w k).2).trans
    (by simp))

/-- A number away from the second vertex is at the first one. -/
theorem exists_firstField {z : Σ s : V.Monomial, PairSlot V G ![s, t] ≃ Fin (4 + r)}
    (hz : ∀ b, z.2 (secondField G z.1 t b) = g b) {k : Fin (4 + r)} (hk : k ∉ Set.range g) :
    ∃ a, z.2 (firstField G z.1 t a) = k := by
  rcases exists_field_eq (z.2.symm k) with ⟨a, ha⟩ | ⟨b, hb⟩
  · exact ⟨a, (Equiv.eq_symm_apply _).1 ha⟩
  · exact absurd ⟨b, (hz b).symm.trans ((Equiv.eq_symm_apply _).1 hb)⟩ hk

theorem not_mem_range_firstField {z : Σ s : V.Monomial, PairSlot V G ![s, t] ≃ Fin (4 + r)}
    (hz : ∀ b, z.2 (secondField G z.1 t b) = g b) (a : Fin (V.arity z.1)) :
    z.2 (firstField G z.1 t a) ∉ Set.range g := by
  rintro ⟨b, hb⟩
  exact firstField_ne_secondField a b (z.2.injective (hb.symm.trans (hz b).symm))

/-- The sign of a numbering is that of its loop, up to a constant of the fibre. -/
theorem pairNumberingSign_mul_loopSign {z z' : Σ s : V.Monomial, PairSlot V G ![s, t] ≃ Fin (4 + r)}
    (hz : IsLoopNumbering G g i w z) (hz' : IsLoopNumbering G g i w z') :
    pairNumberingSign z.2 * loopSign G g i w z = pairNumberingSign z'.2 * loopSign G g i w z' := by
  classical
  let deg : Option (Fin (4 + r)) → ℤ := fun k =>
    k.elim (V.coeffDegree z'.1 : ℤ) fun k => fieldDegree n (pairWord i i w k)
  let fK : Option (Fin (4 + r)) → ℕ := fun k => k.elim 0 fun k => 2 + k.1
  let fL : Option (Fin (4 + r)) → WithBot (WithBot (WithBot (Fin (loopWord g i w).length))) :=
    fun k => k.elim (WithBot.some (WithBot.some ⊥)) (loopKey g i w)
  let L : (Σ s : V.Monomial, PairSlot V G ![s, t] ≃ Fin (4 + r)) → List (Option (Fin (4 + r))) :=
    fun z => none :: (List.finRange (V.arity z.1)).map fun a => some (z.2 (firstField G z.1 t a))
  have hperm : (L z).Perm (L z') := by
    refine List.Perm.cons _ ((List.perm_ext_iff_of_nodup ?_ ?_).2 fun k => ?_)
    · exact (List.nodup_finRange _).map fun a a' h =>
        firstField_injective (z.2.injective (Option.some.inj h))
    · exact (List.nodup_finRange _).map fun a a' h =>
        firstField_injective (z'.2.injective (Option.some.inj h))
    · simp only [List.mem_map, List.mem_finRange, true_and]
      constructor <;> rintro ⟨a, rfl⟩
      · obtain ⟨a', ha'⟩ := exists_firstField hz'.1 (not_mem_range_firstField hz.1 a)
        exact ⟨a', congrArg some ha'⟩
      · obtain ⟨a', ha'⟩ := exists_firstField hz.1 (not_mem_range_firstField hz'.1 a)
        exact ⟨a', congrArg some ha'⟩
  have hdeg : ∀ {y}, IsLoopNumbering G g i w y → ∀ a,
      deg (some (y.2 (firstField G y.1 t a))) = fieldDegree n (V.field y.1 a) := by
    intro y hy a
    obtain ⟨c, hc⟩ := hy.2
    exact (fieldDegree_pairWord i i c w _).trans
      (congrArg (fieldDegree n) (hc (firstField G y.1 t a))).symm
  have hcs : (V.coeffDegree z.1 : ℤ) = V.coeffDegree z'.1 := by
    have hsum : ∀ {y}, IsLoopNumbering G g i w y → (V.coeffDegree y.1 : ℤ) +
        ((L y).tail.map deg).sum = (n : ℤ) + 1 := fun {y} hy => by
      refine Eq.trans ?_ (coeffDegree_add_sum_fieldDegree y.1)
      simp only [L, List.tail_cons, List.map_map]
      congr 2
      exact List.map_congr_left fun a _ => hdeg hy a
    have h1 := hsum hz
    have h1' := hsum hz'
    have he : ((L z).tail.map deg).sum = ((L z').tail.map deg).sum :=
      (hperm.cons_inv.map deg).sum_eq
    omega
  have hblock : ∀ {y}, IsLoopNumbering G g i w y →
      (V.coeffDegree y.1 : ℤ) = V.coeffDegree z'.1 →
      pairNumberingSign y.2 = sortingSign (keyed deg fK (L y)) *
          sortingSign (((V.coeffDegree t : ℤ), 1) :: (List.finRange (V.arity t)).map
            fun b => (fieldDegree n (V.field t b), 2 + (g b).1)) *
          (crossParity (keyed deg fK (L y)) (((V.coeffDegree t : ℤ), 1) ::
            (List.finRange (V.arity t)).map
              fun b => (fieldDegree n (V.field t b), 2 + (g b).1))).negOnePow ∧
        loopSign G g i w y = sortingSign (keyed deg fL (L y)) := by
    intro y hy hc
    constructor
    · rw [← sortingSign_append, pairNumberingSign_eq]
      refine congrArg sortingSign (List.map_append.trans (congrArg₂ (· ++ ·) ?_ ?_))
      · refine congrArg₂ List.cons (Prod.ext hc rfl) ?_
        refine List.map_map.trans (Eq.trans ?_ List.map_map.symm)
        exact List.map_congr_left fun a _ => Prod.ext (hdeg hy a).symm rfl
      · refine congrArg₂ List.cons rfl ?_
        refine List.map_map.trans ?_
        exact List.map_congr_left fun b _ => Prod.ext rfl
          (congrArg (fun k : Fin (4 + r) => 2 + k.1) (hy.1 b))
    · rw [loopSign]
      refine congrArg sortingSign (congrArg₂ List.cons (Prod.ext hc rfl) ?_)
      refine Eq.trans ?_ List.map_map.symm
      exact List.map_congr_left fun a _ => Prod.ext (hdeg hy a).symm rfl
  obtain ⟨e1, e1'⟩ := hblock hz hcs
  obtain ⟨e2, e2'⟩ := hblock hz' rfl
  have hinjK : Function.Injective fK := by
    rintro (_ | a) (_ | b) h
    · rfl
    · exact absurd h (by simp [fK]; omega)
    · exact absurd h (by simp [fK])
    · exact congrArg some (Fin.ext (by simpa [fK] using h))
  have hnodup : (L z).Nodup := List.nodup_cons.2 ⟨by simp, (List.nodup_finRange _).map
    fun a a' h => firstField_injective (z.2.injective (Option.some.inj h))⟩
  have hinjL : ∀ k ∈ L z, ∀ l ∈ L z, fL k = fL l → k = l := by
    have hmem : ∀ k, some k ∈ L z → k ∉ Set.range g := fun k hk => by
      simp only [L, List.mem_cons, reduceCtorEq, List.mem_map, Option.some.injEq, false_or] at hk
      obtain ⟨a, -, rfl⟩ := hk
      exact not_mem_range_firstField hz.1 a
    have hcases : ∀ k, some k ∈ L z → k = (tailPair r).1 ∨ k = (tailPair r).2 ∨
        ∃ l, ((loopPlace g i w l : loopPlaces g) : Fin (4 + r)) = k := fun k hk => by
      by_cases e2 : k = (tailPair r).1
      · exact Or.inl e2
      by_cases e3 : k = (tailPair r).2
      · exact Or.inr (Or.inl e3)
      exact Or.inr (Or.inr ⟨(loopPlace g i w).symm ⟨k, mem_loopPlaces.2 ⟨hmem k hk, e2, e3⟩⟩,
        by simp⟩)
    have hsome : ∀ k, fL (some k) = loopKey g i w k := fun _ => rfl
    have hnone : fL none = WithBot.some (WithBot.some ⊥) := rfl
    rintro (_ | a) ha (_ | b) hb h
    · rfl
    · rcases hcases b hb with rfl | rfl | ⟨l, rfl⟩ <;>
        simp [hsome, hnone, loopKey_fst, loopKey_snd, loopKey_place] at h
    · rcases hcases a ha with rfl | rfl | ⟨l, rfl⟩ <;>
        simp [hsome, hnone, loopKey_fst, loopKey_snd, loopKey_place] at h
    · rcases hcases a ha with rfl | rfl | ⟨l, rfl⟩ <;>
        rcases hcases b hb with rfl | rfl | ⟨l', rfl⟩ <;>
        simp [hsome, loopKey_fst, loopKey_snd, loopKey_place] at h ⊢
      exact h
  rw [e1, e1', e2, e2', crossParity_perm_left (hperm.map _),
    mul_right_comm _ _ (sortingSign (keyed deg fL (L z))),
    mul_right_comm _ _ (sortingSign (keyed deg fL (L z'))),
    mul_right_comm (sortingSign (keyed deg fK (L z))),
    mul_right_comm (sortingSign (keyed deg fK (L z'))),
    sortingSign_mul_sortingSign_perm deg hperm (hnodup.map hinjK)
      (List.Nodup.map_on hinjL hnodup)]

variable [Fintype ι] [DecidableEq ι]

open Classical in
/-- The sum over the numberings in terms of unimodularity. -/
theorem sum_loopSign_eq_zero (hV : V.IsUnimodular) (hg : Function.Injective g)
    (h2 : (tailPair r).1 ∉ Set.range g) (h3 : (tailPair r).2 ∉ Set.range g)
    (hfield : ∀ b, V.field t b = pairWord i i w (g b)) (x : P.M) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    ∑ z ∈ Finset.univ.filter (IsLoopNumbering G g i w),
      signValue (loopSign G g i w z) * wedgeValue [V.coeffAt z.1 x] v = 0 := by
  have hl := hV (loopWord g i w) x q v
  rw [Interaction.loopCoefficient] at hl
  refine Eq.trans ?_ hl
  simp only [Finset.sum_sigma']
  rw [← Finset.sum_filter]
  set Ω := (Finset.univ.sigma fun _ : ι => Finset.univ.sigma fun s : V.Monomial =>
    Finset.univ.sigma fun a : Fin (V.arity s) => Finset.univ.sigma fun b : Fin (V.arity s) =>
      (Finset.univ : Finset ({p // p ≠ a ∧ p ≠ b} → Fin (loopWord g i w).length))).filter fun z =>
    V.field z.2.1 z.2.2.1 = Sum.inl z.1 ∧ V.field z.2.1 z.2.2.2.1 = Sum.inr z.1 ∧
      Function.Bijective z.2.2.2.2 ∧ ∀ p, (loopWord g i w).get (z.2.2.2.2 p) = V.field z.2.1 p.1
  let num : ∀ z : (Σ _ : ι, Σ s : V.Monomial, Σ a : Fin (V.arity s), Σ b : Fin (V.arity s),
      ({p // p ≠ a ∧ p ≠ b} → Fin (loopWord g i w).length)),
      PairSlot V G ![z.2.1, t] → Fin (4 + r) := fun z h =>
    Sum.elim (fun e : Fin (V.arity z.2.1) =>
      if he : e ≠ z.2.2.1 ∧ e ≠ z.2.2.2.1 then (loopPlace g i w (z.2.2.2.2 ⟨e, he⟩) : Fin (4 + r))
      else if e = z.2.2.1 then (tailPair r).1 else (tailPair r).2) g
      ((slotSplit G ![z.2.1, t]).symm h)
  have num0 : ∀ z e, num z (firstField G z.2.1 t e) =
      if he : e ≠ z.2.2.1 ∧ e ≠ z.2.2.2.1 then (loopPlace g i w (z.2.2.2.2 ⟨e, he⟩) : Fin (4 + r))
      else if e = z.2.2.1 then (tailPair r).1 else (tailPair r).2 := fun z e =>
    congrArg (Sum.elim _ _) (slotSplit_symm_zero (τ := ![z.2.1, t]) e)
  have num1 : ∀ z b, num z (secondField G z.2.1 t b) = g b := fun z b =>
    congrArg (Sum.elim _ _) (slotSplit_symm_one (τ := ![z.2.1, t]) b)
  have hplace : ∀ k, ((loopPlace g i w k : loopPlaces g) : Fin (4 + r)) ∉ Set.range g ∧
      ((loopPlace g i w k : loopPlaces g) : Fin (4 + r)) ≠ (tailPair r).1 ∧
      ((loopPlace g i w k : loopPlaces g) : Fin (4 + r)) ≠ (tailPair r).2 :=
    fun k => mem_loopPlaces.1 (loopPlace g i w k).2
  have hne : ∀ z ∈ Ω, z.2.2.1 ≠ z.2.2.2.1 := fun z hz he => by
    obtain ⟨-, ha, hb, -⟩ := Finset.mem_filter.1 hz
    rw [he, hb] at ha
    cases ha
  have hcond : ∀ z ∈ Ω, Function.Bijective (num z) ∧
      ∀ h, h.field = pairWord i z.1 w (num z h) := by
    intro z hz
    obtain ⟨-, ha, hb, hσ, hget⟩ := Finset.mem_filter.1 hz
    have hab := hne z hz
    obtain ⟨c, s, a, b, σ⟩ := z
    simp only at ha hb hσ hget hab
    have hor : ∀ e, ¬(e ≠ a ∧ e ≠ b) → e ≠ a → e = b := fun e h h' => by tauto
    refine ⟨⟨fun h h' he => ?_, fun k => ?_⟩, fun h => ?_⟩
    · rcases exists_field_eq h with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;>
        rcases exists_field_eq h' with ⟨e', rfl⟩ | ⟨e', rfl⟩ <;>
        simp only [num0, num1] at he
      · split_ifs at he with e1 e2 e3 e4 e5 e6
        · have := hσ.1 ((loopPlace g i w).injective (Subtype.ext he))
          exact congrArg (firstField G s t) (congrArg Subtype.val this)
        · exact absurd he (hplace _).2.1
        · exact absurd he (hplace _).2.2
        · exact absurd he.symm (hplace _).2.1
        · exact congrArg (firstField G s t) (‹e = a›.trans ‹e' = a›.symm)
        · exact absurd he (tailPair_ne r)
        · exact absurd he.symm (hplace _).2.2
        · exact absurd he.symm (tailPair_ne r)
        · rw [hor e ‹_› ‹_›, hor e' ‹_› ‹_›]
      · split_ifs at he
        · exact absurd ⟨e', he.symm⟩ (hplace _).1
        · exact absurd ⟨e', he.symm⟩ h2
        · exact absurd ⟨e', he.symm⟩ h3
      · split_ifs at he
        · exact absurd ⟨e, he⟩ (hplace _).1
        · exact absurd ⟨e, he⟩ h2
        · exact absurd ⟨e, he⟩ h3
      · rw [hg he]
    · by_cases e1 : k ∈ Set.range g
      · obtain ⟨b', rfl⟩ := e1
        exact ⟨secondField G s t b', num1 _ b'⟩
      by_cases e2 : k = (tailPair r).1
      · exact ⟨firstField G s t a, by rw [num0, dif_neg fun h => h.1 rfl, if_pos rfl, e2]⟩
      by_cases e3 : k = (tailPair r).2
      · exact ⟨firstField G s t b, by rw [num0, dif_neg fun h => h.2 rfl, if_neg hab.symm, e3]⟩
      obtain ⟨e, he⟩ := hσ.2 ((loopPlace g i w).symm ⟨k, mem_loopPlaces.2 ⟨e1, e2, e3⟩⟩)
      refine ⟨firstField G s t e.1, (num0 ⟨c, s, a, b, σ⟩ e.1).trans ((dif_pos e.2).trans ?_)⟩
      show ((loopPlace g i w (σ e) : loopPlaces g) : Fin (4 + r)) = k
      rw [he, Equiv.apply_symm_apply]
    · rcases exists_field_eq h with ⟨e, rfl⟩ | ⟨e, rfl⟩
      · show V.field s e = _
        rw [num0]
        split_ifs with e1 e2
        · rw [← pairWord_congr (c := i) (hplace _).2.1 (hplace _).2.2, ← get_loopWord]
          exact (hget ⟨e, e1⟩).symm
        · rw [show e = a from e2]
          exact ha.trans (Fin.append_left ![Sum.inl i, Sum.inr i, Sum.inl c, Sum.inr c] w 2).symm
        · rw [hor e e1 e2]
          exact hb.trans (Fin.append_left ![Sum.inl i, Sum.inr i, Sum.inl c, Sum.inr c] w 3).symm
      · show V.field t e = _
        rw [num1, hfield]
        exact pairWord_congr (fun h => h2 ⟨e, h⟩) fun h => h3 ⟨e, h⟩
  symm
  refine Finset.sum_bij (fun z hz => (⟨z.2.1, Equiv.ofBijective (num z) (hcond z hz).1⟩ :
      Σ s : V.Monomial, PairSlot V G ![s, t] ≃ Fin (4 + r))) (fun z hz => ?_)
    (fun z hz z' hz' he => ?_) (fun z hz => ?_) fun z hz => ?_
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, num1 z, z.1, (hcond z hz).2⟩
  · obtain ⟨-, ha, -⟩ := Finset.mem_filter.1 hz
    obtain ⟨-, ha', -⟩ := Finset.mem_filter.1 hz'
    have hab := hne z hz
    have hab' := hne z' hz'
    obtain ⟨c, s, a, b, σ⟩ := z
    obtain ⟨c', s', a', b', σ'⟩ := z'
    obtain ⟨rfl, he⟩ := Sigma.mk.inj he
    simp only at ha ha' hab hab'
    have hnum : ∀ e, num ⟨c, s, a, b, σ⟩ (firstField G s t e) =
        num ⟨c', s, a', b', σ'⟩ (firstField G s t e) := fun e => Equiv.congr_fun (eq_of_heq he) _
    simp only [num0] at hnum
    obtain rfl : a = a' := by
      have h := hnum a
      rw [dif_neg fun h => h.1 rfl, if_pos rfl] at h
      split_ifs at h with h1 h1'
      · exact absurd h.symm (hplace _).2.1
      · exact h1'
      · exact absurd h (tailPair_ne r)
    obtain rfl : c = c' := Sum.inl.inj (ha.symm.trans ha')
    obtain rfl : b = b' := by
      have h := hnum b
      rw [dif_neg fun h => h.2 rfl, if_neg hab.symm] at h
      by_contra hb
      rw [dif_pos ⟨hab.symm, hb⟩] at h
      exact (hplace _).2.2 h.symm
    obtain rfl : σ = σ' := by
      funext e
      have h := hnum e.1
      rw [dif_pos e.2, dif_pos e.2] at h
      exact (loopPlace g i w).injective (Subtype.ext h)
    rfl
  · obtain ⟨-, hz1, c, hc⟩ := Finset.mem_filter.1 hz
    obtain ⟨a, ha⟩ := exists_firstField hz1 h2
    obtain ⟨b, hb⟩ := exists_firstField hz1 h3
    obtain ⟨s, π⟩ := z
    simp only at hz1 hc ha hb
    have hK : ∀ e : {p // p ≠ a ∧ p ≠ b}, π (firstField G s t e.1) ∈ loopPlaces g := fun e =>
      mem_loopPlaces.2 ⟨not_mem_range_firstField (z := ⟨s, π⟩) hz1 e.1,
        fun h => e.2.1 (firstField_injective (π.injective (h.trans ha.symm))),
        fun h => e.2.2 (firstField_injective (π.injective (h.trans hb.symm)))⟩
    have hab : a ≠ b := fun h => tailPair_ne r (ha.symm.trans (h ▸ hb))
    let σ : {p // p ≠ a ∧ p ≠ b} → Fin (loopWord g i w).length := fun e =>
      (loopPlace g i w).symm ⟨_, hK e⟩
    have hσo : ∀ e, ((loopPlace g i w (σ e) : loopPlaces g) : Fin (4 + r)) =
        π (firstField G s t e.1) := fun e => by simp [σ]
    have hσ : Function.Bijective σ := by
      refine ⟨fun e e' h => Subtype.ext (firstField_injective (π.injective
        ((hσo e).symm.trans ((congrArg (fun k => ((loopPlace g i w k : loopPlaces g) : Fin (4 + r)))
          h).trans (hσo e'))))), fun k => ?_⟩
      obtain ⟨hk1, hk2, hk3⟩ := hplace k
      obtain ⟨e, he⟩ := exists_firstField (z := ⟨s, π⟩) hz1 hk1
      have hea : e ≠ a := fun h => hk2 (he.symm.trans (h ▸ ha))
      have heb : e ≠ b := fun h => hk3 (he.symm.trans (h ▸ hb))
      exact ⟨⟨e, hea, heb⟩,
        (loopPlace g i w).injective (Subtype.ext ((hσo ⟨e, hea, heb⟩).trans he))⟩
    refine ⟨⟨c, s, a, b, σ⟩, Finset.mem_filter.2 ⟨by simp, ?_, ?_, hσ, fun e => ?_⟩,
      Sigma.ext rfl (heq_of_eq (Equiv.ext fun h => ?_))⟩
    · have h := hc (firstField G s t a)
      rw [ha] at h
      exact h.trans (Fin.append_left _ w 2)
    · have h := hc (firstField G s t b)
      rw [hb] at h
      exact h.trans (Fin.append_left _ w 3)
    · show (loopWord g i w).get (σ e) = _
      rw [get_loopWord, hσo e]
      exact (pairWord_congr (mem_loopPlaces.1 (hK e)).2.1 (mem_loopPlaces.1 (hK e)).2.2).trans
        (hc (firstField G s t e.1)).symm
    · show num ⟨c, s, a, b, σ⟩ h = π h
      rcases exists_field_eq h with ⟨e, rfl⟩ | ⟨e, rfl⟩
      · rw [num0]
        split_ifs with e1 e2
        · exact hσo ⟨e, e1⟩
        · rw [show e = a from e2]; exact ha.symm
        · rw [show e = b by tauto]; exact hb.symm
      · exact (num1 _ e).trans (hz1 e).symm
  · obtain ⟨c, s, a, b, σ⟩ := z
    refine congrArg (fun l => signValue (sortingSign l) * wedgeValue [V.coeffAt s x] v) ?_
    refine congrArg₂ List.cons rfl (List.map_congr_left fun e _ => Prod.ext rfl ?_)
    show _ = loopKey g i w (num ⟨c, s, a, b, σ⟩ (firstField G s t e))
    rw [num0]
    split_ifs with e1 e2
    · exact (loopKey_place _).symm
    · exact loopKey_fst.symm
    · exact loopKey_snd.symm

open Classical in
/-- The distributions with the second pair at the first vertex: a loop. -/
theorem pairSum_loop_eq_zero (hV : V.IsUnimodular) (w : Fin r → ι ⊕ ι) (x : P.M) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) {p : Fin 4 → Fin (0 + 2)}
    (h2 : p 2 = 0) (h3 : p 3 = 0) :
    pairSum V G w x (fun a b => wedgeValue [a, b] v) (fun {_} π => HasPattern p π) = 0 := by
  rw [pairSum, ← (finTwoArrowEquiv V.Monomial).symm.sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_eq_zero fun t _ => ?_
  show (∑ s : V.Monomial, ∑ π : PairSlot V G ![s, t] ≃ Fin (4 + r),
    if IsPairNumbering w π ∧ HasPattern p π then
      signValue (pairNumberingSign π) * wedgeValue [V.coeffAt s x, V.coeffAt t x] v else 0) = 0
  rw [Finset.sum_sigma']
  let key : (Σ s : V.Monomial, PairSlot V G ![s, t] ≃ Fin (4 + r)) →
      (Fin (V.arity t) → Fin (4 + r)) × (ι ⊕ ι) := fun z =>
    (fun b => z.2 (secondField G z.1 t b), (z.2.symm (Fin.castAdd r 0)).field)
  refine (Finset.sum_fiberwise _ key _).symm.trans (Finset.sum_eq_zero fun y _ => ?_)
  by_cases hex : ∃ z, key z = y ∧ IsPairNumbering w z.2 ∧ HasPattern p z.2
  swap
  · refine Finset.sum_eq_zero fun z hz => if_neg fun h => hex ⟨z, ?_, h⟩
    exact (Finset.mem_filter.1 hz).2
  obtain ⟨z₀, rfl, hn₀, hp₀⟩ := hex
  obtain ⟨i, c₀, hfld₀⟩ := isPairNumbering_iff.1 hn₀
  set g := (key z₀).1 with hgdef
  have hz₀ : IsLoopNumbering G g i w z₀ := ⟨fun _ => rfl, c₀, hfld₀⟩
  have hnot : ∀ k, p k = 0 → Fin.castAdd r k ∉ Set.range g := fun k hk ⟨b, hb⟩ => by
    have hb' : z₀.2 (secondField G z₀.1 t b) = Fin.castAdd r k := hb
    have hsym : z₀.2.symm (Fin.castAdd r k) = secondField G z₀.1 t b :=
      (Equiv.symm_apply_eq _).2 hb'.symm
    have h := hp₀ k
    rw [hsym, hk] at h
    exact Fin.zero_ne_one h.symm
  have hg : Function.Injective g := fun b b' h => secondField_injective (z₀.2.injective h)
  have hiff : ∀ z, key z = key z₀ → (IsPairNumbering w z.2 ∧ HasPattern p z.2 ↔
      IsLoopNumbering G g i w z) := by
    intro z hz
    have hz1 : ∀ b, z.2 (secondField G z.1 t b) = g b := congrFun (congrArg Prod.fst hz)
    constructor
    · rintro ⟨hn, -⟩
      obtain ⟨i', c, hfld⟩ := isPairNumbering_iff.1 hn
      have h0 : (z.2.symm (Fin.castAdd r 0)).field = (z₀.2.symm (Fin.castAdd r 0)).field :=
        congrArg Prod.snd hz
      rw [hfld, hfld₀, Equiv.apply_symm_apply, Equiv.apply_symm_apply, pairWord, pairWord,
        Fin.append_left, Fin.append_left] at h0
      obtain rfl : i' = i := Sum.inl.inj h0
      exact ⟨hz1, c, hfld⟩
    · intro hl
      refine ⟨isPairNumbering_iff.2 ⟨i, hl.2⟩, fun k => ?_⟩
      rw [← hp₀ k]
      by_cases hk : Fin.castAdd r k ∈ Set.range g
      · obtain ⟨b, hb⟩ := hk
        rw [show z.2.symm (Fin.castAdd r k) = secondField G z.1 t b from
            (Equiv.symm_apply_eq _).2 (hb.symm.trans (hz1 b).symm),
          show z₀.2.symm (Fin.castAdd r k) = secondField G z₀.1 t b from
            (Equiv.symm_apply_eq _).2 hb.symm]
        rfl
      · obtain ⟨a, ha⟩ := exists_firstField hz1 hk
        obtain ⟨a₀, ha₀⟩ := exists_firstField (z := z₀) hz₀.1 hk
        rw [show z.2.symm (Fin.castAdd r k) = firstField G z.1 t a from
            (Equiv.symm_apply_eq _).2 ha.symm,
          show z₀.2.symm (Fin.castAdd r k) = firstField G z₀.1 t a₀ from
            (Equiv.symm_apply_eq _).2 ha₀.symm]
        rfl
  have hkey : ∀ z, IsLoopNumbering G g i w z → key z = key z₀ := fun z hz => by
    obtain ⟨c, hc⟩ := hz.2
    refine Prod.ext (funext hz.1) ?_
    show (z.2.symm _).field = (z₀.2.symm _).field
    rw [hc, hfld₀, Equiv.apply_symm_apply, Equiv.apply_symm_apply, pairWord, pairWord,
      Fin.append_left, Fin.append_left]
    rfl
  have hfield : ∀ b, V.field t b = pairWord i i w (g b) := fun b =>
    (hfld₀ (secondField G z₀.1 t b)).trans (pairWord_congr
      (fun h => hnot 2 h2 ⟨b, h⟩) fun h => hnot 3 h3 ⟨b, h⟩)
  have hzero := sum_wedgeValue_append_eq_zero (Finset.univ.filter (IsLoopNumbering G g i w))
    (fun z => signValue (loopSign G g i w z)) (fun z => [V.coeffAt z.1 x])
    (fun d v' => sum_loopSign_eq_zero hV hg (hnot 2 h2) (hnot 3 h3) hfield x v')
    [V.coeffAt t x] v
  rw [← Finset.sum_filter, Finset.filter_filter]
  refine Eq.trans (Finset.sum_congr (s₂ := Finset.univ.filter (IsLoopNumbering G g i w))
    ?_ fun z hz => ?_) ((Finset.mul_sum _ _
      (signValue (pairNumberingSign z₀.2 * loopSign G g i w z₀))).symm.trans
        (mul_eq_zero_of_right _ hzero))
  · ext z
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, true_and, and_true]
    exact ⟨fun h => (hiff z h.1).1 h.2, fun h => ⟨hkey z h, (hiff z (hkey z h)).2 h⟩⟩
  · have hzl := (Finset.mem_filter.1 hz).2
    rw [← pairNumberingSign_mul_loopSign hzl hz₀, signValue_mul, mul_assoc,
      ← mul_assoc (signValue (loopSign G g i w z)), signValue_mul_self, one_mul]
    rfl

end QuantisationTheory.BVBFV
