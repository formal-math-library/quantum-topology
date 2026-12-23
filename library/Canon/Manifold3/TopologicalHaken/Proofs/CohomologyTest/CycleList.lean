/-
An integral cocycle with a cycle on which it does not vanish, from lists.
-/
import Canon.Lemmas.NormalSurfaces.Decide.CocycleSearch

/-!
# Cycles on which an integral cocycle does not vanish

A walk of corners moves inside a tetrahedron, where it gathers the difference of the values of a
cocycle, or jumps across a face, where it gathers nothing.  An integral cocycle is exact exactly
when it gathers nothing on the closed walks, and then the sum is divisible by `p` as soon as all
cocycles modulo `p` are exact.

## Main definitions and results

* `NormalSurfaces.Haken.hasCycleList`, with `NormalSurfaces.Haken.primrec_hasCycleList`.
* `NormalSurfaces.Haken.exists_hasCycleList`, `NormalSurfaces.Haken.exists_bound_of_hasCycleList`.

This file contains lemmas and auxiliary definitions only.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken

/-- One move of a walk on the corners, with the sums of the values at the ends of its edges: below
four to that corner of the tetrahedron, and otherwise across a face. -/
def walkStep (c s : List ℕ) (x : (ℕ × ℕ) × ℕ × ℕ) (o : ℕ) : (ℕ × ℕ) × ℕ × ℕ :=
  bif decide (o < 4) then
    ((x.1.1, o), x.2.1 + cornerValue s x.1.1 o, x.2.2 + cornerValue s x.1.1 x.1.2)
  else bif x.1.2 == (o - 4) % 4 then x
  else ((partnerAt c x.1.1 ((o - 4) % 4), imageAt c x.1.1 ((o - 4) % 4) x.1.2), x.2)

/-- The end and the sums of a walk. -/
def walkEnd (c s : List ℕ) (x : (ℕ × ℕ) × ℕ × ℕ) (l : List ℕ) : (ℕ × ℕ) × ℕ × ℕ :=
  l.foldl (walkStep c s) x

/-- The values are an integral cocycle and the closed walk has sum not zero. -/
def hasCycleList (c : List ℕ) (q : List ℕ × (ℕ × ℕ) × List ℕ) : Bool :=
  decide (q.2.1.1 < c.headI) && (decide (q.2.1.2 < 4) && (isCocycleList c 0 q.1 &&
    (decide ((walkEnd c q.1 (q.2.1, 0, 0) q.2.2).1 = q.2.1) &&
      !((walkEnd c q.1 (q.2.1, 0, 0) q.2.2).2.1 == (walkEnd c q.1 (q.2.1, 0, 0) q.2.2).2.2))))

/-- The test is primitive recursive. -/
theorem primrec_hasCycleList : Primrec₂ hasCycleList := by
  let Q := List ℕ × List ℕ × (ℕ × ℕ) × List ℕ
  have hq : Primrec fun q : Q => q.2 := Primrec.snd
  have hs : Primrec fun q : Q => q.2.1 := Primrec.fst.comp hq
  have hst : Primrec fun q : Q => q.2.2.1 := Primrec.fst.comp (Primrec.snd.comp hq)
  have hw : Primrec fun q : Q => walkEnd q.1 q.2.1 (q.2.2.1, 0, 0) q.2.2.2 := by
    have hstep : Primrec₂ fun (q : Q) (r : ((ℕ × ℕ) × ℕ × ℕ) × ℕ) =>
        walkStep q.1 q.2.1 r.1 r.2 := by
      let R := Q × ((ℕ × ℕ) × ℕ × ℕ) × ℕ
      have hc : Primrec fun r : R => r.1.1 := Primrec.fst.comp Primrec.fst
      have hv : Primrec fun r : R => r.1.2.1 := hs.comp Primrec.fst
      have ho : Primrec fun r : R => r.2.2 := Primrec.snd.comp Primrec.snd
      have ht : Primrec fun r : R => r.2.1.1.1 :=
        Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
      have hi : Primrec fun r : R => r.2.1.1.2 :=
        Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
      have hx : Primrec fun r : R => r.2.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
      have hf : Primrec fun r : R => (r.2.2 - 4) % 4 :=
        Primrec.nat_mod.comp (Primrec.nat_sub.comp ho (Primrec.const 4)) (Primrec.const 4)
      exact (Primrec.cond (Primrec.nat_lt.comp ho (Primrec.const 4)).decide
        ((ht.pair ho).pair ((Primrec.nat_add.comp (Primrec.fst.comp hx)
          (primrec_cornerValue hv ht ho)).pair
            (Primrec.nat_add.comp (Primrec.snd.comp hx) (primrec_cornerValue hv ht hi))))
        (Primrec.cond (Primrec.beq.comp hi hf) (Primrec.fst.comp Primrec.snd)
          (((primrec_gluingEntry hc ht hf (Primrec.const 1)).pair
            (primrec_gluingEntry hc ht hf (Primrec.nat_add.comp (Primrec.const 3) hi))).pair
          hx))).to₂
    exact Primrec.list_foldl (Primrec.snd.comp (Primrec.snd.comp hq))
      (hst.pair (Primrec.const (0, 0))) hstep
  exact Primrec.and.comp
    (Primrec.nat_lt.comp (Primrec.fst.comp hst) (Primrec.list_headI.comp Primrec.fst)).decide
    (Primrec.and.comp (Primrec.nat_lt.comp (Primrec.snd.comp hst) (Primrec.const 4)).decide
      (Primrec.and.comp (primrec_isCocycleList Primrec.fst (Primrec.const 0) hs)
        (Primrec.and.comp (Primrec.eq.comp (Primrec.fst.comp hw) hst).decide
          (Primrec.not.comp (Primrec.beq.comp (Primrec.fst.comp (Primrec.snd.comp hw))
            (Primrec.snd.comp (Primrec.snd.comp hw)))))))

variable {n : ℕ} {g : TetrahedralGluing (Fin n)}

/-- A primitive of the values turns the sum of a walk into the difference at its ends. -/
theorem exists_walkEnd_eq {p : ℕ} {s : List ℕ} {u : Fin n → Fin 4 → ZMod p}
    (hu : ∀ f i, i ≠ f.2 → u (g.partner f).1 (g.vertexMap f i) = u f.1 i)
    (hsu : ∀ (t : Fin n) (i j : Fin 4),
      (cornerValue s t j : ZMod p) - cornerValue s t i = u t j - u t i) :
    ∀ (l : List ℕ) (t : Fin n) (i : Fin 4) (a b : ℕ), ∃ (t' : Fin n) (i' : Fin 4) (a' b' : ℕ),
      walkEnd g.numberList s (((t : ℕ), (i : ℕ)), a, b) l = (((t' : ℕ), (i' : ℕ)), a', b') ∧
        (a' : ZMod p) - b' - u t' i' = (a : ZMod p) - b - u t i := by
  intro l
  induction l with
  | nil => exact fun t i a b => ⟨t, i, a, b, rfl, rfl⟩
  | cons o l ih =>
    intro t i a b
    rw [walkEnd, List.foldl_cons]
    by_cases ho : o < 4
    · obtain ⟨t', i', a', b', hw, he⟩ :=
        ih t ⟨o, ho⟩ (a + cornerValue s t o) (b + cornerValue s t i)
      refine ⟨t', i', a', b', by simpa [walkStep, ho, walkEnd] using hw, he.trans ?_⟩
      have h := hsu t i ⟨o, ho⟩
      push_cast
      rw [← sub_eq_zero] at h ⊢
      rw [← h]
      abel
    by_cases hi : (i : ℕ) = (o - 4) % 4
    · obtain ⟨t', i', a', b', hw, he⟩ := ih t i a b
      exact ⟨t', i', a', b', by simpa [walkStep, ho, hi, walkEnd] using hw, he⟩
    · let f : Fin 4 := ⟨(o - 4) % 4, Nat.mod_lt _ (by norm_num)⟩
      obtain ⟨t', i', a', b', hw, he⟩ := ih (g.partner (t, f)).1 (g.vertexMap (t, f) i) a b
      rw [hu (t, f) i fun e => hi (congrArg Fin.val e)] at he
      refine ⟨t', i', a', b', ?_, he⟩
      rw [← g.partnerAt_numberList, ← g.imageAt_numberList] at hw
      simpa [walkStep, ho, beq_eq_false_iff_ne.2 hi, walkEnd, f] using hw

/-- **A cycle with sum not zero bounds the moduli with all cocycles exact.** -/
theorem exists_bound_of_hasCycleList {q : List ℕ × (ℕ × ℕ) × List ℕ}
    (hq : hasCycleList g.numberList q = true) :
    ∃ N, ∀ p, N < p → ¬ ∀ c : Fin n → Fin 4 → Fin 4 → ZMod p,
      IsEdgeCocycle g c → IsExactCocycle g c := by
  obtain ⟨s, ⟨t₀, i₀⟩, l⟩ := q
  simp only [hasCycleList, Bool.and_eq_true, decide_eq_true_iff, Bool.not_eq_true',
    beq_eq_false_iff_ne] at hq
  obtain ⟨ht, hi, hc, hend, hne⟩ := hq
  rw [headI_numberList] at ht
  obtain ⟨a, b, hab⟩ : ∃ a b, walkEnd g.numberList s ((t₀, i₀), 0, 0) l = ((t₀, i₀), a, b) :=
    ⟨_, _, Prod.ext hend rfl⟩
  rw [hab] at hne
  refine ⟨a + b, fun p hp h => hne ?_⟩
  have hz := (isCocycleList_iff 0 s).1 hc
  have hzp : IsEdgeCocycle g fun (t : Fin n) (i j : Fin 4) =>
      (cornerValue s t j : ZMod p) - cornerValue s t i := by
    refine ⟨fun t i j k => by abel, fun f i j hi hj => ?_⟩
    have h : (cornerValue s (g.partner f).1 (g.vertexMap f j) : ℤ) -
        cornerValue s (g.partner f).1 (g.vertexMap f i) =
          (cornerValue s f.1 j : ℤ) - cornerValue s f.1 i := hz.glued f i j hi hj
    simpa using congrArg (Int.cast : ℤ → ZMod p) h
  obtain ⟨u, hu, hsu⟩ := h _ hzp
  obtain ⟨t', i', a', b', hw, he⟩ := exists_walkEnd_eq hu hsu l ⟨t₀, ht⟩ ⟨i₀, hi⟩ 0 0
  rw [hab] at hw
  simp only [Prod.ext_iff] at hw
  obtain ⟨⟨h1, h2⟩, rfl, rfl⟩ := hw
  obtain rfl : ⟨t₀, ht⟩ = t' := Fin.ext h1
  obtain rfl : ⟨i₀, hi⟩ = i' := Fin.ext h2
  rw [Nat.cast_zero, sub_zero, sub_left_inj, sub_eq_zero, ZMod.natCast_eq_natCast_iff'] at he
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at he

/-- Some walk leads from a corner to another and gathers `d`. -/
def IsReached (g : TetrahedralGluing (Fin n)) (s : List ℕ) (x y : Fin n × Fin 4) (d : ℤ) : Prop :=
  ∃ l : List ℕ, ∀ a b : ℕ, ∃ a' b' : ℕ,
    walkEnd g.numberList s (((x.1 : ℕ), (x.2 : ℕ)), a, b) l = (((y.1 : ℕ), (y.2 : ℕ)), a', b') ∧
      (a' : ℤ) - b' = (a : ℤ) - b + d

/-- Walks compose. -/
theorem IsReached.trans {s : List ℕ} {x y z : Fin n × Fin 4} {d d' : ℤ}
    (h : IsReached g s x y d) (h' : IsReached g s y z d') : IsReached g s x z (d + d') := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨l', hl'⟩ := h'
  refine ⟨l ++ l', fun a b => ?_⟩
  obtain ⟨a', b', h1, h2⟩ := hl a b
  obtain ⟨a'', b'', h3, h4⟩ := hl' a' b'
  refine ⟨a'', b'', ?_, by rw [h4, h2, add_assoc]⟩
  rw [walkEnd, List.foldl_append]
  rw [walkEnd] at h1 h3
  rw [h1, h3]

/-- A move inside a tetrahedron. -/
theorem IsReached.edge (g : TetrahedralGluing (Fin n)) (s : List ℕ) (t : Fin n) (i j : Fin 4) :
    IsReached g s (t, i) (t, j) ((cornerValue s t j : ℤ) - cornerValue s t i) :=
  ⟨[(j : ℕ)], fun a b => ⟨a + cornerValue s t j, b + cornerValue s t i,
    by simp [walkEnd, walkStep], by push_cast; ring⟩⟩

/-- A jump across a face. -/
theorem IsReached.jump (g : TetrahedralGluing (Fin n)) (s : List ℕ) {f : Fin n × Fin 4} {i : Fin 4}
    (hi : i ≠ f.2) : IsReached g s (f.1, i) ((g.partner f).1, g.vertexMap f i) 0 := by
  refine ⟨[(f.2 : ℕ) + 4], fun a b => ⟨a, b, ?_, (add_zero _).symm⟩⟩
  simp only [walkEnd, List.foldl_cons, List.foldl_nil, walkStep,
    show ¬ (f.2 : ℕ) + 4 < 4 by omega, decide_false, cond_false, Nat.add_sub_cancel,
    Nat.mod_eq_of_lt f.2.isLt, beq_eq_false_iff_ne.2 fun e => hi (Fin.ext e),
    g.partnerAt_numberList, g.imageAt_numberList]

/-- The list of values of an integral cocycle, moved up in each tetrahedron. -/
def cocycleValues (w : Fin n → Fin 4 → Fin 4 → ℤ) : List ℕ :=
  (List.finRange n).flatMap fun t => List.ofFn fun i =>
    (w t 0 i + ∑ k, ((w t 0 k).natAbs : ℤ)).toNat

/-- The list has the differences of the cocycle. -/
theorem cornerValue_cocycleValues {w : Fin n → Fin 4 → Fin 4 → ℤ} (hw : IsEdgeCocycle g w)
    (t : Fin n) (i j : Fin 4) :
    (cornerValue (cocycleValues w) t j : ℤ) - cornerValue (cocycleValues w) t i = w t i j := by
  have hv : ∀ i : Fin 4, (cornerValue (cocycleValues w) t i : ℤ) =
      w t 0 i + ∑ k, ((w t 0 k).natAbs : ℤ) := fun i => by
    rw [cornerValue, cocycleValues,
      getD_flatMap_block _ 4 (fun a => by simp) _ t (by simp) i i.isLt,
      List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    have hle : ((w t 0 i).natAbs : ℤ) ≤ ∑ k, ((w t 0 k).natAbs : ℤ) :=
      Finset.single_le_sum (f := fun k => ((w t 0 k).natAbs : ℤ)) (fun k _ => Int.natCast_nonneg _)
        (Finset.mem_univ i)
    simp only [List.getElem_finRange, Fin.eta, Fin.cast_mk]
    rw [Int.toNat_of_nonneg]
    omega
  rw [hv, hv, ← hw.add t 0 i j]
  ring

/-- **An integral cocycle that is not exact has a cycle with sum not zero.** -/
theorem exists_hasCycleList {w : Fin n → Fin 4 → Fin 4 → ℤ} (hw : IsEdgeCocycle g w)
    (hne : ¬ IsExactCocycle g w) : ∃ q, hasCycleList g.numberList q = true := by
  classical
  set s := cocycleValues w
  have hval := cornerValue_cocycleValues hw
  have hz : isCocycleList g.numberList 0 s = true := (isCocycleList_iff 0 s).2 (by
    refine ⟨fun t i j k => by abel, fun f i j hi hj => ?_⟩
    exact (hval _ _ _).trans ((hw.glued f i j hi hj).trans (hval _ _ _).symm))
  by_contra! hno
  have hloop : ∀ x d, IsReached g s x x d → d = 0 := fun x d hx => by
    obtain ⟨l, hl⟩ := hx
    obtain ⟨a, b, h1, h2⟩ := hl 0 0
    by_contra hd
    refine hno (s, ((x.1 : ℕ), (x.2 : ℕ)), l) ?_
    simp only [hasCycleList, h1, hz, headI_numberList, x.1.isLt, x.2.isLt, decide_true,
      Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne]
    rintro rfl
    simp at h2
    exact hd h2.symm
  -- walks run back
  have hback : ∀ x y : Fin n × Fin 4, ∀ d, (y = (x.1, y.2) ∧ d = (cornerValue s x.1 y.2 : ℤ) -
      cornerValue s x.1 x.2 ∨ ∃ f : Fin n × Fin 4, x.1 = f.1 ∧ x.2 ≠ f.2 ∧
        y = ((g.partner f).1, g.vertexMap f x.2) ∧ d = 0) →
      IsReached g s x y d ∧ IsReached g s y x (-d) := by
    rintro ⟨t, i⟩ y d (⟨hy, rfl⟩ | ⟨f, rfl, hi, rfl, rfl⟩)
    · rw [hy, neg_sub]
      exact ⟨IsReached.edge g s t i y.2, IsReached.edge g s t y.2 i⟩
    · refine ⟨IsReached.jump g s hi, ?_⟩
      have h := IsReached.jump g s (f := g.partner f) (i := g.vertexMap f i)
        (by rw [← g.vertexMap_self f]; exact (g.vertexMap f).injective.ne hi)
      rw [g.partner_partner, g.vertexMap_partner, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h
      rwa [neg_zero]
  let R : Fin n × Fin 4 → Fin n × Fin 4 → Prop := fun x y =>
    ∃ d, IsReached g s x y d ∧ IsReached g s y x (-d)
  have hR : Equivalence R :=
    { refl := fun x => ⟨0, ⟨[], fun a b => ⟨a, b, rfl, (add_zero _).symm⟩⟩,
        ⟨[], fun a b => ⟨a, b, rfl, by simp⟩⟩⟩
      symm := fun ⟨d, h, h'⟩ => ⟨-d, h', by rwa [neg_neg]⟩
      trans := fun ⟨d, h, h'⟩ ⟨e, k, k'⟩ =>
        ⟨d + e, h.trans k, by rw [neg_add_rev]; exact k'.trans h'⟩ }
  let S : Setoid (Fin n × Fin 4) := ⟨R, hR⟩
  choose D hD hD' using fun x : Fin n × Fin 4 =>
    (Quotient.mk_out (s := S) x : R (Quotient.mk S x).out x)
  have hstep : ∀ x y d, IsReached g s x y d → IsReached g s y x (-d) → D y = D x + d := by
    intro x y d h h'
    have hxy : Quotient.mk S x = Quotient.mk S y := Quotient.sound ⟨d, h, h'⟩
    have hy := hD' y
    rw [← hxy] at hy
    have := hloop _ _ (((hD x).trans h).trans hy)
    linarith
  refine hne ⟨fun t i => D (t, i), fun f i hi => ?_, fun t i j => ?_⟩
  · obtain ⟨h, h'⟩ := hback (f.1, i) _ 0 (Or.inr ⟨f, rfl, hi, rfl, rfl⟩)
    simpa using hstep _ _ _ h h'
  · obtain ⟨h, h'⟩ := hback (t, i) (t, j) _ (Or.inl ⟨rfl, rfl⟩)
    show w t i j = D (t, j) - D (t, i)
    rw [hstep _ _ _ h h', add_sub_cancel_left]
    exact (hval t i j).symm

end NormalSurfaces.Haken
