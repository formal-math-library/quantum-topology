/-
Crushing computed on lists of numbers.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.Basic
import Canon.Lemmas.NormalSurfaces.Decide.Decoder

/-!
# Crushing on lists

A chain of faces is followed in the list of a gluing by a bounded iteration, which gives the list
of the crushed gluing from the list of the gluing and the list of the coordinates.

## Main definitions and results

* `NormalSurfaces.crushList`: the computed list, with `NormalSurfaces.primrec_crushList` and
  `NormalSurfaces.crushList_eq`.

This file contains lemmas and auxiliary definitions only.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces

/-- One more than the type of the squares in a tetrahedron, zero if it has none. -/
def squareAt (x : List ℕ) (t : ℕ) : ℕ :=
  bif !(coordAt x t 4 == 0) then 1
  else bif !(coordAt x t 5 == 0) then 2 else bif !(coordAt x t 6 == 0) then 3 else 0

/-- The tetrahedra without a square, increasingly. -/
def survivorList (c x : List ℕ) : List ℕ :=
  (List.range c.headI).filter fun t => decide (squareAt x t = 0)

/-- The face paired with the face `a` by squares with the number `k`, on numbers. -/
def mateNat (k a : ℕ) : ℕ :=
  [0, 1, 2, 3, 1, 0, 3, 2, 2, 3, 0, 1, 3, 2, 1, 0].getD (4 * k + a) 0

/-- The exchange of two numbers. -/
def swapNat (a b u : ℕ) : ℕ := bif u == a then b else bif u == b then a else u

/-- A position on a chain: the tetrahedron, the face and the images of the four corners of the
face where the chain began. -/
abbrev ChainPosition : Type := ℕ × ℕ × List ℕ

/-- One step along a chain, none out of a tetrahedron without a square. -/
def walkStep (c x : List ℕ) (p : ChainPosition) : ChainPosition :=
  bif squareAt x p.1 == 0 then p
  else (partnerAt c p.1 (mateNat (squareAt x p.1) p.2.1),
    partnerFaceAt c p.1 (mateNat (squareAt x p.1) p.2.1),
    p.2.2.map fun u => imageAt c p.1 (mateNat (squareAt x p.1) p.2.1)
      (swapNat p.2.1 (mateNat (squareAt x p.1) p.2.1) u))

/-- The position at the end of the chain from a face. -/
def walkEnd (c x : List ℕ) (t a : ℕ) : ChainPosition :=
  (walkStep c x)^[4 * c.headI + 1]
    (partnerAt c t a, partnerFaceAt c t a, (List.range 4).map (imageAt c t a))

/-- The seven numbers of a face of the crushed gluing. -/
def crushEntry (c x : List ℕ) (t a : ℕ) : List ℕ :=
  1 :: (survivorList c x).idxOf (walkEnd c x t a).1 :: (walkEnd c x t a).2.1 ::
    (walkEnd c x t a).2.2

/-- The list of the crushed gluing. -/
def crushList (c x : List ℕ) : List ℕ :=
  (survivorList c x).length :: (survivorList c x).flatMap fun t =>
    (List.range 4).flatMap fun a => crushEntry c x t a

/-! ### Computability -/

section Primrec

variable {α : Type*} [Primcodable α]

/-- Reading the square type of a tetrahedron is primitive recursive. -/
theorem primrec_squareAt {x : α → List ℕ} {t : α → ℕ} (hx : Primrec x) (ht : Primrec t) :
    Primrec fun q => squareAt (x q) (t q) := by
  have h : ∀ k, Primrec fun q => !(coordAt (x q) (t q) k == 0) := fun k =>
    Primrec.not.comp (Primrec.beq.comp (primrec_coordAt hx ht (Primrec.const k)) (Primrec.const 0))
  exact Primrec.cond (h 4) (Primrec.const 1)
    (Primrec.cond (h 5) (Primrec.const 2) (Primrec.cond (h 6) (Primrec.const 3) (Primrec.const 0)))

/-- The list of the survivors is primitive recursive. -/
theorem primrec_survivorList : Primrec₂ survivorList := by
  suffices Primrec fun q : List ℕ × List ℕ => survivorList q.1 q.2 from this
  have hp : Primrec fun q : (List ℕ × List ℕ) × ℕ =>
      bif squareAt q.1.2 q.2 == 0 then some q.2 else none :=
    Primrec.cond (Primrec.beq.comp
      (primrec_squareAt (Primrec.snd.comp Primrec.fst) Primrec.snd) (Primrec.const 0))
      (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
  refine (Primrec.listFilterMap (Primrec.list_range.comp (Primrec.list_headI.comp Primrec.fst))
    hp.to₂).of_eq fun q => ?_
  rw [survivorList, ← List.filterMap_eq_filter]
  exact List.filterMap_congr fun v _ => by simp [Option.guard, Bool.cond_eq_ite]

/-- The mate across a square type is primitive recursive on numbers. -/
theorem primrec_mateNat : Primrec₂ mateNat :=
  ((Primrec.list_getD 0).comp (Primrec.const [0, 1, 2, 3, 1, 0, 3, 2, 2, 3, 0, 1, 3, 2, 1, 0])
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.fst) Primrec.snd)).to₂

/-- A step along the chains is primitive recursive on lists. -/
theorem primrec_walkStep :
    Primrec fun q : (List ℕ × List ℕ) × ChainPosition => walkStep q.1.1 q.1.2 q.2 := by
  have hc : Primrec fun q : (List ℕ × List ℕ) × ChainPosition => q.1.1 :=
    Primrec.fst.comp Primrec.fst
  have ht : Primrec fun q : (List ℕ × List ℕ) × ChainPosition => q.2.1 :=
    Primrec.fst.comp Primrec.snd
  have ha : Primrec fun q : (List ℕ × List ℕ) × ChainPosition => q.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hk := primrec_squareAt (Primrec.snd.comp Primrec.fst) ht
  have hm := primrec_mateNat.comp hk ha
  have hswap : Primrec fun q : ((List ℕ × List ℕ) × ChainPosition) × ℕ =>
      swapNat q.1.2.2.1 (mateNat (squareAt q.1.1.2 q.1.2.1) q.1.2.2.1) q.2 :=
    Primrec.cond (Primrec.beq.comp Primrec.snd (ha.comp Primrec.fst)) (hm.comp Primrec.fst)
      (Primrec.cond (Primrec.beq.comp Primrec.snd (hm.comp Primrec.fst)) (ha.comp Primrec.fst)
        Primrec.snd)
  exact Primrec.cond (Primrec.beq.comp hk (Primrec.const 0)) Primrec.snd
    ((primrec_gluingEntry hc ht hm (Primrec.const 1)).pair
      ((primrec_gluingEntry hc ht hm (Primrec.const 2)).pair
        (Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
          (primrec_gluingEntry (hc.comp Primrec.fst) (ht.comp Primrec.fst) (hm.comp Primrec.fst)
            (Primrec.nat_add.comp (Primrec.const 3) hswap)).to₂)))

/-- Crushing on lists is primitive recursive. -/
theorem primrec_crushList : Primrec₂ crushList := by
  have hc : Primrec fun q : ((List ℕ × List ℕ) × ℕ) × ℕ => q.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hcx : Primrec fun q : ((List ℕ × List ℕ) × ℕ) × ℕ => q.1.1 := Primrec.fst.comp Primrec.fst
  have ht : Primrec fun q : ((List ℕ × List ℕ) × ℕ) × ℕ => q.1.2 := Primrec.snd.comp Primrec.fst
  have hend : Primrec fun q : ((List ℕ × List ℕ) × ℕ) × ℕ =>
      walkEnd q.1.1.1 q.1.1.2 q.1.2 q.2 :=
    Primrec.nat_iterate
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 4) (Primrec.list_headI.comp hc)))
      ((primrec_gluingEntry hc ht Primrec.snd (Primrec.const 1)).pair
        ((primrec_gluingEntry hc ht Primrec.snd (Primrec.const 2)).pair
          (Primrec.list_map (Primrec.const (List.range 4))
            (primrec_gluingEntry (hc.comp Primrec.fst) (ht.comp Primrec.fst)
              (Primrec.snd.comp Primrec.fst)
              (Primrec.nat_add.comp (Primrec.const 3) Primrec.snd)).to₂)))
      (primrec_walkStep.comp ((hcx.comp Primrec.fst).pair Primrec.snd)).to₂
  have hs := primrec_survivorList.comp (Primrec.fst (α := List ℕ) (β := List ℕ)) Primrec.snd
  have hentry : Primrec fun q : ((List ℕ × List ℕ) × ℕ) × ℕ =>
      crushEntry q.1.1.1 q.1.1.2 q.1.2 q.2 :=
    Primrec.list_cons.comp (Primrec.const 1) (Primrec.list_cons.comp
      (Primrec.list_idxOf.comp (Primrec.fst.comp hend) (hs.comp hcx))
      (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp hend))
        (Primrec.snd.comp (Primrec.snd.comp hend))))
  exact (Primrec.list_cons.comp (Primrec.list_length.comp hs)
    (Primrec.list_flatMap hs
      (Primrec.list_flatMap (Primrec.const (List.range 4)) hentry.to₂).to₂)).to₂

end Primrec

/-! ### Correctness -/

variable {n : ℕ} (g : TetrahedralGluing (Fin n)) (x : Fin n × Fin 10 → ℕ)

/-- The number of the type of the squares is read correctly. -/
theorem squareAt_coordinateList (t : Fin n) :
    squareAt (coordinateList x) t = (squareTypes x t).elim 0 fun k => k.val + 1 := by
  have h4 : coordAt (coordinateList x) t 4 = x (t, 4) := coordAt_coordinateList x t 4
  have h5 : coordAt (coordinateList x) t 5 = x (t, 5) := coordAt_coordinateList x t 5
  have h6 : coordAt (coordinateList x) t 6 = x (t, 6) := coordAt_coordinateList x t 6
  simp only [squareAt, squareTypes, show List.finRange 3 = [(0 : Fin 3), 1, 2] from rfl, h4, h5,
    h6, List.find?_cons, List.find?_nil,
    show (⟨((0 : Fin 3) : ℕ) + 4, by omega⟩ : Fin 10) = 4 from rfl,
    show (⟨((1 : Fin 3) : ℕ) + 4, by omega⟩ : Fin 10) = 5 from rfl,
    show (⟨((2 : Fin 3) : ℕ) + 4, by omega⟩ : Fin 10) = 6 from rfl]
  by_cases e4 : x (t, 4) = 0 <;> by_cases e5 : x (t, 5) = 0 <;> by_cases e6 : x (t, 6) = 0 <;>
    simp [e4, e5, e6, Bool.cond_eq_ite]

/-- On numbers the mate is the mate across the square type. -/
theorem mateNat_eq : ∀ (k : Fin 3) (a : Fin 4),
    mateNat (k.val + 1) a = (squareMate k a).val := by decide

/-- On numbers the swap is the transposition. -/
theorem swapNat_eq : ∀ a b u : Fin 4, swapNat a b u = (Equiv.swap a b u).val := by decide

/-- The position that stands for a face with the composed relabelling up to it. -/
def positionOf (f : Fin n × Fin 4) (σ : Equiv.Perm (Fin 4)) : ChainPosition :=
  (f.1.val, f.2.val, List.ofFn fun b => (σ b).val)

/-- A step on lists is a step of the chain. -/
theorem walkStep_positionOf (f : Fin n × Fin 4) (σ : Equiv.Perm (Fin 4)) :
    walkStep g.numberList (coordinateList x) (positionOf f σ) =
      if squareTypes x f.1 = none then positionOf f σ
      else positionOf (chainStep g (squareTypes x) f) (stepMap g (squareTypes x) f * σ) := by
  unfold walkStep positionOf
  simp only [squareAt_coordinateList]
  rcases h : squareTypes x f.1 with _ | k
  · simp
  · rw [if_neg (by simp)]
    simp only [Option.elim_some, beq_eq_false_iff_ne.2 (Nat.succ_ne_zero k.val), cond_false,
      mateNat_eq, g.partnerAt_numberList, g.partnerFaceAt_numberList, List.map_ofFn]
    refine Prod.ext (by simp [chainStep, chainTurn, h])
        (Prod.ext (by simp [chainStep, chainTurn, h]) ?_)
    show List.ofFn _ = List.ofFn _
    refine congrArg List.ofFn (funext fun b => ?_)
    simp [stepMap, turnMap, chainTurn, h, swapNat_eq, g.imageAt_numberList]

/-- Before the chain reaches a surviving tetrahedron each step on lists follows it, afterwards
nothing moves. -/
theorem iterate_walkStep (f : Fin n × Fin 4) (σ : Equiv.Perm (Fin 4)) (L : ℕ)
    (hlt : ∀ j < L, squareTypes x ((chainStep g (squareTypes x))^[j] f).1 ≠ none)
    (hend : squareTypes x ((chainStep g (squareTypes x))^[L] f).1 = none) :
    ∀ m, L ≤ m → (walkStep g.numberList (coordinateList x))^[m] (positionOf f σ) =
      positionOf ((chainStep g (squareTypes x))^[L] f) (iterMap g (squareTypes x) L f * σ) := by
  have h : ∀ j, j ≤ L → (walkStep g.numberList (coordinateList x))^[j] (positionOf f σ) =
      positionOf ((chainStep g (squareTypes x))^[j] f) (iterMap g (squareTypes x) j f * σ) := by
    intro j hj
    induction j with
    | zero => simp [iterMap]
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih (by omega), walkStep_positionOf,
        if_neg (hlt j (by omega)), Function.iterate_succ_apply', iterMap_add g _ j 1 f,
        mul_assoc]
      simp [iterMap]
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact h L le_rfl
  | succ m _ ih => rw [Function.iterate_succ_apply', ih, walkStep_positionOf, if_pos hend]

/-- A chain is shorter than the number of faces. -/
theorem chainLength_le (f : Survivor (squareTypes x) × Fin 4) :
    chainLength g f ≤ 4 * n := by
  set s := chainStep g (squareTypes x)
  set p := g.partner (f.1.1, f.2)
  by_contra hlt
  obtain ⟨i, j, hne, hij⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (4 * n + 1) => s^[i.val] p) (by simp; omega)
  wlog hlt' : i.val < j.val generalizing i j
  · exact this j i hne.symm hij.symm (lt_of_le_of_ne (not_lt.1 hlt') fun e => hne (Fin.ext e.symm))
  have hjL : j.val < chainLength g f := by omega
  refine Nat.find_min (exists_chainEnd g f) (m := chainLength g f - (j.val - i.val))
    (show chainLength g f - (j.val - i.val) < chainLength g f by omega) ?_
  have hend : squareTypes x (s^[chainLength g f] p).1 = none :=
    Nat.find_spec (exists_chainEnd g f)
  have he : s^[chainLength g f - (j.val - i.val)] p = s^[chainLength g f] p := by
    rw [show chainLength g f - (j.val - i.val) = (chainLength g f - j.val) + i.val by omega,
      Function.iterate_add_apply, show s^[i.val] p = s^[j.val] p from hij,
      ← Function.iterate_add_apply, show chainLength g f - j.val + j.val = chainLength g f by omega]
  rw [he]
  exact hend

/-- The end of the walk is the end of the chain. -/
theorem walkEnd_eq (f : Survivor (squareTypes x) × Fin 4) :
    walkEnd g.numberList (coordinateList x) f.1.1 f.2 =
      positionOf ((crushPartner g f).1.1, (crushPartner g f).2) (crushMap g f) := by
  have hstart : (partnerAt g.numberList f.1.1 f.2, partnerFaceAt g.numberList f.1.1 f.2,
      (List.range 4).map (imageAt g.numberList f.1.1 f.2)) =
      positionOf (g.partner (f.1.1, f.2)) (g.vertexMap (f.1.1, f.2)) := by
    simp only [positionOf, g.partnerAt_numberList, g.partnerFaceAt_numberList, Prod.mk.injEq,
      true_and]
    simp [List.range, List.range.loop, List.ofFn_succ, ← g.imageAt_numberList]
  have hL := chainLength_le g x f
  rw [walkEnd, hstart, iterate_walkStep g x _ _ (chainLength g f)
    (fun j hj => Nat.find_min (exists_chainEnd g f) hj) (Nat.find_spec (exists_chainEnd g f))
    _ (by rw [g.headI_numberList]; omega)]
  rfl

/-- The surviving tetrahedra on lists are those of the crushed gluing. -/
theorem survivorList_eq :
    survivorList g.numberList (coordinateList x) =
      List.ofFn fun i : Fin (survivors x).card => ((survivorEquiv x).symm i).1.val := by
  have hsort : List.Pairwise (· < ·) (survivorList g.numberList (coordinateList x)) :=
    List.pairwise_lt_range.filter _
  refine (List.perm_ext_iff_of_nodup hsort.nodup ?_).2 (fun v => ?_) |>.eq_of_pairwise
    (fun a b _ _ h₁ h₂ => absurd h₂ (not_lt.2 h₁.le)) hsort ?_
  · exact List.nodup_ofFn.2 fun i j e =>
      (survivorEquiv x).symm.injective (Subtype.ext (Fin.ext e))
  · simp only [survivorList, List.mem_filter, List.mem_range, g.headI_numberList,
      decide_eq_true_eq, List.mem_ofFn]
    constructor
    · rintro ⟨hv, h⟩
      have h' : squareTypes x ⟨v, hv⟩ = none := by
        rw [show squareAt (coordinateList x) v = _ from squareAt_coordinateList x ⟨v, hv⟩] at h
        rcases hk : squareTypes x ⟨v, hv⟩ with _ | k
        · rfl
        · simp [hk] at h
      exact ⟨survivorEquiv x ⟨⟨v, hv⟩, h'⟩, by simp⟩
    · rintro ⟨i, rfl⟩
      exact ⟨Fin.is_lt _, by rw [squareAt_coordinateList, ((survivorEquiv x).symm i).2]; rfl⟩
  · rw [List.pairwise_ofFn]
    intro i j hij
    simp only [survivorEquiv, Equiv.symm_trans_apply, Equiv.symm_symm]
    exact ((survivors x).orderIsoOfFin rfl).strictMono hij

/-- **Crushing on lists gives the list of the crushed gluing.** -/
theorem crushList_eq :
    crushList g.numberList (coordinateList x) = (crushed g x).numberList := by
  have hs := survivorList_eq g x
  have hidx : ∀ i : Fin (survivors x).card,
      (survivorList g.numberList (coordinateList x)).idxOf ((survivorEquiv x).symm i).1.val =
        i.val := fun i => by
    have hnd : (survivorList g.numberList (coordinateList x)).Nodup :=
      (List.nodup_range.filter _)
    have hi : i.val < (survivorList g.numberList (coordinateList x)).length := by simp [hs]
    refine Eq.trans ?_ (hnd.idxOf_getElem i.val hi)
    congr 1
    simp [hs]
  rw [crushList, hs]
  conv_rhs => rw [TetrahedralGluing.numberList]
  simp only [List.length_ofFn, List.cons.injEq, true_and]
  rw [List.ofFn_eq_map, List.flatMap_map]
  refine List.flatMap_congr fun i _ => ?_
  rw [show List.range 4 = (List.finRange 4).map Fin.val from rfl, List.flatMap_map]
  refine List.flatMap_congr fun a _ => ?_
  rw [crushEntry, walkEnd_eq g x ((survivorEquiv x).symm i, a)]
  simp only [positionOf, PartialGluing.faceEntry, TetrahedralGluing.toPartialGluing, crushed,
    TetrahedralGluing.reindex, crush]
  congr 2
  rw [← hidx ((survivorEquiv x) (crushPartner g ((survivorEquiv x).symm i, a)).1), hs]
  simp

end NormalSurfaces
