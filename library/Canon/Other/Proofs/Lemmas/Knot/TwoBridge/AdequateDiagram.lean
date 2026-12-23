import Canon.Other.Proofs.Knot.Families.TwoBridge.NormalForm
import Canon.Other.Proofs.Lemmas.Knot.ClassesTransport
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.SlicedValue
import Canon.Other.Proofs.Lemmas.Knot.KnotDiagramOrientation
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.PlainIsotopicValues
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlicedPlanarity
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.AlternatingAdequate
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.PlatThreads
import Mathlib.Data.Sym.Sym2

/-!
# A two-bridge knot has an adequate diagram

The denominator closure of a rational tangle is the code of a sliced plat of four strands. The
moves of plats bring it to an empty or an alternating plat, whose code is again that of a closed
rational tangle and is adequate.

## Main results

* `Canon.SlicedTangle.exists_slotEquiv_platWord`
* `Canon.Knot.exists_isAdequate_of_isTwoBridgeOfType`
-/

noncomputable section

namespace Canon

open UnorientedVirtualTangleDiagram
open SlicedTangle (NoCoupon)

namespace SlicedTangle

open BraidGroup

/-- Four positions that two pairings join in pairs carry directions, opposite at each pair. -/
private theorem exists_platEnds_of_perm : ∀ (π : Equiv.Perm (Fin 4)) (h : Bool),
    ∃ d : Fin 4 → Bool, d (π.symm 3) = !d (π.symm 0) ∧ d (π.symm 2) = !d (π.symm 1) ∧
      (if h then d 3 = !d 0 ∧ d 2 = !d 1 else d 1 = !d 0 ∧ d 3 = !d 2) := by decide

/-- Some directions of the strands fit a plat. -/
theorem exists_braidEnds_platEnds (h : Bool) (w : BraidWord 4) :
    ∃ a b a' b', braidEnds (platEnds h a b) w = platEnds true a' b' := by
  set π := toPerm (ofWord w)
  obtain ⟨d, h₀, h₁, h₂⟩ := exists_platEnds_of_perm π h
  refine ⟨((), d 0), ((), d (if h then 1 else 2)), ((), d (π.symm 0)), ((), d (π.symm 1)),
    List.ext_getElem? fun k => ?_⟩
  by_cases hk : k < 4
  · have := getElem?_braidEnds (κ := Unit) (platEnds h ((), d 0) ((), d (if h then 1 else 2)))
      (length_platEnds _ _ _) w (π.symm ⟨k, hk⟩)
    rw [Equiv.apply_symm_apply] at this
    refine this.trans ?_
    have key : ∀ j : Fin 4, (platEnds h ((), d 0) ((), d (if h then 1 else 2)))[(j : ℕ)]? =
        some ((), d j) := fun j => by
      cases h <;> simp at h₂ <;> fin_cases j <;>
        simp [platEnds, TangleEnd.flip, h₂.1, h₂.2]
    rw [key]
    interval_cases k <;> simp [platEnds, TangleEnd.flip, h₀, h₁]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-- The pair of an edge at a slot, by numbers; other numbers of slots are alone. -/
private def edgePair (d : SlicedTangle Unit (NoCoupon Unit) [] []) (k : ℕ) (q : Fin 4) :
    Option (Sym2 (ℕ × Fin 4)) :=
  if hk : k < d.linkDiagram.numCrossings then
    some s((k, q), (((d.linkDiagram.edge (⟨k, hk⟩, q)).1 : ℕ), (d.linkDiagram.edge (⟨k, hk⟩, q)).2))
  else some s((k, q), (k, q))

private theorem edgePair_edge (d : SlicedTangle Unit (NoCoupon Unit) [] [])
    (x : Fin d.linkDiagram.numCrossings × Fin 4) :
    edgePair d (d.linkDiagram.edge x).1 (d.linkDiagram.edge x).2 = edgePair d x.1 x.2 := by
  simp only [edgePair, dif_pos (Fin.isLt _), Fin.eta, Prod.mk.eta, d.linkDiagram.edge_edge]
  exact congrArg some Sym2.eq_swap

/-- The code of a plat of the word of a rational tangle is that of the denominator closure, and
has no free circle when some crossing is on the left pair or the innermost arcs are side by
side. -/
theorem exists_slotEquiv_platWord {h : Bool} {w : BraidWord 4} {a b a' b' : TangleEnd Unit}
    (hp : braidEnds (platEnds h a b) w = platEnds true a' b') {l : List ℤ}
    (hl : rationalPlatWord true l = w.reverse) (hb : rationalPlatBase true l = h) :
    let d : SlicedTangle Unit (NoCoupon Unit) [] [] :=
      ⟨platWord h w a b a' b', isPath_platWord hp⟩
    (∃ (e : Fin (denominatorClosure (rationalTangle l)).numCrossings ≃
          Fin d.linkDiagram.numCrossings)
        (r : Fin (denominatorClosure (rationalTangle l)).numCrossings → Bool),
      ∀ x, (fun x : Fin (denominatorClosure (rationalTangle l)).numCrossings × Fin 4 =>
          (e x.1, x.2 + if r x.1 then 2 else 0)) ((denominatorClosure (rationalTangle l)).edge x) =
        d.linkDiagram.edge (e x.1, x.2 + if r x.1 then 2 else 0)) ∧
      (w ≠ [] → (h = false ∨ ∃ x ∈ w, x.1 = 0) → d.linkDiagram.numFreeCircles = 0) := by
  intro d
  obtain ⟨hn, r, f, hf₀, hf₁, hth, hfree⟩ := exists_isThreaded_platWord hp (edgePair d) none
    (edgePair_edge d)
  have hw : (rationalPlatWord true l).length = w.length := by rw [hl, List.length_reverse]
  refine ⟨?_, fun hne hor => ?_⟩
  · set T := denominatorClosure (rationalTangle l)
    have hT := apply_edge_denominatorClosure l f
      (fun k q => edgePair d k (q + if r k then 2 else 0))
      (hb ▸ hf₀) (by rw [hl]; exact hth) (by rw [hw]; exact hf₁)
    have hTn : T.numCrossings = d.linkDiagram.numCrossings := by
      refine ((respects_rationalTangleAux true l f
        (fun k q => edgePair d k (q + if r k then 2 else 0)) (by rw [hb]; exact hf₀)
        (by rw [hl]; exact hth)).2).trans ?_
      rw [hw]
      exact hn.symm
    refine ⟨finCongr hTn, fun c => r c, fun x => ?_⟩
    have h2 : ∀ (s : Fin 4) (u : Bool),
        s + (if u then 2 else 0) + (if u then 2 else 0) = s := by decide
    let φ : Fin T.numCrossings × Fin 4 → Fin d.linkDiagram.numCrossings × Fin 4 :=
      fun x => (finCongr hTn x.1, x.2 + if r x.1 then 2 else 0)
    have hφ : Function.Injective φ := by
      rintro ⟨c, s⟩ ⟨c', s'⟩ hcs
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj hcs
      obtain rfl := (finCongr hTn).injective h₁
      exact Prod.ext rfl (by simpa using h₂)
    have hpair : ∀ y : Fin T.numCrossings × Fin 4,
        edgePair d y.1 (y.2 + if r y.1 then 2 else 0) = some s((((φ y).1 : ℕ), (φ y).2),
          (((d.linkDiagram.edge (φ y)).1 : ℕ), (d.linkDiagram.edge (φ y)).2)) := fun y => by
      rw [edgePair, dif_pos (hTn ▸ y.1.isLt : (y.1 : ℕ) < d.linkDiagram.numCrossings)]
      rfl
    show φ (T.edge x) = d.linkDiagram.edge (φ x)
    have := hT x
    rw [hpair, hpair, Option.some_inj, Sym2.eq_iff] at this
    have inj : ∀ u v : Fin d.linkDiagram.numCrossings × Fin 4,
        ((u.1 : ℕ), u.2) = ((v.1 : ℕ), v.2) → u = v := fun u v huv => by
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj huv
      exact Prod.ext (Fin.ext h₁) h₂
    rcases this with ⟨hh, -⟩ | ⟨hh, -⟩
    · exact absurd (hφ (inj _ _ hh)) (T.edge_ne x)
    · exact inj _ _ hh
  · -- a free circle would keep one value down the right of the plat
    have hsome : ∀ k q, edgePair d k q ≠ none := fun k q => by
      simp only [edgePair]; split <;> simp
    have hn0 : 0 < w.reverse.length := by simpa [Nat.pos_iff_ne_zero] using hne
    have htouch : ∀ (k : ℕ) (hk : k < w.reverse.length) (p : Fin 4),
        p = BraidGroup.left (w.reverse[k]).1 ∨ p = BraidGroup.right (w.reverse[k]).1 →
          f k p ≠ none ∧ f (k + 1) p ≠ none := by
      intro k hk p hp'
      have key : ∀ q : Fin 4, ∃ s : Fin 4, s + (if (w.reverse[k]).2 then 0 else 1) = q :=
        fun q => ⟨q - if (w.reverse[k]).2 then 0 else 1, sub_add_cancel q _⟩
      have hval : ∀ q : Fin 4, ![f k (BraidGroup.right (w.reverse[k]).1),
          f (k + 1) (BraidGroup.right (w.reverse[k]).1),
          f (k + 1) (BraidGroup.left (w.reverse[k]).1),
          f k (BraidGroup.left (w.reverse[k]).1)] q ≠ none := fun q hq => by
        obtain ⟨s, rfl⟩ := key q
        exact hsome _ _ (((hth k hk).2 s).trans hq)
      rcases hp' with rfl | rfl
      exacts [⟨hval 3, hval 2⟩, ⟨hval 0, hval 1⟩]
    have hone : ∀ i : Fin (4 - 1), i ≠ 2 →
        (1 : Fin 4) = BraidGroup.left i ∨ (1 : Fin 4) = BraidGroup.right i := by decide
    have hi : ∀ (k : ℕ) (hk : k < w.reverse.length), (w.reverse[k]).1 ≠ 2 := fun k hk => by
      have : w.reverse[k] ∈ rationalPlatWord true l := by rw [hl]; exact List.getElem_mem hk
      exact letter_ne_two _ _ _ this
    refine hfree.resolve_right ?_
    rintro (hnone | hnone)
    · have hup : ∀ m ≤ w.length, f m 0 = none := by
        intro m hm
        induction hm using Nat.decreasingInduction with
        | self => exact hnone
        | of_succ k hk ih =>
          have hk' : k < w.reverse.length := by simpa using hk
          by_cases ht : (0 : Fin 4) = BraidGroup.left (w.reverse[k]).1 ∨
              (0 : Fin 4) = BraidGroup.right (w.reverse[k]).1
          · exact absurd ih (htouch k hk' 0 ht).2
          · rw [not_or] at ht
            rw [← (hth k hk').1 0 ht.1 ht.2]
            exact ih
      rcases hor with rfl | ⟨x, hx, hx0⟩
      · have h01 : f 0 0 = f 0 1 := hf₀.1
        exact (htouch 0 hn0 1 (hone _ (hi 0 hn0))).1 (h01.symm.trans (hup 0 (Nat.zero_le _)))
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_reverse.2 hx)
        exact (htouch k hk 0 (.inl (by rw [hx0]; rfl))).2 (hup _ (by simpa using hk))
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0.ne'
      have hk' : k < w.reverse.length := by omega
      refine (htouch k hk' 1 (hone _ (hi k hk'))).2 ?_
      rwa [show k + 1 = w.length by rw [← List.length_reverse, hk]]

end SlicedTangle

namespace UnorientedVirtualTangleDiagram

/-- With all crossings on the middle pair and nested innermost arcs the value is infinite. -/
theorem continuedFractionPair_eq_zero : ∀ (h : Bool) (l : List ℤ),
    (∀ x ∈ rationalPlatWord h l, x.1 ≠ 0) → rationalPlatBase h l = true →
    (if h then (continuedFractionPair l).2 else (continuedFractionPair l).1) = 0
  | true, [], _, _ => rfl
  | false, [], _, hb => absurd hb (by simp [rationalPlatBase])
  | true, a :: l, hw, hb => by
    simpa [continuedFractionPair] using continuedFractionPair_eq_zero false l
      (fun x hx => hw x (by simp [rationalPlatWord, hx])) hb
  | false, a :: l, hw, hb => by
    have ha : a = 0 := by
      by_contra ha
      exact hw (0, decide (0 < a)) (by simp [rationalPlatWord, bandLetters, ha]) rfl
    simpa [continuedFractionPair, ha] using continuedFractionPair_eq_zero true l
      (fun x hx => hw x (by simp [rationalPlatWord, hx])) hb

end UnorientedVirtualTangleDiagram

namespace UnorientedDiagram

variable {D : UnorientedDiagram}

/-- A diagram without crossings is adequate. -/
theorem isAdequate_of_numCrossings_eq_zero (h : D.numCrossings = 0) : D.IsAdequate :=
  ⟨fun c => (h ▸ c : Fin 0).elim0, fun c => (h ▸ c : Fin 0).elim0⟩

end UnorientedDiagram

namespace Knot

variable {K : Knot}

/-- An adequate diagram of the knot or of its reverse gives one of the knot. -/
theorem exists_isAdequate_of_represents {D : LinkDiagram}
    (hD : D.Represents K.1 ∨ D.Represents K.1.reverse) (had : D.IsAdequate) :
    ∃ D' : LinkDiagram, D'.Represents K.1 ∧ D'.IsAdequate := by
  rcases hD with hD | hD
  · exact ⟨D, hD, had⟩
  refine ⟨D.reverse, by simpa [Link.reverse_reverse] using hD.reverse, ?_⟩
  refine UnorientedDiagram.isAdequate_of_edge had (Equiv.refl _) (fun _ => true) fun x => ?_
  refine Eq.trans ?_ (UnorientedDiagram.rotate_edge D.toUnorientedDiagram (fun _ => 2)
    (x.1, x.2 + 2)).symm
  have h4 : ∀ s : Fin 4, s + 2 + 2 = s ∧ s - 2 = s + 2 := by decide
  show ((D.edge x).1, (D.edge x).2 + 2) =
    ((D.edge (x.1, x.2 + 2 + 2)).1, (D.edge (x.1, x.2 + 2 + 2)).2 - 2)
  rw [(h4 x.2).1, (h4 (D.edge x).2).2]

/-- A two-bridge knot `b(p, m)` with `p ≠ 0` has an adequate diagram. -/
theorem exists_isAdequate_of_isTwoBridgeOfType {p : ℕ} {m : ℤ} (h : K.1.IsTwoBridgeOfType p m)
    (hp : p ≠ 0) : ∃ D : LinkDiagram, D.Represents K.1 ∧ D.IsAdequate := by
  obtain ⟨l, hT, hm⟩ := h
  set T := denominatorClosure (rationalTangle l)
  obtain ⟨E, hE, r, hEr⟩ := id hT
  rcases Nat.eq_zero_or_pos T.numCrossings with hn | hn
  · exact exists_isAdequate_of_represents (hT.represents_or_represents_reverse K.2 hE)
      (UnorientedDiagram.isAdequate_of_numCrossings_eq_zero (hE.numCrossings_eq.trans hn))
  set L := rationalPlatWord true l with hL
  set hb := rationalPlatBase true l with hhb
  obtain ⟨a, b, a', b', hp'⟩ := SlicedTangle.exists_braidEnds_platEnds hb L.reverse
  obtain ⟨⟨e, r', hedge⟩, hfree⟩ := SlicedTangle.exists_slotEquiv_platWord hp' (l := l)
    (by simp [hL]) rfl
  let d : SlicedTangle Unit (NoCoupon Unit) [] [] :=
    ⟨_, SlicedTangle.isPath_platWord hp'⟩
  have hlen : T.numCrossings = L.length :=
    (respects_rationalTangleAux true l (fun _ _ => ()) (fun _ _ => ())
      (by cases rationalPlatBase true l <;> exact ⟨rfl, rfl⟩)
      (fun _ _ => ⟨fun _ _ _ => rfl, fun _ => rfl⟩)).2
  have hd0 : d.linkDiagram.numFreeCircles = 0 := by
    refine hfree (fun h0 => ?_) ?_
    · simp [List.reverse_eq_nil_iff] at h0
      rw [h0] at hlen
      simp at hlen
      omega
    · by_contra hc
      simp only [not_or, Bool.not_eq_false, not_exists, not_and] at hc
      have h2 := continuedFractionPair_eq_zero true l
        (fun x hx => hc.2 x (List.mem_reverse.2 hx)) hc.1
      refine hp ?_
      rcases hm with ⟨e₂, -⟩ | ⟨e₂, -⟩ <;> simp at h2 <;> omega
  have hT0 : T.numFreeCircles = 0 := by
    have h1 : T.numComponents = 1 := (hT.numComponents_eq).trans K.2
    have : 0 < numClassesUnder T.edge T.opposite := by
      refine Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ?_)⟩
      exact ((⟨0, hn⟩ : Fin T.numCrossings), (0 : Fin 4))
    simp only [UnorientedDiagram.numComponents] at h1
    omega
  have hiso : T.IsIso d.linkDiagram.toUnorientedDiagram :=
    ⟨hT0.trans hd0.symm, e, r', hedge⟩
  obtain ⟨K', hK', hdK⟩ : ∃ K' : Knot, (∀ D : LinkDiagram, D.Represents K'.1 →
      D.Represents K.1 ∨ D.Represents K.1.reverse) ∧ d.linkDiagram.Represents K'.1 := by
    rcases hT.represents_or_represents_reverse K.2 hiso.symm with hd | hd
    · exact ⟨K, fun _ => .inl, hd⟩
    · exact ⟨⟨K.1.reverse, K.2⟩, fun _ => .inr, hd⟩
  obtain ⟨v, hv, hvd⟩ := d.exists_hasValue_linkDiagram
  have hplat : SlicedTangle.IsPlatOf K' (BraidGroup.ofWord L.reverse) hb :=
    ⟨_, a, b, a', b', rfl, hp', Knot.hasWord_of_hasValue hdK hv hvd⟩
  obtain ⟨s, ms, h₁, hequiv⟩ := SlicedTangle.exists_alternating_platBottom hb L.reverse
    fun x hx => letter_ne_two _ _ _ (List.mem_reverse.1 hx)
  obtain ⟨ms', h₂, hred, hform⟩ := SlicedTangle.exists_reduced_alternating s _ ms h₁ rfl
    (by simpa using (hequiv K' 1).1 (by simpa using hplat))
  obtain ⟨a₁, b₁, a₁', b₁', hp₁, hword⟩ := hred.exists_word rfl
  set d₁ : SlicedTangle Unit (NoCoupon Unit) [] [] := ⟨_, SlicedTangle.isPath_platWord hp₁⟩
  obtain ⟨L₁, hL₁⟩ :=
    LinkDiagram.IsPlanar.exists_represents (SlicedTangle.isPlanar_linkDiagram d₁)
  obtain ⟨v₁, hv₁, hvd₁⟩ := d₁.exists_hasValue_linkDiagram
  obtain ⟨D', v', hD', hv', hvw⟩ := hword
  have hrep : d₁.linkDiagram.Represents K'.1 := hL₁.of_isIsotopic
    (hL₁.isIsotopic_of_plainIsotopic hD' hv₁ hv' (hvd₁.trans hvw.symm))
  refine exists_isAdequate_of_represents (hK' _ hrep) ?_
  rcases hform with rfl | ⟨rfl, ns, rfl⟩
  · exact UnorientedDiagram.isAdequate_of_numCrossings_eq_zero
      (SlicedTangle.exists_isThreaded_platWord hp₁ (fun _ _ => ()) () fun _ => rfl).1
  · obtain ⟨l', hl', hb'⟩ := exists_rationalPlatWord_eq s (false :: (ns.reverse ++ [false]))
    obtain ⟨⟨e₁, r₁, hedge₁⟩, -⟩ := SlicedTangle.exists_slotEquiv_platWord hp₁ (l := l')
      (by simp [hl', SlicedTangle.alternatingWord, List.map_reverse]) hb'
    exact UnorientedDiagram.isAdequate_of_edge
      (isAdequate_denominatorClosure_alternating hl' hb') e₁ r₁ hedge₁

end Knot

end Canon

end
