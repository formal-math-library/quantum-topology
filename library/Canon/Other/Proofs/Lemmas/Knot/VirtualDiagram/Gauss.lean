import Canon.Other.Proofs.Knot.Virtual.Basic
import Canon.Other.Proofs.Lemmas.Knot.GaussCircles
import Canon.Other.Proofs.Lemmas.Knot.GaussMoves
import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Moves
import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Subdivision

/-!
# Gauss diagrams of paired points

Paired points realise a Gauss diagram when the ends of its arrows are placed on the points of the
crossings in their cyclic orders and there are as many circles. Every move of Gauss diagrams
becomes, with room on every circle, a chain of steps of paired points, and every step is a move of
the realised Gauss diagrams.
-/

noncomputable section

open Function Relation
open Equiv (swap)

namespace Canon

namespace GaussDiagram

variable {G H : GaussDiagram}

lemma numCircles_eq_numCircleOrbits (G : GaussDiagram) :
    G.numCircles = numCircleOrbits G.next + G.numEmptyCircles := by
  rw [numCircles_eq_card_quotient, numCircleOrbits]
  congr 1
  refine Nat.card_congr (Quotient.congrRight fun x y => ?_)
  rw [circleSetoid_iff]
  refine ⟨fun ⟨n, hn⟩ => ⟨n, by rwa [zpow_natCast, Equiv.Perm.coe_pow]⟩, fun h => ?_⟩
  obtain ⟨n, hn⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq h
  exact ⟨n, by rwa [← Equiv.Perm.coe_pow]⟩

/-- Isomorphism of Gauss diagrams is symmetric. -/
lemma IsIso.symm (h : G.IsIso H) : H.IsIso G := by
  obtain ⟨he, e, hs, hn⟩ := h
  refine ⟨he.symm, e.symm, fun a => by simpa using (hs (e.symm a)).symm, fun x => ?_⟩
  obtain ⟨y, rfl⟩ := (e.prodCongr (Equiv.refl Bool)).surjective x
  change G.next (Prod.map e.symm id (Prod.map e id y)) = Prod.map e.symm id (H.next (Prod.map e id y))
  rw [hn]
  simp [Prod.map_map]

/-- `e` embeds the arrows of `H` into those of `G` as the arrows outside `S`. -/
structure ErasesBy (G H : GaussDiagram) (S : Finset (Fin G.numArrows))
    (e : Fin H.numArrows → Fin G.numArrows) : Prop where
  mem_range : ∀ a, a ∈ Set.range e ↔ a ∉ S
  isPositive_eq : ∀ a, H.isPositive a = G.isPositive (e a)
  isFirstReturn : IsFirstReturn G.next (Prod.map e id) H.next
  numCircles_eq : H.numCircles = G.numCircles

/-- An erasure keeps the orders as a first return. -/
lemma isErasure_iff (S : Finset (Fin G.numArrows)) :
    G.IsErasure H S ↔ ∃ e, G.ErasesBy H S e := by
  have hrange : ∀ (e : Fin H.numArrows → Fin G.numArrows), (∀ a, a ∈ Set.range e ↔ a ∉ S) →
      ∀ y : Fin G.numArrows × Bool, y ∉ Set.range (Prod.map e (id : Bool → Bool)) ↔ y.1 ∈ S :=
    fun e hr y => by
      rw [Set.range_prodMap, Set.range_id, Set.mem_prod, hr]
      simp
  constructor
  · rintro ⟨hc, e, hr, hs, hn⟩
    refine ⟨e, hr, hs, ⟨e.injective.prodMap injective_id, fun x => ?_⟩, hc⟩
    obtain ⟨k, hk, hk', hj⟩ := hn x
    exact ⟨k, hk, hk', fun j hj0 hjk => (hrange e hr _).2 (hj j hj0 hjk)⟩
  · rintro ⟨e, hr, hs, hn, hc⟩
    refine ⟨hc, ⟨e, fun a b hab => congrArg Prod.fst
      (hn.injective (a₁ := (a, true)) (a₂ := (b, true)) (Prod.ext hab rfl))⟩, hr, hs, fun x => ?_⟩
    obtain ⟨k, hk, hk', hj⟩ := hn.exists_iterate x
    exact ⟨k, hk, hk', fun j hj0 hjk => (hrange e hr _).1 (hj j hj0 hjk)⟩

/-- The diagram after the swap of a third move. -/
def triangleMoved (G : GaussDiagram) (tm tb mb : Fin G.numArrows) : GaussDiagram :=
  { G with next := G.triangleSwap tm tb mb * G.next * G.triangleSwap tm tb mb }

end GaussDiagram

namespace PairedPoints

variable {P : Type} {τ : Equiv.Perm P} {A B : PairedPoints P} {G H : GaussDiagram}
  {f : Fin G.numArrows × Bool → P}

/-- Paired points realise a Gauss diagram placed on their crossings. -/
structure Realises (A : PairedPoints P) (τ : Equiv.Perm P) (G : GaussDiagram)
    (f : Fin G.numArrows × Bool → P) : Prop where
  follows : IsFirstReturn τ f G.next
  numCircles_eq : G.numCircles = numCircleOrbits τ
  mem_range : ∀ p, A.mate p ≠ p → p ∈ Set.range f
  mate_apply : ∀ a b, A.mate (f (a, b)) = f (a, !b)
  over_apply : ∀ a b, A.over (f (a, b)) = b
  positive_apply : ∀ a b, A.positive (f (a, b)) = G.isPositive a

/-- Some steps lead from `A` to `B`. -/
abbrev Reaches (τ : Equiv.Perm P) [DecidableEq P] (A B : PairedPoints P) : Prop :=
  ReflTransGen (fun A B : PairedPoints P => A.Adjacent B τ) A B

/-- Placements with as many circles are realised. -/
lemma exists_of_follows (hf : IsFirstReturn τ f G.next)
    (hc : G.numCircles = numCircleOrbits τ) : ∃ A : PairedPoints P, A.Realises τ G f := by
  classical
  have hi := hf.injective
  let m : P → P := extend f (fun v => f (v.1, !v.2)) id
  have hm : ∀ v, m (f v) = f (v.1, !v.2) := fun v => hi.extend_apply _ _ v
  have hm' : ∀ p, p ∉ Set.range f → m p = p := fun p hp => extend_apply' _ _ _ hp
  refine ⟨⟨m, extend f Prod.snd fun _ => false, extend f (fun v => G.isPositive v.1) fun _ => false,
      fun p => ?_, fun p hp => ?_, fun p => ?_⟩, hf, hc,
    fun p hp => by_contra fun h => hp (hm' p h), fun a b => hm (a, b),
    fun a b => hi.extend_apply Prod.snd (fun _ => false) (a, b),
    fun a b => hi.extend_apply (fun v => G.isPositive v.1) (fun _ => false) (a, b)⟩
  · by_cases h : p ∈ Set.range f
    · obtain ⟨v, rfl⟩ := h
      rw [hm, hm]; simp
    · rw [hm' p h, hm' p h]
  · by_cases h : p ∈ Set.range f
    · obtain ⟨v, rfl⟩ := h
      rw [hm, hi.extend_apply, hi.extend_apply]
    · exact absurd (hm' p h) hp
  · by_cases h : p ∈ Set.range f
    · obtain ⟨v, rfl⟩ := h
      rw [hm, hi.extend_apply, hi.extend_apply]
    · rw [hm' p h]

namespace Realises

variable (hA : A.Realises τ G f)

include hA

lemma mate_apply_ne (v : Fin G.numArrows × Bool) : A.mate (f v) ≠ f v := fun h => by
  have := congrArg Prod.snd (hA.follows.injective ((hA.mate_apply v.1 v.2).symm.trans h))
  exact Bool.not_ne_self _ this

lemma mate_of_not_mem {p : P} (hp : p ∉ Set.range f) : A.mate p = p :=
  by_contra fun h => hp (hA.mem_range p h)

lemma sameCrossings (hB : B.Realises τ G f) : A.SameCrossings B := by
  refine ⟨funext fun p => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · by_cases h : p ∈ Set.range f
    · obtain ⟨⟨a, b⟩, rfl⟩ := h; rw [hA.mate_apply, hB.mate_apply]
    · rw [hA.mate_of_not_mem h, hB.mate_of_not_mem h]
  · obtain ⟨⟨a, b⟩, rfl⟩ := hA.mem_range p hp; rw [hA.over_apply, hB.over_apply]
  · obtain ⟨⟨a, b⟩, rfl⟩ := hA.mem_range p hp; rw [hA.positive_apply, hB.positive_apply]

lemma of_sameCrossings (h : A.SameCrossings B) : B.Realises τ G f where
  follows := hA.follows
  numCircles_eq := hA.numCircles_eq
  mem_range p hp := hA.mem_range p (by rwa [← h.mate_eq])
  mate_apply a b := by rw [h.mate_eq, hA.mate_apply]
  over_apply a b := by rw [h.over_eq _ (hA.mate_apply_ne (a, b)), hA.over_apply]
  positive_apply a b := by rw [h.positive_eq _ (hA.mate_apply_ne (a, b)), hA.positive_apply]

/-- Isomorphic diagrams are realised by the same paired points. -/
lemma of_isIso (h : G.IsIso H) : ∃ f', A.Realises τ H f' := by
  obtain ⟨he, e, hs, hn⟩ := id h
  let σ := (e.prodCongr (Equiv.refl Bool)).symm
  have hσ : (σ.trans G.next).trans σ.symm = H.next := Equiv.ext fun x => by
    obtain ⟨y, rfl⟩ := σ.symm.surjective x
    simpa [σ, Prod.map_map] using (hn y).symm
  refine ⟨f ∘ σ, hσ ▸ hA.follows.reindex σ, h.numCircles_eq.symm.trans hA.numCircles_eq,
    fun p hp => by rw [EquivLike.range_comp]; exact hA.mem_range p hp,
    fun a b => hA.mate_apply _ b, fun a b => hA.over_apply _ b,
    fun a b => (hA.positive_apply _ b).trans (by simpa using (hs (e.symm a)).symm)⟩

/-- The Gauss diagram of paired points is unique up to isomorphism. -/
theorem isIso [Finite P] {f' : Fin H.numArrows × Bool → P} (hH : A.Realises τ H f') :
    G.IsIso H := by
  have hmem : ∀ v, f v ∈ Set.range f' := fun v => hH.mem_range _ (hA.mate_apply_ne v)
  have hmem' : ∀ w, f' w ∈ Set.range f := fun w => hA.mem_range _ (hH.mate_apply_ne w)
  choose σ hσ using hmem
  choose σ' hσ' using hmem'
  have h2 : ∀ v, (σ v).2 = v.2 := fun ⟨a, b⟩ => by
    rw [← hH.over_apply (σ (a, b)).1 (σ (a, b)).2, Prod.mk.eta, hσ, hA.over_apply]
  have h2' : ∀ w, (σ' w).2 = w.2 := fun ⟨a, b⟩ => by
    rw [← hA.over_apply (σ' (a, b)).1 (σ' (a, b)).2, Prod.mk.eta, hσ', hH.over_apply]
  let e : Fin G.numArrows ≃ Fin H.numArrows :=
    { toFun := fun a => (σ (a, true)).1
      invFun := fun a => (σ' (a, true)).1
      left_inv := fun a => by
        have : σ' ((σ (a, true)).1, true) = (a, true) := hA.follows.injective (by
          rw [hσ', show ((σ (a, true)).1, true) = σ (a, true) from Prod.ext rfl (h2 (a, true)).symm, hσ])
        exact congrArg Prod.fst this
      right_inv := fun a => by
        have : σ ((σ' (a, true)).1, true) = (a, true) := hH.follows.injective (by
          rw [hσ, show ((σ' (a, true)).1, true) = σ' (a, true) from Prod.ext rfl (h2' (a, true)).symm, hσ'])
        exact congrArg Prod.fst this }
  have he : ∀ v, f' (Prod.map e id v) = f v := by
    intro v
    obtain ⟨a, b⟩ := v
    have ht : f' (e a, true) = f (a, true) := by
      rw [show (e a, true) = σ (a, true) from Prod.ext rfl (h2 (a, true)).symm, hσ]
    cases b
    · exact (hH.mate_apply (e a) true).symm.trans ((congrArg A.mate ht).trans (hA.mate_apply a true))
    · exact ht
  let E : Fin G.numArrows × Bool ≃ Fin H.numArrows × Bool := e.prodCongr (Equiv.refl Bool)
  have hg : (E.trans H.next).trans E.symm = G.next := by
    have h := hH.follows.reindex E
    rw [show f' ∘ E = f from funext he] at h
    exact h.unique hA.follows
  have hn : ∀ x, H.next (E x) = E (G.next x) := fun x => by
    rw [← hg]; simp
  refine ⟨?_, e, fun a => ?_, hn⟩
  · have h₁ := G.numCircles_eq_numCircleOrbits
    have h₂ := H.numCircles_eq_numCircleOrbits
    have h₃ : numCircleOrbits G.next = numCircleOrbits H.next := Nat.card_congr
      (Quotient.congr E fun x y => by
        show G.next.SameCycle x y ↔ H.next.SameCycle (E x) (E y)
        rw [← hA.follows.sameCycle_iff, ← hH.follows.sameCycle_iff, ← he, ← he]; rfl)
    have h₄ := hA.numCircles_eq.trans hH.numCircles_eq.symm
    omega
  · rw [← hH.positive_apply (e a) true, ← hA.positive_apply a true]
    exact congrArg A.positive (he (a, true))

/-- Moving the crossings moves the placement. -/
lemma moved {s : P → P} (hm : A.MovedBy B s) {g : Equiv.Perm (Fin G.numArrows × Bool)}
    (hf : IsFirstReturn τ (s ∘ f) g) (hc : ({ G with next := g } : GaussDiagram).numCircles =
      numCircleOrbits τ) : B.Realises τ { G with next := g } (s ∘ f) where
  follows := hf
  numCircles_eq := hc
  mem_range p hp := by
    obtain ⟨v, hv⟩ := hA.mem_range (s p) fun h => hp (by rw [hm.mate_eq, h, hm.involutive])
    exact ⟨v, by rw [comp_apply, hv, hm.involutive]⟩
  mate_apply a b := by rw [comp_apply, hm.mate_eq, hm.involutive, hA.mate_apply]; rfl
  over_apply a b := by rw [comp_apply, hm.over_eq, hm.involutive, hA.over_apply]
  positive_apply a b := by rw [comp_apply, hm.positive_eq, hm.involutive, hA.positive_apply]

variable [DecidableEq P]

lemma slide {f' : Fin G.numArrows × Bool → P} (hs : IsPointSlide τ f f') :
    ∃ B, A.Adjacent B τ ∧ B.Realises τ G f' := by
  obtain ⟨x, hx, hf'⟩ := id hs
  have hinv : Involutive (swap (f x) (τ (f x))) := fun p => Equiv.swap_apply_self _ _ p
  have hff' : f' = swap (f x) (τ (f x)) ∘ f := funext fun z => by
    rcases hf' z with ⟨hne, he⟩ | ⟨he', he⟩
    · rw [he, comp_apply, Equiv.swap_apply_of_ne_of_ne hne fun h => hx ⟨z, h⟩]
    · rw [he, comp_apply, he', Equiv.swap_apply_left]
  have hm := A.movedBy_moved hinv
  refine ⟨A.moved _ hinv, Or.inl (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨f x, hA.mate_apply_ne x, hA.mate_of_not_mem hx, hm⟩)))), ?_⟩
  rw [hff']
  exact hA.moved hm (hff' ▸ hA.follows.slide hs) hA.numCircles_eq

lemma slides {f' : Fin G.numArrows × Bool → P}
    (hs : ReflTransGen (IsPointSlide τ) f f') :
    ∃ B, Reaches τ A B ∧ B.Realises τ G f' := by
  induction hs with
  | refl => exact ⟨A, .refl, hA⟩
  | tail _ hs ih =>
    obtain ⟨B, hAB, hB⟩ := ih
    obtain ⟨C, hBC, hC⟩ := hB.slide hs
    exact ⟨C, hAB.tail hBC, hC⟩

/-- Erasing crossings realises the erased diagram. -/
lemma erase {S : Finset (Fin G.numArrows)} {e : Fin H.numArrows → Fin G.numArrows}
    (h : G.ErasesBy H S e) :
    ∃ B, A.ErasesVisits B ((S ×ˢ Finset.univ).image f) ∧
      B.Realises τ H (f ∘ Prod.map e id) := by
  set T := (S ×ˢ Finset.univ).image f
  have hT : ∀ a b, f (a, b) ∈ T ↔ a ∈ S := fun a b => by
    simp only [T, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true]
    exact ⟨fun ⟨v, hv, hv'⟩ => by rwa [hA.follows.injective hv'] at hv, fun ha => ⟨(a, b), ha, rfl⟩⟩
  have hmate : ∀ q, A.mate q ∈ T ↔ q ∈ T := fun q => by
    by_cases hq : q ∈ Set.range f
    · obtain ⟨⟨a, b⟩, rfl⟩ := hq; rw [hA.mate_apply, hT, hT]
    · rw [hA.mate_of_not_mem hq]
  let B := A.keep (fun q => q ∉ T) fun q => (hmate q).not
  have hB : ∀ q, B.mate q = if q ∈ T then q else A.mate q := fun q => by
    by_cases hq : q ∈ T <;> simp [B, keep, hq]
  have hnot : ∀ a b, f (e a, b) ∉ T := fun a b => by
    rw [hT]; exact (h.mem_range _).1 ⟨a, rfl⟩
  refine ⟨B, ⟨hmate, hB, rfl, rfl⟩, hA.follows.comp h.isFirstReturn,
    h.numCircles_eq.trans hA.numCircles_eq, fun p hp => ?_, fun a b => ?_,
    fun a b => hA.over_apply (e a) b,
    fun a b => (hA.positive_apply (e a) b).trans (h.isPositive_eq a).symm⟩
  · rw [hB] at hp
    by_cases hpT : p ∈ T
    · simp [hpT] at hp
    · rw [if_neg hpT] at hp
      obtain ⟨⟨a, b⟩, rfl⟩ := hA.mem_range p hp
      obtain ⟨c, rfl⟩ := (h.mem_range a).2 fun ha => hpT ((hT a b).2 ha)
      exact ⟨(c, b), rfl⟩
  · simp only [comp_apply, Prod.map_apply, id]
    rw [hB, if_neg (hnot a b), hA.mate_apply]

/-- A step that erases crossings erases the arrows of these crossings. -/
lemma isErasure_of_erases {T : Finset P} (hT : A.ErasesVisits B T)
    {S : Finset (Fin G.numArrows)} (hS : ∀ a, f (a, true) ∈ T ↔ a ∈ S)
    {f' : Fin H.numArrows × Bool → P} (hB : B.Realises τ H f') [Finite P] :
    G.IsErasure H S := by
  have hT' : ∀ a b, f (a, b) ∈ T ↔ a ∈ S := fun a b => by
    cases b
    · rw [← hT.mate_mem, hA.mate_apply]; exact hS a
    · exact hS a
  have hout : ∀ w, f' w ∉ T := fun w hw => hB.mate_apply_ne w (by rw [hT.mate_eq, if_pos hw])
  have hmem : ∀ w, f' w ∈ Set.range f := fun w => hA.mem_range _ fun h => hB.mate_apply_ne w (by
    rw [hT.mate_eq, if_neg (hout w), h])
  choose σ hσ using hmem
  have h2 : ∀ w, (σ w).2 = w.2 := fun ⟨a, b⟩ => by
    rw [← hA.over_apply (σ (a, b)).1 (σ (a, b)).2, Prod.mk.eta, hσ, ← hT.over_eq, hB.over_apply]
  have he : ∀ w, f ((σ (w.1, true)).1, w.2) = f' w := by
    rintro ⟨a, b⟩
    have ht : f ((σ (a, true)).1, true) = f' (a, true) := by
      rw [show ((σ (a, true)).1, true) = σ (a, true) from Prod.ext rfl (h2 (a, true)).symm, hσ]
    cases b
    · show f ((σ (a, true)).1, !true) = f' (a, !true)
      rw [← hB.mate_apply a true, hT.mate_eq, if_neg (hout _), ← ht, hA.mate_apply]
    · exact ht
  set e := fun a => (σ (a, true)).1
  have hfe : f ∘ Prod.map e id = f' := funext he
  refine (GaussDiagram.isErasure_iff S).2 ⟨e, fun a => ⟨?_, fun ha => ?_⟩, fun a => ?_,
    hA.follows.of_comp (hfe ▸ hB.follows), hB.numCircles_eq.trans hA.numCircles_eq.symm⟩
  · rintro ⟨c, rfl⟩ hc
    exact hout (c, true) (he (c, true) ▸ (hT' _ _).2 hc)
  · have hne : B.mate (f (a, true)) ≠ f (a, true) := by
      rw [hT.mate_eq, if_neg fun h => ha ((hS a).1 h)]
      exact hA.mate_apply_ne _
    obtain ⟨⟨c, b⟩, hc⟩ := hB.mem_range _ hne
    rw [← he] at hc
    exact ⟨c, congrArg Prod.fst (hA.follows.injective hc)⟩
  · rw [← hA.positive_apply (e a) true, ← hB.positive_apply a true, ← he (a, true), hT.positive_eq]

end Realises

/-- Finitely many paired points realise some Gauss diagram. -/
theorem exists_realises [Finite P] (τ : Equiv.Perm P) (A : PairedPoints P) :
    ∃ G f, A.Realises τ G f := by
  obtain ⟨n, ⟨ε⟩⟩ := Finite.exists_equiv_fin {p // A.mate p ≠ p ∧ A.over p = true}
  let f : Fin n × Bool → P := fun v =>
    if v.2 then (ε.symm v.1).1 else A.mate (ε.symm v.1).1
  have hover : ∀ a b, A.over (f (a, b)) = b := fun a b => by
    cases b <;> simp [f, A.over_mate _ (ε.symm a).2.1, (ε.symm a).2.2]
  have hmate : ∀ a b, A.mate (f (a, b)) = f (a, !b) := fun a b => by
    cases b <;> simp [f, A.mate_mate]
  have hfi : Injective f := fun ⟨a, b⟩ ⟨a', b'⟩ h => by
    obtain rfl : b = b' := by rw [← hover a b, ← hover a' b', h]
    refine Prod.ext (ε.symm.injective (Subtype.ext ?_)) rfl
    cases b
    · simpa [f, A.mate_mate] using congrArg A.mate h
    · simpa [f] using h
  obtain ⟨g, hg⟩ := exists_isFirstReturn τ hfi
  let G : GaussDiagram := ⟨n, numCircleOrbits τ - numCircleOrbits g, g,
    fun a => A.positive (f (a, true))⟩
  have hle : numCircleOrbits g ≤ numCircleOrbits τ :=
    Nat.card_le_card_of_injective (Quotient.map' f fun _ _ h => hg.sameCycle_iff.2 h)
      fun a b => Quotient.inductionOn₂' a b fun a b hab =>
        Quotient.sound' (hg.sameCycle_iff.1 (Quotient.exact' hab))
  refine ⟨G, f, hg, ?_, fun p hp => ?_, hmate, hover, fun a b => ?_⟩
  · rw [G.numCircles_eq_numCircleOrbits]
    exact Nat.add_sub_cancel' hle
  · cases ho : A.over p
    · exact ⟨(ε ⟨A.mate p, (A.mate_ne_iff).2 hp, by simp [A.over_mate p hp, ho]⟩, false),
        by simp [f, A.mate_mate]⟩
    · exact ⟨(ε ⟨p, hp, ho⟩, true), by simp [f]⟩
  · cases b
    · rw [← A.positive_mate, hmate]; rfl
    · rfl

variable [DecidableEq P] [Finite P]

omit [Finite P] in
/-- A placed move, done after gathering the neighbours it needs. -/
theorem Realises.exists_reaches (hA : A.Realises τ G f) (L : List (Fin G.numArrows × Bool))
    (hL : ∀ x ∈ L, G.next x ∉ L) (E : Fin H.numArrows × Bool → Fin G.numArrows × Bool)
    (hstep : ∀ (B : PairedPoints P) (f' : Fin G.numArrows × Bool → P), B.Realises τ G f' →
      (∀ x ∈ L, τ (f' x) = f' (G.next x)) → ∃ B', B.Step B' τ ∧ B'.Realises τ H (f' ∘ E)) :
    ∃ B f', Reaches τ A B ∧ B.Realises τ H f' := by
  obtain ⟨f₁, hs, hadj⟩ := hA.follows.exists_gather_list L hL
  obtain ⟨A₁, hA₁, hr⟩ := hA.slides hs
  obtain ⟨B, hB, hB'⟩ := hstep A₁ f₁ hr hadj
  exact ⟨B, f₁ ∘ E, hA₁.tail (Or.inl hB), hB'⟩

/-- A placed move backwards, done after making room for the points it needs. -/
theorem Realises.exists_reaches_back {M : ℕ}
    (hτ : ∀ p, Set.InjOn (fun i => τ^[i] p) (Set.Iio M)) (hM : 2 * G.numArrows + 1 < M)
    {f₀ : Fin H.numArrows × Bool → P} (hA : A.Realises τ H f₀)
    (L : List (Fin G.numArrows × Bool)) (hL : ∀ x ∈ L, G.next x ∉ L)
    (E : Fin H.numArrows × Bool → Fin G.numArrows × Bool) (hE : IsFirstReturn G.next E H.next)
    (hc : G.numCircles = H.numCircles)
    (hstep : ∀ (B : PairedPoints P) (f' : Fin G.numArrows × Bool → P), B.Realises τ G f' →
      (∀ x ∈ L, τ (f' x) = f' (G.next x)) → ∃ B', B.Step B' τ ∧ B'.Realises τ H (f' ∘ E)) :
    ∃ B f', Reaches τ A B ∧ B.Realises τ G f' := by
  have hc' : G.numCircles = numCircleOrbits τ := hc.trans hA.numCircles_eq
  obtain ⟨f₁, hf₁, hs₁⟩ := exists_extension hτ
    (by rw [Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool]; omega)
    G.next (by rw [← hc', G.numCircles_eq_numCircleOrbits]; omega) hA.follows hE
  obtain ⟨f₂, hs₂, hadj⟩ := hf₁.exists_gather_list L hL
  obtain ⟨A₂, hA₂, hr⟩ := hA.slides (hs₁.trans (hf₁.slides_comp hs₂ E))
  obtain ⟨B, hB⟩ := exists_of_follows (hf₁.slides hs₂) hc'
  obtain ⟨B', hBB', hB'⟩ := hstep B f₂ hB hadj
  exact ⟨B, f₂, (hA₂.tail (Or.inl (Or.inl (hr.sameCrossings hB')))).tail (Or.inr hBB'), hB⟩

omit [Finite P] in
omit [DecidableEq P] in
private lemma inOrder_of_adjacent {X : Type} {g : X → X} {f' : X → P} {o : Bool} {u v : X}
    (hg : if o then g u = v else g v = u)
    (h : τ (f' (if o then u else v)) = f' (g (if o then u else v))) :
    InOrder τ o (f' u) (f' v) := by
  cases o <;>
    simp only [InOrder, if_true, Bool.false_eq_true, if_false] at hg h ⊢ <;>
    rwa [hg] at h

/-- A move of Gauss diagrams becomes a chain of steps, in either direction. -/
theorem exists_reaches_of_move {M : ℕ} (hτ : ∀ p, Set.InjOn (fun i => τ^[i] p) (Set.Iio M))
    (hM : 2 * G.numArrows + 1 < M) (h : G.VirtualStep H) :
    (∀ {A : PairedPoints P} {f}, A.Realises τ G f →
      ∃ B f', Reaches τ A B ∧ B.Realises τ H f') ∧
    ∀ {A : PairedPoints P} {f}, A.Realises τ H f →
      ∃ B f', Reaches τ A B ∧ B.Realises τ G f' := by
  rcases h with h | ⟨a, b, hn, he⟩ | ⟨a, a', hne, hs, ht, hh, he⟩ | h
  · exact ⟨fun hA => let ⟨f', hf'⟩ := hA.of_isIso h; ⟨_, f', .refl, hf'⟩,
      fun hA => let ⟨f', hf'⟩ := hA.of_isIso h.symm; ⟨_, f', .refl, hf'⟩⟩
  · obtain ⟨e, he⟩ := (GaussDiagram.isErasure_iff _).1 he
    have hL : ∀ x ∈ [(a, b)], G.next x ∉ [(a, b)] := by simp [hn]
    have hstep : ∀ (B : PairedPoints P) (f' : Fin G.numArrows × Bool → P), B.Realises τ G f' →
        (∀ x ∈ [(a, b)], τ (f' x) = f' (G.next x)) →
        ∃ B', B.Step B' τ ∧ B'.Realises τ H (f' ∘ Prod.map e id) := fun B f' hB hadj => by
      have ht : τ (f' (a, b)) = f' (a, !b) := by simpa [hn] using hadj _ (List.mem_singleton.2 rfl)
      obtain ⟨B', hBB', hB'⟩ := hB.erase he
      refine ⟨B', Or.inr (Or.inl ⟨f' (a, b), fun h => ?_, (hB.mate_apply a b).trans ht.symm,
        ?_⟩), hB'⟩
      · simpa using hB.follows.injective (ht.symm.trans h)
      · rw [ht]
        convert hBB' using 1
        ext p
        cases b <;> simp [or_comm]
    exact ⟨fun hA => hA.exists_reaches _ hL _ hstep, fun hA =>
      hA.exists_reaches_back hτ hM _ hL _ he.isFirstReturn he.numCircles_eq.symm hstep⟩
  · obtain ⟨u, v, huv, hsuv, hnuv, heuv, hhuv⟩ : ∃ u v, u ≠ v ∧
        G.isPositive u ≠ G.isPositive v ∧ G.next (u, true) = (v, true) ∧ G.IsErasure H {u, v} ∧
        G.AreAdjacent (u, false) (v, false) := by
      rcases ht with ht | ht
      · exact ⟨a, a', hne, hs, ht, he, hh⟩
      · exact ⟨a', a, hne.symm, hs.symm, ht, by rwa [Finset.pair_comm], hh.symm⟩
    obtain ⟨e, heuv⟩ := (GaussDiagram.isErasure_iff _).1 heuv
    obtain ⟨x, y, hxy, hxy'⟩ : ∃ x y : Fin G.numArrows,
        G.next (x, false) = (y, false) ∧ (x = u ∧ y = v ∨ x = v ∧ y = u) := by
      rcases hhuv with h | h
      · exact ⟨u, v, h, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨v, u, h, Or.inr ⟨rfl, rfl⟩⟩
    have hL : ∀ z ∈ [(u, true), (x, false)], G.next z ∉ [(u, true), (x, false)] := by
      rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hnuv, hxy, huv, huv.symm]
    have hstep : ∀ (B : PairedPoints P) (f' : Fin G.numArrows × Bool → P), B.Realises τ G f' →
        (∀ z ∈ [(u, true), (x, false)], τ (f' z) = f' (G.next z)) →
        ∃ B', B.Step B' τ ∧ B'.Realises τ H (f' ∘ Prod.map e id) := fun B f' hB hadj => by
      have h₁ : τ (f' (u, true)) = f' (v, true) := by simpa [hnuv] using hadj _ List.mem_cons_self
      have h₂ : τ (f' (x, false)) = f' (y, false) := by
        simpa [hxy] using hadj _ (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨B', hBB', hB'⟩ := hB.erase heuv
      refine ⟨B', Or.inr (Or.inr (Or.inl ⟨f' (u, true), hB.mate_apply_ne _, ?_,
        hB.over_apply u true, ?_, ?_, ?_, ?_⟩)), hB'⟩
      · rw [h₁]; exact hB.mate_apply_ne _
      · rw [h₁, hB.over_apply]
      · rw [h₁, hB.positive_apply, hB.positive_apply]; exact hsuv.symm
      · rw [h₁, hB.mate_apply, hB.mate_apply]
        rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl h₂
        · exact Or.inr h₂
      · rw [h₁, hB.mate_apply, hB.mate_apply]
        convert hBB' using 1
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_product,
          Finset.mem_univ, and_true, Bool.not_true]
        constructor
        · rintro (rfl | rfl | rfl | rfl)
          exacts [⟨_, Or.inl rfl, rfl⟩, ⟨_, Or.inr rfl, rfl⟩, ⟨_, Or.inl rfl, rfl⟩,
            ⟨_, Or.inr rfl, rfl⟩]
        · rintro ⟨⟨c, b⟩, hc | hc, rfl⟩ <;> cases b <;> simp_all
    exact ⟨fun hA => hA.exists_reaches _ hL _ hstep, fun hA =>
      hA.exists_reaches_back hτ hM _ hL _ heuv.isFirstReturn heuv.numCircles_eq.symm hstep⟩
  · obtain ⟨p, q, r, hpq, hqr, hpr, oT, oM, oB, hT, hMm, hB, hc₁, hc₂, hiso⟩ := h
    set T := G.triangleSwap p q r
    have hTi : Involutive T := G.triangleSwap_involutive hpq hqr hpr
    let L := [if oT then (p, true) else (q, true), if oM then (p, false) else (r, true),
      if oB then (q, false) else (r, false)]
    have hL : ∀ x ∈ L, G.next x ∉ L := by
      cases oT <;> cases oM <;> cases oB <;>
        simp only [if_true, Bool.false_eq_true, if_false] at hT hMm hB <;>
        simp [L, hT, hMm, hB, hpq, hqr, hpr, hpq.symm, hqr.symm, hpr.symm]
    let K := G.triangleMoved p q r
    have hK : G.numCircles = K.numCircles := GaussDiagram.IsThirdMove.numCircles_eq
      ⟨p, q, r, hpq, hqr, hpr, oT, oM, oB, hT, hMm, hB, hc₁, hc₂, GaussDiagram.isIso_refl _⟩
    have hTg : IsFirstReturn G.next T K.next := by
      refine ⟨T.injective, fun x => ⟨1, one_pos, ?_, fun j hj hj' => absurd hj (by omega)⟩⟩
      show G.next (T x) = T (T (G.next (T x)))
      rw [hTi]
    have hstep : ∀ (B : PairedPoints P) (f' : Fin G.numArrows × Bool → P), B.Realises τ G f' →
        (∀ x ∈ L, τ (f' x) = f' (G.next x)) →
        ∃ B', B.Step B' τ ∧ B'.Realises τ K (f' ∘ T) := fun B f' hB' hadj => by
      set s : Equiv.Perm P := swap (f' (p, true)) (f' (q, true)) *
        swap (B.mate (f' (p, true))) (f' (r, true)) *
        swap (B.mate (f' (q, true))) (B.mate (f' (r, true))) with hs
      have hi := hB'.follows.injective
      have hsf : ∀ v, s (f' v) = f' (T v) := fun v => by
        simp only [hs, hB'.mate_apply, Bool.not_true, Equiv.Perm.mul_apply, hi.swap_apply, T,
          GaussDiagram.triangleSwap]
      have hsi : Involutive s := fun z => by
        by_cases hz : z ∈ Set.range f'
        · obtain ⟨v, rfl⟩ := hz
          rw [hsf, hsf, hTi]
        · have hne : ∀ v, z ≠ f' v := fun v hv => hz ⟨v, hv.symm⟩
          have : s z = z := by
            simp only [hs, hB'.mate_apply, Bool.not_true, Equiv.Perm.mul_apply]
            rw [Equiv.swap_apply_of_ne_of_ne (hne _) (hne _),
              Equiv.swap_apply_of_ne_of_ne (hne _) (hne _),
              Equiv.swap_apply_of_ne_of_ne (hne _) (hne _)]
          rw [this, this]
      have hf : IsFirstReturn τ (s ∘ f') (T * G.next * T) := by
        rw [show (s ∘ f') = f' ∘ T from funext hsf]
        exact hB'.follows.comp hTg
      have hm := B.movedBy_moved hsi
      refine ⟨B.moved s hsi, Or.inr (Or.inr (Or.inr (Or.inr ⟨f' (p, true), f' (q, true),
        f' (r, true), oT, oM, oB, ?_⟩))), ?_⟩
      · refine ⟨hB'.over_apply _ _, hB'.over_apply _ _, hB'.over_apply _ _, hB'.mate_apply_ne _,
          hB'.mate_apply_ne _, hB'.mate_apply_ne _, fun h => hpq (congrArg Prod.fst (hi h)),
          fun h => hpr (congrArg Prod.fst (hi h)), fun h => hqr (congrArg Prod.fst (hi h)),
          ?_, ?_, ?_, ?_, ?_, hm⟩
        · exact inOrder_of_adjacent hT (hadj _ (by simp [L]))
        · rw [hB'.mate_apply]; exact inOrder_of_adjacent hMm (hadj _ (by simp [L]))
        · rw [hB'.mate_apply, hB'.mate_apply]
          exact inOrder_of_adjacent hB (hadj _ (by simp [L]))
        · rwa [hB'.positive_apply, hB'.positive_apply]
        · rwa [hB'.positive_apply, hB'.positive_apply]
      · have h₂ := hB'.moved hm hf (hK.symm.trans hB'.numCircles_eq)
        have e₂ : (s ∘ f') = f' ∘ T := funext hsf
        exact e₂ ▸ h₂
    refine ⟨fun hA => ?_, fun hA => ?_⟩
    · obtain ⟨B, f', hAB, hB'⟩ := hA.exists_reaches L hL (H := K) T hstep
      obtain ⟨f'', hf''⟩ := hB'.of_isIso hiso
      exact ⟨B, f'', hAB, hf''⟩
    · obtain ⟨f₁, hf₁⟩ := hA.of_isIso hiso.symm
      exact Realises.exists_reaches_back hτ hM (H := K) hf₁ L hL T hTg hK hstep

/-- A kink is a first move of the realised Gauss diagrams. -/
theorem Realises.isFirstMove_of_kink (hA : A.Realises τ G f) {t : P} (ht : A.KinkData B τ t)
    {f' : Fin H.numArrows × Bool → P} (hB : B.Realises τ H f') : G.IsFirstMove H := by
  obtain ⟨⟨a, b⟩, rfl⟩ := hA.mem_range t (by rw [ht.mate_eq]; exact ht.next_ne)
  have hn : τ (f (a, b)) = f (a, !b) := by rw [← ht.mate_eq, hA.mate_apply]
  refine ⟨a, b, hA.follows.apply_eq_of_next hn,
    hA.isErasure_of_erases ht.erases (fun c => ?_) hB⟩
  rw [hn]
  cases b <;> simp [hA.follows.injective.eq_iff]

omit [Finite P] in
/-- A slide keeps the realised Gauss diagram. -/
theorem Realises.exists_of_slideData (hA : A.Realises τ G f) {q : P}
    (hq : A.SlideData B τ q) : ∃ f', B.Realises τ G f' := by
  obtain ⟨x, rfl⟩ := hA.mem_range q hq.mate_ne
  have hx : τ (f x) ∉ Set.range f := fun ⟨v, hv⟩ =>
    hA.mate_apply_ne v (by rw [hv]; exact hq.mate_next)
  have hs : IsPointSlide τ f (swap (f x) (τ (f x)) ∘ f) := ⟨x, hx, fun z => by
    by_cases h : f z = f x
    · exact Or.inr ⟨h, by simp [h]⟩
    · exact Or.inl ⟨h, Equiv.swap_apply_of_ne_of_ne h fun h' => hx ⟨z, h'⟩⟩⟩
  exact ⟨_, hA.moved hq.moved (hA.follows.slide hs) hA.numCircles_eq⟩

/-- A step of paired points is a move of the Gauss diagrams that they realise. -/
theorem Step.virtualStep (h : A.Step B τ) (hA : A.Realises τ G f)
    {f' : Fin H.numArrows × Bool → P} (hB : B.Realises τ H f') : G.VirtualStep H := by
  rcases h with h | ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨q, hq⟩ | ⟨x, y, z, oT, oM, oB, ht⟩
  · exact Or.inl ((hA.of_sameCrossings h).isIso hB)
  · exact Or.inr (Or.inl (hA.isFirstMove_of_kink ht hB))
  · obtain ⟨⟨a, b⟩, rfl⟩ := hA.mem_range t ht.mate_ne
    obtain rfl : b = true := (hA.over_apply a b).symm.trans ht.over_eq
    obtain ⟨⟨a', b'⟩, ha'⟩ := hA.mem_range _ ht.mate_next_ne
    obtain rfl : b' = true := by rw [← hA.over_apply a' b', ha']; exact ht.over_next
    have hp := ht.positive_ne
    have hl := ht.lower
    simp only [← ha', hA.positive_apply, hA.mate_apply, Bool.not_true] at hp hl
    refine Or.inr (Or.inr (Or.inl ⟨a, a', fun h => hp (by rw [h]), hp.symm,
      Or.inl (hA.follows.apply_eq_of_next ha'.symm),
      hl.imp hA.follows.apply_eq_of_next hA.follows.apply_eq_of_next,
      hA.isErasure_of_erases ht.erases (fun c => ?_) hB⟩))
    simp [← ha', hA.mate_apply, hA.follows.injective.eq_iff]
  · obtain ⟨f'', hf''⟩ := hA.exists_of_slideData hq
    exact Or.inl (hf''.isIso hB)
  · obtain ⟨⟨p, b⟩, rfl⟩ := hA.mem_range x ht.mate_x
    obtain rfl : b = true := (hA.over_apply p b).symm.trans ht.over_x
    obtain ⟨⟨q, b⟩, rfl⟩ := hA.mem_range y ht.mate_y
    obtain rfl : b = true := (hA.over_apply q b).symm.trans ht.over_y
    obtain ⟨⟨r, b⟩, rfl⟩ := hA.mem_range z ht.mate_z
    obtain rfl : b = true := (hA.over_apply r b).symm.trans ht.over_z
    have hpq : p ≠ q := fun h => ht.ne_xy (by rw [h])
    have hqr : q ≠ r := fun h => ht.ne_yz (by rw [h])
    have hpr : p ≠ r := fun h => ht.ne_xz (by rw [h])
    set T := G.triangleSwap p q r
    have hTi : Involutive T := G.triangleSwap_involutive hpq hqr hpr
    have hord : ∀ {o : Bool} {u v}, InOrder τ o (f u) (f v) →
        if o then G.next u = v else G.next v = u := fun {o u v} h => by
      cases o
      · rw [InOrder, if_neg Bool.false_ne_true] at h
        rw [if_neg Bool.false_ne_true]; exact hA.follows.apply_eq_of_next h
      · rw [InOrder, if_pos rfl] at h
        rw [if_pos rfl]; exact hA.follows.apply_eq_of_next h
    have hmid := ht.middle
    have hbot := ht.bottom
    have hst := ht.sign_top
    have hsm := ht.sign_middle
    simp only [hA.mate_apply, hA.positive_apply, Bool.not_true] at hmid hbot hst hsm
    have hT : ∀ {K : GaussDiagram}, (G.triangleMoved p q r).IsIso K → G.IsThirdMove K := fun hK =>
      ⟨p, q, r, hpq, hqr, hpr, oT, oM, oB, hord ht.top, hord hmid, hord hbot, hst, hsm, hK⟩
    set s : P → P := ⇑(swap (f (p, true)) (f (q, true)) * swap (A.mate (f (p, true))) (f (r, true)) *
      swap (A.mate (f (q, true))) (A.mate (f (r, true))) : Equiv.Perm P) with hs
    have hsf : s ∘ f = f ∘ T := funext fun v => by
      simp only [hs, comp_apply, hA.mate_apply, Bool.not_true, Equiv.Perm.mul_apply,
        hA.follows.injective.swap_apply, T, GaussDiagram.triangleSwap]
    have hTg : IsFirstReturn G.next T (T * G.next * T : Equiv.Perm _) :=
      ⟨T.injective, fun v => ⟨1, one_pos, by simp [hTi (G.next (T v))],
        fun j hj hj' => absurd hj (by omega)⟩⟩
    have hK : (G.triangleMoved p q r).numCircles = numCircleOrbits τ :=
      (GaussDiagram.IsThirdMove.numCircles_eq (hT (GaussDiagram.isIso_refl _))).symm.trans
        hA.numCircles_eq
    exact Or.inr (Or.inr (Or.inr (hT
      ((hA.moved ht.moved (hsf ▸ hA.follows.comp hTg) hK).isIso hB))))

end PairedPoints

end Canon
