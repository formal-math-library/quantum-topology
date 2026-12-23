import Canon.Lemmas.StateCircles.Basic

/-!
# Counting classes at a bigon

Let an equivalence relation `S` on a finite type be given together with two saturated sets
`KR`, `KT` (unions of classes), a pair of related points `r`, `r'` in `KR`, a pair of related
points `t`, `t'` in `KT` and four more points `p`, `q`, `p'`, `q'` outside both sets.  In the
application `S` describes the curves of a smoothed link diagram with two crossings cut open,
`r`, `t`, `p`, `q` are the four ends at the first crossing and `r'`, `t'`, `p'`, `q'` those at
the second, the two crossings being joined by an arc from `r` to `r'` and an arc from `t` to
`t'`: a bigon.  Closing the two crossings again in the four possible ways by smoothings, or by
letting both strands pass, adds four identifications to `S`, and this file compares the numbers
of classes: `Setoid.card_quotient_bigon`.
-/

namespace Setoid

variable {X : Type*}

/-- A set that contains, with a point, all points related to it. -/
def IsSaturated (S : Setoid X) (K : Set X) : Prop := ∀ x y, S x y → x ∈ K → y ∈ K

theorem IsSaturated.sup_ofPair {S : Setoid X} {K : Set X} (h : S.IsSaturated K) {u v : X}
    (huv : u ∈ K ↔ v ∈ K) : (S ⊔ ofPair u v).IsSaturated K := by
  intro x y hxy hx
  rw [sup_ofPair_rel] at hxy
  rcases hxy with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h x y h1 hx
  · exact h v y h2 (huv.1 (h x u h1 hx))
  · exact h u y h2 (huv.2 (h x v h1 hx))

theorem IsSaturated.not_rel {S : Setoid X} {K : Set X} (h : S.IsSaturated K) {x y : X}
    (hx : x ∈ K) (hy : y ∉ K) : ¬ S x y := fun hxy => hy (h x y hxy hx)

theorem IsSaturated.union {S : Setoid X} {K K' : Set X} (h : S.IsSaturated K)
    (h' : S.IsSaturated K') : S.IsSaturated (K ∪ K') := by
  rintro x y hxy (hx | hx)
  · exact Or.inl (h x y hxy hx)
  · exact Or.inr (h' x y hxy hx)

theorem ofPair_le {T : Setoid X} {u v : X} (h : T u v) : ofPair u v ≤ T :=
  eqvGen_le (by rintro x y ⟨rfl, rfl⟩; exact h)

theorem rel_sup_ofPair (S : Setoid X) (u v : X) : (S ⊔ ofPair u v) u v :=
  (le_sup_right : ofPair u v ≤ _) (ofPair_rel u v)

/-- **Counting classes at a bigon.**  With the four identifications of two smoothings that cut
off the bigon (`r ~ t`, `p ~ q`, `r' ~ t'`, `p' ~ q'`) there is one class more than with a
smoothing that cuts it off at one crossing and the other smoothing at the other crossing, in
either order; and the two smoothings that do not cut off the bigon give as many classes as
letting both strands pass through both crossings. -/
theorem card_quotient_bigon [Finite X] (S : Setoid X) (KR KT : Set X)
    (hKR : S.IsSaturated KR) (hKT : S.IsSaturated KT) (hdisj : ∀ x, x ∈ KR → x ∉ KT)
    {r r' t t' p p' q q' : X} (hr : r ∈ KR) (hr' : r' ∈ KR) (hrr : S r r')
    (ht : t ∈ KT) (ht' : t' ∈ KT) (htt : S t t')
    (hp : p ∉ KR ∧ p ∉ KT) (hp' : p' ∉ KR ∧ p' ∉ KT) (hq : q ∉ KR ∧ q ∉ KT)
    (hq' : q' ∉ KR ∧ q' ∉ KT) :
    Nat.card (Quotient (S ⊔ ofPair r t ⊔ ofPair p q ⊔ ofPair r' t' ⊔ ofPair p' q')) =
        Nat.card (Quotient (S ⊔ ofPair r t ⊔ ofPair p q ⊔ ofPair r' q' ⊔ ofPair p' t')) + 1 ∧
      Nat.card (Quotient (S ⊔ ofPair r q ⊔ ofPair p t ⊔ ofPair r' t' ⊔ ofPair p' q')) =
        Nat.card (Quotient (S ⊔ ofPair r t ⊔ ofPair p q ⊔ ofPair r' q' ⊔ ofPair p' t')) ∧
      Nat.card (Quotient (S ⊔ ofPair r q ⊔ ofPair p t ⊔ ofPair r' q' ⊔ ofPair p' t')) =
        Nat.card (Quotient (S ⊔ ofPair r p ⊔ ofPair t q ⊔ ofPair r' p' ⊔ ofPair t' q')) := by
  -- the relations with the outer identifications only
  set S₁ : Setoid X := S ⊔ ofPair p q ⊔ ofPair p' q' with hS₁
  set S₂ : Setoid X := S ⊔ ofPair p p' ⊔ ofPair q q' with hS₂
  have hrt : r ∉ KT := hdisj r hr
  have hr't : r' ∉ KT := hdisj r' hr'
  have htr : t ∉ KR := fun h => hdisj t h ht
  have ht'r : t' ∉ KR := fun h => hdisj t' h ht'
  have iffF : ∀ {a b : X} {K : Set X}, a ∉ K → b ∉ K → (a ∈ K ↔ b ∈ K) :=
    fun ha hb => ⟨fun h => (ha h).elim, fun h => (hb h).elim⟩
  have iffT : ∀ {a b : X} {K : Set X}, a ∈ K → b ∈ K → (a ∈ K ↔ b ∈ K) :=
    fun ha hb => ⟨fun _ => hb, fun _ => ha⟩
  have sat1R : S₁.IsSaturated KR := (hKR.sup_ofPair (iffF hp.1 hq.1)).sup_ofPair (iffF hp'.1 hq'.1)
  have sat1T : S₁.IsSaturated KT := (hKT.sup_ofPair (iffF hp.2 hq.2)).sup_ofPair (iffF hp'.2 hq'.2)
  have sat2R : S₂.IsSaturated KR := (hKR.sup_ofPair (iffF hp.1 hp'.1)).sup_ofPair (iffF hq.1 hq'.1)
  have sat2T : S₂.IsSaturated KT := (hKT.sup_ofPair (iffF hp.2 hp'.2)).sup_ofPair (iffF hq.2 hq'.2)
  have hS1 : S ≤ S₁ := le_trans le_sup_left le_sup_left
  have hS2 : S ≤ S₂ := le_trans le_sup_left le_sup_left
  have h1pq : S₁ p q := (le_sup_left : S ⊔ ofPair p q ≤ S₁) (rel_sup_ofPair S p q)
  have h1pq' : S₁ p' q' := rel_sup_ofPair _ p' q'
  have h2pp : S₂ p p' := (le_sup_left : S ⊔ ofPair p p' ≤ S₂) (rel_sup_ofPair S p p')
  have h2qq : S₂ q q' := rel_sup_ofPair _ q q'
  -- the five relations in normal form
  have eXX : S ⊔ ofPair r t ⊔ ofPair p q ⊔ ofPair r' t' ⊔ ofPair p' q' = S₁ ⊔ ofPair r t := by
    apply le_antisymm
    · have hT : S₁ ≤ S₁ ⊔ ofPair r t := le_sup_left
      have hrt' : (S₁ ⊔ ofPair r t) r t := rel_sup_ofPair _ r t
      refine sup_le (sup_le (sup_le (sup_le (hS1.trans hT) (ofPair_le hrt'))
        (ofPair_le (hT h1pq))) (ofPair_le ?_)) (ofPair_le (hT h1pq'))
      exact Setoid.trans' _ (hT (hS1 (S.symm' hrr))) (Setoid.trans' _ hrt' (hT (hS1 htt)))
    · set T := S ⊔ ofPair r t ⊔ ofPair p q ⊔ ofPair r' t' ⊔ ofPair p' q' with hT
      have hST : S ≤ T := le_trans (le_trans (le_trans le_sup_left le_sup_left) le_sup_left)
        le_sup_left
      have e1 : T r t := (le_trans (le_trans le_sup_left le_sup_left) le_sup_left :
        S ⊔ ofPair r t ≤ T) (rel_sup_ofPair _ r t)
      have e2 : T p q := (le_trans le_sup_left le_sup_left : S ⊔ ofPair r t ⊔ ofPair p q ≤ T)
        (rel_sup_ofPair _ p q)
      have e4 : T p' q' := rel_sup_ofPair _ p' q'
      exact sup_le (sup_le (sup_le hST (ofPair_le e2)) (ofPair_le e4)) (ofPair_le e1)
  have eXY : S ⊔ ofPair r t ⊔ ofPair p q ⊔ ofPair r' q' ⊔ ofPair p' t' =
      S₁ ⊔ ofPair r t ⊔ ofPair p' t' := by
    apply le_antisymm
    · set U := S₁ ⊔ ofPair r t ⊔ ofPair p' t' with hU
      have hT : S₁ ≤ U := le_trans le_sup_left le_sup_left
      have hrt' : U r t := (le_sup_left : S₁ ⊔ ofPair r t ≤ U) (rel_sup_ofPair _ r t)
      have hpt : U p' t' := rel_sup_ofPair _ p' t'
      refine sup_le (sup_le (sup_le (sup_le (hS1.trans hT) (ofPair_le hrt'))
        (ofPair_le (hT h1pq))) (ofPair_le ?_)) (ofPair_le hpt)
      -- r' ~ r ~ t ~ t' ~ p' ~ q'
      exact Setoid.trans' _ (hT (hS1 (S.symm' hrr))) (Setoid.trans' _ hrt'
        (Setoid.trans' _ (hT (hS1 htt)) (Setoid.trans' _ (Setoid.symm' _ hpt) (hT h1pq'))))
    · set T := S ⊔ ofPair r t ⊔ ofPair p q ⊔ ofPair r' q' ⊔ ofPair p' t' with hT
      have hST : S ≤ T := le_trans (le_trans (le_trans le_sup_left le_sup_left) le_sup_left)
        le_sup_left
      have e1 : T r t := (le_trans (le_trans le_sup_left le_sup_left) le_sup_left :
        S ⊔ ofPair r t ≤ T) (rel_sup_ofPair _ r t)
      have e2 : T p q := (le_trans le_sup_left le_sup_left : S ⊔ ofPair r t ⊔ ofPair p q ≤ T)
        (rel_sup_ofPair _ p q)
      have e3 : T r' q' := (le_sup_left : S ⊔ ofPair r t ⊔ ofPair p q ⊔ ofPair r' q' ≤ T)
        (rel_sup_ofPair _ r' q')
      have e4 : T p' t' := rel_sup_ofPair _ p' t'
      refine sup_le (sup_le (sup_le (sup_le hST (ofPair_le e2)) (ofPair_le ?_)) (ofPair_le e1))
        (ofPair_le e4)
      -- p' ~ t' ~ t ~ r ~ r' ~ q'
      exact Setoid.trans' _ e4 (Setoid.trans' _ (hST (S.symm' htt)) (Setoid.trans' _
        (Setoid.symm' _ e1) (Setoid.trans' _ (hST hrr) e3)))
  have eYX : S ⊔ ofPair r q ⊔ ofPair p t ⊔ ofPair r' t' ⊔ ofPair p' q' =
      S₁ ⊔ ofPair r t ⊔ ofPair p t := by
    apply le_antisymm
    · set U := S₁ ⊔ ofPair r t ⊔ ofPair p t with hU
      have hT : S₁ ≤ U := le_trans le_sup_left le_sup_left
      have hrt' : U r t := (le_sup_left : S₁ ⊔ ofPair r t ≤ U) (rel_sup_ofPair _ r t)
      have hpt : U p t := rel_sup_ofPair _ p t
      refine sup_le (sup_le (sup_le (sup_le (hS1.trans hT) (ofPair_le ?_))
        (ofPair_le hpt)) (ofPair_le ?_)) (ofPair_le (hT h1pq'))
      · -- r ~ t ~ p ~ q
        exact Setoid.trans' _ hrt' (Setoid.trans' _ (Setoid.symm' _ hpt) (hT h1pq))
      · -- r' ~ r ~ t ~ t'
        exact Setoid.trans' _ (hT (hS1 (S.symm' hrr))) (Setoid.trans' _ hrt' (hT (hS1 htt)))
    · set T := S ⊔ ofPair r q ⊔ ofPair p t ⊔ ofPair r' t' ⊔ ofPair p' q' with hT
      have hST : S ≤ T := le_trans (le_trans (le_trans le_sup_left le_sup_left) le_sup_left)
        le_sup_left
      have e1 : T r q := (le_trans (le_trans le_sup_left le_sup_left) le_sup_left :
        S ⊔ ofPair r q ≤ T) (rel_sup_ofPair _ r q)
      have e2 : T p t := (le_trans le_sup_left le_sup_left : S ⊔ ofPair r q ⊔ ofPair p t ≤ T)
        (rel_sup_ofPair _ p t)
      have e3 : T r' t' := (le_sup_left : S ⊔ ofPair r q ⊔ ofPair p t ⊔ ofPair r' t' ≤ T)
        (rel_sup_ofPair _ r' t')
      have e4 : T p' q' := rel_sup_ofPair _ p' q'
      have ert : T r t := Setoid.trans' _ (hST hrr) (Setoid.trans' _ e3 (hST (S.symm' htt)))
      refine sup_le (sup_le (sup_le (sup_le hST (ofPair_le ?_)) (ofPair_le e4)) (ofPair_le ert))
        (ofPair_le e2)
      -- p ~ t ~ r ~ q
      exact Setoid.trans' _ e2 (Setoid.trans' _ (Setoid.symm' _ ert) e1)
  have eYY : S ⊔ ofPair r q ⊔ ofPair p t ⊔ ofPair r' q' ⊔ ofPair p' t' =
      S₂ ⊔ ofPair r q ⊔ ofPair t p := by
    apply le_antisymm
    · set U := S₂ ⊔ ofPair r q ⊔ ofPair t p with hU
      have hT : S₂ ≤ U := le_trans le_sup_left le_sup_left
      have hrq : U r q := (le_sup_left : S₂ ⊔ ofPair r q ≤ U) (rel_sup_ofPair _ r q)
      have htp : U t p := rel_sup_ofPair _ t p
      refine sup_le (sup_le (sup_le (sup_le (hS2.trans hT) (ofPair_le hrq))
        (ofPair_le (Setoid.symm' _ htp))) (ofPair_le ?_)) (ofPair_le ?_)
      · -- r' ~ r ~ q ~ q'
        exact Setoid.trans' _ (hT (hS2 (S.symm' hrr))) (Setoid.trans' _ hrq (hT h2qq))
      · -- p' ~ p ~ t ~ t'
        exact Setoid.trans' _ (hT (Setoid.symm' _ h2pp)) (Setoid.trans' _ (Setoid.symm' _ htp)
          (hT (hS2 htt)))
    · set T := S ⊔ ofPair r q ⊔ ofPair p t ⊔ ofPair r' q' ⊔ ofPair p' t' with hT
      have hST : S ≤ T := le_trans (le_trans (le_trans le_sup_left le_sup_left) le_sup_left)
        le_sup_left
      have e1 : T r q := (le_trans (le_trans le_sup_left le_sup_left) le_sup_left :
        S ⊔ ofPair r q ≤ T) (rel_sup_ofPair _ r q)
      have e2 : T p t := (le_trans le_sup_left le_sup_left : S ⊔ ofPair r q ⊔ ofPair p t ≤ T)
        (rel_sup_ofPair _ p t)
      have e3 : T r' q' := (le_sup_left : S ⊔ ofPair r q ⊔ ofPair p t ⊔ ofPair r' q' ≤ T)
        (rel_sup_ofPair _ r' q')
      have e4 : T p' t' := rel_sup_ofPair _ p' t'
      refine sup_le (sup_le (sup_le (sup_le hST (ofPair_le ?_)) (ofPair_le ?_)) (ofPair_le e1))
        (ofPair_le (Setoid.symm' _ e2))
      · -- p ~ t ~ t' ~ p'
        exact Setoid.trans' _ e2 (Setoid.trans' _ (hST htt) (Setoid.symm' _ e4))
      · -- q ~ r ~ r' ~ q'
        exact Setoid.trans' _ (Setoid.symm' _ e1) (Setoid.trans' _ (hST hrr) e3)
  have ePP : S ⊔ ofPair r p ⊔ ofPair t q ⊔ ofPair r' p' ⊔ ofPair t' q' =
      S₂ ⊔ ofPair r p ⊔ ofPair t q := by
    apply le_antisymm
    · set U := S₂ ⊔ ofPair r p ⊔ ofPair t q with hU
      have hT : S₂ ≤ U := le_trans le_sup_left le_sup_left
      have hrp : U r p := (le_sup_left : S₂ ⊔ ofPair r p ≤ U) (rel_sup_ofPair _ r p)
      have htq : U t q := rel_sup_ofPair _ t q
      refine sup_le (sup_le (sup_le (sup_le (hS2.trans hT) (ofPair_le hrp))
        (ofPair_le htq)) (ofPair_le ?_)) (ofPair_le ?_)
      · -- r' ~ r ~ p ~ p'
        exact Setoid.trans' _ (hT (hS2 (S.symm' hrr))) (Setoid.trans' _ hrp (hT h2pp))
      · -- t' ~ t ~ q ~ q'
        exact Setoid.trans' _ (hT (hS2 (S.symm' htt))) (Setoid.trans' _ htq (hT h2qq))
    · set T := S ⊔ ofPair r p ⊔ ofPair t q ⊔ ofPair r' p' ⊔ ofPair t' q' with hT
      have hST : S ≤ T := le_trans (le_trans (le_trans le_sup_left le_sup_left) le_sup_left)
        le_sup_left
      have e1 : T r p := (le_trans (le_trans le_sup_left le_sup_left) le_sup_left :
        S ⊔ ofPair r p ≤ T) (rel_sup_ofPair _ r p)
      have e2 : T t q := (le_trans le_sup_left le_sup_left : S ⊔ ofPair r p ⊔ ofPair t q ≤ T)
        (rel_sup_ofPair _ t q)
      have e3 : T r' p' := (le_sup_left : S ⊔ ofPair r p ⊔ ofPair t q ⊔ ofPair r' p' ≤ T)
        (rel_sup_ofPair _ r' p')
      have e4 : T t' q' := rel_sup_ofPair _ t' q'
      refine sup_le (sup_le (sup_le (sup_le hST (ofPair_le ?_)) (ofPair_le ?_)) (ofPair_le e1))
        (ofPair_le e2)
      · -- p ~ r ~ r' ~ p'
        exact Setoid.trans' _ (Setoid.symm' _ e1) (Setoid.trans' _ (hST hrr) e3)
      · -- q ~ t ~ t' ~ q'
        exact Setoid.trans' _ (Setoid.symm' _ e2) (Setoid.trans' _ (hST htt) e4)
  -- the counts
  have c1 : Nat.card (Quotient (S₁ ⊔ ofPair r t)) + 1 = Nat.card (Quotient S₁) :=
    card_quotient_sup_ofPair_of_not_rel S₁ (sat1R.not_rel hr htr)
  have satU : (S₁ ⊔ ofPair r t).IsSaturated (KR ∪ KT) :=
    (sat1R.union sat1T).sup_ofPair (iffT (Or.inl hr) (Or.inr ht))
  have c2 : Nat.card (Quotient (S₁ ⊔ ofPair r t ⊔ ofPair p' t')) + 1 =
      Nat.card (Quotient (S₁ ⊔ ofPair r t)) := by
    refine card_quotient_sup_ofPair_of_not_rel _ fun h => ?_
    exact satU.not_rel (Or.inr ht') (fun h' => h'.elim hp'.1 hp'.2) (Setoid.symm' _ h)
  have c3 : Nat.card (Quotient (S₁ ⊔ ofPair r t ⊔ ofPair p t)) + 1 =
      Nat.card (Quotient (S₁ ⊔ ofPair r t)) := by
    refine card_quotient_sup_ofPair_of_not_rel _ fun h => ?_
    exact satU.not_rel (Or.inr ht) (fun h' => h'.elim hp.1 hp.2) (Setoid.symm' _ h)
  have c4 : Nat.card (Quotient (S₂ ⊔ ofPair r q)) + 1 = Nat.card (Quotient S₂) :=
    card_quotient_sup_ofPair_of_not_rel S₂ (sat2R.not_rel hr hq.1)
  have c5 : Nat.card (Quotient (S₂ ⊔ ofPair r q ⊔ ofPair t p)) + 1 =
      Nat.card (Quotient (S₂ ⊔ ofPair r q)) :=
    card_quotient_sup_ofPair_of_not_rel _
      ((sat2T.sup_ofPair (iffF hrt hq.2)).not_rel ht hp.2)
  have c6 : Nat.card (Quotient (S₂ ⊔ ofPair r p)) + 1 = Nat.card (Quotient S₂) :=
    card_quotient_sup_ofPair_of_not_rel S₂ (sat2R.not_rel hr hp.1)
  have c7 : Nat.card (Quotient (S₂ ⊔ ofPair r p ⊔ ofPair t q)) + 1 =
      Nat.card (Quotient (S₂ ⊔ ofPair r p)) :=
    card_quotient_sup_ofPair_of_not_rel _
      ((sat2T.sup_ofPair (iffF hrt hp.2)).not_rel ht hq.2)
  rw [eXX, eXY, eYX, eYY, ePP]
  refine ⟨by omega, by omega, by omega⟩

end Setoid
