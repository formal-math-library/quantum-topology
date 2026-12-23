/-
Classes of linked relations, chains and rims with places put in.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.ChainEnd
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeSide

/-!
# Linked classes

Three comparisons used when a complex is compared with a truncation of it. Links that join the
classes of a finer relation along paths lower the number of classes by one each. The classes of two
involutions are chains, two ends to each, and classes without ends. Places put singly into a rim
keep the cyclic order of the others.

## Main results

* `NormalSurfaces.Knottedness.card_quotient_of_links`: classes counted under links along paths.
* `NormalSurfaces.Knottedness.two_mul_numCircles_of_ends`: classes counted by their ends.
* `PatternedComplex.between_map_iff`: the cyclic order with places put in.
-/

namespace NormalSurfaces.Knottedness

open Equiv Function StateCircles

/-- **Links along paths** lower the classes that meet a set by one each: a class of the finer
relation holds one first end at most, and the second end of a link only first ends of lower
rank. -/
theorem card_quotient_of_links {X I : Type*} [Finite X] [Finite I] (r s : Setoid X) (a b : I → X)
    (rank : I → ℕ) (hsr : s ≤ r) (hlink : ∀ i, r (a i) (b i))
    (hgen : ∀ t : Setoid X, s ≤ t → (∀ i, t (a i) (b i)) → r ≤ t)
    (hinj : ∀ i j, s (a i) (a j) → i = j) (hrank : ∀ i j, s (b i) (a j) → rank j < rank i)
    (W : X → Prop) (hW : ∀ x y, r x y → W x → W y) :
    Nat.card (Quotient (r.comap (Subtype.val : {x // W x} → X))) + Nat.card {i // W (a i)} =
      Nat.card (Quotient (s.comap (Subtype.val : {x // W x} → X))) := by
  classical
  let F : I → Quotient s := (measure rank).wf.fix fun i rec =>
    if h : ∃ j, s (b i) (a j) then rec h.choose (hrank _ _ h.choose_spec) else ⟦b i⟧
  let root : X → Quotient s := fun x => if h : ∃ i, s x (a i) then F h.choose else ⟦x⟧
  have hchoose : ∀ {x i} (h : ∃ j, s x (a j)), s x (a i) → h.choose = i := fun h hi =>
    hinj _ _ (s.trans' (s.symm' h.choose_spec) hi)
  have hF : ∀ i, F i = root (b i) := fun i => by
    change (measure rank).wf.fix _ i = _
    rw [WellFounded.fix_eq]
  have hroot : ∀ {x i}, s x (a i) → root x = F i := fun {x i} h => by
    have h' : ∃ j, s x (a j) := ⟨i, h⟩
    simp only [root, dif_pos h', hchoose h' h]
  have hinv : r ≤ Setoid.ker root := by
    refine hgen _ (fun {x y} h => ?_) fun i => ?_
    · show root x = root y
      by_cases hx : ∃ i, s x (a i)
      · obtain ⟨i, hi⟩ := hx
        rw [hroot hi, hroot (s.trans' (s.symm' h) hi)]
      · have hy : ¬ ∃ i, s y (a i) := fun ⟨i, hi⟩ => hx ⟨i, s.trans' h hi⟩
        simp only [root, dif_neg hx, dif_neg hy]
        exact Quotient.sound h
    · show root (a i) = root (b i)
      rw [hroot (s.refl' _), hF]
  have hex : ∀ n, ∀ i, rank i ≤ n → ∃ y, r (b i) y ∧ ¬ ∃ j, s y (a j) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hi
      by_cases h : ∃ j, s (b i) (a j)
      · obtain ⟨j, hj⟩ := h
        obtain ⟨y, hy, hy'⟩ := ih (rank j) (by have := hrank i j hj; omega) j le_rfl
        exact ⟨y, r.trans' (hsr hj) (r.trans' (hlink j) hy), hy'⟩
      · exact ⟨b i, r.refl' _, h⟩
  let G : Quotient (s.comap (Subtype.val : {x // W x} → X)) →
      Quotient (r.comap (Subtype.val : {x // W x} → X)) ⊕ {i // W (a i)} :=
    Quotient.lift (fun x => if h : ∃ i, s x.1 (a i) then
        Sum.inr ⟨h.choose, hW _ _ (hsr h.choose_spec) x.2⟩ else Sum.inl ⟦x⟧)
      fun x y hxy => by
        by_cases hx : ∃ i, s x.1 (a i)
        · have hy : ∃ i, s y.1 (a i) := ⟨_, s.trans' (s.symm' hxy) hx.choose_spec⟩
          simp only [dif_pos hx, dif_pos hy]
          exact congrArg Sum.inr
            (Subtype.ext (hchoose hy (s.trans' (s.symm' hxy) hx.choose_spec)).symm)
        · have hy : ¬ ∃ i, s y.1 (a i) := fun ⟨i, hi⟩ => hx ⟨i, s.trans' hxy hi⟩
          simp only [dif_neg hx, dif_neg hy]
          exact congrArg Sum.inl (Quotient.sound (hsr hxy))
  rw [← Nat.card_sum]
  refine (Nat.card_congr (Equiv.ofBijective G ⟨?_, ?_⟩)).symm
  · intro u v
    induction u using Quotient.inductionOn with | _ x => ?_
    induction v using Quotient.inductionOn with | _ y => ?_
    intro e
    refine Quotient.sound (show s x.1 y.1 from ?_)
    change dite _ _ _ = dite _ _ _ at e
    by_cases hx : ∃ i, s x.1 (a i)
    · by_cases hy : ∃ i, s y.1 (a i)
      · simp only [dif_pos hx, dif_pos hy, Sum.inr.injEq, Subtype.mk.injEq] at e
        exact s.trans' hx.choose_spec (e ▸ s.symm' hy.choose_spec)
      · simp [dif_pos hx, dif_neg hy] at e
    · by_cases hy : ∃ i, s y.1 (a i)
      · simp [dif_neg hx, dif_pos hy] at e
      · simp only [dif_neg hx, dif_neg hy, Sum.inl.injEq] at e
        have hxy : root x.1 = root y.1 := hinv (Quotient.exact e : (r.comap Subtype.val) x y)
        simp only [root, dif_neg hx, dif_neg hy] at hxy
        exact Quotient.exact hxy
  · rintro (q | i)
    · induction q using Quotient.inductionOn with | _ x => ?_
      obtain ⟨y, hy, hy'⟩ : ∃ y, r x.1 y ∧ ¬ ∃ j, s y (a j) := by
        by_cases hx : ∃ i, s x.1 (a i)
        · obtain ⟨i, hi⟩ := hx
          obtain ⟨y, hy, hy'⟩ := hex (rank i) i le_rfl
          exact ⟨y, r.trans' (hsr hi) (r.trans' (hlink i) hy), hy'⟩
        · exact ⟨x.1, r.refl' _, hx⟩
      refine ⟨⟦⟨y, hW _ _ hy x.2⟩⟧, ?_⟩
      show dite _ _ _ = _
      rw [dif_neg hy']
      exact congrArg Sum.inl (Quotient.sound (r.symm' hy))
    · refine ⟨⟦⟨a i.1, i.2⟩⟧, ?_⟩
      have h : ∃ j, s (a i.1) (a j) := ⟨i.1, s.refl' _⟩
      show dite _ _ _ = _
      rw [dif_pos h]
      exact congrArg Sum.inr (Subtype.ext (hchoose h (s.refl' _)))

/-- **Classes counted by their ends**: twice the classes of two involutions, the first without
fixed point, are the fixed points of the second and twice the classes without one. -/
theorem two_mul_numCircles_of_ends {H : Type*} [Finite H] {f g : Perm H} (hf : ∀ x, f (f x) = x)
    (hf' : ∀ x, f x ≠ x) (hg : ∀ x, g (g x) = x) :
    2 * numCircles f g = Nat.card {x // g x = x} +
      2 * Nat.card (Quotient ((circleSetoid f g).comap
        (Subtype.val : {x // ¬ ∃ y, circleSetoid f g x y ∧ g y = y} → H))) := by
  classical
  set r := circleSetoid f g
  let K : Set H := {x | ∃ y, r x y ∧ g y = y}
  have hK : r.IsSaturated K := fun x y h ⟨z, hz, hz'⟩ => ⟨z, r.trans' (r.symm' h) hz, hz'⟩
  have hends : Nat.card (Quotient (r.comap (Subtype.val : K → H))) =
      Nat.card (Quotient (r.comap (Subtype.val : {x // g x = x} → H))) := by
    rw [Nat.card_congr (Setoid.comapQuotientEquiv _ r),
      Nat.card_congr (Setoid.comapQuotientEquiv _ r)]
    refine Nat.card_congr (Equiv.setCongr (Set.ext fun q => ⟨?_, ?_⟩))
    · rintro ⟨⟨x, y, hxy, hy⟩, rfl⟩
      exact ⟨⟨y, hy⟩, Quotient.sound (r.symm' hxy)⟩
    · rintro ⟨⟨y, hy⟩, rfl⟩
      exact ⟨⟨y, y, r.refl' _, hy⟩, rfl⟩
  let m : Perm {x // g x = x} :=
    Involutive.toPerm (fun x => ⟨chainEnd f g hf hf' hg x.1, apply_chainEnd hf hf' hg x.2⟩)
      fun x => Subtype.ext (chainEnd_chainEnd hf hf' hg x.1)
  have hm : ∀ x, m (m x) = x := fun x => Subtype.ext (chainEnd_chainEnd hf hf' hg x.1)
  have hpairs : Nat.card (Quotient (r.comap (Subtype.val : {x // g x = x} → H))) =
      Nat.card (Quotient (Perm.SameCycle.setoid m)) :=
    Nat.card_congr (Quotient.congr (Equiv.refl _) fun x y => by
      show r x.1 y.1 ↔ m.SameCycle x y
      rw [sameCycle_iff_of_involutive hm]
      refine ⟨fun h => (eq_or_eq_chainEnd hf hf' hg x.2 y.2 h).imp Subtype.ext Subtype.ext, ?_⟩
      rintro (rfl | rfl)
      · exact r.refl' _
      · exact circleSetoid_chainEnd hf hf' hg x.2)
  rw [numCircles, card_quotient_eq_add_of_isSaturated r hK, hends, mul_add, hpairs,
    two_mul_card_cycles_of_involutive hm fun x e =>
      chainEnd_ne hf hf' hg x.2 (congrArg Subtype.val e)]
  rfl

namespace PatternedComplex

variable {C D : PatternedComplex} {cnt : Fin C.size → ℕ} {cnt' : Fin D.size → ℕ}
  {g : Place cnt → Place cnt'}

/-- The walk along a rim reaches the walk along one with places put in, and passes nothing else of
the first. -/
theorem exists_iterate_map (hg : ∀ z, succPlace cnt' (g z) = g (succPlace cnt z) ∨
      succPlace cnt' (g z) ∉ Set.range g ∧
        succPlace cnt' (succPlace cnt' (g z)) = g (succPlace cnt z))
    (x : Place cnt) (k : ℕ) :
    ∃ m, k ≤ m ∧ (succPlace cnt')^[m] (g x) = g ((succPlace cnt)^[k] x) ∧
      ∀ j ≤ m, (succPlace cnt')^[j] (g x) ∈ Set.range g →
        ∃ i ≤ k, (succPlace cnt')^[j] (g x) = g ((succPlace cnt)^[i] x) := by
  induction k with
  | zero => exact ⟨0, le_rfl, rfl, fun j hj _ => ⟨0, le_rfl, by rw [Nat.le_zero.1 hj]; rfl⟩⟩
  | succ k ih =>
    obtain ⟨m, hkm, hm, hall⟩ := ih
    have e : ∀ n, (succPlace cnt')^[n + 1] (g x) =
        succPlace cnt' ((succPlace cnt')^[n] (g x)) := fun n => iterate_succ_apply' _ _ _
    have last : ∀ {M}, (succPlace cnt')^[M] (g x) = g ((succPlace cnt)^[k + 1] x) →
        ∀ j, j = M → ∃ i ≤ k + 1, (succPlace cnt')^[j] (g x) = g ((succPlace cnt)^[i] x) :=
      fun hM j hj => ⟨k + 1, le_rfl, by rw [hj, hM]⟩
    rcases hg ((succPlace cnt)^[k] x) with h | ⟨hout, h⟩
    · have hM : (succPlace cnt')^[m + 1] (g x) = g ((succPlace cnt)^[k + 1] x) := by
        rw [e, hm, h, iterate_succ_apply']
      refine ⟨m + 1, by omega, hM, fun j hj hr => ?_⟩
      by_cases hjm : j ≤ m
      · obtain ⟨i, hi, he⟩ := hall j hjm hr
        exact ⟨i, by omega, he⟩
      · exact last hM j (by omega)
    · have hM : (succPlace cnt')^[m + 2] (g x) = g ((succPlace cnt)^[k + 1] x) := by
        rw [e, e, hm, h, iterate_succ_apply']
      refine ⟨m + 2, by omega, hM, fun j hj hr => ?_⟩
      by_cases hjm : j ≤ m
      · obtain ⟨i, hi, he⟩ := hall j hjm hr
        exact ⟨i, by omega, he⟩
      · by_cases hj1 : j = m + 1
        · rw [hj1, e, hm] at hr
          exact absurd hr hout
        · exact last hM j (by omega)

/-- The walk along a rim with places put in passes the others in their order. -/
theorem exists_map_iterate (hg : ∀ z, succPlace cnt' (g z) = g (succPlace cnt z) ∨
      succPlace cnt' (g z) ∉ Set.range g ∧
        succPlace cnt' (succPlace cnt' (g z)) = g (succPlace cnt z))
    (x : Place cnt) (m : ℕ) :
    ∃ k, ((succPlace cnt')^[m] (g x) = g ((succPlace cnt)^[k] x) ∧ (0 < m → 0 < k) ∨
        (succPlace cnt')^[m] (g x) ∉ Set.range g ∧
          (succPlace cnt')^[m + 1] (g x) = g ((succPlace cnt)^[k + 1] x)) ∧
      ∀ i ≤ k, ∃ j ≤ m, (succPlace cnt')^[j] (g x) = g ((succPlace cnt)^[i] x) := by
  induction m with
  | zero =>
    exact ⟨0, Or.inl ⟨rfl, id⟩, fun i hi => ⟨0, le_rfl, by rw [Nat.le_zero.1 hi]; rfl⟩⟩
  | succ m ih =>
    obtain ⟨k, hk, hall⟩ := ih
    have hall' : ∀ i ≤ k, ∃ j ≤ m + 1, (succPlace cnt')^[j] (g x) =
        g ((succPlace cnt)^[i] x) := fun i hi =>
      let ⟨j, hj, he⟩ := hall i hi
      ⟨j, by omega, he⟩
    have next : ∀ {i}, i ≤ k + 1 →
        (succPlace cnt')^[m + 1] (g x) = g ((succPlace cnt)^[k + 1] x) →
        ∃ j ≤ m + 1, (succPlace cnt')^[j] (g x) = g ((succPlace cnt)^[i] x) := fun {i} hi he => by
      by_cases hik : i ≤ k
      · exact hall' i hik
      · exact ⟨m + 1, le_rfl, by rw [he, show i = k + 1 by omega]⟩
    rcases hk with ⟨hm, -⟩ | ⟨-, hm⟩
    · have e := iterate_succ_apply' (succPlace cnt') m (g x)
      rcases hg ((succPlace cnt)^[k] x) with h | ⟨hout, h⟩
      · have he : (succPlace cnt')^[m + 1] (g x) = g ((succPlace cnt)^[k + 1] x) := by
          rw [e, hm, h, iterate_succ_apply']
        exact ⟨k + 1, Or.inl ⟨he, fun _ => k.succ_pos⟩, fun i hi => next hi he⟩
      · refine ⟨k, Or.inr ⟨by rwa [e, hm], ?_⟩, hall'⟩
        rw [iterate_succ_apply', e, hm, h, iterate_succ_apply']
    · exact ⟨k + 1, Or.inl ⟨hm, fun _ => k.succ_pos⟩, fun i hi => next hi hm⟩

/-- **Places put singly into a rim keep the cyclic order** of the others. -/
theorem between_map_iff (hinj : Injective g)
    (hg : ∀ z, succPlace cnt' (g z) = g (succPlace cnt z) ∨
      succPlace cnt' (g z) ∉ Set.range g ∧
        succPlace cnt' (succPlace cnt' (g z)) = g (succPlace cnt z))
    (x y w : Place cnt) : Between (g x) (g y) (g w) ↔ Between x y w := by
  constructor
  · rintro ⟨m, hm0, hmw, hmy⟩
    obtain ⟨k, hk, hall⟩ := exists_map_iterate hg x m
    rcases hk with ⟨hm, hk0⟩ | ⟨hout, -⟩
    · refine ⟨k, hk0 hm0, hinj (hm.symm.trans hmw), fun i hi hiy => ?_⟩
      obtain ⟨j, hj, he⟩ := hall i hi
      exact hmy j hj (he.trans (congrArg g hiy))
    · exact absurd ⟨w, hmw.symm⟩ hout
  · rintro ⟨k, hk0, hkw, hky⟩
    obtain ⟨m, hkm, hm, hall⟩ := exists_iterate_map hg x k
    refine ⟨m, by omega, hm.trans (congrArg g hkw), fun j hj hjy => ?_⟩
    obtain ⟨i, hi, hie⟩ := hall j hj (hjy ▸ ⟨y, rfl⟩)
    exact hky i hi (hinj (hie.symm.trans hjy))

end PatternedComplex

end NormalSurfaces.Knottedness
