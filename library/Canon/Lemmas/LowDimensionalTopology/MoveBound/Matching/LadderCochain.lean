/-
A function invariant along ladders that counts the corners of the tiles.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Balance
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Cochain
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Tight
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.WindowSides

/-!
# A ladder invariant function on a tight surface

On a tight surface there is a cochain whose sum round every polygon is the number of its corners
away from bigons.  Round a closed path of chords it is, up to a sign, the number of those corners in
the disc that the path cuts off.  When the discs of paths side by side have equally many of them on
the same side, the cochain can be balanced along the strips, and the result is invariant along
ladders while its sums round the tiles stay four.

## Main definitions

* `LowDimensionalTopology.Matching.Sheet.signOf`: the sign of an interior point under an orientation.

## Main results

* `LowDimensionalTopology.Matching.Sheet.Path.sum_chords_eq_card`: the disc of a path.
* `LowDimensionalTopology.Matching.Sheet.IsTight.exists_isLadderInvariant`: **the function**.
-/

namespace LowDimensionalTopology.Matching.Sheet

open Equiv StateCircles FlagSurface NormalSurfaces.Knottedness Finset

variable {n : ℕ} {R : Rim n} (S : Sheet R)

/-- The sign of an interior point: the orientation at it after any level. -/
def signOf (ε : R.Flag S.pts → Bool) (x : Fin n × ℤ) : Bool :=
  if h : x ∈ S.pts then ε (S.flagAt x h 0 true) else false

variable {S} {ε : R.Flag S.pts → Bool}

/-- The orientation at an interior point, by its sign and the side. -/
theorem orientation_flagAt [NeZero n] (hε₁ : ∀ u, ε (R.changeSide S.pts u) = !ε u)
    (hε₂ : ∀ u, R.changePolygon S.pts u ≠ u → ε (R.changePolygon S.pts u) = !ε u)
    {x : Fin n × ℤ} (hx : x ∈ S.pts) (k : ZMod n) (b : Bool) :
    ε (S.flagAt x hx k b) = (if b then S.signOf ε x else !S.signOf ε x) := by
  have hturn : ∀ k b, ε (S.flagAt x hx k (!b)) = !ε (S.flagAt x hx k b) := fun k b => by
    have e : R.changePolygon S.pts (S.flagAt x hx k b) = S.flagAt x hx k (!b) :=
      Subtype.ext (by simp [flagAt, Rim.changePolygon_val, R.meets_inl])
    rw [← e, hε₂ _ fun e' => by
      have := congrArg (fun u : R.Flag S.pts => u.1.2.2) (e.symm.trans e')
      simp [flagAt] at this]
  have hnat : ∀ j : ℕ, ε (S.flagAt x hx (j : ZMod n) true) = S.signOf ε x := fun j => by
    induction j with
    | zero => simp [signOf, hx]
    | succ j ih =>
      rw [Nat.cast_succ, ← Bool.not_false, hturn, ← changeSide_flagAt, hε₁, Bool.not_not, ih]
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, (j : ZMod n) = k := ⟨k.val, ZMod.natCast_zmod_val k⟩
  cases b
  · rw [← Bool.not_true, hturn, hnat]; rfl
  · rw [hnat]; rfl

/-- The sign changes along the chords. -/
theorem signOf_mate [NeZero n] (hε₀ : ∀ u, ε (S.changeEnd u) = !ε u)
    (hε₁ : ∀ u, ε (R.changeSide S.pts u) = !ε u)
    (hε₂ : ∀ u, R.changePolygon S.pts u ≠ u → ε (R.changePolygon S.pts u) = !ε u)
    (k : ZMod n) (x : Fin n × ℤ) (hx : x ∈ S.pts) (y : Fin n × ℤ)
    (e : S.mate k (.inl x) = .inl y) : S.signOf ε y = !S.signOf ε x := by
  have hy : y ∈ S.pts := (R.inl_mem_levelPts S.pts k).1
    (e ▸ S.mate_mem k _ ((R.inl_mem_levelPts S.pts k).2 hx))
  have e' : S.changeEnd (S.flagAt x hx k true) = S.flagAt y hy k true :=
    Subtype.ext (by simp [flagAt, changeEnd_val, e])
  have := hε₀ (S.flagAt x hx k true)
  rwa [e', orientation_flagAt hε₁ hε₂, orientation_flagAt hε₁ hε₂, if_pos rfl, if_pos rfl] at this

/-- The flags of a polygon of one orientation are the iterates of the turn. -/
theorem exists_iterate_of_circle [NeZero n] (hε₀ : ∀ u, ε (S.changeEnd u) = !ε u)
    (hε₁ : ∀ u, ε (R.changeSide S.pts u) = !ε u) {φ ψ : R.Flag S.pts}
    (h : circleSetoid S.changeEnd (R.changeSide S.pts) φ ψ) (he : ε ψ = ε φ) :
    ∃ j : ℕ, (fun u => S.changeEnd (R.changeSide S.pts u))^[j] φ = ψ := by
  have hb := S.isBorderedSurface
  have hkeep : ∀ (j : ℕ) u, ε (((R.changeSide S.pts * S.changeEnd) ^ j) u) = ε u := by
    intro j u
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', Perm.mul_apply, Perm.mul_apply, hε₁, hε₀, Bool.not_not, ih]
  rcases (circleSetoid_iff_sameCycle hb.invol₀ hb.invol₁ φ ψ).1 h with e | e
  · obtain ⟨j, hj⟩ := e.symm.exists_nat_pow_eq
    refine ⟨j, ?_⟩
    rw [← hj]
    clear hj he h e
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply, pow_succ', Perm.mul_apply, Perm.mul_apply, hb.invol₁,
        hb.invol₀, ih]
  · obtain ⟨j, hj⟩ := e.exists_nat_pow_eq
    rw [← hj, hkeep, hε₀] at he
    exact absurd he (Bool.not_ne_self _)

variable [Fintype (R.Flag S.pts)] [NeZero n]

open scoped Classical in
/-- **The sum of a cochain along a path** is the number of corners in the disc that it cuts off, up
to the signs of its first point and of the sector there. -/
theorem Path.sum_chords_eq_card (hε₀ : ∀ u, ε (S.changeEnd u) = !ε u)
    (hε₁ : ∀ u, ε (R.changeSide S.pts u) = !ε u)
    (hε₂ : ∀ u, R.changePolygon S.pts u ≠ u → ε (R.changePolygon S.pts u) = !ε u)
    {c : R.Flag S.pts → ℤ} (hc : IsCochain S.changeEnd (R.changePolygon S.pts) c)
    (hv : ∀ φ, polygonSum S.changeEnd (R.changeSide S.pts) ε c φ =
      (univ.filter fun ψ => circleSetoid S.changeEnd (R.changeSide S.pts) φ ψ ∧ ε ψ = true ∧
        ¬ S.InBigon ψ).card)
    {m : ℕ} (P : S.Path m) {K : Set (R.Flag S.pts)}
    (hK : IsPiece S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts)
      S.isBorderedSurface.invol₂ K)
    (hfr : ∀ x, ¬ (x ∈ K ↔ R.changePolygon S.pts x ∈ K) ↔ x ∈ P.flags) :
    ∑ i, c (S.flagAt (P.pt i) (P.pt_mem i) (P.level i) true) =
      cond (S.signOf ε (P.pt 0) == decide (S.flagAt (P.pt 0) (P.pt_mem 0) (P.level 0) true ∈ K))
        1 (-1) * ((univ.filter fun x => x ∈ K ∧ ε x = true ∧ ¬ S.InBigon x).card : ℤ) := by
  have hb := S.isBorderedSurface
  set s₀ := circleSetoid S.changeEnd (R.changeSide S.pts)
  have hKs : ∀ u v, s₀ u v → (u ∈ K ↔ v ∈ K) := by
    have hle : s₀ ≤ Setoid.ker (· ∈ K) :=
      circleSetoid_le (fun u => propext (hK.mem₀ u).symm) fun u => propext (hK.mem₁ u).symm
    exact fun u v h => Iff.of_eq (hle h)
  -- the corners in the piece are the sum over it
  have hcard : ((univ.filter fun x => x ∈ K ∧ ε x = true ∧ ¬ S.InBigon x).card : ℤ) =
      ∑ x ∈ K.toFinset with ε x = true, c x := by
    have := Fintype.ofFinite (Quotient s₀)
    rw [← sum_fiberwise (K.toFinset.filter fun x => ε x = true) (Quotient.mk s₀),
      card_eq_sum_card_fiberwise (f := Quotient.mk s₀) fun _ _ => mem_univ _, Nat.cast_sum]
    refine sum_congr rfl fun q _ => ?_
    obtain ⟨φ, rfl⟩ := Quotient.exists_rep q
    have hcls : ∀ x, Quotient.mk s₀ x = Quotient.mk s₀ φ ↔ s₀ φ x := fun x =>
      ⟨fun e => Setoid.symm' _ (Quotient.exact e), fun e => Quotient.sound (Setoid.symm' _ e)⟩
    by_cases hφ : φ ∈ K
    · rw [show (K.toFinset.filter fun x => ε x = true).filter (fun x => Quotient.mk s₀ x = ⟦φ⟧) =
          univ.filter fun x => s₀ φ x ∧ ε x = true by
        ext x
        simp only [mem_filter, Set.mem_toFinset, mem_univ, true_and, hcls]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨(hKs φ x h.1).1 hφ, h.2⟩, h.1⟩⟩]
      refine Eq.trans ?_ (hv φ).symm
      congr 2
      ext x
      simp only [mem_filter, mem_univ, true_and, hcls]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨(hKs φ x h.1).1 hφ, h.2⟩, h.1⟩⟩
    · rw [filter_eq_empty_iff.2 fun x hx e => hφ ((hKs φ x ((hcls x).1 e)).2 (by
        simp only [mem_filter] at hx; exact hx.2.1)),
        filter_eq_empty_iff.2 fun x hx e => hφ ((hKs φ x ((hcls x).1 e)).2 (by
          simp only [mem_filter, Set.mem_toFinset] at hx; exact hx.1))]
      simp
  rw [hcard, sum_eq_sum_frontier hb hε₀ hε₂ hc fun φ => by simpa using hK.mem₀ φ]
  -- the sector of the piece at each point
  let b : Fin (m + 2) → Bool := fun i =>
    decide (S.flagAt (P.pt i) (P.pt_mem i) (P.level i) true ∈ K)
  have hpoly : ∀ i b', R.changePolygon S.pts (S.flagAt (P.pt i) (P.pt_mem i) (P.level i) b') =
      S.flagAt (P.pt i) (P.pt_mem i) (P.level i) (!b') := fun i b' =>
    Subtype.ext (by simp [flagAt, Rim.changePolygon_val, R.meets_inl])
  have hfl : ∀ i, S.flagAt (P.pt i) (P.pt_mem i) (P.level i) true ∈ P.flags := fun i =>
    ⟨i, rfl, Or.inl rfl⟩
  have hside : ∀ i b', S.flagAt (P.pt i) (P.pt_mem i) (P.level i) b' ∈ K ↔ b' = b i := by
    intro i b'
    have := (hfr _).2 (hfl i)
    rw [hpoly] at this
    simp only [b]
    cases b'
    · rw [Bool.not_true] at this
      by_cases h : S.flagAt (P.pt i) (P.pt_mem i) (P.level i) true ∈ K
      · rw [decide_eq_true h]
        exact iff_of_false (fun e => this (iff_of_true h e)) Bool.false_ne_true
      · rw [decide_eq_false h]
        exact iff_of_true (not_not.1 fun e => this (iff_of_false h e)) rfl
    · exact ⟨fun h => (decide_eq_true h).symm, fun h => of_decide_eq_true h.symm⟩
  set s := S.signOf ε (P.pt 0) == b 0
  have hs : ∀ i, (S.signOf ε (P.pt i) == b i) = s := by
    refine Fin.induction rfl fun i ih => ?_
    rw [← ih, ← Fin.coeSucc_eq_succ,
      signOf_mate hε₀ hε₁ hε₂ _ _ (P.pt_mem _) _ (P.mate_pt i.castSucc)]
    have : b (i.castSucc + 1) = !b i.castSucc := by
      simp only [b]
      rw [decide_eq_decide.2 (P.mem_next_iff hK hfr i.castSucc), decide_not]
    rw [this]
    cases S.signOf ε (P.pt i.castSucc) <;> cases b i.castSucc <;> rfl
  -- the positive flag of the piece at each chord
  let x : Fin (m + 2) → R.Flag S.pts := fun i =>
    S.flagAt (P.pt i) (P.pt_mem i) (P.level i) (b i)
  have hεx : ∀ i, ε (x i) = s := fun i => by
    rw [orientation_flagAt hε₁ hε₂, ← hs i]
    cases b i <;> cases S.signOf ε (P.pt i) <;> rfl
  have hxK : ∀ i, x i ∈ K := fun i => (hside i _).2 rfl
  have hxfr : ∀ i, R.changePolygon S.pts (x i) ∉ K := fun i => by
    rw [hpoly, hside]; cases b i <;> simp
  let φ : Fin (m + 2) → R.Flag S.pts := fun i => if s then x i else S.changeEnd (x i)
  have hcx : ∀ i, c (φ i) =
      cond s 1 (-1) * c (S.flagAt (P.pt i) (P.pt_mem i) (P.level i) true) := fun i => by
    have e : c (x i) = c (S.flagAt (P.pt i) (P.pt_mem i) (P.level i) true) := by
      cases h : b i
      · simp only [x, h]
        rw [← hc.apply₂, hpoly, Bool.not_false]
      · simp only [x, h]
    cases h : s <;> simp [φ, h, hc.apply₀, e]
  have himage : (K.toFinset.filter fun u => ε u = true ∧
      (R.changePolygon S.pts u ∉ K.toFinset ∨ R.changePolygon S.pts u = u)) = univ.image φ := by
    ext u
    simp only [mem_filter, Set.mem_toFinset, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨huK, hεu, hu⟩
      have hu' : R.changePolygon S.pts u ∉ K := hu.resolve_right (hK.interior u huK)
      obtain ⟨i, hlev, hp⟩ := (hfr u).1 fun e => hu' (e.1 huK)
      obtain ⟨⟨k, p, b'⟩, hmem⟩ := u
      dsimp only at hlev hp
      subst hlev
      refine ⟨i, ?_⟩
      rcases hp with rfl | rfl
      · obtain rfl : b' = b i := (hside i b').1 huK
        have := hεx i
        rw [show x i = ⟨(P.level i, .inl (P.pt i), b i), hmem⟩ from rfl, hεu] at this
        simp only [φ, ← this, if_true]
        rfl
      · have e : (⟨(P.level i, .inl (P.pt (i + 1)), b'), hmem⟩ : R.Flag S.pts) =
            S.changeEnd (S.flagAt (P.pt i) (P.pt_mem i) (P.level i) b') :=
          Subtype.ext (by simp [flagAt, changeEnd_val, P.mate_pt])
        rw [e, hK.mem₀, hside] at huK
        subst huK
        rw [e, hε₀, show S.flagAt _ _ _ (b i) = x i from rfl, hεx] at hεu
        have : s = false := by simpa using hεu
        simp only [φ, this, Bool.false_eq_true, if_false]
        exact e.symm
    · rintro ⟨i, rfl⟩
      cases h : s <;> simp only [φ, h, Bool.false_eq_true, if_false, if_true]
      · refine ⟨(hK.mem₀ _).2 (hxK i), by rw [hε₀, hεx, h]; rfl, Or.inl ?_⟩
        rw [← hb.comm, hK.mem₀]
        exact hxfr i
      · exact ⟨hxK i, (hεx i).trans h, Or.inl (hxfr i)⟩
  have hinj : Function.Injective φ := fun i j e => by
    have e' : x i = x j := by
      cases h : s <;> simp only [φ, h, Bool.false_eq_true, if_false, if_true] at e
      · exact S.changeEnd.injective e
      · exact e
    exact P.pt_injective (Sum.inl_injective (congrArg (fun u : R.Flag S.pts => u.1.2.1) e'))
  rw [himage, sum_image hinj.injOn, sum_congr rfl fun i _ => hcx i, ← mul_sum]
  cases s <;> simp

/-- **A function invariant along ladders with the sum four round the tiles.** -/
theorem IsTight.exists_isLadderInvariant (hS : S.IsTight) (hε₀ : ∀ u, ε (S.changeEnd u) = !ε u)
    (hε₁ : ∀ u, ε (R.changeSide S.pts u) = !ε u)
    (hε₂ : ∀ u, R.changePolygon S.pts u ≠ u → ε (R.changePolygon S.pts u) = !ε u)
    (hdisc : ∀ (m : ℕ) (P Q : S.Path m) (A B : Set (R.Flag S.pts))
      (hA : IsPiece S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts)
        S.isBorderedSurface.invol₂ A)
      (hB : IsPiece S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts)
        S.isBorderedSurface.invol₂ B),
      (∀ x, ¬ (x ∈ A ↔ R.changePolygon S.pts x ∈ A) ↔ x ∈ P.flags) →
      (∀ x, ¬ (x ∈ B ↔ R.changePolygon S.pts x ∈ B) ↔ x ∈ Q.flags) →
      FlagSurface.IsConnected (S.changeEnd.subtypePerm hA.mem₀)
        ((R.changeSide S.pts).subtypePerm hA.mem₁)
        ((cutPerm _ S.isBorderedSurface.invol₂ A).subtypePerm (cutPerm_mem_iff _)) →
      FlagSurface.IsConnected (S.changeEnd.subtypePerm hB.mem₀)
        ((R.changeSide S.pts).subtypePerm hB.mem₁)
        ((cutPerm _ S.isBorderedSurface.invol₂ B).subtypePerm (cutPerm_mem_iff _)) →
      eulerChar (S.changeEnd.subtypePerm hA.mem₀) ((R.changeSide S.pts).subtypePerm hA.mem₁)
        ((cutPerm _ S.isBorderedSurface.invol₂ A).subtypePerm (cutPerm_mem_iff _)) = 1 →
      eulerChar (S.changeEnd.subtypePerm hB.mem₀) ((R.changeSide S.pts).subtypePerm hB.mem₁)
        ((cutPerm _ S.isBorderedSurface.invol₂ B).subtypePerm (cutPerm_mem_iff _)) = 1 →
      P.IsBeside Q →
      ((∀ i, S.signOf ε (Q.pt i) = S.signOf ε (P.pt i)) ∨ ∀ i j, P.pt i ≠ Q.pt j) →
      (S.flagAt (P.pt 0) (P.pt_mem 0) (P.level 0) true ∈ A ↔
          S.flagAt (Q.pt 0) (Q.pt_mem 0) (Q.level 0) true ∈ B) ∧
        Nat.card {x // x ∈ A ∧ ¬ S.InBigon x} = Nat.card {x // x ∈ B ∧ ¬ S.InBigon x}) :
    ∃ f, S.IsLadderInvariant ε f ∧
      ∀ u : S.Saddle, S.polyTurn^[4] u = u → ε u.1 = true → S.tileSum f u = 4 := by
  classical
  have hb := S.isBorderedSurface
  obtain ⟨φ₀, -, hφ₀⟩ := S.exists_boundary_flag ⟨0, NeZero.pos n⟩
  have hinvE : ∀ φ ψ, circleSetoid S.changeEnd (R.changeSide S.pts) φ ψ →
      (S.InBigon φ ↔ S.InBigon ψ) := by
    have hle : circleSetoid S.changeEnd (R.changeSide S.pts) ≤ Setoid.ker S.InBigon :=
      circleSetoid_le (fun u => propext (S.inBigon_changeEnd u).symm)
        fun u => propext (S.inBigon_changeSide u).symm
    exact fun φ ψ h => Iff.of_eq (hle h)
  obtain ⟨c, hc, hv⟩ := exists_cochain_polygonSum hb hS.isConnected hφ₀ hε₀ hε₂
    (fun φ => ((univ.filter fun ψ => circleSetoid S.changeEnd (R.changeSide S.pts) φ ψ ∧
      ε ψ = true ∧ ¬ S.InBigon ψ).card : ℤ)) fun φ ψ h => by
    simp only [Nat.cast_inj]
    congr 1
    exact filter_congr fun χ _ => and_congr_left' ⟨Setoid.trans' _ (Setoid.symm' _ h),
      Setoid.trans' _ h⟩
  set σ := S.signOf ε
  have hσ := signOf_mate hε₀ hε₁ hε₂
  let H : ZMod n → Fin n × ℤ → ℤ := fun k x =>
    if hx : x ∈ S.pts then c (S.flagAt x hx k true) else 0
  have hH : ∀ k, ∀ x ∈ S.pts, ∀ y, S.mate k (.inl x) = .inl y → H k y = -H k x := by
    intro k x hx y e
    have hy : y ∈ S.pts := (R.inl_mem_levelPts S.pts k).1
      (e ▸ S.mate_mem k _ ((R.inl_mem_levelPts S.pts k).2 hx))
    have e' : S.changeEnd (S.flagAt x hx k true) = S.flagAt y hy k true :=
      Subtype.ext (by simp [flagAt, changeEnd_val, e])
    simp only [H, dif_pos hx, dif_pos hy]
    rw [← e', hc.apply₀]
  -- half of the corners of a piece have the orientation
  have hhalf : ∀ K : Set (R.Flag S.pts), (∀ u, S.changeEnd u ∈ K ↔ u ∈ K) →
      Nat.card {x // x ∈ K ∧ ¬ S.InBigon x} =
        2 * (univ.filter fun x => x ∈ K ∧ ε x = true ∧ ¬ S.InBigon x).card := fun K hK => by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
      ← card_filter_add_card_filter_not (s := univ.filter fun x => x ∈ K ∧ ¬ S.InBigon x)
        (fun x => ε x = true), two_mul, filter_filter, filter_filter]
    congr 1
    · congr 1; exact filter_congr fun x _ => by tauto
    · refine card_bij' (fun x _ => S.changeEnd x) (fun x _ => S.changeEnd x) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [mem_filter, mem_univ, true_and, hK, inBigon_changeEnd, hε₀] at hx ⊢
        simpa [Bool.eq_false_of_not_eq_true hx.2] using hx.1
      · intro x hx
        simp only [mem_filter, mem_univ, true_and, hK, inBigon_changeEnd, hε₀] at hx ⊢
        simpa [hx.2.1] using ⟨hx.1, hx.2.2⟩
      · exact fun x _ => hb.invol₀ x
      · exact fun x _ => hb.invol₀ x
  -- paths side by side
  have hΦ : ∀ (m : ℕ) (P Q : S.Path m), P.IsBeside Q →
      (cond (σ (P.pt 0)) 1 (-1)) * ∑ i, H (P.level i) (P.pt i) =
        (cond (σ (Q.pt 0)) 1 (-1)) * ∑ i, H (Q.level i) (Q.pt i) := by
    intro m P Q hPQ
    obtain ⟨A, hA, hAf, hAc, hAχ⟩ := P.exists_piece hS.isMinimal.1 hS.isConnected
    obtain ⟨B, hB, hBf, hBc, hBχ⟩ := Q.exists_piece hS.isMinimal.1 hS.isConnected
    have hsame : (∀ i, σ (Q.pt i) = σ (P.pt i)) ∨ ∀ i j, P.pt i ≠ Q.pt j := by
      by_cases h0 : σ (Q.pt 0) = σ (P.pt 0)
      · refine Or.inl (Fin.induction h0 fun i ih => ?_)
        rw [← Fin.coeSucc_eq_succ]
        exact (hσ _ _ (Q.pt_mem _) _ (Q.mate_pt _)).trans
          ((congrArg not ih).trans (hσ _ _ (P.pt_mem _) _ (P.mate_pt _)).symm)
      · refine Or.inr (hPQ.pt_ne hS.isMinimal.1 hS.isConnected hS.noGapChord hσ 0 ?_)
        exact (Bool.eq_not_of_ne h0)
    obtain ⟨hsec, hn⟩ := hdisc m P Q A B hA hB hAf hBf hAc hBc hAχ hBχ hPQ hsame
    rw [hhalf A hA.mem₀, hhalf B hB.mem₀] at hn
    have e₁ := P.sum_chords_eq_card hε₀ hε₁ hε₂ hc hv hA hAf
    have e₂ := Q.sum_chords_eq_card hε₀ hε₁ hε₂ hc hv hB hBf
    simp only [H, dif_pos (P.pt_mem _), dif_pos (Q.pt_mem _)]
    rw [e₁, e₂, show (univ.filter fun x => x ∈ A ∧ ε x = true ∧ ¬ S.InBigon x).card =
      (univ.filter fun x => x ∈ B ∧ ε x = true ∧ ¬ S.InBigon x).card by omega,
      decide_eq_decide.2 hsec, ← mul_assoc, ← mul_assoc]
    congr 1
    simp only [σ]
    cases S.signOf ε (P.pt 0) <;> cases S.signOf ε (Q.pt 0) <;>
      cases decide (S.flagAt (Q.pt 0) (Q.pt_mem 0) (Q.level 0) true ∈ B) <;> rfl
  obtain ⟨q, hq⟩ := exists_balancing hS.noGapChord hσ H hH hΦ
  let Q : R.Flag S.pts → ℤ := fun u => Sum.elim q (fun _ => 0) u.1.2.1
  have hQside : ∀ u, Q (R.changeSide S.pts u) = Q u := by
    rintro ⟨⟨k, p, b⟩, hu⟩
    cases b <;> rcases p with p | p <;> rfl
  have hQpoly : ∀ u, Q (R.changePolygon S.pts u) = Q u := fun u => by
    simp only [Q, Rim.changePolygon_val]
    split <;> rfl
  let f : R.Flag S.pts → ℤ := fun u => c u + (Q u - Q (S.changeEnd u))
  have hT : ∀ u, Q (S.changeEnd (S.changeEnd (R.changeSide S.pts u))) = Q u := fun u => by
    rw [hb.invol₀, hQside]
  have horbit : ∀ {u : R.Flag S.pts} (j : ℕ), ε u = true →
      ε ((fun v => S.changeEnd (R.changeSide S.pts v))^[j] u) = true ∧
      circleSetoid S.changeEnd (R.changeSide S.pts) u
        ((fun v => S.changeEnd (R.changeSide S.pts v))^[j] u) := fun {u} j hu => by
    induction j with
    | zero => exact ⟨hu, Setoid.refl' _ _⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨by rw [hε₀, hε₁, ih.1]; rfl, Setoid.trans' _ ih.2
        (Setoid.trans' _ (circleSetoid_right _ _ _) (circleSetoid_left _ _ _))⟩
  refine ⟨f, ⟨fun u => ?_, fun u => ?_, fun u hu => ?_, fun u v hu hu' hal hs hεv => ?_⟩,
    fun u h4 hεu => ?_⟩
  · simp only [f, hc.apply₀, hb.invol₀]
    ring
  · simp only [f, hc.apply₂, hQpoly, hb.comm]
  · -- two chords across a bigon
    suffices hcu : c (R.changeSide S.pts u) = c u by
      simp only [f, hcu, hQside]
      rw [show S.changeEnd (R.changeSide S.pts u) = R.changeSide S.pts (S.changeEnd u) from hu,
        hQside]
    wlog hεu : ε u = true generalizing u
    · have hεs : ε (R.changeSide S.pts u) = true := by
        rw [hε₁, Bool.eq_false_of_not_eq_true hεu]; rfl
      have := this (R.changeSide S.pts u) ((inBigon_changeSide u).2 hu) hεs
      rwa [hb.invol₁, eq_comm] at this
    set T : R.Flag S.pts → R.Flag S.pts := fun v => S.changeEnd (R.changeSide S.pts v)
    have hne : T u ≠ u := fun e => by
      have := congrArg (fun v : R.Flag S.pts => v.1.2.2) e
      simp [T, changeEnd_val, changeSide_fst] at this
    have hTT : T (T u) = u := by
      simp only [T]
      rw [show S.changeEnd (R.changeSide S.pts u) = R.changeSide S.pts (S.changeEnd u) from hu,
        hb.invol₁, hb.invol₀]
    have hset : (univ.filter fun ψ =>
        circleSetoid S.changeEnd (R.changeSide S.pts) u ψ ∧ ε ψ = true) = {u, T u} := by
      ext ψ
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h, he⟩
        obtain ⟨j, rfl⟩ := exists_iterate_of_circle hε₀ hε₁ h (he.trans hεu.symm)
        induction j with
        | zero => exact Or.inl rfl
        | succ j ih =>
          rw [Function.iterate_succ_apply']
          rcases ih ((horbit j hεu).2) (horbit j hεu).1 with e | e <;> rw [e]
          · exact Or.inr rfl
          · exact Or.inl hTT
      · rintro (rfl | rfl)
        exacts [(horbit 0 hεu).symm, (horbit 1 hεu).symm]
    have := hv u
    rw [filter_eq_empty_iff.2 fun ψ _ h => h.2.2 ((hinvE u ψ h.1).1 hu), card_empty,
      Nat.cast_zero, polygonSum, hset, sum_pair hne.symm] at this
    simp only [T, hc.apply₀] at this
    omega
  · -- parallel chords
    obtain ⟨x, hx⟩ := hu
    obtain ⟨y, hy⟩ := hu'
    obtain ⟨⟨k, p, b⟩, hmem⟩ := u
    obtain ⟨⟨k', p', b'⟩, hmem'⟩ := v
    obtain rfl : p = .inl x := hx
    obtain ⟨rfl, rfl, hsite⟩ : k' = k ∧ b' = b ∧ site p' = site (Sum.inl x : Point n) := hal
    obtain ⟨i, rfl⟩ := site_eq_inl_iff.1 hsite
    have hy' : S.mate k' (.inl x) = .inl y := hy
    have hxm : x ∈ S.pts := (R.inl_mem_levelPts S.pts k').1 hmem.1
    have hxm' : (x.1, i) ∈ S.pts := (R.inl_mem_levelPts S.pts k').1 hmem'.1
    obtain ⟨i', hi'⟩ := site_eq_inl_iff.1
      (show site (S.mate k' (.inl (x.1, i))) = site (Sum.inl y : Point n) by
        simp only [endSite, changeEnd_val] at hs
        rw [hs, hy'])
    have hσv : σ (x.1, i) = σ x := by
      rw [show (⟨(k', .inl (x.1, i), b'), hmem'⟩ : R.Flag S.pts) =
          S.flagAt (x.1, i) hxm' k' b' from rfl,
        show (⟨(k', .inl x, b'), hmem⟩ : R.Flag S.pts) = S.flagAt x hxm k' b' from rfl,
        orientation_flagAt hε₁ hε₂, orientation_flagAt hε₁ hε₂] at hεv
      cases b' <;> simpa using hεv
    have key := hq k' x hxm (x.1, i) hxm' rfl hσv y (y.1, i') hy' hi' rfl
    have hcb : ∀ z (hz : z ∈ S.pts), c (S.flagAt z hz k' b') = H k' z := fun z hz => by
      simp only [H, dif_pos hz]
      cases b'
      · rw [← hc.apply₂]
        congr 1
        exact Subtype.ext (by simp [flagAt, Rim.changePolygon_val, R.meets_inl])
      · rfl
    have hu₁ := hcb x hxm
    have hv₁ := hcb (x.1, i) hxm'
    simp only [f, Q, changeEnd_val, hy', hi', Sum.elim_inl]
    simp only [flagAt] at hu₁ hv₁
    omega
  · -- a tile
    set T : R.Flag S.pts → R.Flag S.pts := fun v => S.changeEnd (R.changeSide S.pts v)
    have h4' : T (T (T (T u.1))) = u.1 := congrArg Subtype.val h4
    have hT1 : ∀ v, T v ≠ v := fun v e => by
      have := congrArg (fun v : R.Flag S.pts => v.1.2.2) e
      simp [T, changeEnd_val, changeSide_fst] at this
    have hinj : Function.Injective T := fun a a' e =>
      (R.changeSide S.pts).injective (S.changeEnd.injective e)
    have h₂ : T (T u.1) ≠ u.1 := fun e => u.2 (by
      simp only [T] at e
      have := congrArg (fun v => R.changeSide S.pts (S.changeEnd v)) e
      simp only [hb.invol₀, hb.invol₁] at this
      exact this)
    have hset : (univ.filter fun ψ =>
        circleSetoid S.changeEnd (R.changeSide S.pts) u.1 ψ ∧ ε ψ = true) =
          {u.1, T u.1, T (T u.1), T (T (T u.1))} := by
      ext ψ
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h, he⟩
        obtain ⟨j, rfl⟩ := exists_iterate_of_circle hε₀ hε₁ h (he.trans hεu.symm)
        induction j with
        | zero => exact Or.inl rfl
        | succ j ih =>
          rw [Function.iterate_succ_apply']
          rcases ih ((horbit j hεu).2) (horbit j hεu).1 with e | e | e | e <;> rw [e]
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact Or.inl h4'
      · rintro (rfl | rfl | rfl | rfl)
        exacts [(horbit 0 hεu).symm, (horbit 1 hεu).symm, (horbit 2 hεu).symm,
          (horbit 3 hεu).symm]
    have d₁ : u.1 ∉ ({T u.1, T (T u.1), T (T (T u.1))} : Finset (R.Flag S.pts)) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨(hT1 _).symm, h₂.symm, fun e => hT1 u.1 ((congrArg T e).trans h4')⟩
    have d₂ : T u.1 ∉ ({T (T u.1), T (T (T u.1))} : Finset (R.Flag S.pts)) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨(hT1 _).symm, fun e => h₂ (hinj e).symm⟩
    have d₃ : T (T u.1) ∉ ({T (T (T u.1))} : Finset (R.Flag S.pts)) := by
      simp only [mem_singleton]
      exact (hT1 _).symm
    have := hv u.1
    rw [show (univ.filter fun ψ => circleSetoid S.changeEnd (R.changeSide S.pts) u.1 ψ ∧
        ε ψ = true ∧ ¬ S.InBigon ψ) = univ.filter fun ψ =>
          circleSetoid S.changeEnd (R.changeSide S.pts) u.1 ψ ∧ ε ψ = true from
      filter_congr fun ψ _ => and_congr_right fun h =>
        and_iff_left fun e => u.2 ((hinvE _ _ h).2 e),
      polygonSum, hset, sum_insert d₁, sum_insert d₂, sum_insert d₃, sum_singleton,
      card_insert_of_notMem d₁, card_insert_of_notMem d₂, card_insert_of_notMem d₃,
      card_singleton] at this
    show f u.1 + f (T u.1) + f (T (T u.1)) + f (T (T (T u.1))) = 4
    have e₁ := hT u.1
    have e₂ := hT (T u.1)
    have e₃ := hT (T (T u.1))
    have e₄ := hT (T (T (T u.1)))
    change Q (S.changeEnd (T (T (T (T u.1))))) = _ at e₄
    rw [h4'] at e₄
    change Q (S.changeEnd (T u.1)) = _ at e₁
    change Q (S.changeEnd (T (T u.1))) = _ at e₂
    change Q (S.changeEnd (T (T (T u.1)))) = _ at e₃
    simp only [f]
    push_cast at this
    omega

end LowDimensionalTopology.Matching.Sheet
