import Canon.Lemmas.StateCircles.BigonCount
import Canon.Lemmas.StateCircles.StateSum

/-!
# The bigon move for state sums

Setting of `Canon.Lemmas.StateCircles.Basic`: darts `H`, an edge involution `α` and two
smoothings `a`, `b` of a family of crossings.  Two crossings bound a bigon when the end `a z` of
the first is joined to the end `b z'` of the second by a curve, the ends `a (b z)` and
`a (b z')` opposite to `z` and `z'` are joined by a second curve, and the two curves meet no
other end at the two crossings; the curves are arcs, or they run through crossings at which both
strands are made to pass.  This file compares the numbers of closed curves of the four ways of
smoothing the two crossings with the number of closed curves when both strands pass through both
crossings (`StateCircles.numCircles_twoSeam_bigon`), and deduces that the Kauffman state sum does
not change when the two crossings are removed in this way (`StateCircles.stateSumAt_bigon`, and
`StateCircles.stateSumAt_bigon_of_arc` when one side of the bigon is an arc): the second
Reidemeister move, for diagrams that need not be planar and for a bigon whose sides may run
through crossings that are passed straight.
-/

open Finset

namespace StateCircles

variable {H C : Type*}

/-- The pairing of darts that is `f` at the crossing `y`, `f'` at the crossing `y'` and `τ₀`
elsewhere. -/
def twoSeam [DecidableEq C] (cr : H → C) (y y' : C) (f f' τ₀ : H → H) : H → H :=
  fun x => if cr x = y then f x else if cr x = y' then f' x else τ₀ x

/-- A set of darts that is closed under two maps in both directions is a union of curves. -/
theorem isSaturated_circleSetoid {α τ : H → H} {K : Set H} (h : ∀ x, x ∈ K ↔ α x ∈ K)
    (h' : ∀ x, x ∈ K ↔ τ x ∈ K) : (circleSetoid α τ).IsSaturated K := by
  intro x y hxy
  have key : ∀ u v, Relation.EqvGen (fun x y => y = α x ∨ y = τ x) u v → (u ∈ K ↔ v ∈ K) := by
    intro u v huv
    induction huv with
    | rel u v huv =>
      rcases huv with rfl | rfl
      · exact h u
      · exact h' u
    | refl u => exact Iff.rfl
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih1 ih2 => exact ih1.trans ih2
  exact (key x y hxy).1

/-- The curves of a pairing that is prescribed at two crossings are obtained from the curves cut
open at the two crossings by closing up the four pairs of ends. -/
theorem circleSetoid_twoSeam_eq [DecidableEq C] (α : H → H) (cr : H → C) {y y' : C} (hyy' : y ≠ y')
    (f f' τ₀ : H → H) {u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ : H}
    (hy : ∀ x, cr x = y → x = u₁ ∨ x = v₁ ∨ x = u₂ ∨ x = v₂)
    (hy' : ∀ x, cr x = y' → x = u₃ ∨ x = v₃ ∨ x = u₄ ∨ x = v₄)
    (hcr : cr u₁ = y ∧ cr u₂ = y) (hcr' : cr u₃ = y' ∧ cr u₄ = y')
    (h1 : f u₁ = v₁ ∧ f v₁ = u₁) (h2 : f u₂ = v₂ ∧ f v₂ = u₂)
    (h3 : f' u₃ = v₃ ∧ f' v₃ = u₃) (h4 : f' u₄ = v₄ ∧ f' v₄ = u₄) :
    circleSetoid α (twoSeam cr y y' f f' τ₀) =
      circleSetoid α (twoSeam cr y y' id id τ₀) ⊔ Setoid.ofPair u₁ v₁ ⊔ Setoid.ofPair u₂ v₂ ⊔
        Setoid.ofPair u₃ v₃ ⊔ Setoid.ofPair u₄ v₄ := by
  set S₀ := circleSetoid α (twoSeam cr y y' id id τ₀) with hS₀
  set T := S₀ ⊔ Setoid.ofPair u₁ v₁ ⊔ Setoid.ofPair u₂ v₂ ⊔ Setoid.ofPair u₃ v₃ ⊔
    Setoid.ofPair u₄ v₄ with hT
  have hST : S₀ ≤ T := le_trans (le_trans (le_trans le_sup_left le_sup_left) le_sup_left)
    le_sup_left
  have e1 : T u₁ v₁ := (le_trans (le_trans le_sup_left le_sup_left) le_sup_left :
    S₀ ⊔ Setoid.ofPair u₁ v₁ ≤ T) (Setoid.rel_sup_ofPair _ u₁ v₁)
  have e2 : T u₂ v₂ := (le_trans le_sup_left le_sup_left :
    S₀ ⊔ Setoid.ofPair u₁ v₁ ⊔ Setoid.ofPair u₂ v₂ ≤ T) (Setoid.rel_sup_ofPair _ u₂ v₂)
  have e3 : T u₃ v₃ := (le_sup_left :
    S₀ ⊔ Setoid.ofPair u₁ v₁ ⊔ Setoid.ofPair u₂ v₂ ⊔ Setoid.ofPair u₃ v₃ ≤ T)
    (Setoid.rel_sup_ofPair _ u₃ v₃)
  have e4 : T u₄ v₄ := Setoid.rel_sup_ofPair _ u₄ v₄
  apply le_antisymm
  · refine Setoid.eqvGen_le ?_
    rintro x w (rfl | rfl)
    · exact hST (Relation.EqvGen.rel _ _ (Or.inl rfl))
    · by_cases hx : cr x = y
      · have e : twoSeam cr y y' f f' τ₀ x = f x := if_pos hx
        rw [e]
        rcases hy x hx with rfl | rfl | rfl | rfl
        · rw [h1.1]; exact e1
        · rw [h1.2]; exact Setoid.symm' _ e1
        · rw [h2.1]; exact e2
        · rw [h2.2]; exact Setoid.symm' _ e2
      · by_cases hx' : cr x = y'
        · have e : twoSeam cr y y' f f' τ₀ x = f' x := by
            unfold twoSeam
            rw [if_neg hx, if_pos hx']
          rw [e]
          rcases hy' x hx' with rfl | rfl | rfl | rfl
          · rw [h3.1]; exact e3
          · rw [h3.2]; exact Setoid.symm' _ e3
          · rw [h4.1]; exact e4
          · rw [h4.2]; exact Setoid.symm' _ e4
        · have e : twoSeam cr y y' f f' τ₀ x = twoSeam cr y y' id id τ₀ x := by
            unfold twoSeam
            rw [if_neg hx, if_neg hx', if_neg hx, if_neg hx']
          rw [e]
          exact hST (Relation.EqvGen.rel _ _ (Or.inr rfl))
  · have hS₀le : S₀ ≤ circleSetoid α (twoSeam cr y y' f f' τ₀) := by
      refine Setoid.eqvGen_le ?_
      rintro x w (rfl | rfl)
      · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
      · by_cases hx : cr x = y
        · have e : twoSeam cr y y' id id τ₀ x = x := if_pos hx
          rw [e]
        · by_cases hx' : cr x = y'
          · have e : twoSeam cr y y' id id τ₀ x = x := by
              unfold twoSeam
              rw [if_neg hx, if_pos hx']
              rfl
            rw [e]
          · have e : twoSeam cr y y' id id τ₀ x = twoSeam cr y y' f f' τ₀ x := by
              unfold twoSeam
              rw [if_neg hx, if_neg hx', if_neg hx, if_neg hx']
            rw [e]
            exact Relation.EqvGen.rel _ _ (Or.inr rfl)
    have hne1 : cr u₃ ≠ y := fun h => hyy' (h.symm.trans hcr'.1)
    have hne2 : cr u₄ ≠ y := fun h => hyy' (h.symm.trans hcr'.2)
    have p1 : circleSetoid α (twoSeam cr y y' f f' τ₀) u₁ v₁ := by
      have e : twoSeam cr y y' f f' τ₀ u₁ = v₁ := (if_pos hcr.1).trans h1.1
      exact Relation.EqvGen.rel _ _ (Or.inr e.symm)
    have p2 : circleSetoid α (twoSeam cr y y' f f' τ₀) u₂ v₂ := by
      have e : twoSeam cr y y' f f' τ₀ u₂ = v₂ := (if_pos hcr.2).trans h2.1
      exact Relation.EqvGen.rel _ _ (Or.inr e.symm)
    have p3 : circleSetoid α (twoSeam cr y y' f f' τ₀) u₃ v₃ := by
      have e : twoSeam cr y y' f f' τ₀ u₃ = v₃ := by
        unfold twoSeam
        rw [if_neg hne1, if_pos hcr'.1, h3.1]
      exact Relation.EqvGen.rel _ _ (Or.inr e.symm)
    have p4 : circleSetoid α (twoSeam cr y y' f f' τ₀) u₄ v₄ := by
      have e : twoSeam cr y y' f f' τ₀ u₄ = v₄ := by
        unfold twoSeam
        rw [if_neg hne2, if_pos hcr'.2, h4.1]
      exact Relation.EqvGen.rel _ _ (Or.inr e.symm)
    exact sup_le (sup_le (sup_le (sup_le hS₀le (Setoid.ofPair_le p1)) (Setoid.ofPair_le p2))
      (Setoid.ofPair_le p3)) (Setoid.ofPair_le p4)

variable {α a b : H → H} {cr : H → C}

/-- **The bigon count.**  Let the ends `a z` and `b z'` of two crossings be joined by a curve
inside a set `K₂`, and let the opposite ends `a (b z)`, `a (b z')` of `z`, `z'` be joined by a
curve inside a set `K` disjoint from `K₂`, neither set containing another end at the two
crossings.  Then smoothing the first crossing by `b` and the second by `a` gives one closed curve
more than smoothing both by `b` or both by `a`, and smoothing the first by `a` and the second by
`b` gives as many closed curves as letting both strands pass through both crossings. -/
theorem numCircles_twoSeam_bigon [Finite H] [DecidableEq C] (hS : IsSmoothingPair α a b cr)
    (hne : ∀ d, a d ≠ b d) (τ₀ : H → H) (hτ₀cr : ∀ x, cr (τ₀ x) = cr x)
    (hτ₀inv : ∀ x, τ₀ (τ₀ x) = x) {z z' : H} (hzz' : cr z ≠ cr z') (K : Set H)
    (hr : a (b z) ∈ K) (hr' : a (b z') ∈ K) (hKα : ∀ x ∈ K, α x ∈ K)
    (hKτ : ∀ x ∈ K, cr x ≠ cr z → cr x ≠ cr z' → τ₀ x ∈ K)
    (hKz : ∀ x ∈ K, cr x = cr z → x = a (b z)) (hKz' : ∀ x ∈ K, cr x = cr z' → x = a (b z'))
    (hconn : circleSetoid α (twoSeam cr (cr z) (cr z') id id τ₀) (a (b z)) (a (b z')))
    (K₂ : Set H) (ht : a z ∈ K₂) (ht' : b z' ∈ K₂) (hK₂α : ∀ x ∈ K₂, α x ∈ K₂)
    (hK₂τ : ∀ x ∈ K₂, cr x ≠ cr z → cr x ≠ cr z' → τ₀ x ∈ K₂)
    (hK₂z : ∀ x ∈ K₂, cr x = cr z → x = a z) (hK₂z' : ∀ x ∈ K₂, cr x = cr z' → x = b z')
    (hconn₂ : circleSetoid α (twoSeam cr (cr z) (cr z') id id τ₀) (a z) (b z'))
    (hdisj : ∀ x ∈ K, x ∉ K₂) :
    numCircles α (twoSeam cr (cr z) (cr z') b a τ₀) =
        numCircles α (twoSeam cr (cr z) (cr z') b b τ₀) + 1 ∧
      numCircles α (twoSeam cr (cr z) (cr z') a a τ₀) =
        numCircles α (twoSeam cr (cr z) (cr z') b b τ₀) ∧
      numCircles α (twoSeam cr (cr z) (cr z') a b τ₀) =
        numCircles α (twoSeam cr (cr z) (cr z') (a ∘ b) (a ∘ b) τ₀) := by
  set y := cr z with hy
  set y' := cr z' with hy'
  set S₀ := circleSetoid α (twoSeam cr y y' id id τ₀) with hS₀
  -- the ends at the two crossings
  have fz : ∀ x, cr x = y → x = a (b z) ∨ x = a z ∨ x = z ∨ x = b z := fun x hx => by
    rcases hS.fibre z x hx with h | h | h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inl h
  have fz' : ∀ x, cr x = y' → x = a (b z') ∨ x = b z' ∨ x = z' ∨ x = a z' := fun x hx => by
    rcases hS.fibre z' x hx with h | h | h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
  have fz2 : ∀ x, cr x = y → x = a (b z) ∨ x = b z ∨ x = z ∨ x = a z := fun x hx => by
    rcases fz x hx with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
  have fz2' : ∀ x, cr x = y' → x = a (b z') ∨ x = a z' ∨ x = z' ∨ x = b z' := fun x hx => by
    rcases fz' x hx with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
  have fz3 : ∀ x, cr x = y → x = a (b z) ∨ x = z ∨ x = a z ∨ x = b z := fun x hx => by
    rcases fz x hx with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  have fz3' : ∀ x, cr x = y' → x = a (b z') ∨ x = z' ∨ x = b z' ∨ x = a z' := fun x hx => by
    rcases fz' x hx with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  have cab : cr (a (b z)) = y := by rw [hS.cr_a, hS.cr_b]
  have cab' : cr (a (b z')) = y' := by rw [hS.cr_a, hS.cr_b]
  have ca : cr (a z) = y := hS.cr_a z
  have ca' : cr (a z') = y' := hS.cr_a z'
  have cb : cr (b z) = y := hS.cr_b z
  have cb' : cr (b z') = y' := hS.cr_b z'
  have bab : ∀ x, b (a (b x)) = a x := fun x => by rw [hS.a_b, hS.b_b]
  have aab : ∀ x, a (a (b x)) = b x := fun x => hS.a_a (b x)
  have aba : ∀ x, a (b (a x)) = b x := fun x => by rw [← hS.a_b, hS.a_a]
  have abab : ∀ x, a (b (a (b x))) = x := fun x => by rw [bab, hS.a_a]
  -- the five pairings
  have eXX := circleSetoid_twoSeam_eq α cr hzz' b a τ₀ (u₁ := a (b z)) (v₁ := a z) (u₂ := z)
    (v₂ := b z) (u₃ := a (b z')) (v₃ := b z') (u₄ := z') (v₄ := a z') fz fz' ⟨cab, rfl⟩ ⟨cab', rfl⟩
    ⟨bab z, by rw [← hS.a_b]⟩ ⟨rfl, hS.b_b z⟩ ⟨aab z', rfl⟩ ⟨rfl, hS.a_a z'⟩
  have eXY := circleSetoid_twoSeam_eq α cr hzz' b b τ₀ (u₁ := a (b z)) (v₁ := a z) (u₂ := z)
    (v₂ := b z) (u₃ := a (b z')) (v₃ := a z') (u₄ := z') (v₄ := b z') fz fz2' ⟨cab, rfl⟩
    ⟨cab', rfl⟩ ⟨bab z, by rw [← hS.a_b]⟩ ⟨rfl, hS.b_b z⟩ ⟨bab z', by rw [← hS.a_b]⟩
    ⟨rfl, hS.b_b z'⟩
  have eYX := circleSetoid_twoSeam_eq α cr hzz' a a τ₀ (u₁ := a (b z)) (v₁ := b z) (u₂ := z)
    (v₂ := a z) (u₃ := a (b z')) (v₃ := b z') (u₄ := z') (v₄ := a z') fz2 fz' ⟨cab, rfl⟩
    ⟨cab', rfl⟩ ⟨aab z, rfl⟩ ⟨rfl, hS.a_a z⟩ ⟨aab z', rfl⟩ ⟨rfl, hS.a_a z'⟩
  have eYY := circleSetoid_twoSeam_eq α cr hzz' a b τ₀ (u₁ := a (b z)) (v₁ := b z) (u₂ := z)
    (v₂ := a z) (u₃ := a (b z')) (v₃ := a z') (u₄ := z') (v₄ := b z') fz2 fz2' ⟨cab, rfl⟩
    ⟨cab', rfl⟩ ⟨aab z, rfl⟩ ⟨rfl, hS.a_a z⟩ ⟨bab z', by rw [← hS.a_b]⟩ ⟨rfl, hS.b_b z'⟩
  have ePP := circleSetoid_twoSeam_eq α cr hzz' (a ∘ b) (a ∘ b) τ₀ (u₁ := a (b z)) (v₁ := z)
    (u₂ := a z) (v₂ := b z) (u₃ := a (b z')) (v₃ := z') (u₄ := b z') (v₄ := a z') fz3 fz3'
    ⟨cab, ca⟩ ⟨cab', cb'⟩ ⟨abab z, rfl⟩ ⟨aba z, by show a (b (b z)) = a z; rw [hS.b_b]⟩
    ⟨abab z', rfl⟩ ⟨by show a (b (b z')) = a z'; rw [hS.b_b], aba z'⟩
  -- the two saturated sets
  have hα2 : ∀ x, α (α x) = x := hS.α_α
  have seam_fix : ∀ x, cr x = y ∨ cr x = y' → twoSeam cr y y' id id τ₀ x = x := by
    rintro x (hx | hx)
    · exact if_pos hx
    · unfold twoSeam
      by_cases hx2 : cr x = y
      · rw [if_pos hx2]; rfl
      · rw [if_neg hx2, if_pos hx]; rfl
  have seam_off : ∀ x, cr x ≠ y → cr x ≠ y' → twoSeam cr y y' id id τ₀ x = τ₀ x := by
    intro x hx hx'
    unfold twoSeam
    rw [if_neg hx, if_neg hx']
  have satK : S₀.IsSaturated K := by
    refine isSaturated_circleSetoid (fun x => ⟨hKα x, fun h => ?_⟩) fun x => ?_
    · have := hKα _ h
      rwa [hα2] at this
    · by_cases hx : cr x = y ∨ cr x = y'
      · rw [seam_fix x hx]
      · have hx := not_or.1 hx
        rw [seam_off x hx.1 hx.2]
        refine ⟨fun h => hKτ x h hx.1 hx.2, fun h => ?_⟩
        have := hKτ _ h (by rw [hτ₀cr]; exact hx.1) (by rw [hτ₀cr]; exact hx.2)
        rwa [hτ₀inv] at this
  have satT : S₀.IsSaturated K₂ := by
    refine isSaturated_circleSetoid (fun x => ⟨hK₂α x, fun h => ?_⟩) fun x => ?_
    · have := hK₂α _ h
      rwa [hα2] at this
    · by_cases hx : cr x = y ∨ cr x = y'
      · rw [seam_fix x hx]
      · have hx := not_or.1 hx
        rw [seam_off x hx.1 hx.2]
        refine ⟨fun h => hK₂τ x h hx.1 hx.2, fun h => ?_⟩
        have := hK₂τ _ h (by rw [hτ₀cr]; exact hx.1) (by rw [hτ₀cr]; exact hx.2)
        rwa [hτ₀inv] at this
  have hzK : z ∉ K := fun h => by
    have := hKz z h rfl
    have h2 := congrArg a this
    rw [aab] at h2
    exact hne z h2
  have hzK' : z' ∉ K := fun h => by
    have := hKz' z' h rfl
    have h2 := congrArg a this
    rw [aab] at h2
    exact hne z' h2
  have hbK : b z ∉ K := fun h => by
    have := hKz _ h cb
    exact hS.a_ne (b z) this.symm
  have haK' : a z' ∉ K := fun h => by
    have := hKz' _ h ca'
    have h2 := congrArg a this
    rw [aab, hS.a_a] at h2
    exact hS.b_ne z' h2.symm
  have hzT : z ∉ K₂ := fun h => hS.a_ne z (hK₂z z h rfl).symm
  have hzT' : z' ∉ K₂ := fun h => hS.b_ne z' (hK₂z' z' h rfl).symm
  have hbT : b z ∉ K₂ := fun h => hne z (hK₂z _ h cb).symm
  have haT' : a z' ∉ K₂ := fun h => hne z' (hK₂z' _ h ca')
  have key := Setoid.card_quotient_bigon S₀ K K₂ satK satT hdisj (r := a (b z)) (r' := a (b z'))
    (t := a z) (t' := b z') (p := z) (p' := z') (q := b z) (q' := a z') hr hr' hconn
    ht ht' hconn₂ ⟨hzK, hzT⟩ ⟨hzK', hzT'⟩ ⟨hbK, hbT⟩ ⟨haK', haT'⟩
  unfold numCircles
  rw [eXX, eXY, eYX, eYY, ePP]
  exact key

/-! ### The state sum -/

section StateSum

variable [DecidableEq C]

/-- The state in which a crossing of `L` is smoothed by `a` if it lies in `T` and by `b`
otherwise, and the other crossings are treated as the state `g₀` says. -/
def liveState (g₀ : C → Fin 3) (L T : Finset C) : C → Fin 3 :=
  fun c => if c ∈ L then (if c ∈ T then 0 else 1) else g₀ c

theorem liveState_of_mem {g₀ : C → Fin 3} {L T : Finset C} {c : C} (hL : c ∈ L) (hT : c ∈ T) :
    liveState g₀ L T c = 0 := by
  simp [liveState, hL, hT]

theorem liveState_of_notMem {g₀ : C → Fin 3} {L T : Finset C} {c : C} (hL : c ∈ L)
    (hT : c ∉ T) : liveState g₀ L T c = 1 := by
  simp [liveState, hL, hT]

theorem liveState_of_notMem_live {g₀ : C → Fin 3} {L T : Finset C} {c : C} (hL : c ∉ L) :
    liveState g₀ L T c = g₀ c := by
  simp [liveState, hL]

/-- The Kauffman state sum over the smoothings of the crossings in `L`, the other crossings
being treated as the state `g₀` says: the sum over the subsets `T` of `L` of
`A ^ |T| * A⁻¹ ^ |L \ T| * (-A² - A⁻²) ^ c`, where `c` is the number of closed curves when the
crossings in `T` are smoothed by `a` and those in `L \ T` by `b`. -/
noncomputable def stateSumAt {R : Type*} [CommRing R] (A : Rˣ) (α a b : H → H) (cr : H → C)
    (g₀ : C → Fin 3) (L : Finset C) : R :=
  ∑ T ∈ L.powerset, (A : R) ^ T.card * ((A⁻¹ : Rˣ) : R) ^ (L.card - T.card) *
    (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^
      numCircles α (triPairing a b cr (liveState g₀ L T))

theorem triPairing_eq_twoSeam (a b : H → H) (cr : H → C) (g g' : C → Fin 3) {y y' : C}
    (f f' : H → H) (hy : ∀ x, cr x = y → triPairing a b cr g x = f x)
    (hy' : ∀ x, cr x = y' → triPairing a b cr g x = f' x)
    (hoff : ∀ c, c ≠ y → c ≠ y' → g c = g' c) :
    triPairing a b cr g = twoSeam cr y y' f f' (triPairing a b cr g') := by
  funext x
  unfold twoSeam
  by_cases hx : cr x = y
  · rw [if_pos hx, hy x hx]
  · by_cases hx' : cr x = y'
    · rw [if_neg hx, if_pos hx', hy' x hx']
    · rw [if_neg hx, if_neg hx']
      exact triPairing_congr (hoff _ hx hx')

/-- **The bigon move.**  Let `z`, `z'` be ends at two different crossings of `L`, and let `t`,
`t'` be the ends `a z`, `b z'`, or the ends `b z`, `a z'`.  Let the ends `a (b z)` and `a (b z')`
opposite to `z` and `z'` be joined by a curve inside a set `K` of darts, and the ends `t` and `t'`
by a curve inside a set `K₂` of darts disjoint from `K`, where `K` and `K₂` are closed under the
arcs and under the pairing of `g₀` and, apart from these four ends, consist of darts at crossings
outside `L`.  Then the state sum over `L` is the state sum over the remaining crossings of `L`,
with both strands passing through the two crossings. -/
theorem stateSumAt_bigon {R : Type*} [CommRing R] [Finite H] (A : Rˣ)
    (hS : IsSmoothingPair α a b cr) (hne : ∀ d, a d ≠ b d) (g₀ : C → Fin 3) (L : Finset C)
    {z z' : H} (hz : cr z ∈ L) (hz' : cr z' ∈ L) (hzz' : cr z ≠ cr z') (K : Set H)
    (hr : a (b z) ∈ K) (hr' : a (b z') ∈ K) (hKα : ∀ x ∈ K, α x ∈ K)
    (hKτ : ∀ x ∈ K, cr x ≠ cr z → cr x ≠ cr z' → cr x ∉ L ∧ triPairing a b cr g₀ x ∈ K)
    (hKz : ∀ x ∈ K, cr x = cr z → x = a (b z)) (hKz' : ∀ x ∈ K, cr x = cr z' → x = a (b z'))
    (hconn : ∀ τ : H → H,
      (∀ x ∈ K, cr x ≠ cr z → cr x ≠ cr z' → τ x = triPairing a b cr g₀ x) →
        circleSetoid α τ (a (b z)) (a (b z')))
    {t t' : H} (htt : t = a z ∧ t' = b z' ∨ t = b z ∧ t' = a z') (K₂ : Set H)
    (ht : t ∈ K₂) (ht' : t' ∈ K₂) (hK₂α : ∀ x ∈ K₂, α x ∈ K₂)
    (hK₂τ : ∀ x ∈ K₂, cr x ≠ cr z → cr x ≠ cr z' → cr x ∉ L ∧ triPairing a b cr g₀ x ∈ K₂)
    (hK₂z : ∀ x ∈ K₂, cr x = cr z → x = t) (hK₂z' : ∀ x ∈ K₂, cr x = cr z' → x = t')
    (hconn₂ : ∀ τ : H → H,
      (∀ x ∈ K₂, cr x ≠ cr z → cr x ≠ cr z' → τ x = triPairing a b cr g₀ x) →
        circleSetoid α τ t t')
    (hdisj : ∀ x ∈ K, x ∉ K₂) :
    stateSumAt A α a b cr g₀ L =
      stateSumAt A α a b cr (Function.update (Function.update g₀ (cr z) 2) (cr z') 2)
        ((L.erase (cr z)).erase (cr z')) := by
  set y := cr z with hy
  set y' := cr z' with hy'
  set L₀ := (L.erase y).erase y' with hL₀
  set g₂ := Function.update (Function.update g₀ y 2) y' 2 with hg₂
  have hy'L₀ : y' ∉ L₀ := Finset.notMem_erase y' _
  have hyL₀ : y ∉ insert y' L₀ := by
    rw [Finset.mem_insert]
    rintro (h | h)
    · exact hzz' h
    · exact Finset.notMem_erase y _ (Finset.mem_of_mem_erase h)
  have hL : L = insert y (insert y' L₀) := by
    rw [hL₀, Finset.insert_erase (Finset.mem_erase.2 ⟨fun h => hzz' h.symm, hz'⟩),
      Finset.insert_erase hz]
  have hcard : L.card = L₀.card + 2 := by
    rw [hL, Finset.card_insert_of_notMem hyL₀, Finset.card_insert_of_notMem hy'L₀]
  unfold stateSumAt
  rw [hL, Finset.sum_powerset_insert hyL₀, Finset.sum_powerset_insert hy'L₀,
    Finset.sum_powerset_insert hy'L₀, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← hL]
  refine Finset.sum_congr rfl fun T₀ hT₀ => ?_
  have hT₀L₀ : T₀ ⊆ L₀ := Finset.mem_powerset.1 hT₀
  have hyT₀ : y ∉ T₀ := fun h => hyL₀ (Finset.mem_insert_of_mem (hT₀L₀ h))
  have hy'T₀ : y' ∉ T₀ := fun h => hy'L₀ (hT₀L₀ h)
  have hyT₀' : y ∉ insert y' T₀ := by
    rw [Finset.mem_insert]
    rintro (h | h)
    · exact hzz' h
    · exact hyT₀ h
  have hle : T₀.card ≤ L₀.card := Finset.card_le_card hT₀L₀
  -- the background pairing
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ₀, τ₀ = triPairing a b cr (liveState g₀ L T₀) := ⟨_, rfl⟩
  have hoffL : ∀ (T : Finset C), (∀ c, c ≠ y → c ≠ y' → (c ∈ T ↔ c ∈ T₀)) →
      ∀ c, c ≠ y → c ≠ y' → liveState g₀ L T c = liveState g₀ L T₀ c := by
    intro T hT c hc hc'
    unfold liveState
    by_cases hcL : c ∈ L
    · rw [if_pos hcL, if_pos hcL]
      by_cases hcT : c ∈ T₀
      · rw [if_pos hcT, if_pos ((hT c hc hc').2 hcT)]
      · rw [if_neg hcT, if_neg fun h => hcT ((hT c hc hc').1 h)]
    · rw [if_neg hcL, if_neg hcL]
  have ebb : triPairing a b cr (liveState g₀ L T₀) = twoSeam cr y y' b b τ₀ :=
    hτ₀ ▸ triPairing_eq_twoSeam a b cr _ _ b b
      (fun x hx => triPairing_one (by rw [hx]; exact liveState_of_notMem hz hyT₀))
      (fun x hx => triPairing_one (by rw [hx]; exact liveState_of_notMem hz' hy'T₀))
      (fun c _ _ => rfl)
  have eba : triPairing a b cr (liveState g₀ L (insert y' T₀)) = twoSeam cr y y' b a τ₀ :=
    hτ₀ ▸ triPairing_eq_twoSeam a b cr _ _ b a
      (fun x hx => triPairing_one (by rw [hx]; exact liveState_of_notMem hz hyT₀'))
      (fun x hx => triPairing_zero (by
        rw [hx]; exact liveState_of_mem hz' (Finset.mem_insert_self _ _)))
      (hoffL _ fun c _ hc' => by rw [Finset.mem_insert]; exact ⟨fun h => h.resolve_left hc',
        Or.inr⟩)
  have eab : triPairing a b cr (liveState g₀ L (insert y T₀)) = twoSeam cr y y' a b τ₀ :=
    hτ₀ ▸ triPairing_eq_twoSeam a b cr _ _ a b
      (fun x hx => triPairing_zero (by
        rw [hx]; exact liveState_of_mem hz (Finset.mem_insert_self _ _)))
      (fun x hx => triPairing_one (by
        rw [hx]
        refine liveState_of_notMem hz' fun h => ?_
        rcases Finset.mem_insert.1 h with h | h
        · exact hzz' h.symm
        · exact hy'T₀ h))
      (hoffL _ fun c hc _ => by rw [Finset.mem_insert]; exact ⟨fun h => h.resolve_left hc,
        Or.inr⟩)
  have eaa : triPairing a b cr (liveState g₀ L (insert y (insert y' T₀))) =
      twoSeam cr y y' a a τ₀ :=
    hτ₀ ▸ triPairing_eq_twoSeam a b cr _ _ a a
      (fun x hx => triPairing_zero (by
        rw [hx]; exact liveState_of_mem hz (Finset.mem_insert_self _ _)))
      (fun x hx => triPairing_zero (by
        rw [hx]
        exact liveState_of_mem hz' (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
      (hoffL _ fun c hc hc' => by
        rw [Finset.mem_insert, Finset.mem_insert]
        exact ⟨fun h => (h.resolve_left hc).resolve_left hc', fun h => Or.inr (Or.inr h)⟩)
  have epp : triPairing a b cr (liveState g₂ L₀ T₀) = twoSeam cr y y' (a ∘ b) (a ∘ b) τ₀ := by
    rw [hτ₀]
    refine triPairing_eq_twoSeam a b cr _ _ (a ∘ b) (a ∘ b) (fun x hx => triPairing_two ?_)
      (fun x hx => triPairing_two ?_) fun c hc hc' => ?_
    · rw [hx, liveState_of_notMem_live fun h => hyL₀ (Finset.mem_insert_of_mem h), hg₂,
        Function.update_of_ne hzz', Function.update_self]
    · rw [hx, liveState_of_notMem_live hy'L₀, hg₂, Function.update_self]
    · unfold liveState
      have hcL : c ∈ L₀ ↔ c ∈ L := by
        rw [hL₀, Finset.mem_erase, Finset.mem_erase]
        exact ⟨fun h => h.2.2, fun h => ⟨hc', hc, h⟩⟩
      by_cases h : c ∈ L
      · rw [if_pos (hcL.2 h), if_pos h]
      · rw [if_neg fun h' => h (hcL.1 h'), if_neg h, hg₂, Function.update_of_ne hc',
          Function.update_of_ne hc]
  rw [ebb, eba, eab, eaa, epp]
  -- the counts
  have hτ₀cr : ∀ x, cr (τ₀ x) = cr x := fun x => by rw [hτ₀]; exact hS.cr_triPairing _ x
  have hτ₀inv : ∀ x, τ₀ (τ₀ x) = x := fun x => by rw [hτ₀]; exact hS.triPairing_triPairing _ x
  have hτ₀K : ∀ x ∈ K, cr x ≠ y → cr x ≠ y' → τ₀ x = triPairing a b cr g₀ x := by
    intro x hx h1 h2
    rw [hτ₀]
    exact triPairing_congr (liveState_of_notMem_live (hKτ x hx h1 h2).1)
  have hKτ' : ∀ x ∈ K, cr x ≠ y → cr x ≠ y' → τ₀ x ∈ K := by
    intro x hx h1 h2
    rw [hτ₀K x hx h1 h2]
    exact (hKτ x hx h1 h2).2
  have hconn' : circleSetoid α (twoSeam cr y y' id id τ₀) (a (b z)) (a (b z')) := by
    refine hconn _ fun x hx h1 h2 => ?_
    unfold twoSeam
    rw [if_neg h1, if_neg h2, hτ₀K x hx h1 h2]
  have hτ₀K₂ : ∀ x ∈ K₂, cr x ≠ y → cr x ≠ y' → τ₀ x = triPairing a b cr g₀ x := by
    intro x hx h1 h2
    rw [hτ₀]
    exact triPairing_congr (liveState_of_notMem_live (hK₂τ x hx h1 h2).1)
  have hK₂τ' : ∀ x ∈ K₂, cr x ≠ y → cr x ≠ y' → τ₀ x ∈ K₂ := by
    intro x hx h1 h2
    rw [hτ₀K₂ x hx h1 h2]
    exact (hK₂τ x hx h1 h2).2
  have hconn₂' : circleSetoid α (twoSeam cr y y' id id τ₀) t t' := by
    refine hconn₂ _ fun x hx h1 h2 => ?_
    unfold twoSeam
    rw [if_neg h1, if_neg h2, hτ₀K₂ x hx h1 h2]
  have hx : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := Units.mul_inv A
  have c1 : L.card - T₀.card = (L₀.card - T₀.card) + 2 := by omega
  have c2 : L.card - (insert y' T₀).card = (L₀.card - T₀.card) + 1 := by
    rw [Finset.card_insert_of_notMem hy'T₀]; omega
  have c3 : L.card - (insert y T₀).card = (L₀.card - T₀.card) + 1 := by
    rw [Finset.card_insert_of_notMem hyT₀]; omega
  have c4 : L.card - (insert y (insert y' T₀)).card = L₀.card - T₀.card := by
    rw [Finset.card_insert_of_notMem hyT₀', Finset.card_insert_of_notMem hy'T₀]; omega
  rw [c1, c2, c3, c4, Finset.card_insert_of_notMem hyT₀', Finset.card_insert_of_notMem hy'T₀,
    Finset.card_insert_of_notMem hyT₀]
  generalize L₀.card - T₀.card = e
  generalize T₀.card = t
  rcases htt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨k1, k2, k3⟩ := numCircles_twoSeam_bigon hS hne τ₀ hτ₀cr hτ₀inv hzz' K hr hr' hKα
      hKτ' hKz hKz' hconn' K₂ ht ht' hK₂α hK₂τ' hK₂z hK₂z' hconn₂' hdisj
    rw [k1, k2, k3]
    linear_combination ((A : R) ^ t * ((A⁻¹ : Rˣ) : R) ^ e *
      ((-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^
          (numCircles α (twoSeam cr y y' b b τ₀) + 1) +
        (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^
          numCircles α (twoSeam cr y y' (a ∘ b) (a ∘ b) τ₀))) * hx
  · have hba : ∀ x, b (a x) = a (b x) := fun x => (hS.a_b x).symm
    obtain ⟨k1, k2, k3⟩ := numCircles_twoSeam_bigon hS.symm (fun d h => hne d h.symm) τ₀ hτ₀cr
      hτ₀inv hzz' K (by rw [hba]; exact hr) (by rw [hba]; exact hr') hKα hKτ'
      (fun x hx h => by rw [hba]; exact hKz x hx h) (fun x hx h => by rw [hba]; exact hKz' x hx h)
      (by rw [hba, hba]; exact hconn') K₂ ht ht' hK₂α hK₂τ' hK₂z hK₂z' hconn₂' hdisj
    have eba' : (b ∘ a) = (a ∘ b) := funext fun x => hba x
    rw [eba'] at k3
    rw [k1, k2, k3]
    linear_combination ((A : R) ^ t * ((A⁻¹ : Rˣ) : R) ^ e *
      ((-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^
          (numCircles α (twoSeam cr y y' a a τ₀) + 1) +
        (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^
          numCircles α (twoSeam cr y y' (a ∘ b) (a ∘ b) τ₀))) * hx

/-- **The bigon move, one side of the bigon being an arc.**  Let `z`, `z'` be ends at two
different crossings of `L` such that an arc joins `a z` to `b z'`, or `b z` to `a z'`, and let the
ends `a (b z)` and `a (b z')` opposite to `z` and `z'` be joined by a curve inside a set `K` of
darts which, apart from these two ends, lie at crossings outside `L`, where `K` is closed under
the arcs and under the pairing of `g₀`.  Then the state sum over `L` is the state sum over the
remaining crossings of `L`, with both strands passing through the two crossings. -/
theorem stateSumAt_bigon_of_arc {R : Type*} [CommRing R] [Finite H] (A : Rˣ)
    (hS : IsSmoothingPair α a b cr) (hne : ∀ d, a d ≠ b d) (g₀ : C → Fin 3) (L : Finset C)
    {z z' : H} (hz : cr z ∈ L) (hz' : cr z' ∈ L) (hzz' : cr z ≠ cr z') (K : Set H)
    (hr : a (b z) ∈ K) (hr' : a (b z') ∈ K) (hKα : ∀ x ∈ K, α x ∈ K)
    (hKτ : ∀ x ∈ K, cr x ≠ cr z → cr x ≠ cr z' → cr x ∉ L ∧ triPairing a b cr g₀ x ∈ K)
    (hKz : ∀ x ∈ K, cr x = cr z → x = a (b z)) (hKz' : ∀ x ∈ K, cr x = cr z' → x = a (b z'))
    (hconn : ∀ τ : H → H,
      (∀ x ∈ K, cr x ≠ cr z → cr x ≠ cr z' → τ x = triPairing a b cr g₀ x) →
        circleSetoid α τ (a (b z)) (a (b z')))
    (hin : α (a z) = b z' ∨ α (b z) = a z') :
    stateSumAt A α a b cr g₀ L =
      stateSumAt A α a b cr (Function.update (Function.update g₀ (cr z) 2) (cr z') 2)
        ((L.erase (cr z)).erase (cr z')) := by
  have aab : ∀ x, a (a (b x)) = b x := fun x => hS.a_a (b x)
  have bab : ∀ x, b (a (b x)) = a x := fun x => by rw [hS.a_b, hS.b_b]
  have key : ∀ t t' : H, (t = a z ∧ t' = b z' ∨ t = b z ∧ t' = a z') → α t = t' →
      stateSumAt A α a b cr g₀ L =
        stateSumAt A α a b cr (Function.update (Function.update g₀ (cr z) 2) (cr z') 2)
          ((L.erase (cr z)).erase (cr z')) := by
    intro t t' htt hin
    have hct : cr t = cr z := by
      rcases htt with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact hS.cr_a z
      · exact hS.cr_b z
    have hct' : cr t' = cr z' := by
      rcases htt with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact hS.cr_b z'
      · exact hS.cr_a z'
    have htK : t ∉ K := fun h => by
      have e := hKz t h hct
      rcases htt with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact hS.b_ne z (by rw [← hS.a_a (b z), ← e, hS.a_a])
      · exact hS.a_ne (b z) e.symm
    have htK' : t' ∉ K := fun h => by
      have e := hKz' t' h hct'
      rcases htt with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact hS.a_ne (b z') e.symm
      · exact hS.b_ne z' (by rw [← hS.a_a (b z'), ← e, hS.a_a])
    refine stateSumAt_bigon A hS hne g₀ L hz hz' hzz' K hr hr' hKα hKτ hKz hKz' hconn htt
      {t, t'} (Or.inl rfl) (Or.inr rfl) ?_ ?_ ?_ ?_ ?_ ?_
    · rintro x (rfl | rfl)
      · exact Or.inr hin
      · exact Or.inl (by rw [← hin, hS.α_α])
    · rintro x (rfl | rfl) h1 h2
      · exact absurd hct h1
      · exact absurd hct' h2
    · rintro x (rfl | rfl) hx
      · rfl
      · exact absurd (hx.symm.trans hct') hzz'
    · rintro x (rfl | rfl) hx
      · exact absurd (hct.symm.trans hx) hzz'
      · rfl
    · intro τ _
      exact Relation.EqvGen.rel _ _ (Or.inl hin.symm)
    · rintro x hx (rfl | rfl)
      · exact htK hx
      · exact htK' hx
  rcases hin with hin | hin
  · exact key _ _ (Or.inl ⟨rfl, rfl⟩) hin
  · exact key _ _ (Or.inr ⟨rfl, rfl⟩) hin

end StateSum

end StateCircles
