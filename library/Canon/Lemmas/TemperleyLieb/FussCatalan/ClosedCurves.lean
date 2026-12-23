/-
The Gram matrix of the two-coloured Fuss–Catalan diagrams counts closed curves.
-/
import Canon.Lemmas.TemperleyLieb.FussCatalan.ArcAbsorption
import Canon.Lemmas.TemperleyLieb.FussCatalan.GramExponent
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# The Gram matrix counts closed curves

Draw one diagram inside the boundary of the rectangle and the mirror image of another one outside.
Their arcs form closed curves, the components of the graph on the boundary points whose edges are
the arcs of the two diagrams.  The entry of the Gram matrix is the product of the loop values of
these curves.

## Main results

* `TemperleyLiebB.FussCatalan.gram_eq_prod_pow_natCard_curve`
-/

namespace TemperleyLiebB

/-- Two pairings have `2 ^ c` common colourings that are `false` outside a set of points which both
keep, for the number `c` of their closed curves in this set. -/
theorem natCard_compat_compat_bool {W : Type*} [Finite W] (σ τ : W → W) (p : W → Prop)
    (hσ : ∀ w, p (σ w) ↔ p w) (hτ : ∀ w, p (τ w) ↔ p w) :
    Nat.card {c : W → Bool // (∀ w, ¬ p w → c w = false) ∧ Compat σ c ∧ Compat τ c} =
      2 ^ Nat.card {C : (SimpleGraph.fromRel fun v w => σ v = w ∨ τ v = w).ConnectedComponent //
        ∀ w ∈ C.supp, p w} := by
  classical
  set G := SimpleGraph.fromRel fun v w => σ v = w ∨ τ v = w
  have hmk : ∀ v w, σ v = w ∨ τ v = w →
      G.connectedComponentMk w = G.connectedComponentMk v := fun v w h => by
    by_cases hvw : v = w
    · rw [hvw]
    · exact (SimpleGraph.ConnectedComponent.eq.2
        (SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hvw, .inl h⟩))).symm
  have key : ∀ {α : Type} (f : W → α), (∀ w, f (σ w) = f w) → (∀ w, f (τ w) = f w) →
      ∀ v w, G.Reachable v w → f v = f w := by
    rintro α f h1 h2 v w ⟨P⟩
    induction P with
    | nil => rfl
    | cons hadj _ ih =>
      rw [← ih]
      obtain ⟨-, (h | h) | h | h⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hadj
      · rw [← h, h1]
      · rw [← h, h2]
      · rw [← h, h1]
      · rw [← h, h2]
  have hp : ∀ w, p w → ∀ v ∈ (G.connectedComponentMk w).supp, p v := fun w hw v hv =>
    (key p (fun w => propext (hσ w)) (fun w => propext (hτ w)) v w
      (SimpleGraph.ConnectedComponent.eq.1 hv)).symm ▸ hw
  have hext : ∀ (d : {C : G.ConnectedComponent // ∀ w ∈ C.supp, p w} → Bool) (v w : W),
      G.connectedComponentMk v = G.connectedComponentMk w → (p v ↔ p w) →
      (if h : p v then d ⟨G.connectedComponentMk v, hp v h⟩ else false) =
        if h : p w then d ⟨G.connectedComponentMk w, hp w h⟩ else false := fun d v w hvw h => by
    by_cases hw : p w
    · rw [dif_pos hw, dif_pos (h.2 hw)]
      exact congrArg d (Subtype.ext hvw)
    · rw [dif_neg hw, dif_neg (mt h.1 hw)]
  let e : {c : W → Bool // (∀ w, ¬ p w → c w = false) ∧ Compat σ c ∧ Compat τ c} ≃
      ({C : G.ConnectedComponent // ∀ w ∈ C.supp, p w} → Bool) :=
    { toFun := fun c C => C.1.lift c.1 fun v w P _ => key c.1 c.2.2.1 c.2.2.2 v w ⟨P⟩
      invFun := fun d => ⟨fun w => if h : p w then d ⟨G.connectedComponentMk w, hp w h⟩ else false,
        fun w hw => dif_neg hw, fun w => hext d _ _ (hmk w _ (.inl rfl)) (hσ w),
        fun w => hext d _ _ (hmk w _ (.inr rfl)) (hτ w)⟩
      left_inv := fun c => Subtype.ext (funext fun w => by
        by_cases h : p w
        · exact dif_pos h
        · exact (dif_neg h).trans (c.2.1 w h).symm)
      right_inv := fun d => funext fun C => by
        obtain ⟨C, hC⟩ := C
        induction C using SimpleGraph.ConnectedComponent.ind with
        | _ w => exact dif_pos (hC w rfl) }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]

namespace FussCatalan

open Sum ColourModel

variable {n : ℕ}

/-- The colouring of the boundary points that is `β` on the bottom and `α` on the top points of
colour `i` and `false` on the other points. -/
private def spreadPair (i : Fin 2) (α β : Fin n → Bool) : Fin (n * 2) ⊕ Fin (n * 2) → Bool :=
  Sum.elim (colRestr (n * 2) (ext i (colExt β))) (colRestr (n * 2) (ext i (colExt α)))

/-- The exponent of the loop value of one colour is the number of closed curves of this colour. -/
theorem gramExponent_eq_natCard_curve (i : Fin 2)
    (x y : ColouredDiagram (colour 2) (n * 2) (n * 2)) :
    gramExponent i x y = Nat.card
      {C : (SimpleGraph.fromRel fun v w => x.1.1 v = w ∨ y.1.1 v = w).ConnectedComponent //
        ∀ w ∈ C.supp, boundaryColour (colour 2) w = i} := by
  classical
  refine Nat.pow_right_injective le_rfl ?_
  show 2 ^ gramExponent i x y = 2 ^ _
  rw [← natCard_compat_compat_bool x.1.1 y.1.1 (fun w => boundaryColour (colour 2) w = i)
    (fun w => by rw [x.2]) (fun w => by rw [y.2])]
  have h := two_pow_gramExponent i x y
  have hm : ∀ α β, mat i n n x.1 α β * mat i n n y.1 α β =
      if Compat x.1.1 (spreadPair i α β) ∧ Compat y.1.1 (spreadPair i α β) then (1 : ℤ) else 0 := by
    intro α β
    unfold mat ColourModel.Rel
    exact (ite_zero_mul_ite_zero _ _ _ _).trans (if_congr Iff.rfl (one_mul 1) rfl)
  simp only [hm] at h
  rw [← Fintype.sum_prod_type' (f := fun α β => if Compat x.1.1 (spreadPair i α β) ∧
    Compat y.1.1 (spreadPair i α β) then (1 : ℤ) else 0), Finset.sum_boole,
    ← Fintype.card_subtype, ← Nat.card_eq_fintype_card] at h
  have h2 : 2 ^ gramExponent i x y = Nat.card {q : (Fin n → Bool) × (Fin n → Bool) //
      Compat x.1.1 (spreadPair i q.1 q.2) ∧ Compat y.1.1 (spreadPair i q.1 q.2)} := by
    exact_mod_cast h
  rw [h2]
  have hinj : ∀ {X Y : Fin n → Bool}, (∀ t : Fin (n * 2), ext i (colExt X) t =
      ext i (colExt Y) t) → X = Y := fun {X Y} h => funext fun u => by
    have h1 := h (colourPlace i u)
    have h3 : ((colourPlace i u : ℕ)) / 2 = u := congrArg Fin.val (placePair_colourPlace i u)
    simpa [ColourModel.ext, colour_colourPlace, h3, colExt_apply _ u.2] using h1
  refine Nat.card_congr (Equiv.ofBijective (fun q => ⟨spreadPair i q.1.1 q.1.2, ?_, q.2⟩) ⟨?_, ?_⟩)
  · rintro (w | w) hw <;> exact if_neg hw
  · rintro ⟨⟨α, β⟩, _⟩ ⟨⟨α', β'⟩, _⟩ h3
    have h' := congrArg Subtype.val h3
    change spreadPair i α β = spreadPair i α' β' at h'
    exact Subtype.ext (Prod.ext (hinj fun t => congrFun h' (inr t))
      (hinj fun t => congrFun h' (inl t)))
  · rintro ⟨c, hc, hx, hy⟩
    obtain ⟨α, β, rfl⟩ := exists_ext_eq i c hc
    exact ⟨⟨(α, β), hx, hy⟩, rfl⟩

/-- **The entries of the Gram matrix count closed curves.**  Draw the diagram `x` inside the
boundary of the rectangle and the mirror image of `y` outside.  The arcs form closed curves, the
components of the graph of all arcs on the boundary points, and the entry of the Gram matrix at
`x` and `y` is the product over the two colours `i` of `a i` to the number of the curves of colour
`i`. -/
theorem gram_eq_prod_pow_natCard_curve {K : Type*} [CommRing K] (a : Fin 2 → K)
    (x y : AdmissibleDiagram 2 n) :
    gram a n x y = ∏ i, a i ^ Nat.card
      {C : (SimpleGraph.fromRel fun v w => x.1.1 v = w ∨ y.1.1 v = w).ConnectedComponent //
        ∀ w ∈ C.supp, boundaryColour (colour 2) w = i} := by
  refine (gram_apply a x y).trans ((Fin.prod_univ_two _).trans ?_).symm
  exact congrArg₂ (· * ·) (congrArg (a 0 ^ ·) (gramExponent_eq_natCard_curve 0 x y).symm)
    (congrArg (a 1 ^ ·) (gramExponent_eq_natCard_curve 1 x y).symm)

end FussCatalan

end TemperleyLiebB
