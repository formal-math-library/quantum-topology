/-
Developing flag surfaces have simply connected lifts.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Develop
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.Cochain

/-!
# The lift of a developing surface

A surface given by flags with shifts in a group lifts to the flags with an element of the group.
`FlagMove.Develops` asks that edge cocycles of the lift have potentials.  Then every closed walk of
the lift is null: a cochain across the sides becomes an edge cocycle once it is made trivial round
every point.

## Main definitions

* `NormalSurfaces.Haken.liftedFlips`: the flips of the lift.

## Main results

* `NormalSurfaces.Haken.isFlipSimplyConnected_of_develops`.
-/

open Equiv FlagSurface

namespace NormalSurfaces.Haken

section Potential

variable {X : Type*} {L : Fin 3 → Perm X} {G : Type*} [Group G]

private theorem roundList_add (i j : Fin 3) (a b : ℕ) :
    roundList i j (a + b) = roundList i j a ++ roundList i j b := by
  induction a with
  | zero => simp [roundList]
  | succ a ih => simp [Nat.add_right_comm a 1 b, roundList, ih]

private theorem flipEnd_roundList (x : X) (i j : Fin 3) (n : ℕ) :
    flipEnd L x (roundList i j n) = (L j ∘ L i)^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [roundList, ih, Function.iterate_succ_apply]

private theorem iterate_ne_apply (hL : ∀ k, Function.Involutive (L k)) {i j : Fin 3}
    (hi : ∀ x, L i x ≠ x) (hj : ∀ x, L j x ≠ x) :
    ∀ n x, (L j ∘ L i)^[n] x ≠ L i x
  | 0, x => (hi x).symm
  | 1, x => hj (L i x)
  | n + 2, x => fun e => iterate_ne_apply hL hi hj n (L j (L i x)) <| by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply] at e
      have h1 := congrArg (fun y => L i (L j y)) e
      simpa [hL j _, hL i _] using h1

/-- A potential gives the values of the walks. -/
private theorem mul_value (c : FlipCochain L G) (R : X → G)
    (hR : ∀ k x, R (L k x) = R x * c.val k x) (x : X) (m : List (Fin 3)) :
    R x * c.value x m = R (flipEnd L x m) := by
  induction m generalizing x with
  | nil => simp [flipValue]
  | cons k m ih =>
    show R x * (c.val k x * flipValue L c.val (L k x) m) = _
    rw [← mul_assoc, ← hR]
    exact ih (L k x)

/-- **A cochain has a potential along the orbits of two flips** that have no fixed flag and turn
round finitely. -/
theorem exists_circlePotential (c : FlipCochain L G) (hL : ∀ k, Function.Involutive (L k))
    {i j : Fin 3} (hij : i ≠ j) (hi : ∀ x, L i x ≠ x) (hj : ∀ x, L j x ≠ x)
    (hper : ∀ x, ∃ n, 0 < n ∧ (L j ∘ L i)^[n] x = x) :
    ∃ Q : X → G, ∀ x, Q (L i x) = Q x * c.val i x ∧ Q (L j x) = Q x * c.val j x := by
  classical
  set T := L j ∘ L i with hT
  let v : X → ℕ → G := fun x a => c.value x (roundList i j a)
  have hv : ∀ x a b, v x (a + b) = v x a * v (T^[a] x) b := fun x a b => by
    simp only [v, FlipCochain.value, roundList_add, flipValue_append, flipEnd_roundList, ← hT]
  have hclosed : ∀ x n, T^[n] x = x → v x n = 1 := fun x n hn =>
    c.round i j x n hij ((flipEnd_roundList x i j n).trans hn)
  have huniq : ∀ x a b, T^[a] x = T^[b] x → v x a = v x b := by
    intro x
    suffices H : ∀ a d, T^[a] x = T^[a + d] x → v x (a + d) = v x a by
      intro a b e
      rcases le_total a b with h | h <;> obtain ⟨d, rfl⟩ := Nat.le.dest h
      · exact (H a d e).symm
      · exact H b d e.symm
    intro a d e
    rw [hv, hclosed (T^[a] x) d (by rw [← Function.iterate_add_apply, add_comm d a, ← e]),
      mul_one]
  have hwrap : ∀ x a, ∃ b, 0 < b ∧ T^[b] x = T^[a] x := fun x a => by
    obtain ⟨n, hn, hnx⟩ := hper x
    exact ⟨a + n, by omega, by rw [Function.iterate_add_apply, hnx]⟩
  have hne : ∀ x a b, T^[a] x ≠ L i (T^[b] x) := by
    intro x a b e
    obtain ⟨n, hn, hnx⟩ := hper x
    have hm : T^[b * n] x = x := by
      rw [mul_comm, Function.iterate_mul]
      exact Function.iterate_fixed hnx b
    refine iterate_ne_apply hL hi hj (a + (b * n - b)) (T^[b] x) ?_
    rw [← hT, ← Function.iterate_add_apply,
      show a + (b * n - b) + b = a + b * n by
        have : b ≤ b * n := Nat.le_mul_of_pos_right b hn
        omega,
      Function.iterate_add_apply, hm]
    exact e
  -- the values at the flags of the orbit of `x`
  let W : X → X → G → Prop := fun x y q => ∃ a,
    (y = T^[a] x ∧ q = v x a) ∨ (y = L i (T^[a] x) ∧ q = v x a * c.val i (T^[a] x))
  have hW : ∀ x y q q', W x y q → W x y q' → q = q' := by
    rintro x y q q' ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ ⟨b, ⟨e, rfl⟩ | ⟨e, rfl⟩⟩
    · exact huniq x a b e
    · exact absurd e (hne x a b)
    · exact absurd e.symm (hne x b a)
    · have e' := (hL i).injective e
      rw [huniq x a b e', e']
  have hWi : ∀ x y q, W x y q → W x (L i y) (q * c.val i y) := by
    rintro x y q ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨a, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨a, Or.inl ⟨hL i _, by rw [c.val_flip, mul_inv_cancel_right]⟩⟩
  have hsucc : ∀ x a, v x (a + 1) =
      v x a * c.val i (T^[a] x) * c.val j (L i (T^[a] x)) := fun x a => by
    simp [hv x a 1, v, FlipCochain.value, roundList, flipValue, mul_assoc]
  have hWj : ∀ x y q, W x y q → W x (L j y) (q * c.val j y) := by
    rintro x y q ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · obtain ⟨b, hb, e⟩ := hwrap x a
      obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      refine ⟨b, Or.inr ⟨?_, ?_⟩⟩
      · rw [← e, Function.iterate_succ_apply']
        exact hL j _
      · rw [← huniq x _ _ e, ← e, hsucc, show T^[b + 1] x = L j (L i (T^[b] x)) from
          Function.iterate_succ_apply' .., c.val_flip, mul_inv_cancel_right]
    · exact ⟨a + 1, Or.inl ⟨(Function.iterate_succ_apply' T a x).symm, (hsucc x a).symm⟩⟩
  let S : Setoid X := Relation.EqvGen.setoid fun x y => y = L i x ∨ y = L j x
  have hall : ∀ x y, S x y → ∀ z, (∃ q, W z x q) ↔ ∃ q, W z y q := by
    intro x y hxy
    induction hxy with
    | rel x y h =>
      intro z
      rcases h with rfl | rfl
      · exact ⟨fun ⟨q, h⟩ => ⟨_, hWi z x q h⟩,
          fun ⟨q, h⟩ => ⟨_, hL i x ▸ hWi z _ q h⟩⟩
      · exact ⟨fun ⟨q, h⟩ => ⟨_, hWj z x q h⟩,
          fun ⟨q, h⟩ => ⟨_, hL j x ▸ hWj z _ q h⟩⟩
    | refl x => exact fun z => Iff.rfl
    | symm x y _ ih => exact fun z => (ih z).symm
    | trans x y z _ _ ih ih' => exact fun w => (ih w).trans (ih' w)
  let base : X → X := fun y => (Quotient.mk S y).out
  have hex : ∀ y, ∃ q, W (base y) y q := fun y =>
    (hall _ _ (Quotient.mk_out (s := S) y) (base y)).1 ⟨v (base y) 0, 0, Or.inl ⟨rfl, rfl⟩⟩
  choose Q hQ using hex
  refine ⟨Q, fun x => ⟨hW (base x) _ _ _ ?_ (hWi _ x _ (hQ x)),
    hW (base x) _ _ _ ?_ (hWj _ x _ (hQ x))⟩⟩
  · have e : base (L i x) = base x :=
      congrArg Quotient.out (Quotient.sound (s := S) (.symm _ _ (.rel _ _ (Or.inl rfl))))
    exact e ▸ hQ (L i x)
  · have e : base (L j x) = base x :=
      congrArg Quotient.out (Quotient.sound (s := S) (.symm _ _ (.rel _ _ (Or.inr rfl))))
    exact e ▸ hQ (L j x)

end Potential

variable {Φ G : Type} [Group G] (r₀ τ r₂ : Perm Φ) (shift : Φ → G)

/-- The flips of the lift: across the polygon the group element moves by the shift. -/
def liftedFlips : Fin 3 → Perm (Φ × G) := fun k =>
  if k = 0 then r₀.prodCongr (Equiv.refl G) else if k = 1 then τ.prodCongr (Equiv.refl G) else
    { toFun := fun x => (r₂ x.1, x.2 * shift x.1)
      invFun := fun x => (r₂.symm x.1, x.2 * (shift (r₂.symm x.1))⁻¹)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }

variable {r₀ τ r₂ shift}

/-- **The lift of a developing surface is simply connected.** -/
theorem isFlipSimplyConnected_of_develops [Finite Φ] (hD : FlagMove.Develops r₀ τ r₂ shift)
    (h : IsFlagSurface r₀ τ r₂) {U : Φ → G} (hU : ∀ φ, shift φ = U φ * (U (r₂ φ))⁻¹)
    (hUτ : ∀ φ, U (τ φ) = U φ) (hshift : ∀ φ, shift (r₀ φ) = shift φ) :
    IsFlipSimplyConnected (liftedFlips r₀ τ r₂ shift) := by
  set L := liftedFlips r₀ τ r₂ shift
  intro H _ c φ₀ l hend
  have h0 : ∀ x : Φ × G, L 0 x = (r₀ x.1, x.2) := fun x => rfl
  have h1 : ∀ x : Φ × G, L 1 x = (τ x.1, x.2) := fun x => rfl
  have h2 : ∀ x : Φ × G, L 2 x = (r₂ x.1, x.2 * shift x.1) := fun x => rfl
  have hL : ∀ k, Function.Involutive (L k) := by
    intro k x
    fin_cases k
    · show L 0 (L 0 x) = x
      simp [h0, h.invol₀]
    · show L 1 (L 1 x) = x
      simp [h1, h.invol₁]
    · show L 2 (L 2 x) = x
      simp [h2, hU, h.invol₂, mul_assoc]
  have hfree : ∀ k x, L k x ≠ x := by
    intro k x e
    have := congrArg Prod.fst e
    fin_cases k
    exacts [h.ne₀ _ this, h.ne₁ _ this, h.ne₂ _ this]
  -- two flips turn round finitely when a function of the lifted flags shows the group element
  have hperiod : ∀ (i j : Fin 3) (s : Φ → G) (σ : Perm Φ),
      (∀ x, (L j (L i x)).1 = σ x.1) → (∀ x, (L j (L i x)).2 * s (σ x.1) = x.2 * s x.1) →
      ∀ x, ∃ n, 0 < n ∧ (L j ∘ L i)^[n] x = x := by
    intro i j s σ hσ hs x
    have key : ∀ n, ((L j ∘ L i)^[n] x).1 = σ^[n] x.1 ∧
        ((L j ∘ L i)^[n] x).2 * s (σ^[n] x.1) = x.2 * s x.1 := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        simp only [Function.iterate_succ_apply', Function.comp_apply]
        refine ⟨by rw [hσ, ih.1], ?_⟩
        rw [← ih.1, hs, ih.1, ih.2]
    refine ⟨orderOf σ, orderOf_pos σ, ?_⟩
    have e : σ^[orderOf σ] x.1 = x.1 := by
      rw [← Perm.coe_pow, pow_orderOf_eq_one]
      rfl
    obtain ⟨k1, k2⟩ := key (orderOf σ)
    rw [e] at k1 k2
    exact Prod.ext k1 (mul_right_cancel k2)
  obtain ⟨Q, hQ⟩ := exists_circlePotential c hL (i := 1) (j := 2) (by decide) (hfree 1) (hfree 2)
    (hperiod 1 2 U (r₂ * τ) (fun x => rfl) fun x => by simp [h1, h2, hU, hUτ, mul_assoc])
  obtain ⟨P', hP'⟩ := exists_circlePotential c hL (i := 0) (j := 1) (by decide) (hfree 0) (hfree 1)
    (hperiod 0 1 1 (τ * r₀) (fun x => rfl) fun x => by simp [h0, h1])
  -- the gauged cochain is an edge cocycle
  have hc₀ : ∀ x, c.val 0 x * c.val 2 (L 0 x) = c.val 2 x * c.val 0 (L 2 x) := fun x => by
    have hcomm : ∀ y, L 2 (L 0 y) = L 0 (L 2 y) := fun y => by
      simp [h0, h2, hshift, h.comm]
    have hr := c.round 0 2 x 2 (by decide) (by simp [roundList, hcomm, hL 0 _, hL 2 _])
    simp only [roundList, flipValue, mul_one] at hr
    rw [hcomm x, c.val_flip 0 (L 2 x), hL 0 (L 2 x), c.val_flip 2 x] at hr
    rw [← mul_inv_eq_one, mul_inv_rev]
    simpa [mul_assoc] using hr
  obtain ⟨P, hP₁, hP₂, hP⟩ := hD H (fun ψ k => P' (ψ, k) * (Q (ψ, k))⁻¹)
    (fun ψ k => by
      show P' (L 1 (ψ, k)) * (Q (L 1 (ψ, k)))⁻¹ = _
      rw [(hP' _).2, (hQ _).1]
      group)
    (fun ψ k => by
      have hgauge : ∀ x, (P' x * (Q x)⁻¹)⁻¹ * (P' (L 0 x) * (Q (L 0 x))⁻¹) =
          Q x * c.val 0 x * (Q (L 0 x))⁻¹ := fun x => by
        rw [(hP' x).1]
        group
      refine (hgauge (L 2 (ψ, k))).trans (Eq.trans ?_ (hgauge (ψ, k)).symm)
      have e : L 0 (L 2 (ψ, k)) = L 2 (L 0 (ψ, k)) := by simp [h0, h2, hshift, h.comm]
      rw [e, (hQ (ψ, k)).2, (hQ (L 0 (ψ, k))).2, mul_assoc (Q _), ← hc₀]
      group)
  -- a potential of the cochain
  let R : Φ × G → H := fun x => P x.1 x.2 * Q x
  have hR : ∀ k x, R (L k x) = R x * c.val k x := by
    intro k x
    fin_cases k
    · show P (r₀ x.1) x.2 * Q (L 0 x) = _
      have := hP x.1 x.2
      rw [inv_mul_eq_iff_eq_mul] at this
      rw [this, show (r₀ x.1, x.2) = L 0 x from rfl, (hP' x).1]
      simp only [R]
      group
      rfl
    · show P (τ x.1) x.2 * Q (L 1 x) = _
      rw [hP₁, (hQ x).1, ← mul_assoc]
      rfl
    · show P (r₂ x.1) (x.2 * shift x.1) * Q (L 2 x) = _
      rw [hP₂, (hQ x).2, ← mul_assoc]
      rfl
  have key : ∀ x m, R x * c.value x m = R (flipEnd L x m) := mul_value c R hR
  have := key φ₀ l
  rw [hend] at this
  exact mul_eq_left.1 this

end NormalSurfaces.Haken
