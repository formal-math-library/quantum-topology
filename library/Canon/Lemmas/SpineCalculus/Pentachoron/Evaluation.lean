/-
The cyclic state sum of the boundary of the 4-simplex by the pentagon identity.
-/
import Canon.Lemmas.SpineCalculus.Pentachoron.Basic
import Canon.Lemmas.SpineCalculus.Dilogarithm.Orthogonality
import Canon.Lemmas.SpineCalculus.Dilogarithm.Pentagon
import Canon.Lemmas.SpineCalculus.Dilogarithm.Roots

/-!
# The state sum on the boundary of the 4-simplex

With one sign on the tetrahedra `0, 2, 4` and the other on `1, 3`, the latter without charge on
the first two pairs of edges, the three positive tetrahedra contract by the pentagon identity to
two, which the negative ones cancel: the sum over the states of the ten faces is `N³` times a
phase, and moving the charges of the positive ones multiplies it by a known character.

## Main results

* `SpineCalculus.Pentachoron.pairCharge k`: the charges, depending on an integer `k`.
* `SpineCalculus.Pentachoron.exists_contraction`: the sum over the states of the faces.
* `SpineCalculus.Pentachoron.labelRoots`: roots for five points of the projective line.
-/

noncomputable section

open Finset SpineCalculus.Dilogarithm

namespace SpineCalculus.Pentachoron

variable {N : ℕ} [NeZero N]

/-- The face opposite to the vertex at the place `k` of the tetrahedron `i`. -/
def face (i : Fin 5) (k : Fin 4) : Pair := (side.symm (i, k)).1

/-- The charges on the pairs of edges `v₀v₁, v₂v₃`, `v₁v₂, v₀v₃` and `v₀v₂, v₁v₃` of the five
tetrahedra: for each `k` they have the same sum around every edge. -/
def pairCharge (k : ℤ) : Fin 5 → Fin 3 → ℤ :=
  ![![k, -k, 1], ![0, 0, 1], ![-k, 0, 1 + k], ![0, 0, 1], ![k, -k, 1]]

/-- The entry of the tetrahedron `i` in a state of the faces. -/
def entry (N : ℕ) [NeZero N] (P : Fin 5 → Prop) [DecidablePred P] (q : Fin 5 → Fin 3 → ℂ) (k : ℤ)
    (σ : Pair → ZMod N) (i : Fin 5) : ℂ :=
  dilogEntry N (P i) (q i) (pairCharge k i 0) (pairCharge k i 1)
    (σ (face i 3)) (σ (face i 1)) (σ (face i 2)) (σ (face i 0))

/-- The states of the ten faces as ten variables. -/
def stateEquiv (X : Type*) : (X × X × X × X × X × X × X × X × X × X) ≃ (Pair → X) where
  toFun x f :=
    let (α, β, γ, ε, φ, δ, m, n, k, g) := x
    ![![m, δ, k, φ, n], ![δ, m, γ, g, β], ![k, γ, m, ε, m], ![φ, g, ε, m, α], ![n, β, m, α, m]]
      f.1.1 f.1.2
  invFun σ := (σ ⟨(3, 4), by decide⟩, σ ⟨(1, 4), by decide⟩, σ ⟨(1, 2), by decide⟩,
    σ ⟨(2, 3), by decide⟩, σ ⟨(0, 3), by decide⟩, σ ⟨(0, 1), by decide⟩, σ ⟨(2, 4), by decide⟩,
    σ ⟨(0, 4), by decide⟩, σ ⟨(0, 2), by decide⟩, σ ⟨(1, 3), by decide⟩)
  left_inv := fun ⟨_, _, _, _, _, _, _, _, _, _⟩ => rfl
  right_inv σ := by
    funext ⟨⟨a, b⟩, h⟩
    fin_cases a <;> fin_cases b <;> first | exact absurd h (by decide) | rfl

/-- The ten variables at the five tetrahedra. -/
theorem prod_entry (P : Fin 5 → Prop) [DecidablePred P] (q : Fin 5 → Fin 3 → ℂ) (c : ℤ)
    (α β γ ε φ δ m n k g : ZMod N) :
    ∏ i, entry N P q c (stateEquiv _ (α, β, γ, ε, φ, δ, m, n, k, g)) i =
      dilogEntry N (P 4) (q 4) c (-c) α β m n * dilogEntry N (P 2) (q 2) (-c) 0 m γ ε k *
          dilogEntry N (P 0) (q 0) c (-c) n k φ δ *
        (dilogEntry N (P 1) (q 1) 0 0 β γ g δ * dilogEntry N (P 3) (q 3) 0 0 α g ε φ) := by
  rw [Fin.prod_univ_five]
  change dilogEntry N (P 0) (q 0) c (-c) n k φ δ * dilogEntry N (P 1) (q 1) 0 0 β γ g δ *
      dilogEntry N (P 2) (q 2) (-c) 0 m γ ε k * dilogEntry N (P 3) (q 3) 0 0 α g ε φ *
      dilogEntry N (P 4) (q 4) c (-c) α β m n = _
  ring

/-- Two products over the states of three faces each, with two common faces. -/
theorem sum_reorder {X : Type*} [Fintype X] (A B : X → X → X → X → X → ℂ) :
    ∑ α, ∑ β, ∑ γ, ∑ ε, ∑ φ, ∑ δ, ∑ g, ∑ g', A β γ δ g g' * B α ε φ g g' =
      ∑ g, ∑ g', (∑ β, ∑ γ, ∑ δ, A β γ δ g g') * ∑ α, ∑ ε, ∑ φ, B α ε φ g g' := by
  simp only [sum_mul]
  simp only [mul_sum]
  let e : (X × X × X × X × X × X × X × X) ≃ X × X × X × X × X × X × X × X :=
    { toFun := fun (α, β, γ, ε, φ, δ, g, g') => (g, g', β, γ, δ, α, ε, φ)
      invFun := fun (g, g', β, γ, δ, α, ε, φ) => (α, β, γ, ε, φ, δ, g, g')
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := Fintype.sum_equiv e (fun x => A x.2.1 x.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1
      x.2.2.2.2.2.2.2 * B x.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2)
    (fun y => A y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.1 y.2.1 *
      B y.2.2.2.2.2.1 y.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2 y.1 y.2.1) fun _ => rfl
  simpa only [Fintype.sum_prod_type] using h

/-- **The contraction.** For roots in the five monomial relations, the sum over the states is
`N³` times an `N`-th root of unity and `ζ ^ -(k / 2)²`. -/
theorem exists_contraction (hN : Odd N) (P : Fin 5 → Prop) [DecidablePred P]
    (hP : ∀ i, P i ↔ i = 0 ∨ i = 2 ∨ i = 4) {q : Fin 5 → Fin 3 → ℂ} {u v : Fin 5 → ℂ}
    (hq : ∀ i, q i 0 ^ N + q i 1 ^ N + q i 2 ^ N = 0) (h : ∀ i j, q i j ≠ 0)
    (hqu : ∀ t, q t 1 / -(q t 2) = u t) (hqv : ∀ t, q t 0 / -(q t 2) = v t)
    (hu1 : u 1 = u 0 * u 2) (hu3 : u 3 = u 2 * u 4) (hv0 : v 0 = u 4 * v 1)
    (hv4 : v 4 = u 0 * v 3) (hv2 : v 2 = v 1 * v 3) :
    ∃ ξ : ℂ, ξ ^ N = 1 ∧ ∀ c : ℤ, ∑ σ : Pair → ZMod N, ∏ i, entry N P q c σ i =
      chi N (-(half N * (c : ZMod N) * (half N * (c : ZMod N)))) * ξ * (N : ℂ) ^ 3 := by
  have hc : ∀ t, u t ^ N + v t ^ N = 1 := fun t => by
    rw [← hqu, ← hqv, div_neg, div_neg, ← neg_div, ← neg_div]
    exact curve_of_roots hN (hq t) (h t 2)
  obtain ⟨ξ, hξ, hpent'⟩ := exists_dilogEntry_pentagon hN hqu hqv hc
    (fun t => hqu t ▸ div_ne_zero (h t 1) (neg_ne_zero.2 (h t 2)))
    (fun t => hqv t ▸ div_ne_zero (h t 0) (neg_ne_zero.2 (h t 2))) hu1 hu3 hv0 hv4 hv2
  refine ⟨ξ, hξ, fun c => ?_⟩
  have hpent : ∀ α β γ ε φ δ : ZMod N,
      ∑ m, ∑ n, ∑ k, dilogEntry N True (q 4) c (-c) α β m n *
          dilogEntry N True (q 2) (-c) 0 m γ ε k * dilogEntry N True (q 0) c (-c) n k φ δ =
        chi N (-(half N * (c : ZMod N) * (half N * (c : ZMod N)))) * ξ *
          ∑ g, dilogEntry N True (q 1) 0 0 β γ g δ * dilogEntry N True (q 3) 0 0 α g ε φ :=
    hpent' ![c, 0, -c, 0, c] ![-c, 0, 0, 0, -c] (by simp) (by simp) (by simp) (by simp) (by simp)
  set η := chi N (-(half N * (c : ZMod N) * (half N * (c : ZMod N)))) * ξ
  have hpos : ∀ i, P i → ∀ c₀ c₁ α β γ δ, dilogEntry N (P i) (q i) c₀ c₁ α β γ δ =
      dilogEntry N True (q i) c₀ c₁ α β γ δ := fun i hi c₀ c₁ α β γ δ => by
    simp only [dilogEntry, chargeKernel, hi, if_true]
  have orth : ∀ i, ¬ P i → ∀ g g' : ZMod N,
      ∑ b, ∑ c, ∑ d, dilogEntry N True (q i) 0 0 b c g' d * dilogEntry N (P i) (q i) 0 0 b c g d =
        if g = g' then (N : ℂ) else 0 := fun i hi g g' => by
    rw [sum_congr rfl fun b _ => sum_comm, sum_comm, sum_congr rfl fun d _ => show
      ∑ b, ∑ c, dilogEntry N True (q i) 0 0 b c g' d * dilogEntry N (P i) (q i) 0 0 b c g d =
        if g = g' then 1 else 0 by
          simpa [eq_comm] using dilogEntry_orthogonal_lower (P := True) (P' := P i)
            (c₀ := 0) (c₁ := 0) hN (hq i) (h i 0) (h i 1) (h i 2) trivial hi g' d g d]
    split_ifs <;> simp [ZMod.card]
  have orth' : ∀ i, ¬ P i → ∀ g g' : ZMod N,
      ∑ a, ∑ e, ∑ f, dilogEntry N True (q i) 0 0 a g' e f * dilogEntry N (P i) (q i) 0 0 a g e f =
        if g = g' then (N : ℂ) else 0 := fun i hi g g' => by
    rw [sum_congr rfl fun a _ => show
      ∑ e, ∑ f, dilogEntry N True (q i) 0 0 a g' e f * dilogEntry N (P i) (q i) 0 0 a g e f =
        if g = g' then 1 else 0 by
          simpa [eq_comm] using dilogEntry_orthogonal_upper (P := True) (P' := P i)
            (c₀ := 0) (c₁ := 0) hN (hq i) (h i 0) (h i 1) (h i 2) trivial hi a g' a g]
    split_ifs <;> simp [ZMod.card]
  rw [← (stateEquiv (ZMod N)).sum_comp]
  simp only [Fintype.sum_prod_type, prod_entry, hpos 4 ((hP 4).2 (by decide)),
    hpos 2 ((hP 2).2 (by decide)), hpos 0 ((hP 0).2 (by decide))]
  calc _ = ∑ α, ∑ β, ∑ γ, ∑ ε, ∑ φ, ∑ δ,
        (∑ m, ∑ n, ∑ k, dilogEntry N True (q 4) c (-c) α β m n *
            dilogEntry N True (q 2) (-c) 0 m γ ε k * dilogEntry N True (q 0) c (-c) n k φ δ) *
          ∑ g, dilogEntry N (P 1) (q 1) 0 0 β γ g δ * dilogEntry N (P 3) (q 3) 0 0 α g ε φ := by
        refine sum_congr rfl fun α _ => sum_congr rfl fun β _ => sum_congr rfl fun γ _ =>
          sum_congr rfl fun ε _ => sum_congr rfl fun φ _ => sum_congr rfl fun δ _ => ?_
        simp only [sum_mul]
        simp only [mul_sum]
    _ = η * ∑ α, ∑ β, ∑ γ, ∑ ε, ∑ φ, ∑ δ, ∑ g, ∑ g',
        (dilogEntry N True (q 1) 0 0 β γ g' δ * dilogEntry N (P 1) (q 1) 0 0 β γ g δ) *
          (dilogEntry N True (q 3) 0 0 α g' ε φ * dilogEntry N (P 3) (q 3) 0 0 α g ε φ) := by
        simp only [hpent, mul_sum, sum_mul]
        refine sum_congr rfl fun α _ => sum_congr rfl fun β _ => sum_congr rfl fun γ _ =>
          sum_congr rfl fun ε _ => sum_congr rfl fun φ _ => sum_congr rfl fun δ _ =>
            sum_congr rfl fun g _ => sum_congr rfl fun g' _ => ?_
        ring
    _ = η * ∑ g, ∑ g', (∑ β, ∑ γ, ∑ δ,
          dilogEntry N True (q 1) 0 0 β γ g' δ * dilogEntry N (P 1) (q 1) 0 0 β γ g δ) *
        ∑ α, ∑ ε, ∑ φ,
          dilogEntry N True (q 3) 0 0 α g' ε φ * dilogEntry N (P 3) (q 3) 0 0 α g ε φ := by
        exact congrArg (η * ·) (sum_reorder
          (fun β γ δ g g' => dilogEntry N True (q 1) 0 0 β γ g' δ *
            dilogEntry N (P 1) (q 1) 0 0 β γ g δ)
          fun α ε φ g g' => dilogEntry N True (q 3) 0 0 α g' ε φ *
            dilogEntry N (P 3) (q 3) 0 0 α g ε φ)
    _ = _ := by
        have h1 : ¬ P 1 := fun hh => absurd ((hP 1).1 hh) (by decide)
        have h3 : ¬ P 3 := fun hh => absurd ((hP 3).1 hh) (by decide)
        simp only [orth 1 h1, orth' 3 h3]
        simp only [mul_ite, ite_mul, zero_mul, mul_zero, sum_ite_eq, mem_univ, if_true, sum_const,
          card_univ, ZMod.card, nsmul_eq_mul]
        ring

/-- The root of the bracket of the points with labels `a` and `b`. -/
def labelRoot (N : ℕ) (p : Fin 5 → ℂ) (a b : Fin 5) : ℂ :=
  Dilogarithm.edgeRoot N (p a - p b)

/-- The three roots of the tetrahedron `i` for five points `p` of `ℂ`. -/
def labelRoots (N : ℕ) (p : Fin 5 → ℂ) (i : Fin 5) : Fin 3 → ℂ :=
  ![labelRoot N p (i.succAbove 0) (i.succAbove 1) * labelRoot N p (i.succAbove 2) (i.succAbove 3),
    labelRoot N p (i.succAbove 1) (i.succAbove 2) * labelRoot N p (i.succAbove 0) (i.succAbove 3),
    -(labelRoot N p (i.succAbove 0) (i.succAbove 2) *
      labelRoot N p (i.succAbove 1) (i.succAbove 3))]

variable {p : Fin 5 → ℂ}

omit [NeZero N] in
omit [NeZero N] in
theorem labelRoot_ne_zero (hN : Odd N) (hp : Function.Injective p) {a b : Fin 5} (h : a ≠ b) :
    labelRoot N p a b ≠ 0 :=
  edgeRoot_ne_zero hN (sub_ne_zero.2 (hp.ne h))

omit [NeZero N] in
theorem labelRoots_ne_zero (hN : Odd N) (hp : Function.Injective p) (i : Fin 5) (j : Fin 3) :
    labelRoots N p i j ≠ 0 := by
  have h : ∀ a b : Fin 4, a ≠ b → labelRoot N p (i.succAbove a) (i.succAbove b) ≠ 0 := fun a b
      hab =>
    labelRoot_ne_zero hN hp (Fin.succAbove_right_injective.ne hab)
  fin_cases j <;> simp [labelRoots, h]

omit [NeZero N] in
theorem labelRoots_sum (hN : Odd N) (i : Fin 5) :
    labelRoots N p i 0 ^ N + labelRoots N p i 1 ^ N + labelRoots N p i 2 ^ N = 0 := by
  simp only [labelRoots, labelRoot, Matrix.cons_val, hN.neg_pow, mul_pow, edgeRoot_pow hN]
  ring

omit [NeZero N] in
theorem ratio_one (hN : Odd N) (hp : Function.Injective p) :
    labelRoots N p 1 1 / -(labelRoots N p 1 2) =
      labelRoots N p 0 1 / -(labelRoots N p 0 2) *
        (labelRoots N p 2 1 / -(labelRoots N p 2 2)) := by
  have h := fun a b hab => labelRoot_ne_zero (N := N) hN hp (a := a) (b := b) hab
  simp [labelRoots, Fin.succAbove]
  field_simp [h]

omit [NeZero N] in
theorem ratio_three (hN : Odd N) (hp : Function.Injective p) :
    labelRoots N p 3 1 / -(labelRoots N p 3 2) =
      labelRoots N p 2 1 / -(labelRoots N p 2 2) *
        (labelRoots N p 4 1 / -(labelRoots N p 4 2)) := by
  have h := fun a b hab => labelRoot_ne_zero (N := N) hN hp (a := a) (b := b) hab
  simp [labelRoots, Fin.succAbove]
  field_simp [h]

omit [NeZero N] in
theorem ratio_zero (hN : Odd N) (hp : Function.Injective p) :
    labelRoots N p 0 0 / -(labelRoots N p 0 2) =
      labelRoots N p 4 1 / -(labelRoots N p 4 2) *
        (labelRoots N p 1 0 / -(labelRoots N p 1 2)) := by
  have h := fun a b hab => labelRoot_ne_zero (N := N) hN hp (a := a) (b := b) hab
  simp [labelRoots, Fin.succAbove]
  field_simp [h]

omit [NeZero N] in
theorem ratio_four (hN : Odd N) (hp : Function.Injective p) :
    labelRoots N p 4 0 / -(labelRoots N p 4 2) =
      labelRoots N p 0 1 / -(labelRoots N p 0 2) *
        (labelRoots N p 3 0 / -(labelRoots N p 3 2)) := by
  have h := fun a b hab => labelRoot_ne_zero (N := N) hN hp (a := a) (b := b) hab
  simp [labelRoots, Fin.succAbove]
  field_simp [h]

omit [NeZero N] in
theorem ratio_two (hN : Odd N) (hp : Function.Injective p) :
    labelRoots N p 2 0 / -(labelRoots N p 2 2) =
      labelRoots N p 1 0 / -(labelRoots N p 1 2) *
        (labelRoots N p 3 0 / -(labelRoots N p 3 2)) := by
  have h := fun a b hab => labelRoot_ne_zero (N := N) hN hp (a := a) (b := b) hab
  simp [labelRoots, Fin.succAbove]
  field_simp [h]

/-- **The contraction for five points.** -/
theorem exists_contraction_points (hN : Odd N) (P : Fin 5 → Prop) [DecidablePred P]
    (hP : ∀ i, P i ↔ i = 0 ∨ i = 2 ∨ i = 4) (hp : Function.Injective p) {q : Fin 5 → Fin 3 → ℂ}
    (hq : ∀ i, ∃ l : ℂ, l ≠ 0 ∧ ∀ j, q i j = l * labelRoots N p i j) :
    ∃ ξ : ℂ, ξ ^ N = 1 ∧ ∀ c : ℤ, ∑ σ : Pair → ZMod N, ∏ i, entry N P q c σ i =
      chi N (-(half N * (c : ZMod N) * (half N * (c : ZMod N)))) * ξ * (N : ℂ) ^ 3 := by
  choose l hl hql using hq
  obtain ⟨ξ, hξ, h⟩ := exists_contraction hN P hP (q := labelRoots N p)
    (u := fun i => labelRoots N p i 1 / -(labelRoots N p i 2))
    (v := fun i => labelRoots N p i 0 / -(labelRoots N p i 2)) (labelRoots_sum hN)
    (labelRoots_ne_zero hN hp) (fun _ => rfl) (fun _ => rfl)
    (ratio_one hN hp) (ratio_three hN hp) (ratio_zero hN hp)
    (ratio_four hN hp) (ratio_two hN hp)
  refine ⟨ξ, hξ, fun c => h c ▸ sum_congr rfl fun σ _ => prod_congr rfl fun i _ => ?_⟩
  simp only [entry, show q i = fun j => l i * labelRoots N p i j from funext (hql i)]
  exact dilogEntry_smul _ (hl i) _ _ _ _ _ _ _

end SpineCalculus.Pentachoron

end
