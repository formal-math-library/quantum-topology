/-
Colouring semantics of stacking: a colouring of the boundary points is compatible with a pairing
when paired points have one colour. Stacking two pairings multiplies the 0/1 matrices that
record the compatible colourings, up to the factor (number of colours) ^ (closed loops).
-/
import Canon.Lemmas.TemperleyLieb.Pairing
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace TemperleyLiebB

variable {W : Type*} {C : Type*}

/-- A colouring is compatible with a pairing when the two ends of every arc have one colour. -/
def Compat (σ : W → W) (c : W → C) : Prop :=
  ∀ w, c (σ w) = c w

open Classical in
/-- The weight of a colouring: `1` if it is compatible with the pairing, else `0`. -/
noncomputable def wt (σ : W → W) (c : W → C) : ℕ :=
  if Compat σ c then 1 else 0

/-- Colour the two points `y`, `y'` with `a`: the result is compatible with `σ` exactly when the
colouring is compatible with the spliced pairing and, unless `y`, `y'` are the two ends of one
arc, `a` is the colour of the partner of `y`. -/
theorem compat_update_iff [DecidableEq W] {σ : W → W} {D : Set W} (h : IsPairing σ D) {y y' : W}
    (hy : y ∉ D) (hy' : y' ∉ D) (hne : y ≠ y') (c : W → C) (a : C) :
    Compat σ (Function.update (Function.update c y a) y' a) ↔
      Compat (splice σ y y') c ∧ (σ y ≠ y' → a = c (σ y)) := by
  obtain ⟨hinv, hfix⟩ := h
  unfold Compat splice
  simp only [Function.update_apply]
  constructor
  · intro H
    refine ⟨fun w => ?_, fun hn => ?_⟩
    · have := H w
      have := H y
      have := H y'
      grind
    · have := H y
      grind
  · rintro ⟨H, H'⟩ w
    have := H w
    have := H (σ y)
    have := H (σ y')
    grind

/-- Summing the weight over the colour given to two joined points: the weight of the spliced
pairing, times the number of colours if the two points were the ends of one arc. -/
theorem sum_wt_update [DecidableEq W] [Fintype C] {σ : W → W} {D : Set W} (h : IsPairing σ D)
    {y y' : W} (hy : y ∉ D) (hy' : y' ∉ D) (hne : y ≠ y') (c : W → C) :
    ∑ a : C, wt σ (Function.update (Function.update c y a) y' a) =
      (if σ y = y' then Fintype.card C else 1) * wt (splice σ y y') c := by
  classical
  simp only [wt, compat_update_iff h hy hy' hne]
  by_cases hl : σ y = y'
  · simp [hl]
  · simp only [hl, ne_eq, not_false_eq_true, forall_const, if_false, one_mul]
    by_cases hc : Compat (splice σ y y') c
    · simp [hc]
    · simp [hc]

/-- The sum of `f` over all ways to give one colour to the two points of each listed pair. -/
def sumOver [DecidableEq W] [Fintype C] : List (W × W) → ((W → C) → ℕ) → (W → C) → ℕ
  | [], f, c => f c
  | y :: L, f, c =>
    sumOver L (fun c' => ∑ a : C, f (Function.update (Function.update c' y.1 a) y.2 a)) c

/-- `sumOver` is linear in the summand. -/
theorem sumOver_mul_left [DecidableEq W] [Fintype C] (L : List (W × W)) :
    ∀ (k : ℕ) (f : (W → C) → ℕ) (c : W → C),
      sumOver L (fun c' => k * f c') c = k * sumOver L f c := by
  induction L with
  | nil => intro k f c; rfl
  | cons y L ih =>
    intro k f c
    simp only [sumOver, ← Finset.mul_sum]
    exact ih k _ c

/-- Joining a list of pairs, summed over the colours of the joined points: the weight of the
resulting pairing times (number of colours) ^ (loops closed on the way). -/
theorem sumOver_wt [DecidableEq W] [Fintype C] (L : List (W × W)) :
    ∀ (σ : W → W) (n : ℕ) (D : Set W), IsPairing σ D → Joinable D L → ∀ c : W → C,
      Fintype.card C ^ n * sumOver L (wt σ) c =
        Fintype.card C ^ (L.foldl joinStep (σ, n)).2 * wt (L.foldl joinStep (σ, n)).1 c := by
  induction L with
  | nil => intro σ n D _ _ c; rfl
  | cons y L ih =>
    intro σ n D h hj c
    obtain ⟨h1, h2, h3, h4⟩ := hj
    have hloc : (fun c' : W → C =>
        ∑ a : C, wt σ (Function.update (Function.update c' y.1 a) y.2 a)) =
        fun c' => (if σ y.1 = y.2 then Fintype.card C else 1) * wt (splice σ y.1 y.2) c' :=
      funext fun c' => sum_wt_update h h1 h2 h3 c'
    have key := ih (splice σ y.1 y.2) (if σ y.1 = y.2 then n + 1 else n) _
      (isPairing_splice h h1 h2 h3) h4 c
    have e : List.foldl joinStep (σ, n) (y :: L) =
        List.foldl joinStep (splice σ y.1 y.2, if σ y.1 = y.2 then n + 1 else n) L := rfl
    rw [e, ← key]
    simp only [sumOver]
    rw [hloc, sumOver_mul_left]
    by_cases hl : σ y.1 = y.2
    · simp only [hl, if_true, pow_succ]; ring
    · simp only [hl, if_false, one_mul]

/-- Give the colour `β j` to the two points of the `j`-th pair, for every `j`. -/
def paint [DecidableEq W] : (m : ℕ) → (Fin m → W × W) → (Fin m → C) → (W → C) → W → C
  | 0, _, _, c => c
  | m + 1, g, β, c =>
    Function.update (Function.update (paint m (fun j => g j.succ) (fun j => β j.succ) c)
      (g 0).1 (β 0)) (g 0).2 (β 0)

/-- `sumOver` along a family of pairs indexed by `Fin m` is a sum over colourings of `Fin m`. -/
theorem sumOver_map_finRange [DecidableEq W] [Fintype C] :
    ∀ (m : ℕ) (g : Fin m → W × W) (f : (W → C) → ℕ) (c : W → C),
      sumOver ((List.finRange m).map g) f c = ∑ β : Fin m → C, f (paint m g β c) := by
  intro m
  induction m with
  | zero =>
    intro g f c
    simp [sumOver, paint]
  | succ m ih =>
    intro g f c
    rw [List.finRange_succ, List.map_cons, List.map_map]
    simp only [sumOver]
    have := ih (fun j => g j.succ)
      (fun c' => ∑ a : C, f (Function.update (Function.update c' (g 0).1 a) (g 0).2 a)) c
    rw [show (g ∘ Fin.succ) = fun j => g j.succ from rfl, this]
    rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => C)
      (fun p : C × (Fin m → C) => f (paint (m + 1) g (Fin.cons p.1 p.2) c))
      (fun β => f (paint (m + 1) g β c)) (fun p => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun a _ => ?_
    simp [paint]

/-- Painting does not touch the points outside the pairs. -/
theorem paint_of_not_mem [DecidableEq W] :
    ∀ (m : ℕ) (g : Fin m → W × W) (β : Fin m → C) (c : W → C) (w : W),
      (∀ j, w ≠ (g j).1 ∧ w ≠ (g j).2) → paint m g β c w = c w := by
  intro m
  induction m with
  | zero => intro g β c w _; rfl
  | succ m ih =>
    intro g β c w hw
    simp only [paint]
    rw [Function.update_of_ne (hw 0).2, Function.update_of_ne (hw 0).1]
    exact ih _ _ c w fun j => hw j.succ

/-- Painting gives the `j`-th colour to both points of the `j`-th pair, when all the points
are distinct. -/
theorem paint_of_mem [DecidableEq W] :
    ∀ (m : ℕ) (g : Fin m → W × W) (β : Fin m → C) (c : W → C),
      (∀ i j, (g i).1 ≠ (g j).2) → (∀ i j, (g i).1 = (g j).1 → i = j) →
      (∀ i j, (g i).2 = (g j).2 → i = j) →
      ∀ j, paint m g β c (g j).1 = β j ∧ paint m g β c (g j).2 = β j := by
  intro m
  induction m with
  | zero => intro g β c _ _ _ j; exact j.elim0
  | succ m ih =>
    intro g β c h12 h1 h2 j
    simp only [paint]
    refine Fin.cases ?_ (fun j => ?_) j
    · constructor
      · rw [Function.update_of_ne (h12 0 0), Function.update_self]
      · rw [Function.update_self]
    · have hj := ih (fun j => g j.succ) (fun j => β j.succ) c (fun i j => h12 i.succ j.succ)
        (fun i j e => Fin.succ_injective _ (h1 _ _ e)) (fun i j e => Fin.succ_injective _
            (h2 _ _ e)) j
      constructor
      · rw [Function.update_of_ne (h12 j.succ 0), Function.update_of_ne
          (fun e => Fin.succ_ne_zero j (h1 _ _ e))]
        exact hj.1
      · rw [Function.update_of_ne (fun e => Fin.succ_ne_zero j (h2 _ _ e)),
          Function.update_of_ne (fun e => h12 0 j.succ e.symm)]
        exact hj.2

end TemperleyLiebB
