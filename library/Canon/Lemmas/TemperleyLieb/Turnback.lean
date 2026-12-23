import Canon.Lemmas.TemperleyLieb.TLBasic
import Canon.Lemmas.TemperleyLieb.Rank
import Canon.Lemmas.TemperleyLieb.GeneratorRelations

/-!
# Turnbacks: diagrams with an arc on one side, and combinations killed by the generators

A diagram with an arc between two bottom points absorbs a generator composed before it, up to
the loop value; likewise on top. Hence a combination `f` of `(n, n)`-diagrams that is killed by
all generators on one side, over a ring in which the loop value is a unit (needed only when
`2 ≤ n`, as otherwise there are no such arcs), kills every diagram that has an arc on that side.
This gives the orthogonality properties of the Jones–Wenzl
idempotents in the Temperley–Lieb category in a form that does not mention them:

* `compose_eq_zero_of_lt`, `compose_eq_zero_of_lt'`: such an `f` kills all morphisms from, or to,
  fewer than `n` points;
* `compose_eq_smul_of_forall_gen'`: composing any combination `x` of `(n, n)`-diagrams with an
  `f` killed by the generators composed before it gives the coefficient of the identity diagram
  in `x` times `f`;
* `Diagram.exists_comp_eq_cupCap`, `exists_compose_eq_single_cupCap`: the last generator on
  `n + 2` strands factors through `n` strands.

Everything is stated for combinations of diagrams and `compose`; on morphisms of the
Temperley–Lieb category the statements apply as they stand, composition there being `compose`.
-/

namespace TemperleyLiebB

universe u

variable {k : Type u} [CommRing k] {δ : k} {n l : ℕ}

/-- A generator composed with a diagram that has an arc between the bottom points `a`, `a + 1`
gives `δ` times the diagram. -/
theorem compose_cupCap_single_of_bottom_arc (a : ℕ) (h : a + 1 < n) (D : Diagram n l)
    (hD : D.1 (Sum.inl ⟨a, Nat.lt_of_succ_lt h⟩) = Sum.inl ⟨a + 1, h⟩) :
    compose δ (Finsupp.single (Diagram.cupCap a h) (1 : k)) (Finsupp.single D (1 : k)) =
      δ • (Finsupp.single D (1 : k) : Diagram n l →₀ k) := by
  rw [compose_single_single, Diagram.cupCap_comp_of_bottom_arc a h D hD,
    Diagram.cupCap_loops_of_bottom_arc a h D hD]
  simp

/-- A diagram that has an arc between the top points `a`, `a + 1`, composed with a generator,
gives `δ` times the diagram. -/
theorem compose_single_cupCap_of_top_arc (a : ℕ) (h : a + 1 < n) (D : Diagram l n)
    (hD : D.1 (Sum.inr ⟨a, Nat.lt_of_succ_lt h⟩) = Sum.inr ⟨a + 1, h⟩) :
    compose δ (Finsupp.single D (1 : k)) (Finsupp.single (Diagram.cupCap a h) (1 : k)) =
      δ • (Finsupp.single D (1 : k) : Diagram l n →₀ k) := by
  rw [compose_single_single, Diagram.comp_cupCap_of_top_arc a h D hD,
    Diagram.loops_cupCap_of_top_arc a h D hD]
  simp

/-- A combination of `(n, n)`-diagrams killed by the generators composed after it kills every
diagram with an arc between two bottom points. -/
theorem compose_single_eq_zero_of_bottom_arc (hδ : 2 ≤ n → IsUnit δ) (f : Diagram n n →₀ k)
    (hf : ∀ (a : ℕ) (h : a + 1 < n),
      compose δ f (Finsupp.single (Diagram.cupCap a h) (1 : k)) = 0)
    (D : Diagram n l) (hD : ∃ a a', D.1 (Sum.inl a) = Sum.inl a') :
    compose δ f (Finsupp.single D (1 : k)) = 0 := by
  obtain ⟨a, a', haa'⟩ := hD
  obtain ⟨i, hi, hfi⟩ := D.2.exists_inl_succ haa'
  obtain ⟨c, hc⟩ := (hδ (by omega)).exists_left_inv
  have h1 := compose_cupCap_single_of_bottom_arc (k := k) (δ := δ) i hi D hfi
  have h2 : (Finsupp.single D (1 : k) : Diagram n l →₀ k) =
      c • compose δ (Finsupp.single (Diagram.cupCap i hi) (1 : k)) (Finsupp.single D (1 : k)) := by
    rw [h1, smul_smul, hc, one_smul]
  rw [h2, map_smul, ← compose_assoc, hf, map_zero, LinearMap.zero_apply, smul_zero]

/-- A combination of `(n, n)`-diagrams killed by the generators composed before it kills every
diagram with an arc between two top points. -/
theorem compose_single_eq_zero_of_top_arc (hδ : 2 ≤ n → IsUnit δ) (f : Diagram n n →₀ k)
    (hf : ∀ (a : ℕ) (h : a + 1 < n),
      compose δ (Finsupp.single (Diagram.cupCap a h) (1 : k)) f = 0)
    (D : Diagram l n) (hD : ∃ b b', D.1 (Sum.inr b) = Sum.inr b') :
    compose δ (Finsupp.single D (1 : k)) f = 0 := by
  obtain ⟨b, b', hbb'⟩ := hD
  obtain ⟨i, hi, hfi⟩ := D.2.exists_inr_succ hbb'
  obtain ⟨c, hc⟩ := (hδ (by omega)).exists_left_inv
  have h1 := compose_single_cupCap_of_top_arc (k := k) (δ := δ) i hi D hfi
  have h2 : (Finsupp.single D (1 : k) : Diagram l n →₀ k) =
      c • compose δ (Finsupp.single D (1 : k)) (Finsupp.single (Diagram.cupCap i hi) (1 : k)) := by
    rw [h1, smul_smul, hc, one_smul]
  rw [h2, map_smul, LinearMap.smul_apply, compose_assoc, hf, map_zero, smul_zero]

/-- A combination of `(n, n)`-diagrams killed by the generators composed before it kills every
morphism from fewer than `n` points. -/
theorem compose_eq_zero_of_lt (hδ : 2 ≤ n → IsUnit δ) (hl : l < n) (f : Diagram n n →₀ k)
    (hf : ∀ (a : ℕ) (h : a + 1 < n),
      compose δ (Finsupp.single (Diagram.cupCap a h) (1 : k)) f = 0)
    (x : Diagram l n →₀ k) : compose δ x f = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add y₁ y₂ h₁ h₂ => rw [map_add, LinearMap.add_apply, h₁, h₂, add_zero]
  | single D r =>
    have h1 : (Finsupp.single D r : Diagram l n →₀ k) = r • Finsupp.single D 1 := by simp
    rw [h1, map_smul, LinearMap.smul_apply,
      compose_single_eq_zero_of_top_arc hδ f hf D (exists_inr_inr_of_lt D.2.1 hl), smul_zero]

/-- A combination of `(n, n)`-diagrams killed by the generators composed after it kills every
morphism to fewer than `n` points. -/
theorem compose_eq_zero_of_lt' (hδ : 2 ≤ n → IsUnit δ) (hl : l < n) (f : Diagram n n →₀ k)
    (hf : ∀ (a : ℕ) (h : a + 1 < n),
      compose δ f (Finsupp.single (Diagram.cupCap a h) (1 : k)) = 0)
    (x : Diagram n l →₀ k) : compose δ f x = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add y₁ y₂ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
  | single D r =>
    have h1 : (Finsupp.single D r : Diagram n l →₀ k) = r • Finsupp.single D 1 := by simp
    rw [h1, map_smul,
      compose_single_eq_zero_of_bottom_arc hδ f hf D (exists_inl_inl_of_lt D.2.1 hl), smul_zero]

/-- A diagram on `n` and `n` points other than the identity has an arc between two bottom
points. -/
theorem Diagram.exists_inl_inl_of_ne_id (D : Diagram n n) (hD : D ≠ Diagram.id n) :
    ∃ a a', D.1 (Sum.inl a) = Sum.inl a' := by
  by_contra hcon
  apply hD
  apply Subtype.ext
  exact D.2.eq_idPartner fun a a' h => hcon ⟨a, a', h⟩

/-- A diagram on `n` and `n` points other than the identity has an arc between two top points. -/
theorem Diagram.exists_inr_inr_of_ne_id (D : Diagram n n) (hD : D ≠ Diagram.id n) :
    ∃ b b', D.1 (Sum.inr b) = Sum.inr b' := by
  have h1 : D.flip ≠ Diagram.id n := by
    intro h
    apply hD
    rw [← Diagram.flip_flip D, h, Diagram.flip_id]
  obtain ⟨a, a', h⟩ := Diagram.exists_inl_inl_of_ne_id D.flip h1
  refine ⟨a, a', ?_⟩
  have h2 : flipPartner D.1 (Sum.inl a) = Sum.inl a' := h
  have := congrArg Sum.swap h2
  simpa [flipPartner] using this

/-- A combination `f` of `(n, n)`-diagrams killed by the generators composed before it absorbs
every combination `x` composed before it: the result is the coefficient of the identity diagram
in `x` times `f`. -/
theorem compose_eq_smul_of_forall_gen' (hδ : 2 ≤ n → IsUnit δ) (f : Diagram n n →₀ k)
    (hf : ∀ (a : ℕ) (h : a + 1 < n),
      compose δ (Finsupp.single (Diagram.cupCap a h) (1 : k)) f = 0)
    (x : Diagram n n →₀ k) : compose δ x f = x (Diagram.id n) • f := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add y₁ y₂ h₁ h₂ =>
    rw [map_add, LinearMap.add_apply, h₁, h₂, Finsupp.add_apply, add_smul]
  | single D r =>
    have h1 : (Finsupp.single D r : Diagram n n →₀ k) = r • Finsupp.single D 1 := by simp
    by_cases hD : D = Diagram.id n
    · subst hD
      rw [h1, map_smul, LinearMap.smul_apply, compose_id_left, Finsupp.smul_apply,
        Finsupp.single_eq_same, smul_eq_mul, mul_one]
    · rw [h1, map_smul, LinearMap.smul_apply, compose_single_eq_zero_of_top_arc hδ f hf D
        (Diagram.exists_inr_inr_of_ne_id D hD), smul_zero, Finsupp.smul_apply,
        Finsupp.single_eq_of_ne (Ne.symm hD), smul_zero, zero_smul]

/-- The last generator diagram on `n + 2` strands factors through `n` strands: it is a diagram
with a cap on the last two bottom points, followed by a diagram with a cup on the last two top
points, and no loop is closed. -/
theorem Diagram.exists_comp_eq_cupCap (n : ℕ) :
    ∃ (x : Diagram (n + 2) n) (y : Diagram n (n + 2)),
      x.comp y = Diagram.cupCap n (Nat.lt_succ_self (n + 1)) ∧ x.loops y = 0 := by
  let cap : Diagram 2 0 := ⟨Sum.map Fin.rev _root_.id, by decide⟩
  let cup : Diagram 0 2 := ⟨Sum.map _root_.id Fin.rev, by decide⟩
  have h1 : cap.comp cup = ⟨capCup, by decide⟩ := Subtype.ext (by decide)
  have h2 : cap.loops cup = 0 := by decide
  refine ⟨(Diagram.id n).tensor cap, (Diagram.id n).tensor cup, ?_, ?_⟩
  · rw [Diagram.tensor_comp, Diagram.id_comp, h1]
    apply Subtype.ext
    exact IsCupCapAt.eq (isPairing_tensorPartner (isPairing_idPartner n) isPairing_capCup)
      (isPairing_cupCapPartner n _) (isCupCapAt_capCup.idPartner_tensorPartner n)
      (isCupCapAt_cupCapPartner n _)
  · rw [Diagram.loops_tensor, Diagram.loops_id_left, h2]

/-- The last generator on `n + 2` strands is a composite of two morphisms through `n`
strands. -/
theorem exists_compose_eq_single_cupCap (δ : k) (n : ℕ) :
    ∃ (x : Diagram (n + 2) n →₀ k) (y : Diagram n (n + 2) →₀ k),
      compose δ x y = Finsupp.single (Diagram.cupCap n (Nat.lt_succ_self (n + 1))) 1 := by
  obtain ⟨x, y, hxy, hl⟩ := Diagram.exists_comp_eq_cupCap n
  refine ⟨Finsupp.single x 1, Finsupp.single y 1, ?_⟩
  rw [compose_single_single, hxy, hl]
  simp

end TemperleyLiebB
