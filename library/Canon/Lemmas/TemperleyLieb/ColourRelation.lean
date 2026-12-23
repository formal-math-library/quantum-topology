import Canon.TemperleyLieb.Compose
import Canon.Lemmas.TemperleyLieb.ComposeLaws
import Canon.Lemmas.TemperleyLieb.StackLaws
import Canon.Lemmas.TemperleyLieb.Interchange
import Canon.Lemmas.TemperleyLieb.TensorLaws

/-!
# Diagrams as relations between colourings

A Temperley–Lieb diagram is determined by the two-colourings of its boundary points that are
constant on its arcs. Here a colouring of `a` points is the restriction to the first `a`
natural numbers of a function `ℕ → Bool`, so that colourings of the objects `a + (b + c)` and
`a + b + c` are the same thing, and `IsRel f R` says that the morphism `f` is a single diagram
whose compatible colourings are the pairs related by `R`.

* `IsRel.ext`: a morphism is determined by its relation;
* `IsRel.comp`: the composite of two such morphisms, when the colouring of the middle points is
  determined by the colourings of the outer points, closes no loop and has the composite
  relation;
* `IsRel.tensor`: juxtaposition;
* `exists_compose_eq_smul_id_zero`: a composite without outer points is a power of the loop
  value, and the exponent counts the compatible colourings of the middle points.
-/

namespace TemperleyLiebB

open Sum

/-- The restriction of a colouring of the natural numbers to the first `a` points. -/
def colRestr (a : ℕ) (X : ℕ → Bool) : Fin a → Bool :=
  fun i => X i

/-- A colouring of `a` points, extended to the natural numbers by the colour `false`. -/
def colExt {a : ℕ} (U : Fin a → Bool) : ℕ → Bool :=
  fun t => if h : t < a then U ⟨t, h⟩ else false

/-- Restricting the extension of a colouring gives the colouring back. -/
theorem colRestr_colExt {a : ℕ} (U : Fin a → Bool) : colRestr a (colExt U) = U := by
  funext i
  simp [colRestr, colExt]

/-- The restriction of a colouring depends only on its values on the first points. -/
theorem colRestr_congr {a : ℕ} {X X' : ℕ → Bool} (h : ∀ i < a, X i = X' i) :
    colRestr a X = colRestr a X' :=
  funext fun i => h i i.2

/-- The extension of a colouring has the values of the colouring on the first points. -/
theorem colExt_apply {a : ℕ} (U : Fin a → Bool) {t : ℕ} (h : t < a) : colExt U t = U ⟨t, h⟩ := by
  simp [colExt, h]

section stack

variable {l m p : ℕ}

/-- Stacking two pairings such that the colouring of the middle points is determined by the
colourings of the outer points closes no loop, and the colourings of the outer points
compatible with the stack are those that extend to the middle points. -/
theorem stack_of_unique {σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m} {τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p}
    (hσ : IsPairing σ ∅) (hτ : IsPairing τ ∅)
    (huniq : ∀ (X : Fin l → Bool) (Y Y' : Fin m → Bool) (Z : Fin p → Bool),
      Compat σ (Sum.elim X Y) → Compat τ (Sum.elim Y Z) →
      Compat σ (Sum.elim X Y') → Compat τ (Sum.elim Y' Z) → Y = Y') :
    (stack σ τ).2 = 0 ∧ ∀ (X : Fin l → Bool) (Z : Fin p → Bool),
      Compat (stack σ τ).1 (Sum.elim X Z) ↔
        ∃ Y : Fin m → Bool, Compat σ (Sum.elim X Y) ∧ Compat τ (Sum.elim Y Z) := by
  classical
  have e1 := colMatrix_mul (C := Bool) hσ hτ
  rw [Fintype.card_bool] at e1
  have key : ∀ (X : Fin l → Bool) (Z : Fin p → Bool),
      (colMatrix Bool σ * colMatrix Bool τ) X Z =
        if ∃ Y : Fin m → Bool, Compat σ (Sum.elim X Y) ∧ Compat τ (Sum.elim Y Z) then 1 else 0 := by
    intro X Z
    rw [Matrix.mul_apply]
    unfold colMatrix wt
    by_cases hex : ∃ Y : Fin m → Bool, Compat σ (Sum.elim X Y) ∧ Compat τ (Sum.elim Y Z)
    · obtain ⟨Y, hY1, hY2⟩ := hex
      rw [if_pos ⟨Y, hY1, hY2⟩, Finset.sum_eq_single Y]
      · rw [if_pos hY1, if_pos hY2]
      · intro Y' _ hne
        by_cases h1 : Compat σ (Sum.elim X Y')
        · by_cases h2 : Compat τ (Sum.elim Y' Z)
          · exact absurd (huniq X Y' Y Z h1 h2 hY1 hY2) hne
          · rw [if_neg h2, mul_zero]
        · rw [if_neg h1, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ Y) h
    · rw [if_neg hex]
      refine Finset.sum_eq_zero fun Y _ => ?_
      by_cases h1 : Compat σ (Sum.elim X Y)
      · rw [if_neg (fun h2 => hex ⟨Y, h1, h2⟩), mul_zero]
      · rw [if_neg h1, zero_mul]
  have hconst : ∀ {a b : ℕ} (f : Fin a ⊕ Fin b → Fin a ⊕ Fin b),
      Compat f (Sum.elim (fun _ : Fin a => true) (fun _ : Fin b => true)) := by
    intro a b f w
    rcases w with w | w <;> rcases f _ with v | v <;> rfl
  have h0 : (stack σ τ).2 = 0 := by
    have h1 := congrFun (congrFun e1 (fun _ => true)) (fun _ => true)
    rw [key, if_pos ⟨fun _ => true, hconst σ, hconst τ⟩, Matrix.smul_apply, colMatrix_const,
      smul_eq_mul, mul_one] at h1
    exact (Nat.pow_right_injective (le_refl 2) (h1.symm.trans (pow_zero 2).symm))
  refine ⟨h0, fun X Z => ?_⟩
  have h1 := congrFun (congrFun e1 X) Z
  rw [key, h0, pow_zero, one_smul] at h1
  unfold colMatrix wt at h1
  constructor
  · intro hc
    by_contra hex
    rw [if_neg hex, if_pos hc] at h1
    exact absurd h1 (by decide)
  · intro hex
    by_contra hc
    rw [if_pos hex, if_neg hc] at h1
    exact absurd h1 (by decide)

end stack

variable {k : Type*} [CommRing k] {a b c d m : ℕ}

/-- The morphism `f` is a single diagram, and the colourings of its boundary points that are
constant on its arcs are the pairs of colourings related by `R`; a colouring of the bottom or
of the top points is the restriction of a colouring of the natural numbers. -/
def IsRel (f : Diagram a b →₀ k) (R : (ℕ → Bool) → (ℕ → Bool) → Prop) : Prop :=
  ∃ D : Diagram a b, f = Finsupp.single D 1 ∧
    ∀ X Y : ℕ → Bool, Compat D.1 (Sum.elim (colRestr a X) (colRestr b Y)) ↔ R X Y

/-- A single diagram has the relation of its compatible colourings. -/
theorem isRel_single (D : Diagram a b) :
    IsRel (Finsupp.single D (1 : k))
      (fun X Y => Compat D.1 (Sum.elim (colRestr a X) (colRestr b Y))) :=
  ⟨D, rfl, fun _ _ => Iff.rfl⟩

namespace IsRel

variable {f : Diagram a b →₀ k} {R R' : (ℕ → Bool) → (ℕ → Bool) → Prop}

/-- The relation of a morphism only depends on the colours of its boundary points. -/
theorem iff_of_eqOn (hf : IsRel f R) {X X' Y Y' : ℕ → Bool} (hX : ∀ i < a, X i = X' i)
    (hY : ∀ j < b, Y j = Y' j) : R X Y ↔ R X' Y' := by
  obtain ⟨D, -, hR⟩ := hf
  rw [← hR X Y, ← hR X' Y', colRestr_congr hX, colRestr_congr hY]

/-- Two morphisms with equivalent relations are equal. -/
theorem ext {g : Diagram a b →₀ k} (hf : IsRel f R) (hg : IsRel g R')
    (h : ∀ X Y, R X Y ↔ R' X Y) : f = g := by
  classical
  obtain ⟨D, rfl, hR⟩ := hf
  obtain ⟨D', rfl, hR'⟩ := hg
  have hD : D = D' := by
    refine Subtype.ext (colMatrix_injective D.isPairing D'.isPairing ?_)
    ext U V
    unfold colMatrix wt
    have h1 := (hR (colExt U) (colExt V)).trans ((h _ _).trans (hR' (colExt U) (colExt V)).symm)
    rw [colRestr_colExt, colRestr_colExt] at h1
    by_cases hc : Compat D.1 (Sum.elim U V)
    · rw [if_pos hc, if_pos (h1.1 hc)]
    · rw [if_neg hc, if_neg (fun hc' => hc (h1.2 hc'))]
  rw [hD]

/-- Composition: if the colouring of the middle points is determined, as `F X Z`, by the
colourings `X` and `Z` of the outer points, then the composite of two single diagrams is a
single diagram, no loop is closed, and its relation is the composite relation. -/
theorem comp {g : Diagram b c →₀ k} {S : (ℕ → Bool) → (ℕ → Bool) → Prop} (δ : k)
    (hf : IsRel f R) (hg : IsRel g S) (F : (ℕ → Bool) → (ℕ → Bool) → ℕ → Bool)
    (hF : ∀ X Y Z, R X Y → S Y Z → ∀ i < b, Y i = F X Z i) :
    IsRel (compose δ f g) (fun X Z => R X (F X Z) ∧ S (F X Z) Z) := by
  have hfl := fun {X X' Y Y'} => hf.iff_of_eqOn (X := X) (X' := X') (Y := Y) (Y' := Y')
  have hgl := fun {X X' Y Y'} => hg.iff_of_eqOn (X := X) (X' := X') (Y := Y) (Y' := Y')
  obtain ⟨D, rfl, hR⟩ := hf
  obtain ⟨D', rfl, hS⟩ := hg
  have huniq : ∀ (X : Fin a → Bool) (Y Y' : Fin b → Bool) (Z : Fin c → Bool),
      Compat D.1 (Sum.elim X Y) → Compat D'.1 (Sum.elim Y Z) →
      Compat D.1 (Sum.elim X Y') → Compat D'.1 (Sum.elim Y' Z) → Y = Y' := by
    intro X Y Y' Z h1 h2 h3 h4
    have e1 := hR (colExt X) (colExt Y)
    have e2 := hS (colExt Y) (colExt Z)
    have e3 := hR (colExt X) (colExt Y')
    have e4 := hS (colExt Y') (colExt Z)
    rw [colRestr_colExt, colRestr_colExt] at e1 e2 e3 e4
    have k1 := hF _ _ _ (e1.1 h1) (e2.1 h2)
    have k2 := hF _ _ _ (e3.1 h3) (e4.1 h4)
    funext i
    have := (k1 i i.2).trans (k2 i i.2).symm
    rwa [colExt_apply Y i.2, colExt_apply Y' i.2] at this
  obtain ⟨h0, hc⟩ := stack_of_unique D.isPairing D'.isPairing huniq
  refine ⟨D.comp D', ?_, fun X Z => ?_⟩
  · have hl : D.loops D' = 0 := h0
    rw [compose_single_single, hl, pow_zero, mul_one, mul_one]
  · have hcXZ := hc (colRestr a X) (colRestr c Z)
    refine hcXZ.trans ⟨?_, ?_⟩
    · rintro ⟨Y, h1, h2⟩
      have e1 := hR X (colExt Y)
      have e2 := hS (colExt Y) Z
      rw [colRestr_colExt] at e1 e2
      have k1 := hF _ _ _ (e1.1 h1) (e2.1 h2)
      exact ⟨(hfl (fun _ _ => rfl) k1).1 (e1.1 h1), (hgl k1 (fun _ _ => rfl)).1 (e2.1 h2)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨colRestr b (F X Z), (hR _ _).2 h1, (hS _ _).2 h2⟩

/-- Juxtaposition: the relation of two single diagrams side by side relates the colourings
whose first parts are related by the first diagram and whose remaining parts are related by
the second. -/
theorem tensor {g : Diagram c d →₀ k} {S : (ℕ → Bool) → (ℕ → Bool) → Prop}
    (hf : IsRel f R) (hg : IsRel g S) :
    IsRel (tensorLin f g)
      (fun X Y => R X Y ∧ S (fun t => X (a + t)) (fun t => Y (b + t))) := by
  obtain ⟨D, rfl, hR⟩ := hf
  obtain ⟨D', rfl, hS⟩ := hg
  refine ⟨D.tensor D', ?_, fun X Y => ?_⟩
  · rw [tensorLin_single_single, mul_one]
  · exact (forall_tensorPartner_elim_iff D.1 D'.1 (colRestr (a + c) X)
      (colRestr (b + d) Y)).trans
      (and_congr (hR X Y) (hS (fun t => X (a + t)) (fun t => Y (b + t))))

end IsRel

/-- The identity has the relation of equal colourings. -/
theorem isRel_id (n : ℕ) :
    IsRel (Finsupp.single (Diagram.id n) (1 : k)) (fun X Y => ∀ i < n, X i = Y i) := by
  refine ⟨Diagram.id n, rfl, fun X Y => ?_⟩
  refine (forall_idPartner_iff (Sum.elim (colRestr n X) (colRestr n Y))).trans ⟨?_, ?_⟩
  · intro h i hi
    exact h ⟨i, hi⟩
  · intro h i
    exact h i i.2

/-- A composite of two single diagrams without outer points is a power of the loop value
times the empty diagram; the exponent is the number of closed loops, and two to this power is
the number of colourings of the middle points that are compatible with both diagrams. -/
theorem exists_compose_eq_smul_id_zero (δ : k) {f : Diagram 0 c →₀ k} {g : Diagram c 0 →₀ k}
    {R S : (ℕ → Bool) → (ℕ → Bool) → Prop} (hf : IsRel f R) (hg : IsRel g S)
    (X₀ Z₀ : ℕ → Bool) [DecidablePred fun Y : Fin c → Bool => R X₀ (colExt Y) ∧ S (colExt Y) Z₀] :
    ∃ e : ℕ, compose δ f g = δ ^ e • Finsupp.single (Diagram.id 0) 1 ∧
      2 ^ e = (Finset.univ.filter
        fun Y : Fin c → Bool => R X₀ (colExt Y) ∧ S (colExt Y) Z₀).card := by
  classical
  obtain ⟨D, rfl, hR⟩ := hf
  obtain ⟨D', rfl, hS⟩ := hg
  have hid : D.comp D' = Diagram.id 0 :=
    Subtype.ext (funext fun x => by rcases x with x | x <;> exact x.elim0)
  refine ⟨D.loops D', ?_, ?_⟩
  · rw [compose_single_single, hid, one_mul, one_mul, Finsupp.smul_single, smul_eq_mul, mul_one]
  · have e1 := congrFun (congrFun (colMatrix_mul (C := Bool) D.isPairing D'.isPairing)
      (colRestr 0 X₀)) (colRestr 0 Z₀)
    rw [Fintype.card_bool, Matrix.mul_apply, Matrix.smul_apply] at e1
    have h1 : colMatrix Bool (stack D.1 D'.1).1 (colRestr 0 X₀) (colRestr 0 Z₀) = 1 := by
      unfold colMatrix wt
      rw [if_pos]
      intro w
      rcases w with w | w <;> exact w.elim0
    rw [h1, smul_eq_mul, mul_one] at e1
    change _ = 2 ^ D.loops D' at e1
    rw [← e1, Finset.card_filter]
    refine Finset.sum_congr rfl fun Y _ => ?_
    have e2 := hR X₀ (colExt Y)
    have e3 := hS (colExt Y) Z₀
    rw [colRestr_colExt] at e2 e3
    unfold colMatrix wt
    by_cases h2 : Compat D.1 (Sum.elim (colRestr 0 X₀) Y)
    · by_cases h3 : Compat D'.1 (Sum.elim Y (colRestr 0 Z₀))
      · rw [if_pos h2, if_pos h3, if_pos ⟨e2.1 h2, e3.1 h3⟩]
      · rw [if_pos h2, if_neg h3,
          if_neg (fun h : R X₀ (colExt Y) ∧ S (colExt Y) Z₀ => h3 (e3.2 h.2))]
    · rw [if_neg h2, if_neg (fun h : R X₀ (colExt Y) ∧ S (colExt Y) Z₀ => h2 (e2.2 h.1)),
        zero_mul]

end TemperleyLiebB
