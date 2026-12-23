/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.Connection.Scaled

/-!
# Iterated products of scaled connections and their plain paths

For an iterated product of connections in a scaled gauge (`Subfactor.Shape`), a vertical edge of
the product is a composable tuple of vertical edges of the factors. This file unfolds sums and
universal statements over the vertical edges of the product that start at a given vertex into
nested sums and nested universal statements over lists of the edges of the factors out of each
vertex (`Shape.sumFrom`, `Shape.AllFrom`), so that the flatness of an explicit field between two
products becomes a decidable statement over the ring of the gauge, whose evaluation only visits
the composable tuples (`Shape.flat_of_plain`).

## Main definitions

* `Subfactor.Shape φ K L νK νL`: an iterated product of scaled connections, with its bracketing;
  every factor lists its vertical edges out of each vertex.
* `Subfactor.Shape.conn`, `Subfactor.Shape.scaling`: the product connection and its scaled
  presentation.
* `Subfactor.Shape.Plain`, `Subfactor.Shape.plain`: the plain paths (tuples of edges of the
  factors, composable or not) and the plain path of a vertical edge of the product.
* `Subfactor.Shape.sumFrom`, `Subfactor.Shape.AllFrom`: nested sums and nested universal
  statements over the composable plain paths that start at a vertex.

## Main results

* `Subfactor.Shape.sum_eq_sumFrom`, `Subfactor.Shape.forall_iff_allFrom`: the nested forms are
  the sums and the universal statements over the vertical edges of the product.
* `Subfactor.Shape.flat_of_plain`: flatness of a field between two products, checked on plain
  paths; `Subfactor.Shape.flat_of_plain_ne_zero`: the field is not zero.
-/

open Matrix

namespace Subfactor

namespace Connection.Scaling

variable {R : Type} [CommRing R] {φ : R →+* ℝ} {K L : StringGraph} {νK : K.V → ℝ}
  {νL : L.V → ℝ}

/-- The rational part of a scaled presentation may be taken to vanish unless the upper ends of
the two edges are adjacent, with the same scales and the same constant: the cells vanish there
anyway. -/
theorem exists_support {γ : Connection K L} (σ : Scaling φ νK νL γ) :
    ∃ σ₀ : Scaling φ νK νL γ, σ₀.D = σ.D ∧ σ₀.κ = σ.κ ∧
      ∀ e e', σ₀.S e e' = if K.adj (γ.s e) (γ.s e') then σ.S e e' else 0 := by
  refine ⟨{ S := fun e e' => if K.adj (γ.s e) (γ.s e') then σ.S e e' else 0
            D := σ.D
            D_pos := σ.D_pos
            κ := σ.κ
            κ_pos := σ.κ_pos
            W_eq := fun e e' => ?_ }, rfl, rfl, fun _ _ => rfl⟩
  by_cases h : K.adj (γ.s e) (γ.s e')
  · rw [if_pos h]
    exact σ.W_eq e e'
  · rw [if_neg h, γ.W_eq_zero e e' fun h' => h h'.1, map_zero, zero_mul, zero_mul, zero_mul,
      zero_div, Complex.ofReal_zero]

end Connection.Scaling

section Shapes

variable {R : Type} [CommRing R] (φ : R →+* ℝ)

/-- An iterated product of scaled connections, with its bracketing. Every factor comes with the
list of its vertical edges out of each vertex, so that sums over the edges of the product unfold
into nested sums over these lists. -/
inductive Shape : (K L : StringGraph) → (K.V → ℝ) → (L.V → ℝ) → Type 1
  | leaf {K L : StringGraph} {νK : K.V → ℝ} {νL : L.V → ℝ} (γ : Connection K L)
      (σ : Connection.Scaling φ νK νL γ) (out : K.V → List γ.E)
      (mem_out : ∀ a e, e ∈ out a ↔ γ.s e = a) (nodup_out : ∀ a, (out a).Nodup) :
      Shape K L νK νL
  | node {K L M : StringGraph} {νK : K.V → ℝ} {νL : L.V → ℝ} {νM : M.V → ℝ}
      (hνL : ∀ b, 0 < νL b) (l : Shape K L νK νL) (r : Shape L M νL νM) : Shape K M νK νM

namespace Shape

variable {φ} {K L : StringGraph} {νK : K.V → ℝ} {νL : L.V → ℝ}

/-- The product connection of a shape. -/
@[reducible] def conn : {K L : StringGraph} → {νK : K.V → ℝ} → {νL : L.V → ℝ} →
    Shape φ K L νK νL → Connection K L
  | _, _, _, _, leaf γ _ _ _ _ => γ
  | _, _, _, _, node _ l r => l.conn.comp r.conn

/-- The scaled presentation of the product connection of a shape. -/
def scaling : {K L : StringGraph} → {νK : K.V → ℝ} → {νL : L.V → ℝ} →
    (sh : Shape φ K L νK νL) → Connection.Scaling φ νK νL sh.conn
  | _, _, _, _, leaf _ σ _ _ _ => σ
  | _, _, _, _, node hνL l r => l.scaling.comp hνL r.scaling

/-- The plain paths of a shape: tuples of edges of the factors, composable or not. -/
def Plain : {K L : StringGraph} → {νK : K.V → ℝ} → {νL : L.V → ℝ} → Shape φ K L νK νL → Type
  | _, _, _, _, leaf γ _ _ _ _ => γ.E
  | _, _, _, _, node _ l r => l.Plain × r.Plain

/-- The plain path of a vertical edge of the product. -/
def plain : {K L : StringGraph} → {νK : K.V → ℝ} → {νL : L.V → ℝ} →
    (sh : Shape φ K L νK νL) → sh.conn.E → sh.Plain
  | _, _, _, _, leaf _ _ _ _ _, e => e
  | _, _, _, _, node _ l r, p => (l.plain p.1.1, r.plain p.1.2)

/-- The upper end of a plain path. -/
def startOf : {K L : StringGraph} → {νK : K.V → ℝ} → {νL : L.V → ℝ} →
    (sh : Shape φ K L νK νL) → sh.Plain → K.V
  | _, _, _, _, leaf γ _ _ _ _, e => γ.s e
  | _, _, _, _, node _ l _, p => l.startOf p.1

/-- The lower end of a plain path. -/
def endOf : {K L : StringGraph} → {νK : K.V → ℝ} → {νL : L.V → ℝ} →
    (sh : Shape φ K L νK νL) → sh.Plain → L.V
  | _, _, _, _, leaf γ _ _ _ _, e => γ.t e
  | _, _, _, _, node _ _ r, p => r.endOf p.2

/-- The composable plain paths: the plain paths of the vertical edges of the product. -/
def Composable : {K L : StringGraph} → {νK : K.V → ℝ} → {νL : L.V → ℝ} →
    (sh : Shape φ K L νK νL) → sh.Plain → Prop
  | _, _, _, _, leaf _ _ _ _ _, _ => True
  | _, _, _, _, node _ l r, p => l.Composable p.1 ∧ r.Composable p.2 ∧ l.endOf p.1 = r.startOf p.2

/-- The rational part of the cells of the product, on plain paths. -/
def plainS : {K L : StringGraph} → {νK : K.V → ℝ} → {νL : L.V → ℝ} →
    (sh : Shape φ K L νK νL) → sh.Plain → sh.Plain → R
  | _, _, _, _, leaf _ σ _ _ _, e, e' => σ.S e e'
  | _, _, _, _, node _ l r, p, q => l.plainS p.1 q.1 * r.plainS p.2 q.2

/-- The scale of a plain path. -/
def plainD : {K L : StringGraph} → {νK : K.V → ℝ} → {νL : L.V → ℝ} →
    (sh : Shape φ K L νK νL) → sh.Plain → R
  | _, _, _, _, leaf _ σ _ _ _, e => σ.D e
  | _, _, _, _, node _ l r, p => l.plainD p.1 * r.plainD p.2

/-- The constant of a shape: the product of the constants of the factors. -/
def plainκ : {K L : StringGraph} → {νK : K.V → ℝ} → {νL : L.V → ℝ} → Shape φ K L νK νL → R
  | _, _, _, _, leaf _ σ _ _ _ => σ.κ
  | _, _, _, _, node _ l r => l.plainκ * r.plainκ

/-- The sum of a function of the plain paths over the composable ones that start at `a`: nested
sums over the lists of edges of the factors. -/
def sumFrom {A : Type} [AddCommMonoid A] : {K L : StringGraph} → {νK : K.V → ℝ} →
    {νL : L.V → ℝ} → (sh : Shape φ K L νK νL) → K.V → (sh.Plain → A) → A
  | _, _, _, _, leaf _ _ out _ _, a, F => ((out a).map F).sum
  | _, _, _, _, node _ l r, a, F =>
      l.sumFrom a fun p => r.sumFrom (l.endOf p) fun q => F (p, q)

/-- A property of all composable plain paths that start at `a`, in nested form. -/
def AllFrom : {K L : StringGraph} → {νK : K.V → ℝ} → {νL : L.V → ℝ} →
    (sh : Shape φ K L νK νL) → K.V → (sh.Plain → Prop) → Prop
  | _, _, _, _, leaf _ _ out _ _, a, P => ∀ e ∈ out a, P e
  | _, _, _, _, node _ l r, a, P =>
      l.AllFrom a fun p => r.AllFrom (l.endOf p) fun q => P (p, q)

/-- `AllFrom` is decidable for decidable properties, by evaluation of the nested lists. -/
def decAllFrom : {K L : StringGraph} → {νK : K.V → ℝ} → {νL : L.V → ℝ} →
    (sh : Shape φ K L νK νL) → (a : K.V) → (P : sh.Plain → Prop) → DecidablePred P →
    Decidable (sh.AllFrom a P)
  | _, _, _, _, leaf γ _ out _ _, a, P, hP =>
      @List.decidableBAll γ.E (fun e => P e) (fun e => hP e) (out a)
  | _, _, _, _, node _ l r, a, _, hP =>
      decAllFrom l a _ fun p => decAllFrom r (l.endOf p) _ fun q => hP (p, q)

/-- Nested universal statements over the lists of edges of the factors are decidable. -/
instance (sh : Shape φ K L νK νL) (a : K.V) (P : sh.Plain → Prop) [hP : DecidablePred P] :
    Decidable (sh.AllFrom a P) :=
  decAllFrom sh a P hP

/-- The plain path of a vertical edge of the product starts where the edge starts. -/
theorem startOf_plain (sh : Shape φ K L νK νL) (p : sh.conn.E) :
    sh.startOf (sh.plain p) = sh.conn.s p := by
  induction sh with
  | leaf γ σ out mem_out nodup_out => rfl
  | node hνL l r ihl ihr => exact ihl p.1.1

/-- The plain path of a vertical edge of the product ends where the edge ends. -/
theorem endOf_plain (sh : Shape φ K L νK νL) (p : sh.conn.E) :
    sh.endOf (sh.plain p) = sh.conn.t p := by
  induction sh with
  | leaf γ σ out mem_out nodup_out => rfl
  | node hνL l r ihl ihr => exact ihr p.1.2

/-- Every composable plain path is the plain path of a vertical edge of the product. -/
theorem exists_plain_eq (sh : Shape φ K L νK νL) (p : sh.Plain) (hp : sh.Composable p) :
    ∃ e : sh.conn.E, sh.plain e = p := by
  induction sh with
  | leaf γ σ out mem_out nodup_out => exact ⟨p, rfl⟩
  | node hνL l r ihl ihr =>
    obtain ⟨e₁, he₁⟩ := ihl p.1 hp.1
    obtain ⟨e₂, he₂⟩ := ihr p.2 hp.2.1
    have h : l.conn.t e₁ = r.conn.s e₂ := by
      rw [← l.endOf_plain, ← r.startOf_plain, he₁, he₂]
      exact hp.2.2
    exact ⟨⟨(e₁, e₂), h⟩, Prod.ext he₁ he₂⟩

/-- The rational part of the cells of the product, read on plain paths. -/
theorem scaling_S (sh : Shape φ K L νK νL) (p q : sh.conn.E) :
    sh.scaling.S p q = sh.plainS (sh.plain p) (sh.plain q) := by
  induction sh with
  | leaf γ σ out mem_out nodup_out => rfl
  | node hνL l r ihl ihr =>
    exact congrArg₂ (· * ·) (ihl p.1.1 q.1.1) (ihr p.1.2 q.1.2)

/-- The scale of a vertical edge of the product, read on its plain path. -/
theorem scaling_D (sh : Shape φ K L νK νL) (p : sh.conn.E) :
    sh.scaling.D p = sh.plainD (sh.plain p) := by
  induction sh with
  | leaf γ σ out mem_out nodup_out => rfl
  | node hνL l r ihl ihr => exact congrArg₂ (· * ·) (ihl p.1.1) (ihr p.1.2)

/-- The constant of the scaled presentation of the product. -/
theorem scaling_κ (sh : Shape φ K L νK νL) : sh.scaling.κ = sh.plainκ := by
  induction sh with
  | leaf γ σ out mem_out nodup_out => rfl
  | node hνL l r ihl ihr => exact congrArg₂ (· * ·) ihl ihr

/-- The sum over the vertical edges of the product that start at `a` is the nested sum. -/
theorem sum_eq_sumFrom {A : Type} [AddCommMonoid A] (sh : Shape φ K L νK νL) (a : K.V)
    (F : sh.Plain → A) :
    (∑ p : sh.conn.E, if sh.conn.s p = a then F (sh.plain p) else 0) = sh.sumFrom a F := by
  induction sh with
  | leaf γ σ out mem_out nodup_out =>
    have h : (Finset.univ.filter fun e : γ.E => γ.s e = a) = (out a).toFinset := by
      ext e
      rw [Finset.mem_filter, List.mem_toFinset, mem_out]
      exact and_iff_right (Finset.mem_univ e)
    have key : ∀ G : γ.E → A,
        (∑ p : γ.E, if γ.s p = a then G p else 0) = ((out a).map G).sum := fun G => by
      rw [← Finset.sum_filter, h]
      exact List.sum_toFinset G (nodup_out a)
    exact key F
  | node hνL l r ihl ihr =>
    calc (∑ p : {p : l.conn.E × r.conn.E // l.conn.t p.1 = r.conn.s p.2},
          if l.conn.s p.1.1 = a then F (l.plain p.1.1, r.plain p.1.2) else 0)
        = ∑ e, ∑ f, if l.conn.t e = r.conn.s f then
            (if l.conn.s e = a then F (l.plain e, r.plain f) else 0) else 0 :=
          Connection.sum_composable l.conn r.conn fun e f =>
            if l.conn.s e = a then F (l.plain e, r.plain f) else 0
      _ = ∑ e, if l.conn.s e = a then
            (∑ f, if r.conn.s f = l.conn.t e then F (l.plain e, r.plain f) else 0) else 0 := by
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases he : l.conn.s e = a
          · simp only [he, if_true]
            exact Finset.sum_congr rfl fun f _ => if_congr eq_comm rfl rfl
          · simp only [he, if_false, ite_self, Finset.sum_const_zero]
      _ = ∑ e, if l.conn.s e = a then
            r.sumFrom (l.endOf (l.plain e)) (fun q => F (l.plain e, q)) else 0 := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [l.endOf_plain, ← ihr]
      _ = l.sumFrom a fun p => r.sumFrom (l.endOf p) fun q => F (p, q) :=
          ihl a fun p => r.sumFrom (l.endOf p) fun q => F (p, q)

/-- A property of the vertical edges of the product that start at `a`, in nested form. -/
theorem forall_iff_allFrom (sh : Shape φ K L νK νL) (a : K.V) (P : sh.Plain → Prop) :
    (∀ p : sh.conn.E, sh.conn.s p = a → P (sh.plain p)) ↔ sh.AllFrom a P := by
  induction sh with
  | leaf γ σ out mem_out nodup_out =>
    exact ⟨fun h e he => h e ((mem_out a e).1 he), fun h e he => h e ((mem_out a e).2 he)⟩
  | node hνL l r ihl ihr =>
    refine Iff.trans ?_ (ihl a fun p => r.AllFrom (l.endOf p) fun q => P (p, q))
    refine ⟨fun h e he => ?_, fun h p hp => ?_⟩
    · rw [l.endOf_plain, ← ihr]
      exact fun f hf => h ⟨(e, f), hf.symm⟩ he
    · have h1 := h p.1.1 hp
      rw [l.endOf_plain, ← ihr] at h1
      exact h1 p.1.2 p.2.symm

/-- **Flatness on plain paths.** A function `ĉ` of pairs of plain paths of two shapes, vanishing
unless the paths are parallel, that satisfies the intertwining equations in nested form over the
edges of the graph, gives a flat field between the two products. -/
theorem flat_of_plain (sh sh' : Shape φ K L νK νL) (ĉ : sh'.Plain → sh.Plain → R)
    (hsupp : ∀ f e, ¬ (sh'.startOf f = sh.startOf e ∧ sh'.endOf f = sh.endOf e) → ĉ f e = 0)
    (h : ∀ a a', K.adj a a' → sh'.AllFrom a fun f => sh.AllFrom a' fun e' =>
      sh'.plainκ * ((sh.sumFrom a fun e => ĉ f e * sh.plainS e e') * sh.plainD e') =
        sh.plainκ * sh'.sumFrom a' fun f' => sh'.plainS f f' * sh'.plainD f' * ĉ f' e') :
    (Matrix.of fun (f : sh'.conn.E) (e : sh.conn.E) =>
      ((φ (ĉ (sh'.plain f) (sh.plain e)) * Real.sqrt (φ (sh'.plainD (sh'.plain f))) /
        Real.sqrt (φ (sh.plainD (sh.plain e))) : ℝ) : ℂ)) ∈
      Connection.Flat sh.conn sh'.conn := by
  obtain ⟨σ, hσD, hσκ, hσS⟩ := sh.scaling.exists_support
  obtain ⟨σ', hσ'D, hσ'κ, hσ'S⟩ := sh'.scaling.exists_support
  have hsupp' : ∀ (f : sh'.conn.E) (e : sh.conn.E),
      ¬ (sh'.conn.s f = sh.conn.s e ∧ sh'.conn.t f = sh.conn.t e) →
        ĉ (sh'.plain f) (sh.plain e) = 0 := fun f e hfe =>
    hsupp _ _ (by rwa [startOf_plain, startOf_plain, endOf_plain, endOf_plain])
  have key := Connection.flat_of_scaling φ σ σ' (fun f e => ĉ (sh'.plain f) (sh.plain e))
    hsupp' ?_
  · simp only [hσD, hσ'D, scaling_D] at key
    exact key
  intro f e'
  have hL : ∑ e, ĉ (sh'.plain f) (sh.plain e) * σ.S e e' =
      if K.adj (sh'.conn.s f) (sh.conn.s e') then
        sh.sumFrom (sh'.conn.s f) fun e => ĉ (sh'.plain f) e * sh.plainS e (sh.plain e')
      else 0 := by
    by_cases hadj : K.adj (sh'.conn.s f) (sh.conn.s e')
    · rw [if_pos hadj, ← sum_eq_sumFrom]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : sh.conn.s e = sh'.conn.s f
      · rw [if_pos he, hσS, he, if_pos hadj, scaling_S]
      · rw [if_neg he, hsupp' f e fun h => he h.1.symm, zero_mul]
    · rw [if_neg hadj]
      refine Finset.sum_eq_zero fun e _ => ?_
      by_cases he : sh.conn.s e = sh'.conn.s f
      · rw [hσS, he, if_neg hadj, mul_zero]
      · rw [hsupp' f e fun h => he h.1.symm, zero_mul]
  have hR : ∑ f', σ'.S f f' * σ'.D f' * ĉ (sh'.plain f') (sh.plain e') =
      if K.adj (sh'.conn.s f) (sh.conn.s e') then
        sh'.sumFrom (sh.conn.s e') fun f' =>
          sh'.plainS (sh'.plain f) f' * sh'.plainD f' * ĉ f' (sh.plain e')
      else 0 := by
    by_cases hadj : K.adj (sh'.conn.s f) (sh.conn.s e')
    · rw [if_pos hadj, ← sum_eq_sumFrom]
      refine Finset.sum_congr rfl fun f' _ => ?_
      by_cases hf' : sh'.conn.s f' = sh.conn.s e'
      · rw [if_pos hf', hσ'S, hf', if_pos hadj, hσ'D, scaling_S, scaling_D]
      · rw [if_neg hf', hsupp' f' e' fun h => hf' h.1, mul_zero]
    · rw [if_neg hadj]
      refine Finset.sum_eq_zero fun f' _ => ?_
      by_cases hf' : sh'.conn.s f' = sh.conn.s e'
      · rw [hσ'S, hf', if_neg hadj, zero_mul, zero_mul]
      · rw [hsupp' f' e' fun h => hf' h.1, mul_zero]
  rw [hL, hR, hσκ, hσ'κ, hσD, scaling_κ, scaling_κ, scaling_D]
  by_cases hadj : K.adj (sh'.conn.s f) (sh.conn.s e')
  · rw [if_pos hadj, if_pos hadj]
    exact (sh.forall_iff_allFrom _ _).2 ((sh'.forall_iff_allFrom _ _).2 (h _ _ hadj) f rfl) e' rfl
  · rw [if_neg hadj, if_neg hadj, zero_mul, mul_zero, mul_zero]

/-- The field of `flat_of_plain` is not zero when `ĉ` does not vanish, under `φ`, at some pair of
composable plain paths. -/
theorem flat_of_plain_ne_zero (sh sh' : Shape φ K L νK νL) (ĉ : sh'.Plain → sh.Plain → R)
    (f₀ : sh'.Plain) (e₀ : sh.Plain) (hf : sh'.Composable f₀) (he : sh.Composable e₀)
    (h : φ (ĉ f₀ e₀) ≠ 0) :
    (Matrix.of fun (f : sh'.conn.E) (e : sh.conn.E) =>
      ((φ (ĉ (sh'.plain f) (sh.plain e)) * Real.sqrt (φ (sh'.plainD (sh'.plain f))) /
        Real.sqrt (φ (sh.plainD (sh.plain e))) : ℝ) : ℂ)) ≠ 0 := by
  obtain ⟨f, rfl⟩ := sh'.exists_plain_eq f₀ hf
  obtain ⟨e, rfl⟩ := sh.exists_plain_eq e₀ he
  have key := Connection.flat_of_scaling_ne_zero φ sh.scaling sh'.scaling
    (fun f e => ĉ (sh'.plain f) (sh.plain e)) f e h
  simp only [scaling_D] at key
  exact key

end Shape

end Shapes

end Subfactor
