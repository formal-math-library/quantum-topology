import Canon.Other.Proofs.Lemmas.CharacterVariety.HandlebodyDensity.Twist
import Canon.Other.Proofs.Lemmas.Combinatorics.SurfaceWord.Standard

/-!
# Standard generators from the doubled disc with holes

With `V i = x 0 * ⋯ * x (i - 1)`, the pairs `(V i * s i * (V i)⁻¹, V i * x i * (V i)⁻¹)` are
standard generators: the product of their commutators is the product of the loops of the lower
sheet times the inverse of that of the upper sheet, so the relation of the doubled disc becomes
the standard relator of the closed surface.
-/

namespace Canon.CharacterVariety.HandlebodyDensity

open scoped commutatorElement

variable {G H : Type*} [Group G] [Group H]

/-- The values of the standard generators at a tuple. -/
def Tuple.standard (g : ℕ) (P : Tuple G) : Fin g × Fin 2 → G := fun ib =>
  prefixProd P.x ib.1 * (if ib.2 = 0 then P.s ib.1 else P.x ib.1) * (prefixProd P.x ib.1)⁻¹

/-- Standard generators commute with homomorphisms. -/
lemma Tuple.standard_map (f : G →* H) (g : ℕ) (P : Tuple G) :
    (P.map f).standard g = f ∘ P.standard g := by
  funext ⟨i, b⟩
  simp only [standard, Function.comp_apply]
  split_ifs <;> simp [map_prefixProd f, Tuple.map]

/-- The standard relator at the standard generators compares the two sheets. -/
lemma Tuple.lift_standard_orientableWord (g : ℕ) (P : Tuple G) :
    FreeGroup.lift (P.standard g) (SurfaceWord.orientableWord g) =
      prefixProd P.y g * (prefixProd P.x g)⁻¹ := by
  rw [SurfaceWord.orientableWord, map_list_prod, List.map_ofFn]
  simp only [Function.comp_def, map_commutatorElement, FreeGroup.lift_apply_of]
  induction g with
  | zero => simp
  | succ g ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append]
    simp only [Tuple.standard, Fin.val_castSucc] at ih ⊢
    rw [ih]
    simp only [List.prod_cons, List.prod_nil, mul_one, Fin.val_last, prefixProd_succ, Tuple.y,
      if_true, if_neg (show ¬ (1 : Fin 2) = 0 by decide), commutatorElement_def]
    group

/-- The products of the loops of the tuple with given standard generators `b`. -/
def prefixOfStandard (b : ℕ → G) : ℕ → G
  | 0 => 1
  | n + 1 => b n * prefixOfStandard b n

/-- The tuple with given standard generators. -/
def ofStandard (g : ℕ) (u : Fin g × Fin 2 → G) : Tuple G :=
  let a : ℕ → G := fun n => if h : n < g then u (⟨n, h⟩, 0) else 1
  let b : ℕ → G := fun n => if h : n < g then u (⟨n, h⟩, 1) else 1
  ⟨fun n => (prefixOfStandard b n)⁻¹ * b n * prefixOfStandard b n,
    fun n => (prefixOfStandard b n)⁻¹ * a n * prefixOfStandard b n⟩

private lemma prefixProd_ofStandard (g : ℕ) (u : Fin g × Fin 2 → G) (n : ℕ) :
    prefixProd (ofStandard g u).x n =
      prefixOfStandard (fun n => if h : n < g then u (⟨n, h⟩, 1) else 1) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prefixProd_succ, ih]; simp [prefixOfStandard, ofStandard, ← mul_assoc]

/-- The tuple with given standard generators has them. -/
lemma standard_ofStandard (g : ℕ) (u : Fin g × Fin 2 → G) :
    (ofStandard g u).standard g = u := by
  funext ⟨i, b⟩
  simp only [Tuple.standard, prefixProd_ofStandard]
  fin_cases b <;> simp [ofStandard, mul_assoc]

/-- Standard generators killing the relator give a tuple satisfying the relation. -/
lemma relation_ofStandard {g : ℕ} {u : Fin g × Fin 2 → G}
    (h : FreeGroup.lift u (SurfaceWord.orientableWord g) = 1) :
    (ofStandard g u).Relation g := by
  have e := Tuple.lift_standard_orientableWord g (ofStandard g u)
  rw [standard_ofStandard, h, eq_comm, mul_inv_eq_one] at e
  exact e

/-- A tuple is got back from its standard generators. -/
lemma ofStandard_standard (g : ℕ) (P : Tuple G) :
    (∀ i < g, (ofStandard g (P.standard g)).x i = P.x i) ∧
      ∀ i < g, (ofStandard g (P.standard g)).s i = P.s i := by
  have hpre : ∀ n ≤ g, prefixOfStandard
      (fun n => if h : n < g then P.standard g (⟨n, h⟩, 1) else 1) n = prefixProd P.x n := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [prefixOfStandard, ih (by omega), prefixProd_succ]
      simp [Tuple.standard, show n < g by omega]
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩ <;>
    simp only [ofStandard, hpre i hi.le] <;>
    simp [Tuple.standard, hi, mul_assoc]

/-- The tuple of standard generators commutes with homomorphisms. -/
lemma ofStandard_map (f : G →* H) (g : ℕ) (u : Fin g × Fin 2 → G) :
    (ofStandard g u).map f = ofStandard g (f ∘ u) := by
  have hd : ∀ (b : ℕ → G) n, f (prefixOfStandard b n) = prefixOfStandard (f ∘ b) n :=
    fun b n => by
      induction n with
      | zero => simp [prefixOfStandard]
      | succ n ih => simp [prefixOfStandard, ih]
  simp only [ofStandard, Tuple.map, Tuple.mk.injEq]
  constructor <;> funext n <;> simp [hd, Function.comp_def, apply_dite f]

/-- Two tuples that agree before `g` have the same standard generators. -/
lemma Tuple.standard_congr {g : ℕ} {P P' : Tuple G} (hx : ∀ i < g, P.x i = P'.x i)
    (hs : ∀ i < g, P.s i = P'.s i) : P.standard g = P'.standard g := by
  funext ⟨i, b⟩
  simp only [standard, hx _ i.2, hs _ i.2,
    prefixProd_congr fun k (hk : k < i) => hx k (by omega)]

namespace Twist

/-- A twist along a curve of the surface only sees the first `g` entries. -/
lemma self_congr {g : ℕ} {τ : Twist} (hτ : τ.Valid g) {P P' : Tuple G}
    (hx : ∀ i < g, P.x i = P'.x i) (hs : ∀ i < g, P.s i = P'.s i) :
    (∀ i < g, (τ.self g P).x i = (τ.self g P').x i) ∧
      ∀ i < g, (τ.self g P).s i = (τ.self g P').s i := by
  have hy : ∀ k < g, P.y k = P'.y k := fun k hk => by rw [Tuple.y, Tuple.y, hx k hk, hs k hk]
  have hc : τ.center g P = τ.center g P' := by
    cases τ with
    | handle i => exact hx i hτ
    | inner j => exact prefixProd_congr fun k hk => hx k (lt_of_lt_of_le hk hτ)
    | outer j =>
      simp only [center, suffixProd, prefixProd_congr hy,
        prefixProd_congr fun k (hk : k < j) => hy k (lt_of_lt_of_le hk hτ)]
  simp only [self, hc]
  cases τ <;> refine ⟨fun i hi => ?_, fun i hi => ?_⟩ <;> simp [act, hx i hi, hs i hi]

/-- A sequence of twists along curves of the surface only sees the first `g` entries. -/
lemma seq_congr {g : ℕ} : ∀ {L : List Twist}, (∀ τ ∈ L, τ.Valid g) → ∀ {P P' : Tuple G},
    (∀ i < g, P.x i = P'.x i) → (∀ i < g, P.s i = P'.s i) →
      (∀ i < g, (seq g L P).x i = (seq g L P').x i) ∧
        ∀ i < g, (seq g L P).s i = (seq g L P').s i
  | [], _, _, _, hx, hs => ⟨hx, hs⟩
  | τ :: L, hL, _, _, hx, hs =>
    have h := seq_congr (L := L) (fun t ht => hL t (List.mem_cons_of_mem _ ht)) hx hs
    self_congr (hL τ List.mem_cons_self) h.1 h.2

end Twist

end Canon.CharacterVariety.HandlebodyDensity
