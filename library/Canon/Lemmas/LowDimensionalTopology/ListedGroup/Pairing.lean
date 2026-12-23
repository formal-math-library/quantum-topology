/-
The cup pairing of two cocycles on the boundary of signed listed tetrahedra.
-/
import Canon.Lemmas.Computability.WordPrimrec
import Canon.Lemmas.NormalSurfaces.Conjugacy.TorusMatrix
import Canon.Lemmas.NormalSurfaces.Conjugacy.WordProblem
import Mathlib.Algebra.BigOperators.Fin

/-!
# The pairing on a boundary chain

Signs on listed tetrahedra give each listed triangle the sum of its signs in the alternating faces.
When only the triangles of a sublist have a sum other than zero, the signed sum over them of the
cup product of two cocycles does not change when either is changed by a coboundary.

## Main definitions and results

* `LowDimensionalTopology.ListedGroup.signedFaces`, `faceCoeff`, `boundsTest`: the boundary chain.
* `LowDimensionalTopology.ListedGroup.pairing`, `pairing_coboundary_left`, `pairing_coboundary_right`.
* `LowDimensionalTopology.ListedGroup.primrec_boundsTest`, `primrec_pairing`.
-/

namespace LowDimensionalTopology.ListedGroup

variable {T U : List (List ℕ)} {s : List Bool}

/-- The sign of a Boolean. -/
def signOf (σ : Bool) : ℤ := bif σ then 1 else -1

/-- The alternating faces of four labels with a sign. -/
def tetraFaces (l : List ℕ) (σ : Bool) : List (List ℕ × ℤ) :=
  [([l.getD 1 0, l.getD 2 0, l.getD 3 0], signOf σ),
    ([l.getD 0 0, l.getD 2 0, l.getD 3 0], signOf !σ),
    ([l.getD 0 0, l.getD 1 0, l.getD 3 0], signOf σ),
    ([l.getD 0 0, l.getD 1 0, l.getD 2 0], signOf !σ)]

/-- The signed faces of a list of tetrahedra with a list of signs. -/
def signedFaces (T : List (List ℕ)) (s : List Bool) : List (List ℕ × ℤ) :=
  (List.range T.length).flatMap fun i => tetraFaces (T.getD i []) (s.getD i false)

/-- The total sign of a triangle in a chain. -/
def faceCoeff (C : List (List ℕ × ℤ)) (u : List ℕ) : ℤ :=
  (C.map fun q => bif decide (q.1 = u) then q.2 else 0).sum

/-- The value of a chain on a function of triangles. -/
def chainEval (C : List (List ℕ × ℤ)) (f : List ℕ → ℤ) : ℤ :=
  (C.map fun q => q.2 * f q.1).sum

/-- The signs cancel outside the triangles of `U`. -/
def boundsTest (T : List (List ℕ)) (s : List Bool) (U : List (List ℕ)) : Bool :=
  (signedFaces T s).all fun q =>
    U.any (fun u => decide (u = q.1)) || decide (faceCoeff (signedFaces T s) q.1 = 0)

/-- The cup product of two values of pairs on a triangle. -/
def cupValue (c e : ℕ → ℕ → ℤ) (u : List ℕ) : ℤ :=
  c (u.getD 0 0) (u.getD 1 0) * e (u.getD 1 0) (u.getD 2 0)

/-- The signed sum over the triangles of `U` of the cup product. -/
def pairing (T : List (List ℕ)) (s : List Bool) (U : List (List ℕ)) (c e : ℕ → ℕ → ℤ) : ℤ :=
  chainEval (signedFaces T s) fun u =>
    bif U.any (fun v => decide (v = u)) then cupValue c e u else 0

/-- A listed value of pairs as a function. -/
def pairValue (c : List ℤ) (x y : ℕ) : ℤ := c.getD (Nat.pair x y) 0

/-- The coboundary of a value of pairs on a triangle. -/
def coboundary (g : ℕ → ℕ → ℤ) (u : List ℕ) : ℤ :=
  g (u.getD 1 0) (u.getD 2 0) - g (u.getD 0 0) (u.getD 2 0) + g (u.getD 0 0) (u.getD 1 0)

theorem chainEval_append (C D : List (List ℕ × ℤ)) (f : List ℕ → ℤ) :
    chainEval (C ++ D) f = chainEval C f + chainEval D f := by
  simp [chainEval]

theorem chainEval_add (C : List (List ℕ × ℤ)) (f g : List ℕ → ℤ) :
    chainEval C (fun u => f u + g u) = chainEval C f + chainEval C g := by
  induction C with
  | nil => rfl
  | cons q C ih =>
    simp only [chainEval, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ring

/-- The faces of one tetrahedron are a cycle. -/
theorem chainEval_tetraFaces (g : ℕ → ℕ → ℤ) (l : List ℕ) (σ : Bool) :
    chainEval (tetraFaces l σ) (coboundary g) = 0 := by
  cases σ <;> simp [chainEval, tetraFaces, coboundary, signOf] <;> ring

/-- **The boundary has no boundary.** -/
theorem chainEval_signedFaces (g : ℕ → ℕ → ℤ) :
    chainEval (signedFaces T s) (coboundary g) = 0 := by
  rw [signedFaces]
  induction List.range T.length with
  | nil => rfl
  | cons i L ih => rw [List.flatMap_cons, chainEval_append, chainEval_tetraFaces, ih, add_zero]

/-- Evaluation collects the total signs of the triangles. -/
theorem chainEval_eq_sum {C : List (List ℕ × ℤ)} {F : Finset (List ℕ)}
    (hF : ∀ q ∈ C, q.1 ∈ F) (f : List ℕ → ℤ) :
    chainEval C f = ∑ u ∈ F, faceCoeff C u * f u := by
  induction C with
  | nil => simp [chainEval, faceCoeff]
  | cons q C ih =>
    have hcoeff : ∀ u, faceCoeff (q :: C) u =
        (if q.1 = u then q.2 else 0) + faceCoeff C u := fun u => by
      by_cases h : q.1 = u <;> simp [faceCoeff, h]
    simp only [hcoeff, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq, hF q List.mem_cons_self, if_true]
    rw [← ih fun r hr => hF r (List.mem_cons_of_mem _ hr)]
    rfl

/-- Outside the sublist a function does not count. -/
theorem chainEval_restrict (h : boundsTest T s U = true) (f : List ℕ → ℤ) :
    chainEval (signedFaces T s) (fun u => bif U.any (fun v => decide (v = u)) then f u else 0) =
      chainEval (signedFaces T s) f := by
  classical
  have hF : ∀ q ∈ signedFaces T s, q.1 ∈ ((signedFaces T s).map Prod.fst).toFinset :=
    fun q hq => List.mem_toFinset.2 (List.mem_map_of_mem hq)
  rw [chainEval_eq_sum hF, chainEval_eq_sum hF]
  refine Finset.sum_congr rfl fun u hu => ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hu)
  have hq' := List.all_eq_true.1 h q hq
  cases hU : U.any fun v => decide (v = q.1)
  · rw [hU, Bool.false_or] at hq'
    rw [of_decide_eq_true hq', zero_mul, zero_mul]
  · rfl

/-- Coboundaries vanish on the chain of the sublist. -/
theorem chainEval_coboundary (h : boundsTest T s U = true) (g : ℕ → ℕ → ℤ) :
    chainEval (signedFaces T s)
      (fun u => bif U.any (fun v => decide (v = u)) then coboundary g u else 0) = 0 :=
  (chainEval_restrict h _).trans (chainEval_signedFaces g)

/-- The pairing is linear in the first cocycle. -/
theorem pairing_add_left (c c' e : ℕ → ℕ → ℤ) :
    pairing T s U (fun x y => c x y + c' x y) e = pairing T s U c e + pairing T s U c' e := by
  rw [pairing, pairing, pairing, ← chainEval_add]
  refine congrArg _ (funext fun u => ?_)
  cases U.any fun v => decide (v = u) <;> simp [cupValue, add_mul]

/-- The pairing is linear in the second cocycle. -/
theorem pairing_add_right (c e e' : ℕ → ℕ → ℤ) :
    pairing T s U c (fun x y => e x y + e' x y) = pairing T s U c e + pairing T s U c e' := by
  rw [pairing, pairing, pairing, ← chainEval_add]
  refine congrArg _ (funext fun u => ?_)
  cases U.any fun v => decide (v = u) <;> simp [cupValue, mul_add]

/-- **A coboundary in the first place pairs to zero with a cocycle.** -/
theorem pairing_coboundary_left (h : boundsTest T s U = true) (f : ℕ → ℤ) {e : ℕ → ℕ → ℤ}
    (he : ∀ u ∈ U, coboundary e u = 0) :
    pairing T s U (fun x y => f y - f x) e = 0 := by
  refine Eq.trans ?_ (chainEval_coboundary h fun x y => f x * e x y)
  refine congrArg (chainEval (signedFaces T s)) (funext fun u => ?_)
  cases hU : U.any fun v => decide (v = u)
  · rfl
  · obtain ⟨v, hv, hvu⟩ := List.any_eq_true.1 hU
    have h0 := he u (of_decide_eq_true hvu ▸ hv)
    simp only [cond_true, cupValue, coboundary] at h0 ⊢
    linear_combination -(f (u.getD 0 0)) * h0

/-- **A coboundary in the second place pairs to zero with a cocycle.** -/
theorem pairing_coboundary_right (h : boundsTest T s U = true) (f : ℕ → ℤ) {c : ℕ → ℕ → ℤ}
    (hc : ∀ u ∈ U, coboundary c u = 0) :
    pairing T s U c (fun x y => f y - f x) = 0 := by
  refine Eq.trans ?_ (chainEval_coboundary h fun x y => -(c x y * f y))
  refine congrArg (chainEval (signedFaces T s)) (funext fun u => ?_)
  cases hU : U.any fun v => decide (v = u)
  · rfl
  · obtain ⟨v, hv, hvu⟩ := List.any_eq_true.1 hU
    have h0 := hc u (of_decide_eq_true hvu ▸ hv)
    simp only [cond_true, cupValue, coboundary] at h0 ⊢
    linear_combination f (u.getD 2 0) * h0

section Primrec

open Primrec

variable {α : Type*} [Primcodable α]

/-- A sum of listed integers is primitive recursive. -/
theorem primrec_intSum {l : α → List ℤ} (hl : Primrec l) : Primrec fun x => (l x).sum :=
  (list_foldr hl (const 0) (int_add.comp (fst.comp snd) (snd.comp snd)).to₂).of_eq fun x => by
    induction l x <;> simp_all

/-- The signed faces are primitive recursive. -/
theorem primrec_signedFaces : Primrec₂ signedFaces := by
  let D := (List (List ℕ) × List Bool) × ℕ
  have hget : ∀ k : ℕ, Primrec fun q : D => (q.1.1.getD q.2 []).getD k 0 := fun k =>
    (list_getD 0).comp ((list_getD []).comp (fst.comp fst) snd) (const k)
  have hs : Primrec fun q : D => q.1.2.getD q.2 false := (list_getD false).comp (snd.comp fst) snd
  have hsign : Primrec signOf := Primrec.cond Primrec.id (const 1) (const (-1))
  have hface : ∀ i j k : ℕ, ∀ {σ : D → Bool}, Primrec σ → Primrec fun q : D =>
      (([(q.1.1.getD q.2 []).getD i 0, (q.1.1.getD q.2 []).getD j 0,
        (q.1.1.getD q.2 []).getD k 0] : List ℕ), signOf (σ q)) := fun i j k _ hσ =>
    (list_cons.comp (hget i) (list_cons.comp (hget j)
      (list_cons.comp (hget k) (const [])))).pair (hsign.comp hσ)
  exact (list_flatMap (list_range.comp (list_length.comp fst))
    (list_cons.comp (hface 1 2 3 hs) (list_cons.comp (hface 0 2 3 (Primrec.not.comp hs))
      (list_cons.comp (hface 0 1 3 hs) (list_cons.comp (hface 0 1 2 (Primrec.not.comp hs))
        (const []))))).to₂).to₂

/-- Lying in a list of triangles is primitive recursive. -/
theorem primrec_memTriangle {U : α → List (List ℕ)} {u : α → List ℕ} (hU : Primrec U)
    (hu : Primrec u) : Primrec fun x => (U x).any fun v => decide (v = u x) :=
  (list_foldr hU (const false) (Primrec.or.comp
    (Primrec.eq.comp (fst.comp snd) (hu.comp fst)).decide (snd.comp snd)).to₂).of_eq fun x => by
    induction U x <;> simp_all

/-- The test of the boundary chain is primitive recursive. -/
theorem primrec_boundsTest :
    Primrec fun q : List (List ℕ) × List Bool × List (List ℕ) => boundsTest q.1 q.2.1 q.2.2 := by
  let D := (List (List ℕ) × List Bool × List (List ℕ)) × (List ℕ × ℤ)
  have hC : Primrec fun q : List (List ℕ) × List Bool × List (List ℕ) =>
      signedFaces q.1 q.2.1 := primrec_signedFaces.comp fst (fst.comp snd)
  have hcoeff : Primrec fun q : D => faceCoeff (signedFaces q.1.1 q.1.2.1) q.2.1 :=
    primrec_intSum (list_map (hC.comp fst) (Primrec.cond
      (Primrec.eq.comp (fst.comp snd) (fst.comp (snd.comp fst))).decide
      (snd.comp snd) (const 0)).to₂)
  exact NormalSurfaces.Conjugacy.primrec_all_list hC (Primrec.or.comp
    (primrec_memTriangle (snd.comp (snd.comp fst)) (fst.comp snd))
    (Primrec.eq.comp hcoeff (const 0)).decide).to₂

/-- A listed value of pairs is primitive recursive. -/
theorem primrec_pairValue : Primrec fun q : List ℤ × ℕ × ℕ => pairValue q.1 q.2.1 q.2.2 :=
  (list_getD 0).comp fst (Primrec₂.natPair.comp (fst.comp snd) (snd.comp snd))

/-- The pairing of listed values is primitive recursive. -/
theorem primrec_pairing :
    Primrec fun q : (List (List ℕ) × List Bool × List (List ℕ)) × List ℤ × List ℤ =>
      pairing q.1.1 q.1.2.1 q.1.2.2 (pairValue q.2.1) (pairValue q.2.2) := by
  let D := ((List (List ℕ) × List Bool × List (List ℕ)) × List ℤ × List ℤ) × (List ℕ × ℤ)
  have hu : ∀ i : ℕ, Primrec fun q : D => q.2.1.getD i 0 := fun i =>
    (list_getD 0).comp (fst.comp snd) (const i)
  have hcup : Primrec fun q : D =>
      cupValue (pairValue q.1.2.1) (pairValue q.1.2.2) q.2.1 :=
    NormalSurfaces.Conjugacy.primrec_int_mul.comp
      (primrec_pairValue.comp ((fst.comp (snd.comp fst)).pair ((hu 0).pair (hu 1))))
      (primrec_pairValue.comp ((snd.comp (snd.comp fst)).pair ((hu 1).pair (hu 2))))
  exact primrec_intSum (list_map (primrec_signedFaces.comp (fst.comp fst)
    (fst.comp (snd.comp fst))) (NormalSurfaces.Conjugacy.primrec_int_mul.comp (snd.comp snd)
      (Primrec.cond (primrec_memTriangle (snd.comp (snd.comp (fst.comp fst))) (fst.comp snd))
        hcup (const 0))).to₂)

end Primrec

end LowDimensionalTopology.ListedGroup
