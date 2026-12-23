/-
The value of a code of three systems of curves for one-dimensional algebras.
-/
import Canon.Lemmas.HandleCalculus.CCC.TripleCode.Basic

/-!
# Values for one-dimensional algebras

For the field as a Hopf algebra over itself and multiples of its product as pairings the value of a
code is a monomial in the factors: it counts the crossings of each pair of systems and the curves.

## Main results

* `HandleCalculus.TripleCode.value_scalar`: the value.
* `HandleCalculus.TripleCode.regularElement_self`: the cotrace of the field is `1`.
-/

open Coalgebra WithConv

noncomputable section

namespace HandleCalculus.TripleCode

variable {k : Type*} [Field k]

/-- The cotrace of the one-dimensional Hopf algebra is `1`. -/
theorem regularElement_self : Hopf.regularElement k k = 1 := by
  have h := Hopf.apply_regularElement (k := k) (H := k) LinearMap.id
  have e : Hopf.evalLeft (LinearMap.id : k →ₗ[k] k) = LinearMap.id :=
    Hopf.evalLeft_counit (k := k) (H := k)
  rw [e, LinearMap.trace_id] at h
  simpa using h

/-- A convolution product of forms on the field is multiplied out. -/
theorem list_prod_apply (L : List (WithConv (k →ₗ[k] k))) (a : k) :
    L.prod a = a * (L.map fun f => f (1 : k)).prod := by
  have h : ∀ f : WithConv (k →ₗ[k] k), ∀ x : k, f x = x * f 1 := fun f x => by
    have := f.ofConv.map_smul x 1
    rwa [smul_eq_mul, mul_one] at this
  rw [h L.prod a]
  congr 1
  induction L with
  | nil => simp [LinearMap.convOne_def]
  | cons f L ih =>
    rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih, LinearMap.convMul_apply]
    simp [CommSemiring.comul_apply]

/-- A product over the curves of one system is one over its crossings. -/
theorem prod_curves {X : Type*} [Fintype X] {g : ℕ} {L : Fin g → List X}
    (h : (List.ofFn L).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn L).flatten) (f : X → k) :
    ∏ i, ((L i).map f).prod = ∏ x, f x := by
  classical
  rw [← Finset.eq_univ_of_forall fun x => List.mem_toFinset.2 (h.2 x),
    List.prod_toFinset f h.1, List.map_flatten, List.prod_flatten, List.map_map,
    List.map_ofFn, List.prod_ofFn]
  rfl

/-- A product over the curves of the values of the forms along them. -/
theorem curvesValue_eq {X : Type*} [Fintype X] {g : ℕ} {L : Fin g → List X}
    (h : (List.ofFn L).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn L).flatten) (a : k)
    (f : X → WithConv (k →ₗ[k] k)) : curvesValue L a f = a ^ g * ∏ x, f x 1 := by
  rw [← prod_curves h fun x => f x 1, curvesValue, ← Fin.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [list_prod_apply, List.map_map]; rfl

/-- The value for one-dimensional algebras. -/
theorem value_scalar {gA gB gC nAB nBC nCA : ℕ}
    {L : TripleCode gA gB gC (Fin nAB) (Fin nBC) (Fin nCA)} (h : L.IsSimple) (p q r a b c : k) :
    L.value (p • LinearMap.mul k k) (q • LinearMap.mul k k) (r • LinearMap.mul k k) a b c =
      a ^ gA * b ^ gB * c ^ gC * (p ^ nAB * q ^ nBC * r ^ nCA) := by
  have hS : ∀ (ε : ℤˣ) (x : k), Trisection.Code.signMap k ε x = x := fun ε x => by
    unfold Trisection.Code.signMap
    split <;> simp
  have hs : Subsingleton (Fin (Module.finrank k k)) :=
    Fin.subsingleton_iff_le_one.2 (Module.finrank_self k).le
  let j : Fin (Module.finrank k k) := ⟨0, by simp⟩
  have hj : (Module.finBasis k k).coord j 1 * Module.finBasis k k j = 1 := by
    have h := (Module.finBasis k k).sum_repr 1
    rw [Fintype.sum_subsingleton _ j, smul_eq_mul] at h
    simpa using h
  rw [value, Fintype.sum_subsingleton _ fun _ => j, Fintype.sum_subsingleton _ fun _ => j,
    Fintype.sum_subsingleton _ fun _ => j, curvesValue_eq h.curveA_once,
    curvesValue_eq h.curveB_once, curvesValue_eq h.curveC_once]
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, hS, LinearMap.smul_apply,
    LinearMap.mul_apply', smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  generalize (Module.finBasis k k).coord j 1 = u at hj ⊢
  generalize Module.finBasis k k j = v at hj ⊢
  calc _ = a ^ gA * b ^ gB * c ^ gC * (p ^ nAB * q ^ nBC * r ^ nCA) *
      ((u * v) ^ nAB * (u * v) ^ nBC * (u * v) ^ nCA) := by ring
    _ = _ := by simp [hj]

end HandleCalculus.TripleCode

end
