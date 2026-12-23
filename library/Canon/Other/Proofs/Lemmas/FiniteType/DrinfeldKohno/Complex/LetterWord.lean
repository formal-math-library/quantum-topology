import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.TraceValue
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.ColourPlaces
import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.SectorWord

/-!
# The classical values of the letters of a twist word

On `N + 1` factors the loop of the first of `N` places round the zeroth is the square of the first
braid operator of the associator, an exchange of two of the places is the braid operator after it,
and an operator at a place is that operator. The value of a word in the letters is a word in the
braid operators, so on a preserved subspace its trace is the value of the family element with the
traces of its series as coefficients. The letters preserve the ranges of products of equivariant
operators at single places that are equal at the `N` places and commute with the operators there.

## Main definitions

* `Canon.FiniteType.KZ.letterWord`, `Canon.FiniteType.KZ.letterPlace`: a letter as a word.

## Main results

* `Canon.FiniteType.KZ.assocBraidFrom_mul_map`: the braid operators relabel operators at places.
* `Canon.FiniteType.KZ.commute_map_wordOperator_letterWord`
* `Canon.FiniteType.KZ.prod_letter_restrict`: a word on a preserved subspace.
* `Canon.FiniteType.KZ.trace_prod_letter_eq_value`: its trace is a value of the family.
-/

open scoped TensorProduct
open Function (update)

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FiniteType.KZ

universe u

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] {V : Type u} [AddCommGroup V] [Module ℂ V]
  [LieRingModule g V] [LieModule ℂ g V] {n : ℕ} {t : g ⊗[ℂ] g}

/-- Chords commute with equivariant operators at the places. -/
theorem commute_map_chord {e : Fin n → Module.End ℂ V}
    (he : ∀ a x, Commute (e a) (LieModule.toEnd ℂ g V x)) (a b : Fin n) :
    Commute (PiTensorProduct.map e) (chord V t a b) := by
  rw [chord]
  rcases eq_or_ne a b with rfl | h
  · simp
  rw [if_neg h]
  induction t with
  | zero => simp
  | add s s' hs hs' => simpa only [map_add] using hs.add_right hs'
  | tmul x y =>
    simp only [EnvelopingPower.placeTwo_tmul, map_mul, placeAction, EnvelopingPower.lift_leg,
      placeLie_apply]
    exact (map_commute_placeEnd (he a x)).mul_right (map_commute_placeEnd (he b y))

variable [FiniteDimensional ℂ V] {ℏ : ℂ}

/-- The braid operators relabel equivariant operators at the places. -/
theorem assocBraidFrom_mul_map (hℏ : ℏ ∈ braidDomain V n t) {S : Finset (Fin n)} {i : Fin (n - 1)}
    (hS : BraidGroup.left i ∉ S) {e : Fin n → Module.End ℂ V}
    (he : ∀ a x, Commute (e a) (LieModule.toEnd ℂ g V x)) :
    assocBraidFrom V t S i ℏ * PiTensorProduct.map e =
      PiTensorProduct.map (e ∘ Equiv.swap (BraidGroup.left i) (BraidGroup.right i)) *
        assocBraidFrom V t S i ℏ := by
  have hA' := mem_endNonResonant_blockSum (t := t) hℏ (S := S) (T := {BraidGroup.left i})
    (Finset.disjoint_singleton_right.2 hS)
  have hB' := mem_endNonResonant_chord (t := t) hℏ (left_ne_right i)
  have hA : ∀ {d : Fin n → Module.End ℂ V}, (∀ a x, Commute (d a) (LieModule.toEnd ℂ g V x)) →
      Commute (PiTensorProduct.map d) (blockSum V t S {BraidGroup.left i}) := fun hd =>
    Commute.sum_right _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ => commute_map_chord hd a b
  set σ := Equiv.swap (BraidGroup.left i) (BraidGroup.right i)
  have hB := commute_map_chord (t := t) he (BraidGroup.left i) (BraidGroup.right i)
  have hσ : ∀ a x, Commute ((e ∘ σ) a) (LieModule.toEnd ℂ g V x) := fun a x => he _ x
  have h₁ := endPhi_intertwine (hA he).eq hB.eq hA' hB' hA' hB'
  have h₂ := endExp_intertwine ((hB.smul_right (ℏ / 2)).eq)
  have h₃ := endPhi_intertwine (commute_map_chord (t := t) hσ _ _).eq (hA hσ).eq hB' hA' hB' hA'
  rw [assocBraidFrom, mul_assoc, ← h₁]
  simp only [← mul_assoc]
  rw [mul_assoc _ (endExp _) (PiTensorProduct.map e), ← h₂, ← mul_assoc,
    mul_assoc _ (exchange V i) (PiTensorProduct.map e),
    show exchange V i * _ = PiTensorProduct.map (e ∘ σ) * _ from exchange_mul_map i e,
    ← mul_assoc, ← h₃]

variable {N : ℕ} {U : Type} (γ : U → Module.End ℂ V)

/-- The fixed operator at a place of a letter on the `N + 1` factors. -/
def letterPlace : U × Fin N → Module.End ℂ (⨂[ℂ] _ : Fin (N + 1), V) :=
  fun p => placeEnd V p.2.succ (γ p.1)

/-- A letter as a word in the braid operators and the fixed operators at places. -/
def letterWord : TwistLetter N U → List (Fin N ⊕ U × Fin N)
  | .loop => if h : 0 < N then [.inl ⟨0, h⟩, .inl ⟨0, h⟩] else []
  | .pair i => [.inl ⟨i + 1, by omega⟩]
  | .place j u => [.inr (u, j)]

variable {γ}

omit [FiniteDimensional ℂ V] in
/-- Equivariant operators at places commute with the diagonal action. -/
theorem commute_diagonal_letterPlace (hγ : ∀ u x, Commute (γ u) (LieModule.toEnd ℂ g V x))
    (p : U × Fin N) (x : g) :
    Commute (∑ a, placeLie g V a x) (letterPlace γ p) :=
  Commute.sum_left _ _ _ fun a _ => by
    rw [placeLie_apply, letterPlace]
    rcases eq_or_ne a p.2.succ with rfl | h
    · rw [Commute, SemiconjBy, ← placeEnd_mul, ← placeEnd_mul, (hγ p.1 x).eq]
    · exact commute_placeEnd h _ _

/-- A product of operators at the places commutes with the letters when it is the same equivariant
operator at the `N` places, commuting with the operators there. -/
theorem commute_map_wordOperator_letterWord (hℏ : ℏ ∈ braidDomain V (N + 1) t)
    {e : Fin (N + 1) → Module.End ℂ V} (he : ∀ a x, Commute (e a) (LieModule.toEnd ℂ g V x))
    (hconst : ∀ a b : Fin N, e a.succ = e b.succ) (hγ : ∀ a u, Commute (e (Fin.succ a)) (γ u))
    (l : TwistLetter N U) :
    Commute (PiTensorProduct.map e) (wordOperator t (letterPlace γ) (letterWord l) ℏ) := by
  have hS : ∀ i : Fin N, BraidGroup.left (n := N + 1) i ∉
      Finset.Iio (BraidGroup.left (n := N + 1) i) := fun i => by simp
  cases l with
  | loop =>
    unfold letterWord
    split_ifs with h
    · set i : Fin (N + 1 - 1) := ⟨0, h⟩
      set σ := Equiv.swap (BraidGroup.left i) (BraidGroup.right i)
      have h₁ := assocBraidFrom_mul_map (t := t) hℏ (hS i) he
      have h₂ := assocBraidFrom_mul_map (t := t) hℏ (hS i) (e := e ∘ σ) fun a x => he _ x
      have hσσ : (e ∘ σ) ∘ σ = e := funext fun a => by simp [σ]
      rw [hσσ] at h₂
      simp only [wordOperator, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        Sum.elim_inl, assocBraid]
      exact ((mul_assoc _ _ _).trans (by rw [h₁, ← mul_assoc, h₂, mul_assoc])).symm
    · simp [wordOperator]
  | pair i =>
    have h₁ := assocBraidFrom_mul_map (t := t) hℏ (hS ⟨i + 1, by omega⟩) he
    simp only [letterWord, wordOperator, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, Sum.elim_inl, assocBraid]
    refine (h₁.trans ?_).symm
    congr 2
    funext a
    rcases eq_or_ne a (BraidGroup.left (n := N + 1) (⟨i + 1, by omega⟩ : Fin N)) with rfl | hl
    · rw [Function.comp_apply, Equiv.swap_apply_left]
      exact hconst ⟨i + 1, by omega⟩ ⟨i, by omega⟩
    rcases eq_or_ne a (BraidGroup.right (n := N + 1) (⟨i + 1, by omega⟩ : Fin N)) with rfl | hr
    · rw [Function.comp_apply, Equiv.swap_apply_right]
      exact hconst ⟨i, by omega⟩ ⟨i + 1, by omega⟩
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hl hr]
  | place j u =>
    simpa [letterWord, wordOperator, letterPlace] using map_commute_placeEnd (hγ j u)

/-- The product of the letters is the word of their words. -/
theorem prod_letter (w : List (TwistLetter N U)) :
    (w.map fun l => wordOperator t (letterPlace γ) (letterWord l) ℏ).prod =
      wordOperator t (letterPlace γ) (w.flatMap letterWord) ℏ := by
  induction w with
  | nil => simp [wordOperator]
  | cons l w ih =>
    rw [List.map_cons, List.prod_cons, ih]
    simp [wordOperator]

variable {S : Submodule ℂ (⨂[ℂ] _ : Fin (N + 1), V)}

/-- A subspace preserved by the letters is preserved by their words. -/
theorem wordOperator_flatMap_mem
    (hS : ∀ l, ∀ v ∈ S, wordOperator t (letterPlace γ) (letterWord l) ℏ v ∈ S)
    (w : List (TwistLetter N U)) :
    ∀ v ∈ S, wordOperator t (letterPlace γ) (w.flatMap letterWord) ℏ v ∈ S := by
  induction w with
  | nil => simp [wordOperator]
  | cons l w ih =>
    intro v hv
    rw [← prod_letter, List.map_cons, List.prod_cons, prod_letter, Module.End.mul_apply]
    exact hS l _ (ih v hv)

/-- On a preserved subspace the product of the letters is the restricted word. -/
theorem prod_letter_restrict
    (hS : ∀ l, ∀ v ∈ S, wordOperator t (letterPlace γ) (letterWord l) ℏ v ∈ S)
    (w : List (TwistLetter N U)) :
    (w.map fun l => (wordOperator t (letterPlace γ) (letterWord l) ℏ).restrict (hS l)).prod =
      (wordOperator t (letterPlace γ) (w.flatMap letterWord) ℏ).restrict
        (wordOperator_flatMap_mem hS w) := by
  induction w with
  | nil => exact LinearMap.ext fun v => Subtype.ext (by simp [wordOperator])
  | cons l w ih =>
    rw [List.map_cons, List.prod_cons, ih]
    refine LinearMap.ext fun v => Subtype.ext ?_
    simp only [Module.End.mul_apply, LinearMap.restrict_apply, ← prod_letter, List.map_cons,
      List.prod_cons]

variable {Φ : (PowerSeries (EnvelopingPower ℂ g 3))ˣ} {E : (PowerSeries (EnvelopingPower ℂ g 2))ˣ}

open QuantumGroup (RegularRing regularVar formalExp) in
/-- On a subspace that the letters preserve the trace of a product of letters at `ℏ` is the value
of the family element whose formal image has as coefficients the traces of the series. -/
theorem trace_prod_letter_eq_value (hΦ : Φ.val = associatorAt t kzSeries) (hE : E.val = halfExp t)
    (hS : ∀ z ∈ braidDomain V (N + 1) t, ∀ l, ∀ v ∈ S,
      wordOperator t (letterPlace γ) (letterWord l) z v ∈ S)
    (φ : RegularRing →+* PowerSeries ℂ) {a : ℂ}
    (hφ : φ regularVar = (formalExp a : PowerSeries ℂ)) {b : RegularRing}
    (w : List (TwistLetter N U))
    (hb : ∀ k, PowerSeries.coeff k (φ b) = LinearMap.trace ℂ S
      ((PowerSeries.coeff k (wordSeries (letterPlace γ) Φ E (w.flatMap letterWord))).restrict
        (coeff_wordSeries_mem hΦ hE S _ (fun z hz => wordOperator_flatMap_mem (hS z hz) w) k)))
    (hℏ : ℏ ∈ braidDomain V (N + 1) t) (ψ : RegularRing →+* ℂ)
    (hψ : ψ regularVar = Complex.exp (a * ℏ)) :
    LinearMap.trace ℂ S (w.map fun l =>
      (wordOperator t (letterPlace γ) (letterWord l) ℏ).restrict (hS ℏ hℏ l)).prod = ψ b := by
  rw [prod_letter_restrict]
  exact trace_restrict_wordOperator_eq_value hΦ hE S _
    (fun z hz => wordOperator_flatMap_mem (hS z hz) w) φ hφ hb hℏ ψ hψ

end Canon.FiniteType.KZ
