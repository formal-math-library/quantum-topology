/-
Odd symplectic vector spaces as odd symplectic manifolds.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.HedgehogFibration.Standard
import Canon.Lemmas.FurtherNotions.BVBFV.DarbouxBasis

/-!
# Odd symplectic vector spaces as manifolds

An odd symplectic graded vector space is an odd symplectic manifold, on which the linear forms are
functions.  Any Darboux basis gives global Darboux coordinates.

## Main definitions

* `QuantisationTheory.BVBFV.IsVectorSpace b s l`: the odd symplectic manifold is a vector space.

## Main results

* `QuantisationTheory.BVBFV.exists_isVectorSpace`
-/

open TopologicalSpace Supermanifold Module BVBFV

universe u

noncomputable section

namespace QuantisationTheory.BVBFV

variable {V : ℤ → Type u} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ}

/-- The odd symplectic manifold `M` is the **odd symplectic vector space** `(V, b)`, where `V g` is
the part whose coordinates have degree `g`:

* the linear forms on `V g` are functions `l g` on `M`, of degree `g` and of the parity of `g`;
* a morphism to `M` is given by the pullbacks of the linear forms, which may be any functions of the
  right parities, depending linearly on the forms;
* the bracket of the linear forms `b(v, ·)` and `b(w, ·)` is the constant `± b(v, w)`, with the sign
  that makes the symmetric form `b` antisymmetric as brackets are.

See more: cmr-perturbative-quantum-gauge p.15
See more: cmr-classical-bv-theories p.53 -/
structure IsVectorSpace (b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ) {M : Supermanifold.{0}}
    (s : OddSymplecticStructure M) (l : ∀ g, Dual ℝ (V g) →ₗ[ℝ] M.functions ⊤) : Prop where
  parity : ∀ g a, (M.functions ⊤).parity (l g a) = (-1 : ℝ) ^ g • l g a
  euler : ∀ g a, s.euler ⊤ (l g a) = (g : ℝ) • l g a
  bracket : ∀ g h v w, s.bracket ⊤ (l (-1 - g) (b g _ v)) (l (-1 - h) (b h _ w)) =
    algebraMap ℝ _ ((-1) ^ (g + 1) * b g h v w)
  existsUnique : ∀ {T : Supermanifold.{0}} (m : ∀ g, Dual ℝ (V g) →ₗ[ℝ] T.functions ⊤),
    (∀ g a, (T.functions ⊤).parity (m g a) = (-1 : ℝ) ^ g • m g a) →
      ∃! f : Hom T M, ∀ g a, f.onGlobal (l g a) = m g a

/-- The pairing of homogeneous vectors. -/
def vectorPairing (b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ) (p q : Σ g, V g) : ℝ :=
  b p.1 q.1 p.2 q.2

/-- The value of a linear form on `V g` at a homogeneous vector. -/
def vectorValue (p : Σ g, V g) (g : ℤ) : Dual ℝ (V g) →ₗ[ℝ] ℝ :=
  if h : p.1 = g then Dual.eval ℝ (V g) (h ▸ p.2) else 0

theorem vectorValue_self {g : ℤ} (v : V g) (a : Dual ℝ (V g)) : vectorValue ⟨g, v⟩ g a = a v := by
  simp [vectorValue]

theorem vectorValue_of_ne {p : Σ g, V g} {g : ℤ} (h : p.1 ≠ g) (a : Dual ℝ (V g)) :
    vectorValue p g a = 0 := by
  simp [vectorValue, h]

/-- Every odd symplectic vector space has a Darboux basis of even vectors `p i` and odd vectors
`p' i`. -/
theorem exists_darboux_pairs (hb : IsOddSymplectic b) : ∃ (n : ℕ) (p p' : Fin n → Σ g, V g),
    (∀ i, Even (p i).1 ∧ (p' i).1 = -1 - (p i).1) ∧
    (∀ i j, vectorPairing b (p i) (p' j) = if i = j then 1 else 0) ∧
    (∀ i j, vectorPairing b (p i) (p j) = 0 ∧ vectorPairing b (p' i) (p' j) = 0) ∧
    ∀ g, Submodule.span ℝ {v : V g | ∃ i, (⟨g, v⟩ : Σ g, V g) = p i ∨ ⟨g, v⟩ = p' i} = ⊤ := by
  obtain ⟨ι, _, _, deg, deg', x, ξ, h⟩ := FurtherNotions.OddSymplectic.exists_isDarbouxBasis hb
  let X : ι → Σ g, V g := fun i => ⟨deg i, x i⟩
  let Ξ : ι → Σ g, V g := fun i => ⟨deg' i, ξ i⟩
  have hXΞ : ∀ i j, vectorPairing b (X i) (Ξ j) = if i = j then 1 else 0 := h.pairing
  have hΞX : ∀ i j, vectorPairing b (Ξ i) (X j) = if i = j then 1 else 0 := fun i j =>
    (hb.2.2.2.1 _ _ _ _).trans ((hXΞ j i).trans (if_congr eq_comm rfl rfl))
  have hXX : ∀ i j, vectorPairing b (X i) (X j) = 0 := h.pairing_left
  have hΞΞ : ∀ i j, vectorPairing b (Ξ i) (Ξ j) = 0 := h.pairing_right
  have H : ∀ i, ∃ p p' : Σ g, V g, (Even p.1 ∧ p'.1 = -1 - p.1) ∧
      (p = X i ∧ p' = Ξ i ∨ p = Ξ i ∧ p' = X i) := fun i => by
    have h0 := h.degree i
    rcases Int.even_or_odd (deg i) with hi | hi
    · exact ⟨X i, Ξ i, ⟨hi, by simp only [X, Ξ]; omega⟩, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨Ξ i, X i, ⟨by simp only [Ξ]; grind, by simp only [X, Ξ]; omega⟩, .inr ⟨rfl, rfl⟩⟩
  choose p p' hp hp' using H
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, p ∘ e.symm, p' ∘ e.symm, fun i => hp _, fun i j => ?_, fun i j => ?_,
    fun g => ?_⟩
  · rcases eq_or_ne i j with rfl | hij
    · rcases hp' (e.symm i) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [h₁, h₂, hXΞ, hΞX]
    · rcases hp' (e.symm i) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
        rcases hp' (e.symm j) with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ <;>
        simp [h₁, h₄, hXΞ, hΞX, hXX, hΞΞ, hij]
  · rcases eq_or_ne i j with rfl | hij
    · rcases hp' (e.symm i) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [h₁, h₂, hXX, hΞΞ]
    · rcases hp' (e.symm i) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
        rcases hp' (e.symm j) with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ <;>
        simp [h₁, h₂, h₃, h₄, hXΞ, hΞX, hXX, hΞΞ, hij]
  · refine top_le_iff.1 ((h.span g).ge.trans (Submodule.span_mono ?_))
    rintro v ⟨i, hi⟩
    refine ⟨e i, ?_⟩
    rw [Function.comp_apply, Function.comp_apply, e.symm_apply_apply]
    rcases hp' i with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂]
    exacts [hi, hi.symm]

section Pairs

variable {n : ℕ} {p p' : Fin n → Σ g, V g}

/-- A linear form in terms of a Darboux basis. -/
theorem apply_eq_sum (hb : IsOddSymplectic b)
    (h : ∀ i j, vectorPairing b (p i) (p' j) = if i = j then 1 else 0)
    (h₀ : ∀ i j, vectorPairing b (p i) (p j) = 0 ∧ vectorPairing b (p' i) (p' j) = 0)
    (hs : ∀ g, Submodule.span ℝ {v : V g | ∃ i, (⟨g, v⟩ : Σ g, V g) = p i ∨ ⟨g, v⟩ = p' i} = ⊤)
    {g : ℤ} (a : Dual ℝ (V g)) (v : V g) :
    a v = ∑ i, (vectorValue (p i) g a * b (p' i).1 g (p' i).2 v +
      vectorValue (p' i) g a * b (p i).1 g (p i).2 v) := by
  have h' : ∀ i j, vectorPairing b (p' i) (p j) = if i = j then 1 else 0 := fun i j =>
    (hb.2.2.2.1 _ _ _ _).trans ((h j i).trans (if_congr eq_comm rfl rfl))
  suffices H : a = ∑ i, (vectorValue (p i) g a • b (p' i).1 g (p' i).2 +
      vectorValue (p' i) g a • b (p i).1 g (p i).2) by
    conv_lhs => rw [H]
    simp [LinearMap.sum_apply]
  refine LinearMap.ext_on (hs g) ?_
  rintro v ⟨j, hj | hj⟩
  · have e : ∀ i, b (p' i).1 g (p' i).2 v = (if i = j then 1 else 0) ∧
        b (p i).1 g (p i).2 v = 0 := fun i => by
      have h1 := h' i j
      have h2 := (h₀ i j).1
      rw [← hj] at h1 h2
      exact ⟨h1, h2⟩
    simp [LinearMap.sum_apply, e, ← hj, vectorValue_self]
  · have e : ∀ i, b (p' i).1 g (p' i).2 v = 0 ∧
        b (p i).1 g (p i).2 v = if i = j then 1 else 0 := fun i => by
      have h1 := h i j
      have h2 := (h₀ i j).2
      rw [← hj] at h1 h2
      exact ⟨h2, h1⟩
    simp [LinearMap.sum_apply, e, ← hj, vectorValue_self]

/-- Values of linear forms restrict equations to one degree. -/
theorem vectorValue_smul {A : Type*} [AddCommGroup A] [Module ℝ A] {p : Σ g, V g} {g : ℤ} {x y : A}
    (h : p.1 = g → x = y) (a : Dual ℝ (V g)) : vectorValue p g a • x = vectorValue p g a • y := by
  by_cases hp : p.1 = g
  · rw [h hp]
  · rw [vectorValue_of_ne hp, zero_smul, zero_smul]

/-- The value of the linear form that a vector gives. -/
theorem vectorValue_pairing (hb : IsOddSymplectic b) {g k : ℤ} (hgk : g + k = -1) (v : V g)
    (q : Σ g, V g) : vectorValue q k (b g k v) = b g q.1 v q.2 := by
  obtain ⟨h, w⟩ := q
  by_cases hq : h = k
  · subst hq
    exact vectorValue_self _ _
  · rw [vectorValue_of_ne hq, hb.2.2.1 g h (by omega)]
    rfl

/-- The linear functions on the superdomain with coordinates dual to the vectors `p i`, `p' i`. -/
def linearFunction (p p' : Fin n → Σ g, V g) (O : Opens (EuclideanSpace ℝ (Fin n))) (g : ℤ) :
    Dual ℝ (V g) →ₗ[ℝ] domainAlgebra n n O :=
  ∑ i, ((vectorValue (p i) g).smulRight (evenFunction i) +
    (vectorValue (p' i) g).smulRight (oddFunction i))

theorem linearFunction_apply {O : Opens (EuclideanSpace ℝ (Fin n))} (g : ℤ) (a : Dual ℝ (V g)) :
    linearFunction p p' O g a =
      ∑ i, (vectorValue (p i) g a • evenFunction i + vectorValue (p' i) g a • oddFunction i) := by
  simp [linearFunction, LinearMap.sum_apply]

section

variable (hb : IsOddSymplectic b) (hp : ∀ i, Even (p i).1 ∧ (p' i).1 = -1 - (p i).1)
  (h : ∀ i j, vectorPairing b (p i) (p' j) = if i = j then 1 else 0)
  (h₀ : ∀ i j, vectorPairing b (p i) (p j) = 0 ∧ vectorPairing b (p' i) (p' j) = 0)
  (hs : ∀ g, Submodule.span ℝ {v : V g | ∃ i, (⟨g, v⟩ : Σ g, V g) = p i ∨ ⟨g, v⟩ = p' i} = ⊤)
  {O : Opens (EuclideanSpace ℝ (Fin n))}

include hp in
theorem parity_linearFunction (g : ℤ) (a : Dual ℝ (V g)) :
    (domainAlgebra n n O).parity (linearFunction p p' O g a) =
      (-1 : ℝ) ^ g • linearFunction p p' O g a := by
  rw [linearFunction_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, map_smul, map_smul, parity_evenFunction, parity_oddFunction, smul_add,
    smul_comm _ (vectorValue (p i) g a), smul_comm _ (vectorValue (p' i) g a)]
  refine congrArg₂ (· + ·) (vectorValue_smul (fun hi => ?_) a) (vectorValue_smul (fun hi => ?_) a)
  · rw [← hi, (hp i).1.neg_one_zpow, one_smul]
  · rw [← hi, (hp i).2, (odd_neg_one.sub_even (hp i).1).neg_one_zpow, neg_smul, one_smul]

include hp in
theorem standardEuler_linearFunction (g : ℤ) (a : Dual ℝ (V g)) :
    standardEuler (fun i => (p i).1) (linearFunction p p' O g a) =
      (g : ℝ) • linearFunction p p' O g a := by
  rw [linearFunction_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, map_smul, map_smul, smul_add, smul_comm _ (vectorValue (p i) g a),
    smul_comm _ (vectorValue (p' i) g a), standardEuler_evenFunction, standardEuler_oddFunction]
  refine congrArg₂ (· + ·) (vectorValue_smul (fun hi => ?_) a) (vectorValue_smul (fun hi => ?_) a)
  · rw [← hi]
  · rw [← hi, (hp i).2]

include hb hp h h₀ hs in
/-- The form in terms of a Darboux basis, with the sign of the bracket. -/
theorem sum_pairing_eq {g k : ℤ} (v : V g) (w : V k) :
    ∑ i, (b g (p i).1 v (p i).2 * b k (p' i).1 w (p' i).2 -
      b g (p' i).1 v (p' i).2 * b k (p i).1 w (p i).2) = (-1) ^ (g + 1) * b g k v w := by
  have hz {g k : ℤ} (v : V g) (w : V k) (hgk : g + k ≠ -1) : b g k v w = 0 := by
    rw [hb.2.2.1 g k hgk]
    rfl
  rcases ne_or_eq k (-1 - g) with hk | rfl
  · rw [hz v w (by omega), mul_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi := (hp i).2
    have h₁ : b g (p i).1 v (p i).2 * b k (p' i).1 w (p' i).2 = 0 := by
      by_cases hg : g + (p i).1 = -1
      · rw [hz w (p' i).2 (by omega), mul_zero]
      · rw [hz v (p i).2 hg, zero_mul]
    have h₂ : b g (p' i).1 v (p' i).2 * b k (p i).1 w (p i).2 = 0 := by
      by_cases hg : g + (p' i).1 = -1
      · rw [hz w (p i).2 (by omega), mul_zero]
      · rw [hz v (p' i).2 hg, zero_mul]
    rw [h₁, h₂, sub_zero]
  · rw [apply_eq_sum hb h h₀ hs (b g (-1 - g) v) w, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [vectorValue_pairing hb (by ring), vectorValue_pairing hb (by ring), hb.2.2.2.1 (p' i).1,
      hb.2.2.2.1 (p i).1]
    have hi := hp i
    rcases Int.even_or_odd g with hg | hg
    · rw [hz v (p i).2 (by grind), hg.add_one.neg_one_zpow]
      ring
    · rw [hz v (p' i).2 (by grind), hg.add_one.neg_one_zpow]
      ring

include hb hp h h₀ hs in
theorem standardBracket_linearFunction {g k : ℤ} (v : V g) (w : V k) :
    standardBracket (linearFunction p p' O (-1 - g) (b g _ v))
      (linearFunction p p' O (-1 - k) (b k _ w)) =
        algebraMap ℝ _ ((-1) ^ (g + 1) * b g k v w) := by
  rw [linearFunction_apply, linearFunction_apply, ← sum_pairing_eq hb hp h h₀ hs v w,
    ← standardBracket_linear]
  simp only [vectorValue_pairing hb (add_sub_cancel _ _)]

include hb hp h h₀ in
/-- The coordinates are linear functions. -/
theorem linearFunction_coordinate (i : Fin n) :
    linearFunction p p' O (p i).1 (b (p' i).1 _ (p' i).2) = evenFunction i ∧
      linearFunction p p' O (p' i).1 (b (p i).1 _ (p i).2) = oddFunction i := by
  have hi := (hp i).2
  have h' : ∀ j, b (p' i).1 (p j).1 (p' i).2 (p j).2 = if i = j then 1 else 0 := fun j =>
    (hb.2.2.2.1 _ _ _ _).trans ((h j i).trans (if_congr eq_comm rfl rfl))
  have h₁ : ∀ j, b (p i).1 (p' j).1 (p i).2 (p' j).2 = if i = j then 1 else 0 := h i
  have h₂ : ∀ j, b (p i).1 (p j).1 (p i).2 (p j).2 = 0 := fun j => (h₀ i j).1
  have h₃ : ∀ j, b (p' i).1 (p' j).1 (p' i).2 (p' j).2 = 0 := fun j => (h₀ i j).2
  constructor <;> rw [linearFunction_apply] <;>
    simp [vectorValue_pairing hb (show (p' i).1 + (p i).1 = -1 by omega),
      vectorValue_pairing hb (show (p i).1 + (p' i).1 = -1 by omega), h', h₁, h₂, h₃]

include hb hp h h₀ hs in
/-- **An odd symplectic vector space is an odd symplectic manifold.** -/
theorem isVectorSpace_standardStructure :
    IsVectorSpace b (standardStructure fun i => (p i).1) (linearFunction p p' _) where
  parity := parity_linearFunction hp
  euler := standardEuler_linearFunction hp
  bracket _ _ := standardBracket_linearFunction hb hp h h₀ hs
  existsUnique {T} m hm := by
    let X : Fin n → T.functions ⊤ := fun i => m (p i).1 (b (p' i).1 _ (p' i).2)
    let Θ : Fin n → T.functions ⊤ := fun i => m (p' i).1 (b (p i).1 _ (p i).2)
    have hX : ∀ i, (T.functions ⊤).parity (X i) = X i := fun i => by
      rw [hm, (hp i).1.neg_one_zpow, one_smul]
    have hΘ : ∀ i, (T.functions ⊤).parity (Θ i) = -Θ i := fun i => by
      have : Odd (p' i).1 := by
        rw [(hp i).2]
        exact odd_neg_one.sub_even (hp i).1
      rw [hm, this.neg_one_zpow, neg_smul, one_smul]
    obtain ⟨f, hf, hf'⟩ := existsUnique_hom (W := ⊤) T X Θ hX hΘ fun x =>
      ⟨WithLp.toLp 2 fun i => T.evalAt x (X i), trivial, fun _ => rfl⟩
    refine ⟨f, fun g a => ?_, fun f' h' => hf' f' ⟨fun i => ?_, fun i => ?_⟩⟩
    · let φ := f.onGlobal.toAlgHom
      have e : a = ∑ i, (vectorValue (p i) g a • b (p' i).1 g (p' i).2 +
          vectorValue (p' i) g a • b (p i).1 g (p i).2) :=
        LinearMap.ext fun v => (apply_eq_sum hb h h₀ hs a v).trans (by simp [LinearMap.sum_apply])
      refine (congrArg φ (linearFunction_apply g a)).trans ((map_sum φ _ _).trans ?_)
      conv_rhs => rw [e, map_sum]
      refine Finset.sum_congr rfl fun i _ => (map_add φ _ _).trans ?_
      rw [map_add (m g), map_smul (m g), map_smul (m g)]
      refine congrArg₂ (· + ·) ((map_smul φ _ _).trans ?_) ((map_smul φ _ _).trans ?_)
      · exact (congrArg _ (hf.1 i)).trans (vectorValue_smul (fun hi => by subst hi; rfl) a)
      · exact (congrArg _ (hf.2 i)).trans (vectorValue_smul (fun hi => by subst hi; rfl) a)
    · exact (congrArg f'.onGlobal (linearFunction_coordinate hb hp h h₀ i).1.symm).trans (h' _ _)
    · exact (congrArg f'.onGlobal (linearFunction_coordinate hb hp h h₀ i).2.symm).trans (h' _ _)

end

end Pairs

/-- **Every odd symplectic vector space is an odd symplectic manifold**, with linear coordinates. -/
theorem exists_isVectorSpace (hb : IsOddSymplectic b) : ∃ (n : ℕ) (d : Fin n → ℤ)
    (l : ∀ g, Dual ℝ (V g) →ₗ[ℝ] (superDomain n n ⊤).functions ⊤),
    IsVectorSpace b (standardStructure d) l ∧ (∀ i, ∃ g a, l g a = evenCoordinate i) ∧
      ∀ i, ∃ g a, l g a = oddCoordinate i := by
  obtain ⟨n, p, p', hp, h, h₀, hs⟩ := exists_darboux_pairs hb
  exact ⟨n, fun i => (p i).1, linearFunction p p' _,
    isVectorSpace_standardStructure hb hp h h₀ hs,
    fun i => ⟨_, _, (linearFunction_coordinate hb hp h h₀ i).1⟩,
    fun i => ⟨_, _, (linearFunction_coordinate hb hp h h₀ i).2⟩⟩

end QuantisationTheory.BVBFV
