import Canon.Lemmas.Soergel.TraceWord
import Canon.Lemmas.Soergel.Stabilisation
import Canon.Lemmas.Soergel.Invariance
import Canon.Lemmas.Braid.MarkovWord
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.PLMarkov.Assembly
import Canon.Lemmas.Knot.Isotopy

/-!
# Triply graded homology and closures of braids

The triply graded homology of the Rouquier complex of a braid word depends only on the closure of
the braid, up to a shift of its three gradings (Khovanov). It is stated here over any commutative
ring of coefficients, for two braid words whose braids close to equivalent links, for the homology
defined from Hochschild homology (`Soergel.tripleHomology`) and for the one defined from
Hochschild cohomology (`Soergel.HHH`).
-/

namespace Soergel

open scoped Manifold

/-- The triply graded homologies, defined from Hochschild homology, of the Rouquier complexes of
two braid words whose braids close to equivalent oriented links agree up to a shift of the three
gradings. -/
theorem exists_shift_tripleHomology_of_isClosure (k : Type) [CommRing k] {n n' m : ℕ}
    (w : List (Fin (n - 1) × Bool)) (w' : List (Fin (n' - 1) × Bool))
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L)
    (hL' : Braid.IsClosure (Braid.BraidGroup.mk n' (FreeGroup.mk w')) L')
    (h : L.Equivalent L') :
    ∃ a b c : ℤ, ∀ i p l : ℤ,
      Nonempty (tripleHomology (rouquierEH k n w) i p l ≃ₗ[k]
        tripleHomology (rouquierEH k n' w') (i + a) (p + b) (l + c)) := by
  let R : (Σ n, List (Fin (n - 1) × Bool)) → (Σ n, List (Fin (n - 1) × Bool)) → Prop :=
    fun x y => ∃ a b c : ℤ, ∀ i p l : ℤ,
      Nonempty (tripleHomology (rouquierEH k x.1 x.2) i p l ≃ₗ[k]
        tripleHomology (rouquierEH k y.1 y.2) (i + a) (p + b) (l + c))
  have hzero : ∀ (x y : Σ n, List (Fin (n - 1) × Bool)),
      (∀ i p l : ℤ, Nonempty (tripleHomology (rouquierEH k x.1 x.2) i p l ≃ₗ[k]
        tripleHomology (rouquierEH k y.1 y.2) i p l)) → R x y := fun x y hxy =>
    ⟨0, 0, 0, fun i p l => by
      rw [add_zero, add_zero, add_zero]
      exact hxy i p l⟩
  have hR : Equivalence R := by
    refine ⟨fun x => hzero x x fun i p l => ⟨LinearEquiv.refl _ _⟩, ?_, ?_⟩
    · rintro x y ⟨a, b, c, hxy⟩
      refine ⟨-a, -b, -c, fun i p l => ?_⟩
      have e := hxy (i + -a) (p + -b) (l + -c)
      rw [neg_add_cancel_right, neg_add_cancel_right, neg_add_cancel_right] at e
      exact e.elim fun e => ⟨e.symm⟩
    · rintro x y z ⟨a, b, c, hxy⟩ ⟨a', b', c', hyz⟩
      refine ⟨a + a', b + b', c + c', fun i p l => ?_⟩
      obtain ⟨e₁⟩ := hxy i p l
      have e₂ := hyz (i + a) (p + b) (l + c)
      rw [add_assoc, add_assoc, add_assoc] at e₂
      exact e₂.elim fun e₂ => ⟨e₁.trans e₂⟩
  have h_mk : ∀ (n : ℕ) (w w' : List (Fin (n - 1) × Bool)),
      Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk w') →
        R ⟨n, w⟩ ⟨n, w'⟩ := fun n w w' hww' =>
    hzero ⟨n, w⟩ ⟨n, w'⟩ fun i p l =>
      BimoduleComplex.tripleHomology_equiv_of_homotopyEquivalent
        (homotopyEquivalent_rouquierEH_of_mk_eq k n w w' hww') i p l
  have h_comm : ∀ (n : ℕ) (w₁ w₂ : List (Fin (n - 1) × Bool)),
      R ⟨n, w₁ ++ w₂⟩ ⟨n, w₂ ++ w₁⟩ := fun n w₁ w₂ =>
    hzero ⟨n, w₁ ++ w₂⟩ ⟨n, w₂ ++ w₁⟩ fun i p l =>
      tripleHomology_rouquierEH_append_comm w₁ w₂ i p l
  have h_stab : ∀ (n : ℕ) (_ : 0 < n) (w : List (Fin (n - 1) × Bool)) (e : Bool),
      R ⟨n + 1, ((⟨n - 1, by omega⟩ : Fin (n + 1 - 1)), e) ::
        w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (n + 1 - 1)), x.2)⟩ ⟨n, w⟩ := by
    intro n hn w e
    cases e
    · refine ⟨0, 1, 0, fun i p l => ?_⟩
      rw [add_zero, add_zero]
      exact nonempty_tripleHomology_rouquierEH_stabilisation_neg n hn w i p l
    · refine ⟨-1, 1, -1, fun i p l => ?_⟩
      rw [← sub_eq_add_neg, ← sub_eq_add_neg]
      exact nonempty_tripleHomology_rouquierEH_stabilisation_pos n hn w i p l
  -- the number of components is zero exactly when there are no strands
  have hcomp : ∀ {q : ℕ} (u : List (Fin (q - 1) × Bool))
      {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m},
      Braid.IsClosure (Braid.BraidGroup.mk q (FreeGroup.mk u)) K → (q = 0 ↔ m = 0) := by
    intro q u K hK
    obtain ⟨v, K₀, -, ⟨f, hf, -⟩, -⟩ := hK
    constructor
    · intro hq
      rcases Nat.eq_zero_or_pos m with hm | hm
      · exact hm
      · exact absurd (f ⟨0, hm⟩).pos (by omega)
    · intro hm
      rcases Nat.eq_zero_or_pos q with hq | hq
      · exact hq
      · obtain ⟨c, -⟩ := hf ⟨0, hq⟩
        exact absurd c.pos (by omega)
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have hn' : n' = 0 := (hcomp w' hL').2 ((hcomp w hL).1 hn)
    subst hn hn'
    have hw : w = [] := by
      cases w with
      | nil => rfl
      | cons x _ => exact x.1.elim0
    have hw' : w' = [] := by
      cases w' with
      | nil => rfl
      | cons x _ => exact x.1.elim0
    subst hw hw'
    exact hR.refl ⟨0, []⟩
  · have hn' : 0 < n' := by
      rcases Nat.eq_zero_or_pos n' with hn' | hn'
      · exact absurd ((hcomp w hL).2 ((hcomp w' hL').1 hn')) (by omega)
      · exact hn'
    exact Braid.rel_of_markovEquiv R hR h_mk h_comm h_stab w w'
      (Braid.markovEquiv_of_equivalent_closures hn hn' hL hL' h)

/-- The triply graded homologies `HHH` of the Rouquier complexes of two braid words whose braids
close to the same oriented link agree up to a shift of the three gradings. -/
theorem exists_shift_HHH_of_isClosure (k : Type) [CommRing k] {n n' m : ℕ}
    (w : List (Fin (n - 1) × Bool)) (w' : List (Fin (n' - 1) × Bool))
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L)
    (hL' : Braid.IsClosure (Braid.BraidGroup.mk n' (FreeGroup.mk w')) L) :
    ∃ a b c : ℤ, ∀ i j l : ℤ,
      Nonempty (HHH (rouquierEH k n w) i j l ≃ₗ[k]
        HHH (rouquierEH k n' w') (i + a) (j + b) (l + c)) := by
  obtain ⟨a, b, c, h⟩ :=
    exists_shift_tripleHomology_of_isClosure k w w' hL hL' (Knot.Link.Equivalent.refl L)
  refine ⟨b + 2 * a - 2 * ((n' : ℤ) - n), (n' : ℤ) - n - a, c, fun i j l => ?_⟩
  obtain ⟨e⟩ := h ((n : ℤ) - j) (i + 2 * j) l
  have e₁ := HHH.equivTripleHomology (rouquierEH k n w) i j l
  have e₂ := HHH.equivTripleHomology (rouquierEH k n' w')
    (i + (b + 2 * a - 2 * ((n' : ℤ) - n))) (j + ((n' : ℤ) - n - a)) (l + c)
  rw [show (n' : ℤ) - (j + ((n' : ℤ) - n - a)) = (n : ℤ) - j + a by ring,
    show i + (b + 2 * a - 2 * ((n' : ℤ) - n)) + 2 * (j + ((n' : ℤ) - n - a)) = i + 2 * j + b by
      ring] at e₂
  exact ⟨(e₁.trans e).trans e₂.symm⟩

end Soergel
