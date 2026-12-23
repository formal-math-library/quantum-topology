import Canon.Lemmas.QuantumTeichmuller.Admissible.FlagClasses
import Canon.Lemmas.QuantumTeichmuller.Admissible.Rigid

/-!
# Admissible triangulations are the rigid ones

A function on the edges of a triangulation gives one on its flags, with signs.  It changes its sign
under the gluings if it is zero on the boundary, and has sum zero on the flags of every side if it
is additive on the faces.  So a triangulation is admissible if and only if it is rigid.

## Main results

* `QuantumTeichmuller.OrderedTriangulation.isAdmissible_iff_isRigid`.
-/

noncomputable section

open Finset TuraevViro

namespace QuantumTeichmuller.OrderedTriangulation

variable {X : OrderedTriangulation}

/-- The sign of a flag. -/
def flagSign (f : X.Flag) : ℤ :=
  X.sideSign f.1 * (-1) ^ (f.2 : ℕ)

theorem flagSign_mul_self (f : X.Flag) : flagSign f * flagSign f = 1 := by
  unfold flagSign
  rcases Int.units_eq_one_or (X.sideSign f.1) with h | h <;>
    rcases neg_one_pow_eq_or ℤ (f.2 : ℕ) with h' | h' <;> simp [h, h']

theorem flagSign_partner {f : X.Flag} (h : X.partner f.1 ≠ f.1) :
    flagSign (X.partner f.1, f.2) = -flagSign f := by
  have hs : X.sideSign (X.partner f.1) = -X.sideSign f.1 := X.sign_partner f.1 h
  simp [flagSign, hs]

theorem flagSign_turn (f : X.Flag) : flagSign (turn f) = -flagSign f := by
  obtain ⟨⟨t, c⟩, k⟩ := f
  have h : ∀ (c : Fin 4) (k : Fin 3), (-1 : ℤ) ^ (c.succAbove k : ℕ) * (-1) ^ (k.predAbove c : ℕ) =
      -((-1) ^ (c : ℕ) * (-1) ^ (k : ℕ)) := by decide
  simp only [flagSign, turn, sideSign]
  push_cast
  linear_combination (X.sign t : ℤ) * h c k

/-- The edge of a flag. -/
def flagEdgeClass (f : X.Flag) : X.Edge :=
  X.edge f.1.1 (flagEdge f.1.2 f.2)

theorem flagEdgeClass_turn (f : X.Flag) : flagEdgeClass (turn f) = flagEdgeClass f :=
  congrArg (X.edge f.1.1) (eq_or_eq_turn_iff.1 (Or.inr rfl)).2

/-- Glued sides have the same edges. -/
theorem flagEdgeClass_partner (f : X.Flag) :
    flagEdgeClass (X.partner f.1, f.2) = flagEdgeClass f := by
  obtain ⟨s, k⟩ := f
  by_cases h : X.partner s = s
  · rw [h]
  · refine (Quot.sound ⟨s.2, k + 1, k + 2, h, rfl, ?_, ?_⟩).symm
    all_goals
      change (univ.erase k).map _ = _
      rw [show univ.erase k = {k + 1, k + 2} by decide +revert]
      simp

theorem flagEdgeClass_surjective : Function.Surjective (flagEdgeClass (X := X)) := by
  rintro ⟨t, e⟩
  obtain ⟨c, k, rfl⟩ : ∃ c k, flagEdge c k = e := by
    revert e
    decide
  exact ⟨((t, c), k), rfl⟩

/-- An edge is internal if none of its flags lies in a side in the boundary. -/
theorem isInternalEdge_iff {e : X.Edge} :
    X.IsInternalEdge e ↔ ∀ f : X.Flag, flagEdgeClass f = e → X.partner f.1 ≠ f.1 := by
  have key : ∀ (i : Fin 4) (s : TetEdge), i ∉ s.1 ↔ ∃ k, flagEdge i k = s := by decide
  constructor
  · rintro h ⟨⟨t, i⟩, k⟩ rfl hi
    exact h t i _ hi ((key _ _).2 ⟨k, rfl⟩) rfl
  · rintro h t i s hi hs rfl
    obtain ⟨k, rfl⟩ := (key i s).1 hs
    exact h ((t, i), k) rfl hi

/-- The faces of a tetrahedron by their vertices and by the opposite vertex. -/
theorem sum_flagEdge_eq_zero_iff {g : TetEdge → ℤ} :
    (∀ c, ∑ k : Fin 3, (-1) ^ (k : ℕ) * g (flagEdge c k) = 0) ↔
      ∀ (i j k : Fin 4) (hij : i < j) (hjk : j < k), g ⟨{i, j}, card_pair hij.ne⟩ +
        g ⟨{j, k}, card_pair hjk.ne⟩ = g ⟨{i, k}, card_pair (hij.trans hjk).ne⟩ := by
  have key : ∀ (i j k : Fin 4) (hij : i < j) (hjk : j < k), ∃ c : Fin 4,
      flagEdge c 2 = ⟨{i, j}, card_pair hij.ne⟩ ∧ flagEdge c 0 = ⟨{j, k}, card_pair hjk.ne⟩ ∧
        flagEdge c 1 = ⟨{i, k}, card_pair (hij.trans hjk).ne⟩ := by
    decide
  have key' : ∀ c : Fin 4, ∃ (i j k : Fin 4) (hij : i < j) (hjk : j < k),
      flagEdge c 2 = ⟨{i, j}, card_pair hij.ne⟩ ∧ flagEdge c 0 = ⟨{j, k}, card_pair hjk.ne⟩ ∧
        flagEdge c 1 = ⟨{i, k}, card_pair (hij.trans hjk).ne⟩ := by
    decide
  have h (c) : ∑ k : Fin 3, (-1) ^ (k : ℕ) * g (flagEdge c k) =
      g (flagEdge c 0) - g (flagEdge c 1) + g (flagEdge c 2) := by
    rw [Fin.sum_univ_three]
    simp
    ring
  simp only [h]
  constructor
  · intro h' i j k hij hjk
    obtain ⟨c, h₂, h₀, h₁⟩ := key i j k hij hjk
    rw [← h₂, ← h₀, ← h₁]
    linarith [h' c]
  · intro h' c
    obtain ⟨i, j, k, hij, hjk, h₂, h₀, h₁⟩ := key' c
    rw [h₂, h₀, h₁]
    linarith [h' i j k hij hjk]

/-- A function on the flags that does not change under turns and gluings comes from the edges. -/
theorem exists_comp_flagEdgeClass_eq {h : X.Flag → ℤ} (h₁ : ∀ f, h (turn f) = h f)
    (h₂ : ∀ f, X.partner f.1 ≠ f.1 → h (X.partner f.1, f.2) = h f) :
    ∃ g : X.Edge → ℤ, ∀ f, g (flagEdgeClass f) = h f := by
  have hf (x : X.Tet × TetEdge) : ∃ f : X.Flag, f.1.1 = x.1 ∧ flagEdge f.1.2 f.2 = x.2 := by
    obtain ⟨c, k, h⟩ : ∃ c k, flagEdge c k = x.2 := by
      generalize x.2 = e
      revert e
      decide
    exact ⟨((x.1, c), k), rfl, h⟩
  choose φ hφ hφ' using hf
  have hw {f : X.Flag} {x : X.Tet × TetEdge} (h₀ : x.1 = f.1.1) (h' : x.2 = flagEdge f.1.2 f.2) :
      h (φ x) = h f := by
    rcases eq_or_eq_turn_iff.2 ⟨(hφ x).trans h₀, (hφ' x).trans h'⟩ with e | e
    · rw [e]
    · rw [e, h₁]
  refine ⟨Quot.lift (fun x => h (φ x)) fun x y ⟨i, j, k, hi, hy, hx', hy'⟩ => ?_,
    fun f => hw rfl rfl⟩
  have hjk : j ≠ k := fun e => by simpa [hx', e] using x.2.2
  have key : ∀ j k : Fin 3, j ≠ k → ∃ m, univ.erase m = {j, k} := by decide
  obtain ⟨m, hm⟩ := key j k hjk
  rw [hw (f := ((x.1, i), m)) rfl (Subtype.ext (by simp [flagEdge, hm, hx'])),
    hw (f := (X.partner (x.1, i), m)) hy (Subtype.ext (by simp [flagEdge, hm, hy']))]
  exact (h₂ ((x.1, i), m) hi).symm

/-- **A triangulation is admissible if and only if it is rigid.** -/
theorem isAdmissible_iff_isRigid : X.IsAdmissible ↔ X.IsRigid := by
  rw [isAdmissible_iff_flags]
  constructor
  · intro hX g h₀ h₁
    have hH := hX (Finsupp.equivFunOnFinite.symm fun f => flagSign f * g (flagEdgeClass f))
      (fun f => ?_) (fun f => ?_) fun s => ?_
    · funext e
      obtain ⟨f, rfl⟩ := flagEdgeClass_surjective e
      have h : flagSign f * g (flagEdgeClass f) = 0 := DFunLike.congr_fun hH f
      exact (mul_eq_zero.1 h).resolve_left (left_ne_zero_of_mul_eq_one (flagSign_mul_self f))
    · change flagSign _ * g _ = -(flagSign f * g _)
      rw [flagEdgeClass_partner]
      by_cases h : X.partner f.1 = f.1
      · rw [h₀ _ fun hi => isInternalEdge_iff.1 hi f rfl h, mul_zero, mul_zero, neg_zero]
      · rw [flagSign_partner h, neg_mul]
    · change flagSign _ * g _ = -(flagSign f * g _)
      rw [flagEdgeClass_turn, flagSign_turn, neg_mul]
    · change ∑ k : Fin 3, (X.sideSign s : ℤ) * (-1) ^ (k : ℕ) * g (X.edge s.1 (flagEdge s.2 k)) = 0
      simp only [mul_assoc]
      rw [← mul_sum, (sum_flagEdge_eq_zero_iff (g := fun e => g (X.edge s.1 e))).2 (h₁ s.1) s.2,
        mul_zero]
  · intro hX H h₁ h₂ h₃
    obtain ⟨g, hg⟩ := exists_comp_flagEdgeClass_eq (h := fun f => flagSign f * H f)
      (fun f => by rw [flagSign_turn, h₂, neg_mul_neg])
      fun f h => by rw [flagSign_partner h, h₁, neg_mul_neg]
    have hg₀ : g = 0 := hX g (fun e he => ?_) fun t =>
      (sum_flagEdge_eq_zero_iff (g := fun e => g (X.edge t e))).1 fun c => ?_
    · ext f
      have h : flagSign f * H f = 0 := by rw [← hg, hg₀, Pi.zero_apply]
      exact (mul_eq_zero.1 h).resolve_left (left_ne_zero_of_mul_eq_one (flagSign_mul_self f))
    · rw [isInternalEdge_iff] at he
      push Not at he
      obtain ⟨f, rfl, hf⟩ := he
      have h : H f = -H f := by rw [← h₁, hf]
      rw [hg, self_eq_neg.1 h, mul_zero]
    · have h (k : Fin 3) : (-1) ^ (k : ℕ) * g (X.edge t (flagEdge c k)) =
          X.sideSign (t, c) * H ((t, c), k) := by
        have h' : ((-1) ^ (k : ℕ) : ℤ) * (-1) ^ (k : ℕ) = 1 := by rw [← mul_pow]; simp
        change _ * g (flagEdgeClass ((t, c), k)) = _
        rw [hg, flagSign]
        linear_combination (X.sideSign (t, c) : ℤ) * H ((t, c), k) * h'
      rw [sum_congr rfl fun k _ => h k, ← mul_sum, h₃, mul_zero]

end QuantumTeichmuller.OrderedTriangulation

end
