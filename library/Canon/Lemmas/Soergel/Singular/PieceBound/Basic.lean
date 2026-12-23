import Canon.Soergel.Singular.BraidComplex
import Mathlib.Data.Int.Interval
import Mathlib.RingTheory.Finiteness.Bilinear

/-!
# The bidegrees of the complexes of coloured braid words

The complex of a coloured braid word has finitely generated pieces; they vanish in internal
degrees below some bound and outside an interval of homological degrees.

## Main definitions

* `Soergel.GradedBimoduleComplex.PieceBound M c`: both properties, with the bound `c`.

## Main results

* `Soergel.GradedBimoduleComplex.PieceBound.tensor`: they pass to tensor products.
* `Soergel.Singular.exists_pieceBound_braidComplex`: every word has such a bound.
-/

noncomputable section

namespace Soergel

open TensorProduct MvPolynomial

section Weighted

variable (k : Type) [CommRing k] {σ : Type} [Finite σ] {w : σ → ℤ}

/-- In finitely many variables of positive degrees the polynomials of one degree form a finitely
generated module. -/
theorem fg_weightedHomogeneousSubmodule (hw : ∀ s, 0 < w s) (a : ℤ) :
    (weightedHomogeneousSubmodule k w a).FG := by
  classical
  rw [weightedHomogeneousSubmodule_eq_finsupp_supported, ← Module.Finite.iff_fg]
  have : Finite {e : σ →₀ ℕ | Finsupp.weight w e = a} := by
    refine Set.Finite.subset (Finsupp.finite_of_degree_le (σ := σ) a.toNat) fun e he => ?_
    have hle : (e.degree : ℤ) ≤ Finsupp.weight w e := by
      rw [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum, Nat.cast_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [nsmul_eq_mul]
      exact le_mul_of_one_le_right (by positivity) (hw i)
    have he' : Finsupp.weight w e = a := he
    change e.degree ≤ a.toNat
    omega
  exact Module.Finite.equiv (AddMonoidAlgebra.supportedEquivFinsupp (R := k) (S := k) _).symm

omit [Finite σ] in
/-- With positive degrees there is nothing of negative degree. -/
theorem weightedHomogeneousSubmodule_eq_bot (hw : ∀ s, 0 < w s) {a : ℤ} (ha : a < 0) :
    weightedHomogeneousSubmodule k w a = ⊥ := by
  refine eq_bot_iff.mpr fun p hp => ?_
  refine (Submodule.mem_bot k).mpr (MvPolynomial.ext _ _ fun e => ?_)
  rw [coeff_zero]
  by_contra he
  have h := (mem_weightedHomogeneousSubmodule k _ _ _).mp hp he
  rw [Finsupp.weight_apply] at h
  have h0 : (0 : ℤ) ≤ e.sum fun i c => c • w i :=
    Finset.sum_nonneg fun i _ => nsmul_nonneg (hw i).le _
  omega

end Weighted

namespace GradedBimoduleComplex

variable {k : Type} [CommRing k] {ι κ μ : Type} {wl : ι → ℤ} {wm : κ → ℤ} {wr : μ → ℤ}

/-- All pieces are finitely generated, and the piece of bidegree `(a, b)` vanishes for `a < -c`
and for `b` outside `[-c, c]`. -/
structure PieceBound (M : GradedBimoduleComplex k wl wm) (c : ℤ) : Prop where
  fg : ∀ a b, (M.piece a b).FG
  eq_bot : ∀ a b, (a < -c ∨ b < -c ∨ c < b) → M.piece a b = ⊥

namespace PieceBound

/-- The bidegrees of a tensor product over the coefficients. -/
theorem fg_internalTensorPiece {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (P : ℤ × ℤ → Submodule k V) (Q : ℤ × ℤ → Submodule k W) {c d : ℤ}
    (hP : ∀ x, (P x).FG) (hP0 : ∀ a b, (a < -c ∨ b < -c ∨ c < b) → P (a, b) = ⊥)
    (hQ : ∀ x, (Q x).FG) (hQ0 : ∀ a b, (a < -d ∨ b < -d ∨ d < b) → Q (a, b) = ⊥) (a b : ℤ) :
    (Internal.tensorPiece P Q (a, b)).FG ∧
      ((a < -(c + d) ∨ b < -(c + d) ∨ c + d < b) → Internal.tensorPiece P Q (a, b) = ⊥) := by
  let F := Finset.Icc (-c) (a + d) ×ˢ Finset.Icc (-c) c
  let T : ℤ × ℤ → Submodule k (V ⊗[k] W) := fun x =>
    Submodule.map₂ (TensorProduct.mk k V W) (P x) (Q ((a, b) - x))
  have key : ∀ x m n, m ∈ P x → n ∈ Q ((a, b) - x) → x ∉ F → m ⊗ₜ[k] n = 0 := by
    rintro ⟨p, q⟩ m n hm hn hx
    simp only [F, Finset.mem_product, Finset.mem_Icc, not_and_or, not_le] at hx
    by_cases hp : p < -c ∨ q < -c ∨ c < q
    · rw [hP0 p q hp, Submodule.mem_bot] at hm
      rw [hm, TensorProduct.zero_tmul]
    · simp only [Prod.mk_sub_mk] at hn
      rw [hQ0 (a - p) (b - q) (by omega), Submodule.mem_bot] at hn
      rw [hn, TensorProduct.tmul_zero]
  have heq : Internal.tensorPiece P Q (a, b) = F.sup T := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Finset.sup_le fun x _ =>
      Submodule.map₂_le.2 fun m hm n hn => Submodule.subset_span ⟨x, m, n, hm, hn, rfl⟩)
    rintro t ⟨x, m, n, hm, hn, rfl⟩
    by_cases hx : x ∈ F
    · exact Finset.le_sup (f := T) hx
        (Submodule.apply_mem_map₂ (TensorProduct.mk k V W) hm hn)
    · rw [key x m n hm hn hx]
      exact zero_mem _
  refine ⟨heq ▸ Submodule.fg_finset_sup F T fun x _ => (hP x).map₂ _ (hQ _), fun hab => ?_⟩
  refine eq_bot_iff.mpr (Submodule.span_le.2 ?_)
  rintro t ⟨⟨p, q⟩, m, n, hm, hn, rfl⟩
  by_cases hp : p < -c ∨ q < -c ∨ c < q
  · rw [hP0 p q hp, Submodule.mem_bot] at hm
    simp [hm]
  · simp only [Prod.mk_sub_mk] at hn
    rw [hQ0 (a - p) (b - q) (by omega), Submodule.mem_bot] at hn
    simp [hn]

/-- The bounds hold for every larger constant. -/
theorem mono {M : GradedBimoduleComplex k wl wm} {c c' : ℤ} (h : M.PieceBound c) (hc : c ≤ c') :
    M.PieceBound c' :=
  ⟨h.fg, fun a b hab => h.eq_bot a b (by omega)⟩

/-- The ring itself, for positive degrees of finitely many variables. -/
theorem regular [Finite ι] (hw : ∀ i, 0 < wl i) : (regularGraded k wl).PieceBound 0 where
  fg a b := by
    change (if b = 0 then weightedHomogeneousSubmodule k wl a else ⊥).FG
    split_ifs
    · exact fg_weightedHomogeneousSubmodule k hw a
    · exact Submodule.fg_bot
  eq_bot a b hab := by
    change (if b = 0 then weightedHomogeneousSubmodule k wl a else ⊥) = ⊥
    split_ifs with hb
    · exact weightedHomogeneousSubmodule_eq_bot k hw (by omega)
    · rfl

/-- A tensor product over the middle ring. -/
theorem tensor {M : GradedBimoduleComplex k wl wm} {N : GradedBimoduleComplex k wm wr} {c d : ℤ}
    (hM : M.PieceBound c) (hN : N.PieceBound d) : (M.tensor N).PieceBound (c + d) where
  fg a b := ((fg_internalTensorPiece _ _ (fun x => hM.fg x.1 x.2) hM.eq_bot
    (fun x => hN.fg x.1 x.2) hN.eq_bot a b).1).map _
  eq_bot a b hab := by
    change Submodule.map _ _ = ⊥
    rw [(fg_internalTensorPiece _ _ (fun x => hM.fg x.1 x.2) hM.eq_bot
      (fun x => hN.fg x.1 x.2) hN.eq_bot a b).2 hab, Submodule.map_bot]

/-- Adjoining finitely many variables of positive degrees. -/
theorem extendScalars {σ : Type} [Finite σ] {M : GradedBimoduleComplex k wl wm} {c : ℤ}
    (hM : M.PieceBound c) {ws : σ → ℤ} (hw : ∀ s, 0 < ws s) :
    (M.extendScalars ws).PieceBound c := by
  have hR := regular (k := k) hw
  have h := fg_internalTensorPiece _ _ (fun x => hM.fg x.1 x.2) hM.eq_bot
    (fun x => hR.fg x.1 x.2) hR.eq_bot
  exact ⟨fun a b => (h a b).1, fun a b hab => (h a b).2 (by omega)⟩

/-- Renaming the variables keeps the pieces. -/
theorem comap {ι' κ' : Type} {wl' : ι' → ℤ} {wm' : κ' → ℤ} {M : GradedBimoduleComplex k wl wm}
    {c : ℤ} (hM : M.PieceBound c) (f : ι' → ι) (g : κ' → κ) (hf : ∀ i, wl (f i) = wl' i)
    (hg : ∀ j, wm (g j) = wm' j) : (M.comap f g hf hg).PieceBound c :=
  ⟨hM.fg, hM.eq_bot⟩

end PieceBound

end GradedBimoduleComplex

namespace Singular

variable (k : Type) [CommRing k] (a b : ℕ)

theorem squareWeight_pos (i : ℕ) (g : SquareGen a b i) : 0 < squareWeight a b i g := by
  rcases g with r | r | r | r | r <;>
    · have := r.isLt
      simp only [squareWeight]
      omega

/-- A piece of a finite product of the square bimodules. -/
theorem fg_crossingPiece (σ c : Fin (min a b + 1) → ℤ) (p h : ℤ) :
    (crossingPiece k a b σ c p h).FG := by
  refine Submodule.fg_pi fun i => ?_
  split_ifs
  · exact (fg_weightedHomogeneousSubmodule k (squareWeight_pos a b i) _).map _
  · exact Submodule.fg_bot

/-- The pieces of a crossing vanish outside finitely many homological degrees and in low internal
degrees. -/
theorem crossingPiece_eq_bot (σ c : Fin (min a b + 1) → ℤ) {C : ℤ}
    (hσ : ∀ i, -C ≤ σ i ∧ σ i ≤ C) (hc : ∀ i, c i ≤ C) {p h : ℤ}
    (hph : p < -C ∨ h < -C ∨ C < h) : crossingPiece k a b σ c p h = ⊥ := by
  refine eq_bot_iff.mpr fun m hm => (Submodule.mem_bot k).mpr (funext fun i => ?_)
  obtain ⟨h1, h2⟩ := Internal.mem_placedPiece.mp hm i
  by_cases hi : h = σ i
  · obtain ⟨f, hf, he⟩ := h1 hi
    rw [SetLike.mem_coe, weightedHomogeneousSubmodule_eq_bot k (squareWeight_pos a b i)
      (a := p + c i) (by have := hσ i; have := hc i; omega), Submodule.mem_bot] at hf
    rw [← he, hf, map_zero]
    rfl
  · exact h2 hi

/-- The two complexes of a crossing. -/
theorem pieceBound_crossing :
    (positiveCrossing k a b).PieceBound ((a * b : ℕ) + a) ∧
      (negativeCrossing k a b).PieceBound ((a * b : ℕ) + a) := by
  refine ⟨⟨fun _ _ => fg_crossingPiece k a b _ _ _ _, fun p h hph =>
    crossingPiece_eq_bot k a b _ _ ?_ ?_ hph⟩, ⟨fun _ _ => fg_crossingPiece k a b _ _ _ _,
    fun p h hph => crossingPiece_eq_bot k a b _ _ ?_ ?_ hph⟩⟩ <;> intro i <;>
    [skip; skip; skip; skip]
  all_goals
    have hi : ((i : ℕ) : ℤ) ≤ a := by have := i.isLt; omega
    have h0 : (0 : ℤ) ≤ (a * b : ℕ) := Nat.cast_nonneg _
    have hab : ((a * b : ℕ) : ℤ) = a * b := Nat.cast_mul a b
    have hsq : (0 : ℤ) ≤ ((i : ℕ) : ℤ) * ((i : ℕ) : ℤ) := mul_self_nonneg _
    first
      | constructor <;> linarith [Int.natCast_nonneg (i : ℕ)]
      | linarith [Int.natCast_nonneg (i : ℕ)]

variable {n : ℕ}

theorem colourWeight_pos (μ : Fin n → ℕ) (x : ColourVar μ) : 0 < colourWeight μ x := by
  have := x.2.isLt
  simp only [colourWeight]
  omega

/-- The complex of one letter. -/
theorem pieceBound_letterComplex (μ : Fin n → ℕ) (j : Fin (n - 1)) (e : Bool) :
    (letterComplex μ j k e).PieceBound
      ((μ (lo n j) * μ (hi n j) : ℕ) + μ (lo n j)) := by
  have key : ∀ M : GradedBimoduleComplex k (pairWeight (μ (lo n j)) (μ (hi n j)))
      (pairWeight (μ (hi n j)) (μ (lo n j))), ∀ c, M.PieceBound c →
      ((M.extendScalars fun y : OtherVar μ j => colourWeight μ y.1).comap (leftStrandVar μ j)
        (rightStrandVar μ j) (weight_leftStrandVar μ j) (weight_rightStrandVar μ j)).PieceBound c :=
    fun M c hM => GradedBimoduleComplex.PieceBound.comap
      (M := M.extendScalars fun y : OtherVar μ j => colourWeight μ y.1)
      (GradedBimoduleComplex.PieceBound.extendScalars (ws := fun y : OtherVar μ j =>
        colourWeight μ y.1) hM fun y => colourWeight_pos μ y.1)
      (leftStrandVar μ j) (rightStrandVar μ j) (weight_leftStrandVar μ j)
      (weight_rightStrandVar μ j)
  unfold letterComplex
  apply key
  cases e
  · rw [if_neg Bool.false_ne_true]
    exact (pieceBound_crossing k _ _).2
  · rw [if_pos rfl]
    exact (pieceBound_crossing k _ _).1

/-- The complex of every coloured braid word has finitely generated pieces in bidegrees bounded
as in `GradedBimoduleComplex.PieceBound`. -/
theorem exists_pieceBound_braidComplex (μ : Fin n → ℕ) (w : List (Fin (n - 1) × Bool)) :
    ∃ c, (braidComplex k μ w).PieceBound c := by
  induction w generalizing μ with
  | nil => exact ⟨0, GradedBimoduleComplex.PieceBound.regular (colourWeight_pos μ)⟩
  | cons l w ih =>
    obtain ⟨j, e⟩ := l
    obtain ⟨c, hc⟩ := ih (μ ∘ Braid.BraidGroup.adjSwap n j)
    exact ⟨_, (pieceBound_letterComplex k μ j e).tensor hc⟩

end Singular

end Soergel
