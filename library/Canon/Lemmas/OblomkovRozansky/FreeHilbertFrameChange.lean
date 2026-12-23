import Canon.Lemmas.OblomkovRozansky.FreeHilbertCover
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Word minor covers in two frames

On the space of two frames, the triples read in the first and in the second frame differ by the
change of frame modulo the null-homotopic functions, modulo which both families are also upper
triangular.  So modulo them the two covers by word minors have the same union: every minor
product of one frame lies in the radical of the null-homotopic functions and the chart minor
products of the other (`cornerMinors_mem_radical`).  This is the hypothesis of the independence of
the cover that conjugation invariance of the homology uses.
-/

open Matrix

namespace OblomkovRozansky

variable {R : Type*} [CommRing R] {ι : Type*} {n : ℕ}

/-- Every minor product in a second frame lies in the radical of an ideal modulo which the frames
agree and are upper triangular, and the chart minor products of the first frame. -/
theorem cornerMinors_mem_radical {I : Ideal R}
    {Z Z' : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) R} {v v' : Fin (n + 1) → R}
    (g : GL (Fin (n + 1)) R)
    (hZ : ∀ a i j, j < i → Z a i j ∈ I)
    (hconj : ∀ a i j, conj g Z a i j - Z' a i j ∈ I)
    (hvec : ∀ i, ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) R) *ᵥ v) i - v' i ∈ I)
    (w' : Fin (n + 1) → List ι) :
    cornerMinors (wordMatrix Z' v' w') ∈
      (I ⊔ Ideal.span ((fun w => cornerMinors (wordMatrix Z v w)) '' chartWords ι n)).radical := by
  rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
  rintro p ⟨hle, hp⟩
  rw [sup_le_iff, Ideal.span_le] at hle
  by_contra hne
  let := hp
  let f : R →+* FractionRing (R ⧸ p) := (algebraMap _ _).comp (Ideal.Quotient.mk p)
  have hf : ∀ {x}, f x = 0 ↔ x ∈ p := fun {x} => by
    rw [RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective (R ⧸ p) _),
      Ideal.Quotient.eq_zero_iff_mem]
  let g' : GL (Fin (n + 1)) (FractionRing (R ⧸ p)) := Matrix.GeneralLinearGroup.map f g
  have hconj' : conj g' (fun a => (Z a).map f) = fun a => (Z' a).map f := by
    funext a
    ext i j
    have e : conj g' (fun a => (Z a).map f) a i j = f (conj g Z a i j) := by
      have hg : (g' : Matrix (Fin (n + 1)) (Fin (n + 1)) (FractionRing (R ⧸ p))) =
          (g : Matrix (Fin (n + 1)) (Fin (n + 1)) R).map f := rfl
      have hgi : ((g'⁻¹ : GL (Fin (n + 1)) (FractionRing (R ⧸ p))) : Matrix _ _ _) =
          ((g⁻¹ : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R).map f := rfl
      rw [conj, hg, hgi, ← Matrix.map_mul, ← Matrix.map_mul]
      rfl
    rw [e, Matrix.map_apply, ← sub_eq_zero, ← map_sub, hf]
    exact hle.1 (hconj a i j)
  have hvec' : (g' : Matrix (Fin (n + 1)) (Fin (n + 1)) (FractionRing (R ⧸ p))) *ᵥ (f ∘ v) =
      f ∘ v' := by
    funext i
    rw [show (g' : Matrix (Fin (n + 1)) (Fin (n + 1)) (FractionRing (R ⧸ p))) =
      (g : Matrix (Fin (n + 1)) (Fin (n + 1)) R).map f from rfl, ← RingHom.map_mulVec,
      Function.comp_apply, ← sub_eq_zero, ← map_sub, hf]
    exact hle.1 (hvec i)
  have hcyc' : IsCyclic (fun a => (Z' a).map f) (f ∘ v') := by
    refine isCyclic_of_isUnit_cornerMinors (w := w') (Ne.isUnit ?_)
    rw [cornerMinors_wordMatrix_map, Ne, hf]
    exact hne
  have hcyc : IsCyclic (fun a => (Z a).map f) (f ∘ v) := by
    have h := hcyc'.conj g'⁻¹
    rw [← hconj', ← hvec', conj_conj, mulVec_mulVec] at h
    have e1 : ∀ Y : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) (FractionRing (R ⧸ p)),
        conj 1 Y = Y := fun Y => funext fun a => by simp [conj]
    rw [inv_mul_cancel, e1, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec] at h
    exact h
  obtain ⟨w, hw, hw0⟩ := hcyc.exists_mem_chartWords
    fun a i j hij => hf.mpr (hle.1 (hZ a i j hij))
  refine hw0 ?_
  rw [cornerMinors_wordMatrix_map, hf]
  exact hle.2 ⟨w, hw, rfl⟩

end OblomkovRozansky
