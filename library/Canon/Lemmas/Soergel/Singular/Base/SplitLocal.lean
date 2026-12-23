import Canon.Lemmas.Soergel.Singular.Base.Retraction
import Canon.Lemmas.Soergel.Singular.Split.Extend
import Canon.Lemmas.Soergel.Singular.Split.Local
import Canon.Lemmas.Soergel.Singular.Split.Retract

/-!
# The lower split of a strand in colour one and the rest

The retraction of `Soergel.Singular.Base.exists_retraction`, for a crossing whose first strand is
cut in colours one and `c`, read on the complexes of three blocks
`Soergel.Singular.Split.sourceLo` and `Soergel.Singular.Split.targetLo`.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Soergel.Singular.Split.isStrictRetract_lo`.
-/

open Polynomial

noncomputable section

namespace Soergel.Singular.Split

open GradedBimoduleComplex Base

variable {k : Type} [CommRing k]

theorem weight_rotate_start (c : ℕ) (x : (Fin 1 ⊕ Fin c) ⊕ Fin 1) :
    startWeight c (rotate x) = tripleWeight 1 c 1 x :=
  weight_rotate 1 c 1 x

/-- Renaming the left variables passes through a tensor product. -/
theorem comap_tensor_left {ι κ μ ι' : Type} {wl : ι → ℤ} {wm : κ → ℤ} {wr : μ → ℤ} {wl' : ι' → ℤ}
    (A : GradedBimoduleComplex k wl wm) (B : GradedBimoduleComplex k wm wr) (r : ι' → ι)
    (hr : ∀ i, wl (r i) = wl' i) :
    (A.comap r id hr fun _ => rfl).tensor B = (A.tensor B).comap r id hr fun _ => rfl :=
  rfl

section Abstract

/- The kernel compares the carriers of two restrictions of one complex slowly, so the retraction
is first read on the complex itself. -/

variable {ι μ ι' ν : Type} {wl : ι → ℤ} {wr : μ → ℤ} {wl' : ι' → ℤ} {wν : ν → ℤ}
  {C : GradedBimoduleComplex k wl wr} {X : GradedBimoduleComplex k wν wr}
  {p : ν → MvPolynomial ι k} {hp : IsHomogeneousFamily wl wν p}

/-- A retraction of a restriction, read on the complex itself. -/
theorem exists_maps_of_isStrictRetract (h : IsStrictRetract X (C.restrictLeft p hp)) :
    ∃ (f : C.carrier →ₗ[k] X.carrier) (g : X.carrier →ₗ[k] C.carrier),
      (∀ y m, f (C.leftAct (p y) m) = X.xl y (f m)) ∧
      (∀ y m, g (X.xl y m) = C.leftAct (p y) (g m)) ∧
      (∀ j m, f (C.xr j m) = X.xr j (f m)) ∧ (∀ j m, g (X.xr j m) = C.xr j (g m)) ∧
      (∀ a b m, m ∈ C.piece a b → f m ∈ X.piece a b) ∧
      (∀ a b m, m ∈ X.piece a b → g m ∈ C.piece a b) ∧
      (∀ m, f (C.d m) = X.d (f m)) ∧ (∀ m, g (X.d m) = C.d (g m)) ∧ ∀ m, f (g m) = m := by
  obtain ⟨f, g, hf, hg, hfd, hgd, hfg⟩ := h
  exact ⟨f, g, hf.xl, hg.xl, hf.xr, hg.xr,
    fun a b m hm => mem_piece_of_eq (hf.mem a b m hm) (add_zero a) (add_zero b) rfl,
    fun a b m hm => mem_piece_of_eq (hg.mem a b m hm) (add_zero a) (add_zero b) rfl,
    hfd, hgd, hfg⟩

/-- A retraction of a restricted complex in other names of the variables. -/
theorem isStrictRetract_comap_restrictLeft (h : IsStrictRetract X (C.restrictLeft p hp))
    (r : ι' → ι) (hr : ∀ i, wl (r i) = wl' i) (q : ν → MvPolynomial ι' k)
    (hq : IsHomogeneousFamily wl' wν q) (hpq : ∀ y, MvPolynomial.rename r (q y) = p y) :
    IsStrictRetract X ((C.comap r id hr fun _ => rfl).restrictLeft q hq) := by
  obtain ⟨f, g, hfl, hgl, hfr, hgr, hfm, hgm, hfd, hgd, hfg⟩ := exists_maps_of_isStrictRetract h
  have hxl : ∀ y (m : C.carrier), ((C.comap r id hr fun _ => rfl).restrictLeft q hq).xl y m =
      C.leftAct (p y) m := fun y m => by
    have h₁ := comap_leftAct C r id hr (fun _ => rfl) (q y) m
    rw [hpq] at h₁
    exact h₁
  exact ⟨f, g,
    ⟨fun y m => (congrArg f (hxl y m)).trans (hfl y m), hfr,
      fun a b m hm => mem_piece_of_eq (hfm a b m hm) (add_zero a).symm (add_zero b).symm rfl⟩,
    ⟨fun y m => (hgl y m).trans (hxl y (g m)).symm, hgr,
      fun a b m hm => mem_piece_of_eq (hgm a b m hm) (add_zero a).symm (add_zero b).symm rfl⟩,
    hfd, hgd, hfg⟩

end Abstract

/-- The retraction in other names of the variables. -/
theorem isStrictRetract_of_eq (e : Bool) (c n : ℕ) (h : n = c + 1) (hc : 1 ≤ c)
    (p : Fin 1 ⊕ Fin n → EndRing k c)
    (hp : IsHomogeneousFamily (endWeight c) (pairWeight 1 n) p)
    (q : Fin n ⊕ Fin 1 → MvPolynomial ((Fin 1 ⊕ Fin c) ⊕ Fin 1) k)
    (hq : IsHomogeneousFamily (tripleWeight 1 c 1) (pairWeight n 1) q)
    (hp' : ∀ y, p y = endVar k c (y.map id (Fin.cast h)))
    (hq' : ∀ y, MvPolynomial.rename rotate (q y) = startVar k c (y.map (Fin.cast h) id)) :
    IsStrictRetract
      ((Singular.signedCrossing k n 1 e).tensor
        ((regularGraded k (endWeight c)).restrictLeft p hp))
      ((((firstCrossing k c e).comap rotate id (weight_rotate_start c) fun _ => rfl).tensor
        (secondCrossing k c e)).restrictLeft q hq) := by
  subst h
  obtain rfl : p = endVar k c := funext fun y => (hp' y).trans (by rcases y with r | r <;> rfl)
  rw [comap_tensor_left]
  exact isStrictRetract_comap_restrictLeft (C := composite k c e) (X := merged k c e)
    (hp := startVar_family k c) (Base.exists_retraction k c e hc) rotate (weight_rotate_start c)
    q hq fun y => (hq' y).trans (by rcases y with r | r <;> rfl)

theorem genericPoly_one {τ : Type} (v : Fin 1 → τ) :
    genericPoly k v = X + C (MvPolynomial.X (v 0)) := by
  simp [genericPoly, monicOf_one]

theorem mergeSnd_one_eq (c : ℕ) (y : Fin 1 ⊕ Fin (1 + c)) :
    mergeSnd k 1 1 c y = endVar k c (y.map id (Fin.cast (Nat.add_comm 1 c))) := by
  rcases y with r | r
  · rfl
  · show (genericPoly k (fun s : Fin 1 => (.inl (.inr s) : EndVar c)) *
      genericPoly k fun s : Fin c => (.inr s : EndVar c)).coeff r = (mergedPoly k c).coeff r
    rw [genericPoly_one, mergedPoly, secondRoot, C_neg, sub_neg_eq_add]
    rfl

theorem rename_rotate_mergeFst (c : ℕ) (y : Fin (1 + c) ⊕ Fin 1) :
    MvPolynomial.rename rotate (mergeFst k 1 c 1 y) =
      startVar k c (y.map (Fin.cast (Nat.add_comm 1 c)) id) := by
  rcases y with r | r
  · show MvPolynomial.rename rotate
        ((genericPoly k (fun s : Fin 1 => (.inl (.inl s) : (Fin 1 ⊕ Fin c) ⊕ Fin 1)) *
          genericPoly k fun s : Fin c =>
            (.inl (.inr s) : (Fin 1 ⊕ Fin c) ⊕ Fin 1)).coeff r) =
      ((X + C (MvPolynomial.X (.inr 0) : MvPolynomial (StartVar c) k)) *
        monicOf fun j : Fin c =>
          (MvPolynomial.X (.inl (.inl j)) : MvPolynomial (StartVar c) k)).coeff r
    rw [← AlgHom.coe_toRingHom, ← coeff_map, Polynomial.map_mul, genericPoly_one,
      Polynomial.map_add, map_X, map_C, genericPoly, map_monicOf]
    simp only [RingHom.coe_coe, MvPolynomial.rename_X]
    rfl
  · exact MvPolynomial.rename_X _ _

/-- A crossing of colours `1 + y` and one, with its first strand cut, retracts onto the crossing
over the strands at the end. -/
theorem isStrictRetract_lo (e : Bool) (y : ℕ) (hy : 1 ≤ y) :
    IsStrictRetract (targetLo k e 1 y 1) (sourceLo k e 1 y 1) := by
  have h := isStrictRetract_of_eq (k := k) e y (1 + y) (Nat.add_comm 1 y) hy
    (mergeSnd k 1 1 y) (mergeSnd_family 1 1 y) (mergeFst k 1 y 1) (mergeFst_family 1 y 1)
    (mergeSnd_one_eq y) (rename_rotate_mergeFst y)
  unfold targetLo sourceLo crossingFst crossingSnd
  exact h

end Soergel.Singular.Split
