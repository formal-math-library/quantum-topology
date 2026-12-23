/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.ParabolicCubic
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Nullstellensatz

/-!
# Paths of crossings and their complex points

A path of crossings over an algebra lives over a finitely generated subalgebra, and paths in the
factors of a product give one in the product. With the Nullstellensatz, a polynomial vanishing at
the complex paths along a word has one power vanishing at all paths along it over all algebras.
So a polynomial vanishing at the complex paths along one side of the cubic relation vanishes at
those along the other side.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `OblomkovRozansky.exists_pow_vanishing`: the uniform power.
* `OblomkovRozansky.aeval_eq_zero_cubic_complex`: the cubic relation on complex points.
-/

namespace OblomkovRozansky

open Matrix MvPolynomial

universe u

variable {n : ℕ} {A B : Type u} [CommRing A] [CommRing B] {i : ℕ} {w : List ℕ}
  {X g g' c c' : Matrix (Fin n) (Fin n) A}

omit [CommRing A] [CommRing B] in
theorem map_block {m : ℕ} (h : i + m ≤ n) (f : A → B) (M : Matrix (Fin n) (Fin n) A) :
    block h (M.map f) = (block h M).map f :=
  rfl

theorem map_crossingEq (f : A →+* B) (Y p : Matrix (Fin 2) (Fin 2) A) :
    crossingEq (Y.map f) (p.map f) = f (crossingEq Y p) := by
  simp [crossingEq]

/-- A crossing is carried along maps of rings. -/
theorem IsCrossing.map (h : IsCrossing i X g g') (f : A →+* B) :
    IsCrossing i (X.map f) (g.map f) (g'.map f) where
  le := h.le
  upper k l hkl := by simp [h.upper hkl]
  mul_left := by rw [← Matrix.map_mul, h.mul_left, Matrix.map_one _ (map_zero _) (map_one _)]
  mul_right := by rw [← Matrix.map_mul, h.mul_right, Matrix.map_one _ (map_zero _) (map_one _)]
  parabolic k l hkl := by simp [h.parabolic hkl]
  eqn := by rw [map_block, map_block, map_crossingEq, h.eqn, map_zero]

/-- A crossing over a ring holds over a subring that has its entries. -/
theorem IsCrossing.of_map {f : A →+* B} (hf : Function.Injective f)
    (h : IsCrossing i (X.map f) (g.map f) (g'.map f)) : IsCrossing i X g g' where
  le := h.le
  upper k l hkl := hf (by simpa using h.upper hkl)
  mul_left := Matrix.map_injective hf (by
    show (g * g').map f = (1 : Matrix (Fin n) (Fin n) A).map f
    rw [Matrix.map_mul, h.mul_left, Matrix.map_one _ (map_zero _) (map_one _)])
  mul_right := Matrix.map_injective hf (by
    show (g' * g).map f = (1 : Matrix (Fin n) (Fin n) A).map f
    rw [Matrix.map_mul, h.mul_right, Matrix.map_one _ (map_zero _) (map_one _)])
  parabolic k l hkl := hf (by simpa using h.parabolic hkl)
  eqn := hf (by rw [map_zero, ← map_crossingEq, ← map_block, ← map_block, h.eqn])

/-- A path is carried along maps of rings. -/
theorem IsPath.map (h : IsPath w X c c') (f : A →+* B) :
    IsPath w (X.map f) (c.map f) (c'.map f) := by
  induction h with
  | @nil X hX =>
    rw [Matrix.map_one _ (map_zero _) (map_one _)]
    exact .nil fun k l hkl => by simp [hX hkl]
  | @cons i w X g g' c c' hg _ ih =>
    rw [Matrix.map_mul, Matrix.map_mul]
    exact .cons (hg.map f) (by rwa [← Matrix.map_mul, ← Matrix.map_mul])

/-- A path lives over every subring that contains finitely many elements. -/
theorem IsPath.exists_finset (h : IsPath w X c c') :
    ∃ F : Finset A, ∀ {R : Type u} [CommRing R] (ι : R →+* A), Function.Injective ι →
      (∀ a ∈ F, ∃ r, ι r = a) →
      ∃ X₀ c₀ c₀' : Matrix (Fin n) (Fin n) R,
        IsPath w X₀ c₀ c₀' ∧ X₀.map ι = X ∧ c₀.map ι = c ∧ c₀'.map ι = c' := by
  classical
  induction h with
  | @nil X hX =>
    refine ⟨Finset.univ.image fun p : Fin n × Fin n => X p.1 p.2, fun ι hι hF => ?_⟩
    choose x hx using fun k l => hF (X k l) (Finset.mem_image.2 ⟨(k, l), Finset.mem_univ _, rfl⟩)
    refine ⟨Matrix.of x, 1, 1, .nil fun k l hkl => hι ?_, ?_, ?_, ?_⟩
    · rw [map_zero, Matrix.of_apply, hx, hX hkl]
    · ext k l; exact hx k l
    all_goals exact Matrix.map_one _ (map_zero _) (map_one _)
  | @cons i w X g g' c c' hg _ ih =>
    obtain ⟨F, hF⟩ := ih
    refine ⟨F ∪ Finset.univ.image (fun p : Fin n × Fin n => X p.1 p.2) ∪
      Finset.univ.image (fun p : Fin n × Fin n => g p.1 p.2) ∪
      Finset.univ.image (fun p : Fin n × Fin n => g' p.1 p.2), fun ι hι hR => ?_⟩
    choose x hx using fun k l => hR (X k l) (by simpa using .inr (.inl ⟨k, l, rfl⟩))
    choose p hp using fun k l => hR (g k l)
      (by simpa using .inr (.inr (.inl ⟨k, l, rfl⟩)))
    choose p' hp' using fun k l => hR (g' k l)
      (by simpa using .inr (.inr (.inr ⟨k, l, rfl⟩)))
    obtain ⟨Y, d, d', hd, hY, rfl, rfl⟩ := hF ι hι fun a ha => hR a (by simp [ha])
    have ex : (Matrix.of x).map ι = X := by ext k l; exact hx k l
    have ep : (Matrix.of p).map ι = g := by ext k l; exact hp k l
    have ep' : (Matrix.of p').map ι = g' := by ext k l; exact hp' k l
    subst ex ep ep'
    rw [← Matrix.map_mul, ← Matrix.map_mul] at hY
    obtain rfl := Matrix.map_injective hι hY
    exact ⟨_, _, _, .cons (hg.of_map hι) hd, rfl, Matrix.map_mul, Matrix.map_mul⟩

theorem IsPath.nil_iff : IsPath [] X c c' ↔ X.IsUpperTriangular ∧ c = 1 ∧ c' = 1 :=
  ⟨fun h => by cases h with | nil hX => exact ⟨hX, rfl, rfl⟩, fun ⟨hX, hc, hc'⟩ =>
    hc ▸ hc' ▸ .nil hX⟩

theorem IsPath.cons_iff : IsPath (i :: w) X c c' ↔ ∃ g g' d d',
    IsCrossing i X g g' ∧ IsPath w (g' * X * g) d d' ∧ c = g * d ∧ c' = d' * g' :=
  ⟨fun h => by cases h with | cons hg hd => exact ⟨_, _, _, _, hg, hd, rfl, rfl⟩,
    fun ⟨_, _, _, _, hg, hd, hc, hc'⟩ => hc ▸ hc' ▸ .cons hg hd⟩

/-- Paths in the factors give a path in the product. -/
theorem IsPath.of_forall_map {ι : Type} [Nonempty ι] {F : ι → Type u} [∀ m, CommRing (F m)]
    {X c c' : Matrix (Fin n) (Fin n) (∀ m, F m)}
    (h : ∀ m, IsPath w (X.map (Pi.evalRingHom F m)) (c.map (Pi.evalRingHom F m))
      (c'.map (Pi.evalRingHom F m))) : IsPath w X c c' := by
  have ext : ∀ {M M' : Matrix (Fin n) (Fin n) (∀ m, F m)},
      (∀ m, M.map (Pi.evalRingHom F m) = M'.map (Pi.evalRingHom F m)) → M = M' :=
    fun hM => Matrix.ext fun k l => funext fun m => congrFun (congrFun (hM m) k) l
  have one : ∀ m, (1 : Matrix (Fin n) (Fin n) (∀ m, F m)).map (Pi.evalRingHom F m) = 1 :=
    fun m => Matrix.map_one _ (map_zero _) (map_one _)
  induction w generalizing X c c' with
  | nil =>
    refine IsPath.nil_iff.2 ⟨fun k l hkl => funext fun m => (IsPath.nil_iff.1 (h m)).1 hkl,
      ext fun m => ?_, ext fun m => ?_⟩
    · rw [(IsPath.nil_iff.1 (h m)).2.1, one]
    · rw [(IsPath.nil_iff.1 (h m)).2.2, one]
  | cons i w ih =>
    choose g g' d d' hg hd hc hc' using fun m => IsPath.cons_iff.1 (h m)
    refine IsPath.cons_iff.2 ⟨Matrix.of fun k l m => g m k l, Matrix.of fun k l m => g' m k l,
      Matrix.of fun k l m => d m k l, Matrix.of fun k l m => d' m k l, ?_, ih fun m => ?_,
      ext fun m => ?_, ext fun m => ?_⟩
    · obtain ⟨m₀⟩ := ‹Nonempty ι›
      refine ⟨(hg m₀).le, fun k l hkl => funext fun m => (hg m).upper hkl, ext fun m => ?_,
        ext fun m => ?_, fun k l hkl => funext fun m => (hg m).parabolic hkl,
        funext fun m => ?_⟩
      · rw [Matrix.map_mul, one]; exact (hg m).mul_left
      · rw [Matrix.map_mul, one]; exact (hg m).mul_right
      · exact (map_crossingEq (Pi.evalRingHom F m) _ _).symm.trans (hg m).eqn
    · rw [Matrix.map_mul, Matrix.map_mul]
      exact hd m
    · rw [Matrix.map_mul]; exact hc m
    · rw [Matrix.map_mul]; exact hc' m

/-- A polynomial vanishing at the complex paths along a word is nilpotent at every path. -/
theorem isNilpotent_aeval_of_complex {A : Type} [CommRing A] [Algebra ℂ A]
    {X c c' : Matrix (Fin n) (Fin n) A} (s : MvPolynomial (MatrixEntries n) ℂ)
    (hs : ∀ Y d d' : Matrix (Fin n) (Fin n) ℂ, IsPath w Y d d' →
      aeval (entriesAt Y d d') s = 0) (h : IsPath w X c c') :
    IsNilpotent (aeval (entriesAt X c c') s) := by
  obtain ⟨F, hF⟩ := h.exists_finset
  let φ : MvPolynomial F ℂ →ₐ[ℂ] A := aeval Subtype.val
  obtain ⟨X₀, c₀, c₀', h₀, eX, ec, ec'⟩ := hF (Ideal.kerLiftAlg φ).toRingHom
    (Ideal.kerLiftAlg_injective φ)
    fun a ha => ⟨Ideal.Quotient.mk _ (MvPolynomial.X ⟨a, ha⟩), aeval_X _ _⟩
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (aeval (entriesAt X₀ c₀ c₀') s)
  have he : φ p = aeval (entriesAt X c c') s := by
    show Ideal.kerLiftAlg φ (Ideal.Quotient.mk _ p) = _
    rw [hp, ← AlgHom.comp_apply, comp_aeval, comp_entriesAt, ← eX, ← ec, ← ec']
    rfl
  by_cases hrad : p ∈ (RingHom.ker φ).radical
  · obtain ⟨m, hm⟩ := hrad
    exact ⟨m, by rw [← he, ← map_pow]; exact hm⟩
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), mem_vanishingIdeal_iff] at hrad
  push Not at hrad
  obtain ⟨x, hx, hne⟩ := hrad
  refine absurd ?_ hne
  let ψ := Ideal.Quotient.liftₐ (RingHom.ker φ) (aeval x) fun q hq => hx q hq
  have := hs _ _ _ (h₀.map ψ.toRingHom)
  rw [show aeval x p = ψ (Ideal.Quotient.mk _ p) from rfl, hp, ← AlgHom.comp_apply, comp_aeval,
    comp_entriesAt]
  exact this

/-- A polynomial vanishing at the complex paths along a word has a power vanishing at all
paths. -/
theorem exists_pow_vanishing (w : List ℕ) (s : MvPolynomial (MatrixEntries n) ℂ)
    (hs : ∀ Y d d' : Matrix (Fin n) (Fin n) ℂ, IsPath w Y d d' →
      aeval (entriesAt Y d d') s = 0) :
    ∃ m, ∀ (A : Type) [CommRing A] [Algebra ℂ A] (X c c' : Matrix (Fin n) (Fin n) A),
      IsPath w X c c' → aeval (entriesAt X c c') (s ^ m) = 0 := by
  by_contra hall
  push Not at hall
  choose A iR iA X c c' hp hne using hall
  let Xp : Matrix (Fin n) (Fin n) (∀ m, A m) := Matrix.of fun k l m => X m k l
  let cp : Matrix (Fin n) (Fin n) (∀ m, A m) := Matrix.of fun k l m => c m k l
  let cp' : Matrix (Fin n) (Fin n) (∀ m, A m) := Matrix.of fun k l m => c' m k l
  obtain ⟨m, hm⟩ := isNilpotent_aeval_of_complex s hs
    (IsPath.of_forall_map (X := Xp) (c := cp) (c' := cp') hp)
  refine hne m ?_
  have := congrArg (Pi.evalAlgHom ℂ A m) hm
  rw [map_pow, map_zero, ← AlgHom.comp_apply, comp_aeval, comp_entriesAt] at this
  rw [map_pow]
  exact this

/-- A polynomial vanishing at the complex paths along one side of the cubic relation vanishes at
those along the other side. -/
theorem aeval_eq_zero_cubic_complex {i : ℕ} (h : i + 3 ≤ n) {w w' : List ℕ}
    (hw : w = [i, i + 1, i] ∧ w' = [i + 1, i, i + 1] ∨
      w = [i + 1, i, i + 1] ∧ w' = [i, i + 1, i])
    (s : MvPolynomial (MatrixEntries n) ℂ)
    (hs : ∀ Y d d' : Matrix (Fin n) (Fin n) ℂ, IsPath w Y d d' →
      aeval (entriesAt Y d d') s = 0)
    {X c c' : Matrix (Fin n) (Fin n) ℂ} (hp : IsPath w' X c c') :
    aeval (entriesAt X c c') s = 0 := by
  obtain ⟨m, hm⟩ := exists_pow_vanishing w s hs
  have := aeval_eq_zero_cubic h hw (s ^ m) hm hp
  rw [map_pow] at this
  exact pow_eq_zero_iff'.1 this |>.1

end OblomkovRozansky
