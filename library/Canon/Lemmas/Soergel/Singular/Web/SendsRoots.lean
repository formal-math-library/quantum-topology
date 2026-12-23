import Canon.Lemmas.FurtherTheory.SingularSoergel.SquareRing
import Canon.Lemmas.Soergel.BlockBimodule.SplitFrom
import Mathlib.Algebra.Polynomial.Lifts

/-!
# The images of roots under homomorphisms of partially symmetric polynomials

A set of variables that is a union of blocks has a monic polynomial with these roots, whose
coefficients are symmetric in every block. So a homomorphism out of the partially symmetric
polynomials sends it to a monic polynomial. The homomorphisms are the choices of these polynomials
for the blocks, and disjoint unions of blocks become products.

## Main definitions

* `Soergel.Singular.SendsRoots φ S F`: the polynomial with the roots `S` is sent to `F`.

## Main results

* `Soergel.Singular.exists_algHom_of_blocks`, `Soergel.Singular.algHom_ext_of_blocks`: the
  homomorphisms out of the partially symmetric polynomials.
-/

open Polynomial

noncomputable section

namespace Soergel.Singular

variable (k : Type) [CommRing k] {N : ℕ}

/-- The monic polynomial whose roots are the given variables. -/
def rootPoly (S : Finset (Fin N)) : (MvPolynomial (Fin N) k)[X] :=
  ∏ x ∈ S, (X - C (MvPolynomial.X x))

/-- It is monic, and its degree is the number of the variables. -/
theorem hasTop_rootPoly (S : Finset (Fin N)) : HasTop S.card (rootPoly k S) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨natDegree_one.le, coeff_one_zero⟩
  | insert x S hx ih =>
    rw [rootPoly, Finset.prod_insert hx, Finset.card_insert_of_notMem hx, add_comm]
    exact (hasTop_X_sub_C _).mul ih

variable {k} {ι κ B B' : Type*} {c : Fin N → ι} {c₀ : Fin N → κ} [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] {φ ψ : blockInvariants k c →ₐ[k] B} {S S' : Finset (Fin N)}
  {F F' : B[X]}

/-- The coefficients are symmetric in every block, if the set is a union of blocks. -/
theorem coeff_rootPoly_mem (hS : ∀ x y, c x = c y → x ∈ S → y ∈ S) (r : ℕ) :
    (rootPoly k S).coeff r ∈ blockInvariants k c := by
  classical
  intro x y hxy
  let σ := Equiv.swap x y
  have hσ (z) : z ∈ S ↔ σ z ∈ S := by
    obtain rfl | hx := eq_or_ne z x
    · rw [Equiv.swap_apply_left]
      exact ⟨hS _ _ hxy, hS _ _ hxy.symm⟩
    · obtain rfl | hy := eq_or_ne z y
      · rw [Equiv.swap_apply_right]
        exact ⟨hS _ _ hxy.symm, hS _ _ hxy⟩
      · rw [Equiv.swap_apply_of_ne_of_ne hx hy]
  have h : (rootPoly k S).map (MvPolynomial.rename σ : _ →ₐ[k] _).toRingHom = rootPoly k S := by
    rw [rootPoly, Polynomial.map_prod]
    exact Finset.prod_equiv σ hσ fun z _ ↦ by simp
  refine .trans ?_ congr(($h).coeff r)
  rw [coeff_map]
  congr!

variable (φ S F) in
/-- A homomorphism sends the monic polynomial with the given roots to another polynomial. -/
def SendsRoots : Prop :=
  ∃ P : (blockInvariants k c)[X], P.map (blockInvariants k c).val.toRingHom = rootPoly k S ∧
    P.map φ.toRingHom = F

variable (φ) in
theorem exists_sendsRoots (hS : ∀ x y, c x = c y → x ∈ S → y ∈ S) : ∃ F, SendsRoots φ S F := by
  obtain ⟨P, hP⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts
    (f := (blockInvariants k c).val.toRingHom) (rootPoly k S)).2
      fun r ↦ ⟨⟨_, coeff_rootPoly_mem hS r⟩, rfl⟩)
  exact ⟨_, P, hP, rfl⟩

namespace SendsRoots

variable (h : SendsRoots φ S F)

include h

theorem apply_coeff {r : ℕ} (hr : (rootPoly k S).coeff r ∈ blockInvariants k c) :
    φ ⟨_, hr⟩ = F.coeff r := by
  obtain ⟨P, hP, rfl⟩ := h
  rw [coeff_map]
  exact congrArg φ (Subtype.ext (congr(($hP).coeff r).symm.trans (coeff_map _ _)))

theorem unique (h' : SendsRoots φ S F') : F = F' := by
  obtain ⟨P, hP, rfl⟩ := h
  obtain ⟨P', hP', rfl⟩ := h'
  rw [map_injective (blockInvariants k c).val.toRingHom Subtype.val_injective (hP.trans hP'.symm)]

theorem hasTop : HasTop S.card F := by
  obtain ⟨P, hP, rfl⟩ := h
  have hinj : Function.Injective (blockInvariants k c).val.toRingHom := Subtype.val_injective
  refine HasTop.map _ ⟨?_, hinj ?_⟩
  · rw [← natDegree_map_eq_of_injective hinj, hP]
    exact (hasTop_rootPoly k S).1
  · rw [← coeff_map, hP, (hasTop_rootPoly k S).2, map_one]

theorem mul (h' : SendsRoots φ S' F') (hS : Disjoint S S') [DecidableEq (Fin N)] :
    SendsRoots φ (S ∪ S') (F * F') := by
  obtain ⟨P, hP, rfl⟩ := h
  obtain ⟨P', hP', rfl⟩ := h'
  refine ⟨P * P', ?_, Polynomial.map_mul _⟩
  rw [Polynomial.map_mul, hP, hP', rootPoly, rootPoly, rootPoly, ← Finset.prod_union hS]

theorem comp (g : B →ₐ[k] B') : SendsRoots (g.comp φ) S (F.map g.toRingHom) := by
  obtain ⟨P, hP, rfl⟩ := h
  exact ⟨P, hP, (Polynomial.map_map ..).symm⟩

omit h in
theorem empty : SendsRoots φ ∅ 1 :=
  ⟨1, Polynomial.map_one _, Polynomial.map_one _⟩

omit h in
theorem of_inclusion (hc : ∀ x y, c x = c y → c₀ x = c₀ y)
    (h : SendsRoots (φ.comp (Subalgebra.inclusion (blockInvariants_mono hc))) S F) :
    SendsRoots φ S F := by
  obtain ⟨P, hP, rfl⟩ := h
  exact ⟨P.map (Subalgebra.inclusion (blockInvariants_mono hc)).toRingHom,
    (Polynomial.map_map ..).trans hP, Polynomial.map_map ..⟩

theorem inclusion (hc : ∀ x y, c x = c y → c₀ x = c₀ y)
    (hS : ∀ x y, c₀ x = c₀ y → x ∈ S → y ∈ S) :
    SendsRoots (φ.comp (Subalgebra.inclusion (blockInvariants_mono hc))) S F := by
  obtain ⟨F', h'⟩ := exists_sendsRoots
    (φ.comp (Subalgebra.inclusion (blockInvariants_mono hc))) hS
  exact (h.unique (.of_inclusion hc h')) ▸ h'

end SendsRoots

section Universal

variable [IsDomain k] [Finite ι]

open FurtherTheory.SingularSoergel

/-- Homomorphisms agree, if they send the polynomials of the blocks to the same polynomials. -/
theorem algHom_ext_of_blocks (h : ∀ S : Finset (Fin N), ∀ s, (∀ x, x ∈ S ↔ c x = s) →
    ∃ F, SendsRoots φ S F ∧ SendsRoots ψ S F) : φ = ψ := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let c' (x) := e (c x)
  have hc (x y) (h : c x = c y) : c' x = c' y := congrArg e h
  have hc' (x y) (h : c' x = c' y) : c x = c y := e.injective h
  let μ (s : Fin m) := (Finset.univ.filter fun x ↦ c' x = s).card
  let u : blockInvariants k c' →ₐ[k] blockInvariants k c :=
    Subalgebra.inclusion (blockInvariants_mono hc)
  have key : φ.comp u = ψ.comp u := by
    refine (existsUnique_hom (k := k) c' (μ := μ) (fun _ ↦ rfl)
      (fun s ↦ (symmetricPoly k c' μ s).map (ψ.comp u).toRingHom)
      fun s ↦ (hasTop_symmetricPoly c' s).map _).unique (fun s ↦ ?_) fun s ↦ rfl
    have h₁ (θ : blockInvariants k c →ₐ[k] B) : SendsRoots θ (Finset.univ.filter fun x ↦ c' x = s)
        ((symmetricPoly k c' μ s).map (θ.comp u).toRingHom) :=
      .of_inclusion hc ⟨_, map_val_symmetricPoly c' (fun _ ↦ rfl) s, rfl⟩
    obtain ⟨F, hφ, hψ⟩ := h (Finset.univ.filter fun x ↦ c' x = s) (e.symm s) fun x ↦ by
      simp [c', e.eq_symm_apply]
    rw [(h₁ φ).unique hφ, (h₁ ψ).unique hψ]
  exact AlgHom.ext fun p ↦ DFunLike.congr_fun key ⟨p.1, blockInvariants_mono hc' p.2⟩

/-- The blocks may be given by other colours. -/
theorem algHom_ext_of_slots [DecidableEq κ] (hc : ∀ x y, c x = c y ↔ c₀ x = c₀ y)
    (h : ∀ t, ∃ F, SendsRoots φ (Finset.univ.filter fun x ↦ c₀ x = t) F ∧
      SendsRoots ψ (Finset.univ.filter fun x ↦ c₀ x = t) F) : φ = ψ := by
  refine algHom_ext_of_blocks fun S s hS ↦ ?_
  obtain rfl | ⟨x, hx⟩ := S.eq_empty_or_nonempty
  · exact ⟨1, .empty, .empty⟩
  · convert h (c₀ x) using 6
    all_goals
      ext y
      rw [hS, ← (hS x).1 hx, hc, Finset.mem_filter_univ]

variable (k c) in
/-- Monic polynomials of the degrees of the blocks give a homomorphism. -/
theorem exists_algHom_of_blocks [DecidableEq ι] (F : ι → B[X])
    (hF : ∀ s, HasTop (Finset.univ.filter fun x ↦ c x = s).card (F s)) :
    ∃ φ : blockInvariants k c →ₐ[k] B, ∀ s, SendsRoots φ (Finset.univ.filter fun x ↦ c x = s)
      (F s) := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let c' (x) := e (c x)
  have hc (x y) (h : c x = c y) : c' x = c' y := congrArg e h
  have hc' (x y) (h : c' x = c' y) : c x = c y := e.injective h
  have h (s) : (Finset.univ.filter fun x ↦ c' x = s) =
      Finset.univ.filter fun x ↦ c x = e.symm s := by
    ext x
    simp [c', e.eq_symm_apply]
  let μ (s : Fin m) := (Finset.univ.filter fun x ↦ c' x = s).card
  have hμ (s) : μ s = _ := congrArg Finset.card (h s)
  obtain ⟨φ, hφ, -⟩ := existsUnique_hom (k := k) c' (μ := μ) (fun _ ↦ rfl) (fun s ↦ F (e.symm s))
    fun s ↦ hμ s ▸ hF (e.symm s)
  refine ⟨φ.comp (Subalgebra.inclusion (blockInvariants_mono hc')), fun s ↦ ?_⟩
  refine SendsRoots.inclusion ⟨symmetricPoly k c' μ (e s), ?_, ?_⟩ hc' fun x y hxy hx ↦ ?_
  · rw [map_val_symmetricPoly c' (fun _ ↦ rfl), blockPoly, h, e.symm_apply_apply]
    rfl
  · rw [hφ, e.symm_apply_apply]
  · simpa [← hxy] using hx

end Universal

end Soergel.Singular
