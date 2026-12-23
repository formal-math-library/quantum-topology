/-
The Alexander module of the group of the braid of the infection knot.
-/
import Canon.Lemmas.TopologicalFour.InfiniteRank.Model.Crossed
import Mathlib.GroupTheory.PresentedGroup

/-!
# The cyclic Alexander module with a repeated symmetric root

The closure of the three-strand word `σ₁³ σ₂⁻¹ σ₁⁻³ σ₂⁻¹` is the knot `8₂₀`.  The Alexander
module of its Artin presentation is cyclic on the class of `x₀ x₁⁻¹`, with annihilator generated
by `p²`, where `p = t + t⁻¹ - 1`.

## Main results

* `TopologicalFour.InfiniteRank.Model.wordValue_braidWord_iff`: the values after the word.
* `TopologicalFour.InfiniteRank.Model.exists_linearEquiv_braidModule`: the module.
-/

open LaurentPolynomial Multiplicative SemidirectProduct

noncomputable section

namespace TopologicalFour.InfiniteRank.Model

/-- The word of the infection knot. -/
def braidWord : List (Fin (3 - 1) × Bool) :=
  [(0, true), (0, true), (0, true), (1, false), (0, false), (0, false), (0, false), (1, false)]

/-- The group of the closure of the word. -/
abbrev BraidGroupOf : Type := PresentedGroup (Set.range (Braid.artinRelator braidWord))

/-- The polynomial `t + t⁻¹ - 1`. -/
def rootPoly : ℤ[T;T⁻¹] := T 1 + T (-1) - 1

variable {A : Type*} [AddCommGroup A] [Module ℤ[T;T⁻¹] A]

/-- A product of the variable and its inverse is one. -/
theorem T_one_mul_T_neg_one : (T 1 : ℤ[T;T⁻¹]) * T (-1) = 1 := by
  rw [← T_add]
  simp

/-- The values after the word, for values `u`, `0`, `w` at the generators: they are the values
themselves exactly when two combinations vanish. -/
theorem wordValue_braidWord_iff (u w : A) :
    wordValue braidWord ![u, 0, w] = ![u, 0, w] ↔
      w = -(rootPoly • u) ∧ rootPoly ^ 2 • u = 0 := by
  set t : ℤ[T;T⁻¹] := T 1 with ht
  set s : ℤ[T;T⁻¹] := T (-1) with hs
  have hts : t * s = 1 := T_one_mul_T_neg_one
  have e0 : wordValue braidWord ![u, 0, w] 0 - u =
      (2 * s - s ^ 2 - 3 + 2 * t - t ^ 2) • u + (2 - 2 * s + s ^ 2 - t) • w := by
    simp [braidWord, wordValue, letterValue, ← ht, ← hs]
    match_scalars <;> grind
  have e1 : wordValue braidWord ![u, 0, w] 1 =
      (2 * s - s ^ 2 - 2 + t) • u + (2 - 2 * s + s ^ 2) • w := by
    simp [braidWord, wordValue, letterValue, ← ht, ← hs]
    match_scalars <;> grind
  have e2 : wordValue braidWord ![u, 0, w] 2 - w =
      (s ^ 2 - s ^ 3 + s ^ 4) • u + (s ^ 3 - s - s ^ 4) • w := by
    simp [braidWord, wordValue, letterValue, ← hs]
    match_scalars <;> grind
  constructor
  · intro h
    rw [h] at e0 e1 e2
    simp at e0 e1
    have hw : w = -(rootPoly • u) := by
      have h01 := congrArg₂ (fun x y : A => s • (y - x)) e0 e1
      simp only [sub_self, smul_zero] at h01
      rw [eq_neg_iff_add_eq_zero, h01, rootPoly, ← ht, ← hs]
      match_scalars <;> grind
    refine ⟨hw, ?_⟩
    have h1 := congrArg (fun x : A => (-t) • x) e1
    simp only [smul_zero, hw] at h1
    rw [h1, rootPoly, ← ht, ← hs]
    match_scalars
    grind
  · rintro ⟨rfl, hu⟩
    have hu' : ∀ c : ℤ[T;T⁻¹], (c * rootPoly ^ 2) • u = 0 := fun c => by
      rw [mul_smul, hu, smul_zero]
    funext k
    fin_cases k
    · refine sub_eq_zero.1 (e0.trans ?_)
      refine (Eq.trans ?_ (hu' (-s)))
      rw [rootPoly, ← ht, ← hs]
      match_scalars
      grind
    · refine e1.trans ?_
      refine (Eq.trans ?_ (hu' (-s)))
      rw [rootPoly, ← ht, ← hs]
      match_scalars
      grind
    · refine sub_eq_zero.1 (e2.trans ?_)
      refine (Eq.trans ?_ (hu' (s ^ 2 + s ^ 3)))
      rw [rootPoly, ← ht, ← hs]
      match_scalars
      grind

/-- The degree of the group of the braid. -/
def degree : BraidGroupOf →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := fun _ => ofAdd (1 : ℤ)) (by
    rintro _ ⟨k, rfl⟩
    have h := congrArg SemidirectProduct.rightHom
      (lift_artinWordEquiv braidWord (fun _ => (0 : ℤ[T;T⁻¹])) k)
    have hhom : (SemidirectProduct.rightHom.comp
        (FreeGroup.lift fun _ : Fin 3 => meridianValue (0 : ℤ[T;T⁻¹]))) =
          FreeGroup.lift fun _ => ofAdd (1 : ℤ) :=
      FreeGroup.ext_hom _ _ fun j => by simp [meridianValue]
    rw [Braid.artinRelator, map_mul, map_inv, FreeGroup.lift_apply_of, inv_mul_eq_one,
      ← DFunLike.congr_fun hhom]
    exact h.symm)

/-- The degree of a generator is one. -/
@[simp]
theorem degree_of (k : Fin 3) : degree (PresentedGroup.of k) = ofAdd 1 :=
  PresentedGroup.toGroup.of _

/-- The degree is onto. -/
theorem degree_surjective : Function.Surjective degree := fun n =>
  ⟨PresentedGroup.of (0 : Fin 3) ^ n.toAdd, toAdd.injective (by simp)⟩

/-- The element `x₀ x₁⁻¹` of degree zero. -/
def generatorLoop : degree.ker :=
  ⟨PresentedGroup.of (0 : Fin 3) * (PresentedGroup.of (1 : Fin 3))⁻¹, MonoidHom.mem_ker.2 (by simp)⟩

/-- **The Alexander module of the group of the braid** is the quotient of the Laurent
polynomials by `p²`, the class of `x₀ x₁⁻¹` corresponding to one. -/
theorem exists_linearEquiv_braidModule :
    ∃ Φ : Alexander.Module degree degree_surjective ≃ₗ[ℤ[T;T⁻¹]]
        (ℤ[T;T⁻¹] ⧸ Ideal.span {rootPoly ^ 2}),
      Φ (Alexander.Module.mk degree degree_surjective generatorLoop) =
        Submodule.Quotient.mk 1 := by
  set I : Ideal ℤ[T;T⁻¹] := Ideal.span {rootPoly ^ 2} with hI
  set M := Alexander.Module degree degree_surjective
  -- the forward map
  set one : ℤ[T;T⁻¹] ⧸ I := Submodule.Quotient.mk 1 with hone
  set a : Fin 3 → ℤ[T;T⁻¹] ⧸ I := ![one, 0, -(rootPoly • one)] with ha
  have hfix : wordValue braidWord a = a := (wordValue_braidWord_iff _ _).2 ⟨rfl, by
    rw [hone, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul, mul_one]
    exact Ideal.mem_span_singleton_self _⟩
  set f : BraidGroupOf →* Values (ℤ[T;T⁻¹] ⧸ I) :=
    PresentedGroup.toGroup (f := fun k => meridianValue (a k)) (by
      rintro _ ⟨k, rfl⟩
      rw [Braid.artinRelator, map_mul, map_inv, FreeGroup.lift_apply_of, inv_mul_eq_one,
        lift_artinWordEquiv, hfix]) with hf
  have hfr : SemidirectProduct.rightHom.comp f = degree :=
    PresentedGroup.ext fun k => by simp [hf, meridianValue]
  have hk : ∀ k : degree.ker, (f k).right = 1 := fun k =>
    (DFunLike.congr_fun hfr (k : BraidGroupOf)).trans k.2
  set fk : degree.ker →* Multiplicative (ℤ[T;T⁻¹] ⧸ I) :=
    { toFun := fun k => (f k).left
      map_one' := by simp
      map_mul' := fun k l => by simp [SemidirectProduct.mul_left, hk k] } with hfk
  set F := Alexander.Module.liftLinear degree degree_surjective fk (fun g k => by
    show ((f (g * k * g⁻¹)).left).toAdd = _
    rw [map_mul, map_mul, map_inv, Alexander.semi_conj_left _ _ (hk k), Alexander.tAut_apply,
      toAdd_ofAdd]
    rw [show (f g).right = degree g from DFunLike.congr_fun hfr g]
    rfl) with hF
  -- the backward map
  set c : BraidGroupOf → M :=
    Alexander.crossClass degree degree_surjective (PresentedGroup.of (1 : Fin 3)) (degree_of 1)
    with hc
  set h : BraidGroupOf →* Values M := Alexander.semiHom degree c
    (Alexander.crossClass_mul degree degree_surjective _ (degree_of 1)) with hh
  set u : M := Alexander.Module.mk degree degree_surjective generatorLoop with hu
  set b : Fin 3 → M := fun k => c (PresentedGroup.of k) with hb
  have hof : ∀ k, h (PresentedGroup.of k) = meridianValue (b k) := fun k =>
    SemidirectProduct.ext rfl (degree_of k)
  have hbfix : wordValue braidWord b = b := by
    funext k
    have hhom : h.comp (PresentedGroup.mk _) = FreeGroup.lift fun j => meridianValue (b j) :=
      FreeGroup.ext_hom _ _ fun j => (hof j).trans (FreeGroup.lift_apply_of).symm
    have hr : h (PresentedGroup.mk _ (Braid.artinRelator braidWord k)) = 1 := by
      rw [PresentedGroup.one_of_mem (Set.mem_range_self k), map_one]
    rw [← MonoidHom.comp_apply, hhom, Braid.artinRelator, map_mul, map_inv,
      FreeGroup.lift_apply_of, inv_mul_eq_one, lift_artinWordEquiv] at hr
    exact (congrArg (fun x : Values M => x.left.toAdd) hr).symm
  have hb1 : b 1 = 0 := Alexander.crossClass_self _ _ _ _
  have hb0 : b 0 = u := by
    simp only [hb, hc, hu, Alexander.crossClass]
    congr 1
  have hb' : b = ![u, 0, b 2] := by
    funext k
    fin_cases k
    exacts [hb0, hb1, rfl]
  obtain ⟨hb2, hu2⟩ : b 2 = -(rootPoly • u) ∧ rootPoly ^ 2 • u = 0 := by
    refine (wordValue_braidWord_iff u (b 2)).1 ?_
    rw [← hb']
    exact hbfix
  set G : (ℤ[T;T⁻¹] ⧸ I) →ₗ[ℤ[T;T⁻¹]] M :=
    Submodule.liftQ I (LinearMap.toSpanSingleton ℤ[T;T⁻¹] M u) (by
      rw [hI, Ideal.span, Submodule.span_le, Set.singleton_subset_iff]
      simpa using hu2) with hG
  have hGone : G one = u := by
    rw [hG, hone, Submodule.liftQ_apply]
    simp
  -- the forward map sends `u` to one
  have hFu : F u = one := by
    show ((f (generatorLoop : BraidGroupOf)).left).toAdd = one
    simp [generatorLoop, hf, meridianValue, ha]
  -- the values of the crossed class lie in the span of `u`
  have hspan : ∀ g, c g ∈ Submodule.span ℤ[T;T⁻¹] {u} := by
    intro g
    set S : Submodule ℤ[T;T⁻¹] M := Submodule.span ℤ[T;T⁻¹] {u} with hS
    let H : Subgroup BraidGroupOf :=
      { carrier := {g | c g ∈ S}
        mul_mem' := fun {x y} hx hy => by
          show c (x * y) ∈ S
          rw [hc, Alexander.crossClass_mul]
          exact S.add_mem hx (S.smul_mem _ hy)
        one_mem' := by
          show (h 1).left.toAdd ∈ S
          rw [map_one]
          exact S.zero_mem
        inv_mem' := fun {x} hx => by
          show (h x⁻¹).left.toAdd ∈ S
          rw [map_inv, SemidirectProduct.inv_left, Alexander.tAut_apply, toAdd_ofAdd, toAdd_inv]
          exact S.smul_mem _ (S.neg_mem hx) }
    have htop : (⊤ : Subgroup BraidGroupOf) ≤ H := by
      rw [← PresentedGroup.closure_range_of, Subgroup.closure_le]
      rintro _ ⟨k, rfl⟩
      show b k ∈ S
      fin_cases k
      · exact hb0 ▸ Submodule.mem_span_singleton_self u
      · exact hb1 ▸ S.zero_mem
      · exact hb2 ▸ S.neg_mem (S.smul_mem _ (Submodule.mem_span_singleton_self u))
    exact htop (Subgroup.mem_top g)
  have hGF : ∀ x, G (F x) = x := by
    intro x
    induction x using Alexander.Module.induction_on with
    | h k =>
      obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.1 (hspan k)
      rw [← Alexander.crossClass_of_mem_ker degree degree_surjective
        (PresentedGroup.of (1 : Fin 3)) (degree_of 1) k, ← hc, ← hq, map_smul, map_smul, hFu, hGone]
  have hFG : ∀ y, F (G y) = y := by
    intro y
    obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective I y
    have hq : (Submodule.Quotient.mk q : ℤ[T;T⁻¹] ⧸ I) = q • one := by
      rw [hone, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    rw [hq, map_smul, map_smul, hGone, hFu]
  exact ⟨LinearEquiv.ofLinearMap F G (LinearMap.ext hFG) (LinearMap.ext hGF), hFu⟩

end TopologicalFour.InfiniteRank.Model
