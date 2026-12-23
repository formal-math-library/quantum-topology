/-
Associativity isomorphisms of simplices of the nerve of a 2-group with prescribed values of a
cochain.
-/
import Canon.Lemmas.TensorCat.Picard.Nerve.SphereTwist
import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# Prescribed associativity isomorphisms

Let a function `u` on the 3-simplices of the nerve of a 2-group grow with their associativity
isomorphism.

* `TensorCat.BimodClass.Simplex.eq_of_cochain`: objects, products and the values of `u` determine a
  simplex.
* `TensorCat.BimodClass.Simplex.exists_cochain_eq`: all values with the coboundary of `u` occur.
-/

noncomputable section

namespace TensorCat.BimodClass

open CategoryTheory MonoidalCategory Simplicial

universe w t

variable {k : Type w} [Field k] [IsAlgClosed k] {C : FinTensorCat.{w, w, w + 1} k}
  [Simple (𝟙_ C.carrier)] {S : BimodClass.{w, w, w + 1, t} k C}

/-- Data with the same objects and products differ by scalars. -/
theorem PreSimplex.exists_eq_rescale {ι : Type} [LinearOrder ι] {x y : PreSimplex S ι}
    (h : x.toSimplexFrame = y.toSimplexFrame) : ∃ β, y = x.rescale β := by
  obtain ⟨F, a⟩ := x
  obtain ⟨F', a'⟩ := y
  obtain rfl : F = F' := h
  have H : ∀ i j l m : ι, ∃ z : kˣ, ∀ (p : i ≤ j) (q : j ≤ l) (r : l ≤ m),
      a' p q r = (a p q r).smul z := fun i j l m => by
    by_cases h : i ≤ j ∧ j ≤ l ∧ l ≤ m
    · obtain ⟨z, hz⟩ := AssocIso.exists_eq_smul (S.isInvertible _) (a h.1 h.2.1 h.2.2)
        (a' h.1 h.2.1 h.2.2)
      exact ⟨z, fun p q r => AssocIso.ext_of_hom fun u v w => hz u v w⟩
    · exact ⟨1, fun p q r => absurd ⟨p, q, r⟩ h⟩
  choose β hβ using H
  exact ⟨β, PreSimplex.ext' rfl fun p q r => heq_of_eq (hβ _ _ _ _ p q r)⟩

namespace Simplex

variable {u : S.Simplex (Fin 4) → Additive kˣ}
  (hu : ∀ (x y : S.Simplex (Fin 4)) β, x.toPre = y.toPre.rescale β →
    u x = u y + Additive.ofMul (β 0 1 2 3))
include hu

/-- **A simplex is determined** by its objects, its products and the values of such a function. -/
theorem eq_of_cochain {ι : Type} [LinearOrder ι] {x y : S.Simplex ι} (h : x.toFrame = y.toFrame)
    (h' : ∀ f : Fin 4 →o ι, u (x.pullback _ f) = u (y.pullback _ f)) : x = y := by
  obtain ⟨β, hβ⟩ := PreSimplex.exists_eq_rescale h
  refine toPre_injective (Eq.trans ?_ hβ.symm)
  refine PreSimplex.ext' rfl fun {i j l m} p q r => heq_of_eq ?_
  have e : β i j l m = 1 := by
    have e₁ := hu (y.pullback _ (quadMap p q r)) (x.pullback _ (quadMap p q r))
      (fun a b c d => β (quadMap p q r a) (quadMap p q r b) (quadMap p q r c) (quadMap p q r d))
      (congrArg (fun z => z.pullback (quadMap p q r)) hβ)
    rw [h', left_eq_add] at e₁
    exact e₁
  change _ = (x.tetrahedron p q r).smul (β i j l m)
  rw [e]
  exact (AssocIso.smul_one _).symm

/-- **Values with the coboundary of such a function occur**, for the same objects and products. -/
theorem exists_cochain_eq {ι : Type} [LinearOrder ι] (x : S.Simplex ι)
    (w : (Fin 4 →o ι) → Additive kˣ)
    (hw : ∀ f : Fin 5 →o ι,
      ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • w (f.comp (SimplexCategory.δ i).toOrderHom) =
        ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) •
          u (x.pullback _ (f.comp (SimplexCategory.δ i).toOrderHom))) :
    ∃ y : S.Simplex ι, y.toFrame = x.toFrame ∧ ∀ f, u (y.pullback _ f) = w f := by
  classical
  let D (f : Fin 4 →o ι) : Additive kˣ := w f - u (x.pullback _ f)
  have hD {i j l m n : ι} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) (s : m ≤ n) :
      D (quadMap q r s) - D (quadMap (p.trans q) r s) + D (quadMap p (q.trans r) s) -
        D (quadMap p q (r.trans s)) + D (quadMap p q r) = 0 := by
    have h := hw (quintMap p q r s)
    have hδ : ∀ (i : Fin 5) (f : Fin 4 →o ι), (∀ j, f j = quintMap p q r s (i.succAbove j)) →
        (quintMap p q r s).comp (SimplexCategory.δ i).toOrderHom = f := fun i f hf =>
      OrderHom.ext _ _ (funext fun j => (hf j).symm)
    rw [Fin.sum_univ_five, Fin.sum_univ_five,
      hδ 0 (quadMap q r s) fun j => by fin_cases j <;> rfl,
      hδ 1 (quadMap (p.trans q) r s) fun j => by fin_cases j <;> rfl,
      hδ 2 (quadMap p (q.trans r) s) fun j => by fin_cases j <;> rfl,
      hδ 3 (quadMap p q (r.trans s)) fun j => by fin_cases j <;> rfl,
      hδ 4 (quadMap p q r) fun j => by fin_cases j <;> rfl, ← sub_eq_zero] at h
    rw [← h]
    simp [D]
    abel
  let β (i j l m : ι) : kˣ := if h : i ≤ j ∧ j ≤ l ∧ l ≤ m then
    Additive.toMul (D (quadMap h.1 h.2.1 h.2.2)) else 1
  have hβ {i j l m : ι} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) :
      β i j l m = Additive.toMul (D (quadMap p q r)) := dif_pos ⟨p, q, r⟩
  have h₁ : ∀ {i j l m n : ι}, i ≤ j → j ≤ l → l ≤ m → m ≤ n →
      (x.toPre.rescale β).defect i j l m n = 1 := fun {i j l m n} p q r s => by
    rw [PreSimplex.defect_rescale _ _ p q r s, PreSimplex.defect_toPre x p q r s, one_mul,
      div_eq_one, hβ (p.trans q) r s, hβ p q (r.trans s), hβ q r s, hβ p (q.trans r) s, hβ p q r,
      ← toMul_add, ← toMul_add, ← toMul_add]
    refine congrArg Additive.toMul ?_
    rw [← sub_eq_zero, ← neg_eq_zero, ← hD p q r s]
    abel
  refine ⟨(x.toPre.rescale β).toSimplex (fun p q => x.triangle_isComposite p q) h₁, rfl,
    fun f => ?_⟩
  have hf : quadMap (f.monotone (show (0 : Fin 4) ≤ 1 by decide))
      (f.monotone (show (1 : Fin 4) ≤ 2 by decide)) (f.monotone (show (2 : Fin 4) ≤ 3 by decide)) =
        f := OrderHom.ext _ _ (funext fun j => by fin_cases j <;> rfl)
  refine (hu _ (x.pullback _ f) (fun a b c d => β (f a) (f b) (f c) (f d)) rfl).trans ?_
  rw [hβ (f.monotone (by decide)) (f.monotone (by decide)) (f.monotone (by decide)), hf]
  simp [D]

end Simplex

end TensorCat.BimodClass

end
