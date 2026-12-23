import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Points over polynomial rings

A point of a prestack in groupoids over a polynomial ring has an image for each change of the ring
of coefficients, and this image has the universal property of the tensor product.

## Main result

* `DerivedGeometry.ClassicalPrestack.exists_mvPolynomial_point`
-/

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] (Y : ClassicalPrestack k)

/-- **Points over polynomial rings after a change of the ring of coefficients.** -/
theorem exists_mvPolynomial_point {σ S S' : Type u} [CommRing S] [Algebra k S] [CommRing S']
    [Algebra k S'] (q : S →ₐ[k] S') {a : Y.obj} (e : MvPolynomial σ S ≃ₐ[k] Y.p.obj a) :
    ∃ (b : Y.obj) (m : a ⟶ b) (e' : MvPolynomial σ S' ≃ₐ[k] Y.p.obj b),
      (∀ x, (Y.p.map m).hom (e x) = e' (MvPolynomial.mapAlgHom q x)) ∧
      ∀ {c : Y.obj} (n : a ⟶ c) (h : S' →ₐ[k] Y.p.obj c),
        (∀ s, (Y.p.map n).hom (e (.C s)) = h (q s)) →
          ∃ χ : b ⟶ c, (∀ s, (Y.p.map χ).hom (e' (.C s)) = h s) ∧
            ∀ i, (Y.p.map χ).hom (e' (.X i)) = (Y.p.map n).hom (e (.X i)) := by
  obtain ⟨b, m, ε, hm⟩ := Y.exists_lift_iso a (S := .of k (MvPolynomial σ S'))
    (CommAlgCat.ofHom ((MvPolynomial.mapAlgHom q).comp e.symm.toAlgHom))
  let e' : MvPolynomial σ S' ≃ₐ[k] Y.p.obj b := CommAlgCat.algEquivOfIso ε
  have h₁ x : (Y.p.map m).hom (e x) = e' (MvPolynomial.mapAlgHom q x) := by
    rw [hm]
    exact congrArg (fun x => e' (MvPolynomial.mapAlgHom q x)) (e.symm_apply_apply x)
  refine ⟨b, m, e', h₁, fun {c} n h hh => ?_⟩
  let g : MvPolynomial σ S' →ₐ[k] Y.p.obj c :=
    { MvPolynomial.eval₂Hom h.toRingHom fun i => (Y.p.map n).hom (e (.X i)) with
      commutes' r := (MvPolynomial.eval₂Hom_C _ _ _).trans (h.commutes r) }
  have hg₁ s : g (.C s) = h s := MvPolynomial.eval₂Hom_C _ _ _
  have hg₂ i : g (.X i) = (Y.p.map n).hom (e (.X i)) := MvPolynomial.eval₂Hom_X' _ _ _
  obtain ⟨χ, hχ, -⟩ := Y.exists_factor m n (CommAlgCat.ofHom (g.comp e'.symm.toAlgHom)) <| by
    ext x
    obtain ⟨x, rfl⟩ := e.surjective x
    refine Eq.trans ?_ (congrArg g ((congrArg e'.symm (h₁ x)).trans (e'.symm_apply_apply _))).symm
    induction x using MvPolynomial.induction_on with
    | C s => simp [hh, hg₁]
    | add x y hx hy => simp only [map_add, hx, hy]
    | mul_X x i hx => simp only [map_mul, hx]; simp [hg₂]
  have key x : (Y.p.map χ).hom (e' x) = g x := by
    rw [hχ]
    exact congrArg g (e'.symm_apply_apply x)
  exact ⟨χ, fun s => (key _).trans (hg₁ s), fun i => (key _).trans (hg₂ i)⟩

end DerivedGeometry.ClassicalPrestack
