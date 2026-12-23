import Canon.Algebra.QuadraticForm.MetricGroup
import Canon.Lemmas.AbelianCocycle.Lift
import Canon.Lemmas.AbelianCocycle.Trivial
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.PointedBraided.Transport
import Canon.Lemmas.TensorCat.VecG.CohomologousBraided
import Canon.Lemmas.TensorCat.VecG.Fusion

/-!
# The categories `Vec_G^(ω,c)` and quadratic forms

* `groupCohomology.mulAbelianCocycles₃.exists_cochain_of_diag_eq`: two abelian 3-cocycles with the
  same diagonal differ by the coboundary of a 2-cochain.
* `TensorCat.VecG.isBraidedEquivalent_of_diag_eq`: if an isomorphism of groups carries the
  diagonal of one abelian 3-cocycle to that of the other, the categories are braided equivalent.
* `TensorCat.VecG.exists_braiding_self_eq_of_preMetricGroup`: every pre-metric group over an
  algebraically closed field is the group of simple objects of some `Vec_G^(ω,c)` with the values
  of the form as self-braidings.
-/

universe w v u v₁

open CategoryTheory MonoidalCategory

namespace groupCohomology

/-- Two abelian 3-cocycles with the same diagonal differ by the coboundary of a 2-cochain `ψ`,
in the form used to compare the categories of graded vector spaces. -/
theorem mulAbelianCocycles₃.exists_cochain_of_diag_eq {G A : Type*} [CommGroup G] [CommGroup A]
    {ζ ζ' : mulAbelianCocycles₃ G A} (hq : ∀ a, ζ.1.2 a a = ζ'.1.2 a a) :
    ∃ ψ : G → G → A,
      (∀ a b c, ζ'.1.1 a b c * ψ b c * ψ a (b * c) = ζ.1.1 a b c * ψ a b * ψ (a * b) c) ∧
      ∀ a b, ψ a b * ζ.1.2 a b = ζ'.1.2 a b * ψ b a := by
  obtain ⟨ψ, hω, hc⟩ := IsAbelianMulCocycle₃.exists_coboundary_of_diag_eq_one
    ((ζ / ζ' : mulAbelianCocycles₃ G A).2) fun a => div_eq_one.2 (hq a)
  refine ⟨ψ, fun a b c => ?_, fun a b => ?_⟩
  · have h := hω a b c
    rw [← div_eq_mul_inv, ← div_eq_mul_inv] at h
    change ζ.1.1 a b c / ζ'.1.1 a b c = _ at h
    apply Additive.ofMul.injective
    have h := congrArg Additive.ofMul h
    simp only [ofMul_mul, ofMul_div] at h ⊢
    linear_combination (norm := abel) -h
  · have h := congrArg Additive.ofMul (hc a b)
    change Additive.ofMul (ζ.1.2 a b / ζ'.1.2 a b) = _ at h
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_inv] at h ⊢
    linear_combination (norm := abel) h

end groupCohomology

namespace TensorCat

namespace VecG

open groupCohomology

/-- If an isomorphism `e` of groups carries the diagonal `g ↦ c g g` of one abelian 3-cocycle to
that of another, their categories of graded vector spaces are braided equivalent. -/
theorem isBraidedEquivalent_of_diag_eq {k : Type u} [Field k] {G : Type w} [CommGroup G]
    {H : Type v} [CommGroup H] (e : G ≃* H) {ζ : mulAbelianCocycles₃ G kˣ}
    {ζ' : mulAbelianCocycles₃ H kˣ} (hq : ∀ g, ζ'.1.2 (e g) (e g) = ζ.1.2 g g) :
    IsBraidedEquivalent k (VecG k (mulAbelianCocycles₃.toCocycle ζ))
      (VecG k (mulAbelianCocycles₃.toCocycle ζ')) := by
  obtain ⟨ψ, hω, hc⟩ := mulAbelianCocycles₃.exists_cochain_of_diag_eq (ζ := ζ)
    (ζ' := mulAbelianCocycles₃.comap e.toMonoidHom ζ') fun g => (hq g).symm
  obtain ⟨F, hB, hF, -⟩ := exists_isBraidedEquivalence_comap e ζ'
  exact (isBraidedEquivalent_of_cohomologous ψ hω hc).trans ⟨F, hB, hF⟩

/-- Every pre-metric group over an algebraically closed field is realised by a category
`Vec_G^(ω,c)`: a braided fusion category in which the one-dimensional objects form the group of
simple objects and braid with themselves by the values of the form. -/
theorem exists_braiding_self_eq_of_preMetricGroup {k : Type u} [Field k] [IsAlgClosed k]
    (P : PreMetricGroup.{v₁} kˣ) :
    ∃ ζ : mulAbelianCocycles₃ (Multiplicative P.carrier) kˣ,
      IsFusion k (VecG k (mulAbelianCocycles₃.toCocycle ζ)) ∧
      IsGroupOfSimples (fun g => single k (mulAbelianCocycles₃.toCocycle ζ) g) ∧
      ∀ g (X : VecG k (mulAbelianCocycles₃.toCocycle ζ)),
        Nonempty (X ≅ single k (mulAbelianCocycles₃.toCocycle ζ) g) →
        (β_ X X).hom = (((P.form g.toAdd).toMul : kˣ) : k) • 𝟙 (X ⊗ X) := by
  have : Finite (Multiplicative P.carrier) := inferInstanceAs (Finite P.carrier)
  obtain ⟨ω, c, h, hc⟩ := exists_isAbelianMulCocycle₃_diag_eq
    (fun x n hn => Units.exists_pow_eq_of_isAlgClosed x n hn)
    (fun a : Multiplicative P.carrier => (P.form a.toAdd).toMul)
    (fun a => congrArg Additive.toMul (P.form.map_neg a.toAdd))
    (fun a b d => by
      have hp := P.form.polar_add_left a.toAdd b.toAdd d.toAdd
      simp only [QuadraticMap.polar] at hp
      have hp := congrArg Additive.toMul hp
      simpa only [toAdd_mul, toMul_add, toMul_sub, div_div] using hp)
  exact ⟨⟨(ω, c), h⟩, inferInstance, isGroupOfSimples_single k _,
    fun g X ⟨e⟩ => (braiding_self_of_iso_single _ e).trans
      (congrArg (fun s : kˣ => (s : k) • 𝟙 (X ⊗ X)) (hc g))⟩

end VecG

end TensorCat
