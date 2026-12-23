/-
The theorem of Frohman and Gelca on the skein algebra of the torus, reduced to the statement that
the threaded elements span.
-/
import Canon.Lemmas.Skein.AlgebraBaseChange
import Canon.Lemmas.Skein.QuantumTorusSimple
import Canon.Lemmas.Skein.TorusAlgebraUnique
import Canon.Lemmas.Skein.TorusThreaded
import Canon.Lemmas.Skein.TorusDoubleCrossing
import Canon.Lemmas.Skein.ThickTorusEmbedding
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.Bracket.Functional
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The threaded basis of the skein algebra of the torus, from spanning

The product-to-sum formula gives a map of algebras `ψ` from the symmetric part of the quantum
torus to the skein algebra of the torus, sending `e (p, q) + e (-p, -q)` to the threaded element
`(p, q)_T`.  This file proves that `ψ` is an isomorphism over every commutative ring `R` and at
every unit `A`, from one statement about framed links in the thickened torus:

* spanning: over `ℤ[T;T⁻¹]` at the parameter `T`, the unit and the threaded elements span the
  skein algebra of the torus.

The other input is the Kauffman bracket of framed links of `ℝ³`
(`Skein.SkeinModule.bracket`), which takes the value `1` on the empty link: the thickened torus
embeds in `ℝ³`, so over a nontrivial ring the skein algebra of the torus is not zero
(`Skein.nontrivial_skeinAlgebra_torus`).

The argument is algebraic.  Over the field of fractions of `ℤ[T;T⁻¹]` the parameter `T` is not a
root of unity and `2` is invertible, so the symmetric part of the quantum torus is a simple ring
(`Skein.QuantumTorus.isSimpleRing_symmetricSubalgebra_detForm`) and `ψ` is injective, its
target not being zero.  The change of coefficients of the skein algebra is a ring homomorphism
sending threaded elements to threaded elements (`Skein.coeffHom_torusThreaded`), so the unit and
the threaded elements of the representatives are linearly independent over `ℤ[T;T⁻¹]`
(`Skein.linearIndependent_repFamily_torusThreaded_laurent`); with spanning they form a basis
there, and the universal coefficient property of the skein module carries the basis to every
`R` and `A` (`Skein.exists_basis_repFamily_torusThreaded`).  Two algebras with threaded bases
are isomorphic (`Skein.exists_algEquiv_symmetricSubalgebra_detForm_of_span`).
-/

open Polynomial LaurentPolynomial TensorProduct

noncomputable section

namespace Skein

open TorusProductToSum QuantumTorus

section Family

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The threaded elements of the skein algebra of the torus are a threaded family: `(0, 0)_T = 2`,
`(-p, -q)_T = (p, q)_T` and the product-to-sum formula. -/
theorem torusThreaded_isThreadedFamily : IsThreadedFamily A (torusThreaded R A) :=
  ⟨(torusThreaded_eq_thr R A 0).trans (thr_zero _), torusThreaded_neg R A, fun v w =>
    torusThreaded_mul_torusThreaded_of_basis R A
      (fun _ _ _ _ h => curveClass_torusCurve_mul_of_det_eq_one R A h)
      (fun _ _ _ _ h => curveClass_torusCurve_add_mul_sub_of_det_eq_one R A h) v.1 v.2 w.1 w.2⟩

/-- The change of coefficients sends threaded elements to threaded elements. -/
theorem coeffHom_torusThreaded (R' : Type*) [CommRing R'] [Algebra R R'] (v : ℤ × ℤ) :
    SkeinAlgebra.coeffHom Surface.torusOrientation R A R' (torusThreaded R A v) =
      torusThreaded R' (Units.map (algebraMap R R' : R →* R') A) v := by
  unfold torusThreaded
  rw [SkeinAlgebra.coeffHom_aeval, SkeinAlgebra.coeffHom_curveClass, Chebyshev.map_C]

/-- The change of coefficients sends the unit and the threaded elements of the representatives
to the same elements over the new ring. -/
theorem coeffHom_repFamily_torusThreaded (R' : Type*) [CommRing R'] [Algebra R R']
    (o : Option {v : ℤ × ℤ // IsRep v}) :
    SkeinAlgebra.coeffHom Surface.torusOrientation R A R' (repFamily (torusThreaded R A) o) =
      repFamily (torusThreaded R' (Units.map (algebraMap R R' : R →* R') A)) o := by
  rcases o with _ | v
  · exact map_one _
  · exact coeffHom_torusThreaded R A R' v

/-- **The skein algebra of the torus is not zero** over a nontrivial ring: the thickened torus
embeds in `ℝ³`, preserving orientations, the induced map of skein modules sends the unit to the
class of the empty link, and the Kauffman bracket of the empty link is `1`. -/
theorem nontrivial_skeinAlgebra_torus [Nontrivial R] :
    Nontrivial (SkeinAlgebra Surface.torusOrientation R A) := by
  have h : SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅ ≠ 0 := fun h0 => by
    have hb := congrArg (SkeinModule.bracket A) h0
    rw [SkeinModule.bracket_mk, FramedLink.bracket_empty, map_zero] at hb
    exact one_ne_zero hb
  refine ⟨⟨1, 0, fun h1 => h ?_⟩⟩
  have h2 := congrArg (SkeinModule.map (thickenedOrientation Surface.torusOrientation)
    (Manifold.Orientation.euclidean 3) R A TorusChart.thickTorusEmbedding) h1
  have hm : SkeinModule.map (thickenedOrientation Surface.torusOrientation)
      (Manifold.Orientation.euclidean 3) R A TorusChart.thickTorusEmbedding
      (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A ∅) =
      SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅ :=
    (SkeinModule.map_mk TorusChart.contMDiff_thickTorusEmbedding
      TorusChart.injective_thickTorusEmbedding TorusChart.preserves_thickTorusEmbedding ∅).trans
      (congrArg _ (FramedLink.map_empty _))
  rw [SkeinAlgebra.one_def, hm, map_zero] at h2
  exact h2

end Family

/-- Over a field in which `2` is invertible, at a parameter which is not a root of unity, the
unit and the threaded elements of the representatives are linearly independent in the skein
algebra of the torus. -/
theorem linearIndependent_repFamily_torusThreaded_of_field {k : Type*} [Field k]
    (h2 : (2 : k) ≠ 0) (A : kˣ) (hA : ∀ n : ℕ, 0 < n → (A : k) ^ n ≠ 1) :
    LinearIndependent k (repFamily (torusThreaded k A)) := by
  have hN : Nontrivial (SkeinAlgebra Surface.torusOrientation k A) :=
    nontrivial_skeinAlgebra_torus k A
  obtain ⟨b, hb⟩ := exists_basis_symmetricSubalgebra (R := k) A detForm
  obtain ⟨ψ, hψ⟩ := exists_algHom_of_basis (isThreadedFamily_threaded A) b hb
    (torusThreaded_isThreadedFamily k A)
  have hinj : Function.Injective ψ :=
    injective_of_ringHom_symmetricSubalgebra_detForm h2 A hA ψ.toRingHom
  have h1 : repFamily (torusThreaded k A) = ψ ∘ b := by
    funext o
    rw [Function.comp_apply, hb]
    rcases o with _ | v
    · exact (map_one ψ).symm
    · exact (hψ v).symm
  rw [h1]
  exact b.linearIndependent.map' ψ.toLinearMap (LinearMap.ker_eq_bot.mpr hinj)

section Generic

/-- In the ring of integral Laurent polynomials `2` is not zero. -/
theorem laurent_two_ne_zero : (2 : ℤ[T;T⁻¹]) ≠ 0 := by
  intro h
  have h' := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (1 : ℚˣ)) h
  rw [map_ofNat, map_zero] at h'
  exact two_ne_zero h'

/-- No positive power of the variable of the ring of integral Laurent polynomials is `1`. -/
theorem laurent_T_pow_ne_one (n : ℕ) (hn : 0 < n) : (T 1 : ℤ[T;T⁻¹]) ^ n ≠ 1 := by
  intro h
  rw [T_pow, mul_one] at h
  have h' := congrArg
    (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 (2 : ℚ) two_ne_zero)) h
  rw [eval₂_T, map_one, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_mk0] at h'
  exact absurd h' (ne_of_gt (one_lt_pow₀ one_lt_two hn.ne'))

/-- **Independence of the threaded elements over the Laurent polynomials.**  Over `ℤ[T;T⁻¹]` at
the parameter `T` the unit and the threaded elements of the representatives are linearly
independent in the skein algebra of the torus. -/
theorem linearIndependent_repFamily_torusThreaded_laurent :
    LinearIndependent ℤ[T;T⁻¹]
      (repFamily (torusThreaded ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit)) := by
  have hι : Function.Injective (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])) :=
    IsFractionRing.injective _ _
  have h2 : (2 : FractionRing ℤ[T;T⁻¹]) ≠ 0 := by
    rw [← map_ofNat (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])) 2]
    exact (map_ne_zero_iff _ hι).mpr laurent_two_ne_zero
  have hA : ∀ n : ℕ, 0 < n →
      ((Units.map (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) : ℤ[T;T⁻¹] →* _)
        (isUnit_T (R := ℤ) 1).unit : (FractionRing ℤ[T;T⁻¹])ˣ) : FractionRing ℤ[T;T⁻¹]) ^ n
        ≠ 1 := by
    intro n hn h
    rw [Units.coe_map, MonoidHom.coe_coe, IsUnit.unit_spec, ← map_pow, ← map_one
      (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]))] at h
    exact laurent_T_pow_ne_one n hn (hι h)
  have hli := linearIndependent_repFamily_torusThreaded_of_field h2 _ hA
  rw [linearIndependent_iff'] at hli ⊢
  intro s g hg i hi
  have h := congrArg (SkeinAlgebra.coeffHom Surface.torusOrientation ℤ[T;T⁻¹]
    (isUnit_T (R := ℤ) 1).unit (FractionRing ℤ[T;T⁻¹])) hg
  rw [map_sum, map_zero] at h
  simp only [SkeinAlgebra.coeffHom_smul, coeffHom_repFamily_torusThreaded] at h
  exact hι ((hli s (fun j => algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (g j)) h i hi).trans
    (map_zero _).symm)

/-- If the unit and the threaded elements of the representatives form a basis of the skein
algebra of the torus over `ℤ[T;T⁻¹]` at the parameter `T`, they form a basis over every
`ℤ[T;T⁻¹]`-algebra `R`, at the image of `T`. -/
theorem exists_basis_repFamily_torusThreaded_of_algebra
    (hli : LinearIndependent ℤ[T;T⁻¹]
      (repFamily (torusThreaded ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit)))
    (hS : Submodule.span ℤ[T;T⁻¹]
      (Set.range (repFamily (torusThreaded ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit))) = ⊤)
    (R : Type*) [CommRing R] [Algebra ℤ[T;T⁻¹] R] :
    ∃ b : Module.Basis (Option {v : ℤ × ℤ // IsRep v}) R
        (SkeinAlgebra Surface.torusOrientation R
          (Units.map (algebraMap ℤ[T;T⁻¹] R : ℤ[T;T⁻¹] →* R) (isUnit_T (R := ℤ) 1).unit)),
      ∀ o, b o = repFamily (torusThreaded R
        (Units.map (algebraMap ℤ[T;T⁻¹] R : ℤ[T;T⁻¹] →* R) (isUnit_T (R := ℤ) 1).unit)) o := by
  refine ⟨((Module.Basis.mk hli hS.ge).baseChange R).map
    (SkeinModule.baseChangeEquiv (thickenedOrientation Surface.torusOrientation) ℤ[T;T⁻¹]
      (isUnit_T (R := ℤ) 1).unit R), fun o => ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, Module.Basis.mk_apply]
  exact coeffHom_repFamily_torusThreaded ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit R o

/-- **The threaded basis of the skein algebra of the torus**, from spanning.  Suppose that over
`ℤ[T;T⁻¹]` at the parameter `T` the unit and the threaded elements span the skein algebra of the
torus.  Then over every commutative ring `R` and at every unit `A`, the unit and the threaded
elements `(p, q)_T`, for `(p, q)` in the half-plane of representatives, form a basis of the
skein algebra of the torus. -/
theorem exists_basis_repFamily_torusThreaded
    (hS : Submodule.span ℤ[T;T⁻¹]
      (Set.range (repFamily (torusThreaded ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit))) = ⊤)
    (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ b : Module.Basis (Option {v : ℤ × ℤ // IsRep v}) R
        (SkeinAlgebra Surface.torusOrientation R A),
      ∀ o, b o = repFamily (torusThreaded R A) o := by
  let _ : Algebra ℤ[T;T⁻¹] R := (LaurentPolynomial.eval₂ (Int.castRingHom R) A).toAlgebra
  have hA : Units.map (algebraMap ℤ[T;T⁻¹] R : ℤ[T;T⁻¹] →* R) (isUnit_T (R := ℤ) 1).unit = A := by
    apply Units.ext
    rw [Units.coe_map, MonoidHom.coe_coe, IsUnit.unit_spec, RingHom.algebraMap_toAlgebra,
      eval₂_T, zpow_one]
  exact Eq.subst (motive := fun A' : Rˣ => ∃ b : Module.Basis (Option {v : ℤ × ℤ // IsRep v}) R
      (SkeinAlgebra Surface.torusOrientation R A'), ∀ o, b o = repFamily (torusThreaded R A') o)
    hA (exists_basis_repFamily_torusThreaded_of_algebra
      linearIndependent_repFamily_torusThreaded_laurent hS R)

/-- **The theorem of Frohman and Gelca, from spanning.**  Suppose that over `ℤ[T;T⁻¹]` at the
parameter `T` the unit and the threaded elements span the skein algebra of the torus.  Then over
every commutative ring `R` and at every unit `A` there is exactly one isomorphism of algebras
from the skein algebra of the torus onto the subalgebra of symmetric elements of the quantum
torus which sends the curve of slope `(p, q)`, for coprime `p` and `q`, and the threaded element
`(p, q)_T`, for all integers `p` and `q`, to `e (p, q) + e (-p, -q)`; and these symmetric
elements multiply by the product-to-sum formula. -/
theorem exists_algEquiv_symmetricSubalgebra_detForm_of_span
    (hS : Submodule.span ℤ[T;T⁻¹]
      (Set.range (repFamily (torusThreaded ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit))) = ⊤)
    (R : Type*) [CommRing R] (A : Rˣ) :
    (∃! Υ : SkeinModule (thickenedOrientation Surface.torusOrientation) R A ≃ₐ[R]
        QuantumTorus.symmetricSubalgebra (R := R) A detForm,
      (∀ (p q : ℤ) (h : IsCoprime p q),
        Υ (curveClass Surface.torusOrientation R A (Set.range (torusSlopeCurve p q h))) =
          QuantumTorus.threaded A detForm (p, q)) ∧
      ∀ p q : ℤ, Υ (torusThreaded R A (p, q)) = QuantumTorus.threaded A detForm (p, q)) ∧
    ∀ a b c d : ℤ,
      QuantumTorus.threaded (R := R) A detForm (a, b) * QuantumTorus.threaded A detForm (c, d) =
        ((A ^ (a * d - b * c) : Rˣ) : R) • QuantumTorus.threaded A detForm (a + c, b + d) +
          ((A ^ (b * c - a * d) : Rˣ) : R) • QuantumTorus.threaded A detForm (a - c, b - d) := by
  obtain ⟨b', hb'⟩ := exists_basis_repFamily_torusThreaded hS R A
  obtain ⟨b, hb⟩ := exists_basis_symmetricSubalgebra (R := R) A detForm
  obtain ⟨Υ, hΥ⟩ := exists_algHom_of_basis (torusThreaded_isThreadedFamily R A) b' hb'
    (isThreadedFamily_threaded A)
  obtain ⟨ψ, hψ⟩ := exists_algHom_of_basis (isThreadedFamily_threaded A) b hb
    (torusThreaded_isThreadedFamily R A)
  have h1 : ψ.comp Υ = AlgHom.id R _ := by
    apply AlgHom.toLinearMap_injective
    apply b'.ext
    intro o
    rw [hb']
    rcases o with _ | v
    · simp [repFamily]
    · simp [repFamily, hΥ, hψ]
  have h2 : Υ.comp ψ = AlgHom.id R _ := by
    apply AlgHom.toLinearMap_injective
    apply b.ext
    intro o
    rw [hb]
    rcases o with _ | v
    · simp [repFamily]
    · simp [repFamily, hΥ, hψ]
  refine ⟨⟨AlgEquiv.ofAlgHom Υ ψ h2 h1, ⟨fun p q hpq => ?_, fun p q => hΥ (p, q)⟩,
    fun Υ' hΥ' => ?_⟩, fun a b c d => ?_⟩
  · have h : Set.range (torusSlopeCurve p q hpq) = torusCurve p q := rfl
    rw [h, ← torusThreaded_of_isCoprime R A hpq]
    exact hΥ (p, q)
  · apply AlgEquiv.coe_toAlgHom_injective
    apply AlgHom.toLinearMap_injective
    apply b'.ext
    intro o
    rw [hb']
    rcases o with _ | v
    · simp [repFamily]
    · exact (hΥ'.2 v.1.1 v.1.2).trans (hΥ v.1).symm
  · have h := threaded_mul_threaded (q := A) (ω := detForm) (a, b) (c, d)
    rw [detForm_apply, neg_sub] at h
    exact h

end Generic

end Skein
