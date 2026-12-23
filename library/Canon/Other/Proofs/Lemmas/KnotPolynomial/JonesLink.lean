import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Theorem
import Canon.Other.Proofs.Lemmas.KnotPolynomial.BracketInvariance
import Canon.Other.Proofs.Lemmas.KnotPolynomial.JonesSkein
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.LinkTypes

/-!
# The Jones polynomial of links

By the Reidemeister theorem the Jones polynomial of a diagram depends on the link alone, and the
Jones polynomial in any variable `t ^ (1 / (2 * k))` is a skein invariant of nonempty link types.
-/

noncomputable section

namespace Canon

open LaurentPolynomial

/-- All diagrams of a link have the same Jones polynomial. -/
theorem jonesPolynomial_eq_of_represents {L : Link} {D D' : LinkDiagram} (h : D.Represents L)
    (h' : D'.Represents L) : D.jonesPolynomial = D'.jonesPolynomial :=
  (h.reidemeisterEquiv h' L.isIsotopic_refl).jonesPolynomial_eq

/-- Every diagram of the unknot has Jones polynomial `1`. -/
theorem jonesPolynomial_eq_one_of_isUnknot {L : Link} {D : LinkDiagram} (hL : L.IsUnknot)
    (h : D.Represents L) : D.jonesPolynomial = 1 := by
  rw [jonesPolynomial_eq_of_represents h (represents_circles_of_isUnknot hL),
    LinkDiagram.jonesPolynomial_circles, Nat.sub_self, pow_zero]

/-- The Jones polynomial in the variable `t ^ (1 / (2 * k))` is a HOMFLY-PT invariant with
`v = t` and `z = t ^ (1 / 2) - t ^ (-1 / 2)`. -/
theorem exists_isHomflyInvariant_jones (k : ℤ) {v : (ℤ[T;T⁻¹])ˣ}
    (hv : (v : ℤ[T;T⁻¹]) = T (2 * k)) :
    ∃ P : NonemptyLinkType → ℤ[T;T⁻¹], IsHomflyInvariant v (T k - T (-k)) P ∧
      ∀ (L : Link) (h : L.numComponents ≠ 0) (D : LinkDiagram), D.Represents L →
        P (.of L h) = AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (AddMonoidHom.mulLeft k)
          D.jonesPolynomial := by
  set φ : ℤ[T;T⁻¹] →ₐ[ℤ] ℤ[T;T⁻¹] :=
    AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (AddMonoidHom.mulLeft k)
  have hφ : ∀ n, φ (T n) = T (k * n) := fun n => by
    simp only [φ, AddMonoidAlgebra.mapDomainAlgHom_apply, LaurentPolynomial.T,
      AddMonoidAlgebra.mapDomain_single]
    rfl
  choose D hD using Link.exists_represents
  let f : LinkType → ℤ[T;T⁻¹] := Quotient.lift (fun L => φ (D L).jonesPolynomial) fun L L' h =>
    congrArg φ (jonesPolynomial_eq_of_represents (hD L)
      ((LinkDiagram.represents_iff_of_isIsotopic h).2 (hD L')))
  have hf : ∀ (L : Link) (D' : LinkDiagram), D'.Represents L →
      f (Quotient.mk _ L) = φ D'.jonesPolynomial := fun L _ hD' =>
    congrArg φ (jonesPolynomial_eq_of_represents (hD L) hD')
  refine ⟨fun X => f X.val, ⟨fun L h hL => ?_, fun Lp Lm L₀ hp hm h₀ ht => ?_⟩,
    fun L _ D' hD' => hf L D' hD'⟩
  · exact (hf L _ (hD L)).trans (by rw [jonesPolynomial_eq_one_of_isUnknot hL (hD L), map_one])
  · obtain ⟨Dp, Dm, D₀, ht, hrp, hrm, hr₀⟩ := ht
    have hvinv : (↑v⁻¹ : ℤ[T;T⁻¹]) = T (-(2 * k)) :=
      Units.inv_eq_of_mul_eq_one_right (by rw [hv, ← T_add]; simp)
    show (↑v⁻¹ : ℤ[T;T⁻¹]) * f (Quotient.mk _ Lp) - (v : ℤ[T;T⁻¹]) * f (Quotient.mk _ Lm) =
      _ * f (Quotient.mk _ L₀)
    rw [hf Lp _ hrp, hf Lm _ hrm, hf L₀ _ hr₀, hvinv, hv]
    have := congrArg φ (LinkDiagram.jonesPolynomial_skein ht)
    simp only [map_sub, map_mul, hφ] at this
    rw [show k * (-2) = -(2 * k) by ring, show k * 2 = 2 * k by ring, show k * 1 = k by ring,
      show k * (-1) = -k by ring] at this
    exact this

end Canon
