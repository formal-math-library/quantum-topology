/-
The values of the local system of determinant lines.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.DetSystem
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.OutgoingValues
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.ExteriorLine

/-!
# The values of the local system of determinant lines

## Main definitions

* `StatementNotions.OpenModuli.ModuliSimplex.valueEquiv`: the values are lines.
* `StatementNotions.OpenModuli.ModuliSimplex.sectionMul`: products of sections.

## Main statements

* `StatementNotions.OpenModuli.ModuliSimplex.bijective_lift_sectionMul`: the tensor product of two
  powers of the determinant lines is a power.
-/

open AlgebraicTopology CategoryTheory ChainFactorization DetCohomology Function Module Opposite Set
open scoped TensorProduct

universe u

noncomputable section

namespace StatementNotions.OpenModuli.ModuliSimplex

variable {L : Type u} {α β : OpenClosedBoundary L} {K : Type u} [CommRing K] {d : ℤ}
  {X Y : ModuliSimplex α β}

theorem exists_total_outgoingMap (f : X ⟶ Y) (k : Fin β.numOpen)
    (u : ExtendedSimplex X.1 × halfAnnulus) :
    ∃ v, total f (X.2.outgoingMap k u) = Y.2.outgoingMap k v :=
  ⟨(ExtendedSimplex.map f.1.1 u.1, u.2), Prod.ext rfl (f.2.outgoing (.inr k) u.1 u.2)⟩

/-- The sections of the right degree are all elements of the line. -/
def sectionsEquiv {e : ℤ} (h : e = d * X.2.degree) :
    X.2.detSections K d e ≃ₗ[K] surfaceLine K d X.2.outgoingPart :=
  LinearEquiv.ofTop _ (eq_top_iff.2 fun _ _ h' => (h' h).elim)

/-- The value of the local system in the right degree is the determinant line. -/
def valueEquiv {e : ℤ} (h : e = d * X.2.degree) :
    (detSystem K d α β).obj (op X) e ≃ₗ[K] surfaceLine K d X.2.outgoingPart := sectionsEquiv h

section Products

variable (K) (X) (d' : ℤ)

/-- The product of elements of two powers of the determinant line. -/
abbrev lineMul (d : ℤ) : surfaceLine K d X.2.outgoingPart →ₗ[K]
    surfaceLine K d' X.2.outgoingPart →ₗ[K] surfaceLine K (d + d') X.2.outgoingPart :=
  linePower.mul K d d' _ _

variable {K X d'} in
theorem lineMul_mem {e e' : ℤ} {s : surfaceLine K d X.2.outgoingPart}
    (hs : s ∈ X.2.detSections K d e) {t : surfaceLine K d' X.2.outgoingPart}
    (ht : t ∈ X.2.detSections K d' e') :
    lineMul K X d' d s t ∈ X.2.detSections K (d + d') (e + e') := fun h => by
  by_cases he : e = d * X.2.degree
  · exact (congrArg (lineMul K X d' d s) (ht fun he' => h (by rw [he, he', add_mul]))).trans
      (map_zero _)
  · exact (congrArg (fun s => lineMul K X d' d s t) (hs he)).trans
      ((congrArg (fun f : surfaceLine K d' X.2.outgoingPart →ₗ[K] _ => f t)
        (map_zero (lineMul K X d' d))).trans (LinearMap.zero_apply t))

/-- The product of sections of two powers of the determinant lines. -/
def sectionMul (d e e' : ℤ) : X.2.detSections K d e →ₗ[K]
    X.2.detSections K d' e' →ₗ[K] X.2.detSections K (d + d') (e + e') :=
  LinearMap.mk₂ K (fun s t => ⟨lineMul K X d' d s.1 t.1, lineMul_mem s.2 t.2⟩)
    (fun _ _ _ => Subtype.ext (LinearMap.map_add₂ _ _ _ _))
    (fun _ _ _ => Subtype.ext (LinearMap.map_smul₂ _ _ _ _))
    (fun _ _ _ => Subtype.ext (map_add _ _ _)) fun _ _ _ => Subtype.ext (map_smul _ _ _)

theorem bijective_lift_lineMul (d : ℤ) : Bijective (TensorProduct.lift (lineMul K X d' d)) := by
  have hb := X.2.exists_bases
  obtain ⟨m, k, ⟨b⟩, ⟨c⟩⟩ := hb
  exact linePower.bijective_lift_mul b c d d'

theorem bijective_lift_sectionMul (d : ℤ) : Bijective
    (TensorProduct.lift (sectionMul K X d' d (d * X.2.degree) (d' * X.2.degree))) :=
  bijective_lift_of_equiv (f' := lineMul K X d' d) (sectionsEquiv (K := K) (d := d) (X := X) rfl)
    (sectionsEquiv (K := K) (d := d') (X := X) rfl)
    (sectionsEquiv (K := K) (d := d + d') (X := X) (add_mul d d' X.2.degree).symm)
    (fun _ _ => rfl) (bijective_lift_lineMul K X d' d)

end Products

end StatementNotions.OpenModuli.ModuliSimplex

end
