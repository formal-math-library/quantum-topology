import Canon.DerivedGeometry.DModules
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Localization
import Canon.Lemmas.LanglandsStatement.Semipurity.OpenAcyclic
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.SixOperations.RelativeDeRhamFrame
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.SixOperations.RelativeDeRhamSheafExt

/-!
# Ext out of the operators on a chart modulo some coordinate derivations

On an affine open `U` with coordinates of a scheme over a field of characteristic zero, some of the
coordinate derivations are locally a regular sequence on the right of the sheaf of differential
operators, so for every quasi-coherent module `M` on whose sections over `U` they are regular on
the left, `Ext^q(D_U / ∑ D_U ∂_l, M)` is `M(U) / ∑ ∂_l M(U)` in degree `d` and zero elsewhere. On
a product, with the derivations of the fibre, the first argument is the transfer module of the
projection.

## Main results

* `RelativeDeRham.isLocallyRightRegular_op`.
-/

noncomputable section

universe w u

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry TopologicalSpace
  Opposite

namespace SatakeTheory.RankOne.ClassicalLanglands.SixOperations.RelativeDeRham

open SatakeTheory.RankOne.ClassicalLanglands.SixOperations.RightQuotient
  SatakeTheory.RankOne.ClassicalLanglands.SixOperations.SheafRightQuotient

section Ring

variable {R D : Type u} [CommRing R] [Ring D] {S : RingCat.{u}} (h : RingCat.of D = S) {n d : ℕ}
  (Φ : DifferentialFrame R D n) (e : Fin d → Fin n)

/-- The chosen derivations commute in every ring that is the ring of the frame. -/
theorem commute_ops_of_eq (l l' : Fin d) :
    Commute (h ▸ ops Φ e l : S) (h ▸ ops Φ e l') := by
  subst h
  exact commute_ops Φ e l l'

/-- The chosen derivations are regular on the right in every ring that is the ring of the frame. -/
theorem isRightRegular_op_of_eq {e : Fin d → Fin n} (he : Function.Injective e) :
    RightQuotient.IsRightRegular fun l => (h ▸ ops Φ e l : S) := by
  subst h
  exact isRightRegular_op Φ e he

end Ring

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))
  {U : X.left.Opens} (hU : IsAffineOpen U) {n d : ℕ}

attribute [local instance] sectionsAlgebra

variable (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (e : Fin d → Fin n)

/-- The chosen coordinate derivations, as sections of the sheaf of operators. -/
abbrev chartOps : Fin d → (differentialOperatorSheaf X).obj.obj (op U) :=
  ops (differentialFrameOn X hU c) e

theorem commute_chartOps (l l' : Fin d) : Commute (chartOps X hU c e l) (chartOps X hU c e l') :=
  commute_ops_of_eq (S := (differentialOperatorSheaf X).obj.obj (op U)) rfl
    (differentialFrameOn X hU c) e l l'

/-- The chosen derivations are regular on the right near every point of the chart. -/
theorem isLocallyRightRegular_op (he : Function.Injective e) :
    IsLocallyRightRegular (differentialOperatorSheaf X) (chartOps X hU c e) :=
  fun i V hV r hr x hx => by
  obtain ⟨g, hgV, hxg⟩ := hU.exists_basicOpen_le ⟨x, hx⟩ (hV hx)
  refine ⟨X.left.basicOpen g, hgV, hxg, ?_⟩
  have h : resElts (differentialOperatorSheaf X) (chartOps X hU c e) (X.left.basicOpen_le g) =
      ops (differentialFrameBasicOpen X hU g c) e :=
    funext fun l => restrictOperators_op X hU g c (e l)
  have hr' : resRing (differentialOperatorSheaf X) hgV r *
      resElts (differentialOperatorSheaf X) (chartOps X hU c e) (X.left.basicOpen_le g) i ∈
        leftIdeal (resElts (differentialOperatorSheaf X) (chartOps X hU c e)
          (X.left.basicOpen_le g)) i := by
    have := leftIdeal_le_comap (differentialOperatorSheaf X) (chartOps X hU c e) i hV hgV hr
    refine Eq.mp (congrArg (· ∈ _) ?_) (Submodule.mem_comap.1 this)
    exact (map_mul (resRing (differentialOperatorSheaf X) hgV) r _).trans (congrArg
      (resRing (differentialOperatorSheaf X) hgV r * ·) (resRing_resRing _ hV hgV _))
  rw [h] at hr'
  rw [h]
  exact isRightRegular_op_of_eq
    (S := (differentialOperatorSheaf X).obj.obj (op (X.left.basicOpen g))) rfl
    (differentialFrameBasicOpen X hU g c) he i _ hr'

end SatakeTheory.RankOne.ClassicalLanglands.SixOperations.RelativeDeRham

end
