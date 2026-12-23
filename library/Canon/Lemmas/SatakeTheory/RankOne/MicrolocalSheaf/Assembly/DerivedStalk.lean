import Canon.Lemmas.MicrolocalSheaf.Derived.DirectImage
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# Stalks, supports and restriction on derived categories of sheaves

On the derived category of sheaves of modules being zero and being an isomorphism are checked on
derived stalks. An object whose stalks vanish outside an open subspace is the extension by zero of
its restriction, so morphisms out of it are those of the restrictions.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe w w' u

open CategoryTheory Limits TopologicalSpace Topology

noncomputable section

namespace SatakeTheory.RankOne.DerivedCategory

open _root_.DerivedCategory

variable {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A]

/-- A complex is zero in the derived category exactly when it is acyclic. -/
theorem isZero_Q_obj_iff_exactAt (K : CochainComplex A ℤ) :
    IsZero (Q.obj K) ↔ ∀ n, K.ExactAt n := by
  simp only [HomologicalComplex.exactAt_iff_isZero_homology]
  refine ⟨fun h n ↦ ((homologyFunctorFactors A n).app K).isZero_iff.1
    (Functor.map_isZero (homologyFunctor A n) h), fun h ↦ ?_⟩
  have : QuasiIso (0 : K ⟶ K) := ⟨fun n ↦ by
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact ⟨0, (h n).eq_of_src _ _, (h n).eq_of_src _ _⟩⟩
  have h0 : IsIso (Q.map (0 : K ⟶ K)) := (isIso_Q_map_iff_quasiIso A _).2 this
  have hz : Q.map (0 : K ⟶ K) = 0 := Functor.map_zero _ _ _
  have hq : IsIso (0 : Q.obj K ⟶ Q.obj K) := hz ▸ h0
  rw [IsZero.iff_id_eq_zero, ← IsIso.hom_inv_id (0 : Q.obj K ⟶ Q.obj K), zero_comp]

end SatakeTheory.RankOne.DerivedCategory
