/-
Cohomology and endomorphisms of shifted and twisted objects.
-/
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.ConvolutionShiftTwist

/-!
# Cohomology and endomorphisms of shifted and twisted objects

The functor `K ↦ K[s]{m}` is an equivalence.  The cohomology of `K[s]{m}` in degree `j` is that of
`K` in degree `s + j`, twisted by `m`, and the non-zero endomorphisms of `K[s]{m}` are invertible if
those of `K` are.

## Main definitions and results

* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.homologyShiftTwistIso`
* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.isGE_shiftTwist`, `isLE_shiftTwist`
* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.isIso_end_shiftTwist`
-/

open CategoryTheory Limits

noncomputable section

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open _root_.AlgebraicGeometry

open KernelCalculus

open DerivedCategory (homologyFunctor)

variable {P : Type} [Preorder P] {X : GradedRingDiagram P}

/-- The cohomology of `K[s]{m}`, naturally. -/
def homologyShiftTwistIso (s m j i : ℤ) (h : s + j = i) :
    X.shiftTwist s m ⋙ homologyFunctor X.Modules j ≅
      homologyFunctor X.Modules i ⋙ X.twist m :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ((X.twist m).mapDerivedHomologyIso j) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((homologyFunctor X.Modules 0).shiftIso s j i h) _

/-- `K[s]{m}` has no cohomology where `K` has none in the moved degree. -/
theorem isZero_homology_shiftTwist {K : DerivedCategory X.Modules} {s m j i : ℤ} (h : s + j = i)
    (hK : IsZero ((homologyFunctor X.Modules i).obj K)) :
    IsZero ((homologyFunctor X.Modules j).obj ((X.shiftTwist s m).obj K)) :=
  ((X.twist m).map_isZero hK).of_iso ((homologyShiftTwistIso s m j i h).app K)

/-- `K[s]{m}` lies in degrees at least `n - s` if `K` does in degrees at least `n`. -/
theorem isGE_shiftTwist {K : DerivedCategory X.Modules} {s n n' : ℤ} (m : ℤ) (h : s + n' = n)
    [K.IsGE n] : ((X.shiftTwist s m).obj K).IsGE n' :=
  (DerivedCategory.isGE_iff _ _).2 fun j hj =>
    isZero_homology_shiftTwist rfl (DerivedCategory.isZero_of_isGE K n (s + j) (by omega))

/-- `K[s]{m}` lies in degrees at most `n - s` if `K` does in degrees at most `n`. -/
theorem isLE_shiftTwist {K : DerivedCategory X.Modules} {s n n' : ℤ} (m : ℤ) (h : s + n' = n)
    [K.IsLE n] : ((X.shiftTwist s m).obj K).IsLE n' :=
  (DerivedCategory.isLE_iff _ _).2 fun j hj =>
    isZero_homology_shiftTwist rfl (DerivedCategory.isZero_of_isLE K n (s + j) (by omega))

instance (s m : ℤ) : (X.shiftTwist s m).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (X.shiftTwist s m) (X.shiftTwist (-s) (-m))
    (X.shiftTwistAddIso (add_neg_cancel s) (add_neg_cancel m) ≪≫ X.shiftTwistZeroIso).symm
    (X.shiftTwistAddIso (neg_add_cancel s) (neg_add_cancel m) ≪≫
      X.shiftTwistZeroIso)).isEquivalence_functor

/-- The non-zero endomorphisms of an object isomorphic to `K[s]{m}` are invertible if those of `K`
are. -/
theorem isIso_end_shiftTwist {K L : DerivedCategory X.Modules} {s m : ℤ}
    (e : L ≅ (X.shiftTwist s m).obj K) (hK : ∀ f : K ⟶ K, f ≠ 0 → IsIso f) (f : L ⟶ L)
    (hf : f ≠ 0) : IsIso f := by
  obtain ⟨g, hg⟩ := (X.shiftTwist s m).map_surjective (e.inv ≫ f ≫ e.hom)
  have : IsIso g := hK g fun hg0 => hf <| by
    rw [hg0, Functor.map_zero] at hg
    simpa using (congrArg (fun x => e.hom ≫ x ≫ e.inv) hg).symm
  have : f = e.hom ≫ (X.shiftTwist s m).map g ≫ e.inv := by
    rw [hg]
    simp
  rw [this]
  infer_instance

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram

end
