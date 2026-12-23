import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.DirectImageCovectors
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.SchemeImages

/-!
# Parts of crystals

A crystal on a scheme is an extension of a part that lives on a closed subset and of a part that
lives on the complement.

## Main results

* `SatakeTheory.MainEquivalence.isZero_schemeInverse`: maps that avoid the support.
* `SatakeTheory.MainEquivalence.vanishesOff_shift`: supports of shifts.
* `SatakeTheory.MainEquivalence.exists_distTriang_of_isOpen`: the extension.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  LanglandsTheory Pretriangulated SSet
open SatakeTheory.CoarseFunctor.Joint (exists_isTriangulated_inverse)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {T V : Over (Spec (CommRingCat.of k))}

/-- **Crystals have no inverse images along maps that avoid their support.** -/
theorem isZero_schemeInverse [LocallyOfFiniteType V.hom] (a : V ⟶ T) {S : Set T.left}
    (ha : Disjoint (Set.range a.left) S) {M : SchemeCrystals T} (hM : vanishesOff T S M) :
    IsZero ((schemeInverse a).obj M) := by
  rw [schemeInverse_eq]
  exact isZero_of_forall_fieldBound _ fun _ R p hp hR n _ =>
    vanishesOff_sheafPullback a hM R p hp hR (fun x _ hx => ha.le_bot ⟨⟨x, rfl⟩, hx⟩) n

variable [LocallyOfFiniteType T.hom]

/-- **Shifts of a crystal** live on the same closed subsets. -/
theorem vanishesOff_shift {S : Set T.left} (hS : IsClosed S) {M : SchemeCrystals T}
    (hM : vanishesOff T S M) (n : ℤ) :
    vanishesOff T S ((shiftFunctor (SchemeCrystals T) n).obj M) := by
  let O : T.left.Opens := ⟨Sᶜ, hS.isOpen_compl⟩
  let j : Over.mk (O.ι ≫ T.hom) ⟶ T := Over.homMk O.ι rfl
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion O.ι)
  have : LocallyOfFiniteType (Over.mk (O.ι ≫ T.hom)).hom :=
    inferInstanceAs (LocallyOfFiniteType (O.ι ≫ T.hom))
  obtain ⟨_, -⟩ := exists_isTriangulated_inverse ((Scheme.schemePoints (.of k)).map j)
  have h : IsZero ((schemeInverse j).obj M) := isZero_schemeInverse j (S := S) (by
    rw [show Set.range j.left = Sᶜ from O.range_ι]
    exact disjoint_compl_left) hM
  have h' := ((shiftFunctor _ n).map_isZero h).of_iso (((schemeInverse j).commShiftIso n).app M)
  rw [schemeInverse_eq] at h'
  exact CoarseFunctor.vanishesOff_compl_of_isZero j h' O.range_ι.symm.le

/-- **Crystals are extensions** of a part on an open subset by a part on the complement. -/
theorem exists_distTriang_of_isOpen [IsSeparated T.hom] [QuasiCompact T.hom] {O : Set T.left}
    (hO : IsOpen O) (M : SchemeCrystals T) : ∃ D ∈ distTriang (SchemeCrystals T),
      D.obj₂ = M ∧ vanishesOff T Oᶜ D.obj₁ ∧ vanishesOff T O D.obj₃ := by
  let h := isStableCategory_qcoh ((schemeDeRham k).obj T)
  have := h.quasicategory
  let _ : HasShift (hoFunctor.obj (QCoh ((schemeDeRham k).obj T) : SSet.{u + 1})) ℤ :=
    inferInstanceAs (HasShift (StableHomotopy h) ℤ)
  let _ : Preadditive (hoFunctor.obj (QCoh ((schemeDeRham k).obj T) : SSet.{u + 1})) :=
    inferInstanceAs (Preadditive (StableHomotopy h))
  have : HasZeroObject (hoFunctor.obj (QCoh ((schemeDeRham k).obj T) : SSet.{u + 1})) :=
    inferInstanceAs (HasZeroObject (StableHomotopy h))
  have (n : ℤ) : (shiftFunctor (hoFunctor.obj (QCoh ((schemeDeRham k).obj T) : SSet.{u + 1}))
      n).Additive := inferInstanceAs (shiftFunctor (StableHomotopy h) n).Additive
  let _ : Pretriangulated (hoFunctor.obj (QCoh ((schemeDeRham k).obj T) : SSet.{u + 1})) :=
    inferInstanceAs (Pretriangulated (StableHomotopy h))
  obtain ⟨D, hD, hM, h₁, h₃, -⟩ := (Kashiwara.cutOut_pointsLandingIn (X₀ := T)
    (BasedFunctor.id _) hO).exists_triangle (𝟙 ((schemeDeRham k).obj T)) (suspensionShiftIso h)
      (fun _ => Iff.rfl) M
  refine ⟨D, hD, hM, ?_, fun _ p _ _ hy d => h₃ p hy d⟩
  rw [vanishesOff, compl_compl]
  exact fun _ p _ _ hy d => h₁ p hy d

end SatakeTheory.MainEquivalence

end
