import Canon.Lemmas.SatakeTheory.Existence.Proofs.StrataTwist
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.GivenColours
import Canon.Lemmas.SatakeTheory.Unique.Lines.BaseAction

/-!
# The action of crystals on the curve on representations over one label

A crystal on the curve, as a representation over the base colour with one label, acts on a
representation over one step by the tensor product with its pullback.

## Main definitions and results

* `SatakeTheory.representationObject`: objects of the fibres in the homotopy category.
* `SatakeTheory.isAction_crystalColour`: the action.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement
  SSet
open LanglandsTheory.RanTuples (Labels)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}

/-- A representation over a colour with one cluster, in the homotopy category. -/
@[reducible] def representationObject {n : ℕ} {b : Bool} (x : (fibre (representationFamily.proj X W)
    (nerveEquiv.symm (oneColour.{u} n b)) : SSet.{u + 1}) _⦋0⦌) :
    ((truncation 2).obj (representationFamily X W)).HomotopyCategory :=
  HomotopyCategory.mk (V := (truncation 2).obj (representationFamily X W)) x.1

/-- **Crystals on the curve act** on representations over one step by tensor products. -/
theorem isAction_crystalColour
    {M : (QCoh (tuplesDeRham X (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    {V N : (QCoh (spreadPrestack X W (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (h : sheafClass N =
      pullbackClass (spreadProj X W (Labels.{u} 0)) (sheafClass M) * sheafClass V) :
    IsAction (indexFunctor (representationFamily.proj X W))
      (representationObject ((crystalColour X W 0).app _ M))
      (representationObject ((fromSpreadSheaves X W 0).app _ V))
      (representationObject ((fromSpreadSheaves X W 0).app _ N)) := by
  have := LanglandsSpectral.quasicategory_moduleBase k
  have := (LanglandsSpectral.isCoCartesianFibration_representationFamily X W).1
  have : Quasicategory (representationFamily X W) :=
    quasicategory_of_innerFibration (representationFamily.proj X W)
  let A : Fin 2 → ((Δ[0] : SSet.{u + 1}) ⟶
      (QCoh (spreadPrestack X W (Labels.{u} 0)) : SSet.{u + 1})) :=
    ![SSet.const M ≫ underlyingPullback (spreadProj X W (Labels.{u} 0)), SSet.const V]
  rw [pullbackClass_sheafClass] at h
  obtain ⟨_, _, _, hN⟩ := exists_isPointwiseTensorOf_const (K := Δ[0]) (b := SSet.const N) (a := A)
    ((Operators.isTensorOf_pair_iff (C := ⟨_, qcohProj _, isSymmetricMonoidal_qcoh _⟩)).2
      (sheafClass_eq_mul_iff.1 h))
    (Fin.forall_fin_two.2 ⟨by simp [A, SSet.const_comp], SSet.const_comp _ _⟩) (SSet.const_comp _ _)
  have hk : IsKindsMap ![false, true] (fun _ : Fin 1 => true) fun _ => some 0 :=
    ⟨by decide, by decide⟩
  obtain ⟨w, hw, hw'⟩ := exists_colours (X := X) (W := W) (n := 0) (Y := kinds ![false, true])
    (fun _ _ _ => trivial) (fun _ => Equiv.ulift.symm) (V := A) (M := fun _ _ => SSet.const M)
    (Fin.forall_fin_two.2 ⟨fun _ => rfl, fun h => nomatch h⟩)
  let z : (Δ[0] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have key : ∀ {b} {D : SSet.{u + 1}} (F : D ⟶ (fibre (representationFamily.proj X W)
      (nerveEquiv.symm (oneColour.{u} 0 b)) : SSet.{u + 1})) (v : D _⦋0⦌),
      representationObject ((SSet.const (X := Δ[0]) v ≫ F).app _ z) =
        representationObject (F.app _ v) := fun F v =>
    congrArg (fun t => representationObject (F.app (op ⦋0⦌) t)) (InfinityCat.const_app_vertex v z)
  have hi : ∀ a i : Fin 2, (positionMap (kinds.{u + 1} ![false, true]) a).index i =
      some (0 : Fin 1) ↔ i ∈ Set.range fun _ : Fin 1 => a := fun a i =>
    index_positionMap.trans ⟨fun h => ⟨0, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  let x := HomotopyCategory.mk (V := (truncation 2).obj (representationFamily X W)) (w.app _ z).1
  obtain ⟨φ₀, h₀⟩ : ∃ φ : x ⟶ representationObject ((crystalColour X W 0).app _ M),
      (indexFunctor (representationFamily.proj X W)).IsStronglyCocartesian
        (positionMap (kinds ![false, true]) (0 : Fin 2)) φ := by
    rw [← key]
    exact (hw' (f := positionMap (kinds ![false, true]) (0 : Fin 2)) (fun (_ : Fin 2) _ _ => rfl)
      (Subsingleton.strictMono fun _ : Fin 1 => (0 : Fin 2)) (hi 0) (fun _ => rfl)
      (isTensorOfSheaves_one (areNaturallyEquivalent_refl _))).exists_isStronglyCocartesian z
  obtain ⟨φ₁, h₁⟩ : ∃ φ : x ⟶ representationObject ((fromSpreadSheaves X W 0).app _ V),
      (indexFunctor (representationFamily.proj X W)).IsStronglyCocartesian
        (positionMap (kinds ![false, true]) (1 : Fin 2)) φ := by
    rw [← key]
    exact (hw (f := positionMap (kinds ![false, true]) (1 : Fin 2)) (fun (_ : Fin 2) _ _ => rfl)
      (Subsingleton.strictMono fun _ : Fin 1 => (1 : Fin 2)) (hi 1)
      (isTensorOfSheaves_one (areNaturallyEquivalent_refl _))).exists_isStronglyCocartesian z
  obtain ⟨φ₂, h₂⟩ : ∃ φ : x ⟶ representationObject ((fromSpreadSheaves X W 0).app _ N),
      (indexFunctor (representationFamily.proj X W)).IsStronglyCocartesian (kindsMap _ hk) φ := by
    rw [← key]
    exact (hw (f := kindsMap _ hk)
      (fun (_ : Fin 2) _ _ => congrArg ULift.up (Subsingleton.elim (α := Fin 1) _ _)) (i₀ := id)
      strictMono_id (fun a => ⟨fun _ => ⟨a, rfl⟩, fun _ => rfl⟩)
      hN.isTensorOfSheaves).exists_isStronglyCocartesian z
  exact ⟨hk, x, Fin.cons φ₀ (Fin.cons φ₁ finZeroElim), φ₂, Fin.forall_fin_two.2 ⟨h₀, h₁⟩, h₂⟩

end SatakeTheory

end
