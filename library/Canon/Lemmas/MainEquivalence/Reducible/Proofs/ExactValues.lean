import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.RepresentationColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ThickColours

/-!
# Products of the values of sheaves on a classifying stack are exact in each variable

Let `f i : T ⟶ B` be finitely many maps to a classifying stack.  The product of a sheaf `A` on `T`
with the pullbacks of representations along the `f i` depends exactly on each representation.

## Main results

* `SatakeTheory.MainEquivalence.exists_tensorClass_update`: sheaves on `B`.
* `SatakeTheory.MainEquivalence.exists_exactValues`: representations.
-/

universe u

open CategoryTheory Limits Pretriangulated Simplicial Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral SatakeTheory.CoarseFunctor
  SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {T B : Prestack k} {ι : Type u} [Fintype ι]
  [DecidableEq ι] (f : ι → (T ⟶ B)) (A : qcohHo.obj (op T)) (v : ι → SheafClasses B) (i : ι)

/-- **Products of values depend exactly on each sheaf.** -/
theorem exists_tensorClass_update :
    ∃ Θ : (QCoh B : SSet.{u + 1}) ⟶ (QCoh T : SSet.{u + 1}), SSet.PreservesSmallColimits.{u} Θ ∧
      ∀ x : (QCoh B : SSet.{u + 1}) _⦋0⦌, Nonempty
        ((tensorClass (∏ j, pullbackClass (f j) (Function.update v i (sheafClass x) j))).obj A ≅
          hoObj (Θ.app _ x)) := by
  let c := sheafClass A.as.as * ∏ j ∈ Finset.univ.erase i, pullbackClass (f j) (v j)
  obtain ⟨U, hU, hc⟩ := exists_tensorClass_eq_map c
  refine ⟨underlyingPullback (f i) ≫ U, PresentableObj.preservesSmallColimits_comp
    (preservesSmallColimits_underlyingPullback_field _) hU, fun x => ?_⟩
  obtain ⟨y, hy⟩ := exists_sheafClass_eq (sheafClass A.as.as *
    ∏ j, pullbackClass (f j) (Function.update v i (sheafClass x) j))
  obtain ⟨e⟩ := nonempty_tensorClass_obj_iso hy
  obtain ⟨e'⟩ : Nonempty ((tensorClass c).obj (hoObj ((underlyingPullback (f i)).app _ x)) ≅
      hoObj y) := nonempty_tensorClass_obj_iso (by
    rw [hy, ← pullbackClass_sheafClass, mul_left_comm,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 2
    exact Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  rw [hc] at e'
  exact ⟨e ≪≫ e'.symm⟩

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {η : classifyingPoints k H ⟶ B.obj}

/-- **Products of values depend exactly on each representation.** -/
theorem exists_exactValues (hη : IsClassifyingStack k H η) :
    ∃ Φ : Comod.{u, u, u} k H ⥤ StableHomotopy (isStableCategory_qcoh T),
      (∀ S : ShortComplex (Comod.{u, u, u} k H), S.ShortExact →
        ∃ δ : Φ.obj S.X₃ ⟶ (Φ.obj S.X₁)⟦(1 : ℤ)⟧,
          Triangle.mk (Φ.map S.f) (Φ.map S.g) δ ∈ distTriang _) ∧
      (∀ J : Type u, PreservesColimitsOfShape (Discrete J) Φ) ∧
      ∀ (V : FDComod.{u, u} k H) (c : SheafClasses B), IsRepresentationClass η (degreeZero V) c →
        Nonempty ((tensorClass (∏ j, pullbackClass (f j) (Function.update v i c j))).obj A ≅
          Φ.obj V.toComod) := by
  obtain ⟨Ψ, -, -, hΨ, hc, hV⟩ := _root_.MainEquivalence.exists_representationSheaves hη
  obtain ⟨Θ, hΘ, hx⟩ := exists_tensorClass_update f A v i
  let F := StableHomotopy.map (isStableCategory_qcoh B) (isStableCategory_qcoh T) Θ
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh B)
    (hD := isStableCategory_qcoh T) hΘ
  have (J : Type u) : PreservesColimitsOfShape (Discrete J) F :=
    FurtherTheory.StableHomotopy.preservesCoproducts.{u, u + 1} (isCocomplete_qcoh _) hΘ J
  refine ⟨Ψ ⋙ F, fun S hS => ?_, fun J => ?_, fun V c h => ?_⟩
  · obtain ⟨δ, hδ⟩ := hΨ S hS
    exact ⟨_, F.map_distinguished _ hδ⟩
  · have := hc J
    infer_instance
  · obtain ⟨x, rfl⟩ := exists_sheafClass_eq c
    obtain ⟨i⟩ := hx x
    obtain ⟨j⟩ := hV V.toComod x h
    exact ⟨i ≪≫ (F.mapIso j).symm⟩

end SatakeTheory.MainEquivalence
