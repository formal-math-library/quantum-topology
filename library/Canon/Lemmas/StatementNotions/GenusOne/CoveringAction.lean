/-
The action of the quantum group of a covering group on the objects of a group.
-/
import Canon.Lemmas.StatementNotions.GenusOne.CoveringRep
import Canon.Lemmas.StatementNotions.GenusOne.RMatrixLaws

/-!
# The action of the quantum group of a covering group

Lemmas only.  The torus of the quantum group acts on the objects of `Rep_q(G)` by the form of the
braiding.  If the form is that of a covering group, then so are the action and the coproduct with
one leg on an object.

## Main results

* `StatementNotions.GenusOne.weightAction_coveringRep`: the action on an object.
* `StatementNotions.GenusOne.comulAlgHom_covering`: the coproduct.
* `StatementNotions.GenusOne.firstLeg_coveringRep`: **the coproduct with one leg on an object.**
-/

noncomputable section

open QuantumGroup TensorProduct
open Uq (latticeSpecialization)

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ M : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  {G : ReductiveDatum I Λ} {G' : ReductiveDatum I M} {q : ℂˣ} {f : Λ →+ M}
  (hC : G'.cartan = G.cartan) (hroot : ∀ i, f (G.root i) = G'.root i)
  (hcoroot : ∀ i x, G'.coroot i (f x) = G.coroot i x) (hf : Function.Injective f)
  {D : RibbonDatum G ℂ q} {D' : RibbonDatum G' ℂ q}
  (hD : ∀ x y, D'.bicharacter (f x) (f y) = D.bicharacter x y)
  {ι : latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] latticeSpecialization ℂ G'.weightDatum q}
  (hE : ∀ i, ι (latticeSpecialization.E ℂ _ q i) = latticeSpecialization.E ℂ _ q i)
  (hF : ∀ i, ι (latticeSpecialization.F ℂ _ q i) = latticeSpecialization.F ℂ _ q i)
  (hK : ∀ x, ι (latticeSpecialization.K ℂ _ q x) = latticeSpecialization.K ℂ _ q (f x))

include hD hE hF hK in
/-- **The action on an object of `Rep_q(G)`** is that of the covering group. -/
theorem weightAction_coveringRep (V : FreeLusztigRep G ℂ q)
    (u : latticeSpecialization ℂ G.weightDatum q) :
    weightAction D' (coveringRep hC hroot hcoroot hf V).obj (ι u) = weightAction D V.obj u := by
  let V' := coveringRep hC hroot hcoroot hf V
  let A : latticeSpecialization ℂ G'.weightDatum q →ₐ[ℂ] Module.End ℂ V.obj.V :=
    weightAction D' V'.obj
  refine DFunLike.congr_fun (latticeSpecialization.hom_ext (φ := A.comp ι)
    (ψ := weightAction D V.obj) (fun i => ?_) (fun i => ?_) fun x => ?_) u
  · exact (congrArg A (hE i)).trans ((weightAction_E D' V'.obj i).trans
      ((congrArg V.obj.ρ (RestrictedUq.mapSubdatum_E ..)).trans (weightAction_E D V.obj i).symm))
  · exact (congrArg A (hF i)).trans ((weightAction_F D' V'.obj i).trans
      ((congrArg V.obj.ρ (RestrictedUq.mapSubdatum_F ..)).trans (weightAction_F D V.obj i).symm))
  · refine (congrArg A (hK x)).trans ((weightAction_K D' V'.obj (f x)).trans
      (Eq.trans ?_ (weightAction_K D V.obj x).symm))
    refine V.obj.linearMap_ext fun y v hv => (V'.obj.scale_apply_of_mem _
      ((weight_coveringRep hC hroot hcoroot hf V y).ge hv)).trans ?_
    rw [hD]
    exact (V.obj.scale_apply_of_mem (fun y => (D.bicharacter x y : ℂ)) hv).symm

variable [Fact (G.IsFrobeniusOrder q)] [Fact (G'.IsFrobeniusOrder q)]

include hroot hE hF hK in
/-- The quantum groups have the same coproduct. -/
theorem comulAlgHom_covering (u : latticeSpecialization ℂ G.weightDatum q) :
    Bialgebra.comulAlgHom ℂ _ (ι u) =
      Algebra.TensorProduct.map ι ι (Bialgebra.comulAlgHom ℂ _ u) := by
  refine DFunLike.congr_fun (latticeSpecialization.hom_ext
    (φ := (Bialgebra.comulAlgHom ℂ _).comp ι)
    (ψ := (Algebra.TensorProduct.map ι ι).comp (Bialgebra.comulAlgHom ℂ _))
    (fun i => ?_) (fun i => ?_) fun x => ?_) u
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, hE, isComul_comulAlgHom.map_E,
      isComul_comulAlgHom.map_E]
    simp [hE, hK, hroot]
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, hF, isComul_comulAlgHom.map_F,
      isComul_comulAlgHom.map_F]
    simp [hF, hK, hroot]
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, hK, comulAlgHom_K, comulAlgHom_K]
    simp [hK]

include hD hE hF hK in
/-- **The coproduct with one leg on an object** is that of the covering group. -/
theorem firstLeg_coveringRep (V : FreeLusztigRep G ℂ q)
    (u : latticeSpecialization ℂ G.weightDatum q) :
    firstLeg (weightAction D' (coveringRep hC hroot hcoroot hf V).obj) (ι u) =
      secondLeg _ ι (firstLeg (weightAction D V.obj) u) := by
  let A : latticeSpecialization ℂ G'.weightDatum q →ₐ[ℂ] Module.End ℂ V.obj.V :=
    weightAction D' (coveringRep hC hroot hcoroot hf V).obj
  have hA : A.comp ι = weightAction D V.obj :=
    AlgHom.ext (weightAction_coveringRep hC hroot hcoroot hf hD hE hF hK V)
  change firstLeg A (ι u) = secondLeg (Module.End ℂ V.obj.V) ι (firstLeg (weightAction D V.obj) u)
  rw [firstLeg, firstLeg, AlgHom.comp_apply, AlgHom.comp_apply, comulAlgHom_covering hroot hE hF hK,
    ← hA]
  induction Bialgebra.comulAlgHom ℂ _ u with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => simp

end StatementNotions.GenusOne

end
