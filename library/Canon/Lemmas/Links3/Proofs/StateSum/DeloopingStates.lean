import Canon.Bridge.Proofs.CraneYetter.DouglasReutter.StateSum
import Canon.DouglasReutter.Delooping
import Canon.Published3.DouglasReutter.StateFactor

/-!
# The states of a ribbon category in the state sum of Douglas and Reutter

`Canon.StateSum.PosAssociatorSpace` and `Canon.StateSum.stateFactor` are written for labellings of
the triangles of a 4-manifold by simple objects of a ribbon fusion category,
`DouglasReutter.State.AssocSpace` and `Published3.stateFactor` for the states of any prefusion
2-category. For the delooping of the category the spaces agree, and the normalised 10j action
`Published3.stateFactor` is the product of `Canon.StateSum.stateFactor` and the 10j action.

## Main result

* `Published3.Links.DeloopingStates.exists_state_eq`: the state of a labelling, with its associator
  state spaces and its normalisation factor.
-/

universe w' w v u v₁ u₁ i u₂

namespace Published3.Links.DeloopingStates

open CategoryTheory Bicategory SemistrictMonoidal MonoidalCategory PreAbstractSimplicialComplex
open DouglasReutter DouglasReutter.Delooping
open CraneYetter.Bridge (combinatorialFourManifold triangleEquiv tetrahedronEquiv edgeEquiv)

variable {k : Type w'} [Field k] [IsAlgClosed k] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C]
  [Canon.IsFiniteSemisimpleSpherical k C] [TensorCat.IsFusion k C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : ∀ X : C, (Canon.RibbonCategory.twist X).hom = θ.hom.app X)
  {ι : Type i} [Fintype ι] (J : ι → C) [∀ a, Simple (J a)]
  (hJ : Function.Bijective fun a => TensorCat.SimpleClass.mk (J a))

include hθ hJ in
omit [IsAlgClosed k] [TensorCat.IsFusion k C] in
/-- The sum of the squares of the dimensions of the simple objects, for any representatives. -/
theorem familyDimension_eq :
    Canon.StateSum.familyDimension k J = TensorCat.premodularDimAux k θ := by
  rw [TensorCat.premodularDimAux, Canon.StateSum.familyDimension, ← finsum_eq_sum_of_fintype]
  refine finsum_eq_of_bijective _ hJ fun a => ?_
  obtain ⟨e⟩ : Nonempty ((TensorCat.SimpleClass.mk (J a)).out ≅ J a) :=
    Quotient.exact (Quotient.out_eq (TensorCat.SimpleClass.mk (J a)))
  rw [CraneYetter.Bridge.qdim_eq_ribbonScalarDim (k := k) hθ,
    TensorCat.ribbonScalarDim_eq_of_iso k θ e]

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)] {M : SemistrictMonoidal B} (h : M.IsPrefusion k)
  {P : M.PlanarPivotal} {S : Pivotal P} (hd : IsRibbonDelooping k θ S)
  {X : Type u₂} [TopologicalSpace X] {T : TriangulationB X} (oT : T.Orientation 4)
  (hT : Canon.SimplicialComplex.IsCombinatorialFourManifold T.complex)

include hθ hJ hd in
/-- **States of a delooping.** Let `J` be a family of representatives of the simple objects of a
ribbon fusion category. A labelling `f` of the triangles of an oriented triangulated 4-manifold by
the members of `J` gives a state of the delooping of the category. The positive and the negative
associator state spaces of the state are the spaces `PosAssociatorSpace` and `NegAssociatorSpace` of
the labelling, with the same pairing, and its normalised 10j action is its 10j action multiplied by
`Canon.StateSum.stateFactor` of the labelling. -/
theorem exists_state_eq (f : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → ι) :
    let N := combinatorialFourManifold T hT oT
    let l := fun σ : N.Simplex 2 => f (triangleEquiv σ)
    ∃ Γ : State M T.complex.toPreAbstractSimplicialComplex,
      (∃ (φ : ∀ τ, Canon.StateSum.PosAssociatorSpace J N l τ ≃ₗ[k]
            Γ.AssocSpace true (tetrahedronEquiv τ))
          (ψ : ∀ τ, Canon.StateSum.NegAssociatorSpace J N l τ ≃ₗ[k]
            Γ.AssocSpace false (tetrahedronEquiv τ)),
        ∀ τ x y, Γ.pairing h S (tetrahedronEquiv τ) (ψ τ y) (φ τ x) =
          Canon.StateSum.homTracePairing k _ _ x y) ∧
      ∀ E hf, stateFactor h S Γ oT hf =
        Canon.StateSum.stateFactor k J N l E * Γ.canonicalValue h S oT hf := by
  obtain ⟨hr, hB, hi, he, hC, hD, -, F, hF, hFe, -, hadd, hsmul, hτ⟩ := hd
  let _ : BraidedCategory (EndUnit M) := M.toGrayMonoid.endUnitBraided
  choose g hg using fun t => exists_heq_of_endUnit (M.tensorObj M.tensorUnit M.tensorUnit)
    M.tensorUnit (F.obj (J (f t)))
  let Γ : State M T.complex.toPreAbstractSimplicialComplex :=
    ⟨fun _ => M.tensorUnit, g, fun _ => h.isSimple_tensorUnit, fun t =>
      (simple_iff_simple_of_iso F (Iso.refl _) (hg t)).2 inferInstance⟩
  have hY : ∀ t, HEq (Γ.hom t) ((F.obj (J (f t))).unmop : M.tensorUnit ⟶ M.tensorUnit) := hg
  let e := fun t => Iso.refl (F.obj (J (f t)))
  refine ⟨Γ, ?_, fun E hf => congrArg (· * Γ.canonicalValue h S oT hf) ?_⟩
  · have hp : ∀ κ, ∃ φ : (J (f κ.face1) ⊗ J (f κ.face3) ⟶ J (f κ.face2) ⊗ J (f κ.face0)) ≃ₗ[k]
        Γ.AssocSpace true κ, ∀ x, CellEq (φ x : (Γ.assocLabels κ).1 ⟶ (Γ.assocLabels κ).2)
          ((tensorImageIso F (e κ.face1) (e κ.face3)).inv ≫ F.map x ≫
            (tensorImageIso F (e κ.face2) (e κ.face0)).hom).unmop := fun κ =>
      exists_homLinearEquiv F hadd hsmul _ _ (assocLeft_heq (hY κ.face3) (hY κ.face1))
        (assocRight_heq (hY κ.face0) (hY κ.face2))
    have hm : ∀ κ, ∃ ψ : (J (f κ.face2) ⊗ J (f κ.face0) ⟶ J (f κ.face1) ⊗ J (f κ.face3)) ≃ₗ[k]
        Γ.AssocSpace false κ, ∀ x, CellEq (ψ x : (Γ.assocLabels κ).2 ⟶ (Γ.assocLabels κ).1)
          ((tensorImageIso F (e κ.face2) (e κ.face0)).inv ≫ F.map x ≫
            (tensorImageIso F (e κ.face1) (e κ.face3)).hom).unmop := fun κ =>
      exists_homLinearEquiv F hadd hsmul _ _ (assocRight_heq (hY κ.face0) (hY κ.face2))
        (assocLeft_heq (hY κ.face3) (hY κ.face1))
    choose φ hφ using hp
    choose ψ hψ using hm
    have hpair : ∀ κ x y, Γ.pairing h S κ (ψ κ y) (φ κ x) =
        Canon.StateSum.homTracePairing k _ _ x y := fun κ x y =>
      endUnitEquiv_backTrace_catTrace h S hθ hi he hC hD hsmul hτ
        (tensorImageIso F (e κ.face1) (e κ.face3)) (x ≫ y)
        ((CellEq.comp (hφ κ x) (hψ κ y)).trans (CellEq.of_eq (congrArg Quiver.Hom.unmop
          (show (_ ≫ F.map x ≫ _) ≫ (_ ≫ F.map y ≫ _) = _ by
            simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]))))
    exact ⟨fun τ => φ (tetrahedronEquiv τ), fun τ => ψ (tetrahedronEquiv τ),
      fun τ => hpair (tetrahedronEquiv τ)⟩
  · change (Bicategory.dim B k)⁻¹ ^ T.numVertices *
        (∏ᶠ a, (h.simpleDim S ⟨Γ.obj a, Γ.isSimple_obj a⟩)⁻¹) * ∏ᶠ t, h.dim S (Γ.hom t) = _
    simp only [Canon.StateSum.stateFactor,
      dim_eq_inv_premodularDimAux h S hi he hC hD hsmul hτ hr,
      simpleDim_eq_premodularDimAux h S hi he hC hD hsmul hτ hr,
      dim_eq_ribbonScalarDim h S hi he hC hD hsmul hτ (e _) (hY _),
      ← CraneYetter.Bridge.qdim_eq_ribbonScalarDim (k := k) hθ, familyDimension_eq hθ J hJ]
    rw [← finprod_comp_equiv edgeEquiv, finprod_eq_prod_of_fintype,
      ← finprod_comp_equiv triangleEquiv, finprod_eq_prod_of_fintype]
    simp only [show ∀ A : Unit, Canon.qdim k (C := C)
      (letI := Canon.deloopingTwoCategory C; (𝟙 A : A ⟶ A)) = 1 from fun _ =>
        Canon.qdim_tensorUnit]
    simp [Canon.StateSum.card_simplex_zero]
    rfl

end Published3.Links.DeloopingStates
