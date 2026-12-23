import Canon.Bridge.Proofs.CraneYetter.DouglasReutter.StateSum
import Canon.DouglasReutter.Delooping
import Canon.DouglasReutter.CanonicalState
import Canon.Lemmas.CraneYetter.Colouring

/-!
# The 10j symbols of a ribbon category

`Canon.StateSum.tenJPos`, `Canon.StateSum.tenJValue` and `Canon.StateSum.tenJAction` are written for
a ribbon category `C`, and `DouglasReutter.State.tenJ` and `DouglasReutter.State.tenJAction` for a
state of any prefusion 2-category.  The former are the latter for the delooping of `C`: a labelling
of the triangles by simple objects of `C` gives a state of the delooping, whose associator state
spaces are the spaces of morphisms of `C`, with the trace pairing, and on them the 10j symbols and
the 10j actions agree.

## Main results

* `Published3.Links.TenJSymbol.exists_state_tenJ_eq`: the symbols and the actions.
* `Published3.Links.TenJSymbol.exists_state_tenJ_eq_tenJValue`: the symbols of a 4-manifold.
-/

universe w' w v u v₁ u₁ i u₂

namespace Published3.Links.TenJSymbol

open CategoryTheory Bicategory SemistrictMonoidal MonoidalCategory PreAbstractSimplicialComplex
open DouglasReutter DouglasReutter.Delooping
open CraneYetter.Bridge (combinatorialFourManifold triangleEquiv tetrahedronEquiv fourSimplexEquiv
  simplexEquiv vertex_simplexEquiv)

variable {k : Type w'} [Field k] [IsAlgClosed k] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C]
  [Canon.IsFiniteSemisimpleSpherical k C]
  {X : Type u₂} [TopologicalSpace X] {T : TriangulationB X} (oT : T.Orientation 4) {ι : Type i}
  (J : ι → C) (f : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → ι)

/-- The morphisms at a tetrahedron `0123` whose triangles are labelled with objects, from the
composite of the labels of `023` and `012` to that of the labels of `013` and `123`, and for the
sign `false` in the other direction. -/
abbrev LabelHom (s : Bool) (κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) :
    Type v₁ :=
  cond s (J (f κ.face1) ⊗ J (f κ.face3)) (J (f κ.face2) ⊗ J (f κ.face0)) ⟶
    cond s (J (f κ.face2) ⊗ J (f κ.face0)) (J (f κ.face1) ⊗ J (f κ.face3))

omit [IsAlgClosed k] in
/-- The symbol of a 4-simplex is that of the sign of the simplex. -/
theorem tenJValue_eq (hT : Canon.SimplicialComplex.IsCombinatorialFourManifold T.complex)
    (z : ∀ s κ, LabelHom J f s κ) (η : (combinatorialFourManifold T hT oT).Simplex 4) :
    Canon.StateSum.tenJValue k J (combinatorialFourManifold T hT oT) (fun σ => f (triangleEquiv σ))
        (fun τ => z true (tetrahedronEquiv τ)) (fun τ => z false (tetrahedronEquiv τ)) η =
      if agreesWithOrder oT (fourSimplexEquiv η) then
        Canon.StateSum.tenJPos k (z true (fourSimplexEquiv η).face4)
          (z true (fourSimplexEquiv η).face2) (z true (fourSimplexEquiv η).face0)
          (z false (fourSimplexEquiv η).face3) (z false (fourSimplexEquiv η).face1)
      else
        Canon.StateSum.tenJNeg k (z true (fourSimplexEquiv η).face1)
          (z true (fourSimplexEquiv η).face3) (z false (fourSimplexEquiv η).face0)
          (z false (fourSimplexEquiv η).face2) (z false (fourSimplexEquiv η).face4) := by
  have hv : ∀ i, (simplexEquiv T 4 η).vertex i = (fourSimplexEquiv η).toFun i := fun i =>
    (vertex_simplexEquiv (T := T) η i).trans (by fin_cases i <;> rfl)
  have hP : agreesWithOrder oT (fourSimplexEquiv η) = true ↔
      oT.sign (simplexEquiv T 4 η) = 1 :=
    decide_eq_true_iff.trans ⟨fun ⟨s, hs, hs'⟩ =>
      CraneYetter.simplex_eq_of_vertex_eq (fun i => (hs i).trans (hv i).symm) ▸ hs',
      fun hs => ⟨_, hv, hs⟩⟩
  exact if_congr hP.symm rfl rfl

variable [TensorCat.IsFusion k C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : ∀ X : C, (Canon.RibbonCategory.twist X).hom = θ.hom.app X)
  {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)] {M : SemistrictMonoidal B} (h : M.IsPrefusion k)
  {P : M.PlanarPivotal} {S : Pivotal P} (hd : IsRibbonDelooping k θ S)

/-- The copairing of the state spaces of a tetrahedron is the sum of the tensor products of the
members of a basis with those of the dual family. -/
theorem copairing_one (Γ : State M T.complex.toPreAbstractSimplicialComplex)
    (κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) {ι : Type*} [Fintype ι]
    (e : Module.Basis ι k (Γ.AssocSpace true κ)) :
    Γ.copairing h S κ 1 = ∑ i, e i ⊗ₜ[k] Γ.dualFamily h S κ e i := by
  have : FiniteDimensional k (Γ.AssocSpace true κ) :=
    (h.isFiniteSemisimpleCategory _ _).finiteDimensional_hom _ _
  have := Γ.isPerfPair_pairing h S κ
  have key : coevaluation k (Γ.AssocSpace true κ) 1 = ∑ i, e i ⊗ₜ[k] e.coord i := by
    apply (TensorProduct.comm k _ _).injective
    apply (dualTensorHomEquiv k (Γ.AssocSpace true κ) (Γ.AssocSpace true κ)).injective
    refine LinearMap.ext fun v => ?_
    simp [coevaluation_apply_one, dualTensorHomEquiv, Module.Basis.sum_repr]
    simpa using (Module.Basis.ofVectorSpace k (Γ.AssocSpace true κ)).sum_repr v
  simp only [State.copairing, LinearMap.comp_apply, key, map_sum, LinearMap.lTensor_tmul]
  rfl

/-- The 10j action of a state takes its canonical associated state to the summand of the state
sum. -/
theorem tenJAction_canonicalState (Γ : State M T.complex.toPreAbstractSimplicialComplex)
    (hT : ∀ t : T.Simplex 3, Nat.card {s : T.Simplex 4 // t.1 ⊆ s.1} = 2) :
    Γ.tenJAction h S oT hT (Γ.canonicalState h S) =
      Γ.canonicalValue h S oT fun t => (hT t).le := by
  classical
  have := Fintype.ofFinite T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron
  simp only [State.canonicalState, State.totalCopairing, LinearMap.toSpanSingleton_apply, one_smul]
  rw [funext fun κ => copairing_one h Γ κ (Γ.posBasis h κ), MultilinearMap.map_sum, map_sum]
  refine (Finset.sum_congr rfl fun _ _ => Γ.tenJAction_tprod h S oT hT _ _).trans ?_
  exact (finsum_eq_sum_of_fintype _).symm

include hθ hd in
/-- For a delooping of a ribbon category and a labelling of the triangles by simple objects there is
a state whose associator state spaces are the spaces of morphisms, with the trace pairing, such that
its 10j symbols are those of the ribbon category, and so is its 10j action on the canonical
associated state. -/
theorem exists_state_tenJ_eq (hJ : ∀ t, Simple (J (f t))) :
    ∃ (Γ : State M T.complex.toPreAbstractSimplicialComplex)
      (φ : ∀ s κ, LabelHom J f s κ ≃ₗ[k] Γ.AssocSpace s κ),
      (∀ κ x y, Γ.pairing h S κ (φ false κ y) (φ true κ x) =
        Canon.StateSum.homTracePairing k _ _ x y) ∧
      (∀ ξ (z : ∀ s κ, LabelHom J f s κ),
        Γ.tenJ h S oT ξ (φ _ _ (z _ ξ.face0)) (φ _ _ (z _ ξ.face1)) (φ _ _ (z _ ξ.face2))
            (φ _ _ (z _ ξ.face3)) (φ _ _ (z _ ξ.face4)) =
          if agreesWithOrder oT ξ then
            Canon.StateSum.tenJPos k (z true ξ.face4) (z true ξ.face2) (z true ξ.face0)
              (z false ξ.face3) (z false ξ.face1)
          else
            Canon.StateSum.tenJNeg k (z true ξ.face1) (z true ξ.face3) (z false ξ.face0)
              (z false ξ.face2) (z false ξ.face4)) ∧
      ∀ (hT : Canon.SimplicialComplex.IsCombinatorialFourManifold T.complex)
        (hT' : ∀ t : T.Simplex 3, Nat.card {s : T.Simplex 4 // t.1 ⊆ s.1} = 2),
        Γ.tenJAction h S oT hT' (Γ.canonicalState h S) =
          Canon.StateSum.tenJAction k J (combinatorialFourManifold T hT oT)
            fun σ => f (triangleEquiv σ) := by
  obtain ⟨-, hB, hi, he, hC, hD, -, F, hF, hFe, -, hadd, hsmul, hτ⟩ := hd
  let _ : BraidedCategory (EndUnit M) := M.toGrayMonoid.endUnitBraided
  choose g hg using fun t => exists_heq_of_endUnit (M.tensorObj M.tensorUnit M.tensorUnit)
    M.tensorUnit (F.obj (J (f t)))
  let Γ : State M T.complex.toPreAbstractSimplicialComplex :=
    ⟨fun _ => M.tensorUnit, g, fun _ => h.isSimple_tensorUnit, fun t =>
      (simple_iff_simple_of_iso F (Iso.refl _) (hg t)).2 (hJ t)⟩
  have hY : ∀ t, HEq (Γ.hom t) ((F.obj (J (f t))).unmop : M.tensorUnit ⟶ M.tensorUnit) := hg
  let e := fun t => Iso.refl (F.obj (J (f t)))
  have hp : ∀ κ, ∃ φ : LabelHom J f true κ ≃ₗ[k] Γ.AssocSpace true κ, ∀ x,
      CellEq (φ x : (Γ.assocLabels κ).1 ⟶ (Γ.assocLabels κ).2)
        ((tensorImageIso F (e κ.face1) (e κ.face3)).inv ≫ F.map x ≫
          (tensorImageIso F (e κ.face2) (e κ.face0)).hom).unmop := fun κ =>
    exists_homLinearEquiv F hadd hsmul _ _ (assocLeft_heq (hY κ.face3) (hY κ.face1))
      (assocRight_heq (hY κ.face0) (hY κ.face2))
  have hm : ∀ κ, ∃ ψ : LabelHom J f false κ ≃ₗ[k] Γ.AssocSpace false κ, ∀ x,
      CellEq (ψ x : (Γ.assocLabels κ).2 ⟶ (Γ.assocLabels κ).1)
        ((tensorImageIso F (e κ.face2) (e κ.face0)).inv ≫ F.map x ≫
          (tensorImageIso F (e κ.face1) (e κ.face3)).hom).unmop := fun κ =>
    exists_homLinearEquiv F hadd hsmul _ _ (assocRight_heq (hY κ.face0) (hY κ.face2))
      (assocLeft_heq (hY κ.face3) (hY κ.face1))
  choose φ hφ using hp
  choose ψ hψ using hm
  refine ⟨Γ, fun s => Bool.rec ψ φ s, fun κ x y => ?_, fun ξ z => ?_, fun hT hT' => ?_⟩
  · exact endUnitEquiv_backTrace_catTrace h S hθ hi he hC hD hsmul hτ
      (tensorImageIso F (e κ.face1) (e κ.face3)) (x ≫ y)
      ((CellEq.comp (hφ κ x) (hψ κ y)).trans (CellEq.of_eq (congrArg Quiver.Hom.unmop
        (show (_ ≫ F.map x ≫ _) ≫ (_ ≫ F.map y ≫ _) = _ by
          simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]))))
  · unfold State.tenJ
    generalize agreesWithOrder oT ξ = ε
    cases ε
    · exact tenJ_false_eq h S hθ hi he hC hD hsmul hτ Γ (fun t => J (f t)) hY e ξ
        (hφ ξ.face1 _) (hφ ξ.face3 _) (hψ ξ.face0 _) (hψ ξ.face2 _) (hψ ξ.face4 _)
    · exact tenJ_true_eq h S hθ hi he hC hD hsmul hτ Γ (fun t => J (f t)) hY e ξ
        (hφ ξ.face4 _) (hφ ξ.face2 _) (hφ ξ.face0 _) (hψ ξ.face3 _) (hψ ξ.face1 _)
  · rw [tenJAction_canonicalState]
    exact action_eq_tenJAction hθ h S hi he hC hD hadd hsmul hτ hT oT J f
      (fun a => Iso.refl (F.obj (J a))) hY

include hθ hd in
/-- On a combinatorial 4-manifold the 10j symbols of this state are those of the labelling. -/
theorem exists_state_tenJ_eq_tenJValue (hJ : ∀ t, Simple (J (f t))) :
    ∃ (Γ : State M T.complex.toPreAbstractSimplicialComplex)
      (φ : ∀ s κ, LabelHom J f s κ ≃ₗ[k] Γ.AssocSpace s κ),
      ∀ (hT : Canon.SimplicialComplex.IsCombinatorialFourManifold T.complex)
        (z : ∀ s κ, LabelHom J f s κ) (η : (combinatorialFourManifold T hT oT).Simplex 4),
        Γ.tenJ h S oT (fourSimplexEquiv η) (φ _ _ (z _ (fourSimplexEquiv η).face0))
            (φ _ _ (z _ (fourSimplexEquiv η).face1)) (φ _ _ (z _ (fourSimplexEquiv η).face2))
            (φ _ _ (z _ (fourSimplexEquiv η).face3)) (φ _ _ (z _ (fourSimplexEquiv η).face4)) =
          Canon.StateSum.tenJValue k J (combinatorialFourManifold T hT oT)
            (fun σ => f (triangleEquiv σ)) (fun τ => z true (tetrahedronEquiv τ))
            (fun τ => z false (tetrahedronEquiv τ)) η := by
  obtain ⟨Γ, φ, -, hφ, -⟩ := exists_state_tenJ_eq oT J f hθ h hd hJ
  exact ⟨Γ, φ, fun hT z η => (hφ _ z).trans (tenJValue_eq oT J f hT z η).symm⟩

end Published3.Links.TenJSymbol
