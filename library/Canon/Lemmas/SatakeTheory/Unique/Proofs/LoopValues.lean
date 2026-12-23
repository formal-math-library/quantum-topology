import Canon.Lemmas.LanglandsSpectral.RK1.LineBundleMaps.Proofs.StackSheaves
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.PowerSheaf
import Canon.Lemmas.SatakeTheory.Unique.TorsorEndomorphisms

/-!
# Automorphisms of trivial torsors and the sheaves of representations

Let a map of a classifying stack to a prestack pull a sheaf back to that of a representation.  An
automorphism of a trivial torsor that becomes trivial in the prestack acts trivially on the
representation.

## Main results

* `SatakeTheory.twist_eq_of_map_eq_id`: the automorphism acts trivially.
* `SatakeTheory.characterValue_eq_one_of_twist`: on a character it has trivial value.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.TrivialTorsors LanglandsStatement
  LanglandsSpectral.LineBundleMaps SatakeTheory.RepValue
open LanglandsTheory (pairPushClass)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace SatakeTheory

/-- An automorphism that one functor makes trivial is made trivial by an isomorphic one. -/
theorem map_eq_id_of_iso {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D} (α : F ≅ G) {a : C}
    {h : a ⟶ a} (hF : F.map h = 𝟙 _) : G.map h = 𝟙 _ := by
  rw [← NatIso.naturality_1 α h, hF, Category.id_comp, Iso.inv_hom_id_app]

/-- The functor to the homotopy category of a diagram. -/
abbrev hoDiagram {C : Type (u + 1)} [Category.{u} C] {P : SSet.{u + 1}} (F : nerve C ⟶ P) :
    C ⥤ ((truncation 2).obj P).HomotopyCategory :=
  nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map F)

variable {k : Type u} [Field k] [CharZero k]

/-- The map of pairs of an automorphism with trivial class acts trivially on homology. -/
theorem exists_pairPushClass_eq_self {C : Type (u + 1)} [Category.{u} C]
    {F : nerve C ⟶ (singleModules k : SSet.{u + 1})} {a : C} {h : a ⟶ a}
    (hF : (hoDiagram F).map h = 𝟙 _) {X : SemifreePair k}
    (hX : SemifreePair.ofVertex (F.app _ (nerveEquiv.symm a)) = X) :
    ∃ t : X ⟶ X, SemifreePair.edge t = (F.app (op ⦋1⦌) (ComposableArrows.mk₁ h)).1 ∧
      ∀ c : X.module.toDGModule.homology 0, pairPushClass t c = c := by
  subst hX
  have e := HomotopyCategory.lift_map_homMk
    (V := (truncation 2).obj (singleModules k : SSet.{u + 1}))
    (fun v => (SemifreePair.ofVertex v).ringHomologyIn 0)
    (fun e => SemifreePair.ringHomologyMapIn 0 (SemifreePair.edgeMap (SSet.Edge.ofTruncated e)))
    (fun v => SemifreePair.ringHomologyMap_edgeMap_id v)
    (fun h => ringHomologyMap_edgeMap_comp (SSet.Edge.CompStruct.ofTruncated h))
    ((nerve.edgeMk h).map F).toTruncated
  have e' : SemifreePair.ringHomologyMapIn 0
      (SemifreePair.edgeMap ((nerve.edgeMk h).map F)) = 𝟙 _ :=
    e.symm.trans ((congrArg (singleHomologyIn k 0).map hF).trans ((singleHomologyIn k 0).map_id _))
  exact ⟨_, SemifreePair.edge_edgeMap ((nerve.edgeMk h).map F),
    fun c => congrArg (fun φ => φ.map c) e'⟩

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {Z S : Prestack k}
  {η : classifyingPoints k H ⟶ Z.obj} {ψ : Z ⟶ S} {T : (QCoh S : SSet.{u + 1}) _⦋0⦌}
  {V : FDComod.{u, u} k H}

/-- **An automorphism of a trivial torsor that becomes trivial acts trivially** on a representation
whose sheaf is pulled back. -/
theorem twist_eq_of_map_eq_id
    (hV : IsRepresentationClass η (degreeZero V) (pullbackClass ψ (sheafClass T)))
    {a : TrivialTorsors k H} {h : a ⟶ a}
    (hh : (hoDiagram (η.left ≫ Hom.points ψ)).map h = 𝟙 _) (v : V.carrier) :
    (degreeZero V).twist (pointHom h) v = (degreeZero V).toExtension a.base v := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  have := S.property.innerFibration
  have : Quasicategory S.points := quasicategory_of_innerFibration S.proj
  have := LanglandsTheory.quasicategory_singleModules (k := k)
  obtain ⟨s, x, hs, hx, hm⟩ := hV
  -- the automorphism is trivial in the dg points of the target
  obtain ⟨β⟩ := (hs.comp_right ψ).areNaturallyEquivalent.nonempty_iso_hoFunctor
  have h₁ : (hoDiagram ((s ≫ dgPointsMap ψ) ≫ pointOf S)).map h = 𝟙 _ :=
    map_eq_id_of_iso (Functor.isoWhiskerLeft nerveToHo β) hh
  let E := mapHomotopyCategory ((truncation 2).map (pointOf S))
  have : E.IsEquivalence := InfinityCat.isEquivalence_hoFunctor_map (isEquivalence_pointOf S)
  have h₂ : (hoDiagram (s ≫ dgPointsMap ψ)).map h = 𝟙 _ := 
    E.map_injective (h₁.trans (E.map_id ((hoDiagram (s ≫ dgPointsMap ψ)).obj a)).symm)
  -- and in the modules of the sheaf
  let N := mapHomotopyCategory ((truncation 2).map (sheafSingle T))
  have h₃ : (hoDiagram ((s ≫ dgPointsMap ψ) ≫ sheafSingle T)).map h = 𝟙 _ :=
    (congrArg N.map h₂).trans (N.map_id _)
  have h₄ : AreNaturallyEquivalent ((s ≫ dgPointsMap ψ) ≫ sheafSingle T)
      (singleTorsorModules V) := areNaturallyEquivalent_singleModules (by
    rw [Category.assoc, Category.assoc, sheafSingle, Subcomplex.lift_ι, singleTorsorModules,
      Subcomplex.lift_ι, ← sectionMap_pullback]
    exact CatTransfer.areNaturallyEquivalentOver_trans (isCoCartesianFibration_moduleFamilyProj k)
      (CatTransfer.areNaturallyEquivalentOver_comp_left s (areNaturallyEquivalentOver_sectionMap
        ((pullbackClass_sheafClass ψ T).symm.trans hx.symm))) hm)
  obtain ⟨γ⟩ := h₄.nonempty_iso_hoFunctor
  have h₅ : (hoDiagram (singleTorsorModules V)).map h = 𝟙 _ :=
    map_eq_id_of_iso (Functor.isoWhiskerLeft nerveToHo γ) h₃
  obtain ⟨t, ht, hc⟩ := exists_pairPushClass_eq_self h₅ (ofVertex_singleTorsorModules V a)
  rw [← valueClass_pairPushClass V ht, hc, valueClass_vectorClass]

variable {X : Type} [AddCommGroup X]

omit [CharZero k] in
/-- A character is a representation of dimension one. -/
theorem exists_isWeightLine_degreeZero (χ : X) :
    ∃ V : FDComod.{u, u} k (AddMonoidAlgebra k X), (degreeZero V).IsWeightLine χ := by
  obtain ⟨M, -, v, -, hv, hs, hc⟩ := ComoduleComplex.exists_isWeightLine (k := k) χ
  exact ⟨{ toComod := M.toComod, isFinite := ⟨{v}, by rw [Finset.coe_singleton, hs]⟩ },
    rfl, v, by simp [zeroGrading], hv, hs, hc⟩

omit [CharZero k] in
/-- An automorphism acting trivially on a character has trivial value at it. -/
theorem characterValue_eq_one_of_twist {χ : X} {V : FDComod.{u, u} k (AddMonoidAlgebra k X)}
    (hV : (degreeZero V).IsWeightLine χ) {a : TrivialTorsors k (AddMonoidAlgebra k X)} {h : a ⟶ a}
    (hh : ∀ v : V.carrier,
      (degreeZero V).twist (pointHom h) v = (degreeZero V).toExtension a.base v) :
    characterValue χ a.base h.elem = 1 := by
  obtain ⟨-, v, -, hv, hs, hc⟩ := hV
  obtain ⟨e, b, hb⟩ := exists_basis_toExtension V a.base
  have : Nontrivial V.carrier := ⟨v, 0, hv⟩
  let i : Fin (Module.finrank k V.carrier) := ⟨0, Module.finrank_pos⟩
  obtain ⟨c, hci⟩ := Submodule.mem_span_singleton.1 (hs.symm ▸ Submodule.mem_top : b i ∈ _)
  have h₁ : V.coact (b i) = b i ⊗ₜ[k] AddMonoidAlgebra.single χ (1 : k) := by
    rw [← hci, map_smul, ← TensorProduct.smul_tmul']
    exact congrArg (c • ·) hc
  have h₂ := (congrArg ((degreeZero V).evalTensor (pointHom h)) h₁).symm.trans (hh (b i))
  rw [ComoduleComplex.evalTensor_tmul, hb] at h₂
  refine Units.ext ((mul_one _).symm.trans (Eq.trans ?_ (Finsupp.single_eq_same (a := e.symm i))))
  refine Eq.trans ?_ (DFunLike.congr_fun h₂ (e.symm i))
  rw [Finsupp.smul_apply, Finsupp.single_eq_same]
  rfl

end SatakeTheory

end
