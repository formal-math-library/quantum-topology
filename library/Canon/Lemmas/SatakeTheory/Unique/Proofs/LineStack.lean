import Canon.Bridge.Proofs.InfinityCat.IndCompletion.Invariance
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.UniversalMapFullyFaithful
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Exists
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.LanglandsSpectral.RK1.LineBundleMaps.Proofs.SingleModuleStack
import Canon.Lemmas.SatakeTheory.Unique.Proofs.LoopValues
import Canon.Lemmas.SatakeTheory.Unique.Proofs.TorsorCocycles
import Canon.Lemmas.SatakeTheory.Unique.Proofs.WeightClasses

/-!
# The stack of single modules and the classifying stack of the multiplicative group

The map from a classifying stack of the multiplicative group to the stack of single modules that
pulls the tautological sheaf back to the character of weight one is fully faithful on the trivial
torsors.

## Main results

* `SatakeTheory.exists_edge_of_weightClass`: the trivial torsor goes to the component of the free
  module.
* `SatakeTheory.exists_lineStack`: the stack, its tautological sheaf and the map.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral.LineBundleMaps

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] DivisionRing.toRatAlgebra

/-- The class of weight one at the trivial torsor is trivial: a map that pulls a tautological sheaf
back to a character carries the trivial torsor to the points where the sheaf is trivial. -/
theorem exists_edge_of_weightClass {X : Type} [AddCommGroup X] {Z : Prestack k}
    {η : classifyingPoints k (AddMonoidAlgebra k X) ⟶ Z.obj}
    (hη : IsClassifyingStack k (AddMonoidAlgebra k X) η) {S : Prestack k}
    {T : (QCoh S : SSet.{u + 1}) _⦋0⦌}
    (hT : ∀ {Y : Prestack k} (ψ ψ' : Y ⟶ S),
      pullbackClass ψ (sheafClass T) = pullbackClass ψ' (sheafClass T) →
        AreNaturallyEquivalentOver S.proj (Hom.points ψ) (Hom.points ψ'))
    {τ : point k ⟶ S} (hτ : pullbackClass τ (sheafClass T) = 1) {ψ : Z ⟶ S} {χ : X}
    (hψ : ∀ M : ComoduleComplex k _, M.IsWeightLine χ →
      IsRepresentationClass η M (pullbackClass ψ (sheafClass T))) (y : (point k).points _⦋0⦌) :
    Nonempty (Edge (torsorVertex _ (η ≫ ψ.hom)) ((Hom.points τ).app (op ⦋0⦌) y)) := by
  have := animatedAlgebras.quasicategory k
  have := S.property.innerFibration
  have : Quasicategory S.points := quasicategory_of_innerFibration S.proj
  let φ : X →+ PUnit.{1} := 0
  obtain ⟨Z', η', -, hη', -⟩ := exists_classifyingStack_point k (AddMonoidAlgebra k PUnit.{1})
    (isEquivalence_toAnimated k)
  obtain ⟨f₀, hf⟩ := SSet.IsLocalAlong.exists_comp_areNaturallyEquivalentOver
    (hη'.2.2 Z.obj Z.property hη.2.1) Z.property
    (classifyingPointsMap (AddMonoidAlgebra.mapDomainBialgHom k φ) ≫ η)
  let f : Z' ⟶ Z := ObjectProperty.homMk f₀
  obtain ⟨E, hE⟩ := exists_weightClass hη'
  have h₁ : pullbackClass (f ≫ ψ) (sheafClass T) = 1 := by
    rw [← pullbackClass_pullbackClass]
    exact (pullbackClass_weightClass φ hη' hf hψ (hE (φ χ))).trans (map_one E)
  have h₂ : pullbackClass (toPoint Z' ≫ τ) (sheafClass T) = 1 := by
    rw [← pullbackClass_pullbackClass, hτ, map_one]
  obtain ⟨a, -⟩ := (hT _ _ (h₁.trans h₂.symm)).areNaturallyEquivalent.exists_edge
    (torsorVertex _ η')
  have := Z.property.innerFibration
  have : Quasicategory Z.points := quasicategory_of_innerFibration Z.proj
  obtain ⟨b, -⟩ := hf.areNaturallyEquivalent.symm.exists_edge (trivialTorsor k _)
  have hb : ((classifyingPointsMap (AddMonoidAlgebra.mapDomainBialgHom k φ)).left ≫ η.left).app
      (op ⦋0⦌) (trivialTorsor k _) = torsorVertex _ η :=
    congrArg (η.left.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  have hi : IsStronglyInitial (X := (animatedAlgebras k : SSet.{u + 1}))
      ((Hom.points (toPoint Z')).app (op ⦋0⦌) (torsorVertex _ η')) := by
    refine (congrArg IsStronglyInitial ?_).mpr (isStronglyInitial_ofAlgebraFunctor_ground k)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η') (op ⦋0⦌)) _).trans ?_
    exact congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  obtain ⟨c⟩ := hi.nonempty_edge y
  let b' : Edge (torsorVertex _ (η ≫ ψ.hom)) _ := (b.ofEq hb rfl).map (Hom.points ψ)
  let c' := c.map (Hom.points τ)
  obtain ⟨d, -⟩ := InfinityCat.exists_compStruct b' a
  exact ⟨(InfinityCat.exists_compStruct d c').choose⟩

/-- **The stack of single modules**: sheaves are pulled back from a tautological sheaf by unique
maps, and that of the character of weight one of the multiplicative group is fully faithful on the
trivial torsors. -/
theorem exists_lineStack [IsAlgClosed k] {Z : Prestack k}
    {η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
    (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η) {c₁ : SheafClasses Z}
    (hc₁ : ∀ M : ComoduleComplex k _, M.IsWeightLine (1 : ℤ) → IsRepresentationClass η M c₁) :
    ∃ (S : Prestack k) (T : (QCoh S : SSet.{u + 1}) _⦋0⦌), IsDerivedStack S.obj ∧
      (∀ {Y : Prestack k} (c : SheafClasses Y), ∃ ψ : Y ⟶ S, pullbackClass ψ (sheafClass T) = c) ∧
      (∀ {Y : Prestack k} (ψ ψ' : Y ⟶ S),
        pullbackClass ψ (sheafClass T) = pullbackClass ψ' (sheafClass T) ↔
          AreNaturallyEquivalentOver S.proj (Hom.points ψ) (Hom.points ψ')) ∧
      ∃ (τ : point k ⟶ S) (ψ : Z ⟶ S), pullbackClass τ (sheafClass T) = 1 ∧
        pullbackClass ψ (sheafClass T) = c₁ ∧
        InfinityCat.IsFullyFaithful (η ≫ ψ.hom).left ∧ ∀ y, (Hom.points τ).app (op ⦋0⦌) y ∈
          componentSet S.obj (torsorVertex _ (η ≫ ψ.hom)) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨S₀, ηS, Φ, hS, hΦ, hΦp, hloops, e₀, he₀⟩ := exists_singleModuleStack_loops k
  let S : Prestack k := ⟨S₀, hS.1⟩
  have := S.property.innerFibration
  have : Quasicategory S.points := quasicategory_of_innerFibration S.proj
  obtain ⟨T, hsurj, hiff, τ, hτ, g, e₁, he₁⟩ := exists_tautologicalSheaf (S := S) hΦ hΦp
  obtain ⟨ψ, hψ⟩ := hsurj c₁
  have hηS : InfinityCat.IsFullyFaithful ηS.left :=
    isFullyFaithful_of_hasUniversalLoops ηS (isEquivalence_toAnimated k) hS.1 hloops
  have hedge := exists_edge_of_weightClass hη (fun ψ ψ' => (hiff ψ ψ').1) hτ (ψ := ψ) (χ := (1 : ℤ))
    (hψ ▸ hc₁)
  refine ⟨S, T, hS, hsurj, hiff, τ, ψ, hτ, hψ, ?_, hedge⟩
  let P := (ClassicalPrestack.classifying (affineGroupFunctor k (AddMonoidAlgebra k ℤ))).p
  let κ := (η ≫ ψ.hom).left
  have hκ : κ ≫ S.proj = nerveMap P ≫ animatedAlgebras.ofAlgebraFunctor k := Over.w (η ≫ ψ.hom)
  -- the trivial torsors go to the component of the free module
  have hx : ∀ x, κ.app (op ⦋0⦌) x ∈ componentSet S₀ (torsorVertex _ ηS) := fun x => by
    obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
    obtain ⟨β⟩ := hedge g
    have hi : ∀ {ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ S₀},
        IsStronglyInitial (S₀.hom.app (op ⦋0⦌) (torsorVertex _ ζ)) := fun {ζ} => by
      refine (congrArg IsStronglyInitial ?_).mpr (isStronglyInitial_ofAlgebraFunctor_ground k)
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w ζ) (op ⦋0⦌)) _).trans ?_
      exact congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌))
        (ComposableArrows.ext₀ rfl)
    obtain ⟨I₀⟩ := he₀.nonempty_invStruct
    obtain ⟨I₁⟩ := he₁.nonempty_invStruct
    have hg : IsStronglyInitial (S₀.hom.app (op ⦋0⦌) ((Hom.points τ).app (op ⦋0⦌) g)) :=
      (hi.of_invStruct (I₀.map S₀.hom)).of_invStruct (I₁.map S₀.hom)
    obtain ⟨β', -⟩ := (InfinityCat.isInvertibleEdge_iff_edge β).2 (hS.1.isInvertibleEdge_of_map
      ((InfinityCat.isInvertibleEdge_iff_edge _).1 (hi.isInvertibleEdge hg (β.map S₀.hom))))
    let m : (Translation.torsor (.of k k) : TrivialTorsors k (AddMonoidAlgebra k ℤ)) ⟶ a :=
      ⟨CommAlgCat.ofHom (Algebra.ofId k _), 1, rfl⟩
    let μ : Edge (torsorVertex _ (η ≫ ψ.hom)) (κ.app (op ⦋0⦌) (nerveEquiv.symm a)) :=
      ((nerve.edgeMk m).map κ).ofEq (congrArg (κ.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)) rfl
    obtain ⟨d₁, -⟩ := InfinityCat.exists_compStruct e₀ e₁
    obtain ⟨d₂, -⟩ := InfinityCat.exists_compStruct d₁ β'
    exact ⟨(InfinityCat.exists_compStruct d₂ μ).choose⟩
  obtain ⟨c, hc, h⟩ := exists_torsorFunctor (D := P) hS.1 hηS hκ hx
  obtain ⟨V, hV⟩ := exists_isWeightLine_degreeZero (k := k) (1 : ℤ)
  obtain ⟨α⟩ := h.areNaturallyEquivalent.nonempty_iso_hoFunctor
  have hb := bijective_map_of_torsorLoop hc fun g hg => by
    have h₁ : (hoDiagram (nerveMap c ≫ ηS.left)).map (torsorLoop (CommAlgCat.of k k) g) = 𝟙 _ :=
      map_eq_id_of_iso (eqToIso (comp_nerveToHo_map c ηS.left))
        ((congrArg (hoDiagram ηS.left).map hg).trans ((hoDiagram ηS.left).map_id _))
    have h₂ : (hoDiagram κ).map (torsorLoop (CommAlgCat.of k k) g) = 𝟙 _ :=
      map_eq_id_of_iso (Functor.isoWhiskerLeft nerveToHo α) h₁
    exact characterValue_one_injective ((characterValue_eq_one_of_twist hV
      (twist_eq_of_map_eq_id (hψ ▸ hc₁ _ hV) h₂)).trans (map_one _).symm)
  have : Quasicategory (classifyingPoints k (AddMonoidAlgebra k ℤ)).left :=
    inferInstanceAs (Quasicategory (nerve (TrivialTorsors k (AddMonoidAlgebra k ℤ))))
  exact InfinityCat.IsFullyFaithful.of_areNaturallyEquivalent (isFullyFaithful_iff.2 fun x y =>
    isHomotopyEquivalence_mapSpaceMap_comp
      (isFullyFaithful_iff.1 (isFullyFaithful_nerveMap_of_bijective c hb) x y)
      (isFullyFaithful_iff.1 hηS _ _)) h.areNaturallyEquivalent

end SatakeTheory

end
