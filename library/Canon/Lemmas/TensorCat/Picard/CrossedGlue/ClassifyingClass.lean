/-
The classification of crossed extensions by their classifying classes.
-/
import Canon.Lemmas.AlgebraicTopology.KanRealization.ClassAlongEdge
import Canon.Lemmas.FurtherNotions.GradedExtension.ChartAlongEdge
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.Classify
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.TwoGroupNerve
import Canon.Published5.CrossedExtensionMap

/-!
# Crossed extensions and their classifying classes

* `TensorCat.BraidedGCrossedExtension.isModelled_crossedExtensionMap`: an extension has a model of
  the map of nerves built from its homogeneous components.
* `TensorCat.BraidedGCrossedExtension.IsModelled.of_homotopy`: a simplicial homotopy along an edge
  that carries `C` preserves the maps of which an extension has a model.
* `TensorCat.exists_equiv_isCrossedClassifyingClass`: crossed extensions up to equivalence are the
  pointed homotopy classes of maps of classifying spaces, an extension standing for the class that
  classifies it.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory Opposite Simplicial

open BimodClass NerveData Published5 ModuleGluingData FurtherTheory

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  {G : Type (w + 2)} [Group G]

/-- The associativity isomorphisms of the components of an extension are its associators. -/
theorem GradedExtension.CentralStructure.assocIso_comparison {E : GradedExtension C G}
    (κ : E.CentralStructure) {g h l a b m : G} (ha : g * h = a) (hb : h * l = b) (hl : a * l = m)
    (hr : g * b = m) (u : (E.componentModule g).revBimod.carrier)
    (v : (E.componentModule h).revBimod.carrier) (x : (E.componentModule l).revBimod.carrier) :
    (Comparison.assocIso (κ.comparison ha) (κ.comparison hl) (κ.comparison hb)
      (κ.comparison hr)).iso u v x = ObjectProperty.isoMk _ (α_ u.obj v.obj x.obj) := by
  apply Iso.ext
  apply (intoTotal (κ.comp m)).map_injective
  have h := Comparison.map_assocMap (κ.comparison ha) (κ.comparison hl) (κ.comparison hb)
    (κ.comparison hr) u v x
  change _ ≫ 𝟙 _ ≫ u.obj ◁ 𝟙 (v.obj ⊗ x.obj) = 𝟙 _ ≫ 𝟙 (u.obj ⊗ v.obj) ▷ x.obj ≫
    (α_ u.obj v.obj x.obj).hom at h
  rw [whiskerLeft_id, id_whiskerRight, Category.comp_id, Category.id_comp, Category.id_comp] at h
  exact (Category.comp_id _).symm.trans h

variable [IsAlgClosed k] [CharZero k] [IsFusion k C.carrier]

namespace BraidedGCrossedExtension

variable {X : BraidedGCrossedExtension k G C.carrier}

variable (X) in
/-- An extension has a model of the map of nerves built from its components. -/
theorem isModelled_crossedExtensionMap : X.IsModelled (crossedExtensionMap X) := by
  have h : X.centralStructure.gluingData.toNerveData.toMap = crossedExtensionMap X := by
    ext ⟨⟨n⟩⟩ σ
    refine Simplex.ext' (fun _ _ _ => rfl) (fun _ _ => HEq.rfl) fun _ _ _ =>
      heq_of_eq (BimodClass.AssocIso.ext' fun x y z => ?_)
    exact congrArg Iso.inv (X.centralStructure.assocIso_comparison _ _ _ _ z y x)
  rw [IsModelled, ← h, ofMap_toMap]
  exact ⟨{ X.centralStructure.model with
    isFrame := X.centralStructure.isFrame_comp
    comparison := fun e => X.centralStructure.comparison e }⟩

/-- A simplicial homotopy along an edge that carries `C` preserves the maps of which an extension
has a model. -/
theorem IsModelled.of_homotopy [Finite G] {K : nerve (SingleObj G) ⊗ Δ[1] ⟶ picardNerve C}
    (h : X.IsModelled (SSet.ι₀ ≫ K))
    (hK : ((show (picardTwoGroup k C).Simplex (Fin 2) from
      K.app (op ⦋1⦌) (FurtherNotions.verticalEdge (ComposableArrows.mk₀ (SingleObj.star G)))).edge 0 1
        (Fin.zero_le _)).1.IsEquivalent (SemisimpleModuleCat.self C)) :
    X.IsModelled (SSet.ι₁ ≫ K) := by
  have key : ∀ D, D = ofMap (S := picardTwoGroup k C) (SSet.ι₀ ≫ K) →
      Nonempty ((ofNerveData D).ModelIn X.centralStructure) := by
    rintro _ rfl
    exact h
  have key' : ∀ D, D = ofMap (S := picardTwoGroup k C) (SSet.ι₁ ≫ K) →
      Nonempty ((ofNerveData D).ModelIn X.centralStructure) → X.IsModelled (SSet.ι₁ ≫ K) := by
    rintro _ rfl h
    exact h
  obtain ⟨m⟩ := key _ (FurtherNotions.GradedExtension.comap_sectL_ofMap K 0)
  refine key' _ (FurtherNotions.GradedExtension.comap_sectL_ofMap K 1)
    (nonempty_modelIn_of_cylinder ?_ m)
  exact (congrArg (fun M => M.1.IsEquivalent (SemisimpleModuleCat.self C))
    (FurtherNotions.GradedExtension.obj_vertical K (SingleObj.star G))).mpr hK

end BraidedGCrossedExtension

/-- **The classification of crossed extensions by classes of maps of classifying spaces**: crossed
extensions up to equivalence are the pointed homotopy classes, an extension standing for the class
that classifies it. -/
theorem exists_equiv_isCrossedClassifyingClass [Finite G] :
    ∃ e : Quot (fun X Y : BraidedGCrossedExtension k G C.carrier => X.IsEquivalent Y) ≃
        AlgebraicTopology.PointedHomotopyClasses (AlgebraicTopology.nerveClassifyingSpace G)
          (SSet.pointedRealization (picardPoint C)),
      ∀ X c, e (Quot.mk _ X) = c ↔ IsCrossedClassifyingClass X c := by
  have := kanComplex_picardNerve C
  have : Simple (𝟙_ C.carrier) := IsFusion.simple_unit k C.carrier
  let b : nerve (SingleObj G) _⦋0⦌ := ComposableArrows.mk₀ (SingleObj.star G)
  obtain ⟨e₁, he₁⟩ := exists_classes_equiv_quot_based (C := C) (G := G)
  obtain ⟨e₂, he₂⟩ := SSet.exists_quot_equiv_pointedHomotopyClasses (B := nerve (SingleObj G))
    (X := picardNerve C) b (picardPoint C)
  refine ⟨e₁.trans e₂, fun X => SSet.eq_iff_exists_homotopy_along (T := X.IsModelled)
    (P := fun e => (e.edge 0 1 (Fin.zero_le 1)).1.IsEquivalent (SemisimpleModuleCat.self C))
    (fun K => .of_homotopy)
    (fun ψ f hb hf hψ => (congrArg e₂ (he₁ X ⟨ψ, hb⟩ hψ)).trans (he₂ ⟨ψ, hb⟩ f hf))
    X.isModelled_crossedExtensionMap
    ((exists_edge_δ_eq (picardGroupoidPresentation (C := C)) _ (picardPoint C)
      (picardTwoGroup k C).unit).imp fun _ h => ⟨h.1, h.2.1, .of_eq (congrArg _ h.2.2)⟩)⟩

end TensorCat

end
