/-
Which maps of classifying spaces classify a braided crossed extension.
-/
import Canon.Lemmas.TensorCat.Picard.CrossedExtensionEquivalence
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ClassifyingClass

/-!
# Classifying classes of based maps of nerves

Let `ψ` be a based map from the nerve of `G` to the nerve of the Picard 2-group of `C`.

* `Published5.isEquivalent_crossedComponent_of_isModelled`: if an extension has a model of `ψ`, then
  `ψ` sends the loops to its components.
* `Published5.isCrossedClassifyingClass_iff_isModelled`: the class of `ψ` classifies exactly the
  extensions with a model of `ψ`.
-/

noncomputable section

namespace Published5

open AlgebraicTopology CategoryTheory MonoidalCategory Opposite Simplicial TensorCat

open BimodClass FurtherTheory GradedExtension ModuleGluingData NerveData

universe w

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier] {G : Type (w + 2)} [Group G]
  {X Y : BraidedGCrossedExtension k G C.carrier} {ψ : nerve (SingleObj G) ⟶ picardNerve C}

/-- If an extension has a model of a map of nerves, the map sends the loops to its components. -/
theorem isEquivalent_crossedComponent_of_isModelled (h : X.IsModelled ψ) (g : G) :
    ((show (picardTwoGroup k C).Simplex (Fin 2) from ψ.app (op ⦋1⦌) (ComposableArrows.mk₁
      (X₀ := SingleObj.star G) (X₁ := SingleObj.star G) g)).edge 0 1 (Fin.zero_le 1)).1.IsEquivalent
        (crossedComponent X g) := by
  obtain ⟨m⟩ := h
  have hq : ∀ u, X.gradedExtension.grading.component g ((intoTotal (m.comp g)).obj u) := fun u =>
    (m.comp_essImage g _).2 (Functor.obj_mem_essImage _ u)
  have := m.comp_full g
  have := m.comp_faithful g
  let F := componentLift (m.comp g) hq
  let M := (ofNerveData (ofMap (S := picardTwoGroup k C) ψ)).module g
  let F' : M.carrier ⥤ (crossedComponent X g).carrier := F.toFunctor
  let L : F'.LeftLinear C.carrier := F.leftLinear
  exact ⟨@SemisimpleModuleCat.moduleFunctor k _ C _ M _ F' L F.isRightExactLinear,
    @SemisimpleModuleCat.isModuleFunctor_moduleFunctor k _ C _ _ _ F' L _,
    isEquivalence_componentLift (m.comp g) hq fun x => (m.comp_essImage g x).1⟩

/-- Equivalent extensions have models of the same maps. -/
theorem isModelled_of_isEquivalent (h : X.IsEquivalent Y) (hX : X.IsModelled ψ) :
    Y.IsModelled ψ := by
  obtain ⟨e, he⟩ := (BraidedGCrossedExtension.isEquivalent_iff_exists_twistedEquiv
    (Grading.nonempty_anchor_of_isFaithful k Y.gradedExtension.grading
      Y.gradedExtension.isFaithful).some).1 h
  exact hX.elim (ModelIn.nonempty_map e he)

variable [Finite G]

variable (ψ) in
/-- Every map of nerves has a model in some crossed extension. -/
theorem exists_isModelled : ∃ Z : BraidedGCrossedExtension k G C.carrier, Z.IsModelled ψ := by
  obtain ⟨P⟩ := nonempty_model inferInstance (ofNerveData (ofMap (S := picardTwoGroup k C) ψ))
  have := P.extension.isFusion
  have := IsFusion.isIdempotentComplete (C := P.extension.total.carrier) k
  let a := (Grading.nonempty_anchor_of_isFaithful k P.extension.grading P.extension.isFaithful).some
  refine ⟨P.central.crossedExtension a, ?_⟩
  rw [BraidedGCrossedExtension.IsModelled, CentralStructure.centralStructure_crossedExtension]
  exact ⟨P.toModelIn⟩

variable (X) in
/-- **The class of a based map of nerves** classifies the extensions with a model of this map. -/
theorem isCrossedClassifyingClass_iff_isModelled
    (hψ : ψ.app (op ⦋0⦌) (ComposableArrows.mk₀ (SingleObj.star G)) = picardPoint C)
    (f : nerveClassifyingSpace G ⟶ SSet.pointedRealization (picardPoint C))
    (hf : f.right = SSet.toTop.map ψ) :
    IsCrossedClassifyingClass X ((Quotient.functor PointedTopCat.homotopic).map f) ↔
      X.IsModelled ψ := by
  have := kanComplex_picardNerve C
  have : Simple (𝟙_ C.carrier) := IsFusion.simple_unit k C.carrier
  obtain ⟨e₁, he₁⟩ := exists_classes_equiv_quot_based (C := C) (G := G)
  obtain ⟨e₂, he₂⟩ := SSet.exists_quot_equiv_pointedHomotopyClasses (B := nerve (SingleObj G))
    (ComposableArrows.mk₀ (SingleObj.star G)) (picardPoint C)
  have key (Z : BraidedGCrossedExtension k G C.carrier) (φ) (f hφ)
      (hf : f.right = SSet.toTop.map φ) (h : Z.IsModelled φ) :
      e₂ (e₁ (Quot.mk _ Z)) = (Quotient.functor PointedTopCat.homotopic).map f :=
    (congrArg e₂ (he₁ Z ⟨φ, hφ⟩ h)).trans (he₂ ⟨φ, hφ⟩ f hf)
  refine (SSet.eq_iff_exists_homotopy_along (T := X.IsModelled)
    (P := fun e => (e.edge 0 1 (Fin.zero_le 1)).1.IsEquivalent (SemisimpleModuleCat.self C))
    (fun K => .of_homotopy) (key X) X.isModelled_crossedExtensionMap
    ((exists_edge_δ_eq (picardGroupoidPresentation (C := C)) _ (picardPoint C)
      (picardTwoGroup k C).unit).imp fun _ h => ⟨h.1, h.2.1, .of_eq (congrArg _ h.2.2)⟩)
    _).symm.trans ⟨fun h => ?_, key X ψ f hψ hf⟩
  obtain ⟨Z, hZ⟩ := exists_isModelled ψ
  exact (congrArg (Quot.lift (fun Z => Z.IsModelled ψ) fun _ _ h =>
    propext ⟨isModelled_of_isEquivalent h, isModelled_of_isEquivalent h.symm⟩)
      (e₁.injective (e₂.injective (h.trans (key Z ψ f hψ hf hZ).symm)))).mpr hZ

end Published5

end
