import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ClassifyingClass

/-!
# The homotopy class of the map of an extension classifies it

Crossed extensions up to equivalence are the pointed homotopy classes of maps of classifying spaces,
an extension standing for the class of the map that its homogeneous components form.

## Main result

* `TensorCat.exists_equiv_crossedExtensionMap`
-/

noncomputable section

namespace TensorCat

open AlgebraicTopology CategoryTheory MonoidalCategory Published5 Simplicial

universe w

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier] {G : Type (w + 2)} [Group G]

/-- **The classifying map of an extension** (`Published5.crossedExtensionMap`).  Braided `G`-crossed
extensions of `C` up to equivalence are the pointed homotopy classes of maps `BG → BPic(C)`, and `X`
stands for the class of the based maps that are homotopic to the realisation of
`crossedExtensionMap X`, the base point moving along an edge that carries the module category `C`. -/
theorem exists_equiv_crossedExtensionMap [Finite G] :
    ∃ e : Quot (fun X Y : BraidedGCrossedExtension k G C.carrier => X.IsEquivalent Y) ≃
        PointedHomotopyClasses (nerveClassifyingSpace G) (SSet.pointedRealization (picardPoint C)),
      ∀ X c, e (Quot.mk _ X) = c ↔
        ∃ (f : nerveClassifyingSpace G ⟶ SSet.pointedRealization (picardPoint C))
          (φ : (nerveClassifyingSpace G).right ⟶ (SSet.pointedRealization (picardPoint C)).right)
          (H : φ.hom.Homotopy f.right.hom) (a : (picardNerve C) _⦋1⦌),
          φ = SSet.toTop.map (crossedExtensionMap X) ∧
            (Quotient.functor PointedTopCat.homotopic).map f = c ∧
              (a.edge 0 1 (Fin.zero_le 1)).1.IsEquivalent (SemisimpleModuleCat.self C) ∧
                ∀ t, H (t, (nerveClassifyingSpace G).pt) =
                  SSet.simplexMap a (stdSimplexHomeomorphUnitInterval.symm t) := by
  obtain ⟨e, he⟩ := exists_equiv_isCrossedClassifyingClass (k := k) (C := C) (G := G)
  exact ⟨e, fun X c => (he X c).trans ⟨fun ⟨f, H, a, h⟩ => ⟨f, _, H, a, rfl, h⟩,
    fun ⟨f, _, H, a, hφ, h⟩ => by subst hφ; exact ⟨f, H, a, h⟩⟩⟩

end TensorCat

end
