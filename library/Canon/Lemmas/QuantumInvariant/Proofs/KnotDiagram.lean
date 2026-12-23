/-
The quantum invariant of a knot computed from its diagrams in the ribbon category of modules.
-/
import Canon.Lemmas.QuantumInvariant.Proofs.DiagramValue
import Canon.Lemmas.Tilting.Ribbon.Braided

/-!
# The quantum invariant of a knot from a diagram

The finite-dimensional modules of type 1 of a quantum group are a ribbon category, with the R-matrix
as braiding, and the value of a diagram in this category, deframed, is the quantum invariant of its
knot.

## Main results

* `QuantumInvariant.exists_isRibbon_isKnotValue_iff`
-/

noncomputable section

universe v u

open CategoryTheory MonoidalCategory TensorCat ReshetikhinTuraev QuantumGroup RestrictedUq
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open Canon (SlicedTangle)
open Canon.SlicedTangle (NoCoupon)
open Published3.Links (CouponName slicedTangleEquiv)
open scoped Manifold

namespace QuantumInvariant

variable {I : Type v} [Fintype I] [DecidableEq I] {C : CartanDatum I} [Fact C.IsFiniteType]
  {k : Type u} [Field k] [Algebra ℚ k] {s : kˣ}

local instance {κ : Type*} : IsEmpty (CouponName (NoCoupon κ)) := ⟨fun k => k.2.2.elim⟩

/-- **The quantum invariant of a knot is the value of every diagram, deframed.**  The modules of
type 1 of a quantum group are a ribbon category in which the braiding is the R-matrix, followed by
the exchange of the factors, and for which the following holds.  Let `T` be a diagram of a knot `κ`,
of writhe `w`, and let `V` be an irreducible module with a highest weight vector of weight `wt`. The
quantum invariant of `κ` is the value of `T`, with `V` on the strand, times `q ^ (-c w / 2)`, where
`c` is the quadratic Casimir number of `V`. -/
theorem exists_isRibbon_isKnotValue_iff (hs : ¬ IsOfFinOrder s) {w₀ : List I}
    (hw₀ : C.IsLongestWord w₀) :
    ∃ (_ : BraidedCategory (typeOne C (s ^ C.index)).FullSubcategory)
      (θ : 𝟭 (typeOne C (s ^ C.index)).FullSubcategory ≅ 𝟭 _),
      IsRibbon θ ∧ (∀ X Y : (typeOne C (s ^ C.index)).FullSubcategory,
        (β_ X Y).hom.hom.1 = braiding C s X.obj.ρ Y.obj.ρ w₀) ∧
      ∀ (κ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (G : Canon.SpatialFramedLink)
        (a : Fin 1 ≃ Fin G.numComponents)
        (T : SlicedTangle (Fin G.numComponents) (NoCoupon (Fin G.numComponents)) [] [])
        (wt : I → ℤ) (V : (typeOne C (s ^ C.index)).FullSubcategory) (x : k),
        κ.IsotopicB (Knot.Link.ofPeriodOne G.toLink a) → T.IsNumberedDiagram →
        (∃ v : V.obj.V, v ≠ 0 ∧ v ∈ weightSpace V.obj.ρ wt ∧
          ∀ j, V.obj.ρ (E (RootDatum.rootLattice C) k (s ^ C.index) j 1) v = 0) →
        (∀ p : Submodule k V.obj.V, (∀ x, ∀ y ∈ p, V.obj.ρ x y ∈ p) → p = ⊥ ∨ p = ⊤) →
        (IsKnotValue C s wt κ x ↔ x = IsKnotValue.deframe C s wt (slicedTangleEquiv T).writhe
          (endScalar k ((slicedTangleEquiv T).linkValue θ fun _ => V))) := by
  let P := typeOne C (s ^ C.index)
  let b := braidedCategoryOfIsLongestWord C s P (fun _ h => h) hw₀
  have hθ := isRibbon_pivotalTwist C s P (fun _ h => h) hw₀
  refine ⟨b, pivotalTwist _ pivotalIso pivotalIso_naturality, hθ, fun _ _ => rfl,
    fun κ G a T wt V x hκ hT hV hirr => ?_⟩
  exact isKnotValue_iff_eq_linkValue hθ hs hw₀ (fun _ _ => rfl)
    (pivotalTwist_hom_app_hom_val C s P w₀ fun _ => rfl) hT hκ V ⟨hV, hirr⟩ x

end QuantumInvariant

end
