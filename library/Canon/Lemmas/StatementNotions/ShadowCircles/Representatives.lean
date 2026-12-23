/-
The weight of a colouring of a shadow and the representatives of the simple objects.
-/
import Canon.Lemmas.StatementNotions.ShadowCircles.Weight
import Canon.Lemmas.TensorCat.RibbonScalarDim

/-!
# The representatives of the colours of a shadow

## Main results

* `StatementNotions.ShadowCircles.shadowWeight_eq_of_representatives`: the weight of a colouring is
  the same for all objects that represent the classes of simple objects.
-/

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

namespace StatementNotions.ShadowCircles

open Geometry Geometry.SimplicialComplex FurtherTheory FurtherTheory.ShadowFrames

universe w v u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {r : TensorCat.SimpleClass C → k}

/-- **The representatives of the simple objects do not matter** for the weight of a colouring: with
an object `V a` of each class `a` of simple objects in the place of the chosen one, the formula
gives the same number. -/
theorem shadowWeight_eq_of_representatives (hT : T.faces.Finite)
    (hX : IsClosedPLSimplePolyhedron T.space) (hC : IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (hr : ∀ a, r a ^ 2 = twistScalar k θ a.out)
    (hr' : haveI := hC.1.1; ∀ a, r (TensorCat.SimpleClass.dual k a) = r a)
    (ε : T.RegionOrientation) (F : T.GermFrame) (g : Regions T.space → ℤ)
    (φ : Regions T.space → TensorCat.SimpleClass C) (hs : KeepsSheets T)
    (V : TensorCat.SimpleClass C → C) (hV : ∀ a, Nonempty (a.out ≅ V a)) :
    haveI := hC.1.1
    shadowWeight hC r ε F g φ =
      (∏ᶠ Y, ribbonScalarDim k θ (V (φ Y)) ^ regionEuler T Y.1 * r (φ Y) ^ g Y) *
        arcContraction k hC.1.2 V r ε F (faceColour φ (TensorCat.SimpleClass.unit k C)) *
          ∏ᶠ c : {c // ∃ w, OnCircleEdge T w ∧ c = singularComponent T w},
            (circleDim k V ε F (faceColour φ (TensorCat.SimpleClass.unit k C)) c.1 : k) := by
  have := hC.1.1
  rw [shadowWeight_eq hT hX hC hS hr hr' _ _ _ _ hs]
  obtain ⟨_, rfl⟩ := hC.1.1.abelian
  have := hC.1.1.monoidalPreadditiveB
  have : MonoidalLinear k C := hC.1.1.monoidalLinear
  have h := twist_eq_and_root_ne_zero hS hr
  have hc := fun u s t => (colours_faceColour φ (TensorCat.SimpleClass.unit k C)).eq_of_sameCorner
    hT hX (u := u) (s := s) (t := t)
  have hb := fun w x => SimpleComplex.ncard_branches hT hX (w := w) (x := x)
  have hθ : ∀ a, θ.hom.app (V a) = r a ^ 2 • 𝟙 (V a) := fun a => by
    obtain ⟨e⟩ := hV a
    have := θ.hom.naturality e.hom
    rw [← cancel_epi e.hom]
    simpa [(h a).1] using this.trans (by simp [(h a).1])
  rw [mul_assoc, ← contraction_eq_mul_finprod hC.1.2 hθ (fun a => (h a).2) hT hb hc F hs,
    FurtherTheory.contraction_eq]
  congr 1
  · exact finprod_congr fun Y => by rw [ribbonScalarDim_eq_of_iso k θ (hV (φ Y)).some]
  · exact (vertexEdgeFactor_eq_of_iso hC.1.2.1 hT hb hc hc fun w x y _ =>
      ⟨rfl, by rw [decide_eq_true rfl]; exact hV _⟩).symm

end StatementNotions.ShadowCircles

end
