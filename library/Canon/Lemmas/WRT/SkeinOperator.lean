/-
The operators of the skeins of a Heegaard surface on the space of the Heegaard splitting form a
representation of the skein algebra.
-/
import Canon.WRT.BHMVSpace
import Canon.Lemmas.WRT.HeegaardCollar
import Canon.Lemmas.Skein.Algebra

/-!
# The operators of the skeins of a Heegaard surface

Let `s` be a Heegaard splitting of the 3-sphere along a surface `F`, with its two-sided collar.
The skeins of the thickened surface act on the skein module of the first handlebody through the
collar (`WRT.BHMVSpace.collarAction`), and the operators they induce on the quotient by the
kernel of the Hopf pairing are the `WRT.skeinOperator s R A x`.

* `WRT.HeegaardSplitting.isUnionPairing_hopfPairing`,
  `WRT.HeegaardSplitting.isCollarAction_collarAction`: the Hopf pairing and the action through
  the collar have their defining values on framed links.
* `WRT.HeegaardSplitting.collarAction_one`, `WRT.HeegaardSplitting.collarAction_mul`: the action
  through the collar is unital and multiplicative.
* `WRT.HeegaardSplitting.skeinOperator_mk`: the operator of `x` sends the class of `u` to the
  class of `x · u`.
* `WRT.HeegaardSplitting.exists_algHom_skeinOperator`: the operators form a homomorphism of
  algebras from the skein algebra of the surface, over every ring and at every unit.
-/

open scoped Manifold ContDiff
open Skein

noncomputable section

namespace WRT

namespace HeegaardSplitting

open BHMVSpace (collarAction)

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} (s : HeegaardSplitting oF g)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- The Hopf pairing has its defining values on framed links: the classes of a framed link of
the first handlebody and of a framed link of the second go to the class of every framed link of
the sphere formed by the two together. -/
theorem isUnionPairing_hopfPairing :
    IsUnionPairing s.lowerOrientation s.upperOrientation s.orientation Subtype.val Subtype.val
      R A (BHMVSpace.hopfPairing s R A) :=
  (Classical.choose_spec (s.existsUnique_unionPairing R A)).1

/-- The action through the collar has its defining values on framed links: the classes of a
framed link `L` of the thickened surface and of a framed link `L'` of the first handlebody off
the collar go to the class of every framed link formed by `L'` and the copy of `L` in the
collar. -/
theorem isCollarAction_collarAction :
    IsCollarAction (thickenedOrientation oF) s.lowerOrientation s.collar R A
      (collarAction s R A) :=
  (Classical.choose_spec (s.existsUnique_collarAction R A)).1

/-- The unit of the skein algebra of the surface, the class of the empty link, acts as the
identity on the skein module of the first handlebody. -/
theorem collarAction_one [T2Space F] (u : SkeinModule s.lowerOrientation R A) :
    collarAction s R A 1 u = u := by
  have := s.compactSpace
  exact s.isSplittingCollar.isCollarAction_empty s.preserves_lower s.coe_collar
    (s.isCollarAction_collarAction R A) u

/-- The class of the stack of `Lx` above `Ly` acts on the skein module of the first handlebody
as the class of `Ly` followed by the class of `Lx`. -/
theorem collarAction_stack (Lx Ly : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ))
    (u : SkeinModule s.lowerOrientation R A) :
    collarAction s R A (SkeinModule.mk (thickenedOrientation oF) R A (Lx.stack Ly)) u =
      collarAction s R A (SkeinModule.mk (thickenedOrientation oF) R A Lx)
        (collarAction s R A (SkeinModule.mk (thickenedOrientation oF) R A Ly) u) := by
  have := s.compactSpace
  exact s.isSplittingCollar.isCollarAction_stack s.preserves_lower s.coe_collar
    (s.isCollarAction_collarAction R A) (FramedLink.coe_stack Lx Ly) u

/-- A product of skeins of the surface acts on the skein module of the first handlebody as the
second factor followed by the first. -/
theorem collarAction_mul [T2Space F] (x y : SkeinAlgebra oF R A)
    (u : SkeinModule s.lowerOrientation R A) :
    collarAction s R A (x * y) u = collarAction s R A x (collarAction s R A y u) := by
  -- both sides are linear in `x` and in `y`, so it suffices to compare them on framed links
  have h₁ : ∀ (Lx : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (y : SkeinAlgebra oF R A),
      collarAction s R A (SkeinModule.mk (thickenedOrientation oF) R A Lx * y) u =
        collarAction s R A (SkeinModule.mk (thickenedOrientation oF) R A Lx)
          (collarAction s R A y u) := by
    intro Lx y
    refine LinearMap.congr_fun (SkeinModule.hom_ext (thickenedOrientation oF) R A
      (g := ((collarAction s R A).flip u).comp
        (LinearMap.mulLeft R (SkeinModule.mk (thickenedOrientation oF) R A Lx)))
      (g' := (collarAction s R A (SkeinModule.mk (thickenedOrientation oF) R A Lx)).comp
        ((collarAction s R A).flip u)) fun Ly => ?_) y
    exact (congrArg (fun z => collarAction s R A z u) (SkeinAlgebra.mk_mul_mk oF R A Lx Ly)).trans
      (s.collarAction_stack R A Lx Ly u)
  exact LinearMap.congr_fun (SkeinModule.hom_ext (thickenedOrientation oF) R A
    (g := ((collarAction s R A).flip u).comp (LinearMap.mulRight R y))
    (g' := (collarAction s R A).flip (collarAction s R A y u)) fun Lx => h₁ Lx y) x

/-- The operator of a skein `x` of the surface sends the vector of a skein `u` of the first
handlebody to the vector of `x · u`. -/
theorem skeinOperator_mk (x : SkeinAlgebra oF R A) (u : SkeinModule s.lowerOrientation R A) :
    skeinOperator s R A x (BHMVSpace.mk s R A u) = BHMVSpace.mk s R A (collarAction s R A x u) :=
  rfl

/-- **The operators form a representation of the skein algebra.**  For every Heegaard splitting
of the 3-sphere along a surface `F`, over every ring of coefficients and at every unit, the
operators of the skeins of `F` on the space of the splitting form a homomorphism of algebras
from the skein algebra of `F`. -/
theorem exists_algHom_skeinOperator [T2Space F] :
    ∃ ρ : SkeinAlgebra oF R A →ₐ[R] Module.End R (BHMVSpace s R A),
      ∀ x, ρ x = skeinOperator s R A x := by
  -- two endomorphisms of the quotient which agree on the classes of skeins are equal
  have hext : ∀ {f f' : Module.End R (BHMVSpace s R A)},
      (∀ u, f (BHMVSpace.mk s R A u) = f' (BHMVSpace.mk s R A u)) → f = f' := by
    intro f f' h
    refine LinearMap.ext fun q => ?_
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (BHMVSpace.kernel s R A) q
    exact h u
  refine ⟨AlgHom.ofLinearMap
    { toFun := skeinOperator s R A
      map_add' := fun x y => hext fun u =>
        (congrArg (BHMVSpace.mk s R A) ((collarAction s R A).map_add₂ x y u)).trans
          (map_add _ _ _)
      map_smul' := fun c x => hext fun u =>
        (congrArg (BHMVSpace.mk s R A) ((collarAction s R A).map_smul₂ c x u)).trans
          (map_smul _ _ _) }
    (hext fun u => congrArg (BHMVSpace.mk s R A) (s.collarAction_one R A u))
    (fun x y => hext fun u =>
      ((s.skeinOperator_mk R A (x * y) u).trans
        (congrArg (BHMVSpace.mk s R A) (s.collarAction_mul R A x y u))).trans
        ((Module.End.mul_apply _ _ _).trans
          ((congrArg (skeinOperator s R A x) (s.skeinOperator_mk R A y u)).trans
            (s.skeinOperator_mk R A x _))).symm), fun x => rfl⟩

end HeegaardSplitting

end WRT
