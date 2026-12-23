import Canon.Other.Proofs.HigherCategory.Bordism.Structured
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.PairingComparison

/-!
# Structured bordisms against framed bordisms

A framed bordism and a point of the frame space of a tangential structure give a structured
bordism. This pairing gives the restriction of maps out of structured bordisms to equivariant
families of maps out of framed bordisms.

## Main definitions

* `Canon.PBordBundleStructured.pointRestriction`: the restriction for `(X, ζ)`-structures.
* `Canon.PBordGroupStructured.pointRestriction`: the restriction for the frames of a `G`-space.
-/

open CategoryTheory Opposite Set

namespace Canon

open Bordism

variable {n : ℕ} (P : Type) [TopologicalSpace P] [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P]

/-- A point of `P` turns framed bordisms into structured ones, compatibly with the two actions. -/
noncomputable def PBordStructured.pairing :
    DiagramAction.Pairing (SingularAction.ofMulAction P) (PBordFr.orthogonalAction n)
      (PBordStructured n P) where
  app _ a u σ := ⟨σ.family,
    TangentialStructure.ofFraming (TopCat.toSSetObjEquiv (TopCat.of P) a u) σ.str⟩
  naturality i j w a u σ := by
    refine congrArg (Sigma.mk _) (TangentialStructure.ext (funext fun p ↦ ?_))
    refine congrArg (Quotient.mk _) (Prod.ext ?_ rfl)
    exact congrArg (TopCat.toSSetObjEquiv (TopCat.of P) a u)
      (DFunLike.congr_fun (TopologicalSimplex.map_id a.unop) p.1.2)
  map_app _ _ _ _ _ _ := rfl
  smul_smul _ a g u σ := congrArg (Sigma.mk _)
    (TangentialStructure.ofFraming_changeBy g (TopCat.toSSetObjEquiv (TopCat.of P) a u) σ.str)

/-- The comparison from maps out of `P`-structured bordisms to families of maps out of framed
bordisms indexed by `P`, equivariant for the orthogonal group. -/
noncomputable def PBordStructured.comparison (C : GammaSpace n) :
    mapSpace (PBordStructured n P) C ⟶
      SingularAction.equivariantMaps (SingularAction.ofMulAction P)
        ((PBordFr.orthogonalAction n).onMapSpace C) :=
  (PBordStructured.pairing P).comparison C

section Bundle

open Bundle

variable {B : Type} [TopologicalSpace B] (ζ : B → Type) [∀ x, NormedAddCommGroup (ζ x)]
  [∀ x, InnerProductSpace ℝ (ζ x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) ζ)]

/-- The restriction of Remark 2.4.19, from maps out of `(X, ζ)`-structured bordisms to
`O(n)`-equivariant maps from the orthonormal frames of `ζ` to the space of maps out of framed
bordisms, on which `O(n)` acts through framings. A frame `u` gives the point, and every framed
manifold, an `(X, ζ)`-structure, and `Z` is sent to the family, indexed by `u`, of its restrictions
to the manifolds so structured. When `C` has duals the framed cobordism hypothesis identifies this
space of maps with `C∼` by evaluation at the point, and that is how `O(n)` acts on `C∼`
(Corollary 2.4.10); this identification is not part of the definition.


-/
noncomputable def PBordBundleStructured.pointRestriction [FiberBundle (EuclideanSpace ℝ (Fin n)) ζ]
    [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) ζ]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) ζ] (C : GammaSpace n) :
    mapSpace (PBordBundleStructured n ζ) C ⟶
      SingularAction.equivariantMaps (SingularAction.ofMulAction (OrthonormalFrame n ζ))
        ((PBordFr.orthogonalAction n).onMapSpace C) :=
  PBordStructured.comparison (OrthonormalFrame n ζ) C

end Bundle

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) (hχ : Continuous χ)
  (X : Type) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- A point of a `G`-space turns framed bordisms into bordisms structured by the associated frame
space, compatibly with `G` acting on framings through `χ`. -/
noncomputable def PBordStructured.groupPairing :
    DiagramAction.Pairing (SingularAction.ofMulAction (G := G) X)
      ((PBordFr.orthogonalAction n).comp χ hχ) (PBordStructured n (AssociatedFrame χ X)) where
  app j a x σ := (PBordStructured.pairing (AssociatedFrame χ X)).app j
    ((TopCat.toSSet.map (TopCat.ofHom (X := X) (Y := AssociatedFrame χ X)
      ⟨fun x ↦ AssociatedFrame.mk (χ := χ) (x, 1),
        continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)⟩)).app a x) σ
  naturality _ _ w _ x σ := (PBordStructured.pairing (AssociatedFrame χ X)).naturality w _ σ
  map_app j _ _ f x σ := (PBordStructured.pairing (AssociatedFrame χ X)).map_app j f _ σ
  smul_smul j a g x σ := by
    refine Eq.trans ?_ ((PBordStructured.pairing (AssociatedFrame χ X)).smul_smul j
      ((ContinuousMap.mk χ hχ).comp g) _ σ)
    refine congrArg (fun u ↦ (PBordStructured.pairing (AssociatedFrame χ X)).app j u
      (((PBordFr.orthogonalAction n).action j).smul ((ContinuousMap.mk χ hχ).comp g) σ)) ?_
    refine (TopCat.toSSetObjEquiv _ a).injective (ContinuousMap.ext fun s ↦ ?_)
    exact AssociatedFrame.smul_mk (g s) (TopCat.toSSetObjEquiv (TopCat.of X) a x s)

/-- The restriction of Remark 2.4.19 for the frame space `(X × O(n))/G` of a `G`-space `X`, from
maps out of bordisms so structured to `G`-equivariant maps from `X` to the space of maps out of
framed bordisms, on which `G` acts through framings by `χ`. A point `x` gives the point, and every
framed manifold, the structure of the frame `[x, 1]`. When `C` has duals the framed cobordism
hypothesis identifies this space of maps with `C∼` by evaluation at the point, and that is how `G`
acts on `C∼`; this identification is not part of the definition.


-/
noncomputable def PBordGroupStructured.pointRestriction (C : GammaSpace n) :
    mapSpace (PBordGroupStructured χ X) C ⟶
      SingularAction.equivariantMaps (SingularAction.ofMulAction (G := G) X)
        (((PBordFr.orthogonalAction n).comp χ hχ).onMapSpace C) :=
  (PBordStructured.groupPairing χ hχ X).comparison C

end Canon
