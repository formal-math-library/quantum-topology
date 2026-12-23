/-
Chains and generators of diagrams of genus zero.
-/
import Canon.FloerAnalysis.Naturality.Vertex
import Canon.Lemmas.FloerTheory.StabilisationExample.Value
import Canon.Lemmas.FloerAnalysis.Naturality.GenusZeroPaths
import Canon.Lemmas.FloerAnalysis.Naturality.SphereVertices
import Canon.Lemmas.FloerAnalysis.Naturality.TorusNeck

/-!
# Diagrams of genus zero

A diagram of genus zero has at most one generator of a `Spin^c` structure and no discs, so its
chains are their own homology, and a linear map from it is determined by the classes of the
generator at each level.

## Main results

* `StatementNotions.linearMap_ext_singleClass`: linear maps are determined by these classes.
* `StatementNotions.levelCount_eq_zero_of_genus_eq_zero`: there are no discs.
* `StatementNotions.subsingleton_spinGenerators`: there is at most one generator.
* `StatementNotions.sphereVertex`: the diagram of genus zero of the three-sphere as a vertex.
-/

open FloerTheory.StabilisationValue FloerAnalysis HeegaardFloer Set

open scoped Manifold ContDiff Polynomial

noncomputable section

namespace StatementNotions

section Chains

variable {G : Type*} {L : Set ℤ} {c : G → G → ℤ → ZMod 2}

/-- Without differential a linear map from homology is determined by its values on the classes of
the generators at each level. -/
theorem linearMap_ext_singleClass {N : Type*} [AddCommGroup N] [Module (ZMod 2)[X] N]
    (hc : ∀ x y k, c x y k = 0) {m m' : levelHomology c L →ₗ[(ZMod 2)[X]] N}
    (h : ∀ x j, m (singleClass hc x j) = m' (singleClass hc x j)) : m = m' := by
  let q : (G × L →₀ ZMod 2) →+ levelHomology c L :=
    { toFun := fun w => Submodule.Quotient.mk ⟨_, mem_stableCycles hc w⟩
      map_zero' := (congrArg Submodule.Quotient.mk (Subtype.ext (map_zero _))).trans
        (Submodule.Quotient.mk_zero _)
      map_add' := fun a b => (congrArg Submodule.Quotient.mk (Subtype.ext (map_add _ a b))).trans
        (Submodule.Quotient.mk_add _) }
  have key : m.toAddMonoidHom.comp q = m'.toAddMonoidHom.comp q :=
    Finsupp.addHom_ext fun p r => by
      rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r with rfl | rfl
      · simp
      · exact h p.1 p.2
  refine LinearMap.ext fun v => ?_
  obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  exact DFunLike.congr_fun key ((Module.AEval'.of _).symm w)

/-- The variable lowers the level of the class of a generator. -/
theorem X_smul_singleClass (hc : ∀ x y k, c x y k = 0) (x : G) {j : L} (hj : (j : ℤ) - 1 ∈ L) :
    (Polynomial.X : (ZMod 2)[X]) • singleClass hc x j = singleClass hc x ⟨(j : ℤ) - 1, hj⟩ := by
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  refine (Module.AEval'.X_smul_of _ _).trans (congrArg _ ?_)
  simp [lowerLevel, hj]

/-- Without generators there is no homology. -/
theorem subsingleton_levelHomology (hG : IsEmpty G) (c : G → G → ℤ → ZMod 2) (L : Set ℤ) :
    Subsingleton (levelHomology c L) := by
  refine ⟨fun v w => ?_⟩
  obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  exact congrArg _ (Subtype.ext (Subsingleton.elim (α := G × L →₀ ZMod 2) v w))

end Chains

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}

/-- A diagram of genus zero has no discs to count. -/
theorem levelCount_eq_zero_of_genus_eq_zero {D : AnalyticDiagram X.orientation} (h0 : D.genus = 0)
    (J : D.StructurePath) (x y : D.Generator) (k : ℤ) :
    levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
      (x.1 : D.SymProduct) y.1 k = 0 := by
  unfold levelCount
  split_ifs
  · rfl
  · have key : ∀ (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
        (m : ℕ), m = 0 → ∀ (a b : Fin m → Set S) (u v : SymmetricProductSpace S m)
        (φ : WhitneyClass (torus a) (torus b) u v),
        ¬ HasClassMaslovIndex SymmetricProductSpace.mk a b φ 1 := by
      rintro S _ _ _ _ _ rfl a b u v φ h
      have := SphereDiagram.subsingleton_symmetricProduct S
      exact one_ne_zero ((PointModel.hasClassMaslovIndex_iff _ a b φ 1).mp h)
    exact VanishingDifferential.diskCount_eq_zero (J := J) (key D.Surface _ (by omega) _ _ _ _) _

/-- Tuples of no points correspond to one another under every map of surfaces. -/
theorem carries_of_eq_zero {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {p q : ℕ}
    (hp : p = 0) (hq : q = 0) (h : S → S') (x : SymmetricProductSpace S p)
    (y : SymmetricProductSpace S' q) : Carries h x y := by
  subst hp hq
  obtain ⟨u, rfl⟩ := SymmetricProductSpace.mk_surjective x
  obtain ⟨v, rfl⟩ := SymmetricProductSpace.mk_surjective y
  exact ⟨u, Equiv.refl _, rfl, congrArg _ (Subsingleton.elim _ _)⟩

/-- A diagram of genus zero has at most one generator. -/
theorem subsingleton_spinGenerators {D : AnalyticDiagram X.orientation} (h0 : D.genus = 0) :
    Subsingleton (D.spinGenerators s) := ⟨fun x y => Subtype.ext (Subtype.ext (by
  have hd : D.genus + 1 - 1 = 0 := by omega
  obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective x.1.1
  obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective y.1.1
  exact hp.symm.trans ((congrArg _ (funext fun k => (Fin.cast hd k).elim0)).trans hq)))⟩

/-- The diagram of genus zero of the three-sphere as a vertex. -/
def sphereVertex (f : Flavour) (s : StabilisationExample.baseSphere.SpinClass) :
    FloerVertex StabilisationExample.baseSphere f s where
  diagram := StabilisationExample.base
  path := StabilisationExample.basePath
  inclusion_basepoint := rfl
  isAdmissible := by
    have : PreconnectedSpace StabilisationExample.base.Surface :=
      inferInstanceAs (PreconnectedSpace (OnePoint ℂ))
    exact SphereVertices.isAdmissibleFor_of_genus_eq_zero _ rfl f s
  mem_generic := (GenericPaths.eq_of_genus_eq_zero StabilisationExample.base rfl).symm ▸
    StabilisationExample.isNearlySymmetric_baseInterp

end StatementNotions

end
