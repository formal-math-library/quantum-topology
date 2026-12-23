import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Tools for the homology of a pair

Facts on Mathlib's singular chains and on short exact sequences of chain complexes, from which the
relative homology of a pair `(A, B)` is read off in the simplest cases.  Nothing here mentions a
definition of relative homology: the statements are about cokernels of chain maps and about the
connecting map of an arbitrary short exact sequence of complexes.

## Singular chains

* `AlgebraicTopology.isEmpty_toSSet_obj_of_isEmpty`: an empty space has no singular simplices.
* `AlgebraicTopology.isZero_singularChainComplexFunctor_X_of_isEmpty`: its singular chains vanish
  in every degree.
* `TopCat.epi_singularHomology₀ε_of_nonempty`: the augmentation `H_0(X; A) ⟶ A` of a non-empty
  space is an epimorphism.
* `ZerothHomotopy.mk_injective_of_totallyDisconnectedSpace`: distinct points of a totally
  disconnected space lie in distinct path components.

## Cokernels and short exact sequences of complexes

* `HomologicalComplex.isZero_homology_cokernel_of_epi`: the cokernel of an epimorphism of
  complexes has no homology.
* `HomologicalComplex.isIso_homologyMap_cokernel_π_of_isZero_X`: dividing a complex by the image
  of a complex which vanishes in every degree does not change homology.
* `CategoryTheory.ShortComplex.ShortExact.epi_homologyMap_g_zero`,
  `isZero_homology_X₃_zero`: the end of the long exact sequence of chain complexes indexed by `ℕ`.
* `CategoryTheory.ShortComplex.ShortExact.isLimitKernelForkδ`: when the middle complex has no
  homology in degree `i`, the connecting map to degree `j` is a kernel of any composite of
  `H_j(f)` with a monomorphism.
-/

universe w v u

open CategoryTheory Limits Opposite Simplicial

namespace AlgebraicTopology

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]

/-- There is no singular simplex in an empty space. -/
theorem isEmpty_toSSet_obj_of_isEmpty (Y : TopCat.{w}) [IsEmpty Y] (n : ℕ) :
    IsEmpty ((TopCat.toSSet.obj Y).obj (op ⦋n⦌)) := by
  refine ⟨fun s => ?_⟩
  have f := (TopCat.toSSetObjEquiv Y (op ⦋n⦌)) s
  exact isEmptyElim (f ⟨Pi.single 0 1, by
    rw [stdSimplex]
    refine ⟨fun i => ?_, by simp⟩
    by_cases h : i = 0 <;> simp [h]⟩)

/-- The singular chains of an empty space vanish in every degree. -/
theorem isZero_singularChainComplexFunctor_X_of_isEmpty (A : C) (Y : TopCat.{w}) [IsEmpty Y]
    (n : ℕ) : IsZero ((((singularChainComplexFunctor C).obj A).obj Y).X n) := by
  have := isEmpty_toSSet_obj_of_isEmpty Y n
  rw [IsZero.iff_id_eq_zero]
  exact SSet.chainComplex_hom_ext (fun x => isEmptyElim x)

end AlgebraicTopology

namespace TopCat

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  [CategoryWithHomology C]

/-- The augmentation of the zeroth singular homology of a non-empty space is an epimorphism: it
is split by the class of any point. -/
theorem epi_singularHomology₀ε_of_nonempty (X : TopCat.{w}) [Nonempty X] (R : C) :
    Epi (X.singularHomology₀ε R) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have key := SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε (toSSet.obj X) R
    ((toSSetObjEquiv X (op ⦋0⦌)).symm (ContinuousMap.const _ x))
  rw [← Category.assoc] at key
  have : Epi (𝟙 R) := inferInstance
  exact epi_of_epi_fac (g := (toSSet.obj X).homology₀ε R) key

end TopCat

/-- In a totally disconnected space distinct points lie in distinct path components. -/
theorem ZerothHomotopy.mk_injective_of_totallyDisconnectedSpace {X : Type*} [TopologicalSpace X]
    [TotallyDisconnectedSpace X] : Function.Injective (ZerothHomotopy.mk (X := X)) := by
  intro x y hxy
  obtain ⟨p⟩ : Joined x y := Quotient.exact hxy
  exact (isPreconnected_range p.continuous).subsingleton ⟨0, p.source⟩ ⟨1, p.target⟩

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C] {ι : Type*} {c : ComplexShape ι}

/-- The cokernel of an epimorphism of complexes has no homology. -/
theorem isZero_homology_cokernel_of_epi {K L : HomologicalComplex C c} (f : K ⟶ L) [Epi f]
    (i : ι) : IsZero ((cokernel f).homology i) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _
    ((eval _ _ i).map_isZero (isZero_cokernel_of_epi f))

/-- The cokernel projection of a morphism of complexes whose source vanishes in every degree is
an isomorphism. -/
theorem isIso_cokernel_π_of_isZero_X {K L : HomologicalComplex C c} (f : K ⟶ L)
    (hK : ∀ i, IsZero (K.X i)) : IsIso (cokernel.π f) := by
  have hf : f = 0 := by
    ext i
    exact (hK i).eq_of_src _ _
  subst hf
  infer_instance

/-- Dividing a complex by the image of a complex which vanishes in every degree does not change
its homology. -/
theorem isIso_homologyMap_cokernel_π_of_isZero_X {K L : HomologicalComplex C c} (f : K ⟶ L)
    (hK : ∀ i, IsZero (K.X i)) (i : ι) : IsIso (homologyMap (cokernel.π f) i) := by
  have := isIso_cokernel_π_of_isZero_X f hK
  exact inferInstanceAs (IsIso ((homologyFunctor _ _ i).map (cokernel.π f)))

end HomologicalComplex

namespace CategoryTheory.ShortComplex.ShortExact

variable {C : Type u} [Category.{v} C] [Abelian C]

section ChainComplex

variable {S : ShortComplex (ChainComplex C ℕ)} (hS : S.ShortExact)

include hS in
/-- The long exact homology sequence of a short exact sequence of chain complexes indexed by `ℕ`
ends with an epimorphism in degree `0`. -/
theorem epi_homologyMap_g_zero : Epi (HomologicalComplex.homologyMap S.g 0) := by
  have : Epi (S.g.f 0) := (hS.map_of_exact (HomologicalComplex.eval _ _ 0)).epi_g
  exact HomologicalComplex.epi_homologyMap_of_epi_of_not_rel _ 0 (by simp)

include hS in
/-- In a short exact sequence of chain complexes indexed by `ℕ`, if the first map is an
epimorphism on homology in degree `0` then the third complex has no homology in degree `0`. -/
theorem isZero_homology_X₃_zero (h : Epi (HomologicalComplex.homologyMap S.f 0)) :
    IsZero (S.X₃.homology 0) := by
  have := hS.epi_homologyMap_g_zero
  have h0 : HomologicalComplex.homologyMap S.g 0 = 0 := by
    rw [← cancel_epi (HomologicalComplex.homologyMap S.f 0),
      ← HomologicalComplex.homologyMap_comp, S.zero, HomologicalComplex.homologyMap_zero,
      comp_zero]
  exact IsZero.of_epi_eq_zero _ h0

end ChainComplex

variable {ι : Type*} {c : ComplexShape ι} {S : ShortComplex (HomologicalComplex C c)}
  (hS : S.ShortExact)

/-- When the middle complex of a short exact sequence of complexes has no homology in degree `i`,
the connecting map from degree `i` to degree `j` is a kernel of the composite of the map induced
in degree `j` by the first map of the sequence with any monomorphism. -/
noncomputable def isLimitKernelForkδ (i j : ι) (hij : c.Rel i j)
    (hi : IsZero (S.X₂.homology i)) {T : C} (ε : S.X₂.homology j ⟶ T) (hε : Mono ε) :
    IsLimit (KernelFork.ofι (hS.δ i j hij)
      (by rw [← Category.assoc, hS.δ_comp, zero_comp] :
        hS.δ i j hij ≫ HomologicalComplex.homologyMap S.f j ≫ ε = 0)) :=
  have := hS.mono_δ i j hij hi
  have hex := hS.homology_exact₁ i j hij
  have key : ∀ {W : C} (g' : W ⟶ S.X₁.homology j),
      g' ≫ HomologicalComplex.homologyMap S.f j ≫ ε = 0 →
        g' ≫ HomologicalComplex.homologyMap S.f j = 0 := fun g' hg' => by
    rw [← cancel_mono ε, Category.assoc, hg', zero_comp]
  KernelFork.IsLimit.ofι _ _
    (fun g' hg' => hex.lift g' (key g' hg'))
    (fun g' hg' => hex.lift_f g' (key g' hg'))
    (fun g' hg' m hm => by
      rw [← cancel_mono (hS.δ i j hij), hm]
      exact (hex.lift_f g' (key g' hg')).symm)

end CategoryTheory.ShortComplex.ShortExact
