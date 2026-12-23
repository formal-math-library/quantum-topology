import Canon.Lemmas.Subfactor.HilbertEven.EvenPart
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# The algebra `L²(M)` over a subfactor

Let `N` be a von Neumann subalgebra of `M`. The Hilbert space `L²(M)` generates a tensor category
of bimodules over `N`, and the product of `M` makes it an algebra in this category.

## Main definitions

* `Subfactor.HilbertEvenPart.generator`: `L²(M)` as an object of this category.
* `Subfactor.IsStandardAlgebra`: the algebra structures on `L²(M)` that continue the product of `M`.

## Main result

* `Subfactor.IsStandardAlgebra.nonempty_iso`: they are isomorphic.
-/

universe u

open CategoryTheory MonoidalCategory TensorCat
open BimoduleBicategory (of)

noncomputable section

namespace BimoduleBicategory

open VonNeumannAlgebra

variable {P Q : Obj.{u}} {X Y : Bimodule P.alg Q.alg}

/-- The inverse of the right unitor on a bounded vector. -/
theorem rightUnitor_inv_apply (ξ : Q.std.boundedVectors X) (v : Q.std.space) :
    (rightUnitor X).inv.toCLM (ξ.1 v) = (fusion X Q.std.toBimodule).tmul ξ v :=
  (congrArg (rightUnitor X).inv.toCLM (rightUnitor_tmul X ξ v)).symm.trans
    (congrArg (fun f : (fusion X Q.std.toBimodule).toBimodule ⟶ _ =>
      f.toCLM ((fusion X Q.std.toBimodule).tmul ξ v)) (rightUnitor X).hom_inv_id)

/-- Operators on a bimodule are determined by their composites with the bounded vectors. -/
theorem ext_boundedVectors {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {F G : X.space →L[ℂ] E}
    (h : ∀ (ξ : Q.std.boundedVectors X) v, F (ξ.1 v) = G (ξ.1 v)) : F = G := by
  have h1 : F ∘L (rightUnitor X).hom.toCLM = G ∘L (rightUnitor X).hom.toCLM :=
    (fusion X Q.std.toBimodule).ext_tmul fun ξ v =>
      (congrArg F (rightUnitor_tmul X ξ v)).trans
        ((h ξ v).trans (congrArg G (rightUnitor_tmul X ξ v)).symm)
  refine ContinuousLinearMap.ext fun x => ?_
  have h2 : (rightUnitor X).hom.toCLM ((rightUnitor X).inv.toCLM x) = x :=
    congrArg (fun f : X ⟶ X => f.toCLM x) (rightUnitor X).inv_hom_id
  rw [← h2]
  exact DFunLike.congr_fun h1 _

end BimoduleBicategory

namespace Subfactor

open VonNeumannAlgebra VonNeumannAlgebra.Bimodule StandardForm

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- `L²(M)` as an object of the category of the bimodules that it generates. -/
def HilbertEvenPart.generator (hNM : N ≤ M) (S : StandardForm N) (T : StandardForm M) :
    HilbertEvenPart hNM S T :=
  ⟨standardOver hNM S T, summandOfPowers_self _⟩

/-- The structure of an algebra on `L²(M)` that continues the product of `M`: its unit is an
isometry `ι` of `L²(N)` into `L²(M)`, the bounded vectors of `L²(M)` are the operators `x ι` for the
elements `x` of `M`, and the product of `x ι` and `η` is `x η`. -/
structure IsStandardAlgebra (hNM : N ≤ M) (S : StandardForm N) (T : StandardForm M)
    (a : MonObj (HilbertEvenPart.generator hNM S T)) : Prop where
  norm_one (v : S.space) : ‖a.one.hom.toCLM v‖ = ‖v‖
  exists_eq (ξ : S.boundedVectors (standardOver hNM S T)) : ∃ x, ξ.1 = T.rep x ∘L a.one.hom.toCLM
  mul_tmul (x : M.toStarSubalgebra) (ξ : S.boundedVectors (standardOver hNM S T)) (η : T.space)
    (h : ξ.1 = T.rep x ∘L a.one.hom.toCLM) : a.mul.hom.toCLM ((BimoduleBicategory.fusion
      (standardOver hNM S T) (standardOver hNM S T)).tmul ξ η) = T.rep x η

variable {hNM : N ≤ M} {S : StandardForm N} {T : StandardForm M}

/-- The bounded vector `x ι`, for an element `x` of `M` and the unit `ι` of an algebra structure on
`L²(M)`. -/
def mulUnit (a : MonObj (HilbertEvenPart.generator hNM S T)) (x : M.toStarSubalgebra) :
    S.boundedVectors (standardOver hNM S T) :=
  ⟨T.rep x ∘L a.one.hom.toCLM, mem_boundedVectors.2 fun y =>
    (congrArg (T.rep x ∘L ·) (a.one.hom.comp_right y)).trans
      (congrArg (· ∘L a.one.hom.toCLM) (T.toBimodule.left_right_comm x (inclusion hNM y)))⟩

/-- The action of `M` on the bounded vectors `x ι`. -/
theorem rep_mulUnit (a : MonObj (HilbertEvenPart.generator hNM S T)) (x y : M.toStarSubalgebra)
    (v : S.space) : T.rep x ((mulUnit a y).1 v) = (mulUnit a (x * y)).1 v :=
  congrArg (fun F : T.space →L[ℂ] T.space => F (a.one.hom.toCLM v)) (map_mul T.rep x y).symm

/-- The map of `L²(M)` that takes `x ι` to `x ι'`, for the units `ι` and `ι'` of two algebra
structures. -/
def changeUnit (a a' : MonObj (HilbertEvenPart.generator hNM S T)) :
    standardOver hNM S T ⟶ standardOver hNM S T :=
  (BimoduleBicategory.rightUnitor (P := of S) (Q := of S) (standardOver hNM S T)).inv ≫
    BimoduleBicategory.whiskerLeft (P := of S) (Q := of S) (R := of S) (standardOver hNM S T)
      a'.one.hom ≫ a.mul.hom

variable {a a' : MonObj (HilbertEvenPart.generator hNM S T)}

/-- The values of `changeUnit` on bounded vectors. -/
theorem IsStandardAlgebra.changeUnit_apply (h : IsStandardAlgebra hNM S T a)
    (x : M.toStarSubalgebra) (v : S.space) :
    (changeUnit a a').toCLM ((mulUnit a x).1 v) = (mulUnit a' x).1 v := by
  have h1 := BimoduleBicategory.rightUnitor_inv_apply (P := of S) (Q := of S) (mulUnit a x) v
  have h2 := BimoduleBicategory.whiskerLeft_tmul (P := of S) (Q := of S) (R := of S)
    (standardOver hNM S T) a'.one.hom (mulUnit a x) v
  exact (congrArg a.mul.hom.toCLM ((congrArg (BimoduleBicategory.whiskerLeft (P := of S) (Q := of S)
    (R := of S) (standardOver hNM S T) a'.one.hom).toCLM h1).trans h2)).trans
      (h.mul_tmul x (mulUnit a x) (a'.one.hom.toCLM v) rfl)

/-- Every bounded vector has the form `x ι`. -/
theorem IsStandardAlgebra.eq_mulUnit (h : IsStandardAlgebra hNM S T a)
    (ξ : S.boundedVectors (standardOver hNM S T)) : ∃ x, ξ = mulUnit a x :=
  (h.exists_eq ξ).imp fun _ => Subtype.ext

/-- The map `changeUnit` commutes with the action of `M`. -/
theorem IsStandardAlgebra.changeUnit_rep (h : IsStandardAlgebra hNM S T a)
    (x : M.toStarSubalgebra) (η : T.space) :
    (changeUnit a a').toCLM (T.rep x η) = T.rep x ((changeUnit a a').toCLM η) := by
  refine DFunLike.congr_fun (BimoduleBicategory.ext_boundedVectors (P := of S) (Q := of S)
    (X := standardOver hNM S T) (F := (changeUnit a a').toCLM ∘L T.rep x)
    (G := T.rep x ∘L (changeUnit a a').toCLM) fun ξ v => ?_) η
  obtain ⟨y, rfl⟩ := h.eq_mulUnit ξ
  exact (congrArg (changeUnit a a').toCLM (rep_mulUnit a x y v)).trans
    ((h.changeUnit_apply (x * y) v).trans ((rep_mulUnit a' x y v).symm.trans
      (congrArg (T.rep x) (h.changeUnit_apply y v).symm)))

/-- Two changes of the unit are inverse to each other. -/
theorem IsStandardAlgebra.changeUnit_comp (h : IsStandardAlgebra hNM S T a)
    (h' : IsStandardAlgebra hNM S T a') : changeUnit a a' ≫ changeUnit a' a = 𝟙 _ := by
  refine Bimodule.Hom.ext (BimoduleBicategory.ext_boundedVectors (P := of S) (Q := of S)
    (X := standardOver hNM S T) fun ξ v => ?_)
  obtain ⟨y, rfl⟩ := h.eq_mulUnit ξ
  exact (congrArg (changeUnit a' a).toCLM (h.changeUnit_apply y v)).trans (h'.changeUnit_apply y v)

/-- **The algebra `L²(M)` is unique**: any two such structures are isomorphic. -/
theorem IsStandardAlgebra.nonempty_iso (h : IsStandardAlgebra hNM S T a)
    (h' : IsStandardAlgebra hNM S T a') : Nonempty
      (({ X := _, mon := a } : Mon (HilbertEvenPart hNM S T)) ≅ { X := _, mon := a' }) := by
  refine ⟨Mon.mkIso (ObjectProperty.isoMk _ ⟨changeUnit a a', changeUnit a' a, h.changeUnit_comp h',
    h'.changeUnit_comp h⟩) (ObjectProperty.hom_ext _ ?_) (ObjectProperty.hom_ext _ ?_)⟩
  · refine Bimodule.Hom.ext (ContinuousLinearMap.ext fun v => ?_)
    have h1 := h.changeUnit_apply (a' := a') 1 v
    have h2 (b : MonObj (HilbertEvenPart.generator hNM S T)) :
        (mulUnit b 1).1 v = b.one.hom.toCLM v :=
      congrArg (fun F : T.space →L[ℂ] T.space => F (b.one.hom.toCLM v)) (map_one T.rep)
    rw [h2, h2] at h1
    exact h1
  · refine (BimoduleBicategory.hom_ext (P := of S) (Q := of S) (R := of S)
      (X := standardOver hNM S T) (Y := standardOver hNM S T) (B := standardOver hNM S T)
      (f := a.mul.hom ≫ changeUnit a a')
      (g := (BimoduleBicategory.whiskerRight (P := of S) (Q := of S) (R := of S) (changeUnit a a')
        (standardOver hNM S T) ≫ BimoduleBicategory.whiskerLeft (P := of S) (Q := of S) (R := of S)
          (standardOver hNM S T) (changeUnit a a')) ≫ a'.mul.hom) fun ξ η => ?_)
    obtain ⟨x, rfl⟩ := h.eq_mulUnit ξ
    have h1 := BimoduleBicategory.whiskerRight_tmul (P := of S) (Q := of S) (R := of S)
      (changeUnit a a') (standardOver hNM S T) (mulUnit a x) η
    have h2 : S.boundedVectorsComp (changeUnit a a').toCLM (changeUnit a a').comp_right
        (mulUnit a x) = mulUnit a' x :=
      Subtype.ext (ContinuousLinearMap.ext (h.changeUnit_apply x))
    have h3 := BimoduleBicategory.whiskerLeft_tmul (P := of S) (Q := of S) (R := of S)
      (standardOver hNM S T) (changeUnit a a') (mulUnit a' x) η
    refine ((congrArg (changeUnit a a').toCLM (h.mul_tmul x _ η rfl)).trans
      (h.changeUnit_rep x η)).trans ((h'.mul_tmul x _ _ rfl).symm.trans
        (congrArg a'.mul.hom.toCLM (h3.symm.trans (congrArg (BimoduleBicategory.whiskerLeft
          (P := of S) (Q := of S) (R := of S) (standardOver hNM S T) (changeUnit a a')).toCLM
            ((congrArg (fun ζ => (BimoduleBicategory.fusion (P := of S) (Q := of S) (R := of S)
              (standardOver hNM S T) (standardOver hNM S T)).tmul ζ η) h2).symm.trans h1.symm)))))

end Subfactor
