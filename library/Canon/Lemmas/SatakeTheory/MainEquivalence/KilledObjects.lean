import Canon.Lemmas.CategoryTheory.Triangulated.AlmostCompact
import Canon.Lemmas.CategoryTheory.Triangulated.CompactLifting

/-!
# Functors that kill no object of a class

Let `c` be an exact functor of triangulated categories that keeps coproducts and has a fully
faithful right adjoint `r`, and let `U` be a class of objects that is closed under fibres.  If `c`
kills no object of `U` except zero, then `c` is bijective on maps to the objects `X` of `U` with
`r (c X)` in `U`, and the values of `c` at compact objects are compact for certain coproducts.

## Main results

* `SatakeTheory.MainEquivalence.bijective_map_of_isZero`
* `SatakeTheory.MainEquivalence.factorsSumsIn_obj_of_isZero`
-/

universe w v v' u u'

namespace SatakeTheory.MainEquivalence

open CategoryTheory Limits Pretriangulated Triangulated
open CategoryTheory.Triangulated.CompactThick

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {c : C ⥤ D} [c.CommShift ℤ] [c.IsTriangulated] {r : D ⥤ C} (adj : c ⊣ r) [IsIso adj.counit]
  {U : ObjectProperty C} [U.IsTriangulatedClosed₁] (hU : ∀ T, IsZero (c.obj T) → U T → IsZero T)

include adj hU

/-- **The functor is bijective on maps to `X`**, if `X` and `r (c X)` are in the class. -/
theorem bijective_map_of_isZero {X : C} (hX : U X) (hX' : U (r.obj (c.obj X))) (G : C) :
    Function.Bijective (c.map : (G ⟶ X) → _) := by
  obtain ⟨K, i, δ, hT⟩ := distinguished_cocone_triangle₁ (adj.unit.app X)
  have hu : IsIso (c.map (adj.unit.app X)) :=
    isIso_of_comp_hom_eq_id _ (adj.left_triangle_components X)
  obtain ⟨K', hK', ⟨e⟩⟩ := U.ext_of_isTriangulatedClosed₁' _ hT hX hX'
  have hK : IsZero K := (hU K' ((Triangle.isZero₁_of_isIso₂ _ (c.map_distinguished _ hT) hu).of_iso
    (c.mapIso e.symm)) hK').of_iso e
  have hu' : IsIso (adj.unit.app X) := (Triangle.isZero₁_iff_isIso₂ _ hT).1 hK
  have h (f : G ⟶ X) : c.map f = (adj.homEquiv _ _).symm (f ≫ adj.unit.app X) := by
    rw [adj.homEquiv_counit, c.map_comp, Category.assoc, adj.left_triangle_components,
      Category.comp_id]
  exact (congrArg Function.Bijective (funext h)).mpr
    ((adj.homEquiv _ _).symm.bijective.comp (asIso (adj.unit.app X)).homToEquiv.bijective)

/-- **Values at compact objects are compact for coproducts** for which the right adjoint has values
in the class. -/
theorem factorsSumsIn_obj_of_isZero [HasCoproducts.{w} C] [U.IsClosedUnderIsomorphisms]
    [∀ I : Type w, PreservesColimitsOfShape (Discrete I) c] {B : ObjectProperty D}
    (hB : ∀ (I : Type w) (Y : I → D) [HasCoproduct Y], B (∐ Y) →
      U (r.obj (∐ Y)) ∧ U (∐ fun i => r.obj (Y i))) {A : C} (hA : factorsFiniteSums.{w} C A) :
    factorsSumsIn.{w} B (c.obj A) := by
  intro I Y _ hY f
  obtain ⟨hY₁, hZ⟩ := hB I Y hY
  let Z (i : I) : C := r.obj (Y i)
  -- the value of the sum of the `Z i` is the sum of the `Y i`
  let hZc := isColimitOfPreserves c (colimit.isColimit (Discrete.functor Z))
  let hY' := colimit.isColimit (Discrete.functor Y)
  let E : Discrete.functor Z ⋙ c ≅ Discrete.functor Y :=
    Discrete.natIso fun i => asIso (adj.counit.app (Y i.as))
  let e : c.obj (∐ Z) ≅ ∐ Y := hZc.coconePointsIsoOfNatIso hY' E
  have he (i : I) : c.map (Sigma.ι Z i) ≫ e.hom = adj.counit.app (Y i) ≫ Sigma.ι Y i :=
    hZc.comp_coconePointsIsoOfNatIso_hom hY' E ⟨i⟩
  obtain ⟨g, hg⟩ := (bijective_map_of_isZero adj hU hZ
    (U.prop_of_iso (r.mapIso e).symm hY₁) A).2 (f ≫ e.inv)
  obtain ⟨s, hs⟩ := hA Z g
  have hf : f = ∑ i ∈ s, (c.map (g ≫ sigmaProj Z i) ≫ adj.counit.app (Y i)) ≫ Sigma.ι Y i := by
    have h1 := (Iso.eq_comp_inv e).1 hg
    rw [← h1]
    refine (congrArg (c.map · ≫ e.hom) hs.symm).trans ?_
    rw [sigmaRestrict, Preadditive.comp_sum, Functor.map_sum, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun i _ => by simp [he]
  refine ⟨s, ?_⟩
  rw [hf, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun i hi => by rw [Category.assoc, ι_sigmaRestrict_of_mem Y hi]

end SatakeTheory.MainEquivalence
