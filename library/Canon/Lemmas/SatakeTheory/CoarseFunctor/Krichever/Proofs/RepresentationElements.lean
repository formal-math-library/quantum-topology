import Canon.Lemmas.Comodule.RestrictExact
import Canon.Lemmas.LanglandsStatement.RankOne.WeightDecomposition.Proofs.SheafWeights
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ComplexColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ExteriorVectors
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.ColourProducts
import Canon.Lemmas.SatakeTheory.Existence.Scalars.Proofs.RepresentationScalars

/-!
# Vectors of representations in the category of complexes

The vectors of a finite-dimensional vector space are the maps from the unit to the complex with the
vector space in degree zero.  So the vectors of a representation are maps from the unit to the
underlying complex; the tensor product of representations is the product of the complexes, and the
product of two vectors is the product of the maps.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.elementColour`, `SatakeTheory.CoarseFunctor.vectorColour`: vectors as maps
  from the unit.
* `SatakeTheory.CoarseFunctor.exists_vectorMul_vectorColour`: products of vectors.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Koszul DerivedGeometry.ComoduleTuple
  InfinityCat InfinityCat.Operators MonoidalCategory
open scoped TensorProduct

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {m n : ℕ}

/-- No representations. -/
abbrev noReps (k : Type u) [Field k] : Fin 0 → FDComod.{u, u} k k := finZeroElim

/-- Vectors of representations of the trivial group, as a map out of the empty tuple. -/
def fromElements {V : Fin n → FDComod.{u, u} k k} (v : ∀ a, (V a).carrier) :
    vectorTuple (noReps k) ⟶ vectorTuple V :=
  ⟨{ algHom := 𝟙 _
     indexHom := (fun i => i.elim0 : FinPtd.of.{u} 0 ⟶ FinPtd.of n)
     maps := fun j =>
      haveI : IsEmpty {a // a ∈ fibre (fun i => i.elim0 : FinPtd.of.{u} 0 ⟶ FinPtd.of n) j} :=
        ⟨fun a => a.1.elim0⟩
      degreeZeroMap (N := degreeZero (V j)) _ (_root_.MultilinearMap.constOfIsEmpty k _ (v j))
        (fun _ => (toZero _ _).2) fun _ => rfl },
    fun _ => isEquivariant_self _⟩

/-- Maps of tuples act on vectors. -/
theorem fromElements_comp {V : Fin n → FDComod.{u, u} k k} {W : Fin m → FDComod.{u, u} k k}
    (v : ∀ a, (V a).carrier) (F : vectorTuple V ⟶ vectorTuple W) :
    fromElements v ≫ F = fromElements (onVectors F v) :=
  vectorTuple_hom_ext (funext fun i => i.elim0) fun u => onVectors_comp _ _ u

variable {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- A representation, as an object of the monoidal category of complexes. -/
abbrev repColour (V : FDComod.{u, u} k H) : ComplexColours k H := (degreeZeroPoint k H).obj V

/-- A map of representations, as a map of complexes. -/
abbrev repColourMap {V W : FDComod.{u, u} k H} (f : V ⟶ W) : repColour V ⟶ repColour W :=
  (degreeZeroPoint k H).map f

/-- A vector of a representation of the trivial group, as a map from the unit. -/
def elementColour {V : FDComod.{u, u} k k} (v : V.carrier) :
    𝟙_ (ComplexColours k k) ⟶ repColour V :=
  desc (x := unitColour (isOperatorCategory_toFinPtd k k)) (y := repColour V)
    (isUniversalArrow_unitOp (isOperatorCategory_toFinPtd k k) (vectorTuple (noReps k)))
    (fromElements (V := fun _ : Fin 1 => V) fun _ => v) (funext fun i : Fin 0 => i.elim0)

/-- The value of the map of a vector. -/
theorem unitOp_elementColour {V : FDComod.{u, u} k k} (v : V.carrier) :
    unitOp (isOperatorCategory_toFinPtd k k) (vectorTuple (noReps k)) ≫ (elementColour v).1 =
      fromElements (V := fun _ : Fin 1 => V) fun _ => v :=
  fac_desc

/-- Maps out of the unit agree if their values do. -/
theorem hom_ext_unitOp {X : ComplexColours k k} {x y : 𝟙_ (ComplexColours k k) ⟶ X}
    (h : unitOp (isOperatorCategory_toFinPtd k k) (vectorTuple (noReps k)) ≫ x.1 =
      unitOp (isOperatorCategory_toFinPtd k k) (vectorTuple (noReps k)) ≫ y.1) : x = y :=
  colourHom_ext (isUniversalArrow_unitOp (isOperatorCategory_toFinPtd k k) _) h

/-- Maps of representations act on vectors. -/
theorem elementColour_comp {V W : FDComod.{u, u} k k} (v : V.carrier) (f : V ⟶ W) :
    elementColour v ≫ repColourMap f = elementColour (FDComod.Hom.toLinearMap f v) := by
  refine hom_ext_unitOp ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ mapVectors f)
    (unitOp_elementColour v)).trans ?_)
  exact (fromElements_comp _ (mapVectors f)).trans
    (unitOp_elementColour (V := W) (FDComod.Hom.toLinearMap f v)).symm

/-- Maps of representations are maps of complexes. -/
instance : (degreeZeroPoint k H).Full := by
  have : (degreeZeroPoint k H ⋙ toCochainFunctor k H).Full :=
    Functor.Full.of_iso degreeZeroCochainIso.symm
  exact Functor.Full.of_comp_faithful (degreeZeroPoint k H) (toCochainFunctor k H)

/-- The vector `1` is universal. -/
theorem isIso_desc_fromElements {U : ComplexColours k k} {f : vectorTuple (noReps k) ⟶ U.1}
    (hf : IsUniversalArrow (toFinPtd k k) f) : IsIso (desc (x := U)
      (y := repColour (𝟙_ (FDComod.{u, u} k k))) hf (fromElements
        (V := fun _ : Fin 1 => 𝟙_ (FDComod k k)) fun _ => (1 : k))
          (funext fun i : Fin 0 => i.elim0)) := by
  obtain ⟨N, rfl⟩ := exists_eq_point U
  let f₀ := f.1.maps (0 : Fin 1)
  let x₀ := zeroElems (V := noReps k) finZeroElim
  have h₀ : f₀.toFun x₀ ∈ N.deg 0 :=
    (Finset.sum_eq_zero fun (a : Fin 0) _ => a.elim0 : _ = (0 : ℤ)) ▸ f₀.mem' x₀
  have hd : N.diff (f₀.toFun x₀) = 0 :=
    (f₀.d_apply' x₀).trans (Finset.sum_eq_zero fun a _ => a.elim0)
  let L : k →ₗ[k] N.toComod.carrier := LinearMap.toSpanSingleton k _ (f₀.toFun x₀)
  let r₀ : vectorTuple (fun _ : Fin 1 => 𝟙_ (FDComod.{u, u} k k)) ⟶ single N :=
    fromVectors (V := 𝟙_ (FDComod.{u, u} k k)) (N := N) L (fun c => Submodule.smul_mem _ c h₀)
      (fun c => (map_smul N.diff c _).trans ((congrArg (c • ·) hd).trans (smul_zero c)))
        fun c => (coact_eq_tmul_one _ _).trans rfl
  have hr : fromElements (V := fun _ : Fin 1 => 𝟙_ (FDComod k k)) (fun _ => (1 : k)) ≫ r₀ = f := by
    refine ComoduleTuple.hom_ext (funext fun i => i.elim0) fun j => toFun_eq_of_vectors fun v => ?_
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    refine (comp_toFun_zeroElems _ r₀ v 0).trans ((one_smul k (f₀.toFun x₀)).trans ?_)
    exact congrArg f₀.toFun (funext fun i => i.elim0)
  have : (toFinPtd k k).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) r₀ :=
    isHomLift_of_forall _ _ fun _ => rfl
  let r : repColour (𝟙_ (FDComod.{u, u} k k)) ⟶ point N := ⟨r₀, this⟩
  let d := desc (x := point N) (y := repColour (𝟙_ (FDComod.{u, u} k k))) hf (fromElements
        (V := fun _ : Fin 1 => 𝟙_ (FDComod k k)) fun _ => (1 : k))
          (funext fun i : Fin 0 => i.elim0)
  have hd : f ≫ d.1 = fromElements (V := fun _ : Fin 1 => 𝟙_ (FDComod k k)) fun _ => (1 : k) :=
    fac_desc
  refine ⟨r, colourHom_ext hf ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ r₀) hd).trans
    (hr.trans (Category.comp_id f).symm))), ?_⟩
  obtain ⟨g, hg⟩ := (degreeZeroPoint k k).map_surjective (r ≫ d)
  have hr' : mapVectors g = r₀ ≫ d.1 := congrArg Subtype.val hg
  have hg' : fromElements (V := fun _ : Fin 1 => 𝟙_ (FDComod k k)) (fun _ => (1 : k)) ≫
      mapVectors g = fromElements (V := fun _ : Fin 1 => 𝟙_ (FDComod k k)) (fun _ => (1 : k)) :=
    (congrArg (_ ≫ ·) hr').trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ d.1) hr).trans hd))
  have h₁ : FDComod.Hom.toLinearMap g (1 : k) = (1 : k) :=
    congrArg (fun F => onVectors F finZeroElim 0)
      ((fromElements_comp _ (mapVectors g)).symm.trans hg')
  have : g = 𝟙 _ := FDComod.hom_ext (LinearMap.ext_ring h₁)
  exact hg.symm.trans ((congrArg _ this).trans ((degreeZeroPoint k k).map_id _))

/-- The vector `1` is the unit. -/
instance : IsIso (elementColour (V := 𝟙_ (FDComod.{u, u} k k)) (1 : k)) :=
  isIso_desc_fromElements _

/-- The vector space of a representation. -/
abbrev forgetRep (V : FDComod.{u, u} k H) : FDComod.{u, u} k k :=
  V.restrict (Bialgebra.counitBialgHom k H : H →ₗc[k] k)

/-- A vector of a representation, as a map from the unit. -/
def vectorColour {V : FDComod.{u, u} k H} (v : V.carrier) :
    𝟙_ (ComplexColours k k) ⟶ (forgetColours k H).obj (repColour V) :=
  elementColour (V := forgetRep V) v

/-- Maps of representations act on vectors. -/
theorem vectorColour_comp {V W : FDComod.{u, u} k H} (v : V.carrier) (f : V ⟶ W) :
    vectorColour v ≫ (forgetColours k H).map (repColourMap f) =
      vectorColour (FDComod.Hom.toLinearMap f v) :=
  elementColour_comp (V := forgetRep V) (W := forgetRep W) v (FDComod.restrictHom _ f)

variable (V W : FDComod.{u, u} k H)

/-- The two members of a pair of representations. -/
theorem isColourPair_projHom : IsColourPair (hP := isOperatorCategory_toFinPtd k H)
    (x := repColour V) (y := repColour W) (projHom (fun a => degreeZero (![V, W] a)) 0)
      (projHom (fun a => degreeZero (![V, W] a)) 1) := by
  have h₀ := isStronglyCocartesian_projHom (fun a => degreeZero (![V, W] a)) 0
  have h₁ := isStronglyCocartesian_projHom (fun a => degreeZero (![V, W] a)) 1
  refine ⟨?_, isUniversalArrow_of_isStronglyCocartesian h₀,
    isUniversalArrow_of_isStronglyCocartesian h₁⟩
  refine (congrArg₂ Operators.Disjoint
    (selection_of_isHomLift (x := repColour V) _ h₀.toIsHomLift)
    (selection_of_isHomLift (x := repColour W) _ h₁.toIsHomLift)).mpr ?_
  exact (disjoint_rho (i := (0 : Fin 2)) (j := 1) (by decide)).comp _

section VectorMul

universe w v v' u'

variable {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}} {hP : IsOperatorCategory P}
  {E' : Type u'} [Category.{v'} E'] {P' : E' ⥤ FinPtd.{w}} {hP' : IsOperatorCategory P'}
  {R : OperatorMap P P'}

/-- The operation from nothing to the product of two vectors. -/
theorem unitOp_vectorMul {a : E} {x y : Colours hP} {f : a ⟶ x.1} {g : a ⟶ y.1}
    (H : Operators.Disjoint (selection (x := x) f) (selection (x := y) g)) {o : E'}
    {e : o ⟶ R.functor.obj a}
    {α : 𝟙_ (Colours hP') ⟶ (colourFunctor hP hP' R).obj x}
    {β : 𝟙_ (Colours hP') ⟶ (colourFunctor hP hP' R).obj y}
    (hα : unitOp hP' o ≫ α.1 = e ≫ R.functor.map f)
    (hβ : unitOp hP' o ≫ β.1 = e ≫ R.functor.map g) :
    unitOp hP' o ≫ (vectorMul (colourFunctor hP hP' R) α β).1 =
      e ≫ R.functor.map (combine hP f g H) := by
  have h₀ := disjoint_noPoint_selection hP' (x := unitColour hP') (unitOp hP' o)
  have h₁ : unitOp hP' o ≫ (λ_ (𝟙_ (Colours hP'))).inv.1 = combine hP' _ _ h₀ := by
    refine (congrArg (· ≫ _) (combine_unitLeft hP' (unitOp hP' o) h₀).symm).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (congrArg Subtype.val
      (λ_ (𝟙_ (Colours hP'))).hom_inv_id)).trans (Category.comp_id _))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
  refine (combine_tensorMap_assoc hP' _ _ h₀ α β _).trans ?_
  refine (congrArg (· ≫ _) ((combine_congr hP' hα hβ _).trans
    (comp_combine hP' e _ _ (disjoint_op R H)).symm)).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (e ≫ ·) (combine_tensorComparison hP hP' R f g H))

end VectorMul

variable {V W} in
/-- The tensor product of a pair of representations selects both. -/
theorem isUnion_multiply : IsColourPair.IsUnion (hP := isOperatorCategory_toFinPtd k H)
    (x := repColour V) (y := repColour W) (z := repColour (V ⊗ W))
    (projHom (fun a => degreeZero (![V, W] a)) 0) (projHom (fun a => degreeZero (![V, W] a)) 1)
      (multiply V W) := by
  have h₀ := isStronglyCocartesian_projHom (fun a => degreeZero (![V, W] a)) 0
  have h₁ := isStronglyCocartesian_projHom (fun a => degreeZero (![V, W] a)) 1
  have h := isStronglyCocartesian_multiply V W
  refine (selection_of_isHomLift (x := repColour (V ⊗ W)) _ h.toIsHomLift).trans ?_
  refine ((congrArg (_ ≫ ·) fold_two).trans (comp_union _ _ _)).trans ?_
  exact (congrArg₂ union (selection_of_isHomLift (x := repColour V) _ h₀.toIsHomLift)
    (selection_of_isHomLift (x := repColour W) _ h₁.toIsHomLift)).symm

/-- **Tensor products of representations** are products of colours, and vectors are multiplied. -/
theorem exists_vectorMul_vectorColour : ∃ s : repColour (V ⊗ W) ⟶ repColour V ⊗ repColour W,
    ∀ (v : V.carrier) (w : W.carrier),
      vectorColour (V := V ⊗ W) (v ⊗ₜ[k] w) ≫ (forgetColours k H).map s =
        vectorMul (forgetColours k H) (vectorColour v) (vectorColour w) := by
  let h := isColourPair_projHom V W
  let i := descIso (x := repColour (V ⊗ W)) (y := (repColour V ⊗ repColour W : ComplexColours k H))
    (isUniversalArrow_of_isStronglyCocartesian (isStronglyCocartesian_multiply V W))
      h.isUniversalArrow_join (isUnion_multiply.trans (selection_combine _ _ _ _).symm)
  have hi : multiply V W ≫ i.hom.1 = h.join := fac_descIso (f := multiply V W)
    (x := repColour (V ⊗ W)) (y := (repColour V ⊗ repColour W : ComplexColours k H)) (g := h.join)
  refine ⟨i.hom, fun v w => hom_ext_unitOp ?_⟩
  let u : ∀ a, (forgetRep (![V, W] a)).carrier := Fin.cons v (Fin.cons w finZeroElim)
  have key (U : FDComod.{u, u} k H) (F : vectorTuple ![V, W] ⟶ vectorTuple fun _ : Fin 1 => U)
      (t : U.carrier) (ht : onVectors (V := fun a => forgetRep (![V, W] a))
        (W := fun _ : Fin 1 => forgetRep U)
          ((ComoduleTuple.restrict (Bialgebra.counitBialgHom k H)).map F) u = fun _ => t) :
      unitOp (isOperatorCategory_toFinPtd k k) (vectorTuple (noReps k)) ≫
        (vectorColour (V := U) t).1 =
          fromElements u ≫ (restrictOperators (Bialgebra.counitBialgHom k H)).functor.map F :=
    (unitOp_elementColour (V := forgetRep U) t).trans ((congrArg fromElements ht.symm).trans
      (fromElements_comp (W := fun _ : Fin 1 => forgetRep U) u _).symm)
  refine Eq.trans ?_ (unitOp_vectorMul (R := restrictOperators (Bialgebra.counitBialgHom k H))
    (hP := isOperatorCategory_toFinPtd k H) h.disjoint (e := fromElements u) ?_ ?_).symm
  · refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (key (V ⊗ W) (multiply V W) _ ?_)).trans ?_)
    · rfl
    refine (Category.assoc _ _ _).trans (congrArg (fromElements u ≫ ·) ?_)
    exact (Functor.map_comp _ _ _).symm.trans (congrArg _ hi)
  · refine key V (projHom (fun a => degreeZero (![V, W] a)) 0) v ?_
    rfl
  · refine key W (projHom (fun a => degreeZero (![V, W] a)) 1) w ?_
    rfl

end SatakeTheory.CoarseFunctor

end
