import Canon.Lemmas.ClassicalLanglands.LocalFrame.AffineSubscheme
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PowerBasis
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ChartMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.OperatorFibre
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.PointFunctions

/-!
# Functions act on the operators from both sides

Functions on an affine open of a smooth scheme act on the crystal of the differential operators
there from the right, and functions on a chart act on its sections over the chart.  If two functions
act alike on a section that generates the functions, then they are equal, since they have the same
values at all points.

## Main results

* `SatakeTheory.CoarseFunctor.not_mem_basicOpen_of_comp`: the values at a point.
* `SatakeTheory.CoarseFunctor.functionAt_eq_of_comp`: functions that act alike are equal.
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack Opposite
  Simplicial SSet
open DeRhamCrystal (parameters)
open DerivedGeometry.SmoothCrystals (fromKFlat operatorSections)
open LanglandsTheory.CrystalPoint (finiteTypePoints isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open LanglandsStatement (chartPoint exists_hom_of_comp_eq)

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] sectionsAlgebra smooth_of_fullSubcategory isSeparated_of_fullSubcategory

section Affine

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : X.left.Opens}
  (hW : IsAffineOpen W)

include hW in
/-- The constants on an affine open are constants on a chart. -/
theorem map_algebraMap_sections {A : Type u} [CommRing A] [Algebra k A] {ψ : Γ(X.left, W) →+* A}
    {c : parameters (CommAlgCat.of k A) ⟶ X}
    (hc : c.left = Spec.map (CommRingCat.ofHom ψ) ≫ hW.fromSpec) (r : k) :
    ψ (algebraMap k Γ(X.left, W) r) = algebraMap k A r := by
  have h : CommRingCat.ofHom (algebraMap k Γ(X.left, W)) ≫ CommRingCat.ofHom ψ =
      CommRingCat.ofHom (algebraMap k A) := by
    refine Spec.map_injective ((Spec.map_comp _ _).trans ?_)
    rw [← fromSpec_comp_hom X hW, ← Category.assoc, ← hc]
    exact Over.w c
  exact congr($h r)

/-- A function is invertible at the rational points where it has a value that is not zero. -/
theorem ratPointImage_mem_basicOpen {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
    {χ : Γ(X.left, W) →+* k} (hx : x.left = Spec.map (CommRingCat.ofHom χ) ≫ hW.fromSpec)
    {f : Γ(X.left, W)} (hf : χ f ≠ 0) : ratPointImage x ∈ X.left.basicOpen f := by
  let z := Spec.map (CommRingCat.ofHom χ) (IsLocalRing.closedPoint k)
  have h : z ∈ hW.fromSpec ⁻¹ᵁ X.left.basicOpen f := by
    rw [hW.fromSpec_preimage_basicOpen]
    exact fun h => h hf.isUnit
  have e : ratPointImage x = hW.fromSpec z :=
    congrArg (fun g : Spec (CommRingCat.of k) ⟶ X.left => g (IsLocalRing.closedPoint k)) hx
  exact e ▸ h

variable [CharZero k] [Smooth X.hom] [X.left.IsSeparated]

/-- Constants act on the operators from the right as scalars. -/
theorem timesOperator_algebraMap (c : k) :
    timesOperator hW hW le_rfl (functionOperator W (algebraMap k Γ(X.left, W) c)) =
      c • 𝟙 (extendOperators hW) := by
  refine ObjectProperty.hom_ext _ (extendUnit_hom_ext fun V
    (r : differentialOperatorsOn X (W ⊓ V)) => ?_)
  have h : restrictOperators X (inf_le_left : W ⊓ V ≤ W)
      (functionOperator W (algebraMap k Γ(X.left, W) c)) =
        algebraMap k (differentialOperatorsOn X (W ⊓ V)) c :=
    (congrArg (restrictOperators X inf_le_left) (constantOperator_eq_mulOn W c).symm).trans
      ((restrictOperators X inf_le_left).commutes c)
  refine (timesOperator_app hW _ r).trans ((congrArg (r * ·) h).trans
    ((Algebra.commutes c r).symm.trans ?_))
  exact congrArg (fun P : differentialOperatorsOn X (W ⊓ V) => P * r)
    ((restrictOperators X inf_le_right).commutes c).symm

/-- Multiplication by a function from the right is invertible where the function is. -/
theorem isIso_operatorSections_functionOperator (f : Γ(X.left, W)) :
    IsIso ((operatorSections (X.left.basicOpen f)).map
      (timesOperator hW hW le_rfl (functionOperator W f))) := by
  have h : X.left.basicOpen f ≤ W := X.left.basicOpen_le f
  have hf : IsAffineOpen (X.left.basicOpen f) := hW.basicOpen f
  have hu : IsUnit (resOperators h (functionOperator W f)) := by
    rw [resOperators_functionOperator]
    exact (RingedSpace.isUnit_res_basicOpen _ f).map _
  have h₁ := isIso_operatorSections_timesOperator (V := X.left.basicOpen f) hW hf h inf_le_right
    isUnit_one
  have h₂ := isIso_operatorSections_timesOperator (V := X.left.basicOpen f) hW hf h inf_le_right hu
  rw [← mul_one (resOperators h _), ← timesOperator_comp hW hW hf le_rfl h, Functor.map_comp] at h₂
  exact IsIso.of_isIso_comp_right _ ((operatorSections (X.left.basicOpen f)).map
    (timesOperator hW hf h 1))

end Affine

variable {k : Type u} [Field k] [CharZero k]
  [hD : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    StableHomotopy (isStableCategory_qcoh (schemePrestack X.obj).deRham)}
  {X : (smoothSeparatedFiniteType k).FullSubcategory} {U : Prestack k}
  {d : U ⟶ (schemePrestack X.obj).deRham}

/-- Scalars act on the sections of pullbacks of crystals of D-modules. -/
theorem comp_crystalOf_map_smul_id
    (hL : ∀ K (c : k), (E X).map (c • 𝟙 K) = sectionScalar ((E X).obj K) c) {M : DModule X.obj}
    (a : unitObject U ⟶ (hoPull d).obj ((crystalOf E X).obj M)) (c : k) :
    a ≫ (hoPull d).map ((crystalOf E X).map (c • 𝟙 M)) = c • a := by
  have h : (crystalOf E X).map (c • 𝟙 M) = sectionScalar ((crystalOf E X).obj M) c := by
    refine (congrArg (E X).map ?_).trans (hL _ c)
    rw [CategoryTheory.Functor.map_smul, CategoryTheory.Functor.map_id]
  have h' : (hoPull d).map (sectionScalar ((crystalOf E X).obj M) c) =
      sectionScalar ((hoPull d).obj ((crystalOf E X).obj M)) c :=
    map_underlyingPullback_sectionScalar d _ c
  rw [h, h']
  refine (sectionScalar_comp a c).symm.trans ?_
  rw [sectionScalar_unitObject]
  exact (Linear.smul_comp _ _ _ c (𝟙 _) a).trans (congrArg (c • ·) (Category.id_comp a))

variable [X.obj.left.IsSeparated] {W : X.obj.left.Opens} (hE : ∀ X, (E X).IsEquivalence)
  (hL : ∀ X K (c : k), (E X).map (c • 𝟙 K) = sectionScalar ((E X).obj K) c)
  (hT : ∀ {X Y : (smoothSeparatedFiniteType k).FullSubcategory} (f : Y ⟶ X),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y ≅
      ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E X) ⋙ hoPull ((schemeDeRham k).map f.hom)))
  (hW : IsAffineOpen W)
  {a : unitObject U ⟶ (hoPull d).obj ((crystalOf E X).obj (extendOperators hW))}
  {κ : End (unitObject U)} {f : Γ(X.obj.left, W)}

include hE hL hT

/-- A function on a chart that acts on a section like `f` from the right has the value of `f` at the
points where the section is not zero. -/
theorem not_mem_basicOpen_of_comp {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X.obj}
    {r : point k ⟶ U} (hz : toPoint _ ≫ r ≫ d = (schemeDeRham k).map x)
    (ha : (hoPull r).map a ≠ 0) {c : k} (hκ : (hoPull r).map κ = c • 𝟙 _)
    (h : κ ≫ a = a ≫ (hoPull d).map ((crystalOf E X).map
      (timesOperator hW hW le_rfl (functionOperator W f)))) :
    ratPointImage x ∉ X.obj.left.basicOpen (f - algebraMap k Γ(X.obj.left, W) c) := by
  intro hx
  have : (E X).IsEquivalence := hE X
  have : (E X).Additive := Functor.additive_of_preserves_binary_products _
  let g : Γ(X.obj.left, W) := f - algebraMap k Γ(X.obj.left, W) c
  let D (P : OperatorsOn W) := (hoPull d).map ((crystalOf E X).map (timesOperator hW hW le_rfl P))
  have hD : D (functionOperator W f) =
      D (functionOperator W g) + (hoPull d).map ((crystalOf E X).map (c • 𝟙 _)) := by
    rw [← Functor.map_add, ← Functor.map_add, ← timesOperator_algebraMap hW, ← timesOperator_add,
      ← map_add, sub_add_cancel]
  have h₁ : κ ≫ a = a ≫ D (functionOperator W g) + c • a :=
    h.trans ((congrArg (a ≫ ·) hD).trans ((Preadditive.comp_add _ _ _ _ _ _).trans
      (congrArg (_ + ·) (comp_crystalOf_map_smul_id (hL X) a c))))
  have h₂ : (hoPull r).map a ≫ (hoPull r).map (D (functionOperator W g)) = 0 := by
    have h₃ := congrArg (hoPull r).map h₁
    rw [Functor.map_add, Functor.map_comp, Functor.map_comp, hκ, Functor.map_smul,
      Linear.smul_comp, Category.id_comp] at h₃
    exact right_eq_add.1 h₃
  have := isIso_fibre_crystalOf hT (x := ObjectProperty.homMk x) hz (hW.basicOpen g) hx _
    (isIso_operatorSections_functionOperator hW g)
  have : IsIso ((hoPull r).map (D (functionOperator W g))) :=
    (NatIso.isIso_map_iff (hoPullComp (f := r) (g := d) rfl) _).2 this
  exact ha ((Preadditive.IsIso.comp_right_eq_zero _ _).1 h₂)

/-- **Functions that act on a generator alike from both sides are equal**: let `a` be a section over
a chart of the crystal of the operators on an affine open `W`, mapped to a generator of the crystal
of the functions. If the function `κ` on the chart acts on `a` like `f` from the right, then its
value is `f`. -/
theorem functionAt_eq_of_comp [IsAlgClosed k] {p : ReductionPoint X.obj}
    (ψ : Γ(X.obj.left, W) ≃+* p.1.obj) {c : (algSpec (CommRingCat.of k)).obj (op p.1.obj) ⟶ X.obj}
    (hc : c.left = Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ hW.fromSpec)
    (hp : ReductionPoint.reductionInclusion p.1.obj ≫ c = p.2)
    {y : (dgPoints U : SSet.{u + 1}) _⦋0⦌} (hy' : IsOverResolution y p.1.obj)
    (hd : (dgPointsMap d).app _ y =
      (finiteTypePoints X.obj).app (op ⦋0⦌) (nerveEquiv.symm p))
    (ha : IsIso (a ≫ (hoPull d).map ((crystalOf E X).map (timesFunction hW 1))))
    (h : κ ≫ a = a ≫ (hoPull d).map ((crystalOf E X).map
      (timesOperator hW hW le_rfl (functionOperator W f)))) :
    functionAt hy' κ = ψ f := by
  have : Algebra.FiniteType k p.1.obj := p.1.property
  have : IsReduced p.1.obj := by
    have := isReduced_of_smooth X.obj.hom
    exact isReduced_of_injective ψ.symm ψ.symm.injective
  -- The functions are compared at the rational points of the chart.
  refine sub_eq_zero.1 (IsReduced.eq_zero _ (HopfPoint.isNilpotent_of_forall_algHom_eq_zero
    (k := k) k fun e => ?_))
  rw [map_sub, sub_eq_zero]
  obtain ⟨x, z, v, hx, hz, hv, hzv⟩ := exists_deRhamPoint (algHomEquivSpec e ≫ c)
  obtain ⟨m, hm⟩ := exists_hom_of_comp_eq (x' := chartPoint k (algHomEquivSpec e ≫ c)) hp rfl e rfl
  obtain ⟨r, rfl, ε, hε⟩ := exists_chartMap hv hd hzv m
  have hv' := isOverResolution_of_finiteTypePoints hzv
  have h₀ : functionAt hv' (pullFunction r κ) = e (functionAt hy' κ) :=
    (functionAt_pullFunction hy' hv' ε hε κ).trans congr($hm (functionAt hy' κ))
  by_contra hne
  refine not_mem_basicOpen_of_comp hE hL hT hW hz (map_ne_zero_of_isIso_comp hv' ha)
    (hoPull_map_eq_smul_id hv' hv h₀) h (ratPointImage_mem_basicOpen hW
      (χ := (e : p.1.obj →+* k).comp ψ.toRingHom) ?_ ?_)
  · have h₁ : CommRingCat.ofHom ((e : p.1.obj →+* k).comp ψ.toRingHom) =
        CommRingCat.ofHom ψ.toRingHom ≫ CommRingCat.ofHom (e : p.1.obj →+* k) := rfl
    rw [h₁, Spec.map_comp, Category.assoc, ← hc]
    exact hx.symm
  · have h₁ : e (ψ (algebraMap k Γ(X.obj.left, W) (e (functionAt hy' κ)))) =
        e (functionAt hy' κ) :=
      (congrArg e (map_algebraMap_sections hW hc _)).trans (e.commutes _)
    rw [map_sub, sub_ne_zero]
    exact fun h₂ => hne (h₁.symm.trans h₂.symm)

end SatakeTheory.CoarseFunctor

end
