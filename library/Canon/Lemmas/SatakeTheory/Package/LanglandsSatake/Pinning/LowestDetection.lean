import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.DeterminantFrame
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.LowestCharts
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.ShrunkChart
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.TwoCharts

/-!
# The determinant class does not kill the lowest weight

On two affine spaces with frames of a line bundle let an irreducible subvariety be a coordinate
subspace, the quotient of the frames vanishing at a point of it in the second space. Then the
Chern class of the bundle does not kill a class of the least degree of the intermediate extension
of the subvariety that is seen on the second space. For the big cells at the highest and at the
lowest translation of an orbit this is the non-vanishing of the determinant class on the lowest
weight of the intersection cohomology.

## Main results

* `LanglandsSatake.classOfDim_chernClass_comp_ne_zero_of_affineSpaces`: on two affine spaces.
* `LanglandsSatake.exists_determinantClass_comp_ne_zero`: on the lowest weight.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Abelian Limits Opposite DerivedGeometry ClassicalLanglands
  LanglandsStatement SheafOfModules

namespace SatakePackage.LanglandsSatake

open SatakePackage

attribute [local instance] sectionsAlgebra ClassicalLanglands.opRing SheafOfModules.hasExt

attribute [local instance 2000] ClassicalLanglands.opModule

attribute [local instance low] SubmonoidClass.instPow OneMemClass.one ZeroMemClass.zero
  AddSubgroupClass.sub

section TwoSpaces

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} in
/-- A class vanishing on an open vanishes on a smaller one. -/
theorem ofLE_comp_eq_zero {O A : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {U V W : X.left.Opens} (hUV : U ≤ V) (hVW : V ≤ W) (hUW : U ≤ W) {q : ℕ}
    (x : Ext.{u} (sectionsSupportedIn O W) A q)
    (hx : (Ext.mk₀ (sectionsSupportedInOfLE O hVW)).comp x (zero_add q) = 0) :
    (Ext.mk₀ (sectionsSupportedInOfLE O hUW)).comp x (zero_add q) = 0 := by
  have h : sectionsSupportedInOfLE O hUW =
      sectionsSupportedInOfLE O hUV ≫ sectionsSupportedInOfLE O hVW := by
    rw [← cancel_mono (sectionsSupportedInι O W), Category.assoc, sectionsSupportedInOfLE_ι,
      sectionsSupportedInOfLE_ι, sectionsSupportedInOfLE_ι]
  rw [h, ← Ext.mk₀_comp_mk₀_assoc, hx, Ext.comp_zero]

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom] {L : X.left.Modules} (hL : HasFrames L)
  {U V : X.left.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) {e : Γ(L, U)} {e' : Γ(L, V)}
  (he : IsFrame L e) (he' : IsFrame L e') {h : Γ(X.left, V)}
  (hunit : IsUnit (restrictFun (inf_le_right : U ⊓ V ≤ V) h))
  (hchange : L.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op e' =
    restrictFun (inf_le_right : U ⊓ V ≤ V) h •
      L.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op e)
  {Y : Set X.left} (hY : IsLocallyClosed Y) (hirr : IsIrreducible Y)
  {A : SheafOfModules.{u} (differentialOperatorSheaf X)}
  (hA : IsIntermediateExtensionOfStructure X Y A) (hqc : isQuasicoherentDModule X A)
  (hUY : (U : Set X.left) ⊆ coborder Y) (hVY : (V : Set X.left) ⊆ coborder Y) {d q : ℕ}
  (φ : MvPolynomial (Fin d ⊕ Fin q) k ≃ₐ[k] Γ(X.left, U))
  (φ' : MvPolynomial (Fin d ⊕ Fin q) k ≃ₐ[k] Γ(X.left, V))
  (hS : ∀ x ∈ U, x ∈ Y ↔ ∀ j, x ∉ X.left.basicOpen (φ (MvPolynomial.X (Sum.inr j))))
  (hS' : ∀ x ∈ V, x ∈ Y ↔ ∀ j, x ∉ X.left.basicOpen (φ' (MvPolynomial.X (Sum.inr j))))
  {x₀ x₁ : X.left} (hx₀ : x₀ ∈ V) (hx₀Y : ∀ j, x₀ ∉ X.left.basicOpen (φ' (MvPolynomial.X (.inr j))))
  (hx₀h : x₀ ∉ X.left.basicOpen h) (hx₁ : x₁ ∈ U ⊓ V) (hx₁Y : x₁ ∈ Y) {n : ℕ}
  (hUn : U ≤ dimensionLocus X n) (hVn : V ≤ dimensionLocus X n)

include hL hU hV he he' hunit hchange hY hirr hA hqc hUY hVY φ φ' hS hS' hx₀ hx₀Y hx₀h hx₁ hx₁Y
  hUn hVn in
/-- **The Chern class on two affine spaces** does not kill a class of degree `q` seen on the
second. -/
theorem classOfDim_chernClass_comp_ne_zero_of_affineSpaces
    (x : Ext.{u} (structureModuleOfDim X n) A q)
    (hx : (Ext.mk₀ (sectionsSupportedInOfLE (structureModule X) hVn)).comp x (zero_add q) ≠ 0) :
    (classOfDim X (chernClass X L hL) n).comp x (rfl : 2 + q = 2 + q) ≠ 0 := by
  have hx₁' := (hS' x₁ hx₁.2).1 hx₁Y
  obtain ⟨f, hf, hfU⟩ :=
    exists_notMem_subspaceIdeal_basicOpen_le hV φ' hx₁.2 hx₁' (T := U ⊓ V) hx₁
  have hle : U ⊓ V ≤ X.left.basicOpen h := by
    have h1 := Scheme.basicOpen_of_isUnit X.left hunit
    rw [Scheme.basicOpen_res] at h1
    exact h1.ge.trans inf_le_right
  have hh := sub_algebraMap_notMem_subspaceIdeal φ' hx₁.2 hx₁' hx₀ hx₀Y hx₀h (hle hx₁)
  obtain ⟨ψ⟩ := exists_deltaEquiv_cellSections φ' hV hY hirr hA hVY hS'
  obtain ⟨W, hW, hWf, -, hWnoeth, hWext, hinj⟩ := exists_shrunkChart hV φ' hqc ψ hh hf
  have hWU : W.1 ≤ U ⊓ V := hWf.trans hfU
  have := isNoetherianRing_cellOperators φ hU
  have := isNoetherianRing_cellOperators φ' hV
  have : HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U))) :=
    inferInstance
  obtain ⟨hlow, hline⟩ := hWext
  have hu : IsUnit (restrictFun hW h) := by
    have h1 := hunit.map (restrictFun hWU)
    rwa [restrictFun_restrictFun] at h1
  have hg : L.presheaf.map (homOfLE (hWU.trans inf_le_right)).op e' =
      (hu.unit : Γ(X.left, W.1)) • L.presheaf.map (homOfLE (hWU.trans inf_le_left)).op e := by
    have h1 := congrArg (L.presheaf.map (homOfLE hWU).op) hchange
    erw [Scheme.Modules.map_smul] at h1
    simp only [← Functor.map_comp_apply, ← op_comp, homOfLE_comp] at h1
    rw [hu.unit_spec]
    exact h1
  refine classOfDim_chernClass_comp_ne_zero hL hU hV he he' W hWU hu.unit hg hqc
    (subsingleton_ext_cellSections φ hU hY hirr hA hUY hS
      (Nat.succ_ne_self q ∘ Eq.trans (add_comm q 1)))
    (subsingleton_ext_cellSections φ' hV hY hirr hA hVY hS'
      (Nat.succ_ne_self q ∘ Eq.trans (add_comm q 1))) hlow (hline hu.unit hu.unit_spec) hUn hVn x
    fun h0 => hx (hinj _ ?_)
  refine Eq.trans ?_ h0
  rw [Ext.mk₀_comp_mk₀_assoc]
  congr 2

end TwoSpaces

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient

open LanglandsStatement.MatrixRealisation _root_.LanglandsStatement.MatrixRealisation

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {N : ℕ}

include hG in
/-- **The determinant class of a separating place does not kill the lowest weight.** A
class of degree `⟨2ρ, y⟩` of `IC_μ` not zero on the closure of `S_y`, `y` antidominant in the
orbit of `μ`, has a component whose product
with the class of a place separating `t^y` from `t^μ` is not zero. -/
theorem exists_determinantClass_comp_ne_zero
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))} {μ y : X →+ ℤ}
    (hμ : P.IsDominant μ) (hy : P.IsDominant (-y))
    (hyμ : P.grassmannianPoint y ∈ P.arcOrbit μ) (hA : ρ.IsIntersectionCohomology P N μ A)
    (hby : ρ.IsBounded N (P.loopPoint y)) (j : Fin ρ.count)
    (hne : ρ.window N (P.loopPoint μ) j ≠ ρ.window N (P.loopPoint y) j)
    {v : (pointPushforward (ρ.latticeAmbient N k) (y P.twoRho)).obj A}
    (hv : ((deRhamRestriction (ρ.latticeAmbient N k) (ρ.isClosed_semiInfiniteClosure P N y)
      (y P.twoRho)).app A).hom v ≠ 0) :
    ∃ (n : ℕ) (m : { m : ℕ // (m : ℤ) = (n : ℤ) + y P.twoRho }),
      (classOfDim (ρ.latticeAmbient N k) (ρ.determinantClass j N) n).comp (v n m)
        (rfl : 2 + m.1 = 2 + m.1) ≠ 0 := by
  have : Algebra.Smooth k H := hG.1
  let F : ∀ i, FDComod.WeightFrame P.torus (ρ.coeff i) := fun i =>
    (FDComod.exists_weightFrame P.torus (ρ.isComatrix i)).some
  obtain ⟨d, q, φ, φ', hdeg, hUn, hVn, horigin, hcobU, hcobV, hS, hS', z, hzY, hz⟩ :=
    exists_lowestCharts hG P ρ F hμ hy hyμ hA.1 hby
  obtain ⟨eU, eV, h, heU, heV, hunit, hchange, hh⟩ := exists_determinantFrames F hA.1 hby j hne
  have hy₀ := loopClosedPoint_mem_cellOpen F y hby
  obtain ⟨m, hm⟩ := exists_restriction_ne_zero_of_closure hG P ρ hμ hy hyμ hA hv
    hy₀ (hVn hy₀)
  obtain ⟨m, hmn⟩ := m
  obtain rfl : m = q := by exact_mod_cast hmn.trans hdeg
  rw [ρ.determinantClass_eq]
  refine ⟨d + m, ⟨m, hmn⟩, classOfDim_chernClass_comp_ne_zero_of_affineSpaces
    (ρ.hasFrames_subspaceLine j N) (isAffineOpen_cellOpen F μ N) (isAffineOpen_cellOpen F y N)
    heU heV hunit hchange (ρ.isLocallyClosed_schubertCell P μ)
    (ρ.isIrreducible_schubertCell hG P hμ hA.1) hA.2 hA.2.isHolonomic.isQuasicoherent
    hcobU hcobV φ φ' hS hS' hy₀ (fun l => horigin _) hh hz hzY hUn hVn _
    fun h0 => hm (ofLE_comp_eq_zero inf_le_right hVn inf_le_left _ h0)⟩

end SatakePackage.LanglandsSatake

end
