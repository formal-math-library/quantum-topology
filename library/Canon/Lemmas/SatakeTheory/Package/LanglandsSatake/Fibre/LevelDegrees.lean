import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.BottomClasses
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ClassDegrees
import Mathlib.Algebra.EuclideanDomain.Defs

/-!
# Which `Ext` degrees the classes of a level have

An element of degree `e` of the total pushforward to the point gives classes on the parts of the
space: on the part of dimension `n` their `Ext` degree is `n + e`. Isomorphisms of spaces respect
this.

## Main results

* `LanglandsSatake.classesEquiv_mem_degreeClasses`: on a level.
* `LanglandsSatake.windowClasses_mem_degreeClasses`: on a bottom window.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.StableSystemCat
  TopologicalSpace AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsStatement.MatrixRealisation

open scoped DirectSum

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] SheafOfModules.hasExt smooth_latticeAmbient isProper_latticeAmbient
  smooth_graphAmbient

section Parts

universe w v u'

variable {k : Type w} [Field k] {C : Type u'} [Category.{v} C] [Abelian C] [Linear k C]
  [HasExt.{w} C] {O : C} {P : ℕ → C} {T : C ⥤ ModuleCat.{w} k} (hT : T = partsTotal P)
  {i : ∀ n, P n ⟶ O} {r : ∀ n, O ⟶ P n} {S : Finset ℕ} (hS : ∀ n, n ∉ S → IsZero (P n))
  (hir : ∀ n, i n ≫ r n = 𝟙 _) (hne : ∀ m n, m ≠ n → i m ≫ r n = 0)
  (hsum : ∑ n ∈ S, r n ≫ i n = 𝟙 O) {M : C} {E : T.obj M ≃ₗ[k] ⨁ p, Ext O M p}
  (hE : E = partsEquiv hT M hS hir hne hsum)

include hE in
/-- The members of an element of one degree are fixed by the maps that fix the classes from the
parts which have that degree. -/
theorem comparison_comp_mk₀ {g : T.Grading ℤ}
    (hg : (⟨T, g⟩ : Σ T : C ⥤ ModuleCat.{w} k, T.Grading ℤ) =
      ⟨partsTotal P, Functor.integerSumGrading fun e => moduleProduct fun n =>
        IntExt.functor k (P n) ((n : ℤ) + e)⟩)
    {e : ℤ} {z : T.obj M} (hz : z ∈ g.part M e) {p : ℕ} {q : M ⟶ M}
    (hq : ∀ n : ℕ, (n : ℤ) + e = p → ∀ y : Ext (P n) M p,
      ((Ext.mk₀ (r n)).comp y (zero_add p)).comp (Ext.mk₀ q) (add_zero p) =
        (Ext.mk₀ (r n)).comp y (zero_add p)) :
    (E z p).comp (Ext.mk₀ q) (add_zero p) = E z p := by
  subst hT
  obtain rfl := eq_of_heq (Sigma.mk.inj hg).2
  obtain ⟨(w : ∀ n : ℕ, IntExt (P n) M ((n : ℤ) + e)), hw⟩ := hz
  let L : (partsTotal (k := k) P).obj M →ₗ[k] Ext O M p :=
    DirectSum.component k ℕ _ p ∘ₗ E.toLinearMap
  change (Ext.mk₀ q).postcompOfLinear k O (add_zero p) (L z) = L z
  rw [← sum_partAt rfl M hS e w hw, map_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rcases lt_or_ge ((n : ℤ) + e) 0 with hlt | hle
  · rw [show w n = 0 from funext fun q => absurd q.2 (by omega), map_zero, map_zero, map_zero]
  obtain ⟨p', hp'⟩ := Int.eq_ofNat_of_zero_le hle
  have h : L (partAt rfl M n e (w n)) = DirectSum.component k ℕ (fun p => Ext O M p) p
      (DirectSum.lof k ℕ (fun p => Ext O M p) p' ((Ext.mk₀ (r n)).comp (w n ⟨p', hp'.symm⟩)
        (zero_add p'))) :=
    congrArg (DirectSum.component k ℕ _ p) (comparison_part rfl rfl hS hir hne hsum hE hp'.symm _)
  rw [h]
  by_cases hpp : p' = p
  · subst hpp
    rw [DirectSum.component.lof_self]
    exact hq n hp' _
  · rw [DirectSum.component.of, dif_neg hpp, map_zero]

omit [Linear k C] in
/-- Exact functors keep the classes that are fixed by a map. -/
theorem mapExactFunctor_comp_eq_self {D : Type*} [Category* D] [Abelian D] [HasExt D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] {A : C} {n : ℕ}
    {x : Ext A M n} {p : M ⟶ M} (hx : x.comp (Ext.mk₀ p) (add_zero n) = x)
    {q : F.obj M ⟶ F.obj M} (hq : F.map p = q) :
    (x.mapExactFunctor F).comp (Ext.mk₀ q) (add_zero n) = x.mapExactFunctor F := by
  subst hq
  conv_rhs => rw [← hx]
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]

end Parts

/-- A family is of degree `e` when each member is fixed by the part of its dimension. -/
theorem mem_degreeClasses_iff_forall {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    [Smooth X.hom] {e : ℤ} {A M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {x : ∀ n, Ext A M n} :
    x ∈ degreeClasses e A M ↔ ∀ n, (x n).comp (Ext.mk₀ ((clopenProjection
      (differentialOperatorSheaf X) (isClosed_degreeLocus e n)).app M)) (add_zero n) = x n :=
  ⟨fun h n => (degreeProjection_apply x n).symm.trans (congrFun (mem_degreeClasses_iff.1 h) n),
    fun h => mem_degreeClasses_iff.2 (funext fun n => (degreeProjection_apply x n).trans (h n))⟩

section Clopen

variable {T : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}) {W : Opens T}

/-- The projection of a clopen part is the identity on the sections supported in it. -/
theorem clopenProjection_app_sectionsSupportedIn (hW : IsClosed (W : Set T))
    (M : SheafOfModules.{u} R) :
    (clopenProjection R hW).app (sectionsSupportedIn M W) = 𝟙 _ := by
  let ι := extendFromClopenSection R hW M
  let r := (extendFromOpenUnit W R).app M
  have hρι : ι ≫ r = 𝟙 _ := extendFromClopenSection_unit R hW M
  have : IsSplitMono ι := IsSplitMono.mk' ⟨r, hρι⟩
  have hπ : (clopenProjection R hW).app ((extendFromOpen W R).obj M) = 𝟙 _ := by
    rw [← cancel_mono ι]
    refine Eq.trans ((clopenProjection R hW).naturality ι).symm ?_
    change ι ≫ r ≫ ι = _
    rw [← Category.assoc, hρι]
    rfl
  let θ := extendFromOpenSupportedIso hW M
  refine (cancel_epi θ.hom).1 (((clopenProjection R hW).naturality θ.hom).trans ?_)
  rw [hπ]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

end Clopen

section Level

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
  [QuasiCompact X.hom]

omit [CharZero k] [QuasiCompact X.hom] in
/-- The projection of a part of one dimension is the identity on the functions of that part. -/
theorem clopenProjection_app_structureModuleOfDim (n : ℕ) :
    (clopenProjection (differentialOperatorSheaf X) (isClosed_dimensionLocus' X n)).app
      (structureModuleOfDim X n) = 𝟙 _ :=
  clopenProjection_app_sectionsSupportedIn _ (isClosed_dimensionLocus' X n) (structureModule X)

variable (M : SheafOfModules.{u} (differentialOperatorSheaf X))

omit [CharZero k] [QuasiCompact X.hom] in
/-- A class out of the functions of the part of dimension `n`, in the degree `n + e`, is of degree
`e` as a class out of all functions. -/
theorem retraction_comp_mem_degreeClasses {n p : ℕ} {e : ℤ} (hp : (n : ℤ) + e = p)
    (z : Ext (structureModuleOfDim X n) M p) :
    ((Ext.mk₀ (structureModuleRetraction X n)).comp z (zero_add p)).comp
        (Ext.mk₀ ((clopenProjection (differentialOperatorSheaf X)
          (isClosed_degreeLocus e p)).app M)) (add_zero p) =
      (Ext.mk₀ (structureModuleRetraction X n)).comp z (zero_add p) := by
  have hD : z.comp (Ext.mk₀ ((clopenProjection (differentialOperatorSheaf X)
      (isClosed_dimensionLocus' X n)).app M)) (add_zero p) = z := by
    rw [← mk₀_clopenProjection_comp (isClosed_dimensionLocus' X n) z,
      clopenProjection_app_structureModuleOfDim]
    exact Ext.mk₀_id_comp z
  rw [Ext.comp_assoc_of_third_deg_zero]
  refine congrArg (fun t => (Ext.mk₀ (structureModuleRetraction X n)).comp t (zero_add p)) ?_
  conv_lhs => rw [← hD]
  rw [comp_clopenProjection_comp, clopenProjection_congr (W' := dimensionLocus X n)
    (inf_eq_left.2 fun x hx => (mem_degreeLocus_iff hx).2 hp) _ (isClosed_dimensionLocus' X n)]
  exact hD

/-- **The classes of degree `e` of a level have degree `e`.** -/
theorem classesEquiv_mem_degreeClasses {e : ℤ} {z : (totalPointPushforward X).obj M}
    (hz : z ∈ (totalPointPushforwardGrading X).part M e) :
    (fun n => classesEquiv X M z n) ∈ degreeClasses e (structureModule X) M :=
  mem_degreeClasses_iff_forall.2 fun _ =>
    comparison_comp_mk₀ (C := SheafOfModules.{u} (differentialOperatorSheaf X))
      (totalPointPushforward_eq X) (isZero_structureModuleOfDim X)
      sectionsSupportedInι_retraction_self
      (fun _ _ h => sectionsSupportedInι_retraction_of_ne h) (sum_retraction_comp X)
      (E := classesEquiv X M) rfl (g := totalPointPushforwardGrading X) rfl hz
      fun _ hn y => retraction_comp_mem_degreeClasses X M hn y

end Level

section Transport

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [Smooth Y.hom] (g : X ⟶ Y) [IsIso g] [PreservesFiniteLimits (modulePullback g)]
  [PreservesFiniteColimits (modulePullback g)]
  {A M : SheafOfModules.{u} (differentialOperatorSheaf Y)}

/-- Inverse image along an isomorphism keeps degrees. -/
theorem gradedMap_modulePullback_mem_degreeClasses {e : ℤ} {x : ∀ n, Ext A M n}
    (hx : x ∈ degreeClasses e A M) :
    LanglandsSatake.gradedMap (modulePullback g) x ∈
      degreeClasses e ((modulePullback g).obj A) ((modulePullback g).obj M) := by
  refine mem_degreeClasses_iff_forall.2 fun n => ?_
  have hW : IsClosed ((g.left ⁻¹ᵁ degreeLocus Y e n : X.left.Opens) : Set X.left) :=
    (isClosed_degreeLocus e n).preimage g.left.continuous
  have key : g.left ⁻¹ᵁ degreeLocus Y e n = degreeLocus X e n := by
    ext x
    obtain ⟨m, hm⟩ := exists_mem_dimensionLocus (X := Y) (g.left x)
    exact (show x ∈ g.left ⁻¹ᵁ degreeLocus Y e n ↔ (m : ℤ) + e = n from
      mem_degreeLocus_iff hm).trans (mem_degreeLocus_iff (mem_dimensionLocus_of_isIso g hm)).symm
  exact mapExactFunctor_comp_eq_self (modulePullback g) (mem_degreeClasses_iff_forall.1 hx n)
    ((sheafTensorOnSheaves_map_clopenProjection (transferBimodule g) (isClosed_degreeLocus e n) hW
      M).trans (congrArg (fun π => NatTrans.app π ((modulePullback g).obj M))
        (clopenProjection_congr key hW (isClosed_degreeLocus e n))))

end Transport

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H)
  (θ : ∀ b, (supportedModules ρ b).ι ⋙ modulePullback (graphLattice ρ 0 b) ≅
    (supportedModules ρ b).ι ⋙ graphLift ρ 0 b) {b : ℕ}
  {Z : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 b))}
  (κ : Z ⟶ (modulePullback (graphLattice ρ 0 b)).obj (structureModule (ρ.latticeAmbient b k)))

omit [IsAlgClosed k] in
/-- The classes on a bottom window of a class of degree `e` have degree `e`. -/
theorem windowClasses_mem_degreeClasses
    (M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))
    (hM : supportedModules ρ b M) {e : ℤ}
    {z : (totalPointPushforward (ρ.latticeAmbient b k)).obj M}
    (hz : z ∈ (totalPointPushforwardGrading (ρ.latticeAmbient b k)).part M e) :
    windowClasses ρ θ κ M hM z ∈ degreeClasses e Z ((graphLift ρ 0 b).obj M) := by
  have := (exact_modulePullback_graphLattice_zero ρ b).1
  have := (exact_modulePullback_graphLattice_zero ρ b).2.1
  have := isIso_graphLattice_zero ρ b
  rw [windowClasses_eq ρ θ κ M hM (fun _ => rfl), mem_degreeClasses_iff, degreeProjection_gradedPre,
    degreeProjection_gradedPost, mem_degreeClasses_iff.1 (gradedMap_modulePullback_mem_degreeClasses
      (graphLattice ρ 0 b) (classesEquiv_mem_degreeClasses _ M hz))]

end SatakePackage.LanglandsSatake

end
