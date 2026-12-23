/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.DimensionRegrading
import Canon.Lemmas.LanglandsSatake.Semisimple.CohomologyLevel
import Canon.Lemmas.LanglandsSatake.Semisimple.WeightGrading
import Canon.Lemmas.LanglandsStatement.Satake.ClassCupMap
import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologySystemExistence
import Canon.Lemmas.SatakeTheory.PinningPart2.ThetaSl2

/-!
# Cup product is injective below the middle degree

In a pinned equivalence the cup product goes to the principal nilpotent of the dual group, so it
is injective on the cohomology of negative degree of every object of the Satake category. Read at
a level, the class is injective on the extensions of `IC_θ` by `O_n` below the middle degree.

## Main results

* `SatakeTheory.eq_zero_of_app_eq_zero_of_neg`: on the category.
* `SatakeTheory.injective_classOfDim_comp`: at a level.
-/

noncomputable section

universe w z t v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.MonoidalCategory
  AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsSatake
open CategoryTheory.StableSystemCat
open scoped DirectSum

namespace SatakeTheory

section Category

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {P : HopfAlgebra.Pinning k H X}
  {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ X)}
  {C : Type w} [Category.{z} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  [Linear k C] {ω : C ⥤ ModuleCat.{u} k} [ω.Monoidal]
  {W : ∀ Y : C, Module.Dual ℤ X → Submodule k (ω.obj Y)} {c : ω ⟶ ω}
  {S : FDComod k Hd ⥤ C} [S.Braided] {β : S ⋙ ω ≅ FDComod.forgetModule}

/-- **In a pinned equivalence the endomorphism is injective on negative degrees.** -/
theorem eq_zero_of_app_eq_zero_of_neg (hG : HopfAlgebra.IsReductive k H)
    (hGd : HopfAlgebra.IsReductive k Hd) (hdual : P.IsDual Pd)
    (hS : IsPinnedEquivalence ω W c Pd.torus Pd.principalNilpotent S β)
    (hW : ∀ {Y Z : C} (f : Y ⟶ Z) (l : Module.Dual ℤ X), ∀ v ∈ W Y l, (ω.map f).hom v ∈ W Z l)
    {e : ℤ} (he : e < 0) (Y : C) {v : ω.obj Y}
    (hv : v ∈ ⨆ (l : Module.Dual ℤ X) (_ : l P.twoRho = e), W Y l)
    (h : (c.app Y).hom v = 0) : v = 0 := by
  have := hS.isEquivalence
  let i := S.objObjPreimageIso Y
  let V := S.objPreimage Y
  let Φ : ω.obj Y →ₗ[k] V.carrier := (β.hom.app V).hom ∘ₗ (ω.map i.inv).hom
  have hΦ : Function.Injective Φ :=
    ((ConcreteCategory.bijective_of_isIso (β.hom.app V)).1).comp
      (ConcreteCategory.bijective_of_isIso (ω.map i.inv)).1
  refine hΦ ((eq_zero_of_principalNilpotent_of_neg hG hGd hdual he V ?_ ?_).trans (map_zero Φ).symm)
  · have hle : (⨆ (l : Module.Dual ℤ X) (_ : l P.twoRho = e), W Y l).map Φ ≤
        ⨆ (l : Module.Dual ℤ X) (_ : l P.twoRho = e), FDComod.weightSpace Pd.torus V l := by
      simp only [Submodule.map_iSup]
      refine iSup₂_le fun l hl => le_trans ?_
        (le_iSup₂ (f := fun (l : Module.Dual ℤ X) (_ : l P.twoRho = e) =>
          FDComod.weightSpace Pd.torus V l) l hl)
      rintro _ ⟨x, hx, rfl⟩
      exact (hS.map_weight V l).le ⟨_, hW i.inv l x hx, rfl⟩
    exact hle ⟨v, hv, rfl⟩
  · have hnat := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (c.naturality i.inv)) v
    have hend := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hS.map_endomorphism V))
      ((ω.map i.inv).hom v)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat hend
    refine hend.symm.trans ?_
    rw [hnat, h, map_zero, map_zero]
    rfl

omit [CharZero k] [IsAlgClosed k] [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- Cocharacters as linear forms and as additive maps give the same sums of subspaces. -/
theorem biSup_le_biSup_toAddMonoidHom {M : Type u} [AddCommGroup M] [Module k M]
    (W : (X →+ ℤ) → Submodule k M) (x : X) (e : ℤ) :
    ⨆ (l : X →+ ℤ) (_ : l x = e), W l ≤
      ⨆ (l : Module.Dual ℤ X) (_ : l x = e), W l.toAddMonoidHom :=
  iSup₂_le fun l hl => le_iSup₂ (f := fun (l : Module.Dual ℤ X) (_ : l x = e) =>
    W l.toAddMonoidHom) l.toIntLinearMap hl

end Category

section Level

variable {k : Type u} [CommRing k] {C : ℕ → Type t} [∀ n, Category.{z} (C n)]
  [∀ n, Preadditive (C n)] {F : ∀ n, C n ⥤ C (n + 1)} [∀ n, (F n).Additive]
  {R : Type w} [CommRing R] [∀ n, Linear R (C n)] [∀ n, (F n).Linear R]

/-- A class at a level killed by a natural map vanishes when germs of its degree killed by it do. -/
theorem eq_zero_of_forall_germ {D : Type v} [Category D] (G : D ⥤ StableSystemCat R F)
    {T : ∀ n, C n ⥤ ModuleCat.{u} k} {τ : ∀ n, T n ⟶ F n ⋙ T (n + 1)} [∀ n, IsIso (τ n)]
    (η : ∀ n, T n ⟶ T n) (hη : ∀ n, η n ≫ τ n = τ n ≫ Functor.whiskerLeft (F n) (η (n + 1)))
    (g : ∀ n, (T n).Grading ℤ)
    (hg : ∀ n (Y : C n) (i : ℤ) (x : (T n).obj Y),
      x ∈ (g n).part Y i → ((τ n).app Y).hom x ∈ (g (n + 1)).part ((F n).obj Y) i)
    {K : D ⥤ ModuleCat.{u} k} (hK : K = G ⋙ descend (R := R) T τ) {η' : K ⟶ K}
    (hη' : HEq η' (Functor.whiskerLeft G (descendMap (R := R) η hη))) {gK : K.Grading ℤ}
    (hgK : HEq gK ((descendGrading (R := R) T τ g hg).precomp G)) (A : D) {e : ℤ}
    (hinj : ∀ x ∈ gK.part A e, (η'.app A).hom x = 0 → x = 0) {N : ℕ}
    (hN : StableSystem.start (G.obj A) ≤ N) {v : (T N).obj (StableSystem.obj (G.obj A) N)}
    (hv : v ∈ (g N).part _ e) (h : ((η N).app _).hom v = 0) : v = 0 := by
  subst hK
  obtain rfl := eq_of_heq hη'
  obtain rfl := eq_of_heq hgK
  refine (bijective_levelPrecomp T τ G A hN).1 ((hinj _ ?_ ?_).trans (map_zero _).symm)
  · refine mk_mem_germsIn_iff.2 ⟨N, fun n hn => ?_⟩
    change spread T τ (G.obj A) N v n ∈ _
    induction n, hn using Nat.le_induction with
    | base => exact (spread_self T τ (G.obj A) N v).symm ▸ hv
    | succ n hn ih =>
      rw [spread_succ T τ (G.obj A) v hn (hN.trans hn)]
      exact (g (n + 1)).map_mem _ (hg n _ e _ ih)
  · refine (descendMap_spreadGerm (R := R) η hη (G.obj A) hN v).trans ?_
    rw [h, map_zero]
    rfl

end Level

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

section Class

variable {k : Type u} [Field k] [CharZero k] (Z : Over (Spec (CommRingCat.of k))) [Smooth Z.hom]
  [QuasiCompact Z.hom] {M : SheafOfModules.{u} (differentialOperatorSheaf Z)}

omit [QuasiCompact Z.hom] in
/-- An element of one degree and one dimension has that degree. -/
theorem ofPart_mem_part (n : ℕ) (e : ℤ)
    (x : IntExt (structureModuleOfDim Z n) M ((n : ℤ) + e)) :
    ofPart Z M n e x ∈ (totalPointPushforwardGrading Z).part M e :=
  ⟨Pi.single n x, (ofPart_apply Z M n e x).symm⟩

omit [CharZero k] [QuasiCompact Z.hom] in
/-- A class on the part of dimension `n` is determined by its retraction to `O`. -/
theorem eq_zero_of_retraction_comp_eq_zero {n r : ℕ} {x : Ext (structureModuleOfDim Z n) M r}
    (h : (Ext.mk₀ (structureModuleRetraction Z n)).comp x (zero_add r) = 0) : x = 0 := by
  have h1 := congrArg (fun y => (Ext.mk₀ (sectionsSupportedInι (structureModule Z)
    (dimensionLocus Z n))).comp y (zero_add r)) h
  simpa [Ext.mk₀_comp_mk₀_assoc, sectionsSupportedInι_retraction_self] using h1

omit [CharZero k] in
/-- What kills a class on the part of dimension `n` kills it out of `O`. -/
theorem comp_retraction_comp_eq_zero {a : ℕ} (c : Ext (structureModule Z) (structureModule Z) a)
    {n r r' : ℕ} (hr : a + r = r') {x : Ext (structureModuleOfDim Z n) M r}
    (h : (classOfDim Z c n).comp x hr = 0) :
    c.comp ((Ext.mk₀ (structureModuleRetraction Z n)).comp x (zero_add r)) hr = 0 := by
  rw [← Ext.comp_assoc_of_second_deg_zero, ← classOfDim_retraction,
    Ext.comp_assoc _ _ _ (zero_add a) hr (show 0 + a + r = r' by omega), h, Ext.comp_zero]

/-- The part of dimension `n` of a class of `O_n` in the total pushforward: it has its degree, it
is killed by the cup product with what kills the class, and it determines the class. -/
theorem exists_totalPointPushforward_of_classOfDim {a : ℕ}
    (c : Ext (structureModule Z) (structureModule Z) a) {n r r' : ℕ} (hr : a + r = r')
    (x : Ext (structureModuleOfDim Z n) M r) :
    ∃ z : (totalPointPushforward Z).obj M,
      z ∈ (totalPointPushforwardGrading Z).part M ((r : ℤ) - n) ∧
        ((classOfDim Z c n).comp x hr = 0 → ((pointPushforwardCup Z c).app M).hom z = 0) ∧
        (z = 0 → x = 0) := by
  let ξ : IntExt (structureModuleOfDim Z n) M ((n : ℤ) + ((r : ℤ) - n)) := fun ⟨m, hm⟩ =>
    (show r = m by omega) ▸ x
  have hξ : classesEquiv Z M (ofPart Z M n _ ξ) = DirectSum.lof k ℕ
      (fun p => Ext (structureModule Z) M p) r
      ((Ext.mk₀ (structureModuleRetraction Z n)).comp x (zero_add r)) :=
    classesEquiv_ofPart Z M (p := r) (by omega) ξ
  refine ⟨ofPart Z M n _ ξ, ofPart_mem_part Z n _ ξ, fun h => ?_, fun h => ?_⟩
  · refine (classesEquiv Z M).map_eq_zero_iff.1 ((classesEquiv_cup Z c _).trans ?_)
    rw [hξ, ExtExternal.totalPrecomp_lof k c M _ hr, comp_retraction_comp_eq_zero Z c hr h]
    exact LinearMap.map_zero _
  · exact eq_zero_of_retraction_comp_eq_zero Z
      ((DFinsupp.single_eq_zero (β := fun p => Ext (structureModule Z) M p)).1
        (hξ.symm.trans ((congrArg _ h).trans (classesEquiv Z M).map_zero)))

end Class

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {P : HopfAlgebra.Pinning k H X}
  {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ X)} (hG : HopfAlgebra.IsReductive k H)
  (hGd : HopfAlgebra.IsReductive k Hd) (hdual : P.IsDual Pd) {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}
  (hγ : ∀ n, IsFundamentalClass (γ n)) {a : ℕ}
  {c : ∀ n, Ext (structureModule (ρ.latticeAmbient n k)) (structureModule (ρ.latticeAmbient n k)) a}
  (hc : ρ.CommutesWithCup γ c)
  [MonoidalCategory (ρ.SatakeCategory P.toBorelTorus)]
  [SymmetricCategory (ρ.SatakeCategory P.toBorelTorus)]
  [(ρ.cohomology P.toBorelTorus γ).Braided]
  {S : FDComod k Hd ⥤ ρ.SatakeCategory P.toBorelTorus} [S.Braided]
  {β : S ⋙ ρ.cohomology P.toBorelTorus γ ≅ FDComod.forgetModule}
  (hS : IsPinnedEquivalence (ρ.cohomology P.toBorelTorus γ)
    (fun A (l : Module.Dual ℤ X) =>
      ρ.closureWeightPart P.toBorelTorus γ A l.toAddMonoidHom)
    (ρ.classCupMap P.toBorelTorus hc) Pd.torus Pd.principalNilpotent S β)

include hG hGd hdual hγ hS in
/-- **Cup product is injective on the cohomology of negative degree.** -/
theorem eq_zero_of_classCupMap_eq_zero (A : ρ.SatakeCategory P.toBorelTorus) {e : ℤ}
    (he : e < 0) {v : (ρ.cohomology P.toBorelTorus γ).obj A}
    (hv : v ∈ (ρ.cohomologyGrading P.toBorelTorus γ).part A e)
    (h : ((ρ.classCupMap P.toBorelTorus hc).app A).hom v = 0) : v = 0 := by
  refine eq_zero_of_app_eq_zero_of_neg
    (W := fun A (l : Module.Dual ℤ X) =>
      ρ.closureWeightPart P.toBorelTorus γ A l.toAddMonoidHom)
    hG hGd hdual hS
    (fun f l _ hv => map_mem_closureWeightPart ρ P.toBorelTorus γ f l.toAddMonoidHom hv)
    he A ?_ h
  rw [← biSup_closureWeightPart_eq ρ P.toBorelTorus γ hG hγ] at hv
  exact biSup_le_biSup_toAddMonoidHom
    (fun l => ρ.closureWeightPart P.toBorelTorus γ A l) P.twoRho e hv

include hG hGd hdual hγ hS in
/-- Below the middle degree a class at a level of a system killed by the class vanishes. -/
theorem eq_zero_of_classOfDim_comp_eq_zero (A : ρ.SatakeCategory P.toBorelTorus) {N : ℕ}
    (hN : StableSystem.start ((ρ.IsSatakeSystem P.toBorelTorus).ι.obj A) ≤ N) {n r r' : ℕ}
    (hr : a + r = r') (hrn : r < n)
    {x : Ext.{u} (structureModuleOfDim (ρ.latticeAmbient N k) n)
      (StableSystem.obj ((ρ.IsSatakeSystem P.toBorelTorus).ι.obj A) N) r}
    (h : (classOfDim (ρ.latticeAmbient N k) (c N) n).comp x hr = 0) : x = 0 := by
  obtain ⟨z, hz, hcz, hzx⟩ :=
    exists_totalPointPushforward_of_classOfDim (ρ.latticeAmbient N k) (c N) hr x
  have := isIso_levelTransition ρ γ hγ
  exact hzx (eq_zero_of_forall_germ (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
    (R := k) (ρ.IsSatakeSystem P.toBorelTorus).ι (τ := ρ.levelTransition γ)
    (fun n => pointPushforwardCup (ρ.latticeAmbient n k) (c n)) hc
    (fun n => totalPointPushforwardGrading (ρ.latticeAmbient n k))
    (fun n M i x hx => ρ.levelTransition_mem_part γ n M i x hx)
    (K := ρ.cohomology P.toBorelTorus γ) rfl (η' := ρ.classCupMap P.toBorelTorus hc) HEq.rfl
    (gK := ρ.cohomologyGrading P.toBorelTorus γ) HEq.rfl A
    (fun y hy => eq_zero_of_classCupMap_eq_zero hG hGd hdual hγ hc hS A (by omega) hy)
    hN hz (hcz h))

include hG hGd hdual hγ hS in
/-- **The class is injective on the extensions of `IC_θ` below the middle degree.** -/
theorem injective_classOfDim_comp {θ : X →+ ℤ} (hθ : P.IsDominant θ) {N : ℕ}
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hA : ρ.IsIntersectionCohomology P.toBorelTorus N θ A) {n r r' : ℕ} (hr : a + r = r')
    (hrn : r < n) :
    Function.Injective fun x : Ext.{u} (structureModuleOfDim (ρ.latticeAmbient N k) n) A r =>
      (classOfDim (ρ.latticeAmbient N k) (c N) n).comp x hr := by
  obtain ⟨B, hB, hBA⟩ := MatrixRealisation.exists_isIntersectionCohomology_stableFrom hG
    P.toBorelTorus ρ hθ hA.1
  obtain ⟨i⟩ := MatrixRealisation.IsIntersectionCohomology.nonempty_iso hG P.toBorelTorus ρ hθ hA
    (hBA N le_rfl)
  intro x y h
  have h₀ : (classOfDim (ρ.latticeAmbient N k) (c N) n).comp (x - y) hr = 0 := by
    rw [sub_eq_add_neg, Ext.comp_add, Ext.comp_neg]
    exact add_neg_eq_zero.2 h
  have h' := eq_zero_of_classOfDim_comp_eq_zero hG hGd hdual hγ hc hS B hB hr hrn
    (x := (x - y).comp (Ext.mk₀ i.hom) (add_zero r))
    (((Ext.comp_assoc_of_third_deg_zero _ _ _ hr).symm.trans
      (congrArg (fun z => Ext.comp z (Ext.mk₀ i.hom) (add_zero r')) h₀)).trans
        (Ext.zero_comp _ _ _ _ _))
  have h'' := congrArg (fun z => Ext.comp z (Ext.mk₀ i.inv) (add_zero r)) h'
  simpa [Ext.comp_assoc_of_second_deg_zero, sub_eq_zero] using h''

end SatakeTheory

end
