/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Sheaf.LineGenerators
import Canon.Lemmas.LanglandsSatake.Fibre.WindowDeterminant
import Canon.Lemmas.LanglandsSatake.Pinning.LowestWeight
import Canon.Lemmas.SatakeTheory.PushforwardCup

/-!
# The sum of the determinant classes

Each place of a realisation has a determinant line on the lattices. Cup product with the sum of
their classes is a derivation if cup product with each is one, and it does not kill the lowest
weight of the objects `IC_μ`: the sum is the class of the tensor product of the lines, whose frames
on two big cells differ by the product of the quotients for the places, and one of these quotients
vanishes at the lowest translation.

## Main results

* `SatakeTheory.exists_sum_determinantClass_comp_ne_zero`: at a level.
* `SatakeTheory.exists_sum_classCupMap_ne_zero`: on the cohomology of the Satake category.
* `SatakeTheory.isMonoidalDerivation_sum_determinantClass`
-/

noncomputable section

universe t v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
  ClassicalLanglands DerivedGeometry LanglandsStatement LanglandsSatake
  LanglandsStatement.MatrixRealisation

namespace SatakeTheory

attribute [local instance] sectionsAlgebra SheafOfModules.hasExt

section Sums

variable {ι : Type*} {k : Type t} [CommRing k]

/-- The value of a sum of natural maps. -/
theorem sum_app_apply {C : Type u} [Category.{v} C] {ω ω' : C ⥤ ModuleCat.{t} k} (s : Finset ι)
    (c : ι → (ω ⟶ ω')) (X : C) (x : ω.obj X) :
    ((∑ i ∈ s, c i).app X).hom x = ∑ i ∈ s, ((c i).app X).hom x := by
  rw [NatTrans.app_sum, ModuleCat.hom_sum, LinearMap.sum_apply]

/-- Sums commute with natural maps if the summands do. -/
theorem sum_comp_whiskerLeft {C : Type u} [Category.{v} C] {D : Type*} [Category* D] {G : C ⥤ D}
    {ω ω' : C ⥤ ModuleCat.{t} k} {θ θ' : D ⥤ ModuleCat.{t} k} {τ : ω ⟶ G ⋙ θ} {τ' : ω' ⟶ G ⋙ θ'}
    (s : Finset ι) {c : ι → (ω ⟶ ω')} {c' : ι → (θ ⟶ θ')}
    (h : ∀ i, c i ≫ τ' = τ ≫ Functor.whiskerLeft G (c' i)) :
    (∑ i ∈ s, c i) ≫ τ' = τ ≫ Functor.whiskerLeft G (∑ i ∈ s, c' i) := by
  rw [Preadditive.sum_comp, Finset.sum_congr rfl fun i _ => h i, ← Preadditive.comp_sum]
  exact congrArg (τ ≫ ·)
    (((Functor.whiskeringLeft _ _ (ModuleCat.{t} k)).obj G).map_sum c' s).symm

/-- Sums of derivations of a monoidal functor are derivations. -/
theorem isMonoidalDerivation_of_sum {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {ω : C ⥤ ModuleCat.{t} k} [ω.Monoidal] (s : Finset ι) {c : ι → (ω ⟶ ω)}
    (h : ∀ i, ω.IsMonoidalDerivation (c i)) {c' : ω ⟶ ω}
    (hs : ∀ (X : C) (x : ω.obj X), (c'.app X).hom x = ∑ i ∈ s, ((c i).app X).hom x) :
    ω.IsMonoidalDerivation c' := by
  refine ⟨(hs _ _).trans (Finset.sum_eq_zero fun i _ => (h i).app_unit), fun X Y x y => ?_⟩
  rw [hs, hs, hs, Finset.sum_congr rfl fun i _ => (h i).app_μ X Y x y, Finset.sum_add_distrib,
    TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum, map_sum]

end Sums

section Cup

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
  {a : ℕ}

/-- Cup product on the cohomology of a module is additive in the class. -/
theorem pointPushforwardCup_add (c c' : Ext (structureModule X) (structureModule X) a) :
    pointPushforwardCup X (c + c') = pointPushforwardCup X c + pointPushforwardCup X c' := by
  ext M : 2
  refine ModuleCat.hom_ext (DirectSum.linearMap_ext k fun e => LinearMap.ext fun x => ?_)
  refine (pointPushforwardCup_lof_apply X _ M e x).trans (Eq.trans ?_ (congrArg₂ (· + ·)
    (pointPushforwardCup_lof_apply X c M e x) (pointPushforwardCup_lof_apply X c' M e x)).symm)
  refine (congrArg _ (funext fun n => funext fun m => ?_)).trans (map_add _ _ _)
  have hc : classOfDim X (c + c') n = classOfDim X c n + classOfDim X c' n := by
    simp [classOfDim]
  have h : cupInDegree X (classOfDim X (c + c') n) (n + e) (n + (e + a)) (by omega) M =
      cupInDegree X (classOfDim X c n) (n + e) (n + (e + a)) (by omega) M +
        cupInDegree X (classOfDim X c' n) (n + e) (n + (e + a)) (by omega) M := by
    refine LinearMap.ext fun x => funext fun m => ?_
    by_cases hm : a ≤ m.1
    · simp [cupInDegree, hm, hc, Ext.precompOfLinear]
    · simp [cupInDegree, hm]
  exact congrFun (LinearMap.congr_fun h (x n)) m

/-- Cup product with a sum of classes. -/
theorem pointPushforwardCup_sum {ι : Type*} (s : Finset ι)
    (c : ι → Ext (structureModule X) (structureModule X) a) :
    pointPushforwardCup X (∑ i ∈ s, c i) = ∑ i ∈ s, pointPushforwardCup X (c i) :=
  map_sum (AddMonoidHom.mk' _ (pointPushforwardCup_add X)) c s

end Cup

section Lines

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- Line bundles with frames on two open sets have a product whose frames there differ by the
product of the quotients of the given frames, and its class is the sum of their classes. -/
theorem exists_lineProduct [CharZero k] {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {L : ι → X.left.Modules} (hL : ∀ i, HasFrames (L i)) {U V : X.left.Opens}
    {e : ∀ i, Γ(L i, U)} {e' : ∀ i, Γ(L i, V)} (he : ∀ i, IsFrame (L i) (e i))
    (he' : ∀ i, IsFrame (L i) (e' i)) {h : ι → Γ(X.left, V)}
    (hchange : ∀ i, (L i).presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op (e' i) =
      restrictFun (inf_le_right : U ⊓ V ≤ V) (h i) •
        (L i).presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op (e i)) :
    ∃ (M : X.left.Modules) (hM : HasFrames M) (f : Γ(M, U)) (f' : Γ(M, V)),
      IsFrame M f ∧ IsFrame M f' ∧
      M.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op f' =
        restrictFun (inf_le_right : U ⊓ V ≤ V) (∏ i ∈ s, h i) •
          M.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op f ∧
      chernClass X M hM = ∑ i ∈ s, chernClass X (L i) (hL i) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    exact ⟨L i, hL i, e i, e' i, he i, he' i, by rw [Finset.prod_singleton, hchange],
      (Finset.sum_singleton _ _).symm⟩
  | cons i s hi hs ih =>
    obtain ⟨M, hM, f, f', hf, hf', hff', hc⟩ := ih
    have hframes : HasFrames (Scheme.Modules.tensorObj (L i) M) := fun x => by
      obtain ⟨U, hU, e, he⟩ := hL i x
      obtain ⟨V, hV, f, hf⟩ := hM x
      exact ⟨U ⊓ V, ⟨hU, hV⟩, _, Scheme.Modules.IsGenerator.tmul (he.map inf_le_left)
        (hf.map inf_le_right)⟩
    refine ⟨_, hframes, _, _, Scheme.Modules.IsGenerator.tmul (he i) hf,
      Scheme.Modules.IsGenerator.tmul (he' i) hf', ?_, ?_⟩
    · refine (Scheme.Modules.res_tmul _ _ _).trans
        (Eq.trans ?_ (congrArg (_ • ·) (Scheme.Modules.res_tmul _ _ _)).symm)
      refine (congrArg₂ Scheme.Modules.tmul (hchange i) hff').trans ?_
      rw [Scheme.Modules.smul_tmul_left, Scheme.Modules.tmul_smul_right, smul_smul,
        Finset.prod_cons, map_mul]
    · rw [Finset.sum_cons, ← hc]
      exact chernClass_eq_add (IsFramePairing.mk
        (fun h s t => Scheme.Modules.res_tmul h s t)
        (fun _ _ _ _ => by
          rw [Scheme.Modules.smul_tmul_left, Scheme.Modules.tmul_smul_right, smul_smul])
        (fun _ _ hs ht => Scheme.Modules.IsGenerator.tmul hs ht)) (hL i) hM _

end Lines

attribute [local instance] zariskiTopologyPoints smooth_latticeAmbient isProper_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

section Level

variable {ρ : MatrixRealisation k H} {P : HopfAlgebra.BorelTorus k H X}
  (F : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j))

/-- The line of the subspaces has frames on the big cells at two translations. -/
theorem exists_subspaceFrames (N : ℕ) (μ y : X →+ ℤ) (j : Fin ρ.count) :
    ∃ (eU : Γ(ρ.subspaceLine j N, cellOpen F μ N)) (eV : Γ(ρ.subspaceLine j N, cellOpen F y N))
      (h : Γ((ρ.latticeAmbient N k).left, cellOpen F y N)),
      IsFrame (X := ρ.latticeAmbient N k) (ρ.subspaceLine j N) eU ∧
      IsFrame (X := ρ.latticeAmbient N k) (ρ.subspaceLine j N) eV ∧
      IsUnit (restrictFun (inf_le_right : cellOpen F μ N ⊓ cellOpen F y N ≤ _) h) ∧
      (ρ.subspaceLine j N).presheaf.map
          (homOfLE (inf_le_right : cellOpen F μ N ⊓ cellOpen F y N ≤ _)).op eV =
        restrictFun (inf_le_right : cellOpen F μ N ⊓ cellOpen F y N ≤ _) h •
          (ρ.subspaceLine j N).presheaf.map
            (homOfLE (inf_le_left : cellOpen F μ N ⊓ cellOpen F y N ≤ _)).op eU := by
  obtain ⟨h₁, hq₁⟩ := fromSpec_frameChart_factorProjection (cellColumns_injective F μ N)
    (cellFrame F N) j
  obtain ⟨h₂, hq₂⟩ := fromSpec_frameChart_factorProjection (cellColumns_injective F y N)
    (cellFrame F N) j
  obtain ⟨eU, eV, c, heU, heV, hu, heq, -⟩ := exists_frames_of_charts hq₁
    (by rw [Matrix.submatrix_map,
      Grassmannian.productNormal_submatrix (cellColumns_injective F μ N),
      Matrix.map_one _ (map_zero _) (map_one _)]) hq₂
  exact ⟨eU, eV, c, heU, heV, hu, heq⟩

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {N : ℕ}

include hG in
/-- **The sum of the determinant classes does not kill the lowest weight.** A class of degree
`⟨2ρ, y⟩` of `IC_μ` not zero on the closure of `S_y`, for `y ≠ μ` antidominant in the orbit of `μ`,
has a component whose product with the sum of the classes of all places is not zero. -/
theorem exists_sum_determinantClass_comp_ne_zero
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))} {μ y : X →+ ℤ}
    (hμ : P.IsDominant μ) (hy : P.IsDominant (-y))
    (hyμ : P.grassmannianPoint y ∈ P.arcOrbit μ) (hA : ρ.IsIntersectionCohomology P N μ A)
    (hby : ρ.IsBounded N (P.loopPoint y)) (hne : μ ≠ y)
    {v : (pointPushforward (ρ.latticeAmbient N k) (y P.twoRho)).obj A}
    (hv : ((deRhamRestriction (ρ.latticeAmbient N k) (ρ.isClosed_semiInfiniteClosure P N y)
      (y P.twoRho)).app A).hom v ≠ 0) :
    ∃ (n : ℕ) (m : { m : ℕ // (m : ℤ) = (n : ℤ) + y P.twoRho }),
      (classOfDim (ρ.latticeAmbient N k) (∑ j, ρ.determinantClass j N) n).comp (v n m)
        (rfl : 2 + m.1 = 2 + m.1) ≠ 0 := by
  have : Algebra.Smooth k H := hG.1
  let F : ∀ i, FDComod.WeightFrame P.torus (ρ.coeff i) := fun i =>
    (FDComod.exists_weightFrame P.torus (ρ.isComatrix i)).some
  obtain ⟨d, q, φ, φ', hdeg, hUn, hVn, horigin, hcobU, hcobV, hS, hS', z, hzY, hz⟩ :=
    exists_lowestCharts hG P ρ F hμ hy hyμ hA.1 hby
  have hframes (j : Fin ρ.count) : ∃ (eU : Γ(ρ.subspaceLine j N, cellOpen F μ N))
      (eV : Γ(ρ.subspaceLine j N, cellOpen F y N))
      (h : Γ((ρ.latticeAmbient N k).left, cellOpen F y N)),
      IsFrame (X := ρ.latticeAmbient N k) (ρ.subspaceLine j N) eU ∧
      IsFrame (X := ρ.latticeAmbient N k) (ρ.subspaceLine j N) eV ∧
      IsUnit (restrictFun (inf_le_right : cellOpen F μ N ⊓ cellOpen F y N ≤ _) h) ∧
      (ρ.subspaceLine j N).presheaf.map
          (homOfLE (inf_le_right : cellOpen F μ N ⊓ cellOpen F y N ≤ _)).op eV =
        restrictFun (inf_le_right : cellOpen F μ N ⊓ cellOpen F y N ≤ _) h •
          (ρ.subspaceLine j N).presheaf.map
            (homOfLE (inf_le_left : cellOpen F μ N ⊓ cellOpen F y N ≤ _)).op eU ∧
      (ρ.window N (P.loopPoint μ) j ≠ ρ.window N (P.loopPoint y) j →
        ρ.loopClosedPoint N (P.loopPoint y) ∉ (ρ.latticeAmbient N k).left.basicOpen h) := by
    by_cases hj : ρ.window N (P.loopPoint μ) j = ρ.window N (P.loopPoint y) j
    · obtain ⟨eU, eV, h, h₁, h₂, h₃, h₄⟩ := exists_subspaceFrames F N μ y j
      exact ⟨eU, eV, h, h₁, h₂, h₃, h₄, fun h => absurd hj h⟩
    · obtain ⟨eU, eV, h, h₁, h₂, h₃, h₄, h₅⟩ := exists_determinantFrames F hA.1 hby j hj
      exact ⟨eU, eV, h, h₁, h₂, h₃, h₄, fun _ => h₅⟩
  choose eU eV h heU heV hunit hchange hh using hframes
  obtain ⟨j, hj⟩ := exists_window_loopPoint_ne hG P ρ hA.1 hby hne
  obtain ⟨M, hM, f, f', hf, hf', hff', hc⟩ := exists_lineProduct (X := ρ.latticeAmbient N k)
    (s := Finset.univ) ⟨j, Finset.mem_univ j⟩ (fun j => ρ.hasFrames_subspaceLine j N) heU heV
    hchange
  have hy₀ := loopClosedPoint_mem_cellOpen F y hby
  obtain ⟨m, hm⟩ := exists_restriction_ne_zero_of_closure hG P ρ hμ hy hyμ hA hv hy₀ (hVn hy₀)
  obtain ⟨m, hmn⟩ := m
  obtain rfl : m = q := by exact_mod_cast hmn.trans hdeg
  have hsum : ∑ j, ρ.determinantClass j N = chernClass (ρ.latticeAmbient N k) M hM := by
    rw [hc]
    exact Finset.sum_congr rfl fun j _ => ρ.determinantClass_eq j N
  rw [hsum]
  refine ⟨d + m, ⟨m, hmn⟩, classOfDim_chernClass_comp_ne_zero_of_affineSpaces
    hM (isAffineOpen_cellOpen F μ N) (isAffineOpen_cellOpen F y N)
    hf hf' (h := ∏ j, h j) ?_ hff' (ρ.isLocallyClosed_schubertCell P μ)
    (ρ.isIrreducible_schubertCell hG P hμ hA.1) hA.2 (isHolonomicDModule_iff.1 hA.2.1).1.1
    hcobU hcobV φ φ' hS hS' hy₀ (fun l => horigin _) ?_ hz hzY hUn hVn _
    fun h0 => hm (ofLE_comp_eq_zero inf_le_right hVn inf_le_left _ h0)⟩
  · rw [map_prod]
    exact Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun j _ => hunit j
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Scheme.basicOpen_mul]
    exact fun hx => hh j hj hx.1

end Level

variable [CharZero k] (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))

/-- The sum of the determinant classes commutes with the Gysin maps. -/
theorem commutesWithCup_sum_determinantClass :
    ρ.CommutesWithCup γ fun n => ∑ j, ρ.determinantClass j n := fun n => by
  rw [pointPushforwardCup_sum, pointPushforwardCup_sum]
  exact sum_comp_whiskerLeft _ fun j => ρ.commutesWithCup_determinantClass j γ n

variable {γ} (hγ : ∀ n, IsFundamentalClass (γ n))

include hγ

/-- The sum of the determinant classes acts as the sum of their actions. -/
theorem classCupMap_sum_determinantClass_apply (A : ρ.SatakeCategory P)
    (x : (ρ.cohomology P γ).obj A) :
    ((ρ.classCupMap P (commutesWithCup_sum_determinantClass ρ γ)).app A).hom x =
      ∑ j, ((ρ.cohomologyCupMap P (ρ.commutesWithCup_determinantClass j γ)).app A).hom x := by
  obtain ⟨n, hA⟩ : ∃ n, StableSystem.start A.obj ≤ n := ⟨_, le_rfl⟩
  obtain ⟨x, rfl⟩ := (bijective_cohomologyLevel P ρ γ hγ A hA).2 x
  have h (j : Fin ρ.count) := classCupMap_cohomologyLevel γ
    (ρ.commutesWithCup_determinantClass j γ) A hA x
  simp only [cohomologyCupMap_eq, h]
  rw [classCupMap_cohomologyLevel, ← map_sum]
  refine congrArg _ ?_
  rw [pointPushforwardCup_sum, sum_app_apply]

/-- The sum of the determinant classes acts as a derivation if each class does. -/
theorem isMonoidalDerivation_sum_determinantClass [MonoidalCategory (ρ.SatakeCategory P)]
    [(ρ.cohomology P γ).Monoidal]
    (h : ∀ j, (ρ.cohomology P γ).IsMonoidalDerivation
      (ρ.cohomologyCupMap P (ρ.commutesWithCup_determinantClass j γ))) :
    (ρ.cohomology P γ).IsMonoidalDerivation
      (ρ.classCupMap P (commutesWithCup_sum_determinantClass ρ γ)) :=
  isMonoidalDerivation_of_sum Finset.univ h (classCupMap_sum_determinantClass_apply P ρ hγ)

variable [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)

include hG

/-- **The sum of the determinant classes does not kill the lowest weight** of the objects
`IC_μ`. -/
theorem exists_sum_classCupMap_ne_zero (μ y : X →+ ℤ) (A : ρ.SatakeCategory P)
    (hμ : P.IsDominant μ) (hy : P.IsDominant (-y))
    (hyμ : P.grassmannianPoint y ∈ P.arcOrbit μ) (hne : ∃ β ∈ P.simpleRoots, y β < 0)
    (hA : ρ.IsIntersectionCohomologySystem P μ A) :
    ∃ x ∈ ρ.closureWeightPart P γ A y,
      ((ρ.classCupMap P (commutesWithCup_sum_determinantClass ρ γ)).app A).hom x ≠ 0 := by
  obtain ⟨β, hβ, hyβ⟩ := hne
  have hμy : μ ≠ y := fun h => absurd (h ▸ hyβ) (not_lt.2 (hμ β hβ.1))
  obtain ⟨a, ha⟩ := A.property
  obtain ⟨b, hb⟩ := hA
  let m := max (max a b) (StableSystem.start ((ρ.IsSatakeSystem P).ι.obj A))
  have hm : StableSystem.start ((ρ.IsSatakeSystem P).ι.obj A) ≤ m := le_max_right _ _
  have hAn : ∀ n, m ≤ n →
      ρ.IsSatakeModule P n (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) n) := fun n hn =>
    ha n (((le_max_left a b).trans (le_max_left _ _)).trans hn)
  have hIC : ρ.IsIntersectionCohomology P m μ
      (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) m) :=
    hb m ((le_max_right a b).trans (le_max_left _ _))
  have hby : ρ.IsBounded m (P.loopPoint y) := by
    obtain ⟨g, hg⟩ := hyμ
    exact ρ.isBounded_of_class_eq hG P hg (ρ.isBounded_toLoopGroup_mul hIC.1 g)
  obtain ⟨v, hv, hv0⟩ : ∃ v ∈ ρ.closureWeights P m y
      (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) m), v ≠ 0 := by
    refine Submodule.exists_mem_ne_zero_of_ne_bot fun h0 => ?_
    have hpos := (finrank_weightFunctor_intersectionCohomology hG P ρ m y hμ hIC hyμ).2
    rw [← finrank_closureWeights hG P ρ m (hAn m le_rfl) y, h0, finrank_bot] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨n, i, hi⟩ := exists_sum_determinantClass_comp_ne_zero hG hμ hy hyμ hIC hby hμy
    fun h0 => hv0 ((weightFunctorToClosure_and_bijOn_closureWeights hG ρ P (hAn m le_rfl)
      y).2.2.1 hv (Submodule.zero_mem _) (h0.trans (map_zero _).symm))
  exact exists_mem_closureWeightPart_cup_ne_zero hG ρ P hγ
    (commutesWithCup_sum_determinantClass ρ γ) A y hm hAn (Submodule.mem_map_of_mem hv)
    (pointPushforwardCup_lof_ne_zero (∑ j, ρ.determinantClass j m) v i hi)

end SatakeTheory

end
