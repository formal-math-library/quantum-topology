import Canon.Lemmas.Algebra.Homology.DerivedCategory.SingleHom
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WeightOutside
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.ClosedCohomology.PairedClasses
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.IntegrateExtension
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.ThetaApex
import Canon.Lemmas.SatakeTheory.PinningPart2.Commute.DerivedTest

/-!
# Cup products with the classes of a closed subset are cup pairs

A class `x` of a closed subset `Z` of a smooth proper variety gives, on the components of dimension
`n`, an additive map on the classes out of `(O_n)_Z`. A class and its cup product with `x` on a
module that is its own restriction to `Z` are a cup pair for this map along `O_n ⟶ (O_n)_Z`. Lifts
along that map to complexes supported on `Z` are unique, and for holonomic complexes Poincaré
duality detects shifted maps out of `O_n` by their composites.

## Main results

* `SatakeTheory.exists_isCupPair_of_isCupProduct`
* `SatakeTheory.eq_zero_of_restrictToClosed_comp`
* `SatakeTheory.eq_zero_of_comp_eq_zero_of_holonomic`
-/

noncomputable section

universe w u

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedGeometry DerivedCategory
  TopologicalSpace ClassicalLanglands LanglandsStatement SatakePackage.LanglandsStatement
  LanglandsSatake SatakePackage.LanglandsSatake

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

attribute [local instance] SheafOfModules.hasExt

/-- An additive map on extensions gives cup pairs: those of a class with a lift and of a class
whose composites are the values of the map on those of the lift. -/
theorem exists_isCupPair_hom {C : Type*} [Category C] [Abelian C] [HasExt.{u} C]
    [HasDerivedCategory.{w} C] {A O : C} (p : O ⟶ A) (N a : ℕ)
    (φ : Ext A O (N - a) →+ Ext O O N) :
    ∃ χ : ShiftedHom ((singleFunctor C 0).obj A) ((singleFunctor C 0).obj O) ((N : ℤ) - a) →+
        ShiftedHom ((singleFunctor C 0).obj O) ((singleFunctor C 0).obj O) (N : ℤ),
      ∀ (M : C) (q : ℕ) (g : Ext A M q) (v : Ext O M q) (v' : Ext O M (q + a)),
        (Ext.mk₀ p).comp g (zero_add q) = v →
        (∀ (j : ℕ) (c : Ext M O j) (hj : q + a + j = N) (hm : q + j = N - a),
          v'.comp c hj = φ (g.comp c hm)) →
        IsCupPair ((singleFunctor C 0).map p) χ (a : ℤ) v.hom v'.hom := by
  obtain ⟨χ, hχ⟩ : ∃ χ : ShiftedHom ((singleFunctor C 0).obj A) ((singleFunctor C 0).obj O)
      ((N : ℤ) - a) →+ ShiftedHom ((singleFunctor C 0).obj O) ((singleFunctor C 0).obj O) (N : ℤ),
      ∀ (M : C) (q j : ℕ) (hm : q + j = N - a) (g : Ext A M q) (c : Ext M O j)
        (h : (j : ℤ) + q = (N : ℤ) - a), χ (g.hom.comp c.hom h) = (φ (g.comp c hm)).hom := by
    by_cases ha : a ≤ N
    · obtain ⟨s, hs, hs'⟩ : ∃ s : ℤ, s = (N : ℤ) - a ∧ ((N - a : ℕ) : ℤ) = s := ⟨_, rfl, by omega⟩
      rw [← hs]
      subst hs'
      exact ⟨(Ext.homAddEquiv.toAddMonoidHom.comp φ).comp Ext.homAddEquiv.symm.toAddMonoidHom,
        fun M q j hm g c h => congrArg (fun z => (φ z).hom)
          ((AddEquiv.symm_apply_eq _).2 (Ext.comp_hom g c hm).symm)⟩
    · exact ⟨0, fun M q j hm g c h => absurd h (by omega)⟩
  refine ⟨χ, fun M q g v v' hg hv' => ⟨Nat.cast_add q a, g.hom, ?_, fun l b hl hl' => ?_⟩⟩
  · rw [← hg, Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp]
  rcases lt_or_ge l 0 with hl0 | hl0
  · rw [single_hom_shift_eq_zero hl0 b]
    simp
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hl0
  obtain ⟨c, rfl⟩ : ∃ c : Ext M O j, c.hom = b := Ext.homEquiv.surjective b
  have hj : q + a + j = N := by omega
  rw [hχ M q j (by omega) g c hl, ← Ext.comp_hom v' c hj, hv' j c hj]

/-- Let `F` be exact with maps `O ⟶ F O` and `M ≅ F M` that are natural for classes. If the
composites of a class `h'` are the values of a map `x` on those of the image of a class `h`, then
`h` and `h'` are a cup pair for a map that depends only on `x`. -/
theorem exists_isCupPair_intExt {k : Type*} [Field k] {C : Type*} [Category C] [Abelian C]
    [Linear k C] [HasExt.{u} C] [HasDerivedCategory.{w} C] (F : C ⥤ C) [F.Additive] [F.Linear k]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] {O : C} (p : O ⟶ F.obj O) {n a : ℕ}
    (x : IntExt (F.obj O) O ((n : ℤ) - ((a : ℤ) - n)) →ₗ[k] Ext O O (2 * n)) :
    ∃ χ : ShiftedHom ((singleFunctor C 0).obj (F.obj O)) ((singleFunctor C 0).obj O)
          (((2 * n : ℕ) : ℤ) - a) →+
        ShiftedHom ((singleFunctor C 0).obj O) ((singleFunctor C 0).obj O) ((2 * n : ℕ) : ℤ),
      ∀ (M : C) (r : M ⟶ F.obj M) [IsIso r] (e : ℤ) (h : IntExt O M ((n : ℤ) + e))
        (h' : IntExt O M ((n : ℤ) + (e + a))) (q : ℕ) (hq : (q : ℤ) = n + e)
        (hq' : ((q + a : ℕ) : ℤ) = n + (e + a)),
        (Ext.mk₀ p).comp ((h ⟨q, hq⟩).mapExactFunctor F) (zero_add q) =
          (h ⟨q, hq⟩).comp (Ext.mk₀ r) (add_zero q) →
        (∀ b : IntExt (F.obj M) O ((n : ℤ) - (e + a)),
          IntExt.comp (k := k) O M _ _ (2 * n) (by push_cast; ring) h'
              (IntExt.precomp (k := k) r O _ b) =
            x (intComp (k := k) (F.obj O) (F.obj M) O _ _ _ (by ring)
              (intMap (k := k) F O M _ h) b)) →
        IsCupPair ((singleFunctor C 0).map p) χ (a : ℤ) (h ⟨q, hq⟩).hom (h' ⟨q + a, hq'⟩).hom := by
  obtain ⟨χ, hχ⟩ := exists_isCupPair_hom p (2 * n) a (if ha : a ≤ 2 * n then
    x.toAddMonoidHom.comp (intExtEquiv (k := k) (F.obj O) O (show ((2 * n - a : ℕ) : ℤ) =
      (n : ℤ) - ((a : ℤ) - n) by omega)).symm.toLinearMap.toAddMonoidHom else 0)
  refine ⟨χ, fun M r _ e h h' q hq hq' hr hx => hχ M q (((h ⟨q, hq⟩).mapExactFunctor F).comp
    (Ext.mk₀ (inv r)) (add_zero q)) _ _ ?_ fun j c hj hm => ?_⟩
  · rw [← Ext.comp_assoc_of_third_deg_zero, hr, Ext.comp_assoc_of_third_deg_zero,
      Ext.mk₀_comp_mk₀, IsIso.hom_inv_id, Ext.comp_mk₀_id]
  have hj' : (j : ℤ) = (n : ℤ) - (e + a) := by omega
  have hs : ((2 * n - a : ℕ) : ℤ) = (n : ℤ) - ((a : ℤ) - n) := by omega
  let b : IntExt (F.obj M) O ((n : ℤ) - (e + a)) :=
    IntExt.precomp (k := k) (inv r) O _ ((intExtEquiv (k := k) M O hj').symm c)
  have hb : IntExt.precomp (k := k) r O _ b = (intExtEquiv (k := k) M O hj').symm c := by
    funext m
    change (Ext.mk₀ r).comp ((Ext.mk₀ (inv r)).comp _ (zero_add m.1)) (zero_add m.1) = _
    rw [Ext.mk₀_comp_mk₀_assoc, IsIso.hom_inv_id, Ext.mk₀_id_comp]
  have key := hx b
  have hc : (intExtEquiv (k := k) M O hj').symm c ⟨j, hj'⟩ = c :=
    (intExtEquiv (k := k) M O hj').apply_symm_apply c
  rw [hb, intExtComp_eq O M hq' hj' (by push_cast; ring) hj, hc] at key
  refine key.trans ?_
  rw [dif_pos (show a ≤ 2 * n by omega)]
  refine congrArg x ((LinearEquiv.eq_symm_apply _).2 ?_)
  have heval : ∀ {p r i : ℤ} {j' i' l' : ℕ} (hp : (j' : ℤ) = p) (hr : (i' : ℤ) = r)
      (hl : (l' : ℤ) = i) (hpr : p + r = i) (α : IntExt (F.obj O) (F.obj M) p)
      (β : IntExt (F.obj M) O r),
      intComp (k := k) (F.obj O) (F.obj M) O p r i hpr α β ⟨l', hl⟩ =
        (α ⟨j', hp⟩).comp (β ⟨i', hr⟩) (show j' + i' = l' by omega) := by
    intro p r i j' i' l' hp hr hl hpr α β
    subst hp hr
    simp [intComp]
  refine (heval hq hj' hs (by ring) _ _).trans ?_
  exact (Ext.comp_assoc_of_second_deg_zero ((h ⟨q, hq⟩).mapExactFunctor F) (Ext.mk₀ (inv r)) c
    hm).symm

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [∀ T : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf T))]
  {Z : Set X.left} {hZ : IsClosed Z}

omit [CharZero k] in
/-- A shifted map out of `M_Z` into a complex supported on `Z` is zero if its composite with the
restriction is. -/
theorem eq_zero_of_restrictToClosed_comp (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    {Y : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hY : ∀ i, ∀ y, y ∉ Z → IsZero
      ((SheafOfModules.stalkAb (differentialOperatorSheaf X) y).obj ((homologyFunctor _ i).obj Y)))
    {n : ℤ} (g : ShiftedHom ((singleFunctor _ 0).obj ((extendByZero hZ.isLocallyClosed).obj M)) Y n)
    (h : (singleFunctor _ 0).map (restrictToClosed M hZ) ≫ g = 0) : g = 0 := by
  let U : Opens X.left := ⟨Zᶜ, hZ.isOpen_compl⟩
  let _ := HasDerivedCategory.standard
    (SheafOfModules.{u} (restrictSheafRing U (differentialOperatorSheaf X)))
  refine (bijective_map_restrictToClosed_comp hZ (U := U) rfl M ?_).1 (h.trans comp_zero.symm)
  exact supportOutside_of_isZero_stalkAb_homology fun i y hy => (hY (n + i) y hy).of_iso
    ((SheafOfModules.stalkAb (differentialOperatorSheaf X) y).mapIso
      (((homologyFunctor _ 0).shiftIso n i (n + i) rfl).app Y))

variable [Smooth X.hom] [IsProper X.hom]

/-- A shifted map from `O_n` to a holonomic complex is zero if its composites into the top degree
are. -/
theorem eq_zero_of_comp_eq_zero_of_holonomic [IsAlgClosed k] (n : ℕ)
    {Y : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))} {m : ℤ}
    (hY : holonomicComplexes X Y)
    (v : ShiftedHom ((singleFunctor _ 0).obj (structureModuleOfDim X n)) Y m)
    (h : ∀ (l : ℤ) (b : ShiftedHom Y ((singleFunctor _ 0).obj (structureModuleOfDim X n)) l)
      (e : l + m = ((2 * n : ℕ) : ℤ)), v.comp b e = 0) : v = 0 :=
  eq_zero_of_natDuality_shifted (hasNatDuality_structureModuleOfDim X n)
    (holonomicComplexes_single (isHolonomicDModule_structureModuleOfDim (X := X) n))
    ((holonomicComplexes X).le_shift m _ hY) v h

/-- **Cup products with a class of a closed subset are cup pairs** along the restriction of the
structure module. -/
theorem exists_isCupPair_of_isCupProduct {a : ℕ} (x : Paired.closedCohomology X hZ a) (n : ℕ) :
    ∃ χ : ShiftedHom
          ((singleFunctor _ 0).obj
            ((extendByZero hZ.isLocallyClosed).obj (structureModuleOfDim X n)))
          ((singleFunctor _ 0).obj (structureModuleOfDim X n)) (((2 * n : ℕ) : ℤ) - a) →+
        ShiftedHom ((singleFunctor _ 0).obj (structureModuleOfDim X n))
          ((singleFunctor _ 0).obj (structureModuleOfDim X n)) ((2 * n : ℕ) : ℤ),
      ∀ (M : SheafOfModules.{u} (differentialOperatorSheaf X)) [IsIso (restrictToClosed M hZ)]
        (e : ℤ) (h : (pointPushforward X e).obj M) (h' : (pointPushforward X (e + a)).obj M)
        (q : ℕ) (hq : (q : ℤ) = n + e) (hq' : ((q + a : ℕ) : ℤ) = n + (e + a)),
        Paired.IsCupProduct x h h' →
          IsCupPair ((singleFunctor _ 0).map (restrictToClosed (structureModuleOfDim X n) hZ)) χ
            (a : ℤ) (h n ⟨q, hq⟩).hom (h' n ⟨q + a, hq'⟩).hom := by
  obtain ⟨_, _⟩ := exact_extendByZero X hZ
  obtain ⟨χ, hχ⟩ := exists_isCupPair_intExt (k := k)
    (extendByZero (R := differentialOperatorSheaf X) hZ.isLocallyClosed)
    (restrictToClosed (structureModuleOfDim X n) hZ) (x n).1
  exact ⟨χ, fun M _ e h h' q hq hq' hcup => hχ M (restrictToClosed M hZ) e (h n) (h' n) q hq hq'
    (Strata.comp_restrictToClosed_eq hZ _).symm
    fun b => LinearMap.congr_fun (congrArg Subtype.val (congrFun hcup n)) b⟩

end SatakePackage.SatakeTheory

end
