import Canon.Lemmas.ClassicalLanglands.DModule.Exact
import Canon.Lemmas.ClassicalLanglands.DModule.SupportedHom
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.DModule.OperatorRing
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.TorsionVanishing

/-!
# Restriction of classes to a basic open

On an affine open `V` with coordinates let a quasi-coherent module `A` be torsion along `q` of the
coordinates and let a function `f` act injectively on its sections.  Then the extensions of degree
`q` by `A` of the functions with supports in `V` inject in those with supports in `V_f`: the
extensions with supports in `f = 0` start in degree `q + 1`.

## Main results

* `LanglandsSatake.subsingleton_ext_extendByZero_diff_basicOpen`: the vanishing on `f = 0`.
* `LanglandsSatake.ext_eq_zero_of_restriction_eq_zero`: the injectivity.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Abelian Limits Opposite TopologicalSpace DerivedGeometry
  ClassicalLanglands LanglandsStatement SheafOfModules Semipurity SatakePackage.Semipurity

namespace SatakePackage.LanglandsSatake

section Support

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  [HasExt.{u} (SheafOfModules.{u} R)] {A : SheafOfModules.{u} R} {V W : Opens X} (hWV : W ≤ V)
  (hZ : IsLocallyClosed ((V : Set X) \ W))

omit [HasExt.{u} (SheafOfModules.{u} R)] in
/-- On an open inside `V` the classes with supports in `V` above degree zero vanish when those of
the open do. -/
theorem shortExact_diff :
    (ShortComplex.mk _ _ (supportStepMap_comp R V.isOpen.isLocallyClosed hZ hWV
      (coborder_subset_coborder_diff (Y := (V : Set X)) W.isOpen) (closure_mono Set.sdiff_subset)
      fun _ hy => hy.2)).ShortExact :=
  shortExact_supportStep R V.isOpen.isLocallyClosed hZ hWV _ _ Set.sdiff_subset (fun _ hy => hy.2)
    fun y hy _ => (em (y ∈ W)).elim Or.inr fun h => Or.inl ⟨hy, h⟩

variable (h₂ : ∀ p, p ≠ 0 → Subsingleton (LocalExt V V.isOpen.isLocallyClosed A p))

include hWV h₂ in
/-- The extensions of the generator with supports in the complement of `W` in `V` lie in degree one
when sections inject in those on `W` and higher classes vanish. -/
theorem subsingleton_ext_freeOn_diff
    (h₁ : ∀ p, p ≠ 0 → Subsingleton (LocalExt W V.isOpen.isLocallyClosed A p))
    (hinj : Function.Injective (localExtRes (hY := V.isOpen.isLocallyClosed) (O := A) (q := 0) hWV))
    (p : ℕ) (hp : p ≠ 1) :
    Subsingleton (Ext.{u} ((LanglandsStatement.extendByZero hZ).obj (freeOn R V)) A p) :=
  subsingleton_ext_of_concentrated (shortExact_diff hWV hZ) A h₁ h₂ hinj hp

include h₂ in
/-- An operator that kills a suitable section on `W` kills a given class with supports in the
complement of `W` in `V`. -/
theorem exists_forall_smul_eq_zero (ℓ : localExtModule V hZ A 1) :
    ∃ z : LocalExt W V.isOpen.isLocallyClosed A 0, ∀ P : R.obj.obj (op V),
      R.obj.map (homOfLE hWV).op P • z = 0 → P • ℓ = 0 := by
  obtain ⟨z, hz⟩ := connecting_surjective (shortExact_diff hWV hZ) A h₂ ℓ
  refine ⟨z, fun P hP => ?_⟩
  have h := localExtConnecting_smul (O := A) (q := 0) (hY' := hZ)
    (coborder_subset_coborder_diff (Y := (V : Set X)) W.isOpen) (closure_mono Set.sdiff_subset)
    Set.sdiff_subset hWV (fun _ hy => hy.2)
    (fun y hy _ => (em (y ∈ W)).elim Or.inr fun h => Or.inl ⟨hy, h⟩) P z
  rw [hP, map_zero] at h
  exact (congrArg (fun ℓ : LocalExt V hZ A 1 => P • ℓ) hz.symm).trans h.symm

include hWV in
/-- A class of degree zero is killed by what kills its section. -/
theorem localExt_smul_eq_zero {z : LocalExt W V.isOpen.isLocallyClosed A 0} {P : R.obj.obj (op W)}
    (h : P • sectionsEquiv hWV z = 0) : P • z = 0 :=
  (sectionsEquiv hWV).injective (((sectionsEquiv_smul hWV P z).trans h).trans (map_zero _).symm)

include h₂ in
/-- A family of operators that kills each section on `W` kills each class with supports in the
complement of `W` in `V`. -/
theorem exists_smul_eq_zero_of_sections {ι : Type*} (P : ι → R.obj.obj (op V))
    (hP : ∀ s : A.val.obj (op W), ∃ i, R.obj.map (homOfLE hWV).op (P i) • s = 0)
    (ℓ : localExtModule V hZ A 1) : ∃ i, P i • ℓ = 0 := by
  obtain ⟨z, hz⟩ := exists_forall_smul_eq_zero hWV hZ h₂ ℓ
  obtain ⟨i, hi⟩ := hP (sectionsEquiv hWV z)
  exact ⟨i, hz _ (localExt_smul_eq_zero hWV hi)⟩

/-- Classes of degree zero inject in those on `W` when sections do. -/
theorem injective_localExtRes_of_injective
    (h : ∀ s : A.val.obj (op V), restrictSection A hWV s = 0 → s = 0) :
    Function.Injective (localExtRes (hY := V.isOpen.isLocallyClosed) (O := A) (q := 0) hWV) :=
  (injective_iff_map_eq_zero _).2 fun α hα =>
    (map_eq_zero_iff (sectionsEquiv subset_rfl) (AddEquiv.injective _)).1
      (h _ ((sectionsEquiv_res hWV hWV subset_rfl α).symm.trans
        ((congrArg _ hα).trans (map_zero _))))

end Support

attribute [local instance] sectionsAlgebra ClassicalLanglands.opRing

attribute [local instance low] SheafedSpace.instTopologicalSpaceCarrierCarrier
  PresheafedSpace.instTopologicalSpaceCarrierCarrier

attribute [local instance low] SubmonoidClass.instPow OneMemClass.one ZeroMemClass.zero
  AddSubgroupClass.sub

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [HasExt.{u} (SheafOfModules.{u} (J := Opens.grothendieckTopology X.left.carrier)
    (differentialOperatorSheaf X))]
  {V : X.left.Opens} (hV : IsAffineOpen V) {n : ℕ}
  (c : CoordinateSystem k Γ(X.left, V) (Fin n)) [IsNoetherianRing Γ(X.left, V)]
  [HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op V)))]
  {A : SheafOfModules.{u} (differentialOperatorSheaf X)} (hA : isQuasicoherentDModule X A)
  {q : ℕ} (e : Fin q ↪ Fin n)
  (htors : ∀ j (s : sectionsModule X A V), ∃ a : ℕ, mulOn X V (c.coord (e j) ^ a) • s = 0)
  {f : Γ(X.left, V)} (hf : ∀ s : sectionsModule X A V, mulOn X V f • s = 0 → s = 0)

omit [CharZero k] [Smooth X.hom] [IsNoetherianRing Γ(X.left, V)]
  [HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op V)))] in
include hV hA in
/-- The classes with supports in an affine open vanish above degree zero. -/
theorem subsingleton_localExt_basicOpen (g : Γ(X.left, V)) {p : ℕ} (hp : p ≠ 0) :
    Subsingleton (LocalExt (X.left.basicOpen g) V.isOpen.isLocallyClosed A p) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
  have := subsingleton_ext_freeOn_of_isAffineOpen
    (structureToDifferentialOperatorSheaf X) (hV.basicOpen g) A hA p
  exact subsingleton_localExt_of_subset (SetLike.coe_subset_coe.2 (X.left.basicOpen_le g))

omit [CharZero k] [Smooth X.hom] [IsNoetherianRing Γ(X.left, V)]
  [HasExt.{u} (SheafOfModules.{u} (J := Opens.grothendieckTopology X.left.carrier)
    (differentialOperatorSheaf X))]
  [HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op V)))] in
include hV hA hf in
/-- The sections inject in those on the basic open. -/
theorem eq_zero_of_restrictModule_basicOpen (s : sectionsModule X A V)
    (hs : restrictModule X A (X.left.basicOpen_le f) s = 0) : s = 0 := by
  have : ((forgetAction X).obj A).IsQuasicoherent := hA
  have hinj : ∀ (a : ℕ) (s : sectionsModule X A V), mulOn X V (f ^ a) • s = 0 → s = 0 := by
    intro a
    induction a with
    | zero => intro s hs; rwa [pow_zero, map_one, one_smul] at hs
    | succ a ih => intro s hs; rw [pow_succ, ← mulOn_smul_smul] at hs; exact hf s (ih _ hs)
  obtain ⟨a, ha⟩ := exists_torsion_of_isLocalizingOn V
    (Scheme.Modules.isLocalizingOn_of_isAffineOpen (M := (forgetAction X).obj A) hV) f s hs
  exact hinj a s ha

omit [CharZero k] [Smooth X.hom] [IsNoetherianRing Γ(X.left, V)]
  [HasExt.{u} (SheafOfModules.{u} (J := Opens.grothendieckTopology X.left.carrier)
    (differentialOperatorSheaf X))]
  [HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op V)))] in
include hV hA htors in
/-- The sections on the basic open are torsion along the coordinates. -/
theorem exists_pow_smul_section_basicOpen_eq_zero (g : Γ(X.left, V)) (j : Fin q)
    (y : sectionsModule X A (X.left.basicOpen g)) :
    ∃ a : ℕ, restrictOperators X (X.left.basicOpen_le g) (mulOn X V (c.coord (e j) ^ a)) • y =
      0 := by
  have : ((forgetAction X).obj A).IsQuasicoherent := hA
  obtain ⟨i, t, ht⟩ := exists_lift_of_isLocalizingOn V
    (Scheme.Modules.isLocalizingOn_of_isAffineOpen (M := (forgetAction X).obj A) hV) g y
  obtain ⟨a, ha⟩ := htors j t
  obtain ⟨v, hv⟩ := exists_mul_pow_restrictSections_eq_one hV g i
  have hy : mulOn X (X.left.basicOpen g) v • restrictModule X A (X.left.basicOpen_le g) t = y := by
    rw [ht, mulOn_smul_smul, hv, map_one, one_smul]
  refine ⟨a, ?_⟩
  rw [← hy, ClassicalLanglands.restrictOperators_mulOn, mulOn_smul_smul, mul_comm,
    ← mulOn_smul_smul, ← ClassicalLanglands.restrictOperators_mulOn,
    ← restrictModule_smul, ha, map_zero, smul_zero]

include hV c hA htors hf in
/-- The extensions by `A` with supports in `f = 0` vanish up to degree `q`. -/
theorem subsingleton_ext_extendByZero_diff_basicOpen
    (hZ : IsLocallyClosed ((V : Set X.left) \ X.left.basicOpen f)) :
    Subsingleton (Ext.{u} ((LanglandsStatement.extendByZero hZ).obj (structureModule X)) A q) := by
  have := isNoetherianRing_differentialOperatorsOn V hV c
  have h₂ : ∀ p, p ≠ 0 → Subsingleton (LocalExt V V.isOpen.isLocallyClosed A p) := fun p hp => by
    obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
    have := subsingleton_ext_freeOn_of_isAffineOpen
      (structureToDifferentialOperatorSheaf X) hV A hA p
    exact subsingleton_localExt_of_subset subset_rfl
  let C := chartConcentration (k := k) V hZ A 1 hV Set.sdiff_subset
    (subsingleton_ext_freeOn_diff (X.left.basicOpen_le f) hZ h₂
      (fun p hp => subsingleton_localExt_basicOpen hV hA f hp)
      (injective_localExtRes_of_injective (X.left.basicOpen_le f)
        (eq_zero_of_restrictModule_basicOpen hV hA hf)))
  have hO := isChartModule_structureModule (X := X) hV
  cases q with
  | zero => exact C.subsingleton_lt 0 Nat.one_pos _ hO
  | succ q =>
    obtain ⟨ε⟩ := C.nonempty_linearEquiv q _ hO
    rw [add_comm 1 q] at ε
    have : Subsingleton (Ext.{u} ((sectionsAt V).obj (structureModule X))
        (localExtModule V hZ A 1) q) := by
      exact subsingleton_ext_sections_of_torsion hV c e _ (fun j =>
        exists_smul_eq_zero_of_sections (X.left.basicOpen_le f) hZ h₂
          (fun a => functionOperators X V (c.coord (e j) ^ a))
          (exists_pow_smul_section_basicOpen_eq_zero hV c hA e htors f j)) (Nat.lt_succ_self q)
    exact ε.toEquiv.subsingleton

include hV c hA htors hf in
/-- **Injectivity of restriction.** A class of degree `q` on `V` that dies on `V_f` is zero. -/
theorem ext_eq_zero_of_restriction_eq_zero
    (y : Ext.{u} (sectionsSupportedIn (structureModule X) V) A q)
    (hy : (Ext.mk₀ (sectionsSupportedInOfLE (structureModule X) (X.left.basicOpen_le f))).comp y
      (zero_add q) = 0) : y = 0 := by
  let O := structureModule X
  let W := X.left.basicOpen f
  have hZ : IsLocallyClosed ((V : Set X.left) \ W) :=
    isLocallyClosed_diff V.isOpen.isLocallyClosed W.isOpen
  have hW : W ≤ V := X.left.basicOpen_le f
  obtain ⟨g₁, hg₁⟩ := exists_isCanonical_of_open W.isOpen.isLocallyClosed V.isOpen.isLocallyClosed
    (SetLike.coe_subset_coe.2 hW) W.isOpen (Set.inter_eq_left.2 (SetLike.coe_subset_coe.2 hW)) O
  obtain ⟨g₂, hg₂⟩ := exists_isCanonical_of_closed V.isOpen.isLocallyClosed hZ Set.sdiff_subset
    W.isOpen.isClosed_compl ((Set.inter_comm _ _).trans rfl) O
  have hS := shortExact_of_isCanonical hg₁ hg₂ Set.disjoint_sdiff_right
    (Set.union_sdiff_cancel (SetLike.coe_subset_coe.2 hW))
  let iV := extendByZeroIsoSectionsSupportedIn V O
  let iW := extendByZeroIsoSectionsSupportedIn W O
  have hcan : iW.inv ≫ g₁ = sectionsSupportedInOfLE O hW ≫ iV.inv := by
    refine hom_ext_stalkAb fun x => ?_
    by_cases hx : x ∈ W
    · refine (cancel_mono (stalkExtendByZeroIso V.isOpen.isLocallyClosed O (hW hx)).hom).1 ?_
      simp only [iV, iW, extendByZeroIsoSectionsSupportedIn, Iso.symm_inv, asIso_hom,
        Functor.map_comp, Category.assoc, hg₁ x hx (hW hx)]
      rw [map_extendByZeroπ_stalkExtendByZeroIso, map_extendByZeroπ_stalkExtendByZeroIso]
      simp only [← Functor.map_comp, sectionsSupportedInOfLE_ι]
    · exact (isZero_stalkAb_sectionsSupportedIn O hx).eq_of_src _ _
  have hy' : (Ext.mk₀ g₁).comp ((Ext.mk₀ iV.hom).comp y (zero_add q)) (zero_add q) = 0 := by
    have h : g₁ ≫ iV.hom = iW.hom ≫ sectionsSupportedInOfLE O hW := by
      rw [← cancel_mono iV.inv, Category.assoc, iV.hom_inv_id, Category.comp_id, Category.assoc,
        ← hcan, iW.hom_inv_id_assoc]
    rw [Ext.mk₀_comp_mk₀_assoc, h, ← Ext.mk₀_comp_mk₀_assoc, hy, Ext.comp_zero]
  have := subsingleton_ext_extendByZero_diff_basicOpen hV c hA e htors hf hZ
  obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₂ hS A _ hy'
  have h : (Ext.mk₀ iV.hom).comp y (zero_add q) = 0 :=
    hz.symm.trans ((congrArg (fun w => (Ext.mk₀ g₂).comp w (zero_add q))
      (Subsingleton.elim z 0)).trans (Ext.comp_zero _ _ _ _ _))
  refine (Ext.mk₀_id_comp y).symm.trans ?_
  rw [← iV.inv_hom_id, ← Ext.mk₀_comp_mk₀_assoc, h, Ext.comp_zero]

end SatakePackage.LanglandsSatake

end
