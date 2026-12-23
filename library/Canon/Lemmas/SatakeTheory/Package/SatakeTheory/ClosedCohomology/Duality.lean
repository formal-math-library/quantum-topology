import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.ClosedCohomology.Parts

/-!
# Duality for the cohomology of a closed subset

## Main results

* `SatakeTheory.exists_trace`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry

open ClassicalLanglands LanglandsStatement SatakePackage.LanglandsStatement LanglandsSatake
  SatakePackage.LanglandsSatake DerivedCategory TopologicalSpace

noncomputable section

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard

/-- Maps to a shift and maps between shifts. -/
theorem exists_shiftHomEquiv (k : Type*) [CommRing k] {C : Type*} [Category C] [Preadditive C]
    [Linear k C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [∀ n : ℤ, (shiftFunctor C n).Linear k] (A B : C) {j a c : ℤ} (h : j + a = c) :
    ∃ e : (A ⟶ B⟦j⟧) ≃ₗ[k] (A⟦a⟧ ⟶ B⟦c⟧), ∀ {K : C} (x : ShiftedHom K A a) β,
      x ≫ e β = ShiftedHom.comp x β h := by
  let ε := (shiftFunctorAdd' C j a c h).app B
  exact ⟨LinearEquiv.ofBijective
    { toFun := fun β => β⟦a⟧' ≫ ε.inv
      map_add' := fun β β' => by simp
      map_smul' := fun r β => by simp }
    (((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor C a)).homEquiv).trans
      ε.symm.homToEquiv).bijective, fun x β => rfl⟩

/-- Endomorphisms of positive degree as functionals, by a duality and along a family of maps that
separates and extends. -/
theorem exists_endEquiv_dual {k : Type*} [Field k] {C : Type*} [Category C] [Preadditive C]
    [Linear k C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [∀ n : ℤ, (shiftFunctor C n).Linear k] {K : C} {ι : Type*} {A : ι → C} (p : ∀ n, A n ⟶ K)
    {a : ℤ} {j c : ι → ℤ} (h : ∀ n, j n + a = c n)
    (hp : Function.Bijective fun (x : K ⟶ K⟦a⟧) (n : ι) => p n ≫ x)
    (t : ∀ n, Module.Dual k (A n ⟶ (A n)⟦c n⟧))
    (ht : ∀ n, Function.Bijective fun y : A n ⟶ K⟦a⟧ => (t n).comp (Linear.leftComp k _ y))
    {W : ι → Type*} [∀ n, AddCommMonoid (W n)] [∀ n, Module k (W n)]
    (E : ∀ n, (K ⟶ (A n)⟦j n⟧) →ₗ[k] W n) (hE : ∀ n, Function.Bijective (E n)) :
    ∃ Λ : ShiftedHom K K a ≃ₗ[k] ∀ n, Module.Dual k (W n),
      ∀ (x : ShiftedHom K K a) n (β : ShiftedHom K (A n) (j n)),
        Λ x n (E n β) = t n (p n ≫ x.comp β (h n)) := by
  choose s hs using fun n => exists_shiftHomEquiv k K (A n) (h n)
  let P : (K ⟶ K⟦a⟧) →ₗ[k] ∀ n, (A n ⟶ K⟦a⟧) := LinearMap.pi fun n => Linear.leftComp k _ (p n)
  refine ⟨((LinearEquiv.ofBijective P hp).trans (LinearEquiv.piCongrRight fun n =>
    LinearEquiv.ofBijective ((Linear.comp _ _ _).compr₂ (t n)) (ht n))).trans
      (LinearEquiv.piCongrRight fun n =>
        ((LinearEquiv.ofBijective (E n) (hE n)).symm.trans (s n)).dualMap), fun x n β => ?_⟩
  have h₁ : (LinearEquiv.ofBijective (E n) (hE n)).symm (E n β) = β :=
    (LinearEquiv.ofBijective (E n) (hE n)).symm_apply_apply β
  change t n ((p n ≫ x) ≫ s n ((LinearEquiv.ofBijective (E n) (hE n)).symm (E n β))) = _
  rw [h₁, Category.assoc, hs]

/-- A functional that makes composition perfect in the derived category does so for extensions. -/
theorem bijective_yonedaMap_of_trace {k : Type*} [Field k] {C : Type*} [Category C] [Abelian C]
    [Linear k C] [HasExt C] [HasDerivedCategory C] {O : C} {N : ℕ}
    (t : Module.Dual k ((singleFunctor C 0).obj O ⟶ ((singleFunctor C 0).obj O)⟦(N : ℤ)⟧))
    (ht : Function.Bijective fun y : (singleFunctor C 0).obj O ⟶
      ((singleFunctor C 0).obj O)⟦(N : ℤ)⟧ => t.comp (Linear.leftComp k _ y)) :
    Function.Bijective ((yonedaMap k O N O N 0 (add_zero _)).compr₂
      (t ∘ₗ (Ext.homLinearEquiv (R := k)).toLinearMap)) := by
  obtain ⟨e, he⟩ := exists_shiftHomEquiv k ((singleFunctor C 0).obj O) ((singleFunctor C 0).obj O)
    (j := ((0 : ℕ) : ℤ)) (a := (N : ℤ)) (c := (N : ℤ)) (by simp)
  have h := ((((Ext.homLinearEquiv (R := k) (X := O) (Y := O) (n := 0)).trans
    e).dualMap).bijective.comp ht).comp (Ext.homEquiv (X := O) (Y := O) (n := N)).bijective
  convert h using 1
  refine funext fun x => LinearMap.ext fun y => ?_
  refine congrArg t ?_
  change (x.comp y (add_zero _)).hom = x.hom ≫ e y.hom
  rw [Ext.comp_hom, he]

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [IsProper X.hom]

/-- Poincaré duality on the part of dimension `n`, by one functional. -/
theorem exists_trace (n : ℕ) :
    ∃ t : Module.Dual k ((singleFunctor _ 0).obj (structureModuleOfDim X n) ⟶
        ((singleFunctor _ 0).obj (structureModuleOfDim X n))⟦((2 * n : ℕ) : ℤ)⟧),
      ∀ N, holonomicComplexes X N → Function.Bijective
        fun y : (singleFunctor _ 0).obj (structureModuleOfDim X n) ⟶ N =>
          t.comp (Linear.leftComp k _ y) := by
  let _ := fun Y : Over (Spec (CommRingCat.of k)) =>
    HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf Y))
  obtain ⟨Φ, hbij, hnat⟩ := hasNatDuality_structureModuleOfDim X n
  exact exists_trace_of_natBijective ((holonomicComplexes X).prop_of_iso
    ((shiftFunctorZero _ ℤ).app _) (holonomicComplexes_shift_structureModuleOfDim X n 0))
      Φ hbij hnat

variable {Z : Set X.left} {hZ : IsClosed Z}

omit [IsAlgClosed k] in
/-- Maps from the constant sheaf on `Z` to a holonomic complex there, by the parts of each
dimension. -/
theorem bijective_parts {N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hN : holonomicComplexes X N)
    (hN' : supportOutside (Closeds.compl ⟨Z, hZ⟩) (differentialOperatorSheaf X) N) :
    Function.Bijective fun (x : constantComplex X hZ ⟶ N) (n : ℕ) =>
      (singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf X)) 0).map
        (sectionsSupportedInι (structureModule X) (dimensionLocus X n)) ≫
          toConstantComplex X hZ ≫ x := by
  refine ⟨fun x y h => (bijective_toConstantComplex_comp hN hN').1
    (hom_ext_parts fun n => congrFun h n), fun y => ?_⟩
  obtain ⟨s, hs⟩ := exists_dimensionLocus_le X
  obtain ⟨f, hf⟩ := exists_forall_map_comp_eq
    (singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf X)) 0)
    sectionsSupportedInι_retraction_self (fun _ _ h => sectionsSupportedInι_retraction_of_ne h)
    (fun _ hn => isZero_sectionsSupportedIn (structureModule X) (hs _ hn)) y
  obtain ⟨x, hx⟩ := (bijective_toConstantComplex_comp hN hN').2 f
  exact ⟨x, funext fun n => (congrArg (_ ≫ ·) hx).trans (hf n)⟩

end SatakePackage.SatakeTheory

end
