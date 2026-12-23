import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.StructureModuleDual
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Weight.ClauseHolonomic

/-!
# Classes spanned by supported ones

On a smooth proper variety, if restriction to closed subsets is jointly injective on the classes
of the dual of a holonomic module, the classes of the module in the complementary degree are sums
of classes that factor through complexes supported on those subsets.

## Main results

* `LanglandsSatake.mem_iSup_classesOutside`
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  TopologicalSpace LanglandsStatement SatakePackage.LanglandsStatement DerivedCategory Opposite
  ClassicalLanglands.ProperComparison

namespace SatakePackage.LanglandsSatake

open SatakePackage

attribute [local instance] SheafOfModules.hasExt

attribute [local instance 10000] CategoryTheory.instHasWeakSheafifyOfHasSheafify

section Perfect

universe w

variable {k : Type*} [Field k] {C : Type*} [Category* C] [Abelian C] [HasExt.{u} C] [Linear k C]
  {O : C} {N : ℕ}

/-- Composition with classes into `O`, followed by a functional, is a perfect pairing on the classes
of `M`. -/
private def IsPerfect (τ : Module.Dual k (Ext O O N)) (M : C) : Prop :=
  ∀ i j (h : i + j = N), Function.Bijective fun a : Ext O M i =>
    τ.comp (yonedaMap k O N M i j h a)

private theorem exists_isPerfect [HasDerivedCategory.{w} C] {P : ObjectProperty (DerivedCategory C)}
    (hO : P ((singleFunctor C 0).obj O))
    (h : HasNatDuality P k ((singleFunctor C 0).obj O) (((singleFunctor C 0).obj O)⟦(N : ℤ)⟧)) :
    ∃ τ : Module.Dual k (Ext O O N), ∀ M : C,
      (∀ a : ℤ, P (((singleFunctor C 0).obj M)⟦a⟧)) → IsPerfect τ M := by
  obtain ⟨Φ, hbij, hnat⟩ := h
  exact bijective_ext_comp_of_natBijective O N hO Φ hbij hnat

end Perfect

section Trace

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]

universe w

private theorem exists_isPerfect_structureModuleOfDim [∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
    (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom] [IsProper X.hom] (n : ℕ) :
    ∃ τ : Module.Dual k (Ext (structureModuleOfDim X n) (structureModuleOfDim X n) (2 * n)),
      ∀ M, IsHolonomicDModule M → IsPerfect τ M := by
  obtain ⟨τ, hτ⟩ := exists_isPerfect (P := holonomicComplexes X)
    (holonomicComplexes_single (isHolonomicDModule_structureModuleOfDim n))
    (hasNatDuality_structureModuleOfDim X n)
  exact ⟨τ, fun M hM => hτ M fun a =>
    (holonomicComplexes X).le_shift a _ (holonomicComplexes_single hM)⟩

/-- Composition with classes into `O_n`, followed by one functional, is a perfect pairing on the
holonomic modules with shifts. -/
theorem exists_perfect_trace [∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
    (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom] [IsProper X.hom] (n : ℕ) :
    ∃ τ : Module.Dual k (Ext (structureModuleOfDim X n) (structureModuleOfDim X n) (2 * n)),
      ∀ M, IsHolonomicDModule M → ∀ i j (h : i + j = 2 * n),
        Function.Bijective fun a : Ext (structureModuleOfDim X n) M i =>
          τ.comp (yonedaMap k (structureModuleOfDim X n) (2 * n) M i j h a) :=
  exists_isPerfect_structureModuleOfDim X n

/-- No classes of a holonomic module lie above twice the dimension. -/
theorem subsingleton_ext_structureModuleOfDim (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
    [IsProper X.hom] {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : IsHolonomicDModule M) {n j : ℕ} (hn : 2 * n < j) :
    Subsingleton (Ext (structureModuleOfDim X n) M j) := by
  let _ := fun Y : Over (Spec (CommRingCat.of k)) =>
    HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf Y))
  obtain ⟨Φ, hbij, -⟩ := hasNatDuality_structureModuleOfDim X n
  exact (subsingleton_ext_of_natBijective (structureModuleOfDim X n) (2 * n) Φ hbij M
    (fun a => (holonomicComplexes X).le_shift a _ (holonomicComplexes_single hM)) hn).1

end Trace

section Span

universe w

variable {k : Type*} [Field k] {C : Type*} [Category* C] [Abelian C] [HasExt.{u} C] [Linear k C]
  {O M' : C} {ι : Type*} {L : ι → C} (r : ∀ l, M' ⟶ L l) {N i j : ℕ} (h : i + j = N)

variable (k O j) in
/-- Composition of classes with a map on the left. -/
private def precompMap {A B : C} (f : A ⟶ B) : Ext B O j →ₗ[k] Ext A O j where
  toFun x := (Ext.mk₀ f).comp x (zero_add j)
  map_add' _ _ := Ext.comp_add _ _ _ _
  map_smul' c _ := Ext.comp_smul _ _ _ c

private theorem precompMap_hom [HasDerivedCategory.{w} C] {A B : C} (f : A ⟶ B)
    (b : Ext B O j) : (singleFunctor C 0).map f ≫ b.hom = (precompMap k O j f b).hom := by
  simp only [precompMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp]

private theorem iSup_range_precompMap_eq_top (τ : Module.Dual k (Ext O O N))
    (hM' : IsPerfect τ M') (hO : IsPerfect τ O)
    (hinj : ∀ a : Ext O M' i, (∀ l b, a.comp (precompMap k O j (r l) b) h = 0) → a = 0) :
    ⨆ l, LinearMap.range (precompMap k O j (r l)) = ⊤ := by
  refine Submodule.dualAnnihilator_eq_bot_iff.1 (eq_bot_iff.2 fun φ hφ => ?_)
  obtain ⟨a, rfl⟩ := (hM' i j h).2 φ
  rw [Submodule.mem_bot, hinj a fun l b => (hO N 0 (add_zero N)).1 (LinearMap.ext fun f => ?_)]
  · exact congrArg τ.comp (map_zero _) |>.trans τ.comp_zero
  obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 f
  have h0 := (Submodule.mem_dualAnnihilator _).1 hφ _ (Submodule.mem_iSup_of_mem l
    ⟨b.comp (Ext.mk₀ g) (add_zero j), rfl⟩)
  simp only [LinearMap.comp_apply, yonedaMap_apply, map_zero,
    LinearMap.zero_apply] at h0 ⊢
  rw [← h0]
  simp only [precompMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Ext.comp_assoc a _ _ h (add_zero j) (by omega), Ext.comp_assoc_of_third_deg_zero]

end Span

section Transpose

universe v v₀

/-- Transposition by a duality: maps `L' ⟶ S⟦j⟧`, `L'` the dual of `L` and `S` self-dual, give all
maps `S ⟶ L⟦j⟧`, keeping every property kept by composition, shifts and the duality. -/
theorem exists_transpose {C : Type v} [Category.{v₀} C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] (D : Cᵒᵖ ⥤ C) [D.Additive]
    (η : 𝟭 C ⟶ D.rightOp ⋙ D) {L L' S : C} (j : ℤ) [IsIso (η.app L)] (e : D.obj (op L) ≅ L')
    (q : D.obj (op (S⟦-j⟧)) ≅ S⟦j⟧) :
    ∃ Ψ : (L' ⟶ S⟦j⟧) →+ (S ⟶ L⟦j⟧), Function.Surjective Ψ ∧
      ∀ (P : ∀ ⦃A B : C⦄, (A ⟶ B) → Prop),
        (∀ ⦃A B B' : C⦄ (f : A ⟶ B) (g : B ⟶ B'), P f → P (f ≫ g)) →
        (∀ ⦃A' A B : C⦄ (g : A' ⟶ A) (f : A ⟶ B), P f → P (g ≫ f)) →
        (∀ ⦃A B : C⦄ (f : A ⟶ B), P f → P ((shiftFunctor C j).map f)) →
        (∀ ⦃A B : C⦄ (f : A ⟶ B), P f → P (D.map f.op)) → ∀ y, P y → P (Ψ y) := by
  let c := (shiftFunctorCompIsoId C (-j) j (neg_add_cancel j)).app S
  let ψ : (L' ⟶ S⟦j⟧) → (S ⟶ L⟦j⟧) := fun y =>
    c.inv ≫ (shiftFunctor C j).map
      (η.app (S⟦-j⟧) ≫ D.map (e.hom ≫ y ≫ q.inv).op ≫ inv (η.app L))
  refine ⟨AddMonoidHom.mk' ψ fun y y' => by
      simp only [ψ, Preadditive.add_comp, Preadditive.comp_add, op_add, Functor.map_add],
    fun f => ?_, fun P h₁ h₂ h₃ h₄ y hy => h₂ _ _ (h₃ _ (h₂ _ _ (h₁ _ _
      (h₄ _ (h₂ _ _ (h₁ _ _ hy))))))⟩
  obtain ⟨g, hg⟩ := (shiftFunctor C j).map_surjective (c.hom ≫ f)
  refine ⟨e.inv ≫ D.map g.op ≫ q.hom, ?_⟩
  have hn : η.app (S⟦-j⟧) ≫ D.map (D.map g.op).op ≫ inv (η.app L) = g := by
    rw [← Category.assoc, IsIso.comp_inv_eq]
    exact (η.naturality g).symm
  simp only [AddMonoidHom.mk'_apply, ψ, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
    Category.comp_id]
  rw [hn, hg, c.inv_hom_id_assoc]

universe w w₀ v₁

variable {k : Type*} [Field k] {C : Type v} [Category.{v₁} C] [Abelian C] [HasExt.{w₀} C]
  [HasDerivedCategory.{w} C] [Linear k C] {O M M' : C}

/-- **Classes spanned by those with a property.** Let `M'` be the dual of `M` and `O` self-dual. If
composition with maps `r l` out of `M'` is jointly injective on classes from `O`, and `r l` has a
property `P l` kept by composition, shifts and the duality, the classes from `O` to `M` are sums of
classes with one of these properties. -/
private theorem mem_iSup_of_duality (D : (DerivedCategory C)ᵒᵖ ⥤ DerivedCategory C) [D.Additive]
    (η : 𝟭 (DerivedCategory C) ⟶ D.rightOp ⋙ D) (j : ℕ)
    (hη : IsIso (η.app ((singleFunctor C 0).obj M)))
    (e : D.obj (op ((singleFunctor C 0).obj M)) ≅ (singleFunctor C 0).obj M')
    (hO : Nonempty (D.obj (op ((singleFunctor C 0).obj O)) ≅ (singleFunctor C 0).obj O))
    (hD : ∀ {T : Pretriangulated.Triangle (DerivedCategory C)}, T ∈ distTriang _ →
      ∃ h, Pretriangulated.Triangle.mk (D.map T.mor₂.op) (D.map T.mor₁.op) h ∈ distTriang _)
    {ι : Type*} (P : ι → ∀ ⦃A B : DerivedCategory C⦄, (A ⟶ B) → Prop)
    (h₁ : ∀ l ⦃A B B' : DerivedCategory C⦄ (f : A ⟶ B) (g : B ⟶ B'), P l f → P l (f ≫ g))
    (h₂ : ∀ l ⦃A' A B : DerivedCategory C⦄ (g : A' ⟶ A) (f : A ⟶ B), P l f → P l (g ≫ f))
    (h₃ : ∀ l ⦃A B : DerivedCategory C⦄ (f : A ⟶ B), P l f →
      P l ((shiftFunctor _ (j : ℤ)).map f))
    (h₄ : ∀ l ⦃A B : DerivedCategory C⦄ (f : A ⟶ B), P l f → P l (D.map f.op))
    {L : ι → C} (r : ∀ l, M' ⟶ L l) (hr : ∀ l, P l ((singleFunctor C 0).map (r l))) {N i : ℕ}
    (h : i + j = N) (τ : Module.Dual k (Ext O O N)) (hM' : IsPerfect τ M') (hτ : IsPerfect τ O)
    (hinj : ∀ a : Ext O M' i, (∀ l b, a.comp (precompMap k O j (r l) b) h = 0) → a = 0)
    {S : ι → AddSubgroup (Ext O M j)} (hS : ∀ l y, P l (Ext.hom y) → y ∈ S l) (x : Ext O M j) :
    x ∈ ⨆ l, S l := by
  obtain ⟨dO⟩ := hO
  obtain ⟨q⟩ := Pretriangulated.nonempty_iso_obj_shift D hD ((singleFunctor C 0).obj O) (-(j : ℤ))
  obtain ⟨Ψ, hΨ, hP⟩ := exists_transpose D η (j : ℤ) e
    (q ≪≫ (shiftFunctor _ _).mapIso dO ≪≫ eqToIso (by rw [neg_neg]))
  let back : Ext M' O j →+ Ext O M j :=
    (Ext.homAddEquiv.symm.toAddMonoidHom).comp (Ψ.comp Ext.homAddEquiv.toAddMonoidHom)
  obtain ⟨y₀, hy₀⟩ := hΨ x.hom
  obtain ⟨y, rfl⟩ := Ext.homAddEquiv.surjective y₀
  rw [← (Ext.homAddEquiv.symm_apply_eq.2 hy₀ : back y = x)]
  refine Submodule.iSup_induction (motive := fun y => back y ∈ _) _
    ((iSup_range_precompMap_eq_top r h τ hM' hτ hinj).ge Submodule.mem_top)
    (fun l y hy => AddSubgroup.mem_iSup_of_mem l (hS l _ ?_)) ?_
    fun y y' hy hy' => by rw [map_add]; exact add_mem hy hy'
  · rw [show (back y).hom = Ψ y.hom from Ext.homAddEquiv.apply_symm_apply _]
    obtain ⟨b, rfl⟩ := hy
    refine hP (P l) (h₁ l) (h₂ l) (h₃ l) (h₄ l) _ ?_
    rw [← precompMap_hom]
    exact h₁ l _ _ (hr l)
  · rw [map_zero]
    exact zero_mem _

end Transpose

attribute [local instance] HasDerivedCategory.standard

section Generic

variable {k : Type u} [Field k] {X : Scheme.{u}}
  {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} [Linear k (SheafOfModules.{u} R)]
  {O M' : SheafOfModules.{u} R} {ι : Type*} {T : ι → Set X} (hT : ∀ l, IsClosed (T l)) {j : ℕ}

variable (k O M' j) in
/-- Precomposition with restriction to a closed subset. -/
def precompRestrict (l : ι) :
    Ext ((extendByZero (hT l).isLocallyClosed).obj M') O j →ₗ[k] Ext M' O j :=
  precompMap k O j (restrictToClosed M' (hT l))

omit [Linear k (SheafOfModules.{u} R)] in
/-- Restriction to a closed subset factors outside its complement. -/
theorem factorsOutside_restrictToClosed {Z : Set X} (hZ : IsClosed Z) (M : SheafOfModules.{u} R) :
    FactorsOutside (⟨Zᶜ, hZ.isOpen_compl⟩ : Opens X)
      ((singleFunctor _ 0).map (restrictToClosed M hZ)) :=
  ⟨_, _, 𝟙 _, supportOutside_single_of_isZero_stalkAb (R := R) (U := ⟨Zᶜ, hZ.isOpen_compl⟩)
    fun _ hx => isZero_stalkAb_extendByZero _ _ hx, Category.comp_id _⟩

end Generic

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom] [IsProper X.hom]
  {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)} {ι : Type*} {T : ι → Set X.left}
  (hT : ∀ l, IsClosed (T l)) {n i j : ℕ} (h : i + j = 2 * n)

omit [IsProper X.hom] in
/-- Duality fixes each part `O_n` of a smooth variety, given by its scheme. -/
private theorem nonempty_duality_of_eq (Y : SmoothVariety k) (hY : Y.obj = X) (n : ℕ) :
    Nonempty ((duality X).obj (op ((singleFunctor _ 0).obj (structureModuleOfDim X n))) ≅
      (singleFunctor _ 0).obj (structureModuleOfDim X n)) := by
  subst hY
  exact nonempty_duality_structureModuleOfDim Y n

/-- **Classes spanned by supported ones.** -/
theorem mem_iSup_classesOutside (hM : IsHolonomicDModule M) (hM' : IsHolonomicDModule M')
    (e : (duality X).obj (op ((singleFunctor _ 0).obj M)) ≅ (singleFunctor _ 0).obj M')
    (hinj : ∀ a : Ext (structureModuleOfDim X n) M' i,
      (∀ l b, a.comp (precompRestrict k (structureModuleOfDim X n) M' hT j l b) h = 0) → a = 0)
    (x : Ext (structureModuleOfDim X n) M j) :
    x ∈ ⨆ l, classesOutside (⟨(T l)ᶜ, (hT l).isOpen_compl⟩ : X.left.Opens)
      (structureModuleOfDim X n) M j := by
  obtain ⟨τ, hτ⟩ := exists_isPerfect_structureModuleOfDim.{u, u + 1} X n
  refine mem_iSup_of_duality (k := k) (duality X) (biduality X) j
    (isIso_biduality_app_single X (isHolonomicDModule_iff.1 hM).1 0) e
    (nonempty_duality_of_eq X ⟨X, ‹_›, inferInstance, inferInstance⟩ rfl n)
    (fun hT => exists_distinguished_duality_map X hT)
    (fun l _ _ f => FactorsOutside (⟨(T l)ᶜ, (hT l).isOpen_compl⟩ : X.left.Opens) f)
    (fun _ _ _ _ _ g hf => hf.comp g) (fun _ _ _ _ g _ hf => hf.precomp g)
    (fun _ _ _ _ hf => hf.shift _) (fun l _ _ _ hf => ?_)
    (fun l => restrictToClosed M' (hT l)) (fun l => factorsOutside_restrictToClosed (hT l) M') h τ
    (hτ M' hM') (hτ _ (isHolonomicDModule_structureModuleOfDim n)) hinj (fun _ _ hy => hy) x
  obtain ⟨N, u, v, hN, rfl⟩ := hf
  exact ⟨(duality X).obj (op N), (duality X).map v.op, (duality X).map u.op,
    supportOutside_duality X _ hN, ((duality X).map_comp _ _).symm⟩

end SatakePackage.LanglandsSatake

end
