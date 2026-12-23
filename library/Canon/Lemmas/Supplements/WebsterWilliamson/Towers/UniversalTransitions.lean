import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.TowerMembers

/-!
# Universal transition maps

The `n`-th member of a sequence of complexes of modules over the rings `R / I ^ n` is the derived
tensor product of the next member with `R / I ^ n`, if the transition map is universal among the
maps to complexes of modules over `R / I ^ n`. It is enough to have this for modules in one degree.
This file shows that the transition maps of a complex of projective systems are universal, if and
only if there are no maps from the complex to the systems whose transition maps are zero.

## Main result

* `Supplements.Towers.forall_bijective_memberTransition_iff`
-/

open CategoryTheory Limits Opposite DerivedCategory Pretriangulated ZeroObject

noncomputable section

namespace Supplements.Towers

section Triangles

variable {T P : Type*} [Category* T] [Category* P] [HasShift T ℤ] [HasShift P ℤ] {M : T ⥤ P}
  [M.CommShift ℤ] {s : P ⥤ P} [s.CommShift ℤ] (θ : M ⟶ M ⋙ s)

theorem bijective_comp_map_shift [NatTrans.CommShift θ ℤ] {K : T} {W : P} (a : ℤ)
    (h : Function.Bijective fun φ : M.obj K ⟶ W ↦ θ.app K ≫ s.map φ) :
    Function.Bijective fun φ : M.obj (K⟦a⟧) ⟶ W⟦a⟧ ↦ θ.app (K⟦a⟧) ≫ s.map φ := by
  let c := (M.commShiftIso a).app K
  let d := (s.commShiftIso a).app W
  let F : (M.obj K ⟶ W) ≃ (M.obj (K⟦a⟧) ⟶ W⟦a⟧) :=
    (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor P a)).homEquiv.trans
      (c.symm.homCongr (Iso.refl _))
  let F' : (M.obj K ⟶ s.obj W) ≃ (M.obj (K⟦a⟧) ⟶ s.obj (W⟦a⟧)) :=
    (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor P a)).homEquiv.trans
      (c.symm.homCongr d.symm)
  rw [← Function.Bijective.of_comp_iff _ F.bijective]
  convert F'.bijective.comp h using 1
  ext φ
  simp [F, F', c, d, NatTrans.app_shift θ a K, Functor.commShiftIso_comp_inv_app,
    Functor.commShiftIso_inv_naturality, ← Functor.map_comp_assoc]

variable [Preadditive T] [Preadditive P] [HasZeroObject T] [HasZeroObject P]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [∀ n : ℤ, (shiftFunctor P n).Additive]
  [Pretriangulated T] [Pretriangulated P] [HasBinaryBiproducts P] [M.Additive] [M.IsTriangulated]
  [s.Additive] {G : P ⥤ T} (adj : M ⊣ G)

omit [s.CommShift ℤ] in
theorem bijective_comp_map_of_orthogonal {K : T} {W : P}
    (h : IsIso (biprod.lift (adj.counit.app W) (M.map (difference θ adj (0 : W ⟶ s.obj W)))))
    (hK : ∀ N : T, θ.app N = 0 → Nonempty (M.obj N ≅ W) →
      (∀ f : K ⟶ N, f = 0) ∧ ∀ f : K ⟶ N⟦(1 : ℤ)⟧, f = 0) :
    Function.Bijective fun φ : M.obj K ⟶ W ↦ θ.app K ≫ s.map φ := by
  obtain ⟨N, f, δ, hf, hf', hT⟩ := exists_distTriang θ adj (0 : W ⟶ s.obj W) h
  have hN : θ.app N = 0 := by
    rw [defect, comp_zero, sub_zero] at hf'
    exact (cancel_mono (s.map f)).1 (hf'.trans zero_comp.symm)
  obtain ⟨h₀, h₁⟩ := hK N hN ⟨asIso f⟩
  have key (φ : M.obj K ⟶ W) : adj.homEquiv _ _ φ ≫ difference θ adj (0 : W ⟶ s.obj W) =
      adj.homEquiv _ _ (θ.app K ≫ s.map φ) := by
    rw [homEquiv_comp_difference, defect, comp_zero, sub_zero]
  refine ⟨fun φ φ' hφ ↦ sub_eq_zero.1 ((adj.homAddEquiv _ _).map_eq_zero_iff.1 ?_), fun ψ ↦ ?_⟩
  · obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ hT (adj.homEquiv _ _ (φ - φ')) ((key _).trans (by
      have : θ.app K ≫ s.map (φ - φ') = 0 := by
        rw [s.map_sub, Preadditive.comp_sub]
        exact sub_eq_zero.2 hφ
      rw [this]
      exact adj.homAddEquiv_zero _ _))
    exact hg.trans ((congrArg (· ≫ _) (h₀ g)).trans zero_comp)
  · obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₃ _ hT (adj.homEquiv _ _ ψ) (h₁ _)
    obtain ⟨φ, rfl⟩ := (adj.homEquiv _ _).surjective g
    exact ⟨φ, (adj.homEquiv _ _).injective ((key φ).symm.trans hg.symm)⟩

variable (𝒲 : ObjectProperty P) [𝒲.IsClosedUnderIsomorphisms] [𝒲.IsStableUnderShift ℤ]

variable [M.ReflectsIsomorphisms] [NatTrans.CommShift θ ℤ] in
/-- The transition maps of an object are universal, if and only if it has no maps to the objects
whose transition maps are zero. -/
theorem forall_bijective_comp_map_iff {K : T} (h : ∀ {W : P} (u : W ⟶ s.obj W),
      IsIso (biprod.lift (adj.counit.app W) (M.map (difference θ adj u)))) :
    (∀ W, 𝒲 W → Function.Bijective fun φ : M.obj K ⟶ W ↦ θ.app K ≫ s.map φ) ↔
      ∀ N, 𝒲 (M.obj N) → θ.app N = 0 → ∀ f : K ⟶ N, f = 0 := by
  refine ⟨fun hK N hN hN' f ↦ ?_, fun hK W hW ↦
    bijective_comp_map_of_orthogonal θ adj (h 0) fun N hN ⟨e⟩ ↦ ⟨hK N (𝒲.prop_of_iso e.symm hW) hN,
      hK _ (𝒲.prop_of_iso ((M.commShiftIso (1 : ℤ)).symm.app N) (𝒲.le_shift (1 : ℤ) _
        (𝒲.prop_of_iso e.symm hW))) ?_⟩⟩
  · obtain ⟨d, hd, hd'⟩ := exists_addMonoidHom (K := K) θ adj (h (θ.app N))
    obtain ⟨y, rfl⟩ := (hd' f).1 ((hK _ hN).1 (by
      have := θ.naturality f
      dsimp at this ⊢
      rw [← this, hN', comp_zero, s.map_zero, comp_zero]))
    refine (hd y).2 ?_
    obtain ⟨e⟩ : Nonempty ((M.obj N)⟦(-1 : ℤ)⟧⟦(1 : ℤ)⟧ ≅ M.obj N) := ⟨shiftNegShift _ _⟩
    obtain ⟨x, hx⟩ := (bijective_comp_map_shift θ 1 (hK _ (𝒲.le_shift (-1 : ℤ) _ hN))).2
      (y ≫ s.map e.inv)
    refine ⟨x ≫ e.hom, ?_⟩
    dsimp only at hx
    rw [defect, hN', comp_zero, sub_zero, s.map_comp, reassoc_of% hx, ← s.map_comp, e.inv_hom_id,
      s.map_id, Category.comp_id]
  · rw [NatTrans.app_shift θ, hN]
    simp

end Triangles

section Bounds

variable (P : Type*) [Category* P] [Abelian P] [HasDerivedCategory P]

/-- The complexes whose cohomology lies in one degree. -/
def oneDegree : ObjectProperty (DerivedCategory P) := fun X ↦ ∃ i : ℤ, X.IsGE i ∧ X.IsLE i

instance : (oneDegree P).IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨i, _, _⟩ ↦ ⟨i, TStructure.t.isGE_of_iso e i, TStructure.t.isLE_of_iso e i⟩

instance : (oneDegree P).IsStableUnderShift ℤ where
  isStableUnderShiftBy n :=
    { le_shift X := fun ⟨i, _, _⟩ ↦ ⟨i - n, TStructure.t.isGE_shift X i n _ (by lia),
        TStructure.t.isLE_shift X i n _ (by lia)⟩ }

variable {P} {Q : ℕ → Type*}
  [∀ n, Category* (Q n)] [∀ n, Abelian (Q n)] [∀ n, HasDerivedCategory (Q n)] (E : ∀ n, P ⥤ Q n)
  [∀ n, (E n).Additive] [∀ n, PreservesFiniteLimits (E n)] [∀ n, PreservesFiniteColimits (E n)]
  (hE : ∀ X, (∀ n, IsZero ((E n).obj X)) → IsZero X)

include hE

theorem isZero_homologyFunctor_iff {X : DerivedCategory P} {i : ℤ} :
    IsZero ((homologyFunctor P i).obj X) ↔
      ∀ n, IsZero ((homologyFunctor (Q n) i).obj ((E n).mapDerivedCategory.obj X)) :=
  ⟨fun h n ↦ ((E n).map_isZero h).of_iso (((E n).mapDerivedHomologyIso i).app X),
    fun h ↦ hE _ fun n ↦ (h n).of_iso (((E n).mapDerivedHomologyIso i).symm.app X)⟩

theorem isGE_iff_forall {X : DerivedCategory P} {a : ℤ} :
    X.IsGE a ↔ ∀ n, ((E n).mapDerivedCategory.obj X).IsGE a := by
  simp_rw [isGE_iff, isZero_homologyFunctor_iff E hE]
  exact ⟨fun h n i hi ↦ h i hi n, fun h i hi n ↦ h n i hi⟩

theorem isLE_iff_forall {X : DerivedCategory P} {a : ℤ} :
    X.IsLE a ↔ ∀ n, ((E n).mapDerivedCategory.obj X).IsLE a := by
  simp_rw [isLE_iff, isZero_homologyFunctor_iff E hE]
  exact ⟨fun h n i hi ↦ h i hi n, fun h i hi n ↦ h n i hi⟩

end Bounds

section Members

variable {C : Type*} [Category* C] [Abelian C] {B : ℕ → ObjectProperty C} (hB : Monotone B)
  {A : Type*} [Category* A] [Abelian A] (e : A ≌ System B)

theorem isZero_of_familyMember {X : Family B} (h : ∀ n, IsZero ((familyMember B n).obj X)) :
    IsZero X :=
  (IsZero.iff_id_eq_zero _).2 (by
    ext n
    exact congr(($((h n.as).eq_of_src (𝟙 _) 0)).hom))

theorem isZero_of_towerMember {X : A} (h : ∀ n, IsZero ((towerMember e n).obj X)) : IsZero X := by
  exact (IsZero.iff_id_eq_zero _).2 ((towerFamily e).map_injective
    ((isZero_of_familyMember (X := (towerFamily e).obj X) h).eq_of_src _ _))

variable [∀ n, (B n).IsClosedUnderSubobjects] [∀ n, (B n).IsClosedUnderQuotients]
  [∀ n, (B n).IsClosedUnderFiniteProducts] [∀ n, (B n).ContainsZero] [e.functor.Additive]
  [HasDerivedCategory A] [HasDerivedCategory (Family B)]
  [∀ n, HasDerivedCategory (B n).FullSubcategory] {K : DerivedCategory A}

theorem bijective_piMap_iff {ι : Type*} {α β : ι → Type*} [∀ i, Nonempty (α i)]
    [∀ i, Nonempty (β i)] {f : ∀ i, α i → β i} :
    Function.Bijective (Pi.map f) ↔ ∀ i, Function.Bijective (f i) := by
  classical
  refine ⟨fun h i ↦ ⟨Pi.map_injective.1 h.1 i, fun y ↦ ?_⟩, .piMap⟩
  obtain ⟨x, hx⟩ := h.2 (Function.update (fun _ ↦ Classical.arbitrary _) i y)
  exact ⟨x i, (congrFun hx i).trans (Function.update_self ..)⟩

/-- The transition maps are bijective on the maps to a complex of families, if and only if they are
so on the maps to its members. -/
theorem bijective_derivedTransition_iff {W : DerivedCategory (Family B)}
    {V : ∀ n, DerivedCategory (B n).FullSubcategory}
    (i : ∀ n, (familyMember B n).mapDerivedCategory.obj W ≅ V n) :
    (Function.Bijective fun φ : (towerFamily e).mapDerivedCategory.obj K ⟶ W ↦
      (derivedTransition (familyTransition hB e)).app K ≫
        (delayFamily hB).mapDerivedCategory.map φ) ↔
    ∀ n, Function.Bijective fun f : (towerMember e n).mapDerivedCategory.obj K ⟶ V n ↦
      memberTransition hB e n K ≫ (classInclusion hB n).mapDerivedCategory.map f := by
  rw [← bijective_piMap_iff, ← Function.Bijective.of_comp_iff _ (familyMaps e K i).bijective,
    ← Function.Bijective.of_comp_iff' (delayedMaps hB e K i).bijective]
  refine iff_of_eq (congrArg _ (funext fun φ ↦ funext fun n ↦ ?_))
  exact delayedMaps_comp_map hB e K i φ n

theorem derivedTransition_eq_zero_iff :
    (derivedTransition (familyTransition hB e)).app K = 0 ↔ ∀ n, memberTransition hB e n K = 0 := by
  refine ⟨fun h n ↦ ?_, fun h ↦ delayFamily_hom_ext hB fun n ↦ ?_⟩
  · rw [← cancel_mono ((classInclusion hB n).mapDerivedCategory.map ((memberIso e n).hom.app K)),
      ← memberIso_hom_comp, h, Functor.map_zero, zero_comp, comp_zero, zero_comp]
  · rw [← cancel_mono ((delayIso hB n).hom.app _), ← cancel_epi ((memberIso e (n + 1)).hom.app K),
      memberIso_hom_comp, h, Functor.map_zero, zero_comp, zero_comp, comp_zero]

omit [HasDerivedCategory (Family B)] in
theorem isGE_iff_towerMember {a : ℤ} :
    K.IsGE a ↔ ∀ n, ((towerMember e n).mapDerivedCategory.obj K).IsGE a :=
  isGE_iff_forall (towerMember e) fun _ ↦ isZero_of_towerMember e

omit [HasDerivedCategory (Family B)] in
theorem isLE_iff_towerMember {a : ℤ} :
    K.IsLE a ↔ ∀ n, ((towerMember e n).mapDerivedCategory.obj K).IsLE a :=
  isLE_iff_forall (towerMember e) fun _ ↦ isZero_of_towerMember e

omit [HasDerivedCategory (Family B)] in
/-- The transition maps of a complex are universal for the objects in one degree, if and only if it
has no maps to the objects in one degree whose transition maps are zero. -/
theorem forall_bijective_memberTransition_iff :
    (∀ n (V : (B n).FullSubcategory) (i : ℤ), Function.Bijective
      fun f : (towerMember e n).mapDerivedCategory.obj K ⟶ (singleFunctor _ i).obj V ↦
        memberTransition hB e n K ≫ (classInclusion hB n).mapDerivedCategory.map f) ↔
      ∀ (N : A) (i : ℤ), (∀ n, (towerTransition hB e n).app N = 0) →
        ∀ f : K ⟶ (singleFunctor A i).obj N, f = 0 := by
  let _ : HasDerivedCategory (Family B) := .standard _
  have hF {W : DerivedCategory (Family B)} {i : ℤ} : W.IsGE i ∧ W.IsLE i ↔
      ∀ n, ((familyMember B n).mapDerivedCategory.obj W).IsGE i ∧
        ((familyMember B n).mapDerivedCategory.obj W).IsLE i := by
    rw [isGE_iff_forall (familyMember B) fun _ ↦ isZero_of_familyMember,
      isLE_iff_forall (familyMember B) fun _ ↦ isZero_of_familyMember, forall_and]
  have hG {N : DerivedCategory A} {i : ℤ} : ((towerFamily e).mapDerivedCategory.obj N).IsGE i ∧
      ((towerFamily e).mapDerivedCategory.obj N).IsLE i ↔ N.IsGE i ∧ N.IsLE i := by
    rw [hF, isGE_iff_towerMember e, isLE_iff_towerMember e, ← forall_and]
    refine forall_congr' fun n ↦ ?_
    let a : (towerMember e n).mapDerivedCategory.obj N ≅
        (familyMember B n).mapDerivedCategory.obj _ := (memberIso e n).app N
    exact ⟨fun ⟨_, _⟩ ↦ ⟨TStructure.t.isGE_of_iso a.symm i, TStructure.t.isLE_of_iso a.symm i⟩,
      fun ⟨_, _⟩ ↦ ⟨TStructure.t.isGE_of_iso a i, TStructure.t.isLE_of_iso a i⟩⟩
  have h := forall_bijective_comp_map_iff (K := K) (derivedTransition (familyTransition hB e))
    (towerAdjunction hB e).mapDerived (oneDegree _) (isIso_lift_derivedDifference hB e)
  refine ⟨fun H N i hN ↦ h.1 (fun W ⟨j, hj⟩ ↦ ?_) _ ⟨i, hG.2 ⟨inferInstance, inferInstance⟩⟩
    ((derivedTransition_eq_zero_iff hB e).2 fun n ↦
      (derivedTransition_app_singleFunctor_eq_zero_iff _).2 (hN n)), fun H n V i ↦ ?_⟩
  · have hW (n : ℕ) : ∃ V, Nonempty ((familyMember B n).mapDerivedCategory.obj W ≅
        (singleFunctor _ j).obj V) := by
      obtain ⟨_, _⟩ := hF.1 hj n
      exact exists_iso_singleFunctor_obj_of_isGE_of_isLE _ j
    choose V i using hW
    exact (bijective_derivedTransition_iff hB e fun n ↦ (i n).some).2 fun n ↦ H n _ j
  · obtain ⟨W, a⟩ := exists_familyMember_iso
      (Function.update (fun _ ↦ 0) n ((singleFunctor _ i).obj V))
    have := (bijective_derivedTransition_iff hB e fun m ↦ (a m).some).1 (h.2 (fun N ⟨j, hj⟩ hN ↦
      ?_) W ⟨i, hF.2 fun m ↦ ?_⟩) n
    · rwa [Function.update_self] at this
    · obtain ⟨_, _⟩ := hG.1 hj
      obtain ⟨N, ⟨b⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE N j
      intro f
      rw [← cancel_mono b.hom, zero_comp]
      refine H N j (fun n ↦ (derivedTransition_app_singleFunctor_eq_zero_iff (i := j) _).1 ?_) _
      refine (cancel_epi ((towerMember e (n + 1)).mapDerivedCategory.map b.hom)).1 ?_
      refine ((derivedTransition (towerTransition hB e n)).naturality b.hom).trans ?_
      refine (congrArg (· ≫ _) ((derivedTransition_eq_zero_iff hB e).1 hN n)).trans ?_
      rw [zero_comp, comp_zero]
    · have : (Function.update (fun m ↦ (0 : DerivedCategory (B m).FullSubcategory)) n
          ((singleFunctor _ i).obj V) m).IsGE i ∧ (Function.update
            (fun m ↦ (0 : DerivedCategory (B m).FullSubcategory)) n
              ((singleFunctor _ i).obj V) m).IsLE i := by
        obtain rfl | hm := eq_or_ne m n
        · rw [Function.update_self]
          exact ⟨inferInstance, inferInstance⟩
        · rw [Function.update_of_ne hm]
          exact ⟨TStructure.t.isGE_of_isZero (isZero_zero _) i,
            TStructure.t.isLE_of_isZero (isZero_zero _) i⟩
      obtain ⟨_, _⟩ := this
      exact ⟨TStructure.t.isGE_of_iso (a m).some.symm i, TStructure.t.isLE_of_iso (a m).some.symm i⟩

end Members

section Kernels

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]

/-- A short exact sequence gives a distinguished triangle of objects in one degree. -/
theorem exists_distTriang_singleFunctor {S : ShortComplex A} (hS : S.ShortExact) (i : ℤ) :
    ∃ δ, Triangle.mk ((singleFunctor A i).map S.f) ((singleFunctor A i).map S.g) δ ∈
      distTriang (DerivedCategory A) :=
  ⟨_, triangleOfSES_distinguished (hS.map_of_exact (HomologicalComplex.single A (.up ℤ) i))⟩

/-- An object without maps to the kernel and to the cokernel of a map. -/
theorem eq_zero_of_comp_singleFunctor_map {K : DerivedCategory A} {W W' : A} {τ : W ⟶ W'}
    (h₁ : ∀ (i : ℤ) (f : K ⟶ (singleFunctor A i).obj (kernel τ)), f = 0)
    (h₂ : ∀ (i : ℤ) (f : K ⟶ (singleFunctor A i).obj (cokernel τ)), f = 0) {i : ℤ}
    {f : K ⟶ (singleFunctor A i).obj W} (hf : f ≫ (singleFunctor A i).map τ = 0) : f = 0 := by
  let S₁ : ShortComplex A := .mk (kernel.ι τ) (Abelian.factorThruImage τ) (by
    rw [← cancel_mono (Abelian.image.ι τ), Category.assoc, Abelian.image.fac, kernel.condition,
      zero_comp])
  have hS₁ : S₁.ShortExact :=
    { exact := by
        let φ : S₁ ⟶ .mk (kernel.ι τ) τ (kernel.condition τ) :=
          ⟨𝟙 _, 𝟙 _, Abelian.image.ι τ, by simp [S₁], by simp [S₁]⟩
        have : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 _))
        have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
        have : Mono φ.τ₃ := inferInstanceAs (Mono (Abelian.image.ι τ))
        exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 (ShortComplex.exact_kernel τ)
      mono_f := inferInstanceAs (Mono (kernel.ι τ))
      epi_g := inferInstanceAs (Epi (Abelian.factorThruImage τ)) }
  let S₂ : ShortComplex A := .mk (Abelian.image.ι τ) (cokernel.π τ) (kernel.condition _)
  have hS₂ : S₂.ShortExact :=
    { exact := ShortComplex.exact_kernel (cokernel.π τ)
      mono_f := inferInstanceAs (Mono (Abelian.image.ι τ))
      epi_g := inferInstanceAs (Epi (cokernel.π τ)) }
  obtain ⟨δ₁, hT₁⟩ := exists_distTriang_singleFunctor hS₁ i
  obtain ⟨δ₂, hT₂⟩ := exists_distTriang_singleFunctor hS₂ i
  have hf' : f ≫ (singleFunctor A i).map (Abelian.factorThruImage τ) = 0 := by
    have h₀ : (singleFunctor A i).map (Abelian.factorThruImage τ) ≫
        (singleFunctor A i).map (Abelian.image.ι τ) = (singleFunctor A i).map τ := by
      rw [← Functor.map_comp, Abelian.image.fac]
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT₂)
      (f ≫ (singleFunctor A i).map (Abelian.factorThruImage τ))
        ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·) h₀).trans hf))
    let e := ((singleFunctors A).shiftIso (-1) (i + 1) i (by lia)).app (cokernel τ)
    have : g = 0 := (cancel_mono e.hom).1 ((h₂ (i + 1) _).trans zero_comp.symm)
    exact hg.trans ((congrArg (· ≫ _) this).trans zero_comp)
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ hT₁ f hf'
  exact hg.trans ((congrArg (· ≫ _) (h₁ i g)).trans zero_comp)

end Kernels

end Supplements.Towers
