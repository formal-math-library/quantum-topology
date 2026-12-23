import Canon.Lemmas.LanglandsSatake.Fibre.ClassAction
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.BottomClasses

/-!
# The bottom classes one level up

For a closed immersion `g` of constant codimension the Gysin map of a class is, on the classes out
of the structure modules, the class followed by the direct image.  So the bottom classes of
cohomology at a level are those at the level before moved by the fundamental class and the
transition.

## Main results

* `LanglandsSatake.classesEquiv_totalGysinMap`: the Gysin map on classes.
* `LanglandsSatake.bottomClasses_succ`: the bottom classes one level up.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation

open scoped DirectSum

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Shift

variable {k : Type*} [CommSemiring k] {A B : ℕ → Type*} [∀ p, AddCommMonoid (A p)]
  [∀ p, Module k (A p)] [∀ p, AddCommMonoid (B p)] [∀ p, Module k (B p)] {c : ℕ}

/-- The map of direct sums which raises the degree by `c`. -/
def shiftSum (f : ∀ p, A p →ₗ[k] B (c + p)) : (⨁ p, A p) →ₗ[k] ⨁ q, B q :=
  DirectSum.toModule k ℕ _ fun p => DirectSum.lof k ℕ B (c + p) ∘ₗ f p

theorem shiftSum_lof (f : ∀ p, A p →ₗ[k] B (c + p)) (p : ℕ) (w : A p) :
    shiftSum f (DirectSum.lof k ℕ A p w) = DirectSum.lof k ℕ B (c + p) (f p w) := by
  simp [shiftSum]

theorem shiftSum_apply_add (f : ∀ p, A p →ₗ[k] B (c + p)) (a : ⨁ p, A p) (l : ℕ) :
    shiftSum f a (c + l) = f l (a l) := by
  suffices h : DirectSum.component k ℕ B (c + l) ∘ₗ shiftSum f =
      f l ∘ₗ DirectSum.component k ℕ A l from LinearMap.congr_fun h a
  refine DirectSum.linearMap_ext k fun p => LinearMap.ext fun w => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, shiftSum_lof]
  by_cases hp : p = l
  · subst hp
    rw [DirectSum.component.lof_self, DirectSum.component.lof_self]
  · rw [DirectSum.component.of, dif_neg (by omega), DirectSum.component.of, dif_neg hp, map_zero]

theorem shiftSum_apply_of_lt (f : ∀ p, A p →ₗ[k] B (c + p)) (a : ⨁ p, A p) {m : ℕ} (hm : m < c) :
    shiftSum f a m = 0 := by
  suffices h : DirectSum.component k ℕ B m ∘ₗ shiftSum f = 0 from LinearMap.congr_fun h a
  refine DirectSum.linearMap_ext k fun p => LinearMap.ext fun w => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, shiftSum_lof, LinearMap.zero_apply]
  rw [DirectSum.component.of, dif_neg (by omega)]

/-- A map through one component from an index on, and zero below it, kills the families that
vanish in that component. -/
theorem apply_eq_zero_of_eq_dite {R : Type*} [Semiring R] {A : ℕ → Type*} [∀ n, AddCommMonoid (A n)]
    [∀ n, Module R (A n)] {B : Type*} [AddCommMonoid B] [Module R B] {c q : ℕ}
    {L : c ≤ q → A (q - c) →ₗ[R] B} {G : (∀ n, A n) →ₗ[R] B}
    (hG : G = if h : c ≤ q then L h ∘ₗ LinearMap.proj (q - c) else 0) {w : ∀ n, A n}
    (hw : ∀ n, n + c = q → w n = 0) : G w = 0 := by
  subst hG
  split_ifs with h
  · rw [LinearMap.comp_apply, LinearMap.proj_apply, hw _ (by omega), map_zero]
  · rfl

end Shift

section Square

universe w₁ w₂

variable {C : Type*} [Category C] [Abelian C] [HasExt.{w₁} C] {D : Type*} [Category D] [Abelian D]
  [HasExt.{w₂} D] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- A class before a map carries classes after that map along. -/
theorem comp_mapExactFunctor_mk₀_comp {O On M : C} {O' On' : D} (r : O ⟶ On) (r' : O' ⟶ On')
    {c p : ℕ} (γ : Ext O' (F.obj O) c) (γn : Ext On' (F.obj On) c)
    (h : γ.comp (Ext.mk₀ (F.map r)) (add_zero c) = (Ext.mk₀ r').comp γn (zero_add c))
    (y : Ext On M p) :
    γ.comp (((Ext.mk₀ r).comp y (zero_add p)).mapExactFunctor F) rfl =
      (Ext.mk₀ r').comp (γn.comp (y.mapExactFunctor F) rfl) (zero_add (c + p)) := by
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, ← Ext.comp_assoc_of_second_deg_zero γ, h]
  exact Ext.comp_assoc _ _ _ (zero_add c) rfl (by omega)

end Square

section Gysin

universe w v₁ v₂ u₁ u₂

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C]
  [HasExt.{w} C] {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear k D] [HasExt.{w} D]
  {F : C ⥤ D} {P : ℕ → C} {P' : ℕ → D} {T : C ⥤ ModuleCat.{w} k} (hT : T = partsTotal P)
  {T' : D ⥤ ModuleCat.{w} k} (hT' : T' = partsTotal P')
  {ν : ∀ e : ℤ, (moduleProduct fun n => IntExt.functor k (P n) ((n : ℤ) + e)) ⟶
    F ⋙ moduleProduct fun n => IntExt.functor k (P' n) ((n : ℤ) + e)}
  {η : T ⟶ F ⋙ T'} (hη : HEq η (Functor.integerSumMap ν)) {M : C}

include hη in
/-- A natural map given in each degree on an element of one degree and one part. -/
theorem app_partAt {n q : ℕ} {e : ℤ} (x : IntExt (P n) M ((n : ℤ) + e))
    (h : ∀ p, p ≠ q → ((ν e).app M).hom (Pi.single n x) p = 0) :
    (η.app M).hom (partAt hT M n e x) =
      partAt hT' (F.obj M) q e (((ν e).app M).hom (Pi.single n x) q) := by
  subst hT hT'
  obtain rfl := eq_of_heq hη
  refine (DirectSum.lmap_lof (fun e => ((ν e).app M).hom) e _).trans
    (congrArg (DirectSum.lof k ℤ (fun e => ∀ n : ℕ, IntExt (P' n) (F.obj M) ((n : ℤ) + e)) e) ?_)
  funext p
  by_cases hp : p = q
  · subst hp
    exact (Pi.single_eq_same (M := fun n : ℕ => IntExt (P' n) (F.obj M) ((n : ℤ) + e)) p _).symm
  · exact (h p hp).trans (Pi.single_eq_of_ne
      (M := fun n : ℕ => IntExt (P' n) (F.obj M) ((n : ℤ) + e)) hp _).symm

variable [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {O : C} {i : ∀ n, P n ⟶ O} {r : ∀ n, O ⟶ P n} {S : Finset ℕ} (hS : ∀ n, n ∉ S → IsZero (P n))
  (hir : ∀ n, i n ≫ r n = 𝟙 _) (hne : ∀ m n, m ≠ n → i m ≫ r n = 0)
  (hsum : ∑ n ∈ S, r n ≫ i n = 𝟙 O) {O' : D} {i' : ∀ n, P' n ⟶ O'} {r' : ∀ n, O' ⟶ P' n}
  {S' : Finset ℕ} (hS' : ∀ n, n ∉ S' → IsZero (P' n)) (hir' : ∀ n, i' n ≫ r' n = 𝟙 _)
  (hne' : ∀ m n, m ≠ n → i' m ≫ r' n = 0) (hsum' : ∑ n ∈ S', r' n ≫ i' n = 𝟙 O')
  {E : T.obj M ≃ₗ[k] ⨁ p, Ext O M p} (hE : E = partsEquiv hT M hS hir hne hsum) {N : D}
  {E' : T'.obj N ≃ₗ[k] ⨁ p, Ext O' N p} (hE' : E' = partsEquiv hT' N hS' hir' hne' hsum')
  {c : ℕ} (γ : Ext O' (F.obj O) c) (g : ∀ n, Ext (P' (n + c)) (F.obj (P n)) c)
  (hg : ∀ n, γ.comp (Ext.mk₀ (F.map (r n))) (add_zero c) =
    (Ext.mk₀ (r' (n + c))).comp (g n) (zero_add c))
  (hν₀ : ∀ (e : ℤ) (w : ∀ n : ℕ, IntExt (P n) M ((n : ℤ) + e)) (q : ℕ),
    (∀ n, n + c = q → w n = 0) → ((ν e).app M).hom w q = 0)
  (hν : ∀ (e : ℤ) (w : ∀ n : ℕ, IntExt (P n) M ((n : ℤ) + e)) (n : ℕ)
    (m : { m : ℕ // (m : ℤ) = ((n + c : ℕ) : ℤ) + e }) (l : { l : ℕ // (l : ℤ) = (n : ℤ) + e })
    (h : c + l.1 = m.1),
    ((ν e).app M).hom w (n + c) m = (g n).comp ((w n l).mapExactFunctor F) h)

include hη hE hE' hg hν₀ hν in
/-- **The natural map of a class** is, on the classes out of the sums, the class followed by the
functor. -/
theorem comparison_levelStep (f : F.obj M ⟶ N) (z : T.obj M) (m : ℕ) :
    E' (levelStep η f z) m =
      gradedPost (gradedComp (gradedSingle γ) (LanglandsSatake.gradedMap F fun l => E z
          l)) f m := by
  let G : ∀ p, Ext O M p →ₗ[k] Ext O' N (c + p) := fun p =>
    (Ext.mk₀ f).postcompOfLinear k O' (add_zero (c + p)) ∘ₗ
      γ.precompOfLinear k (F.obj M) rfl ∘ₗ F.mapExtLinearMap k O M p
  have key : E'.toLinearMap ∘ₗ levelStep η f =
      shiftSum (B := fun q => Ext O' N q) G ∘ₗ E.toLinearMap := by
    refine linearMap_ext_partAt hT M hS fun n e p hp x => ?_
    let y := ((ν e).app M).hom (Pi.single n x) (n + c)
    have hy : y ⟨c + p, by push_cast; omega⟩ = (g n).comp ((x ⟨p, hp⟩).mapExactFunctor F) rfl :=
      (hν e _ n _ ⟨p, hp⟩ rfl).trans (congrArg (fun z => (g n).comp (Ext.mapExactFunctor F z) rfl)
        (congrFun (Pi.single_eq_same (M := fun n : ℕ => IntExt (P n) M ((n : ℤ) + e)) n x) ⟨p, hp⟩))
    have h₁ : levelStep η f (partAt hT M n e x) =
        (T'.map f).hom (partAt hT' (F.obj M) (n + c) e y) :=
      congrArg (T'.map f).hom (app_partAt hT hT' hη x fun q hq => hν₀ e _ q fun n' hn' =>
        Pi.single_eq_of_ne (by omega) _)
    have h₂ : E' ((T'.map f).hom (partAt hT' (F.obj M) (n + c) e y)) =
        DirectSum.lof k ℕ (fun q => Ext O' N q) (c + p) (((Ext.mk₀ (r' (n + c))).comp
          (y ⟨c + p, by push_cast; omega⟩) (zero_add (c + p))).comp (Ext.mk₀ f)
            (add_zero (c + p))) := by
      rw [comparison_map hT' hS' hir' hne' hsum' (M := F.obj M) rfl hE' f,
        comparison_part hT' rfl hS' hir' hne' hsum' (M := F.obj M) rfl (n := n + c) (p := c + p)
          (e := e) (by push_cast; omega) y, DirectSum.lmap_lof]
      rfl
    have h₃ : shiftSum (B := fun q => Ext O' N q) G (E (partAt hT M n e x)) =
        DirectSum.lof k ℕ (fun q => Ext O' N q) (c + p) ((γ.comp (((Ext.mk₀ (r n)).comp (x ⟨p, hp⟩)
          (zero_add p)).mapExactFunctor F) rfl).comp (Ext.mk₀ f) (add_zero (c + p))) := by
      rw [comparison_part hT rfl hS hir hne hsum hE hp x, shiftSum_lof]
      rfl
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, h₁,
      h₂, h₃, hy, comp_mapExactFunctor_mk₀_comp F (r n) (r' (n + c)) γ (g n) (hg n) (x ⟨p, hp⟩)]
  refine (congrArg (DirectSum.component k ℕ (fun q => Ext O' N q) m)
    (LinearMap.congr_fun key z)).trans ?_
  by_cases hm : m < c
  · refine (shiftSum_apply_of_lt G (E z) hm).trans ?_
    rw [gradedPost, gradedSingle_gradedComp_eq_zero _ _ hm, Ext.zero_comp]
  · obtain ⟨l, rfl⟩ : ∃ l, m = c + l := ⟨m - c, by omega⟩
    refine (shiftSum_apply_add G (E z) l).trans ?_
    rw [gradedPost, gradedSingle_gradedComp]
    rfl

end Gysin

attribute [local instance] sectionsAlgebra SheafOfModules.hasExt

section Immersion

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [QuasiCompact X.hom] [QuasiCompact Y.hom] (g : X ⟶ Y)
  [IsClosedImmersion g.left] [PreservesFiniteLimits (pushforwardDModule g)]
  [PreservesFiniteColimits (pushforwardDModule g)] {c : ℕ}
  (hc : ∀ n, dimensionLocus X n ≤ g.left ⁻¹ᵁ dimensionLocus Y (n + c))

include hc in
omit [QuasiCompact X.hom] [PreservesFiniteLimits (pushforwardDModule g)]
  [PreservesFiniteColimits (pushforwardDModule g)] in
/-- A class followed by the retraction to a part of the source is its component there. -/
theorem comp_retraction_eq_gysinClassPart
    (γ : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) c) (n : ℕ) :
    γ.comp (Ext.mk₀ ((pushforwardDModule g).map (structureModuleRetraction X n))) (add_zero c) =
      (Ext.mk₀ (structureModuleRetraction Y (n + c))).comp (gysinClassPart γ (n + c) n)
        (zero_add c) := by
  classical
  let z := γ.comp (Ext.mk₀ ((pushforwardDModule g).map (structureModuleRetraction X n)))
    (add_zero c)
  obtain ⟨t, ht⟩ := exists_dimensionLocus_le Y
  refine (sum_mk₀_comp_eq t (dimensionProjection Y) (sum_dimensionProjection Y ht) z).symm.trans ?_
  rw [Finset.sum_eq_single (n + c)]
  · rw [← structureModuleRetraction_sectionsSupportedInι, ← Ext.mk₀_comp_mk₀_assoc]
    rfl
  · intro p _ hp
    rw [← structureModuleRetraction_sectionsSupportedInι, ← Ext.mk₀_comp_mk₀_assoc]
    exact (congrArg (fun w => Ext.comp _ w _) (gysinClassPart_eq_zero g hc γ hp)).trans
      (Ext.comp_zero ..)
  · intro h
    rw [← structureModuleRetraction_sectionsSupportedInι,
      (isZero_sectionsSupportedIn (structureModule Y) (ht _ h)).eq_of_tgt
        (structureModuleRetraction Y (n + c)) 0]
    simp

include hc in
/-- **The Gysin map on classes** is the class followed by the direct image. -/
theorem classesEquiv_levelStep
    (γ : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) c)
    {η : totalPointPushforward X ⟶ pushforwardDModule g ⋙ totalPointPushforward Y}
    (hη : η = totalGysinMap γ) {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y)} (f : (pushforwardDModule g).obj M ⟶ N)
    (z : (totalPointPushforward X).obj M) (m : ℕ) :
    classesEquiv Y N (levelStep η f z) m = gradedPost (gradedComp (gradedSingle γ)
      (LanglandsSatake.gradedMap (pushforwardDModule g) fun l => classesEquiv X M z l)) f m :=
  comparison_levelStep (C := SheafOfModules.{u} (differentialOperatorSheaf X))
    (D := SheafOfModules.{u} (differentialOperatorSheaf Y)) (F := pushforwardDModule g)
    (totalPointPushforward_eq X) (totalPointPushforward_eq Y) (ν := gysinMap γ) (heq_of_eq hη)
    (isZero_structureModuleOfDim X) sectionsSupportedInι_retraction_self
    (fun _ _ h => sectionsSupportedInι_retraction_of_ne h) (sum_retraction_comp X)
    (isZero_structureModuleOfDim Y) sectionsSupportedInι_retraction_self
    (fun _ _ h => sectionsSupportedInι_retraction_of_ne h) (sum_retraction_comp Y)
    (E := classesEquiv X M) rfl (E' := classesEquiv Y N) rfl γ (fun n => gysinClassPart γ (n + c) n)
    (comp_retraction_eq_gysinClassPart g hc γ)
    (fun e _ q hw => apply_eq_zero_of_eq_dite (G := gysinPart γ e q M) rfl hw)
    (fun _ w n m l h => gysinMap_apply_part g γ w n m l h) f z m

include hc in
omit [QuasiCompact X.hom] in
/-- The parts of a fundamental class lie in the codimension. -/
theorem dimensionLocus_le_preimage_of_isFundamentalClass {c' : ℕ}
    {γ : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) c'}
    (hγ : IsFundamentalClass γ) (n : ℕ) :
    dimensionLocus X n ≤ g.left ⁻¹ᵁ dimensionLocus Y (n + c') := by
  by_cases hn : dimensionLocus X n = ⊥
  · simp [hn]
  · exact degree_eq_of_isFundamentalClass g hc hγ hn ▸ hc n

end Immersion

section Levels

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient smooth_graphAmbient

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H)
  (θ : ∀ b, (supportedModules ρ b).ι ⋙ modulePullback (graphLattice ρ 0 b) ≅
    (supportedModules ρ b).ι ⋙ graphLift ρ 0 b)
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))

/-- **The bottom classes one level up**: those of the level moved by the fundamental class and the
transition. -/
theorem bottomClasses_succ {c : ℕ}
    {Z : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 (c + 1)))}
    (κ : Z ⟶ (modulePullback (graphLattice ρ 0 (c + 1))).obj
      (structureModule (ρ.latticeAmbient (c + 1) k)))
    [PreservesFiniteLimits (modulePullback (graphLattice ρ 0 (c + 1)))]
    [PreservesFiniteColimits (modulePullback (graphLattice ρ 0 (c + 1)))]
    (A : ρ.SatakeCategory P) (hA : StableSystem.start A.obj ≤ c)
    (hM : supportedModules ρ (c + 1) (StableSystem.obj A.obj (c + 1)))
    (y : (totalPointPushforward (ρ.latticeAmbient c k)).obj (StableSystem.obj A.obj c)) :
    bottomClasses ρ θ κ γ hγ A (cohomologyLevel γ A hA y) =
      gradedPre κ (gradedPost (LanglandsSatake.gradedMap (modulePullback (graphLattice ρ 0 (c + 1)))
        (gradedPost (gradedComp (gradedSingle (γ c))
          (LanglandsSatake.gradedMap (pushforwardDModule (ρ.ambientInclusion c k))
            fun l => classesEquiv (ρ.latticeAmbient c k) (StableSystem.obj A.obj c) y l))
          (StableSystem.iso A.obj c hA).hom)) ((θ (c + 1)).hom.app ⟨_, hM⟩)) := by
  have := ρ.isClosedImmersion_ambientInclusion c k
  exact (congrArg (bottomClasses ρ θ κ γ hγ A)
    (cohomologyLevel_levelStep γ A hA (hA.trans (Nat.le_add_right c 1)) y).symm).trans
      ((bottomClasses_cohomologyLevel ρ θ κ γ hγ A (hA.trans (Nat.le_add_right c 1)) hM _).trans
        (windowClasses_eq ρ θ κ _ hM (classesEquiv_levelStep (ρ.ambientInclusion c k)
          (dimensionLocus_le_preimage_of_isFundamentalClass (ρ.ambientInclusion c k)
            (ρ.dimensionLocus_le_preimage_ambientInclusion c) (hγ c)) (γ c)
          (ρ.levelTransition_eq γ (hγ c)) (StableSystem.iso A.obj c hA).hom y)))

end Levels

end SatakePackage.LanglandsSatake

end
