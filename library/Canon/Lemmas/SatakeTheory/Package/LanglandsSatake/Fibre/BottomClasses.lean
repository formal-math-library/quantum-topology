import Canon.LanglandsSatake.CodimensionClasses
import Canon.LanglandsSatake.PullbackComparison
import Canon.Lemmas.LanglandsSatake.Convolution.LatticeLevelZero
import Canon.Lemmas.LanglandsSatake.Convolution.LiftLinear
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.DimensionRegrading
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Semisimple.LevelCohomology
import Mathlib.RingTheory.LocalRing.Defs

/-!
# The classes of cohomology on the bottom windows

The cohomology of an object of the Satake category is, at every level `b` from its start on, the
sum of the classes out of the structure module of the ambient variety, and the lattice of a graph
identifies this variety with the graphs from level `0` to level `b` and the inverse image of the
member with its lift.  This gives for every such `b` a linear map from cohomology to the families
of classes of the lift, natural in maps from some level on.

## Main definitions

* `LanglandsSatake.windowClasses`: the classes of a module on a bottom window.
* `LanglandsSatake.bottomClasses`: those of an object of the Satake category.

## Main results

* `LanglandsSatake.bottomClasses_cohomologyLevel`: their value on classes from a level.
* `LanglandsSatake.exists_bottomClasses_natural`: naturality.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation

open scoped DirectSum

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Pull

universe w₁ w₂

variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [Linear k C] [Linear k D] [HasExt.{w₁} C] [HasExt.{w₂} D] {L G : C ⥤ D} [L.Additive] [L.Linear k]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L] {P : ObjectProperty C}
  (θ : P.ι ⋙ L ≅ P.ι ⋙ G) {S M N : C} {Z : D} (κ : Z ⟶ L.obj S)

/-- Classes moved by an exact functor, between a map and an isomorphism on a full subcategory. -/
@[simp]
def movedClasses (hM : P M) {V : ModuleCat k} (e : V →ₗ[k] ⨁ n, Ext S M n) :
    V →ₗ[k] ∀ n, Ext Z (G.obj M) n :=
  LinearMap.pi fun n =>
    ((Ext.mk₀ κ).precompOfLinear k _ (zero_add n)) ∘ₗ
      ((Ext.mk₀ (θ.hom.app ⟨M, hM⟩)).postcompOfLinear k _ (add_zero n)) ∘ₗ
        L.mapExtLinearMap k _ _ n ∘ₗ DirectSum.component k ℕ (fun p => Ext S M p) n ∘ₗ e

/-- The moved classes, spelled out. -/
theorem apply_eq_gradedPre_of_eq_movedClasses (hM : P M) {V : ModuleCat k}
    {e : V →ₗ[k] ⨁ n, Ext S M n} {x : V} {c : ∀ n, Ext S M n} (hc : ∀ n, e x n = c n)
    {l : V →ₗ[k] ∀ n, Ext Z (G.obj M) n} (hl : l = movedClasses θ κ hM e) :
    l x = gradedPre κ (gradedPost (LanglandsSatake.gradedMap L c) (θ.hom.app ⟨M, hM⟩)) := by
  obtain rfl := funext hc
  subst hl
  rfl

/-- The moved classes are natural. -/
theorem apply_eq_gradedPost_of_eq_movedClasses (hM : P M) (hN : P N) (f : M ⟶ N) {V W : ModuleCat k}
    {e : V →ₗ[k] ⨁ n, Ext S M n} {e' : W →ₗ[k] ⨁ n, Ext S N n} {x : V} {y : W}
    (hy : e' y = DirectSum.lmap (fun p => (Ext.mk₀ f).postcompOfLinear k _ (add_zero p)) (e x))
    {l : V →ₗ[k] ∀ n, Ext Z (G.obj M) n} (hl : l = movedClasses θ κ hM e)
    {l' : W →ₗ[k] ∀ n, Ext Z (G.obj N) n} (hl' : l' = movedClasses θ κ hN e') :
    l' y = gradedPost (l x) (G.map f) := by
  subst hl hl'
  have hθ : L.map f ≫ θ.hom.app ⟨N, hN⟩ = θ.hom.app ⟨M, hM⟩ ≫ G.map f :=
    θ.hom.naturality (X := ⟨M, hM⟩) (Y := ⟨N, hN⟩) (ObjectProperty.homMk f)
  funext n
  have h : e' y n = (e x n).comp (Ext.mk₀ f) (add_zero n) :=
    (DFunLike.congr_fun hy n).trans (DirectSum.lmap_apply _ _ _)
  change (Ext.mk₀ κ).comp (((e' y n).mapExactFunctor L).comp (Ext.mk₀ (θ.hom.app ⟨N, hN⟩))
      (add_zero n)) (zero_add n) =
    ((Ext.mk₀ κ).comp (((e x n).mapExactFunctor L).comp (Ext.mk₀ (θ.hom.app ⟨M, hM⟩)) (add_zero n))
      (zero_add n)).comp (Ext.mk₀ (G.map f)) (add_zero n)
  simp only [h, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, hθ]

section Inverse

variable {R U V W : Type*} [Semiring R] [AddCommMonoid U] [AddCommMonoid V] [AddCommMonoid W]
  [Module R U] [Module R V] [Module R W] {p : Prop} {_ : Decidable p} {f : p → V →ₗ[R] U}
  {g : p → V →ₗ[R] W} {hg : ∀ h, Function.Bijective (g h)} {l : W →ₗ[R] U}
  (hl : l = if h : p then f h ∘ₗ (LinearEquiv.ofBijective (g h) (hg h)).symm.toLinearMap else 0)

include hl

/-- A map along the inverse of a bijective map, under a condition. -/
theorem apply_apply_of_eq_dite (h : p) (x : V) : l (g h x) = f h x := by
  rw [hl, dif_pos h]
  exact congrArg (f h) (LinearEquiv.ofBijective_symm_apply_apply _ _)

theorem eq_zero_of_eq_dite (h : ¬p) : l = 0 :=
  hl.trans (dif_neg h)

end Inverse

end Pull

attribute [local instance] SheafOfModules.hasExt smooth_latticeAmbient isProper_latticeAmbient
  smooth_graphAmbient

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H)

/-- The modules on a level that vanish off the closure of the points of the loops of that level. -/
def supportedModules (b : ℕ) :
    ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))) :=
  fun M => IsZeroOn M ⟨(closure (ρ.loopClosedPoint b '' {g | ρ.IsBounded b g}))ᶜ,
    isClosed_closure.isOpen_compl⟩

/-- A Satake module is supported in the loops of its level. -/
theorem supportedModules_of_isSatakeModule {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] {P : HopfAlgebra.BorelTorus k H X} {b : ℕ}
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    (hM : ρ.IsSatakeModule P b M) : supportedModules ρ b M := by
  obtain ⟨S, hS⟩ := hM.2.1
  refine hS _ (disjoint_compl_left.mono_right (Set.iUnion₂_subset fun l _ => ?_))
  exact closure_mono (Set.image_mono fun _ hg => hg.1)

variable (θ : ∀ b, (supportedModules ρ b).ι ⋙ modulePullback (graphLattice ρ 0 b) ≅
    (supportedModules ρ b).ι ⋙ graphLift ρ 0 b) {b : ℕ}
  {Z : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 b))}
  (κ : Z ⟶ (modulePullback (graphLattice ρ 0 b)).obj (structureModule (ρ.latticeAmbient b k)))

omit [IsAlgClosed k] in
/-- Inverse image along the lattice of a graph of level zero is exact and linear. -/
theorem exact_modulePullback_graphLattice_zero (b : ℕ) :
    PreservesFiniteLimits (modulePullback (graphLattice ρ 0 b)) ∧
      PreservesFiniteColimits (modulePullback (graphLattice ρ 0 b)) ∧
        (modulePullback (graphLattice ρ 0 b)).Linear k := by
  have := isIso_graphLattice_zero ρ b
  have : IsIso (graphLattice ρ 0 b).left :=
    inferInstanceAs (IsIso ((Over.forget _).map (graphLattice ρ 0 b)))
  exact ⟨preservesFiniteLimits_transferPullback _, preservesFiniteColimits_transferPullback _,
    linear_transferPullback _⟩

/-- **The classes of a module on a bottom window**, out of `Z` by the map `κ`. -/
def windowClasses (M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))
    (hM : supportedModules ρ b M) :
    (totalPointPushforward (ρ.latticeAmbient b k)).obj M →ₗ[k]
      ∀ n, Ext Z ((graphLift ρ 0 b).obj M) n :=
  haveI := (exact_modulePullback_graphLattice_zero ρ b).1
  haveI := (exact_modulePullback_graphLattice_zero ρ b).2.1
  haveI := (exact_modulePullback_graphLattice_zero ρ b).2.2
  movedClasses (θ b) κ hM (classesEquiv (ρ.latticeAmbient b k) M).toLinearMap

omit [IsAlgClosed k] in
/-- The classes on a bottom window, spelled out. -/
theorem windowClasses_eq [PreservesFiniteLimits (modulePullback (graphLattice ρ 0 b))]
    [PreservesFiniteColimits (modulePullback (graphLattice ρ 0 b))]
    (M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))
    (hM : supportedModules ρ b M) {x : (totalPointPushforward (ρ.latticeAmbient b k)).obj M}
    {c : ∀ n, Ext (structureModule (ρ.latticeAmbient b k)) M n}
    (hc : ∀ n, classesEquiv (ρ.latticeAmbient b k) M x n = c n) :
    windowClasses ρ θ κ M hM x = gradedPre κ (gradedPost
      (LanglandsSatake.gradedMap (modulePullback (graphLattice ρ 0 b)) c) ((θ b).hom.app
          ⟨M, hM⟩)) :=
  haveI := (exact_modulePullback_graphLattice_zero ρ b).2.2
  apply_eq_gradedPre_of_eq_movedClasses (θ b) κ hM hc (l := windowClasses ρ θ κ M hM) rfl

omit [IsAlgClosed k] in
/-- The classes on a bottom window are natural. -/
theorem windowClasses_map
    {M N : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    (hM : supportedModules ρ b M) (hN : supportedModules ρ b N) (f : M ⟶ N)
    (x : (totalPointPushforward (ρ.latticeAmbient b k)).obj M) :
    windowClasses ρ θ κ N hN (((totalPointPushforward (ρ.latticeAmbient b k)).map f).hom x) =
      gradedPost (windowClasses ρ θ κ M hM x) ((graphLift ρ 0 b).map f) := by
  have := (exact_modulePullback_graphLattice_zero ρ b).1
  have := (exact_modulePullback_graphLattice_zero ρ b).2.1
  have := (exact_modulePullback_graphLattice_zero ρ b).2.2
  exact apply_eq_gradedPost_of_eq_movedClasses (θ b) κ hM hN f
    (classesEquiv_map (ρ.latticeAmbient b k) f x)
    (l := windowClasses ρ θ κ M hM) rfl (l' := windowClasses ρ θ κ N hN) rfl

variable {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))

open Classical in
/-- **The classes of cohomology on the bottom windows**: zero below the start. -/
def bottomClasses (A : ρ.SatakeCategory P) :
    (ρ.cohomology P γ).obj A →ₗ[k]
      ∀ n, Ext Z ((graphLift ρ 0 b).obj (StableSystem.obj A.obj b)) n :=
  if h : StableSystem.start A.obj ≤ b ∧ supportedModules ρ b (StableSystem.obj A.obj b) then
    windowClasses ρ θ κ _ h.2 ∘ₗ
      (LinearEquiv.ofBijective (cohomologyLevel γ A h.1)
        (bijective_cohomologyLevel P ρ γ hγ A h.1)).symm.toLinearMap
  else 0

/-- The bottom classes of a class from the level. -/
theorem bottomClasses_cohomologyLevel (A : ρ.SatakeCategory P)
    (hA : StableSystem.start A.obj ≤ b) (hM : supportedModules ρ b (StableSystem.obj A.obj b))
    (x : (totalPointPushforward (ρ.latticeAmbient b k)).obj (StableSystem.obj A.obj b)) :
    bottomClasses ρ θ κ γ hγ A (cohomologyLevel γ A hA x) = windowClasses ρ θ κ _ hM x :=
  apply_apply_of_eq_dite (l := bottomClasses ρ θ κ γ hγ A) rfl ⟨hA, hM⟩ x

/-- Where the bottom classes are not defined they are zero. -/
theorem bottomClasses_eq_zero (A : ρ.SatakeCategory P)
    (h : ¬(StableSystem.start A.obj ≤ b ∧ supportedModules ρ b (StableSystem.obj A.obj b))) :
    bottomClasses ρ θ κ γ hγ A = 0 :=
  eq_zero_of_eq_dite (l := bottomClasses ρ θ κ γ hγ A) rfl h

/-- **The bottom classes are natural from some level on**, for any representative of a map. -/
theorem exists_bottomClasses_natural {A B : ρ.SatakeCategory P} (i : A ⟶ B)
    (f : StableSystem.compatibleFamilies k A.obj B.obj) (hf : StableSystemCat.germ f = i.hom) :
    ∃ n, ∀ b, n ≤ b → ∀ {Z : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 b))}
      (κ : Z ⟶ (modulePullback (graphLattice ρ 0 b)).obj (structureModule (ρ.latticeAmbient b k)))
      (x : (ρ.cohomology P γ).obj A),
      gradedPost (bottomClasses ρ θ κ γ hγ A x) ((graphLift ρ 0 b).map (f.1 b)) =
        bottomClasses ρ θ κ γ hγ B (((ρ.cohomology P γ).map i).hom x) := by
  obtain ⟨m, hm⟩ := f.2
  obtain ⟨a, ha⟩ := A.property
  obtain ⟨c, hc⟩ := B.property
  refine ⟨m + a + c + StableSystem.start A.obj + StableSystem.start B.obj, fun b hb Z κ x => ?_⟩
  have hA : StableSystem.start A.obj ≤ b := by omega
  have hB : StableSystem.start B.obj ≤ b := by omega
  obtain ⟨x, rfl⟩ := (bijective_cohomologyLevel P ρ γ hγ A hA).2 x
  have hMA := supportedModules_of_isSatakeModule ρ (ha b (by omega))
  have hMB := supportedModules_of_isSatakeModule ρ (hc b (by omega))
  exact (congrArg (gradedPost · ((graphLift ρ 0 b).map (f.1 b)))
    (bottomClasses_cohomologyLevel ρ θ κ γ hγ A hA hMA x)).trans
      ((windowClasses_map ρ θ κ hMA hMB (f.1 b) x).symm.trans
        ((bottomClasses_cohomologyLevel ρ θ κ γ hγ B hB hMB _).symm.trans
          (congrArg (bottomClasses ρ θ κ γ hγ B)
            (cohomology_map_cohomologyLevel P ρ γ i f hf (fun r hr => hm r (by omega))
              hA hB x).symm)))

end SatakePackage.LanglandsSatake

end
