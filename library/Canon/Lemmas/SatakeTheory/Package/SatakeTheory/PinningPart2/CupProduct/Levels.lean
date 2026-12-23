import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Level.Spreading
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Semisimple.CohomologyLevel
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.ClosedCohomology.PairedGrassmannian
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.CupProduct.Unique

/-!
# Cup products with classes on the affine Grassmannian, level by level

A holonomic module of a level that lives on the part of that level of the affine Grassmannian has
a direct image of the same kind on the next level, and cup product by a class on the affine
Grassmannian commutes with the passage from the cohomology of a level to that of the next.

## Main results

* `SatakeTheory.livesOnPart_pushforward`, `SatakeTheory.livesOnPart_obj`
* `SatakeTheory.gysinMap_cupLinear`, `SatakeTheory.levelStep_cupTotal`
-/

universe w u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsStatement LanglandsStatement.MatrixRealisation

open SatakePackage.LanglandsSatake (levelStep)

open scoped DirectSum

noncomputable section

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

open SatakePackage

section Sum

variable {k : Type u} [CommRing k] {P Q : ℤ → ModuleCat.{u} k} {a : ℤ}

/-- The map of sums given by maps which raise the index by `a`. -/
def sumRaise (f : ∀ e, P e →ₗ[k] P (e + a)) :
    (⨁ e, (P e : Type u)) →ₗ[k] ⨁ e, (P e : Type u) :=
  DirectSum.toModule k ℤ _ fun e => DirectSum.lof k ℤ (fun e => (P e : Type u)) (e + a) ∘ₗ f e

/-- On one summand it is the map of that index. -/
theorem sumRaise_lof (f : ∀ e, P e →ₗ[k] P (e + a)) (e : ℤ) (h : P e) :
    sumRaise f (DirectSum.lof k ℤ (fun e => (P e : Type u)) e h) =
      DirectSum.lof k ℤ (fun e => (P e : Type u)) (e + a) (f e h) := by
  rw [sumRaise, DirectSum.toModule_lof]
  rfl

/-- Maps which commute with the raising maps commute with their sums. -/
theorem lmap_sumRaise (f : ∀ e, P e →ₗ[k] P (e + a)) (f' : ∀ e, Q e →ₗ[k] Q (e + a))
    (g : ∀ e, P e →ₗ[k] Q e) (hg : ∀ e h, g (e + a) (f e h) = f' e (g e h))
    (y : ⨁ e, (P e : Type u)) :
    DirectSum.lmap g (sumRaise f y) = sumRaise f' (DirectSum.lmap g y) := by
  revert y
  refine LinearMap.congr_fun (f := DirectSum.lmap g ∘ₗ sumRaise f)
    (g := sumRaise f' ∘ₗ DirectSum.lmap g) (DirectSum.linearMap_ext k fun e =>
      LinearMap.ext fun h => ?_)
  simp only [LinearMap.comp_apply, sumRaise_lof, DirectSum.lmap_lof, hg]

end Sum

/-- A natural map followed by a map of objects respects maps that both respect. -/
theorem levelStep_comm {R : Type*} [Field R] {C D : Type*} [Category* C] [Category* D]
    {T : C ⥤ ModuleCat.{w} R} {K : D ⥤ ModuleCat.{w} R} {F : C ⥤ D} {t t' : T ⟶ F ⋙ K} (ht : t = t')
    {X : C} {Y : D} {i : F.obj X ⟶ Y} {a : T.obj X →ₗ[R] T.obj X}
    {b : K.obj (F.obj X) →ₗ[R] K.obj (F.obj X)} {c : K.obj Y →ₗ[R] K.obj Y}
    (hab : ∀ y, (t'.app X).hom (a y) = b ((t'.app X).hom y))
    (hbc : ∀ y, (K.map i).hom (b y) = c ((K.map i).hom y)) (y : T.obj X) :
    levelStep t i (a y) = c (levelStep t i y) := by
  subst ht
  exact (congrArg (K.map i).hom (hab y)).trans (hbc _)

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H)

/-- A module of level `n` is holonomic and zero off the part of that level of the affine
Grassmannian. -/
abbrev LivesOnPart (n : ℕ)
    (M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))) : Prop :=
  IsHolonomicDModule M ∧ ∀ V : (ρ.latticeAmbient n k).left.Opens,
    Disjoint (V : Set (ρ.latticeAmbient n k).left) (grassmannianPart ρ n) → IsZeroOn M V

omit [CharZero k] in
/-- The inclusion carries the part of a level into that of the next. -/
theorem image_grassmannianPart_subset (n : ℕ) :
    (ρ.ambientInclusion n k).left '' grassmannianPart ρ n ⊆ grassmannianPart ρ (n + 1) := by
  refine (image_closure_subset_closure_image (ρ.ambientInclusion n k).left.continuous).trans
    (closure_mono ?_)
  rintro _ ⟨_, ⟨g, ⟨hg, hs⟩, rfl⟩, rfl⟩
  exact ⟨g, ⟨hg.mono (Nat.le_succ n), hs⟩, (ρ.ambientInclusion_loopClosedPoint n hg).symm⟩

omit [CharZero k] in
/-- Schubert varieties lie in the part of their level. -/
theorem schubertVariety_subset_grassmannianPart (P : HopfAlgebra.BorelTorus k H X) (n : ℕ)
    (l : X →+ ℤ) : ρ.schubertVariety P n l ⊆ grassmannianPart ρ n :=
  closure_mono (Set.image_mono fun _ h => ⟨h.1, trivial⟩)

variable {ρ} in
/-- A Satake module lives on the part of its level. -/
theorem livesOnPart_of_isSatakeModule {P : HopfAlgebra.BorelTorus k H X} {n : ℕ}
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))}
    (hM : ρ.IsSatakeModule P n M) : LivesOnPart ρ n M := by
  obtain ⟨hhol, ⟨S, hS⟩, -⟩ := hM
  exact ⟨hhol, fun V hV => hS V (hV.mono_right
    (Set.iUnion₂_subset fun l _ => schubertVariety_subset_grassmannianPart ρ P n l))⟩

variable {ρ} {n : ℕ}
  {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))}

/-- **The direct image on the next level lives on the part of that level.** -/
theorem livesOnPart_pushforward (h : LivesOnPart ρ n M) :
    LivesOnPart ρ (n + 1) ((pushforwardDModule (ρ.ambientInclusion n k)).obj M) := by
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun Y => HasDerivedCategory.standard _
  have := ρ.isClosedImmersion_ambientInclusion n k
  let f : (⟨_, LanglandsSatake.smoothSeparated_latticeAmbient ρ n⟩ : SmoothVariety k) ⟶
      (⟨_, LanglandsSatake.smoothSeparated_latticeAmbient ρ (n + 1)⟩ : SmoothVariety k) :=
    ObjectProperty.homMk (ρ.ambientInclusion n k)
  have : IsClosedImmersion (toSchemeHom f) :=
    inferInstanceAs (IsClosedImmersion (ρ.ambientInclusion n k).left)
  refine ⟨LanglandsSatake.isHolonomicDModule_pushforward f h.1, fun V hV =>
    (isZeroOn_pushforwardDModule_iff (ρ.ambientInclusion n k) M).2
      (h.2 _ (Set.disjoint_left.2 fun y hy hyn => Set.disjoint_left.1 hV hy
        (image_grassmannianPart_subset ρ n ⟨y, hyn, rfl⟩)))⟩

/-- Living on the part passes to isomorphic modules. -/
theorem LivesOnPart.of_iso
    {N : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))} (i : M ≅ N)
    (h : LivesOnPart ρ n M) : LivesOnPart ρ n N :=
  ⟨(IsHolonomicDModule (X := ρ.latticeAmbient n k)).prop_of_iso i h.1,
    fun V hV => (h.2 V hV).of_iso i⟩

/-- So the members of a stable system from a level where one lives on the part all do. -/
theorem livesOnPart_obj
    (A : StableSystem fun n => pushforwardDModule (ρ.ambientInclusion n k))
    (hn : A.start ≤ n) (h : LivesOnPart ρ n (A.obj n)) {m : ℕ} (hm : n ≤ m) :
    LivesOnPart ρ m (A.obj m) := by
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m hm ih => exact (livesOnPart_pushforward ih).of_iso (A.iso m (hn.trans hm))

variable {a : ℕ}

/-- Cup product with a class of the level, on all degrees. -/
def cupTotal (hM : LivesOnPart ρ n M) (c : Paired.closedCohomology (ρ.latticeAmbient n k)
      (isClosed_grassmannianPart ρ n) a) :
    (totalPointPushforward (ρ.latticeAmbient n k)).obj M →ₗ[k]
      (totalPointPushforward (ρ.latticeAmbient n k)).obj M :=
  sumRaise (P := fun e => (pointPushforward (ρ.latticeAmbient n k) e).obj M) (a := (a : ℤ))
    (cupLinear hM.1 hM.2 c)

/-- On a class of one degree it is the cup product. -/
theorem cupTotal_lof (hM : LivesOnPart ρ n M) (c : Paired.closedCohomology (ρ.latticeAmbient n k)
      (isClosed_grassmannianPart ρ n) a) (e : ℤ)
    (h : (pointPushforward (ρ.latticeAmbient n k) e).obj M) :
    cupTotal hM c
        (DirectSum.lof k ℤ
          (fun e => ((pointPushforward (ρ.latticeAmbient n k) e).obj M : Type u)) e h) =
      DirectSum.lof k ℤ (fun e => ((pointPushforward (ρ.latticeAmbient n k) e).obj M : Type u))
        (e + a) (cupLinear hM.1 hM.2 c e h) :=
  sumRaise_lof (P := fun e => (pointPushforward (ρ.latticeAmbient n k) e).obj M)
    (cupLinear hM.1 hM.2 c) e h

/-- Cup product is natural in the module. -/
theorem map_cupTotal
    {N : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))}
    (hM : LivesOnPart ρ n M) (hN : LivesOnPart ρ n N) (f : M ⟶ N)
    (c : Paired.closedCohomology (ρ.latticeAmbient n k) (isClosed_grassmannianPart ρ n) a)
    (y : (totalPointPushforward (ρ.latticeAmbient n k)).obj M) :
    ((totalPointPushforward (ρ.latticeAmbient n k)).map f).hom (cupTotal hM c y) =
      cupTotal hN c (((totalPointPushforward (ρ.latticeAmbient n k)).map f).hom y) :=
  lmap_sumRaise (P := fun e => (pointPushforward (ρ.latticeAmbient n k) e).obj M)
    (Q := fun e => (pointPushforward (ρ.latticeAmbient n k) e).obj N)
    (cupLinear hM.1 hM.2 c) (cupLinear hN.1 hN.2 c)
    (fun e => ((pointPushforward (ρ.latticeAmbient n k) e).map f).hom)
    (fun _ h => (isCupProduct_iff_eq_cupLinear hN.1 hN.2 c _ _).1
      (Paired.IsCupProduct.map f ((isCupProduct_iff_eq_cupLinear hM.1 hM.2 c h _).2 rfl))) y

variable [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}
  {x : Paired.LevelClasses ρ a} (hx : x ∈ Paired.grassmannianCohomology ρ γ a)

include hx in
/-- **The Gysin maps respect cup product by a class on the affine Grassmannian.** -/
theorem gysinMap_cupLinear (hM : LivesOnPart ρ n M) (e : ℤ)
    (h : (pointPushforward (ρ.latticeAmbient n k) e).obj M) :
    ((gysinMap (γ n) (e + a)).app M).hom (cupLinear hM.1 hM.2 (x n) e h) =
      cupLinear (livesOnPart_pushforward hM).1 (livesOnPart_pushforward hM).2 (x (n + 1)) e
        (((gysinMap (γ n) e).app M).hom h) := by
  obtain ⟨h', h₁, h₂⟩ := hx n M hM.1 hM.2 e h
  rw [← (isCupProduct_iff_eq_cupLinear hM.1 hM.2 _ _ _).1 h₁]
  exact (isCupProduct_iff_eq_cupLinear _ _ _ _ _).1 h₂

include hx in
/-- The passage to the next level respects them on all degrees. -/
theorem totalGysinMap_cupTotal (hM : LivesOnPart ρ n M)
    (y : (totalPointPushforward (ρ.latticeAmbient n k)).obj M) :
    ((totalGysinMap (γ n)).app M).hom (cupTotal hM (x n) y) =
      cupTotal (livesOnPart_pushforward hM) (x (n + 1))
        (((totalGysinMap (γ n)).app M).hom y) := by
  exact lmap_sumRaise (P := fun e => (pointPushforward (ρ.latticeAmbient n k) e).obj M)
    (Q := fun e => (pointPushforward (ρ.latticeAmbient (n + 1) k) e).obj
      ((pushforwardDModule (ρ.ambientInclusion n k)).obj M))
    (cupLinear hM.1 hM.2 (x n))
    (cupLinear (livesOnPart_pushforward hM).1 (livesOnPart_pushforward hM).2 (x (n + 1)))
    (fun e => ((gysinMap (γ n) e).app M).hom) (fun e h => gysinMap_cupLinear hx hM e h) y

include hx in
/-- **Transitions of the objects of the Satake category respect them.** -/
theorem levelStep_cupTotal (hγ : ∀ n, IsFundamentalClass (γ n)) {P : HopfAlgebra.BorelTorus k H X}
    (A : ρ.SatakeCategory P) (hn : StableSystem.start A.obj ≤ n)
    (hM : LivesOnPart ρ n (StableSystem.obj A.obj n))
    (hM' : LivesOnPart ρ (n + 1) (StableSystem.obj A.obj (n + 1)))
    (y : (totalPointPushforward (ρ.latticeAmbient n k)).obj (StableSystem.obj A.obj n)) :
    levelStep (ρ.levelTransition γ n) (StableSystem.iso A.obj n hn).hom (cupTotal hM (x n) y) =
      cupTotal hM' (x (n + 1))
        (levelStep (ρ.levelTransition γ n) (StableSystem.iso A.obj n hn).hom y) :=
  levelStep_comm (ρ.levelTransition_eq γ (hγ n)) (totalGysinMap_cupTotal hx hM)
    (map_cupTotal (livesOnPart_pushforward hM) hM' (StableSystem.iso A.obj n hn).hom (x (n + 1))) y

end SatakePackage.SatakeTheory

end
