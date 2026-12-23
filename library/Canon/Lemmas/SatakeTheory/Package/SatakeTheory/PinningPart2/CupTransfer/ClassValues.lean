import Canon.Lemmas.LanglandsStatement.ExtensionByZero.Cohomology
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.ClosedCohomology.PairedClasses
import Canon.Lemmas.SatakeTheory.PinningPart2.CupTransfer.Comparison
import Canon.Lemmas.SatakeTheory.PinningPart2.CupTransfer.Transfer

/-!
# Values of classes of closed subsets

A class of a closed subset, as a functional on extensions with supports, is the same as its map on
the extensions of one natural degree. So classes of closed subsets correspond along an exact functor
with Gysin classes: every class above restricts to exactly one below, and every class below is such
a restriction when the push of extensions is injective.

## Main results

* `SatakeTheory.CupTransfer.valueAt`: the map on the extensions of one degree.
* `SatakeTheory.CupTransfer.existsUnique_restrictsAlong`,
  `SatakeTheory.CupTransfer.exists_restrictsAlong`: corresponding classes.
-/

noncomputable section

universe w t u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian LanglandsStatement TopologicalSpace

namespace SatakePackage.SatakeTheory.CupTransfer

open _root_.SatakeTheory.CupTransfer

open SatakePackage

attribute [local instance 10000] sheafToPresheaf_isRightAdjoint

variable {k : Type t} [Field k] {X : TopCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} [Linear k (SheafOfModules.{u} R)]
  [HasExt.{w} (SheafOfModules.{u} R)]

omit [Linear k (SheafOfModules.{u} R)] [HasExt.{w} (SheafOfModules.{u} R)] in
/-- Restriction to a closed subset, as a map of functors. -/
def restrictionTo {Z : Set X} (hZ : IsClosed Z) :
    𝟭 (SheafOfModules.{u} R) ⟶ extendByZero (R := R) hZ.isLocallyClosed where
  app M := restrictToClosed M hZ
  naturality _ _ f := restrictToClosed_naturality f hZ

omit [Linear k (SheafOfModules.{u} R)] [HasExt.{w} (SheafOfModules.{u} R)] in
/-- Restriction to a closed subset factors through restriction to a larger one. -/
theorem restrictionTo_comp {Z W : Set X} (hZ : IsClosed Z) (hW : IsClosed W) (h : W ⊆ Z)
    {ρ : extendByZero (R := R) hZ.isLocallyClosed ⟶ extendByZero hW.isLocallyClosed}
    (hρ : ∀ M, IsCanonical (ρ.app M)) : restrictionTo hZ ≫ ρ = restrictionTo hW :=
  NatTrans.ext (funext fun M => (hρ M).restrictToClosed_comp hZ hW h)

section Values

variable {O : SheafOfModules.{u} R} {Z : Set X} {hZ : IsLocallyClosed Z} {n a : ℕ}

/-- The values of a class on the extensions of one degree. -/
def valueAt (x : (SupportDual.equivariantFunctor k O hZ n ((a : ℤ) - n)).obj O) {i : ℕ}
    (hi : i + a = 2 * n) : Ext ((extendByZero hZ).obj O) O i →ₗ[k] Ext O O (2 * n) :=
  x.1 ∘ₗ (intExtEquiv (k := k) _ _
    (show (i : ℤ) = (n : ℤ) - ((a : ℤ) - n) by omega)).symm.toLinearMap

/-- The value of a class on a family of extensions. -/
theorem apply_eq_valueAt (x : (SupportDual.equivariantFunctor k O hZ n ((a : ℤ) - n)).obj O)
    {i : ℕ} (hi : i + a = 2 * n)
    (ψ : IntExt ((extendByZero hZ).obj O) O ((n : ℤ) - ((a : ℤ) - n))) :
    x.1 ψ = valueAt x hi (ψ ⟨i, by omega⟩) :=
  congrArg x.1 ((intExtEquiv (k := k) _ _
    (show (i : ℤ) = (n : ℤ) - ((a : ℤ) - n) by omega)).symm_apply_apply ψ).symm

/-- The values of a class commute with endomorphisms. -/
theorem isEquivariant_valueAt (x : (SupportDual.equivariantFunctor k O hZ n ((a : ℤ) - n)).obj O)
    {i : ℕ} (hi : i + a = 2 * n) : IsEquivariant (valueAt x hi) := fun f b => by
  refine Eq.trans (congrArg x.1 (funext fun m => ?_)) (x.2 f _)
  obtain ⟨m, hm⟩ := m
  obtain rfl : i = m := by omega
  rfl

/-- A map that commutes with endomorphisms is the value of a class. -/
theorem exists_valueAt_eq {i : ℕ} (hi : i + a = 2 * n)
    {φ : Ext ((extendByZero hZ).obj O) O i →ₗ[k] Ext O O (2 * n)} (hφ : IsEquivariant φ) :
    ∃ x : (SupportDual.equivariantFunctor k O hZ n ((a : ℤ) - n)).obj O, valueAt x hi = φ := by
  let E := intExtEquiv (k := k) ((extendByZero hZ).obj O) O
    (show (i : ℤ) = (n : ℤ) - ((a : ℤ) - n) by omega)
  exact ⟨⟨φ ∘ₗ E.toLinearMap, fun f b => hφ f (E b)⟩,
    LinearMap.ext fun b => congrArg φ (E.apply_symm_apply b)⟩

/-- A class is determined by its values. -/
theorem valueAt_ext {x y : (SupportDual.equivariantFunctor k O hZ n ((a : ℤ) - n)).obj O}
    (h : ∀ i (hi : i + a = 2 * n), valueAt x hi = valueAt y hi) : x = y := by
  refine Subtype.ext (LinearMap.ext fun b => ?_)
  by_cases hd : a ≤ 2 * n
  · have hi : 2 * n - a + a = 2 * n := by omega
    exact (apply_eq_valueAt x hi b).trans
      ((LinearMap.congr_fun (h _ hi) _).trans (apply_eq_valueAt y hi b).symm)
  · obtain rfl : b = 0 := funext fun m => absurd m.2 (by omega)
    exact (map_zero _).trans (map_zero _).symm

end Values

variable {Y : TopCat.{u}} {S : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  [Linear k (SheafOfModules.{u} S)] [HasExt.{w} (SheafOfModules.{u} S)]
  {F : SheafOfModules.{u} R ⥤ SheafOfModules.{u} S} [F.Additive] [F.Linear k]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] {O : ℕ → SheafOfModules.{u} R}
  {O' : ℕ → SheafOfModules.{u} S} {d : ℕ} (g : ∀ n, Ext (O' (n + d)) (F.obj (O n)) d)
  {Z : Set X} {hZ : IsLocallyClosed Z} {Z' : Set Y} {hZ' : IsLocallyClosed Z'}
  (η : F ⋙ extendByZero hZ' ⟶ extendByZero hZ ⋙ F) {a : ℕ}

/-- A class `x` of `Z` is the restriction of a class `x'` of `Z'`: on the extensions pushed from
`Z` the values of `x'` are those of `x` pushed. -/
structure RestrictsAlong
    (x : ∀ n : ℕ, (SupportDual.equivariantFunctor k (O n) hZ n ((a : ℤ) - n)).obj (O n))
    (x' : ∀ n : ℕ, (SupportDual.equivariantFunctor k (O' n) hZ' n ((a : ℤ) - n)).obj (O' n)) :
    Prop where
  correspond (n i : ℕ) (hi : i + a = 2 * n)
    [PreservesFiniteLimits (extendByZero (R := S) hZ')]
    [PreservesFiniteColimits (extendByZero (R := S) hZ')] :
    Correspond (g n) (extendByZero hZ) (extendByZero hZ') η
      (show d + 2 * n + d = 2 * (n + d) by omega) (valueAt (x n) hi)
      (valueAt (x' (n + d)) (show d + i + d + a = 2 * (n + d) by omega))

/-- Pushing the extensions of degree complementary to `a` through generating classes is
injective. -/
structure IsPushInjectiveAlong (P : ObjectProperty (SheafOfModules.{u} R)) (a : ℕ) : Prop where
  injective (n i : ℕ) (hi : i + a = 2 * n) (τ : Ext (F.obj (O n)) (O' (n + d)) d)
    (hτ : IsGenerating F P (2 * n) τ) [PreservesFiniteLimits (extendByZero (R := S) hZ')]
    [PreservesFiniteColimits (extendByZero (R := S) hZ')] :
    Function.Injective (pushExt (k := k) F (g n) τ (extendByZero hZ) (extendByZero hZ') η i)

variable {g η} {P : ObjectProperty (SheafOfModules.{u} R)}
  {P' : ObjectProperty (SheafOfModules.{u} S)}

/-- Pushing from `Z` to `Z'` is injective when pushing to a smaller `W'` is, if restriction from
`Z'` to `W'` is injective on extensions. -/
theorem IsPushInjectiveAlong.of_restriction {W' : Set Y} {hW' : IsLocallyClosed W'}
    {θ : F ⋙ extendByZero hW' ⟶ extendByZero hZ ⋙ F} (h : IsPushInjectiveAlong (k := k) g θ P a)
    {ρ' : extendByZero (R := S) hZ' ⟶ extendByZero hW'}
    (hρ : ∀ M, η.app M = ρ'.app (F.obj M) ≫ θ.app M)
    (hρ' : ∀ n q, Function.Injective fun y : Ext ((extendByZero hW').obj (O' n)) (O' n) q =>
      (Ext.mk₀ (ρ'.app (O' n))).comp y (zero_add q)) : IsPushInjectiveAlong (k := k) g η P a := by
  refine ⟨fun n i hi τ hτ _ _ b b' hb => ?_⟩
  have := SheafOfModules.isGrothendieckAbelian S
  obtain ⟨_, _⟩ := exact_extendByZero_sheaf (R := S) hW'
  rw [pushExt_eq_comp (hρ _), pushExt_eq_comp (hρ _)] at hb
  exact h.injective n i hi τ hτ (hρ' _ _ hb)

/-- Pushing to a closed `Z'` is injective when pushing to a smaller closed `W'` is, if restriction
from `Z'` to `W'` is injective on extensions. -/
theorem IsPushInjectiveAlong.of_isCanonical {Z : Set X} {hZ : IsClosed Z} {Z' W' : Set Y}
    {hZ' : IsClosed Z'} {hW' : IsClosed W'} (hWZ' : W' ⊆ Z')
    {hη : ∀ M, IsIso ((restrictionTo hZ').app (F.obj ((extendByZero hZ.isLocallyClosed).obj M)))}
    {hθ : ∀ M, IsIso ((restrictionTo hW').app (F.obj ((extendByZero hZ.isLocallyClosed).obj M)))}
    (h : IsPushInjectiveAlong (k := k) g (comparison F (restrictionTo hZ) (restrictionTo hW') hθ)
      P a)
    {ρ' : extendByZero (R := S) hZ'.isLocallyClosed ⟶ extendByZero hW'.isLocallyClosed}
    (hρ : ∀ M, IsCanonical (ρ'.app M))
    (hρ' : ∀ n q, Function.Injective fun y : Ext ((extendByZero hW'.isLocallyClosed).obj (O' n))
      (O' n) q => (Ext.mk₀ (ρ'.app (O' n))).comp y (zero_add q)) :
    IsPushInjectiveAlong (k := k) g (comparison F (restrictionTo hZ) (restrictionTo hZ') hη) P a :=
  h.of_restriction (fun M => by
    simpa using comparison_comp F (restrictionTo hZ) _ hη hθ (Category.comp_id _)
      (restrictionTo_comp hZ' hW' hWZ' hρ) M) hρ'

/-- **Every class of `Z'` restricts to exactly one of `Z`.** -/
theorem existsUnique_restrictsAlong
    (h : ∀ n, IsGysin k F P P' (O n) (O' (n + d)) (2 * n) (2 * (n + d)) (g n))
    (x' : ∀ n : ℕ, (SupportDual.equivariantFunctor k (O' n) hZ' n ((a : ℤ) - n)).obj (O' n)) :
    ∃! x : ∀ n : ℕ, (SupportDual.equivariantFunctor k (O n) hZ n ((a : ℤ) - n)).obj (O n),
      RestrictsAlong g η x x' := by
  obtain ⟨_, _⟩ := exact_extendByZero_sheaf (R := S) hZ'
  have key : ∀ n, ∃ x : (SupportDual.equivariantFunctor k (O n) hZ n ((a : ℤ) - n)).obj (O n),
      ∀ i (hi : i + a = 2 * n), Correspond (g n) (extendByZero hZ) (extendByZero hZ') η
        (show d + 2 * n + d = 2 * (n + d) by omega) (valueAt x hi)
        (valueAt (x' (n + d)) (show d + i + d + a = 2 * (n + d) by omega)) := fun n => by
    by_cases hd : a ≤ 2 * n
    · have hi : 2 * n - a + a = 2 * n := by omega
      obtain ⟨φ, ⟨hφ, hc⟩, -⟩ := (h n).existsUnique_correspond (η := η)
        (hN := show d + 2 * n + d = 2 * (n + d) by omega) (isEquivariant_valueAt (x' (n + d))
          (show d + (2 * n - a) + d + a = 2 * (n + d) by omega))
      obtain ⟨x, rfl⟩ := exists_valueAt_eq hi hφ
      refine ⟨x, fun i hi => ?_⟩
      obtain rfl : i = 2 * n - a := by omega
      exact hc
    · exact ⟨0, fun i hi => absurd hi (by omega)⟩
  choose x hx using key
  exact ⟨x, ⟨fun n i hi _ _ => hx n i hi⟩, fun y hy => funext fun n => valueAt_ext fun i hi =>
    ((h n).existsUnique_correspond (isEquivariant_valueAt (x' (n + d)) _)).unique
      ⟨isEquivariant_valueAt _ hi, hy.correspond n i hi⟩ ⟨isEquivariant_valueAt _ hi, hx n i hi⟩⟩

/-- **Every class of `Z` is a restriction** when pushing extensions is injective. -/
theorem exists_restrictsAlong
    (h : ∀ n, IsGysin k F P P' (O n) (O' (n + d)) (2 * n) (2 * (n + d)) (g n))
    (hinj : IsPushInjectiveAlong (k := k) g η P a)
    (x : ∀ n : ℕ, (SupportDual.equivariantFunctor k (O n) hZ n ((a : ℤ) - n)).obj (O n)) :
    ∃ x' : ∀ n : ℕ, (SupportDual.equivariantFunctor k (O' n) hZ' n ((a : ℤ) - n)).obj (O' n),
      RestrictsAlong g η x x' := by
  obtain ⟨_, _⟩ := exact_extendByZero_sheaf (R := S) hZ'
  have key : ∀ p, ∃ x' : (SupportDual.equivariantFunctor k (O' p) hZ' p ((a : ℤ) - p)).obj (O' p),
      ∀ n (hn : p = n + d) i (hi : i + a = 2 * n),
        Correspond (g n) (extendByZero hZ) (extendByZero hZ') η
          (show d + 2 * n + d = 2 * (n + d) by omega) (valueAt (x n) hi)
          (valueAt (hn ▸ x') (show d + i + d + a = 2 * (n + d) by omega)) := fun p => by
    by_cases hp : d ≤ p ∧ a ≤ 2 * (p - d)
    swap
    · exact ⟨0, fun n hn i hi => absurd hi (by omega)⟩
    obtain ⟨n, rfl⟩ : ∃ n, p = n + d := ⟨p - d, by omega⟩
    have hi : 2 * n - a + a = 2 * n := by omega
    have hi' : d + (2 * n - a) + d + a = 2 * (n + d) := by omega
    obtain ⟨φ, hφ, hc⟩ := (h n).exists_correspond (η := η)
      (hN := show d + 2 * n + d = 2 * (n + d) by omega)
      (fun τ hτ => hinj.injective n _ hi τ hτ) (isEquivariant_valueAt (x n) hi)
    obtain ⟨x', rfl⟩ := exists_valueAt_eq hi' hφ
    refine ⟨x', fun m hm i hi => ?_⟩
    obtain rfl : n = m := by omega
    obtain rfl : i = 2 * n - a := by omega
    exact hc
  choose x' hx' using key
  exact ⟨x', ⟨fun n i hi _ _ => hx' (n + d) n rfl i hi⟩⟩

/-- The restriction of a class to another subset. -/
def restrictClass
    (x : ∀ n : ℕ, (SupportDual.equivariantFunctor k (O n) hZ n ((a : ℤ) - n)).obj (O n))
    {W : Set X} {hW : IsLocallyClosed W} (ρ : extendByZero (R := R) hZ ⟶ extendByZero hW) (n : ℕ) :
    (SupportDual.equivariantFunctor k (O n) hW n ((a : ℤ) - n)).obj (O n) :=
  ((SupportDual.equivariantMap (k := k) (O n) ρ n ((a : ℤ) - n)).app (O n)).hom (x n)

/-- The restriction of a class of `Z` to `W` is zero, along every canonical map. -/
structure Vanishes
    (x : ∀ n : ℕ, (SupportDual.equivariantFunctor k (O n) hZ n ((a : ℤ) - n)).obj (O n))
    {W : Set X} (hW : IsLocallyClosed W) : Prop where
  restrictClass_eq_zero (ρ : extendByZero (R := R) hZ ⟶ extendByZero hW)
    (hρ : ∀ M, IsCanonical (ρ.app M)) : restrictClass x ρ = 0

section Restrict

variable {x : ∀ n : ℕ, (SupportDual.equivariantFunctor k (O n) hZ n ((a : ℤ) - n)).obj (O n)}
  {W : Set X} {hW : IsLocallyClosed W}

/-- Restrictions of a class in steps. -/
theorem restrictClass_comp {V : Set X} {hV : IsLocallyClosed V}
    (ρ : extendByZero (R := R) hZ ⟶ extendByZero hV)
    (θ : extendByZero (R := R) hV ⟶ extendByZero hW) :
    restrictClass (restrictClass x ρ) θ = restrictClass x (ρ ≫ θ) :=
  funext fun n => Subtype.ext (LinearMap.ext fun _ => congrArg (x n).1 (funext fun _ =>
    Ext.mk₀_comp_mk₀_assoc _ _ _))

/-- A class whose restriction to the whole subset is zero is zero. -/
theorem Vanishes.eq_zero (h : Vanishes x hW) (hWZ : W = Z) : x = 0 := by
  subst hWZ
  refine Eq.trans ?_ (h.restrictClass_eq_zero (𝟙 _) fun M => isCanonical_id)
  exact funext fun n => Subtype.ext (LinearMap.ext fun _ => congrArg (x n).1 (funext fun _ =>
    (Ext.mk₀_id_comp _).symm))

/-- Vanishing depends on the subset alone. -/
theorem Vanishes.congr (h : Vanishes x hW) {V : Set X} (hWV : W = V) (hV : IsLocallyClosed V) :
    Vanishes x hV := by
  subst hWV
  exact h

/-- **Vanishing on a cover.** A class vanishes on `W` when it vanishes on closed subsets which
detect classes of a closed subset containing `W`. -/
theorem Vanishes.of_detecting {Z D W : Set X} {hZ : IsClosed Z} (hD : IsClosed D) (hW : IsClosed W)
    (hDZ : D ⊆ Z) (hWD : W ⊆ D) {ι : Type*} {E : ι → Set X} {hE : ∀ i, IsClosed (E i)}
    (hED : ∀ i, E i ⊆ D)
    {x : ∀ n : ℕ, (SupportDual.equivariantFunctor k (O n) hZ.isLocallyClosed n
      ((a : ℤ) - n)).obj (O n)}
    (hdet : ∀ y : ∀ n : ℕ, (SupportDual.equivariantFunctor k (O n) hD.isLocallyClosed n
      ((a : ℤ) - n)).obj (O n), (∀ i, Vanishes y (hE i).isLocallyClosed) → y = 0)
    (h : ∀ i, Vanishes x (hE i).isLocallyClosed) : Vanishes x hW.isLocallyClosed := by
  have hc : ∀ {A B : Set X}, IsClosed A → IsClosed B → coborder A ⊆ coborder B := fun hA hB => by
    rw [coborder_eq_univ_iff.2 hA, coborder_eq_univ_iff.2 hB]
  let η := extendByZeroTrans (R := R) hZ.isLocallyClosed hD.isLocallyClosed (hc hZ hD)
    (closure_mono hDZ)
  have hη : ∀ M, IsCanonical (η.app M) := fun _ => isCanonical_extendByZeroTrans (hc hZ hD) _
  let θ := extendByZeroTrans (R := R) hD.isLocallyClosed hW.isLocallyClosed (hc hD hW)
    (closure_mono hWD)
  have hθ : ∀ M, IsCanonical (θ.app M) := fun _ => isCanonical_extendByZeroTrans (hc hD hW) _
  have h0 : restrictClass x η = 0 := hdet _ fun i => ⟨fun ρ hρ => (restrictClass_comp η ρ).trans
    ((h i).restrictClass_eq_zero _ fun M => (hη M).comp (hρ M) fun z hz => hED i hz.2)⟩
  refine ⟨fun ρ hρ => ?_⟩
  have hρ' : ρ = η ≫ θ := NatTrans.ext (funext fun M =>
    (hρ M).eq ((hη M).comp (hθ M) fun z hz => hWD hz.2))
  rw [hρ', ← restrictClass_comp, h0]
  exact funext fun n => map_zero _

end Restrict

/-- **If the restriction of a class above is zero, so is that of the restricted class.** -/
theorem RestrictsAlong.restrictClass_eq_zero
    (h : ∀ n, IsGysin k F P P' (O n) (O' (n + d)) (2 * n) (2 * (n + d)) (g n))
    {x : ∀ n : ℕ, (SupportDual.equivariantFunctor k (O n) hZ n ((a : ℤ) - n)).obj (O n)}
    {x' : ∀ n : ℕ, (SupportDual.equivariantFunctor k (O' n) hZ' n ((a : ℤ) - n)).obj (O' n)}
    (hx : RestrictsAlong g η x x') {W : Set X} {hW : IsLocallyClosed W} {W' : Set Y}
    {hW' : IsLocallyClosed W'} {θ : F ⋙ extendByZero hW' ⟶ extendByZero hW ⋙ F}
    {ρ : extendByZero (R := R) hZ ⟶ extendByZero hW}
    {ρ' : extendByZero (R := S) hZ' ⟶ extendByZero hW'}
    (hρ : ∀ M, η.app M ≫ F.map (ρ.app M) = ρ'.app (F.obj M) ≫ θ.app M)
    (h0 : restrictClass x' ρ' = 0) : restrictClass x ρ = 0 := by
  refine funext fun n => Subtype.ext (LinearMap.ext fun c => ?_)
  by_cases hd : a ≤ 2 * n
  swap
  · obtain rfl : c = 0 := funext fun m => absurd m.2 (by omega)
    exact (map_zero _).trans (map_zero _).symm
  have hi : 2 * n - a + a = 2 * n := by omega
  have hi' : d + (2 * n - a) + d + a = 2 * (n + d) := by omega
  have := SheafOfModules.isGrothendieckAbelian S
  obtain ⟨_, _⟩ := exact_extendByZero_sheaf (R := S) hZ'
  obtain ⟨_, _⟩ := exact_extendByZero_sheaf (R := S) hW'
  refine (apply_eq_valueAt (x n) hi _).trans ((hx.correspond n _ hi).eq_zero_of_precomp (h n)
    (isEquivariant_valueAt _ hi) (hρ _) (fun b => ?_) _)
  let E := intExtEquiv (k := k) ((extendByZero hW').obj (O' (n + d))) (O' (n + d))
    (show ((d + (2 * n - a) + d : ℕ) : ℤ) = ((n + d : ℕ) : ℤ) - ((a : ℤ) - (n + d : ℕ)) by omega)
  exact (apply_eq_valueAt (x' (n + d)) hi' _).symm.trans
    (LinearMap.congr_fun (congrArg Subtype.val (congrFun h0 (n + d))) (E.symm b))

/-- **A class above that is zero on `W'` restricts to one that is zero on `W`.** -/
theorem RestrictsAlong.vanishes
    (h : ∀ n, IsGysin k F P P' (O n) (O' (n + d)) (2 * n) (2 * (n + d)) (g n)) {Z W : Set X}
    {hZ : IsClosed Z} {hW : IsClosed W} {Z' W' : Set Y} {hZ' : IsClosed Z'} {hW' : IsClosed W'}
    (hWZ : W ⊆ Z) (hWZ' : W' ⊆ Z')
    {hη : ∀ M, IsIso ((restrictionTo hZ').app (F.obj ((extendByZero hZ.isLocallyClosed).obj M)))}
    (hθ : ∀ M, IsIso ((restrictionTo hW').app (F.obj ((extendByZero hW.isLocallyClosed).obj M))))
    {x : ∀ n : ℕ, (SupportDual.equivariantFunctor k (O n) hZ.isLocallyClosed n
      ((a : ℤ) - n)).obj (O n)}
    {x' : ∀ n : ℕ, (SupportDual.equivariantFunctor k (O' n) hZ'.isLocallyClosed n
      ((a : ℤ) - n)).obj (O' n)}
    (hx : RestrictsAlong g (comparison F (restrictionTo hZ) (restrictionTo hZ') hη) x x')
    (h0 : Vanishes x' hW'.isLocallyClosed) : Vanishes x hW.isLocallyClosed where
  restrictClass_eq_zero _ hρ :=
    have hc : coborder Z' ⊆ coborder W' := by
      rw [coborder_eq_univ_iff.2 hZ', coborder_eq_univ_iff.2 hW']
    hx.restrictClass_eq_zero h (comparison_comp F _ _ hη hθ (restrictionTo_comp hZ hW hWZ hρ)
      (restrictionTo_comp hZ' hW' hWZ' fun _ => isCanonical_extendByZeroTrans hc _))
        (h0.restrictClass_eq_zero (extendByZeroTrans _ _ hc (closure_mono hWZ'))
          fun _ => isCanonical_extendByZeroTrans hc _)

end SatakePackage.SatakeTheory.CupTransfer

end
