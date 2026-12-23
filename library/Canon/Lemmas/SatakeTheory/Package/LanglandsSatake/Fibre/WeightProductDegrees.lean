import Canon.LanglandsSatake.PullbackComparison
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ClassDegrees
import Mathlib.Tactic.Clean

/-!
# Families of classes of one degree as inverse images

Inverse image along a map `q : V ⟶ Y` of relative dimension `δ` carries the part of dimension
`n - e` to that of dimension `n - (e - δ)`. So a family of classes of degree `e - δ` of an inverse
image on `V` is the inverse image of one of degree `e` as soon as, in each degree `n`, inverse
image reaches every class with values in the part of dimension `n - e` of the module, as it does
for the projection from a product with a punctured line when that part has no classes of degree
`n - 1`.

## Main results

* `LanglandsSatake.preimage_degreeLocus`
* `LanglandsSatake.exists_gradedMap_modulePullback_eq`
* `LanglandsSatake.subsingleton_ext_part_of_degreeClasses_eq_bot`
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian TopologicalSpace AlgebraicGeometry DerivedGeometry
  ClassicalLanglands

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] {V Y : Over (Spec (CommRingCat.of k))} [Smooth V.hom]
  [Smooth Y.hom] (q : V ⟶ Y)

/-- A map of relative dimension `δ` pulls the part of dimension `n - e` back to that of dimension
`n - (e - δ)`. -/
theorem preimage_degreeLocus (δ : ℕ) [SmoothOfRelativeDimension δ q.left] (e : ℤ) (n : ℕ) :
    q.left ⁻¹ᵁ degreeLocus Y e n = degreeLocus V (e - δ) n := by
  ext x
  obtain ⟨m', hm'⟩ := exists_mem_dimensionLocus (X := Y) (q.left x)
  have hm : x ∈ dimensionLocus V (δ + m') := by
    obtain ⟨U, hU, hxU⟩ := Opens.mem_sSup.1 hm'
    refine Opens.mem_sSup.2 ⟨q.left ⁻¹ᵁ U, ?_, hxU⟩
    change SmoothOfRelativeDimension (δ + m') ((q.left ⁻¹ᵁ (U : Y.left.Opens)).ι ≫ V.hom)
    let U' : Y.left.Opens := U
    have : SmoothOfRelativeDimension m' (U'.ι ≫ Y.hom) := hU
    have : SmoothOfRelativeDimension δ (q.left ∣_ U') :=
      (smoothOfRelativeDimension_isStableUnderBaseChange (n := δ)).of_isPullback
        (isPullback_morphismRestrict q.left U').flip inferInstance
    rw [← Over.w q, ← Category.assoc, ← morphismRestrict_ι, Category.assoc]
    exact smoothOfRelativeDimension_comp δ m' (q.left ∣_ U') (U'.ι ≫ Y.hom)
  change q.left x ∈ degreeLocus Y e n ↔ x ∈ degreeLocus V (e - δ) n
  rw [mem_degreeLocus_iff hm', mem_degreeLocus_iff hm]
  omega

/-- **Without classes of degree `e` the part of dimension `m - e` has no classes of degree `m`.** -/
theorem subsingleton_ext_part_of_degreeClasses_eq_bot
    {O N : SheafOfModules.{u} (differentialOperatorSheaf Y)} {e : ℤ}
    (h : degreeClasses e O N = ⊥) (m : ℕ) :
    Subsingleton (Ext O
      ((extendFromOpen (degreeLocus Y e m) (differentialOperatorSheaf Y)).obj N) m) :=
          zeta% clean% by
  classical
  refine subsingleton_of_forall_eq 0 fun z => ?_
  let hW := isClosed_degreeLocus (X := Y) e m
  let σ := extendFromClopenSection (differentialOperatorSheaf Y) hW N
  let y : ∀ n, Ext O N n := Pi.single m (z.comp (Ext.mk₀ σ) (add_zero m))
  have hy : degreeProjection e O N y ∈ degreeClasses e O N := degreeProjection_mem y
  rw [h, Submodule.mem_bot] at hy
  have h0 : degreeProjection e O N y m = 0 := congrFun hy m
  have hσ : σ ≫ (extendFromOpenUnit (degreeLocus Y e m) (differentialOperatorSheaf Y)).app N =
      𝟙 _ := extendFromClopenSection_unit _ hW N
  have h1 : σ ≫ (clopenProjection (differentialOperatorSheaf Y) hW).app N = σ := by
    change σ ≫ _ ≫ σ = σ
    rw [← Category.assoc, hσ, Category.id_comp]
  rw [degreeProjection_apply, show y m = _ from Pi.single_eq_same m _,
      Ext.comp_assoc_of_second_deg_zero,
    Ext.mk₀_comp_mk₀, h1] at h0
  have h2 := congrArg (fun w => Ext.comp w (Ext.mk₀
    ((extendFromOpenUnit (degreeLocus Y e m) (differentialOperatorSheaf Y)).app N))
      (add_zero m)) h0
  simpa [hσ] using h2

variable [PreservesFiniteLimits (modulePullback q)] [PreservesFiniteColimits (modulePullback q)]
  {O N : SheafOfModules.{u} (differentialOperatorSheaf Y)}

/-- **A family of degree `e - δ` of an inverse image is the inverse image of one of degree `e`**,
when inverse image reaches the classes of the parts. -/
theorem exists_gradedMap_modulePullback_eq (δ : ℕ) [SmoothOfRelativeDimension δ q.left] {e : ℤ}
    (hsurj : ∀ n, Function.Surjective fun y : Ext O
        ((extendFromOpen (degreeLocus Y e n) (differentialOperatorSheaf Y)).obj N) n =>
      y.mapExactFunctor (modulePullback q))
    {x : ∀ n, Ext ((modulePullback q).obj O) ((modulePullback q).obj N) n}
    (hx : x ∈ degreeClasses (e - δ) _ _) :
    ∃ y ∈ degreeClasses e O N, LanglandsSatake.gradedMap (modulePullback q) y = x := zeta% clean% by
  choose a ha using fun n => hsurj n ((x n).comp
    (Ext.mk₀ ((modulePullback q).map
      ((extendFromOpenUnit (degreeLocus Y e n) (differentialOperatorSheaf Y)).app N))) (add_zero n))
  refine ⟨degreeProjection e O N fun n => (a n).comp (Ext.mk₀ (extendFromClopenSection
    (differentialOperatorSheaf Y) (isClosed_degreeLocus e n) N)) (add_zero n),
    degreeProjection_mem _, funext fun n => ?_⟩
  have hp : (modulePullback q).map ((clopenProjection (differentialOperatorSheaf Y)
      (isClosed_degreeLocus e n)).app N) = (clopenProjection (differentialOperatorSheaf V)
        (isClosed_degreeLocus (e - δ) n)).app ((modulePullback q).obj N) := by
    rw [sheafTensorOnSheaves_map_clopenProjection (transferBimodule q) (isClosed_degreeLocus e n)
      ((isClosed_degreeLocus e n).preimage q.left.continuous)]
    exact congrArg (fun φ => φ.app _) (clopenProjection_congr (preimage_degreeLocus q δ e n) _ _)
  have hxn := congrFun (mem_degreeClasses_iff.1 hx) n
  rw [degreeProjection_apply] at hxn
  simp only [LanglandsSatake.gradedMap, degreeProjection_apply]
  simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀] at ha ⊢
  rw [ha n, Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_second_deg_zero,
    Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, ← Category.assoc, ← Functor.map_comp]
  refine Eq.trans ?_ hxn
  change (x n).comp (Ext.mk₀ ((modulePullback q).map ((clopenProjection
    (differentialOperatorSheaf Y) (isClosed_degreeLocus e n)).app N) ≫ _)) (add_zero n) = _
  rw [hp, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero, hxn]
  exact hxn

end SatakePackage.LanglandsSatake

end
