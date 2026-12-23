import Canon.LanglandsStatement.Satake.Cohomology

/-!
# Cohomology on the Satake category is linear

The de Rham pushforwards to the point are linear functors, and so are their sums and the colimit
along the levels; so is the cohomology functor on the Satake category.

## Main results

* `LanglandsSatake.additive_cohomology`, `LanglandsSatake.linear_cohomology`.
-/

noncomputable section

universe u w v t

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands

open scoped DirectSum

namespace SatakePackage.LanglandsSatake

open LanglandsStatement

attribute [local instance] SheafOfModules.hasExt

section Extensions

variable {k : Type u} [CommRing k] {C : Type t} [Category.{v} C] [Abelian C] [Linear k C]
  [HasExt.{u} C] (O : ℕ → C) (i : ℕ → ℤ)

/-- Products of extensions by given objects are additive. -/
private theorem additive_extProduct {P : Preadditive C} (hP : P = Abelian.toPreadditive) :
    (moduleProduct fun n => IntExt.functor k (O n) (i n)).Additive := by
  subst hP
  exact { map_add := fun {_ _ f g} => ModuleCat.hom_ext (LinearMap.ext fun a => funext fun n =>
    funext fun m => (congrArg (fun q => (a n m).comp q (add_zero m.1))
      (Abelian.Ext.mk₀_add f g)).trans (Abelian.Ext.comp_add _ _ _ _)) }

/-- Products of extensions by given objects are linear. -/
private theorem linear_extProduct :
    letI := additive_extProduct (k := k) O i rfl
    Functor.Linear k (moduleProduct fun n => IntExt.functor k (O n) (i n)) :=
  letI := additive_extProduct (k := k) O i rfl
  { map_smul := fun {_ _} f c => ModuleCat.hom_ext (LinearMap.ext fun a => funext fun n =>
      funext fun m => (congrArg (fun q => (a n m).comp q (add_zero m.1))
        (Abelian.Ext.mk₀_smul c f)).trans (Abelian.Ext.comp_smul _ _ _ _)) }

end Extensions

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]

/-- The pushforward to the point in each degree is additive. -/
theorem additive_pointPushforward (e : ℤ) : (pointPushforward X e).Additive :=
  additive_extProduct (structureModuleOfDim X) (fun n => (n : ℤ) + e) rfl

/-- The pushforward to the point in each degree is linear. -/
theorem linear_pointPushforward (e : ℤ) :
    letI := additive_pointPushforward X e
    Functor.Linear k (pointPushforward X e) :=
  linear_extProduct (structureModuleOfDim X) (fun n => (n : ℤ) + e)

/-- The total pushforward to the point is additive. -/
theorem additive_totalPointPushforward : (totalPointPushforward X).Additive where
  map_add {M N f g} := ModuleCat.hom_ext (DirectSum.linearMap_ext k fun e => LinearMap.ext
      fun (y : (pointPushforward X e).obj M) => by
    have := additive_pointPushforward X e
    let l := fun (h : M ⟶ N) => DirectSum.lmap (fun e => ((pointPushforward X e).map h).hom)
      (DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) e y)
    change l (f + g) = l f + l g
    simp only [l, DirectSum.lmap_lof]
    rw [Functor.map_add, ← map_add]
    rfl)

/-- The total pushforward to the point is linear. -/
theorem linear_totalPointPushforward :
    letI := additive_totalPointPushforward X
    Functor.Linear k (totalPointPushforward X) :=
  letI := additive_totalPointPushforward X
  { map_smul := fun {M N} f c => ModuleCat.hom_ext (DirectSum.linearMap_ext k fun e => LinearMap.ext
      fun (y : (pointPushforward X e).obj M) => by
      have := additive_pointPushforward X e
      have := linear_pointPushforward X e
      let l := fun (h : M ⟶ N) => DirectSum.lmap (fun e => ((pointPushforward X e).map h).hom)
        (DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) e y)
      change l (c • f) = c • l f
      simp only [l, DirectSum.lmap_lof]
      rw [Functor.map_smul, ← map_smul]
      rfl) }

section Descend

open StableSystemCat

variable {R : Type w} [CommRing R] {C : ℕ → Type t} [∀ n, Category.{v} (C n)]
  [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)] {F : ∀ n, C n ⥤ C (n + 1)}
  [∀ n, (F n).Additive] [∀ n, (F n).Linear R]
  (G : ∀ n, C n ⥤ ModuleCat.{u} k) (τ : ∀ n, G n ⟶ F n ⋙ G (n + 1))

omit [CharZero k] in
/-- The functor descended from additive functors is additive. -/
theorem additive_descend [∀ n, (G n).Additive] : (descend (R := R) G τ).Additive where
  map_add {A B f g} := by
    obtain ⟨f, rfl⟩ := StableSystem.Hom.mk_surjective (R := R) f
    obtain ⟨g, rfl⟩ := StableSystem.Hom.mk_surjective (R := R) g
    exact ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x =>
      germ_eq_iff.2 ⟨0, fun n _ => LinearMap.congr_fun
        (congrArg ModuleCat.Hom.hom ((G n).map_add (f := f.1 n) (g := g.1 n))) (x.1 n)⟩))

end Descend

section DescendLinear

open StableSystemCat

variable {C : ℕ → Type t} [∀ n, Category.{v} (C n)]
  [∀ n, Preadditive (C n)] [∀ n, Linear k (C n)] {F : ∀ n, C n ⥤ C (n + 1)}
  [∀ n, (F n).Additive] [∀ n, (F n).Linear k]
  (G : ∀ n, C n ⥤ ModuleCat.{u} k) (τ : ∀ n, G n ⟶ F n ⋙ G (n + 1))

omit [CharZero k] in
/-- The functor descended from linear functors is linear. -/
theorem linear_descend [∀ n, (G n).Additive] [∀ n, (G n).Linear k] :
    letI := additive_descend (R := k) G τ
    Functor.Linear k (descend (R := k) G τ) :=
  letI := additive_descend (R := k) G τ
  { map_smul := fun {A B} f c => by
      obtain ⟨f, rfl⟩ := StableSystem.Hom.mk_surjective (R := k) f
      exact ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x =>
        germ_eq_iff.2 ⟨0, fun n _ => LinearMap.congr_fun
          (congrArg ModuleCat.Hom.hom ((G n).map_smul c (f.1 n))) (x.1 n)⟩)) }

end DescendLinear

section Cohomology

attribute [local instance] MatrixRealisation.smooth_latticeAmbient

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H] {L : Type u}
  [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L] (ρ : MatrixRealisation k H)
  (P : HopfAlgebra.BorelTorus k H L)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))

/-- **Cohomology on the Satake category is additive.** -/
theorem additive_cohomology : (ρ.cohomology P γ).Additive :=
  letI := fun n => additive_totalPointPushforward (ρ.latticeAmbient n k)
  letI := additive_descend (R := k) (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
    (fun n => totalPointPushforward (ρ.latticeAmbient n k)) (ρ.levelTransition γ)
  inferInstanceAs (((ρ.IsSatakeSystem P).ι ⋙ _).Additive)

/-- **Cohomology on the Satake category is linear.** -/
theorem linear_cohomology :
    letI := additive_cohomology ρ P γ
    Functor.Linear k (ρ.cohomology P γ) :=
  letI := fun n => additive_totalPointPushforward (ρ.latticeAmbient n k)
  letI := fun n => linear_totalPointPushforward (ρ.latticeAmbient n k)
  letI := additive_descend (R := k) (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
    (fun n => totalPointPushforward (ρ.latticeAmbient n k)) (ρ.levelTransition γ)
  letI := linear_descend (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
    (fun n => totalPointPushforward (ρ.latticeAmbient n k)) (ρ.levelTransition γ)
  inferInstanceAs (Functor.Linear k ((ρ.IsSatakeSystem P).ι ⋙ _))

end Cohomology

end SatakePackage.LanglandsSatake

end
