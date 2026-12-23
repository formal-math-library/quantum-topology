/-
The 2-category of 2-vector spaces is a linear 2-category with zero 1-morphisms.
-/
import Canon.CategoryTheory.Bicategory.Linear.Basic
import Canon.Lemmas.TwoVectorSpace.SimpleObject

/-!
# 2-vector spaces form a linear 2-category with zero 1-morphisms

The 2-category of 2-vector spaces of Kapranov and Voevodsky is a linear 2-category: composition
is linear on 2-morphisms, and a 2-morphism is determined by its component at the regular module,
every module over `kⁿ` being a sum of retracts of the regular one, so the spaces of 2-morphisms
are finite-dimensional.  Its categories of 1-morphisms have zero objects, the 1-morphisms of the
zero matrices.

## Main results

* `KV2Vect.locallyLinear`: the spaces of 2-morphisms are finite-dimensional and composition is
  linear.
* `KV2Vect.locallyPointed`: the categories of 1-morphisms have zero objects.
-/

open CategoryTheory Limits

universe u

namespace KV2Vect

variable {k : Type u} [Field k]

open ModuleCat in
/-- The identity of a module over `kⁿ` is a finite sum of maps that factor through the regular
module. -/
theorem exists_sum_regular_eq_id (X : KV2Vect k) (V : X.Carrier) :
    ∃ (d : ℕ) (p : Fin d → (V ⟶ X.regular)) (q : Fin d → (X.regular ⟶ V)),
      ∑ l, p l ≫ q l = 𝟙 V := by
  classical
  have := finite_carrier X V
  let b := Module.finBasis k V
  have hcomm : ∀ (c : k) (a : Fin X.rank → k) (v : V), a • (c • v) = c • (a • v) := fun c a v =>
    smul_comm a c v
  refine ⟨Module.finrank k V, fun l => FGModuleCat.ofHom
    { toFun := fun v i => b.coord l ((Pi.single i (1 : k) : Fin X.rank → k) • v)
      map_add' := fun v w => funext fun i => by simp [smul_add]
      map_smul' := fun a v => funext fun i => ?_ },
    fun l => ofRegular V (b l), ?_⟩
  · have h1 : (Pi.single i (1 : k) : Fin X.rank → k) * a =
        a i • (Pi.single i (1 : k) : Fin X.rank → k) := by
      funext j
      by_cases h : j = i
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    rw [← mul_smul, h1, smul_assoc, map_smul]
    rfl
  · ext v
    rw [sum_hom_apply]
    show ∑ l, (fun i => b.coord l ((Pi.single i (1 : k) : Fin X.rank → k) • v)) • b l = v
    have h : ∀ l, (fun i => b.coord l ((Pi.single i (1 : k) : Fin X.rank → k) • v)) • b l =
        ∑ i, (Pi.single i (1 : k) : Fin X.rank → k) •
          (b.coord l ((Pi.single i (1 : k) : Fin X.rank → k) • v) • b l) := fun l => by
      conv_lhs => rw [← Finset.univ_sum_single
        (fun i => b.coord l ((Pi.single i (1 : k) : Fin X.rank → k) • v))]
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hcomm, ← smul_assoc]
      congr 1
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    simp only [h]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum]
    have hb : ∀ w : V, ∑ l, b.coord l w • b l = w := b.sum_repr
    simp only [hb, ← mul_smul, ← Pi.single_mul, mul_one]
    rw [← Finset.sum_smul, Finset.univ_sum_single, ← Pi.one_def, one_smul]

/-- A 2-morphism is determined by its component at the regular module. -/
theorem hom_ext_app_regular {X Y : KV2Vect k} {F G : X ⟶ Y} {η θ : F ⟶ G}
    (h : NatTrans.app (F := F.functor) (G := G.functor) η X.regular =
      NatTrans.app (F := F.functor) (G := G.functor) θ X.regular) : η = θ := by
  refine NatTrans.ext (F := F.functor) (G := G.functor) (funext fun V => ?_)
  obtain ⟨d, p, q, hpq⟩ := exists_sum_regular_eq_id X V
  have key : ∀ σ : F.functor ⟶ G.functor,
      σ.app V = ∑ l, F.functor.map (p l) ≫ σ.app X.regular ≫ G.functor.map (q l) := fun σ => by
    calc σ.app V = F.functor.map (𝟙 V) ≫ σ.app V := by
          rw [F.functor.map_id, Category.id_comp]
      _ = _ := by
          rw [← hpq, Functor.map_sum, Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [F.functor.map_comp, Category.assoc, σ.naturality]
  exact (key η).trans ((congrArg (fun x => ∑ l, F.functor.map (p l) ≫ x ≫
    G.functor.map (q l)) h).trans (key θ).symm)

open ModuleCat in
/-- The 2-category of 2-vector spaces is a linear 2-category: composition is linear on
2-morphisms and the spaces of 2-morphisms are finite-dimensional. -/
theorem locallyLinear : Bicategory.LocallyLinear k (KV2Vect k) where
  homFinite X Y := ⟨fun F G => by
    have := finite_carrier Y (F.functor.obj X.regular)
    have := finite_carrier Y (G.functor.obj X.regular)
    let f : (F ⟶ G) →ₗ[k] (F.functor.obj X.regular →ₗ[k] G.functor.obj X.regular) :=
      { toFun := fun η =>
          (NatTrans.app (F := F.functor) (G := G.functor) η X.regular).hom.hom.restrictScalars k
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact FiniteDimensional.of_injective f fun η θ h => hom_ext_app_regular
      (FGModuleCat.hom_ext (LinearMap.restrictScalars_injective k h))⟩
  whiskerLeft_add := whiskerLeft_add
  whiskerLeft_smul _ _ _ _ _ := rfl
  add_whiskerRight := add_whiskerRight
  smul_whiskerRight {_ _ _ f g} _ _ h :=
    NatTrans.ext (F := (f ≫ h).functor) (G := (g ≫ h).functor)
      (funext fun _ => h.functor.map_smul _ _)

/-- Each category of 1-morphisms of the 2-category of 2-vector spaces has a zero object: the
1-morphism of the zero matrix. -/
theorem locallyPointed : Bicategory.LocallyPointed (KV2Vect k) :=
  ⟨fun X Y => ⟨⟨ofMatrix fun _ _ => FGModuleCat.of k PUnit,
    isZero_of_forall_isZero_obj _ fun V => isZero_of_finrank_component_eq_zero Y _ fun j => by
      rw [finrank_component_ofMatrix]
      exact Finset.sum_eq_zero fun i _ => by
        rw [Module.finrank_zero_of_subsingleton (M := FGModuleCat.of k PUnit), mul_zero]⟩⟩⟩

end KV2Vect
