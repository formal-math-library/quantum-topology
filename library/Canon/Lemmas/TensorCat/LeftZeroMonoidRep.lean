/-
A monoid with two left zero idempotents and a uniserial representation of it.
-/
import Canon.Lemmas.TensorCat.CyclicTwoRep
import Canon.Lemmas.TensorCat.MonoidRep
import Canon.Lemmas.TensorCat.VecFusion
import Canon.TensorCat.Basic

/-!
# A functor all whose values have the same top and the same socle

Let `LeftZeroPair` be the monoid `{1, p, q}` with `x * y = x` for `x, y ∈ {p, q}`.  On
`V × V` let `p (x, y) = (x, 0)` and `q (x, y) = (x, x)`.  This is a functor `LeftZeroPair.plane`
from vector spaces to representations of the monoid.  The representation `V × V` has the
subrepresentation `0 × V`, on which `p` and `q` act by zero, with quotient `V`, on which they
act as the identity.  So the trivial representation is a quotient of the value at the ground
field and embeds in no value, and the representation killed by `p` and `q` embeds in that value
and is a quotient of no value.

This file supplies models for tests.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

noncomputable section

namespace TensorCat

/-- The monoid with a unit and two elements `p`, `q` such that `x * y = x` for both. -/
inductive LeftZeroPair : Type
  | one
  | p
  | q

namespace LeftZeroPair

/-- The product: `1` is neutral and any other element absorbs what follows it. -/
instance : Monoid LeftZeroPair where
  one := one
  mul a b := match a with
    | one => b
    | x => x
  mul_assoc a b c := by cases a <;> rfl
  one_mul a := rfl
  mul_one a := by cases a <;> rfl

variable (k : Type) [Field k]

/-- The action on `V × V`: `p (x, y) = (x, 0)` and `q (x, y) = (x, x)`. -/
def planeAct (V : Type) [AddCommGroup V] [Module k V] :
    LeftZeroPair →* Module.End k (V × V) where
  toFun
    | one => 1
    | p => (LinearMap.fst k V V).prod 0
    | q => (LinearMap.fst k V V).prod (LinearMap.fst k V V)
  map_one' := rfl
  map_mul' a b := by
    cases a <;> cases b <;> rfl

/-- The functor `V ↦ V × V` from vector spaces to representations of `LeftZeroPair`. -/
def plane : FGModuleCat.{0} k ⥤ FDRep k LeftZeroPair where
  obj V := FDRep.of (planeAct k V)
  map {V W} f :=
    { hom := FGModuleCat.ofHom (f.hom.hom.prodMap f.hom.hom)
      comm := fun g => by
        apply FGModuleCat.hom_ext
        refine LinearMap.ext fun z => ?_
        obtain ⟨x, y⟩ := z
        cases g
        · rfl
        · exact Prod.ext rfl (map_zero f.hom.hom)
        · rfl }

instance plane_additive : (plane k).Additive where
  map_add := rfl

/-- The character which sends `p` and `q` to zero. -/
def killChar : LeftZeroPair →* Module.End k k where
  toFun
    | one => 1
    | _ => 0
  map_one' := rfl
  map_mul' a b := by cases a <;> cases b <;> simp

/-- The one-dimensional representation killed by `p` and `q`. -/
def killed : FDRep k LeftZeroPair := FDRep.of (killChar k)

/-- The representations of the monoid are a locally finite category. -/
theorem isLocallyFinite : IsLocallyFinite k (FDRep k LeftZeroPair) where
  abelian := ⟨inferInstance, rfl⟩
  finite_hom _ _ := inferInstance
  hasFiniteLength :=
    fdRep_induction_simple_extension k LeftZeroPair HasFiniteLength.zero HasFiniteLength.step

/-- The representation killed by `p` and `q` is simple. -/
theorem simple_killed : Simple (killed k) :=
  fdRep_simple_of_simple_forget _
    (fgModuleCat_simple_of_finrank_eq_one (Module.finrank_self k))

variable {k}

/-- A vector of `V × V` fixed by `p` and `q` is zero. -/
theorem eq_zero_of_fixed {V : FGModuleCat.{0} k} (z : V.obj × V.obj)
    (hp : planeAct k V p z = z) (hq : planeAct k V q z = z) : z = 0 := by
  obtain ⟨x, y⟩ := z
  have h1 : (x, (0 : V.obj)) = (x, y) := hp
  have h2 : (x, x) = (x, y) := hq
  have hy : (0 : V.obj) = y := congrArg Prod.snd h1
  have hx : x = y := congrArg Prod.snd h2
  rw [hx, ← hy]; rfl

/-- No morphism from the trivial representation to a value of the functor is a
monomorphism. -/
theorem not_mono_unit (V : FGModuleCat.{0} k)
    (f : 𝟙_ (FDRep k LeftZeroPair) ⟶ (plane k).obj V) : ¬ Mono f := by
  intro h
  have hfix : ∀ g, planeAct k V g (f.hom.hom.hom (1 : k)) = f.hom.hom.hom (1 : k) := fun g =>
    (fdRep_hom_comm_apply f g (1 : k)).symm
  have h1 : f.hom.hom.hom (1 : k) = 0 := eq_zero_of_fixed _ (hfix p) (hfix q)
  have h0 : f = 0 := by
    apply Action.Hom.ext
    apply FGModuleCat.hom_ext
    exact LinearMap.ext_ring h1
  have := fdRep_simple_unit k LeftZeroPair
  have h2 : 𝟙 (𝟙_ (FDRep k LeftZeroPair)) ≫ f = 0 ≫ f := by rw [h0, comp_zero, comp_zero]
  exact id_nonzero _ ((cancel_mono f).mp h2)

/-- No morphism from a value of the functor to the representation killed by `p` and `q` is
an epimorphism. -/
theorem not_epi_killed (V : FGModuleCat.{0} k) (f : (plane k).obj V ⟶ killed k) : ¬ Epi f := by
  intro h
  have hp : ∀ z : V.obj × V.obj, f.hom.hom.hom (planeAct k V p z) = (0 : k) := fun z =>
    fdRep_hom_comm_apply f p z
  have hq : ∀ z : V.obj × V.obj, f.hom.hom.hom (planeAct k V q z) = (0 : k) := fun z =>
    fdRep_hom_comm_apply f q z
  obtain ⟨⟨x, y⟩, hz⟩ := fdRep_hom_surjective_of_epi f (1 : k)
  have h1 : f.hom.hom.hom ((x, 0) : V.obj × V.obj) = (0 : k) := hp (x, y)
  have h2 : f.hom.hom.hom ((y, y) : V.obj × V.obj) = (0 : k) := hq (y, y)
  have h3 : f.hom.hom.hom ((y, 0) : V.obj × V.obj) = (0 : k) := hp (y, y)
  have e : ((x, y) : V.obj × V.obj) = (x, 0) + ((y, y) - (y, 0)) := by ext <;> simp
  let φ : V.obj × V.obj →ₗ[k] k := f.hom.hom.hom
  have g1 : φ (x, 0) = 0 := h1
  have g2 : φ (y, y) = 0 := h2
  have g3 : φ (y, 0) = 0 := h3
  have gz : φ (x, y) = 1 := hz
  rw [e, map_add, map_sub, g1, g2, g3, sub_zero, add_zero] at gz
  exact zero_ne_one gz

/-- Every simple representation is a quotient of a subrepresentation of the value of the
functor at the ground field. -/
theorem exists_subquotient (S : FDRep k LeftZeroPair) [Simple S] :
    ∃ (B : FDRep k LeftZeroPair) (i : B ⟶ (plane k).obj (FGModuleCat.of k k)) (r : B ⟶ S),
      Mono i ∧ Epi r := by
  by_cases hK : ∃ v : S, v ≠ 0 ∧ S.ρ p v = 0
  · obtain ⟨v, hv, hvp⟩ := hK
    have hvq : S.ρ q v = 0 := by
      have e : S.ρ q v = S.ρ q (S.ρ p v) := by rw [← Module.End.mul_apply, ← map_mul]; rfl
      rw [e, hvp, map_zero]
    let i : killed k ⟶ (plane k).obj (FGModuleCat.of k k) :=
      { hom := FGModuleCat.ofHom (LinearMap.inr k k k)
        comm := fun g => by
          apply FGModuleCat.hom_ext
          refine LinearMap.ext_ring ?_
          cases g <;> rfl }
    let r : killed k ⟶ S :=
      { hom := FGModuleCat.ofHom (LinearMap.toSpanSingleton k S v)
        comm := fun g => by
          apply FGModuleCat.hom_ext
          refine LinearMap.ext_ring ?_
          cases g
          · exact (DFunLike.congr_fun (map_one S.ρ) _).symm
          · show LinearMap.toSpanSingleton k S v (0 : k) = S.ρ p (LinearMap.toSpanSingleton k S v 1)
            simp [hvp]
          · show LinearMap.toSpanSingleton k S v (0 : k) = S.ρ q (LinearMap.toSpanSingleton k S v 1)
            simp [hvq] }
    have hr : r ≠ 0 := fun h => hv <| by
      have := congrArg (fun φ : killed k ⟶ S => φ.hom.hom.hom (1 : k)) h
      exact (one_smul k v).symm.trans this
    have hinj : Function.Injective (LinearMap.inr k k k) := LinearMap.inr_injective
    have hi : Mono i.hom := ConcreteCategory.mono_of_injective _ hinj
    exact ⟨killed k, i, r, (Action.forget _ _).mono_of_mono_map hi, epi_of_nonzero_to_simple hr⟩
  · push Not at hK
    have inj : Function.Injective (S.ρ p) :=
      (injective_iff_map_eq_zero _).2 fun v hv => by_contra fun hne => hK v hne hv
    have idp : ∀ w, S.ρ p w = w := fun w => inj <| by
      rw [← Module.End.mul_apply, ← map_mul]; rfl
    have idq : ∀ w, S.ρ q w = w := fun w => inj <| by
      rw [← Module.End.mul_apply, ← map_mul]; rfl
    have fixed : ∀ g w, S.ρ g w = w := fun g w => by
      cases g
      · exact DFunLike.congr_fun (map_one S.ρ) w
      · exact idp w
      · exact idq w
    obtain ⟨v, hv⟩ : ∃ v : S, v ≠ 0 := by
      by_contra hall
      push Not at hall
      refine id_nonzero S (Action.Hom.ext (FGModuleCat.hom_ext (LinearMap.ext fun w => ?_)))
      exact (hall _).trans (hall _).symm
    let f : (plane k).obj (FGModuleCat.of k k) ⟶ S :=
      { hom := FGModuleCat.ofHom ((LinearMap.toSpanSingleton k S v).comp (LinearMap.fst k k k))
        comm := fun g => by
          apply FGModuleCat.hom_ext
          refine LinearMap.ext fun z => ?_
          show LinearMap.toSpanSingleton k S v (planeAct k k g z).1 =
            S.ρ g (LinearMap.toSpanSingleton k S v z.1)
          rw [fixed]
          cases g <;> rfl }
    have hf : f ≠ 0 := fun h => hv <| by
      have := congrArg (fun φ : (plane k).obj (FGModuleCat.of k k) ⟶ S =>
        φ.hom.hom.hom ((1, 0) : k × k)) h
      exact (one_smul k v).symm.trans this
    exact ⟨_, 𝟙 _, f, inferInstance, epi_of_nonzero_to_simple hf⟩

end LeftZeroPair

end TensorCat
