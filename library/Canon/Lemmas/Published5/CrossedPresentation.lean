/-
Crossed homomorphisms of a presented group and linear maps out of its Alexander module.
-/
import Canon.Lemmas.Alexander.CrossedHom
import Canon.Lemmas.Alexander.FoxCalculus
import Mathlib.GroupTheory.PresentedGroup

/-!
# Crossed homomorphisms of a presented group

Let `A` be a module over the Laurent polynomials `ℤ[T;T⁻¹]` and `ψ` a homomorphism from a free
group to the infinite cyclic group.  A crossed homomorphism from the free group to `A` over `ψ` is
determined by its values on the generators, through the Fox derivatives
(`Published5.crossedHom_eq_sum_laurentRow`).  One that vanishes on the relators of a presentation
of a group `G`, and on a word `w` that a homomorphism `φ` of `G` onto the infinite cyclic group
sends to the generator, comes from a linear map out of the Alexander module of `(G, φ)`
(`Published5.exists_linearMap_crossClass_eq`).
-/

open LaurentPolynomial

namespace Published5

variable {A : Type*} [AddCommGroup A] [Module ℤ[T;T⁻¹] A]

/-- A crossed homomorphism over `ψ` from a free group to a module over the Laurent polynomials is
determined by its values on the generators, through the Fox derivatives read along `ψ`. -/
theorem crossedHom_eq_sum_laurentRow {α : Type*} [Fintype α] [DecidableEq α]
    (ψ : FreeGroup α →* Multiplicative ℤ) (c : FreeGroup α → A)
    (hc : ∀ u v, c (u * v) = c u + (T (ψ u).toAdd : ℤ[T;T⁻¹]) • c v) (f : FreeGroup α) :
    c f = ∑ j, Alexander.laurentRow ψ f j • c (FreeGroup.of j) := by
  let : Module (MonoidAlgebra ℤ (FreeGroup α)) A := Module.compHom A (Alexander.groupRingHom ψ)
  refine FreeGroup.crossedHom_eq_sum_foxDerivative c (fun u v => ?_) f
  rw [hc, ← Alexander.groupRingHom_of]
  rfl

/-- A crossed homomorphism `c` from a free group, which vanishes on the relators of a group `G` and
on a word `w` that `φ` sends to the generator of the infinite cyclic group, factors through a
linear map out of the Alexander module of `(G, φ)`: the class of `f * w ^ (-φ f)` goes to `c f`. -/
theorem exists_linearMap_crossClass_eq {α ι G : Type*} [Group G] {r : ι → FreeGroup α}
    (e : PresentedGroup (Set.range r) ≃* G) (φ : G →* Multiplicative ℤ)
    (hφ : Function.Surjective φ) {w : FreeGroup α}
    (hw : φ (e (PresentedGroup.mk _ w)) = Multiplicative.ofAdd 1) (c : FreeGroup α → A)
    (hc : ∀ u v, c (u * v) =
      c u + (T (φ (e (PresentedGroup.mk _ u))).toAdd : ℤ[T;T⁻¹]) • c v)
    (hr : ∀ i, c (r i) = 0) (hcw : c w = 0) :
    ∃ L : Alexander.Module φ hφ →ₗ[ℤ[T;T⁻¹]] A, ∀ f,
      L (Alexander.crossClass φ hφ _ hw (e (PresentedGroup.mk _ f))) = c f := by
  -- the crossed homomorphism descends to the presented group
  let s := Alexander.semiHom (φ.comp (e.toMonoidHom.comp (PresentedGroup.mk (Set.range r)))) c hc
  have hs : ∀ q ∈ Set.range r, FreeGroup.lift (fun a => s (FreeGroup.of a)) q = 1 := by
    rintro q ⟨i, rfl⟩
    have h1 : FreeGroup.lift (fun a => s (FreeGroup.of a)) = s := by
      ext a : 1
      simp
    rw [h1]
    refine SemidirectProduct.ext ?_ ?_
    · change Multiplicative.ofAdd (c (r i)) = 1
      rw [hr]
      rfl
    · change φ (e (PresentedGroup.mk _ (r i))) = 1
      rw [PresentedGroup.one_of_mem (Set.mem_range_self i), map_one, map_one]
  let S : G →* Multiplicative A ⋊[Alexander.tAut A] Multiplicative ℤ :=
    (PresentedGroup.toGroup hs).comp e.symm.toMonoidHom
  have hS : ∀ f, S (e (PresentedGroup.mk _ f)) = s f := by
    have h1 : (S.comp e.toMonoidHom).comp (PresentedGroup.mk (Set.range r)) = s := by
      ext a : 1
      change PresentedGroup.toGroup hs (e.symm (e (PresentedGroup.of a))) = _
      rw [e.symm_apply_apply, PresentedGroup.toGroup.of]
    exact fun f => DFunLike.congr_fun h1 f
  have hright : ∀ g, (S g).right = φ g := by
    intro g
    obtain ⟨p, rfl⟩ := e.surjective g
    obtain ⟨f, rfl⟩ := PresentedGroup.mk_surjective _ p
    rw [hS]
    rfl
  -- its restriction to the kernel
  let F : φ.ker →* Multiplicative A :=
    { toFun := fun k => (S k).left
      map_one' := by rw [OneMemClass.coe_one, map_one, SemidirectProduct.one_left]
      map_mul' := fun k l => by
        rw [Subgroup.coe_mul, map_mul, SemidirectProduct.mul_left, hright, MonoidHom.mem_ker.1 k.2,
          map_one, MulAut.one_apply] }
  refine ⟨Alexander.Module.liftLinear φ hφ F fun g k => ?_, fun f => ?_⟩
  · change ((S (g * k * g⁻¹)).left).toAdd = _
    rw [map_mul, map_mul, map_inv, Alexander.semi_conj_left _ _
      ((hright k).trans (MonoidHom.mem_ker.1 k.2)), hright]
    rfl
  · have hwS : S (e (PresentedGroup.mk _ w)) =
        SemidirectProduct.inr (Multiplicative.ofAdd 1) := by
      rw [hS]
      refine SemidirectProduct.ext ?_ hw
      change Multiplicative.ofAdd (c w) = 1
      rw [hcw]
      rfl
    change ((S (e (PresentedGroup.mk _ f) * (e (PresentedGroup.mk _ w)) ^ _)).left).toAdd = _
    rw [map_mul, map_zpow, hwS, ← map_zpow, SemidirectProduct.mul_left, SemidirectProduct.left_inr,
      map_one, mul_one, hS]
    rfl

end Published5
