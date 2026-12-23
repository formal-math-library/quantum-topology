/-
The formal character of an indecomposable tilting module of the Weyl alcove.
-/
import Canon.Lemmas.Tilting.Linkage.CentralOperator
import Canon.Lemmas.Tilting.General.WeylWeights
import Canon.Lemmas.Tilting.General.WeylNontrivial
import Canon.Lemmas.Tilting.General.Indecomposable
import Canon.Lemmas.Tilting.General.SimpleWeyl
import Canon.Lemmas.Tilting.Linkage.Principle
import Canon.Lemmas.Tilting.Character.Weyl
import Canon.Lemmas.Tilting.TiltingIso
import Canon.Lemmas.Tilting.Spherical

/-!
# The tilting modules of the alcove

Let `C` be a Cartan datum of finite type, `k` a field of characteristic zero, `s` a unit of `k`
and `ζ = s ^ D` the value of the parameter, `D` the index of the datum.  Let `x` be a dominant
weight whose Weyl module `Δ(x)` at `ζ` is a simple module and a tilting module, as it is for
the weights of the Weyl alcove.

* `Tilting.isIndecomposableTilting_weylObj_of_isSimple`: the object `Tilting.weylObj` of the
  category of finite-dimensional representations, the Weyl module `Δ(x)` in coordinates, is an
  indecomposable tilting module of highest weight `x`.
* `Tilting.character_of_isIndecomposableTilting_of_isSimple`: every indecomposable tilting
  module of highest weight `x` has the Weyl character of `x` as its formal character, since
  it is isomorphic to `Δ(x)`.
* `Tilting.character_of_isIndecomposableTilting_of_mem_alcove`: over `ℂ`, for the datum of a
  simple Lie algebra, the formal character of an indecomposable tilting module whose highest
  weight `x` lies in the Weyl alcove is the Weyl character of `x`.
-/

universe u

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [Algebra ℚ k] (s : kˣ)

/-- A Weyl module of dominant highest weight `x` that is a simple module and a tilting module
is, as an object of the category of finite-dimensional representations, an indecomposable
tilting module of highest weight `x`. -/
theorem isIndecomposableTilting_weylObj_of_isSimple (hC : C.IsFiniteType) {x : I → ℤ}
    (hx : C.IsDominant x)
    (ht : IsTilting C k (s ^ C.index) (WeylModule C k (s ^ C.index) x))
    (h : ∀ N : Submodule (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))
      (WeylModule C k (s ^ C.index) x), N = ⊥ ∨ N = ⊤) :
    IsIndecomposableTilting C (s ^ C.index) x (weylObj C s hC hx) := by
  have hrep := isRepHom_weylObjEquiv C s hC hx
  have hv0 := WeylModule.highestWeightVector_ne_zero_of_isDominant C (s ^ C.index) hC hx
  have hvmem := WeylModule.highestWeightVector_mem_weightSpace C k (s ^ C.index) x
  have htW : isTilting C (s ^ C.index) (weylObj C s hC hx) := by
    let _ : Module (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))
        (weylObj C s hC hx).V := Module.compHom _ (weylObj C s hC hx).ρ.toRingHom
    exact ⟨isTypeOne_weylObj C s hC hx,
      HasFiltration.of_linearEquiv (hrep.toLinearEquiv (weylObjEquiv C s hC hx)) ht.1,
      HasFiltration.of_linearEquiv (hrep.toLinearEquiv (weylObjEquiv C s hC hx)) ht.2⟩
  refine ⟨htW, ⟨?_, fun e he => ?_⟩, ?_, fun y hy => ?_⟩
  · have : Nontrivial (WeylModule C k (s ^ C.index) x) := nontrivial_of_ne _ 0 hv0
    exact (weylObjEquiv C s hC hx).injective.nontrivial
  · -- the kernel of the endomorphism, as a submodule of the Weyl module
    let N : Submodule (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))
        (WeylModule C k (s ^ C.index) x) :=
      { carrier := {v | e.1 (weylObjEquiv C s hC hx v) = 0}
        add_mem' := fun {a b} (ha : e.1 (weylObjEquiv C s hC hx a) = 0)
            (hb : e.1 (weylObjEquiv C s hC hx b) = 0) => by
          change e.1 (weylObjEquiv C s hC hx (a + b)) = 0
          rw [map_add, map_add, ha, hb, add_zero]
        zero_mem' := by
          change e.1 (weylObjEquiv C s hC hx 0) = 0
          rw [map_zero, map_zero]
        smul_mem' := fun u v (hv : e.1 (weylObjEquiv C s hC hx v) = 0) => by
          change e.1 (weylObjEquiv C s hC hx (WeylModule.action C k (s ^ C.index) x u v)) = 0
          rw [← LinearEquiv.coe_coe, hrep.apply, e.2.apply, LinearEquiv.coe_coe, hv, map_zero] }
    have hee : ∀ w, e.1 (e.1 w) = e.1 w := fun w =>
      LinearMap.congr_fun (congrArg Subtype.val he) w
    rcases h N with hN | hN
    · right
      refine Hopf.FDRep.hom_ext (LinearMap.ext fun w => ?_)
      have hw : (weylObjEquiv C s hC hx).symm (e.1 w - w) ∈ N := by
        change e.1 (weylObjEquiv C s hC hx ((weylObjEquiv C s hC hx).symm (e.1 w - w))) = 0
        rw [LinearEquiv.apply_symm_apply, map_sub, hee, sub_self]
      rw [hN, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff, sub_eq_zero] at hw
      exact hw
    · left
      refine Hopf.FDRep.hom_ext (LinearMap.ext fun w => ?_)
      have hw : e.1 (weylObjEquiv C s hC hx ((weylObjEquiv C s hC hx).symm w)) = 0 :=
        show (weylObjEquiv C s hC hx).symm w ∈ N from hN ▸ Submodule.mem_top
      rw [LinearEquiv.apply_symm_apply] at hw
      exact hw
  · refine (Submodule.ne_bot_iff _).2 ⟨weylObjEquiv C s hC hx
      (WeylModule.highestWeightVector C k (s ^ C.index) x), ?_, fun h0 => hv0 ?_⟩
    · exact RestrictedUq.map_weightSpace_le hrep x ⟨_, hvmem, rfl⟩
    · exact (weylObjEquiv C s hC hx).map_eq_zero_iff.mp h0
  · refine WeylModule.sub_mem_closure_of_weightSpace_ne_bot C (s ^ C.index) fun h0 => hy ?_
    rw [← map_weightSpace_weylObjEquiv C s hC hx y, h0, Submodule.map_bot]

/-- The formal character of an indecomposable tilting module of dominant highest weight `x`
is the Weyl character of `x` when the Weyl module of `x` is a simple module and a tilting
module: the module is then isomorphic to the Weyl module. -/
theorem character_of_isIndecomposableTilting_of_isSimple (hC : C.IsFiniteType) {x : I → ℤ}
    (hx : C.IsDominant x)
    (ht : IsTilting C k (s ^ C.index) (WeylModule C k (s ^ C.index) x))
    (h : ∀ N : Submodule (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))
      (WeylModule C k (s ^ C.index) x), N = ⊥ ∨ N = ⊤)
    {T : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))}
    (hT : IsIndecomposableTilting C (s ^ C.index) x T) :
    RestrictedUq.character T.ρ = C.weylCharacter x := by
  obtain ⟨i⟩ := nonempty_iso_of_isIndecomposableTilting_of_isFiniteType C (s ^ C.index) hC hT
    (isIndecomposableTilting_weylObj_of_isSimple C s hC hx ht h)
  rw [RestrictedUq.character_eq_of_isRepHom (Hopf.FDRep.linearEquivOfIso i)
      (Hopf.FDRep.isRepHom_linearEquivOfIso i),
    ← RestrictedUq.character_eq_of_isRepHom (weylObjEquiv C s hC hx)
      (isRepHom_weylObjEquiv C s hC hx)]
  exact character_weylModule C (s ^ C.index) hC hx

/-- **The tilting modules of the alcove.**  The formal character of an indecomposable tilting
module whose highest weight `x` lies in the Weyl alcove is the Weyl character of `x`: the Weyl
module of `x` is simple by the linkage principle, hence tilting, hence isomorphic to the
module. -/
theorem character_of_isIndecomposableTilting_of_mem_alcove (hC : C.IsSimple) (ζ : ℂˣ)
    {x : I → ℤ} (hx : x ∈ C.alcove (orderOf (ζ ^ 2)))
    {T : Hopf.FDRep ℂ (RestrictedUq (RootDatum.rootLattice C) ℂ ζ)}
    (hT : IsIndecomposableTilting C ζ x T) :
    RestrictedUq.character T.ρ = C.weylCharacter x := by
  obtain ⟨s, rfl⟩ := exists_zpow_index_eq C hC.1 ζ
  have hxd : C.IsDominant x := C.isDominant_of_mem_alcove hx
  have hsimple := eq_bot_or_eq_top_of_mem_alcove C s hC hx
  exact character_of_isIndecomposableTilting_of_isSimple C s hC.1 hxd
    (isTilting_weylModule_of_isSimple C (s ^ C.index) hC.1 hxd hsimple) hsimple hT

end Tilting
