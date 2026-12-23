/-
Transparent tilting modules of the alcove at a root of unity.
-/
import Canon.Lemmas.TensorCat.NegligibleTransparent
import Canon.Lemmas.Tilting.General.Existence
import Canon.Lemmas.Tilting.General.HighestWeight
import Canon.Lemmas.Tilting.General.SimpleWeyl
import Canon.Lemmas.Tilting.Linkage.Principle
import Canon.Lemmas.Tilting.Modular.Alcove
import Canon.Lemmas.Tilting.Modular.DoubleBraidingTrace
import Canon.Lemmas.Tilting.Modular.RootOfUnity
import Canon.Lemmas.Tilting.Modular.Separation
import Canon.Lemmas.Tilting.SphericalClass
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Transparent tilting modules of the alcove

Let `C` be a simple Cartan datum with lacing number `d` and index `D`, let `κ` be at least the
dual Coxeter number and `s = exp(πi/(dκD))`.  The tilting modules of the restricted quantum group
at `s ^ D`, braided by the R-matrix, form a spherical category, and the simple objects of its
quotient by the negligible morphisms are the classes of the indecomposable tilting modules whose
highest weights lie in the Weyl alcove.  This file shows that the class of such a module `T` of
highest weight `x` is transparent, a member of the Müger centre of the quotient, only if `x = 0`.

## Main statements

* `Tilting.exists_eq_smul_id_weylObj`: Schur's lemma for a Weyl module that is a simple module,
  over an algebraically closed field.
* `Tilting.isIndecomposableTilting_weylObj`: a Weyl module of dominant highest weight that is a
  simple module is an indecomposable tilting module of that highest weight.
* `Tilting.eq_zero_of_mugerCenter_quotient`: the highest weight of a transparent indecomposable
  tilting module of the alcove is `0`.

## The argument

The Weyl module of a weight `x` of the alcove is a simple module, by the linkage principle, so
it is the indecomposable tilting module `T` of highest weight `x`, and the endomorphisms of `T`
are scalars.  The trace of the double braiding of `T` and a tilting module `Y` is then the value
`χ_Y(x)` of the character of `Y` at `x` times the dimension of `T`.  If the class of `T` is
transparent, this trace is also the dimension of `T ⊗ Y`, the dimension of `T` times
`χ_Y(0)`; and the dimension of `T` is not zero, as the class of `T` is simple.  So the characters
of all tilting modules take the same value at `x` and at `0`.  Every dominant weight is the
highest weight of an indecomposable tilting module, whose character is that of the Weyl module
plus characters of Weyl modules of lower highest weights; so the characters of all Weyl modules
of dominant highest weight take the same value at `x` and at `0` as well.  Then the sums over
the orbits of the Weyl group agree, `x` and `0` are linked, and two linked weights of the alcove
are equal.
-/

universe u

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

section WeylObj

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  (s : kˣ)

/-- **Schur's lemma for a simple Weyl module.**  Over an algebraically closed field, if the Weyl
module of a dominant highest weight is a simple module, every endomorphism of it, as an object of
the category of finite-dimensional representations, is a scalar. -/
theorem exists_eq_smul_id_weylObj [IsAlgClosed k] (hC : C.IsFiniteType) {x : I → ℤ}
    (hx : C.IsDominant x)
    (h : ∀ N : Submodule (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))
      (WeylModule C k (s ^ C.index) x), N = ⊥ ∨ N = ⊤)
    (f : weylObj C s hC hx ⟶ weylObj C s hC hx) : ∃ c : k, f = c • 𝟙 (weylObj C s hC hx) := by
  have he := isRepHom_weylObjEquiv C s hC hx
  have hnt : Nontrivial (weylObj C s hC hx).V :=
    ⟨⟨weylObjEquiv C s hC hx (WeylModule.highestWeightVector C k (s ^ C.index) x), 0, fun h0 =>
      (weightSpace_weylModule_self C (s ^ C.index) hC hx).2
        ((weylObjEquiv C s hC hx).map_eq_zero_iff.mp h0)⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f.1
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  refine ⟨c, ?_⟩
  -- the eigenspace of `f`, as a submodule of the Weyl module
  let N : Submodule (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))
      (WeylModule C k (s ^ C.index) x) :=
    { carrier := {w | f.1 (weylObjEquiv C s hC hx w) = c • weylObjEquiv C s hC hx w}
      add_mem' := fun {a b} ha hb => by
        change f.1 (weylObjEquiv C s hC hx a) = c • weylObjEquiv C s hC hx a at ha
        change f.1 (weylObjEquiv C s hC hx b) = c • weylObjEquiv C s hC hx b at hb
        change f.1 (weylObjEquiv C s hC hx (a + b)) = c • weylObjEquiv C s hC hx (a + b)
        rw [map_add, map_add, ha, hb, smul_add]
      zero_mem' := by simp
      smul_mem' := fun a w hw => by
        change f.1 (weylObjEquiv C s hC hx w) = c • weylObjEquiv C s hC hx w at hw
        change f.1 (weylObjEquiv C s hC hx (a • w)) = c • weylObjEquiv C s hC hx (a • w)
        have h1 : weylObjEquiv C s hC hx (a • w) =
            (weylObj C s hC hx).ρ a (weylObjEquiv C s hC hx w) := he.apply a w
        rw [h1, f.2.apply a, hw, map_smul] }
  have hN : N ≠ ⊥ := by
    intro h0
    have hmem : (weylObjEquiv C s hC hx).symm v ∈ N := by
      change f.1 (weylObjEquiv C s hC hx ((weylObjEquiv C s hC hx).symm v)) =
        c • weylObjEquiv C s hC hx ((weylObjEquiv C s hC hx).symm v)
      rw [LinearEquiv.apply_symm_apply]
      exact hv.apply_eq_smul
    rw [h0, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at hmem
    exact hv.2 hmem
  have hN' : N = ⊤ := (h N).resolve_left hN
  refine Subtype.ext (LinearMap.ext fun u => ?_)
  have hu : (weylObjEquiv C s hC hx).symm u ∈ N := hN' ▸ Submodule.mem_top
  have hu' : f.1 (weylObjEquiv C s hC hx ((weylObjEquiv C s hC hx).symm u)) =
      c • weylObjEquiv C s hC hx ((weylObjEquiv C s hC hx).symm u) := hu
  rw [LinearEquiv.apply_symm_apply] at hu'
  exact hu'

/-- A Weyl module of dominant highest weight that is a simple module is, as an object of the
category of finite-dimensional representations over an algebraically closed field of
characteristic zero, an indecomposable tilting module of that highest weight. -/
theorem isIndecomposableTilting_weylObj [Algebra ℚ k] [IsAlgClosed k] (hC : C.IsFiniteType)
    {x : I → ℤ} (hx : C.IsDominant x)
    (h : ∀ N : Submodule (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))
      (WeylModule C k (s ^ C.index) x), N = ⊥ ∨ N = ⊤) :
    IsIndecomposableTilting C (s ^ C.index) x (weylObj C s hC hx) := by
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))
      (weylObj C s hC hx).V := Module.compHom _ (weylObj C s hC hx).ρ.toRingHom
  have he := isRepHom_weylObjEquiv C s hC hx
  have hhw := weightSpace_weylModule_self C (s ^ C.index) hC hx
  have hv0 : weylObjEquiv C s hC hx (WeylModule.highestWeightVector C k (s ^ C.index) x) ≠ 0 :=
    fun h0 => hhw.2 ((weylObjEquiv C s hC hx).map_eq_zero_iff.mp h0)
  have htilt := isTilting_weylModule_of_isSimple C (s ^ C.index) hC hx h
  refine ⟨⟨isTypeOne_weylObj C s hC hx, ?_, ?_⟩, ⟨⟨⟨_, 0, hv0⟩⟩, fun e hee => ?_⟩, ?_,
    fun y hy => ?_⟩
  · exact HasFiltration.of_linearEquiv (he.toLinearEquiv (weylObjEquiv C s hC hx)) htilt.1
  · exact HasFiltration.of_linearEquiv (he.toLinearEquiv (weylObjEquiv C s hC hx)) htilt.2
  · -- an idempotent scalar is `0` or `1`
    obtain ⟨c, rfl⟩ := exists_eq_smul_id_weylObj C s hC hx h e
    rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul] at hee
    have h1 : (c * c - c) • 𝟙 (weylObj C s hC hx) = 0 := by rw [sub_smul, hee, sub_self]
    rcases smul_eq_zero.mp h1 with h2 | h2
    · have h3 : c * (c - 1) = 0 := by rw [mul_sub, mul_one]; exact h2
      rcases mul_eq_zero.mp h3 with h4 | h4
      · left; rw [h4, zero_smul]
      · right; rw [sub_eq_zero.mp h4, one_smul]
    · left; rw [h2, smul_zero]
  · rw [← map_weightSpace_weylObjEquiv C s hC hx x, hhw.1]
    intro h0
    have hmem : weylObjEquiv C s hC hx (WeylModule.highestWeightVector C k (s ^ C.index) x) ∈
        (Submodule.span k {WeylModule.highestWeightVector C k (s ^ C.index) x}).map
          (weylObjEquiv C s hC hx).toLinearMap :=
      Submodule.mem_map_of_mem (Submodule.subset_span rfl)
    rw [h0, Submodule.mem_bot] at hmem
    exact hv0 hmem
  · refine sub_mem_closure_of_weightSpace_weylModule_ne_bot C (s ^ C.index) hC hx fun h0 => hy ?_
    rw [← map_weightSpace_weylObjEquiv C s hC hx y, h0, Submodule.map_bot]

end WeylObj

section Transparent

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- **A transparent tilting module of the alcove has highest weight `0`.**  At the root of unity
`s = exp(πi/(dκD))`, let the tilting modules, braided by the R-matrix, form a spherical category.
If the class, in the quotient by the negligible morphisms, of an indecomposable tilting module
whose highest weight `x` lies in the alcove is simple and lies in the Müger centre, then
`x = 0`. -/
theorem eq_zero_of_mugerCenter_quotient (hC : C.IsSimple) (κ : ℕ)
    (hκ : C.dualCoxeterNumber ≤ κ) (s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (C.lacingNumber * κ * C.index)))
    [Fact C.IsFiniteType]
    [Fact (∀ M, isTilting C (s ^ C.index) M → isTilting C (s ^ C.index) Mᘁ)]
    [(isTilting C (s ^ C.index)).IsMonoidal]
    [BraidedCategory (isTilting C (s ^ C.index)).FullSubcategory]
    (hsph : IsSpherical (isTilting C (s ^ C.index)).FullSubcategory) {w : List I}
    (hw : C.IsLongestWord w)
    (hβ : ∀ (X Y : (isTilting C (s ^ C.index)).FullSubcategory)
      (t : TensorProduct ℂ X.obj.V Y.obj.V),
      (β_ X Y).hom.hom t = RestrictedUq.braiding C s X.obj.ρ Y.obj.ρ w t)
    {x : I → ℤ} (hx : x ∈ C.alcove (C.lacingNumber * κ))
    (T : (isTilting C (s ^ C.index)).FullSubcategory)
    (hT : IsIndecomposableTilting C (s ^ C.index) x T.obj)
    (hsimple : Simple ((TensorIdeal.negligible ℂ
      (isTilting C (s ^ C.index)).FullSubcategory).quotientMonoidalFunctor.1.obj T))
    (hmu : TensorCat.mugerCenter
      (TensorIdeal.negligible ℂ (isTilting C (s ^ C.index)).FullSubcategory).Quotient
      ((TensorIdeal.negligible ℂ
        (isTilting C (s ^ C.index)).FullSubcategory).quotientMonoidalFunctor.1.obj T)) :
    x = 0 := by
  have hfin := hC.1
  have hord := orderOf_of_eq_exp C hC hκ hs
  have hpos := hC.lacingNumber_pos
  have halc : C.alcove (C.lacingNumber * κ) = C.alcoveLong κ := by
    rw [CartanDatum.alcove, if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hpos]
    rfl
  have hxdom : C.IsDominant x := by
    rw [halc] at hx
    exact hx.2.2.1
  -- the Weyl module of `x` is simple, and `T` is isomorphic to it
  have hx' : x ∈ C.alcove (orderOf ((s ^ C.index) ^ 2)) := by rw [hord.2]; exact hx
  have hWsimple := eq_bot_or_eq_top_of_mem_alcove C s hC hx'
  have hW := isIndecomposableTilting_weylObj C s hfin hxdom hWsimple
  obtain ⟨φ⟩ := nonempty_iso_of_isIndecomposableTilting_of_isFiniteType C (s ^ C.index) hfin hT hW
  -- the endomorphisms of `T` are scalars
  have hend : ∀ f : T ⟶ T, ∃ c : ℂ, f = c • 𝟙 T := by
    intro f
    obtain ⟨c, hc⟩ := exists_eq_smul_id_weylObj C s hfin hxdom hWsimple (φ.inv ≫ f.hom ≫ φ.hom)
    refine ⟨c, ?_⟩
    have h1 : f.hom = φ.hom ≫ (φ.inv ≫ f.hom ≫ φ.hom) ≫ φ.inv := by simp
    ext : 1
    rw [h1, hc]
    simp
    rfl
  -- a highest weight vector of `T`
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hT.2.2.1
  have hmax : ∀ y : I → ℤ, RestrictedUq.weightSpace T.obj.ρ y ≠ ⊥ →
      y - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → y = x := fun y hy hyx =>
    (hfin.eq_of_sub_mem_closure (hT.2.2.2 y hy) hyx).symm
  -- the dimension of `T` is not zero
  have := hsph
  have hdim : PivotalCategoryB.leftTrace (𝟙 T) ≠ 0 :=
    TensorIdeal.leftTrace_id_ne_zero_of_forall_exists_eq_smul T (id_nonzero _) fun f => by
      obtain ⟨g, rfl⟩ := (TensorIdeal.negligible ℂ
        (isTilting C (s ^ C.index)).FullSubcategory).quotientFunctor_map_surjective T T f
      obtain ⟨c, rfl⟩ := hend g
      exact ⟨c, by rw [CategoryTheory.Functor.map_smul, CategoryTheory.Functor.map_id]⟩
  -- the characters of the tilting modules take the same value at `x` and at `0`
  have hchar : ∀ Y : (isTilting C (s ^ C.index)).FullSubcategory,
      characterAt C s Y.obj x = characterAt C s Y.obj 0 := fun Y =>
    TensorIdeal.eq_of_centralize_of_rightTrace_eq_smul
      (RestrictedUq.isAdditiveSpherical_fullSubcategory C (s ^ C.index)
        (isTilting C (s ^ C.index))).algebraMap_bijective
      (hmu _ trivial) hdim
      (rightTrace_braiding_comp_braiding C s _ (fun M hM => hM.1) hw hβ T Y hv hv0 hmax hend)
      (rightTrace_id_eq_characterAt_zero C s _ (fun M hM => hM.1) Y)
  -- hence so do the characters of the Weyl modules, and the orbit sums agree
  have horbit := finsum_weylGroup_eq_of_forall_finsum_eq C s hfin (x := x) (y := 0)
    fun ν hν => characterAt_weylModule_eq_of_forall_isTilting_of C s hfin
      (fun _ hy => exists_isIndecomposableTilting_of_isDominant_of_isFiniteType C _ hfin hy)
      (fun _ _ hM => exists_isRepHom_weylModule_of_isIndecomposableTilting C _ hfin hM)
      (fun T' hT' => hchar ⟨T', hT'⟩) hν
  -- so `x` and `0` are linked weights of the alcove
  have hlink : C.IsLinkedAt (C.lacingNumber * κ) x 0 :=
    isLinkedAt_of_finsum_weylGroup_eq_of_orderOf C s hfin
      (fun i => (hC.d_dvd_lacingNumber i).mul_right κ) hord.1 horbit
  have h0 : (0 : I → ℤ) ∈ C.alcove (C.lacingNumber * κ) := by
    rw [halc]
    exact C.zero_mem_alcoveLong hC hκ
  exact (hlink.eq_of_mem_alcove_of_mem_alcove C hC hx h0).symm

end Transparent

end Tilting
