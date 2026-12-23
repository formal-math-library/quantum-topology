import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.RingTheory.IsTensorProduct

/-!
# Base change maps along a ring homomorphism

For a ring homomorphism `φ : R →+* S`, an additive map `u : M → N` from an `R`-module to an
`S`-module is a base change map along `φ` if it is `φ`-semilinear and universal among such maps.
The predicate carries the homomorphism explicitly, so it can be used for rings of sections of a
sheaf, where algebra structures are not instances.

## Main results

* `RingHom.IsBaseChangeMap.isBaseChange`: it is `IsBaseChange` for the algebra structure of `φ`.
* `RingHom.IsBaseChangeMap.comp`: base change maps compose.
* `RingHom.IsBaseChangeMap.of_addEquiv`: invariance under isomorphisms of rings and modules.
* `RingHom.IsBaseChangeMap.of_pushout`: base change along a pushout of rings restricts to base
  change along the original homomorphism.
* `CommRingCat.isBaseChangeMap_comp_of_isPushout`: the same for a pushout square of rings.
* `ModuleCat.isBaseChangeMap_tmul`: `x ↦ 1 ⊗ x` is a base change map.
-/

universe u

open TensorProduct CategoryTheory

namespace RingHom

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) {M N : Type u} [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module S N]

/-- `u` is `φ`-semilinear and universal with this property. -/
structure IsBaseChangeMap (u : M →+ N) : Prop where
  map_smul : ∀ (r : R) x, u (r • x) = φ r • u x
  existsUnique : ∀ (P : Type u) [AddCommGroup P] [Module S P] (v : M →+ P),
    (∀ (r : R) x, v (r • x) = φ r • v x) → ∃! w : N →ₗ[S] P, ∀ x, w (u x) = v x

namespace IsBaseChangeMap

variable {φ} {u : M →+ N}

/-- Linear maps out of a base change agreeing on the generators are equal. -/
lemma hom_ext (hu : φ.IsBaseChangeMap u) {P : Type u} [AddCommGroup P] [Module S P]
    {w₁ w₂ : N →ₗ[S] P} (h : ∀ x, w₁ (u x) = w₂ (u x)) : w₁ = w₂ :=
  (hu.existsUnique P (w₂.toAddMonoidHom.comp u) fun r x ↦ by simp [hu.map_smul]).unique h
    fun _ ↦ rfl

/-- The image of a base change map generates. -/
lemma span_range (hu : φ.IsBaseChangeMap u) : Submodule.span S (Set.range u) = ⊤ := by
  have h := hu.hom_ext (w₁ := (Submodule.span S (Set.range u)).mkQ) (w₂ := 0) fun x ↦
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨x, rfl⟩)
  rw [← Submodule.ker_mkQ (Submodule.span S (Set.range u)), h, LinearMap.ker_zero]

/-- Two base changes of one module are linearly isomorphic, compatibly. -/
lemma exists_linearEquiv (hu : φ.IsBaseChangeMap u) {N' : Type u} [AddCommGroup N'] [Module S N']
    {u' : M →+ N'} (hu' : φ.IsBaseChangeMap u') : ∃ e : N ≃ₗ[S] N', ∀ x, e (u x) = u' x := by
  obtain ⟨f, hf, -⟩ := hu.existsUnique N' u' hu'.map_smul
  obtain ⟨g, hg, -⟩ := hu'.existsUnique N u hu.map_smul
  exact ⟨.ofLinearMap f g (hu'.hom_ext fun x ↦ by simp [hf, hg])
    (hu.hom_ext fun x ↦ by simp [hf, hg]), hf⟩

/-- A linear map matching two base changes is bijective. -/
lemma bijective_of_comp (hu : φ.IsBaseChangeMap u) {N' : Type u} [AddCommGroup N'] [Module S N']
    {u' : M →+ N'} (hu' : φ.IsBaseChangeMap u') (w : N →ₗ[S] N') (hw : ∀ x, w (u x) = u' x) :
    Function.Bijective w := by
  obtain ⟨e, he⟩ := hu.exists_linearEquiv hu'
  rw [hu.hom_ext (w₁ := w) (w₂ := e.toLinearMap) fun x ↦ by simp [hw, he]]
  exact e.bijective

/-- Base change maps compose. -/
lemma comp {T P : Type u} [CommRing T] [AddCommGroup P] [Module T P] {ψ : S →+* T}
    (hu : φ.IsBaseChangeMap u) {v : N →+ P} (hv : ψ.IsBaseChangeMap v) :
    (ψ.comp φ).IsBaseChangeMap (v.comp u) where
  map_smul r x := by simp [hu.map_smul, hv.map_smul]
  existsUnique Q _ _ w hw := by
    let : Module S Q := Module.compHom Q ψ
    obtain ⟨w₁, hw₁, -⟩ := hu.existsUnique Q w hw
    obtain ⟨w₂, hw₂, -⟩ := hv.existsUnique Q w₁.toAddMonoidHom fun s y => w₁.map_smul s y
    refine ⟨w₂, fun x => (hw₂ (u x)).trans (hw₁ x), fun w' hw' => ?_⟩
    let w'' : N →ₗ[S] Q :=
      { w'.toAddMonoidHom.comp v with
        map_smul' := fun s y => (congrArg w' (hv.map_smul s y)).trans (w'.map_smul _ _) }
    have h : w'' = w₁ := hu.hom_ext fun x => (hw' x).trans (hw₁ x).symm
    exact hv.hom_ext fun y => (LinearMap.congr_fun h y).trans (hw₂ y).symm

/-- Invariance under semilinear isomorphisms. -/
lemma of_addEquiv {R' S' : Type u} [CommRing R'] [CommRing S'] {φ' : R' →+* S'}
    {M' N' : Type u} [AddCommGroup M'] [Module R' M'] [AddCommGroup N'] [Module S' N']
    {u' : M' →+ N'} (hu : φ.IsBaseChangeMap u) (α : R ≃+* R') (β : S ≃+* S')
    (hαβ : ∀ r, φ' (α r) = β (φ r)) (eM : M ≃+ M') (eN : N ≃+ N')
    (heM : ∀ r x, eM (r • x) = α r • eM x) (heN : ∀ s y, eN (s • y) = β s • eN y)
    (hcomm : ∀ x, u' (eM x) = eN (u x)) : φ'.IsBaseChangeMap u' where
  map_smul r' x' := by
    obtain ⟨r, rfl⟩ := α.surjective r'
    obtain ⟨x, rfl⟩ := eM.surjective x'
    rw [← heM, hcomm, hu.map_smul, heN, hαβ, hcomm]
  existsUnique P _ _ v hv := by
    let : Module S P := Module.compHom P (β : S →+* S')
    have hsmul (s : S) (p : P) : s • p = β s • p := rfl
    obtain ⟨w, hw, huniq⟩ := hu.existsUnique P (v.comp eM.toAddMonoidHom) fun r x ↦ by
      simp [heM, hv, hαβ, hsmul]
    refine ⟨{ toFun := fun y ↦ w (eN.symm y)
              map_add' := fun a b ↦ by simp
              map_smul' := fun s' y ↦ ?_ }, fun x' ↦ ?_, fun w' hw' ↦ ?_⟩
    · obtain ⟨s, rfl⟩ := β.surjective s'
      obtain ⟨z, rfl⟩ := eN.surjective y
      simp [← heN, hsmul]
    · obtain ⟨x, rfl⟩ := eM.surjective x'
      simp [hcomm, hw]
    · let w'' : N →ₗ[S] P :=
        { toFun := fun y ↦ w' (eN y)
          map_add' := fun a b ↦ by simp
          map_smul' := fun s y ↦ by simp [heN, hsmul] }
      have h := huniq w'' fun x ↦ by simpa [w'', hcomm] using hw' (eM x)
      ext y
      obtain ⟨z, rfl⟩ := eN.surjective y
      simpa [w''] using LinearMap.congr_fun h z

/-- A base change map is a base change for the algebra structure given by `φ`. -/
lemma isBaseChange [Algebra R S] (hφ : algebraMap R S = φ) [Module R N] [IsScalarTower R S N]
    (f : M →ₗ[R] N) (hf : ∀ x, f x = u x) (hu : φ.IsBaseChangeMap u) : IsBaseChange S f := by
  refine IsBaseChange.of_lift_unique f fun Q _ _ _ _ g ↦ ?_
  let : AddCommGroup Q := Module.addCommMonoidToAddCommGroup S
  obtain ⟨w, hw, huniq⟩ := hu.existsUnique Q g.toAddMonoidHom fun r x ↦ by
    simp [← hφ, algebraMap_smul]
  exact ⟨w, LinearMap.ext fun x ↦ by simpa [hf] using hw x,
    fun w' hw' ↦ huniq w' fun x ↦ by simpa [hf] using LinearMap.congr_fun hw' x⟩

/-- If `S'` is the pushout of `φ : R → S` and `θ : R → R'`, a base change map along `R' → S'` is
one along `φ`, by restriction of scalars. -/
lemma of_pushout {R' S' : Type u} [CommRing R'] [CommRing S'] {θ : R →+* R'} {ψ : R' →+* S'}
    {ι : S →+* S'} (hsq : ψ.comp θ = ι.comp φ) [Module S S']
    (hι : ∀ (s : S) (s' : S'), s • s' = ι s * s')
    (hpush : ∀ (P : Type u) [AddCommGroup P] [Module S P] (v : R' →+ P),
      (∀ r r', v (θ r * r') = φ r • v r') → ∃! w : S' →ₗ[S] P, ∀ r', w (ψ r') = v r')
    [Module R' M] [Module S' N] (hM : ∀ (r : R) (x : M), r • x = θ r • x)
    (hN : ∀ (s : S) (y : N), s • y = ι s • y) (hu : ψ.IsBaseChangeMap u) :
    φ.IsBaseChangeMap u where
  map_smul r x := by
    rw [hM, hu.map_smul, hN, ← RingHom.comp_apply, hsq, RingHom.comp_apply]
  existsUnique P _ _ v hv := by
    have ext₂ {a b : S' →ₗ[S] P} (h : ∀ r', a (ψ r') = b (ψ r')) : a = b :=
      (hpush P (b.toAddMonoidHom.comp ψ.toAddMonoidHom) fun r r' ↦ by
        have : ψ (θ r * r') = φ r • ψ r' := by
          rw [map_mul, hι, ← RingHom.comp_apply, hsq, RingHom.comp_apply]
        simp [this]).unique h fun _ ↦ rfl
    let mulLeft (s' : S') : S' →ₗ[S] S' :=
      { toFun := fun t ↦ s' * t
        map_add' := mul_add s'
        map_smul' := fun s t ↦ by simp [hι, mul_left_comm] }
    let pre (s' : S') (g : (S' →ₗ[S] P)) : (S' →ₗ[S] P) := g.comp (mulLeft s')
    let : Module S' (S' →ₗ[S] P) :=
      { smul := pre
        one_smul := fun g ↦ LinearMap.ext fun t ↦ congrArg g (one_mul t)
        mul_smul := fun a b g ↦ LinearMap.ext fun t ↦ congrArg g
          (show a * b * t = b * (a * t) by rw [mul_assoc, mul_left_comm])
        smul_zero := fun a ↦ LinearMap.ext fun t ↦ rfl
        zero_smul := fun g ↦ LinearMap.ext fun t ↦ (congrArg g (zero_mul t)).trans g.map_zero
        smul_add := fun a f g ↦ LinearMap.ext fun t ↦ rfl
        add_smul := fun a b g ↦ LinearMap.ext fun t ↦ (congrArg g (add_mul a b t)).trans (g.map_add _ _) }
    have smul_apply (a : S') (g : (S' →ₗ[S] P)) (t : S') : (a • g) t = g (a * t) := rfl
    choose e he he' using fun x : M ↦ hpush P
      ({ toFun := fun r' ↦ v (r' • x), map_zero' := by simp,
         map_add' := fun a b ↦ by simp [add_smul] }) fun r r' ↦ by
        simp [mul_smul, ← hM, hv]
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk] at he
    let E : M →+ (S' →ₗ[S] P) := AddMonoidHom.mk' e fun x y ↦ ext₂ fun r' ↦ by simp [he]
    obtain ⟨W, hW, -⟩ := hu.existsUnique (S' →ₗ[S] P) E fun r' x ↦ ext₂ fun t ↦ by
      simp [E, smul_apply, ← map_mul, he, mul_comm r' t, mul_smul]
    refine ⟨{ toFun := fun y ↦ W y 1, map_add' := fun a b ↦ by simp, map_smul' := fun s y ↦ ?_ },
      fun x ↦ ?_, fun w hw ↦ ?_⟩
    · have : ι s = s • (1 : S') := by rw [hι, mul_one]
      rw [RingHom.id_apply, hN, show W (ι s • y) = ι s • W y from W.map_smul' _ _, smul_apply,
        mul_one, this]
      exact (W y).map_smul' s 1
    · have := he x 1
      rw [map_one, one_smul] at this
      simpa [hW, E] using this
    · let W' : N →ₗ[S'] (S' →ₗ[S] P) :=
        { toFun := fun y ↦
            { toFun := fun t ↦ w (t • y)
              map_add' := fun a b ↦ by simp [add_smul]
              map_smul' := fun s t ↦ by simp [hι, mul_smul, ← hN] }
          map_add' := fun a b ↦ LinearMap.ext fun t ↦ by simp
          map_smul' := fun a y ↦ LinearMap.ext fun t ↦ by simp [smul_apply, smul_smul, mul_comm a] }
      have h : W' = W := hu.hom_ext fun x ↦ by
        refine ext₂ fun r' ↦ ?_
        simp [W', hW, E, he, ← hu.map_smul, hw]
      ext y
      have := LinearMap.congr_fun (LinearMap.congr_fun h y) 1
      simpa [W'] using this

end IsBaseChangeMap

end RingHom

namespace CommRingCat

/-- In a pushout square of rings, a base change map along one side is a base change map along the
opposite side, modules being restricted along the other two. -/
theorem isBaseChangeMap_comp_of_isPushout {R S R' S' : CommRingCat.{u}} {φ : R ⟶ S} {θ : R ⟶ R'}
    {ι : S ⟶ S'} {ψ : R' ⟶ S'} (h : IsPushout φ θ ι ψ) {M N : Type u} [AddCommGroup M]
    [AddCommGroup N] [Module R' M] [Module S' N] {u : M →+ N}
    (hu : ψ.hom.IsBaseChangeMap u) :
    letI := Module.compHom M θ.hom
    letI := Module.compHom N ι.hom
    φ.hom.IsBaseChangeMap u := by
  let := φ.hom.toAlgebra
  let := θ.hom.toAlgebra
  let := ι.hom.toAlgebra
  let := ψ.hom.toAlgebra
  let := (ι.hom.comp φ.hom).toAlgebra
  have hw : ψ.hom.comp θ.hom = ι.hom.comp φ.hom := congr(($h.w).hom).symm
  have : IsScalarTower R S S' := .of_algebraMap_eq' rfl
  have : IsScalarTower R R' S' := .of_algebraMap_eq' hw.symm
  have hp : Algebra.IsPushout R S R' S' := isPushout_iff_isPushout.1 h
  let := Module.compHom M θ.hom
  let := Module.compHom N ι.hom
  refine hu.of_pushout (φ := φ.hom) (θ := θ.hom) (ι := ι.hom) hw (fun s s' ↦ Algebra.smul_def s s')
    (fun P _ _ v hv ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  let : Module R P := Module.compHom P φ.hom
  have : IsScalarTower R S P := .of_algebraMap_smul fun _ _ ↦ rfl
  let g : R' →ₗ[R] P :=
    { toFun := v, map_add' := map_add v, map_smul' := hv }
  exact ⟨hp.out.lift g, fun r' ↦ hp.out.lift_eq g r',
    fun w hw ↦ hp.out.algHom_ext _ _ fun r' ↦ (hw r').trans (hp.out.lift_eq g r').symm⟩

end CommRingCat

namespace ModuleCat

open scoped ModuleCat

/-- The unit `x ↦ 1 ⊗ x` of extension of scalars is a base change map. -/
theorem isBaseChangeMap_tmul {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (M : ModuleCat.{u} R) :
    φ.IsBaseChangeMap (N := (extendScalars φ).obj M)
      ((extendRestrictScalarsAdj φ).unit.app M).hom.toAddMonoidHom where
  map_smul r x := ((extendRestrictScalarsAdj φ).unit.app M).hom.map_smul r x
  existsUnique P _ _ v hv := by
    let g : M ⟶ (restrictScalars φ).obj (of S P) :=
      ofHom (Y := (restrictScalars φ).obj (of S P)) { v with map_smul' := hv }
    refine ⟨(((extendRestrictScalarsAdj φ).homEquiv M (of S P)).symm g).hom, fun x ↦ ?_, fun w hw ↦ ?_⟩
    · have := (extendRestrictScalarsAdj φ).homEquiv_unit _ _
        (((extendRestrictScalarsAdj φ).homEquiv M (of S P)).symm g)
      rw [Equiv.apply_symm_apply] at this
      exact (congr($(this).hom x)).symm
    · have : ofHom w = ((extendRestrictScalarsAdj φ).homEquiv M (of S P)).symm g := by
        rw [Equiv.eq_symm_apply, Adjunction.homEquiv_unit]
        ext x
        exact hw x
      rw [← this]
      rfl

end ModuleCat
