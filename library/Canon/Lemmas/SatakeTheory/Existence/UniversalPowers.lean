import Canon.Lemmas.AlgebraicGeometry.SchemePointsHom
import Canon.Lemmas.SatakeTheory.Existence.QuotientFrames

/-!
# Points of a scheme with elements of a group

Let a functor of groups act on the points of a scheme `W`, and let the `m`-tuples of its elements be
the values of one over an algebra `K`.  Then the points of `W` with `m` elements of the group are
those of `W × Spec K`, and each element acts as a map that is the projection after an automorphism.

## Main definitions and results

* `SatakeTheory.universalPowersIso`: the points.
* `SatakeTheory.exists_actionMap`: the action of one of the elements.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedGeometry

namespace SatakeTheory

section Shear

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} (A : ActedFunctor G) {m : ℕ}

/-- The automorphism that moves a point by one of the elements. -/
def shear (i : Fin m) : actedPowers A m ≅ actedPowers A m :=
  NatIso.ofComponents (fun R => Equiv.toIso
    { toFun x := (A.act R (x.2 i) x.1, x.2)
      invFun x := (A.act R (x.2 i)⁻¹ x.1, x.2)
      left_inv x := Prod.ext (by
        change (A.act R (x.2 i)⁻¹ * A.act R (x.2 i)) x.1 = x.1
        rw [← map_mul, inv_mul_cancel, map_one]
        rfl) rfl
      right_inv x := Prod.ext (by
        change (A.act R (x.2 i) * A.act R (x.2 i)⁻¹) x.1 = x.1
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl) rfl })
    fun {R S} f => by
      ext ⟨x, γ⟩
      exact Prod.ext (A.natural f (γ i) x).symm rfl

end Shear

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {A : ActedFunctor G}
  {W : Over (Spec (CommRingCat.of k))}
  (θ : A.space ≅ (Scheme.schemePoints (CommRingCat.of k)).obj W) {K : CommAlgCat.{u} k} {m : ℕ}
  {g : Fin m → G.obj K}
  (hg : ∀ R : CommAlgCat.{u} k, Function.Bijective fun (φ : K ⟶ R) a => G.map φ (g a))

/-- The map that takes the universal tuple to a given one. -/
def universalValue {R : CommAlgCat.{u} k} (γ : Fin m → G.obj R) : K ⟶ R :=
  (Equiv.ofBijective _ (hg R)).symm γ

include hg in
theorem map_universalValue {R : CommAlgCat.{u} k} (γ : Fin m → G.obj R) (a : Fin m) :
    G.map (universalValue hg γ) (g a) = γ a :=
  congrFun ((Equiv.ofBijective _ (hg R)).apply_symm_apply γ) a

theorem universalValue_map {R : CommAlgCat.{u} k} (φ : K ⟶ R) :
    universalValue hg (fun a => G.map φ (g a)) = φ :=
  (Equiv.ofBijective _ (hg R)).symm_apply_apply φ

theorem universalValue_comp {R S : CommAlgCat.{u} k} (f : R ⟶ S) (γ : Fin m → G.obj R) :
    universalValue hg (fun a => G.map f (γ a)) = universalValue hg γ ≫ f := by
  rw [← universalValue_map hg (universalValue hg γ ≫ f)]
  exact congrArg (universalValue hg) (funext fun a => by
    rw [Functor.map_comp_apply, map_universalValue])

/-- **The points of a scheme with elements of a group.** -/
def universalPowersIso : actedPowers A m ≅ (Scheme.schemePoints (CommRingCat.of k)).obj
    (W ⨯ (algSpec (CommRingCat.of k)).obj (op K)) :=
  let E := algSpec.fullyFaithful (R := CommRingCat.of k)
  NatIso.ofComponents (fun R => Equiv.toIso
    { toFun x := prod.lift (θ.hom.app R x.1) ((algSpec (.of k)).map (universalValue hg x.2).op)
      invFun y := (θ.inv.app R (y ≫ prod.fst), fun a =>
        G.map (E.preimage (y ≫ prod.snd)).unop (g a))
      left_inv x := Prod.ext
        ((congrArg (θ.inv.app R) (prod.lift_fst _ _)).trans
          (ConcreteCategory.congr_hom (θ.hom_inv_id_app R) x.1))
        (funext fun a => (congrArg (fun f : op R ⟶ op K => (G.map f.unop (g a) : G.obj R))
          ((congrArg E.preimage (prod.lift_snd _ _)).trans (E.preimage_map _))).trans
            (map_universalValue hg x.2 a))
      right_inv y := Limits.prod.hom_ext
        ((prod.lift_fst _ _).trans (ConcreteCategory.congr_hom (θ.inv_hom_id_app R) _))
        ((prod.lift_snd _ _).trans ((congrArg (fun φ => (algSpec (.of k)).map (Quiver.Hom.op φ))
          (universalValue_map hg _)).trans (E.map_preimage _))) })
    fun {R S} f => by
      ext ⟨x, γ⟩
      refine Eq.trans ?_ (prod.comp_lift _ _ _).symm
      exact congrArg₂ prod.lift (NatTrans.naturality_apply θ.hom f x)
        ((congrArg (fun φ => (algSpec (.of k)).map (Quiver.Hom.op φ))
          (universalValue_comp hg f γ)).trans ((algSpec (.of k)).map_comp _ _))

variable {R : CommAlgCat.{u} k} (x : A.space.obj R) (γ : Fin m → G.obj R)

/-- The point of the scheme. -/
theorem universalPowersIso_fst : ((Scheme.schemePoints (CommRingCat.of k)).map prod.fst).app R
    ((universalPowersIso θ hg).hom.app R (x, γ)) = θ.hom.app R x :=
  prod.lift_fst (θ.hom.app R x) ((algSpec (.of k)).map (universalValue hg γ).op)

/-- **Each element acts as the projection after an automorphism.** -/
theorem exists_actionMap (i : Fin m) : ∃ σ : W ⨯ (algSpec (CommRingCat.of k)).obj (op K) ≅
    W ⨯ (algSpec (CommRingCat.of k)).obj (op K),
      ∀ (R : CommAlgCat.{u} k) (x : A.space.obj R) (γ : Fin m → G.obj R),
        ((Scheme.schemePoints (CommRingCat.of k)).map (σ.hom ≫ prod.fst)).app R
          ((universalPowersIso θ hg).hom.app R (x, γ)) = θ.hom.app R (A.act R (γ i) x) := by
  let ψ := universalPowersIso θ hg
  have hinj {Z Z' : Over (Spec (CommRingCat.of k))} {f g : Z ⟶ Z'}
      (h : (Scheme.schemePoints (.of k)).map f = (Scheme.schemePoints (.of k)).map g) : f = g :=
    Scheme.schemePoints_hom_ext fun R s => ConcreteCategory.congr_hom (NatTrans.congr_app h R) s
  obtain ⟨s, hs⟩ := Scheme.exists_hom_schemePoints (ψ.inv ≫ (shear A i).hom ≫ ψ.hom)
  obtain ⟨t, ht⟩ := Scheme.exists_hom_schemePoints (ψ.inv ≫ (shear A i).inv ≫ ψ.hom)
  refine ⟨⟨s, t, hinj ?_, hinj ?_⟩, fun R x γ => ?_⟩
  · simp [hs, ht]
  · simp [hs, ht]
  · have h : ψ.hom ≫ (Scheme.schemePoints (.of k)).map s = (shear A i).hom ≫ ψ.hom := by simp [hs]
    let y : (actedPowers A m).obj R := (x, γ)
    have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h R) y
    refine Eq.trans ?_ ((congrArg (((Scheme.schemePoints (.of k)).map prod.fst).app R) h').trans
      (universalPowersIso_fst θ hg (A.act R (γ i) x) γ))
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app ((Scheme.schemePoints (.of k)).map_comp s prod.fst) R) (ψ.hom.app R y)

end SatakeTheory

end
