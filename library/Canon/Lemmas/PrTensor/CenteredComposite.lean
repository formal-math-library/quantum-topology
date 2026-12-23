/-
Unit laws for the composition of centered bimodule categories, and uniqueness of the centered
structure of a composite.
-/
import Canon.Lemmas.PrTensor.Bimodule
import Canon.Lemmas.PrTensor.CenteredTwist
import Canon.PrTensor.CenteredComposite

/-!
# Composites of centered bimodule categories: unit laws and uniqueness

The identity centered bimodule category of a central algebra is a unit for the composition
of centered bimodule categories: the left action `C × M → M` presents a centered bimodule
category `M` between `C` and `D` as the composite of `CenteredBimod.regular C` and `M`, and
the right action `M × D → M` presents it as the composite of `M` and
`CenteredBimod.regular D`. The conditions on the centered structures are axioms (1) and (2)
of `M`.

The centered structure of a composite is determined by those of its factors, since the
objects `m ⊠ n` detect natural transformations of cocontinuous linear functors. In
particular the left action does not present a twist of `M` as the composite of
`CenteredBimod.regular C` and `M`, unless the twisting automorphism acts by identities.

## Main results

* `PrTensor.CenteredBimod.Composite.ofLeftAction`,
  `PrTensor.CenteredBimod.Composite.ofRightAction`: the unit laws.
* `PrTensor.CenteredBimod.Composite.centering_unique`: a natural transformation with the
  values of the composite centered structure on the objects `m ⊠ n` is the centered
  structure.
* `PrTensor.CenteredBimod.Composite.exists_toComposite_eq_ofLeftAction_twist_iff`,
  `PrTensor.CenteredBimod.Composite.exists_toComposite_eq_ofLeftAction_regular_twist_iff`:
  when the left action presents the twist of `M` by `θ` as the composite of the identity
  centered bimodule category and `M`.
-/

namespace PrTensor

open CategoryTheory MonoidalCategory

open Functor.LaxLeftLinear Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D E : CentralAlg A B}

namespace CenteredBimod

/-- The left unit law for the composition of centered bimodule categories: the left action
`C × M → M` presents a centered bimodule category `M` as the composite of the identity
centered bimodule category of `C` and `M`. The condition on the centered structures is
axiom (1) of `M`. -/
def Composite.ofLeftAction (M : CenteredBimod C D) : Composite (regular C) M M :=
  Composite.ofCenteringEq (BimodCatB.Composite.ofLeftAction M.toBimodCatB)
    fun p c m => M.centering_left p c m

/-- The right unit law for the composition of centered bimodule categories: the right action
`M × D → M` presents a centered bimodule category `M` as the composite of `M` and the
identity centered bimodule category of `D`. The condition on the centered structures is
axiom (2) of `M`. -/
def Composite.ofRightAction (M : CenteredBimod C D) : Composite M (regular D) M :=
  Composite.ofCenteringEq (BimodCatB.Composite.ofRightAction M.toBimodCatB)
    fun p m d => M.centering_right p m d

/-- The left action `C × M → M` presents the twist of `M` by `θ` as the composite of the
identity centered bimodule category of `C` and the untwisted `M` exactly when `θ_p` acts by
the identity on all objects `c ⊙ₗ m`: the centered structure of a composite is determined by
those of its factors. -/
theorem Composite.exists_toComposite_eq_ofLeftAction_twist_iff (M : CenteredBimod C D)
    (θ : C.functor ≅ C.functor) [NatTrans.IsMonoidal θ.hom] :
    (∃ c : Composite (regular C) M (M.twist θ),
        c.toComposite = BimodCatB.Composite.ofLeftAction M.toBimodCatB) ↔
      ∀ (p : A.carrier × B.bop.carrier) (c : C.carrier) (m : M.carrier),
        (θ.hom.app p).f ⊵ₗ (c ⊙ₗ m) = 𝟙 ((C.functor.obj p).1 ⊙ₗ (c ⊙ₗ m)) := by
  constructor
  · rintro ⟨w, hw⟩ p c m
    have hT := w.centering_eq
    rw [hw] at hT
    have h1 : ((θ.hom.app p).f ⊵ₗ (c ⊙ₗ m)) ≫ (M.centering p (c ⊙ₗ m)).hom =
        (M.centering p (c ⊙ₗ m)).hom :=
      (hT p c m).trans (M.centering_left p c m).symm
    exact (cancel_mono (M.centering p (c ⊙ₗ m)).hom).1 (h1.trans (Category.id_comp _).symm)
  · intro h
    refine ⟨Composite.ofCenteringEq (BimodCatB.Composite.ofLeftAction M.toBimodCatB)
      (fun p (c : C.carrier) m => ?_), rfl⟩
    refine Eq.trans ?_ (M.centering_left p c m)
    have h1 : ((θ.hom.app p).f ⊵ₗ (c ⊙ₗ m)) ≫ (M.centering p (c ⊙ₗ m)).hom =
        (M.centering p (c ⊙ₗ m)).hom := by
      rw [h p c m]
      exact Category.id_comp _
    exact h1

/-- On the identity centered bimodule category of a central algebra `C`, the left action
`C × C → C` presents the twist by `θ` as the composite of two copies of the identity centered
bimodule category only when `θ` is the identity. -/
theorem Composite.exists_toComposite_eq_ofLeftAction_regular_twist_iff (C : CentralAlg A B)
    (θ : C.functor ≅ C.functor) [NatTrans.IsMonoidal θ.hom] :
    (∃ c : Composite (regular C) (regular C) ((regular C).twist θ),
        c.toComposite = BimodCatB.Composite.ofLeftAction (regular C).toBimodCatB) ↔
      ∀ p : A.carrier × B.bop.carrier, θ.hom.app p = 𝟙 (C.functor.obj p) := by
  rw [Composite.exists_toComposite_eq_ofLeftAction_twist_iff]
  constructor
  · intro h p
    have h0 : (θ.hom.app p).f ▷ (𝟙_ C.carrier ⊗ 𝟙_ C.carrier) =
        𝟙 ((C.functor.obj p).1 ⊗ (𝟙_ C.carrier ⊗ 𝟙_ C.carrier)) :=
      h p (𝟙_ C.carrier) (𝟙_ C.carrier)
    have hx := MonoidalCategory.whisker_exchange (θ.hom.app p).f (λ_ (𝟙_ C.carrier)).hom
    rw [h0] at hx
    have h1 : (θ.hom.app p).f ▷ 𝟙_ C.carrier = 𝟙 ((C.functor.obj p).1 ⊗ 𝟙_ C.carrier) :=
      (cancel_epi ((C.functor.obj p).1 ◁ (λ_ (𝟙_ C.carrier)).hom)).1
        (hx.trans ((Category.id_comp _).trans (Category.comp_id _).symm))
    have h2 := MonoidalCategory.rightUnitor_naturality (θ.hom.app p).f
    rw [h1] at h2
    have h3 : (ρ_ (C.functor.obj p).1).hom ≫ (θ.hom.app p).f =
        (ρ_ (C.functor.obj p).1).hom ≫ 𝟙 _ :=
      h2.symm.trans ((Category.id_comp _).trans (Category.comp_id _).symm)
    ext
    exact (cancel_epi (ρ_ (C.functor.obj p).1).hom).1 h3
  · intro h p c m
    rw [h p]
    exact MonoidalCategory.id_whiskerRight _ _

/-- The centered structure of a composite is determined by its values on the objects
`m ⊠ n`: a natural transformation from `F_C (p) ⊙ₗ -` to `- ⊙ᵣ F_E (p)` that takes on these
objects the values prescribed for the composite is the centered structure at `p`. -/
theorem Composite.centering_unique {M : CenteredBimod C D} {N : CenteredBimod D E}
    {Q : CenteredBimod C E} (c : Composite M N Q) (p : A.carrier × B.bop.carrier)
    (ζ : (MonoidalLeftAction.curriedAction C.carrier Q.carrier).obj (C.functor.obj p).1 ⟶
      (MonoidalRightAction.curriedAction E.carrier Q.carrier).obj (E.functor.obj p).1)
    (hζ : ∀ (m : M.carrier) (n : N.carrier),
      ζ.app ((c.toComposite.functor.functor.obj m).obj n) =
        μₗ (c.toComposite.functor.functor.flip.obj n) (C.functor.obj p).1 m ≫
          (c.toComposite.functor.functor.map (M.centering p m).hom).app n ≫
            (c.toComposite.functor.balancing m (D.functor.obj p).1 n).hom ≫
              (c.toComposite.functor.functor.obj m).map (N.centering p n).hom ≫
                δᵣ (c.toComposite.functor.functor.obj m) n (E.functor.obj p).1)
    (q : Q.carrier) : ζ.app q = (Q.centering p q).hom := by
  have hC : (C.functor.map (𝟙 p)).f = 𝟙 (C.functor.obj p).1 :=
    congrArg Center.Hom.f (C.functor.map_id p)
  have hE : (E.functor.map (𝟙 p)).f = 𝟙 (E.functor.obj p).1 :=
    congrArg Center.Hom.f (E.functor.map_id p)
  let η : (MonoidalLeftAction.curriedAction C.carrier Q.carrier).obj (C.functor.obj p).1 ⟶
      (MonoidalRightAction.curriedAction E.carrier Q.carrier).obj (E.functor.obj p).1 :=
    { app := fun q => (Q.centering p q).hom
      naturality := fun q q' g => by
        have h := Q.centering_naturality (𝟙 p) g
        rw [hC, hE, MonoidalLeftAction.id_actionHom, MonoidalRightAction.actionHom_id] at h
        exact h }
  have := Q.toBimodCatB.isLocallyPresentable
  have h := c.toComposite.isRelativeDeligneKellyProduct.natTrans_ext
    (Q.toBimodCatB.leftAction_bilinear.1 (C.functor.obj p).1)
    (Q.toBimodCatB.rightAction_bilinear.1 (E.functor.obj p).1) ζ η
    (fun m n => (hζ m n).trans (c.centering_eq p m n).symm)
  exact congrArg (fun t => t.app q) h

end CenteredBimod

end PrTensor
