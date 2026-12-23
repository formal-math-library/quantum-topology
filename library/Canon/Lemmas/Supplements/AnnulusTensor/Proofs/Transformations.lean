/-
Transformations between functors out of the category of a shift.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedShiftTransfer

/-!
# Transformations out of the category of a shift

A shift determines the functors out of its category up to isomorphism when it is universal.  It also
determines the transformations between them if each family of morphisms between the values on the
shift, natural and compatible with moving discs, comes from exactly one transformation.

* `Supplements.LiftsTransformations`: this property of a shift.
* `Supplements.LiftsTransformations.of_comap`: it may be checked after pulling the shift back
  along equivalences of the two categories to which discs are attached.
* `Supplements.exists_isUniversal_liftsTransformations`: a universal shift passes along such
  equivalences, and lifts transformations if all universal shifts for the first pair do.
-/

universe w uA uE uM uE' uM' uT

open CategoryTheory
open Canon (IsCocontinuousLinear)
open FactorizationHomology.Bridge

noncomputable section

namespace Supplements

variable {A : Type uA} [Category.{w} A] {E : Type uE} [Category.{w} E] {M : Type uM}
  [Category.{w} M] {E' : Type uE'} [Category.{w} E'] {M' : Type uM'} [Category.{w} M']
  {T : Type uT} [Category.{w} T] {d : AttachmentPair A E M} {d' : AttachmentPair A E' M'}

/-- A transformation between the values of two functors on a bifunctor, at isomorphic arguments. -/
theorem app_eq_of_iso {C : Type*} [Category C] {B : E' ⥤ M' ⥤ T} {Φ Ψ : T ⥤ C} (θ : Φ ⟶ Ψ)
    (τ : B ⋙ (Functor.whiskeringRight M' T C).obj Φ ⟶
      B ⋙ (Functor.whiskeringRight M' T C).obj Ψ)
    {P P' : E'} (i : P ≅ P') {m m' : M'} (j : m ≅ m')
    (h : θ.app ((B.obj P).obj m) = (τ.app P).app m) :
    θ.app ((B.obj P').obj m') = (τ.app P').app m' := by
  have hi : Φ.map ((B.map i.hom).app m) ≫ (τ.app P').app m =
      (τ.app P).app m ≫ Ψ.map ((B.map i.hom).app m) := congr_app (τ.naturality i.hom) m
  have hj : Φ.map ((B.obj P').map j.hom) ≫ (τ.app P').app m' =
      (τ.app P').app m ≫ Ψ.map ((B.obj P').map j.hom) := (τ.app P').naturality j.hom
  rw [← cancel_epi (Φ.map ((B.map i.hom).app m ≫ (B.obj P').map j.hom)), θ.naturality, h,
    Functor.map_comp, Functor.map_comp, Category.assoc, hj, reassoc_of% hi]

/-- The isomorphisms of a pair of attachments are natural in the objects to which discs are
attached. -/
structure IsNatural (d : AttachmentPair A E M) : Prop where
  assocOut : ∀ {P P' : E} (g : P ⟶ P') (a b : A), (d.out.obj b).map ((d.out.obj a).map g) ≫
    (d.assocOut P' a b).hom = (d.assocOut P a b).hom ≫ (d.out.obj _).map g
  assocIn : ∀ {m m' : M} (g : m ⟶ m') (a b : A), (d.into.obj b).map ((d.into.obj a).map g) ≫
    (d.assocIn m' a b).hom = (d.assocIn m a b).hom ≫ (d.into.obj _).map g
  unitOut : ∀ {P P' : E} (g : P ⟶ P'),
    (d.out.obj d.one).map g ≫ (d.unitOut P').hom = (d.unitOut P).hom ≫ g
  unitIn : ∀ {m m' : M} (g : m ⟶ m'),
    (d.into.obj d.one).map g ≫ (d.unitIn m').hom = (d.unitIn m).hom ≫ g
  loopOut : ∀ {P P' : E} (g : P ⟶ P') (a : A),
    (d.out.obj a).map g ≫ (d.loopOut P' a).hom = (d.loopOut P a).hom ≫ (d.out.obj a).map g
  loopIn : ∀ {m m' : M} (g : m ⟶ m') (a : A),
    (d.into.obj a).map g ≫ (d.loopIn m' a).hom = (d.loopIn m a).hom ≫ (d.into.obj a).map g

variable {k : Type w} [CommRing k] [Preadditive E] [Linear k E] [Preadditive M] [Linear k M]
  [Preadditive E'] [Linear k E'] [Preadditive M'] [Linear k M'] [Preadditive T] [Linear k T]

/-- A shift lifts transformations if, for cocontinuous linear functors `Φ` and `Ψ` from its category
to a presentable linear one, every transformation between their values on the shift that commutes
with moving discs comes from exactly one transformation from `Φ` to `Ψ`. -/
def LiftsTransformations (Q : MarkedShift d k T) : Prop :=
  ∀ (C : Pr.{w, w, w + 1} k) (Φ Ψ : T ⥤ C.carrier), IsCocontinuousLinear k Φ →
    IsCocontinuousLinear k Ψ →
    ∀ τ : Q.functor ⋙ (Functor.whiskeringRight M T C.carrier).obj Φ ⟶
        Q.functor ⋙ (Functor.whiskeringRight M T C.carrier).obj Ψ,
      (∀ (P : E) (a : A) (m : M),
        Φ.map (Q.shift P a m).hom ≫ (τ.app ((d.out.obj a).obj P)).app m =
          (τ.app P).app ((d.into.obj a).obj m) ≫ Ψ.map (Q.shift P a m).hom) →
      ∃! θ : Φ ⟶ Ψ, ∀ (P : E) (m : M), θ.app ((Q.functor.obj P).obj m) = (τ.app P).app m

/-- A shift lifts transformations if it does so after pulling it back along equivalences. -/
theorem LiftsTransformations.of_comap {Q : MarkedShift d' k T} (φ : d.Map d') [φ.left.EssSurj]
    [φ.right.EssSurj] {hb} (h : LiftsTransformations (Q.comap φ hb)) :
    LiftsTransformations Q := by
  intro C Φ Ψ hΦ hΨ τ hτ
  obtain ⟨θ, hθ, hθ'⟩ := h C Φ Ψ hΦ hΨ
    { app P := { app m := (τ.app (φ.left.obj P)).app (φ.right.obj m)
                 naturality m m' f := (τ.app (φ.left.obj P)).naturality (φ.right.map f) }
      naturality P P' g := by
        ext m
        exact congr_app (τ.naturality (φ.left.map g)) (φ.right.obj m) } fun P a m => by
    have h₁ := (τ.app (φ.left.obj P)).naturality (φ.intoIso m a).hom
    have h₂ := congr_app (τ.naturality (φ.outIso P a).inv) (φ.right.obj m)
    have h₃ := hτ (φ.left.obj P) a (φ.right.obj m)
    dsimp [MarkedShift.comap] at h₁ h₂ ⊢
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, h₂, reassoc_of% h₃,
      reassoc_of% h₁, Functor.map_comp, Functor.map_comp]
  refine ⟨θ, fun P m => ?_, fun θ' h' => hθ' θ' fun P m => h' _ _⟩
  exact app_eq_of_iso θ τ (φ.left.objObjPreimageIso P) (φ.right.objObjPreimageIso m) (hθ _ _)

variable (φ : d.Map d') [φ.left.IsEquivalence] [φ.right.IsEquivalence]
  (hl : IsCocontinuousLinear k φ.left) (hr : IsCocontinuousLinear k φ.right)

/-- A universal shift stays universal after pulling it back along equivalences. -/
theorem isUniversal_comap (h : IsNatural d') {Q : MarkedShift d' k T} (hQ : Q.IsUniversal) :
    (Q.comap φ (isCocontinuousBilinear_whiskered Q.bilinear hl hr)).IsUniversal :=
  hQ.comap φ hl hr h.assocOut h.assocIn h.unitOut h.unitIn h.loopOut h.loopIn

include hl hr in
/-- A universal shift for a pair of attachments gives one for an equivalent pair, which lifts
transformations if the universal shifts for the first pair do. -/
theorem exists_isUniversal_liftsTransformations (h : IsNatural d) (h' : IsNatural d')
    (H : ∀ Q : MarkedShift d k T, Q.IsUniversal → LiftsTransformations Q)
    {Q : MarkedShift d k T} (hQ : Q.IsUniversal) :
    ∃ Q' : MarkedShift d' k T, Q'.IsUniversal ∧ LiftsTransformations Q' ∧
      ∀ P : E, Nonempty (φ.right ⋙ Q'.functor.obj (φ.left.obj P) ≅ Q.functor.obj P) := by
  let ψ := φ.inverse h'.assocOut h'.assocIn h'.unitOut h'.unitIn h'.loopOut h'.loopIn
  have : ψ.left.IsEquivalence := inferInstanceAs φ.left.inv.IsEquivalence
  have : ψ.right.IsEquivalence := inferInstanceAs φ.right.inv.IsEquivalence
  have hψ := isUniversal_comap ψ hl.inv hr.inv h hQ
  exact ⟨_, hψ, .of_comap φ (H _ (isUniversal_comap φ hl hr h' hψ)), fun P =>
    ⟨Functor.isoWhiskerRight φ.right.asEquivalence.unitIso.symm (Q.functor.obj _) ≪≫
      Functor.leftUnitor _ ≪≫ Q.functor.mapIso (φ.left.asEquivalence.unitIso.symm.app P)⟩⟩

end Supplements

end
