import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Shift.Cocone

/-!
# The functor by which objects act at the marked interval

On a universal cocone an object acts by the functor which composes to the cocone with the marked
disc labelled by it joined in front.

## Main definitions

* `Canon.MarkedInterval.shiftAct`: the functor of the acting object.
* `Canon.MarkedInterval.shiftInsertion`: its comparison with joining the marked disc.

## Main results

* `Canon.DiscCocone.natTrans_ext_values`: transformations of colimit preserving linear
  functors out of a universal cocone agree when they agree at the values.
-/

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace Canon

universe w v u vE uE uM uD uS

namespace DiscCocone

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
  {M : Type uM} [TopologicalSpace M] {o : SurfaceOrientation M}

/-- An isomorphism in the category of cocones at the values of `r` discs. -/
def valueIso {X Y : DiscCoconeCat k A E o} (f : X ≅ Y) (r : ℕ) :
    X.cocone.value r ≅ Y.cocone.value r where
  hom := f.hom.app r
  inv := f.inv.app r
  hom_inv_id := congrArg (fun g => Transformation.app g r) f.hom_inv_id
  inv_hom_id := congrArg (fun g => Transformation.app g r) f.inv_hom_id

variable {D : PresentableLinearCategory.{w, v, uD} k} {σ : DiscCocone k A D o}
  {C : PresentableLinearCategory.{w, v, uD} k}

/-- Out of a universal cocone a transformation of colimit preserving linear functors is determined
by its components at the values. -/
theorem natTrans_ext_values (hσ : σ.IsUniversal) {F G : D.carrier ⥤ C.carrier}
    (hF : ∃ _ : F.Additive, F.Linear k ∧ PreservesColimitsOfSize.{v, v} F)
    (hG : ∃ _ : G.Additive, G.Linear k ∧ PreservesColimitsOfSize.{v, v} G) {η θ : F ⟶ G}
    (h : ∀ (r : ℕ) (e : DiscEmbeddings o r) (X : Fin r → A),
      η.app (σ.value.obj e X) = θ.app (σ.value.obj e X)) : η = θ := by
  have := hσ C
  exact congrArg InducedCategory.Hom.hom ((σ.postcompTransformations C).map_injective
    (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) (a₁ := ⟨η⟩) (a₂ := ⟨θ⟩)
    (Transformation.ext (funext fun r => by ext e X; exact h r e.as X)))

end DiscCocone

namespace MarkedInterval

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {D : PresentableLinearCategory.{w, v, uD} k}
  {S : Type uS} [TopologicalSpace S] {o : SurfaceOrientation S}
  (I : MarkedInterval o) {σ : DiscCocone k A D o} (hσ : σ.IsUniversal)

/-- The functor by which objects act at the marked interval of a universal cocone. -/
def shiftAct : A ⥤ D.carrier ⥤ D.carrier :=
  haveI := hσ D
  DiscJoining.shiftFunctor I.toJoining σ ⋙ (σ.postcompTransformations D).inv ⋙ ObjectProperty.ι _

/-- An object acts by a functor which is linear and preserves colimits. -/
theorem shiftAct_property (a : A) :
    ∃ _ : ((shiftAct I hσ).obj a).Additive, ((shiftAct I hσ).obj a).Linear k ∧
      PreservesColimitsOfSize.{v, v} ((shiftAct I hσ).obj a) :=
  haveI := hσ D
  ((σ.postcompTransformations D).inv.obj ((DiscJoining.shiftFunctor I.toJoining σ).obj a)).2

/-- An object acting composes to the cocone with the marked disc labelled by it. -/
def shiftActIso :
    haveI := hσ D
    (DiscJoining.shiftFunctor I.toJoining σ ⋙ (σ.postcompTransformations D).inv) ⋙
        σ.postcompTransformations D ≅
      DiscJoining.shiftFunctor I.toJoining σ :=
  haveI := hσ D
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (σ.postcompTransformations D).asEquivalence.counitIso ≪≫
      Functor.rightUnitor _

/-- The acting functor puts the marked disc next to a family pushed away. -/
def shiftInsertion : JoinCoconeIso I σ (shiftAct I hσ) where
  comparison r :=
    NatIso.ofComponents (fun a => DiscCocone.valueIso ((shiftActIso I hσ).app a) r) fun f =>
      congrArg (fun g => DiscCocone.Transformation.app g r) ((shiftActIso I hσ).hom.naturality f)
  comparison_relabel {r} τ e a X :=
    Iso.ext (congrArg (fun g => (g.app ⟨e⟩).app X)
      (((shiftActIso I hσ).hom.app a).relabel_comm τ))
  comparison_fuse {r} e a b c T := by
    refine Iso.ext ((congrArg (fun g => (g.app ⟨e⟩).app (Fin.cons b (Fin.cons c T)))
      (((shiftActIso I hσ).hom.app a).fuse_comm r)).trans ?_)
    refine congrArg (fun g => _ ≫ g) ?_
    show (DiscJoining.shiftFuseAt I.toJoining σ a e (Fin.cons b (Fin.cons c T))).hom = _
    simp only [DiscJoining.shiftFuseAt, DiscCocone.move, Iso.trans_assoc]
    rfl
  comparison_unit {r} e a X := by
    refine Iso.ext ((congrArg (fun g => (g.app ⟨e⟩).app X)
      (((shiftActIso I hσ).hom.app a).unit_comm r)).trans ?_)
    refine congrArg (fun g => _ ≫ g) ?_
    show (DiscJoining.shiftUnitAt I.toJoining σ a e X).hom = _
    simp only [DiscJoining.shiftUnitAt, DiscCocone.move]
    rfl

end MarkedInterval

end Canon

end
