/-
Functors out of the purified idempotent completion of a ribbon category.
-/
import Canon.Lemmas.CategoryTheory.KaroubiExtension
import Canon.Lemmas.CategoryTheory.KaroubiMonoidalExtension
import Canon.Lemmas.CategoryTheory.KaroubiRibbon
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.NegligibleKernel
import Canon.Lemmas.TensorCat.QuotientLift

/-!
# Functors out of the purified idempotent completion

Let `G : C ⥤ D` be a full braided linear functor that preserves the twists, let idempotents split
in `D`, let no non-zero morphism of `D` have vanishing trace pairing, and let `G` kill only the
zero endomorphism of the unit.  Then `G` extends to the idempotent completion of `C` and
identifies its quotient by the morphisms with vanishing trace pairing with a full subcategory of
`D`, the object of an idempotent `p` going to the image of `G p`.

## Main results

* `CategoryTheory.Idempotents.Karoubi.functorExtensionBraided`: the extension of a braided
  functor to the Karoubi envelopes is braided.
* `CategoryTheory.Idempotents.functorExtension₂_obj_full_of_full`: it is full when the functor is.
* `TensorCat.exists_lift_negligibleCompletion`: the induced functor.
* `TensorCat.exists_lift_negligibleCompletion_of_forall`: the same without fullness, for a functor
  that kills what the traces of its values do not see.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

universe w v v' u u'

namespace CategoryTheory.Idempotents

/-- The extension of a full functor to the Karoubi envelopes is full. -/
theorem functorExtension₂_obj_full_of_full {C : Type u} [Category.{v} C] {D : Type u'}
    [Category.{v'} D] (G : C ⥤ D) [G.Full] : ((functorExtension₂ C D).obj G).Full where
  map_surjective {P Q} h := by
    obtain ⟨f, hf⟩ := G.map_surjective (h.f : G.obj P.X ⟶ G.obj Q.X)
    refine ⟨⟨P.p ≫ f ≫ Q.p, by simp only [Category.assoc, Karoubi.idem, Karoubi.idem_assoc]⟩, ?_⟩
    apply Karoubi.Hom.ext
    change G.map (P.p ≫ f ≫ Q.p) = h.f
    rw [G.map_comp, G.map_comp, hf]
    exact h.comm

namespace Karoubi

attribute [local instance] monoidalCategory braidedCategory

/-- The extension of a braided functor to the Karoubi envelopes is braided. -/
@[instance_reducible]
def functorExtensionBraided {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D] (G : C ⥤ D)
    [G.Braided] : ((functorExtension₂ C D).obj G).Braided :=
  { functorExtensionMonoidal G with
    braided := fun P Q => by
      apply Hom.ext
      change ((G.map P.p ⊗ₘ G.map Q.p) ≫ μ G P.X Q.X) ≫
          G.map ((P.p ⊗ₘ Q.p) ≫ (β_ P.X Q.X).hom) =
        ((G.map P.p ⊗ₘ G.map Q.p) ≫ (β_ (G.obj P.X) (G.obj Q.X)).hom) ≫
          ((G.map Q.p ⊗ₘ G.map P.p) ≫ μ G Q.X P.X)
      rw [G.map_comp, Category.assoc, ← μ_natural_assoc, Functor.LaxBraided.braided,
        Category.assoc, ← BraidedCategory.braiding_naturality_assoc] }

end Karoubi

end CategoryTheory.Idempotents

namespace TensorCat

open Idempotents

attribute [local instance] Karoubi.monoidalCategory Karoubi.braidedCategory
  Karoubi.rightRigidCategory Karoubi.linear Karoubi.monoidalPreadditiveB Karoubi.monoidalLinear

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D] [RightRigidCategory D]
  [Preadditive D] [Linear k D] [MonoidalPreadditive D]
  [IsIdempotentComplete D] {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}

/-- **Functors out of the purified idempotent completion.**  A braided linear functor into an
idempotent complete category that preserves the twists, kills only the zero endomorphism of the
unit and kills every morphism whose composites all have trace zero in the target induces a
faithful such functor on the quotient of the idempotent completion by the morphisms with
vanishing trace pairing, which is full if the functor is. -/
theorem exists_lift_negligibleCompletion_of_forall (G : C ⥤ D) [G.Braided] [G.Additive]
    [G.Linear k] (h : PreservesTwist G θ θ') (h1 : ∀ a : 𝟙_ C ⟶ 𝟙_ C, G.map a = 0 → a = 0)
    (hG : ∀ {X Y : C} (f : X ⟶ Y), (∀ g : Y ⟶ X, ribbonTrace θ' (G.map (f ≫ g)) = 0) →
      G.map f = 0)
    (I : TensorIdeal k (Karoubi C))
    (hI : ∀ {P Q : Karoubi C} (f : P ⟶ Q),
      f ∈ I.hom P Q ↔ ∀ g : Q ⟶ P, ribbonTrace (Karoubi.natIsoId θ) (f ≫ g) = 0) :
    ∃ (H : I.Quotient ⥤ D) (_ : H.Braided), H.Additive ∧ H.Linear k ∧ (G.Full → H.Full) ∧
      H.Faithful ∧ PreservesTwist H (TensorIdeal.Quotient.natIsoId I (Karoubi.natIsoId θ)) θ' ∧
      ∀ (X : C) (p : X ⟶ X) (hp : p ≫ p = p),
        ∃ (i : H.obj (I.quotientFunctor.obj ⟨X, p, hp⟩) ⟶ G.obj X)
          (r : G.obj X ⟶ H.obj (I.quotientFunctor.obj ⟨X, p, hp⟩)),
          i ≫ r = 𝟙 _ ∧ r ≫ i = G.map p := by
  let K := (functorExtension₂ C D).obj G
  have : K.Additive := { map_add := fun {_ _ f g} => Karoubi.hom_ext _ _ (G.map_add) }
  have : K.Linear k := { map_smul := fun f r => Karoubi.hom_ext _ _ (Functor.map_smul G r f.f) }
  let _ : K.Braided := Karoubi.functorExtensionBraided G
  let q : D ≌ Karoubi D := toKaroubiEquivalence D
  have : q.functor.Additive := inferInstanceAs (toKaroubi D).Additive
  have : q.functor.Linear k := { map_smul := fun _ _ => Karoubi.hom_ext _ _ rfl }
  let _ : q.functor.Braided := Karoubi.toKaroubiBraided
  let _ := inverseBraided q
  let F := K ⋙ q.inverse
  -- the component of the twist of `D` at an image
  have hq : ∀ Z : Karoubi D,
      q.inverse.map ((Karoubi.natIsoId θ').hom.app Z) = θ'.hom.app (q.inverse.obj Z) := by
    intro Z
    apply q.functor.map_injective
    rw [q.fun_inv_map]
    apply Karoubi.Hom.ext
    change (q.counit.app Z).f ≫ (Z.p ≫ θ'.hom.app Z.X) ≫ (q.counitInv.app Z).f =
      θ'.hom.app (q.inverse.obj Z)
    have hn : (q.counit.app Z).f ≫ θ'.hom.app Z.X =
        θ'.hom.app (q.inverse.obj Z) ≫ (q.counit.app Z).f := θ'.hom.naturality _
    have hi : (q.counit.app Z).f ≫ (q.counitInv.app Z).f = 𝟙 _ :=
      congrArg Karoubi.Hom.f (q.counitIso.hom_inv_id_app Z)
    have hcp : (q.counit.app Z).f ≫ Z.p = (q.counit.app Z).f := Karoubi.comp_p _
    rw [Category.assoc, reassoc_of% hcp, reassoc_of% hn]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hi).trans (Category.comp_id _))
  have hF : PreservesTwist F (Karoubi.natIsoId θ) θ' := by
    intro P
    refine (congrArg q.inverse.map (Karoubi.Hom.ext ?_)).trans (hq (K.obj P))
    change G.map (P.p ≫ θ.hom.app P.X) = G.map P.p ≫ θ'.hom.app (G.obj P.X)
    rw [G.map_comp, h P.X]
  have h1F : ∀ a : 𝟙_ (Karoubi C) ⟶ 𝟙_ (Karoubi C), F.map a = 0 → a = 0 := by
    intro a ha
    have hK : K.map a = 0 := q.inverse.map_injective (ha.trans (q.inverse.map_zero _ _).symm)
    exact Karoubi.hom_ext _ _ (h1 a.f (congrArg Karoubi.Hom.f hK))
  have hiff : ∀ {P Q : Karoubi C} (f : P ⟶ Q), f ∈ I.hom P Q ↔ F.map f = 0 := by
    intro P Q f
    refine (hI f).trans ⟨fun hf => ?_, fun hf g => ribbonTrace_comp_eq_zero_of_map_eq_zero F hF
      h1F hf g⟩
    -- the trace of an image in the completion is that of the image of its morphism
    have htr : ∀ (R : Karoubi C) (u : R ⟶ R),
        ribbonTrace θ' (F.map u) = ribbonTrace θ' (G.map u.f) := by
      intro R u
      rw [show F.map u = (q.counit.app (K.obj R)).f ≫ G.map u.f ≫
          (q.counitInv.app (K.obj R)).f from
        congrArg Karoubi.Hom.f (q.fun_inv_map _ _ (K.map u))]
      refine (ribbonTrace_comm θ' (q.counit.app (K.obj R)).f
        (G.map u.f ≫ (q.counitInv.app (K.obj R)).f)).trans ?_
      refine (congrArg (ribbonTrace θ') (Category.assoc _ _ _)).trans ?_
      have hc : (q.counitInv.app (K.obj R)).f ≫ (q.counit.app (K.obj R)).f = G.map R.p :=
        congrArg Karoubi.Hom.f (q.counitIso.inv_hom_id_app (K.obj R))
      refine (congrArg (fun z => ribbonTrace θ' (G.map u.f ≫ z)) hc).trans ?_
      exact congrArg (ribbonTrace θ')
        ((G.map_comp _ _).symm.trans (congrArg G.map (Karoubi.comp_p u)))
    refine (congrArg q.inverse.map (Karoubi.hom_ext (K.map f) 0 ?_)).trans (q.inverse.map_zero _ _)
    refine hG f.f fun g => ?_
    let g' : Q ⟶ P := ⟨Q.p ≫ g ≫ P.p, by simp only [Category.assoc, Karoubi.idem,
      Karoubi.idem_assoc]⟩
    have h0 : ribbonTrace θ' (G.map (f ≫ g').f) = 0 := by
      rw [← htr, ribbonTrace_map F hF, hf g', F.map_zero, Limits.zero_comp, Limits.comp_zero]
    rw [← h0]
    change _ = ribbonTrace θ' (G.map (f.f ≫ Q.p ≫ g ≫ P.p))
    rw [reassoc_of% (Karoubi.comp_p f), ← Category.assoc, G.map_comp (f.f ≫ g),
      ribbonTrace_comm θ' (G.map (f.f ≫ g)) (G.map P.p), ← G.map_comp,
      reassoc_of% (Karoubi.p_comp f)]
  have hG' : ∀ {P Q : Karoubi C} (f : P ⟶ Q), f ∈ I.hom P Q → F.map f = 0 := fun f => (hiff f).1
  refine ⟨I.lift F hG', I.liftBraided F hG', I.lift_additive F hG', I.lift_linear F hG',
    fun _ => ?_, I.lift_faithful F hG' (fun f => (hiff f).2),
    ?_, fun X p hp => ?_⟩
  · have : K.Full := functorExtension₂_obj_full_of_full G
    exact I.lift_full F hG' (fun g => F.map_surjective g)
  · rintro ⟨P⟩
    exact hF P
  · let Z : Karoubi D := K.obj ⟨X, p, hp⟩
    refine ⟨(q.counit.app Z).f, (q.counitInv.app Z).f,
      congrArg Karoubi.Hom.f (q.counitIso.hom_inv_id_app Z),
      congrArg Karoubi.Hom.f (q.counitIso.inv_hom_id_app Z)⟩

/-- A full braided linear functor into an idempotent complete category without negligible
morphisms, preserving the twists and killing only the zero endomorphism of the unit, induces a
fully faithful such functor on the quotient of the idempotent completion by the morphisms with
vanishing trace pairing. -/
theorem exists_lift_negligibleCompletion (G : C ⥤ D) [G.Braided] [G.Additive] [G.Linear k]
    [G.Full] (h : PreservesTwist G θ θ') (h1 : ∀ a : 𝟙_ C ⟶ 𝟙_ C, G.map a = 0 → a = 0)
    (hD : ∀ {X Y : D} (f : X ⟶ Y), (∀ g : Y ⟶ X, ribbonTrace θ' (f ≫ g) = 0) → f = 0)
    (I : TensorIdeal k (Karoubi C))
    (hI : ∀ {P Q : Karoubi C} (f : P ⟶ Q),
      f ∈ I.hom P Q ↔ ∀ g : Q ⟶ P, ribbonTrace (Karoubi.natIsoId θ) (f ≫ g) = 0) :
    ∃ (H : I.Quotient ⥤ D) (_ : H.Braided), H.Additive ∧ H.Linear k ∧ H.Full ∧ H.Faithful ∧
      PreservesTwist H (TensorIdeal.Quotient.natIsoId I (Karoubi.natIsoId θ)) θ' ∧
      ∀ (X : C) (p : X ⟶ X) (hp : p ≫ p = p),
        ∃ (i : H.obj (I.quotientFunctor.obj ⟨X, p, hp⟩) ⟶ G.obj X)
          (r : G.obj X ⟶ H.obj (I.quotientFunctor.obj ⟨X, p, hp⟩)),
          i ≫ r = 𝟙 _ ∧ r ≫ i = G.map p := by
  have hker : ∀ {X Y : C} (f : X ⟶ Y),
      (∀ g : Y ⟶ X, ribbonTrace θ' (G.map (f ≫ g)) = 0) → G.map f = 0 := fun f hf =>
    hD _ fun u => by
      obtain ⟨g, rfl⟩ := G.map_surjective u
      rw [← G.map_comp]
      exact hf g
  obtain ⟨H, hB, hA, hL, hF, hFa, hP, hr⟩ :=
    exists_lift_negligibleCompletion_of_forall G h h1 hker I hI
  exact ⟨H, hB, hA, hL, hF inferInstance, hFa, hP, hr⟩

end TensorCat
