/-
Objects of a purified idempotent completion that a functor sends to the unit object.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Braided
import Canon.TensorCat.QuotientPivotal
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.NegligibleCompletion
import Canon.Lemmas.TensorCat.InvertibleIso
import Canon.Lemmas.TensorCat.QuotientBraided

/-!
# Objects that a functor sends to the unit

Let `G : C ⥤ D` be a braided linear functor that preserves the twists, let `C` have only scalar
endomorphisms of the unit and let `I` consist of the morphisms of the idempotent completion of `C`
with vanishing trace pairing.  The morphisms killed by `G` are in `I`, so an idempotent of `C`
whose image is the unit of `D` becomes in the quotient an invertible transparent object of
dimension `1` with trivial twist.

## Main results

* `SkeinStructure.Purification.quotient_map_eq_of_map_eq`: the quotient sees no more than `G`.
* `SkeinStructure.Purification.isInvertible_of_retract_unit`,
  `SkeinStructure.Purification.isTransparent_of_retract_unit`,
  `SkeinStructure.Purification.twist_of_retract_unit`,
  `SkeinStructure.Purification.ribbonDim_of_retract_unit`: the object of such an idempotent.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe w v v' u u'

namespace SkeinStructure.Purification

open Idempotents TensorCat

attribute [local instance] Karoubi.monoidalCategory Karoubi.braidedCategory
  Karoubi.rightRigidCategory Karoubi.linear Karoubi.monoidalPreadditiveB Karoubi.monoidalLinear

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D] [RightRigidCategory D]
  [Preadditive D] [Linear k D] [MonoidalPreadditive D]
  {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}
  (G : C ⥤ D) [G.Braided] [G.Additive] [G.Linear k] (h : PreservesTwist G θ θ')
  (hne : 𝟙 (𝟙_ D) ≠ 0) (hend : ∀ a : 𝟙_ C ⟶ 𝟙_ C, ∃ c : k, a = c • 𝟙 _)
  (I : TensorIdeal k (Karoubi C))
  (hI : ∀ {P Q : Karoubi C} (f : P ⟶ Q),
    (∀ g : Q ⟶ P, ribbonTrace (Karoubi.natIsoId θ) (f ≫ g) = 0) → f ∈ I.hom P Q)

include hne in
omit [RightRigidCategory C] [RightRigidCategory D] [MonoidalPreadditive C]
  [MonoidalLinear k C] [MonoidalPreadditive D] [G.Additive] in
/-- The functor kills only the zero multiple of the identity of the unit. -/
theorem eq_zero_of_map_smul_id_eq_zero {c : k} (hc : G.map (c • 𝟙 (𝟙_ C)) = 0) : c = 0 := by
  rw [G.map_smul, G.map_id, smul_eq_zero] at hc
  refine hc.resolve_right fun h0 => hne ?_
  rw [← Functor.Monoidal.ε_η G, ← Category.comp_id (Functor.LaxMonoidal.ε G), h0,
    Limits.comp_zero, Limits.zero_comp]

include h hne hend hI in
/-- Morphisms with the same image under the functor are equal in the quotient. -/
theorem quotient_map_eq_of_map_eq {P Q : Karoubi C} {f g : P ⟶ Q}
    (hfg : G.map f.f = G.map g.f) : I.quotientFunctor.map f = I.quotientFunctor.map g := by
  let K := (functorExtension₂ C D).obj G
  have : K.Additive := { map_add := fun {_ _ f g} => Karoubi.hom_ext _ _ (G.map_add) }
  let _ : K.Braided := Karoubi.functorExtensionBraided G
  have hK : PreservesTwist K (Karoubi.natIsoId θ) (Karoubi.natIsoId θ') := fun P =>
    Karoubi.Hom.ext (by
      change G.map (P.p ≫ θ.hom.app P.X) = G.map P.p ≫ θ'.hom.app (G.obj P.X)
      rw [G.map_comp, h P.X])
  refine (I.quotientFunctor_map_eq_iff f g).2 (hI _ fun u => ?_)
  refine ribbonTrace_comp_eq_zero_of_map_eq_zero K hK (fun a ha => ?_)
    ((K.map_sub).trans (sub_eq_zero.2 (Karoubi.hom_ext (K.map f) (K.map g) hfg))) u
  refine Karoubi.hom_ext _ _ ?_
  obtain ⟨c, hc⟩ := hend a.f
  have h0 : G.map a.f = 0 := congrArg Karoubi.Hom.f ha
  rw [hc] at h0
  rw [hc, eq_zero_of_map_smul_id_eq_zero G hne h0, zero_smul]
  rfl

variable {X : C} {p : X ⟶ X} (hp : p ≫ p = p) (i : 𝟙_ D ⟶ G.obj X) (r : G.obj X ⟶ 𝟙_ D)
  (hir : i ≫ r = 𝟙 _) (hri : r ≫ i = G.map p)

include hir hri in
omit [BraidedCategory C] [BraidedCategory D] [RightRigidCategory C] [RightRigidCategory D]
  [MonoidalPreadditive C] [MonoidalLinear k C] [MonoidalPreadditive D] [G.Braided]
  [Preadditive C] [Preadditive D] [G.Additive] in
/-- The image of the idempotent in the completion of the target is the unit. -/
theorem nonempty_image_iso_unit [G.Monoidal] :
    Nonempty (((functorExtension₂ C D).obj G).obj ⟨X, p, hp⟩ ≅ 𝟙_ (Karoubi D)) := by
  refine ⟨⟨⟨r, ?_⟩, ⟨i, ?_⟩, Karoubi.hom_ext _ _ hri, Karoubi.hom_ext _ _ hir⟩⟩
  · change G.map p ≫ r ≫ 𝟙 (𝟙_ D) = r
    rw [Category.comp_id, ← hri, Category.assoc, hir, Category.comp_id]
  · change 𝟙 (𝟙_ D) ≫ i ≫ G.map p = i
    rw [Category.id_comp, ← hri, ← Category.assoc, hir, Category.id_comp]

include h hne hend hI hir hri in
/-- **The object of the idempotent is invertible.** -/
theorem isInvertible_of_retract_unit :
    IsInvertible (I.quotientFunctor.obj ⟨X, p, hp⟩) := by
  let K := (functorExtension₂ C D).obj G
  have : K.Additive := { map_add := fun {_ _ f g} => Karoubi.hom_ext _ _ (G.map_add) }
  have : K.Linear k := { map_smul := fun f r => Karoubi.hom_ext _ _ (Functor.map_smul G r f.f) }
  let _ : K.Braided := Karoubi.functorExtensionBraided G
  let P : Karoubi C := ⟨X, p, hp⟩
  obtain ⟨e⟩ := nonempty_image_iso_unit G hp i r hir hri
  let _ : ExactPairing (K.obj P) (K.obj Pᘁ) := Functor.Monoidal.mapExactPairing K P Pᘁ
  obtain ⟨hε, hη⟩ := ExactPairing.isIso_of_tensorIso (X := K.obj P) (Y' := K.obj Pᘁ)
    (tensorIso e (Iso.refl (𝟙_ _)) ≪≫ λ_ _) (tensorIso (Iso.refl (𝟙_ _)) e ≪≫ λ_ _)
  have hε' : IsIso (Functor.LaxMonoidal.μ K (Pᘁ) P ≫ K.map (ε_ P Pᘁ) ≫
      Functor.OplaxMonoidal.η K) := hε
  have hη' : IsIso (Functor.LaxMonoidal.ε K ≫ K.map (η_ P Pᘁ) ≫
      Functor.OplaxMonoidal.δ K P (Pᘁ)) := hη
  have : IsIso (K.map (ε_ P Pᘁ)) := by
    have h' := IsIso.of_isIso_comp_left (Functor.LaxMonoidal.μ K (Pᘁ) P)
      (K.map (ε_ P Pᘁ) ≫ Functor.OplaxMonoidal.η K)
    exact IsIso.of_isIso_comp_right (K.map (ε_ P Pᘁ)) (Functor.OplaxMonoidal.η K)
  have : IsIso (K.map (η_ P Pᘁ)) := by
    have h' := IsIso.of_isIso_comp_left (Functor.LaxMonoidal.ε K)
      (K.map (η_ P Pᘁ) ≫ Functor.OplaxMonoidal.δ K P (Pᘁ))
    exact IsIso.of_isIso_comp_right (K.map (η_ P Pᘁ)) (Functor.OplaxMonoidal.δ K P (Pᘁ))
  set u := ε_ P Pᘁ
  set w := η_ P Pᘁ ≫ (β_ P Pᘁ).hom with hw
  have hKw : IsIso (K.map w) := by
    rw [hw, K.map_comp]
    infer_instance
  obtain ⟨c, hc⟩ := hend (w ≫ u).f
  have hwu : w ≫ u = c • 𝟙 (𝟙_ (Karoubi C)) := Karoubi.hom_ext _ _ hc
  have hc0 : c ≠ 0 := by
    rintro rfl
    have h0 : K.map (w ≫ u) = 0 := by rw [hwu, zero_smul, K.map_zero]
    have h1 : 𝟙 (K.obj (𝟙_ (Karoubi C))) = 0 := by
      have : IsIso (K.map (w ≫ u)) := by
        rw [K.map_comp]
        infer_instance
      exact (IsIso.hom_inv_id (K.map (w ≫ u))).symm.trans
        ((congrArg (· ≫ inv (K.map (w ≫ u))) h0).trans Limits.zero_comp)
    have h2 : G.map ((1 : k) • 𝟙 (𝟙_ C)) = 0 := by
      rw [one_smul]
      exact congrArg Karoubi.Hom.f h1
    exact one_ne_zero (eq_zero_of_map_smul_id_eq_zero G hne h2)
  have hone : w ≫ (c⁻¹ • u) = 𝟙 _ := by
    rw [Linear.comp_smul, hwu, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  have htwo : I.quotientFunctor.map ((c⁻¹ • u) ≫ w) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_id]
    refine quotient_map_eq_of_map_eq G h hne hend I hI
      (congrArg Karoubi.Hom.f (show K.map ((c⁻¹ • u) ≫ w) = K.map (𝟙 _) from ?_))
    rw [← cancel_epi (K.map w), ← K.map_comp, ← Category.assoc, hone, Category.id_comp,
      ← K.map_comp, Category.comp_id]
  have hqu : IsIso (I.quotientFunctor.map u) := by
    have : IsIso (I.quotientFunctor.map (c⁻¹ • u)) :=
      ⟨I.quotientFunctor.map w, by rw [← I.quotientFunctor.map_comp, htwo],
        by rw [← I.quotientFunctor.map_comp, hone, I.quotientFunctor.map_id]⟩
    have e' : I.quotientFunctor.map u = c • I.quotientFunctor.map (c⁻¹ • u) := by
      rw [← I.quotientFunctor.map_smul, smul_smul, mul_inv_cancel₀ hc0, one_smul]
    rw [e']
    exact ⟨c⁻¹ • inv (I.quotientFunctor.map (c⁻¹ • u)),
      by rw [Linear.smul_comp, Linear.comp_smul, IsIso.hom_inv_id, smul_smul,
        mul_inv_cancel₀ hc0, one_smul],
      by rw [Linear.smul_comp, Linear.comp_smul, IsIso.inv_hom_id, smul_smul,
        inv_mul_cancel₀ hc0, one_smul]⟩
  have hqη : IsIso (I.quotientFunctor.map (η_ P Pᘁ)) := by
    have hqw : IsIso (I.quotientFunctor.map w) :=
      ⟨I.quotientFunctor.map (c⁻¹ • u),
        by rw [← I.quotientFunctor.map_comp, hone, I.quotientFunctor.map_id],
        by rw [← I.quotientFunctor.map_comp, htwo]⟩
    rw [hw, I.quotientFunctor.map_comp] at hqw
    exact IsIso.of_isIso_comp_right (I.quotientFunctor.map (η_ P Pᘁ))
      (I.quotientFunctor.map (β_ P Pᘁ).hom)
  let q := Functor.Monoidal.mapExactPairing I.quotientFunctor P Pᘁ
  refine ⟨_, q, ?_, ?_⟩
  · change IsIso (Functor.LaxMonoidal.μ I.quotientFunctor (Pᘁ) P ≫ _ ≫
      Functor.OplaxMonoidal.η I.quotientFunctor)
    infer_instance
  · change IsIso (Functor.LaxMonoidal.ε I.quotientFunctor ≫ _ ≫
      Functor.OplaxMonoidal.δ I.quotientFunctor P (Pᘁ))
    infer_instance

include h hne hend hI hir hri in
/-- **The object of the idempotent is transparent.** -/
theorem isTransparent_of_retract_unit :
    BraidedCategory.IsTransparent (I.quotientFunctor.obj ⟨X, p, hp⟩) := by
  rintro ⟨Q⟩
  let K := (functorExtension₂ C D).obj G
  let _ : K.Braided := Karoubi.functorExtensionBraided G
  let P : Karoubi C := ⟨X, p, hp⟩
  refine (I.quotientFunctor.map_comp (β_ P Q).hom (β_ Q P).hom).symm.trans
    ((quotient_map_eq_of_map_eq G h hne hend I hI (congrArg Karoubi.Hom.f
      (show K.map ((β_ P Q).hom ≫ (β_ Q P).hom) = K.map (𝟙 _) from ?_))).trans
      (I.quotientFunctor.map_id _))
  obtain ⟨e⟩ := nonempty_image_iso_unit G hp i r hir hri
  rw [K.map_comp, Functor.map_braiding, Functor.map_braiding, Category.assoc, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, K.map_id]
  have key : (β_ (K.obj P) (K.obj Q)).hom ≫ (β_ (K.obj Q) (K.obj P)).hom = 𝟙 _ := by
    rw [← cancel_epi (e.inv ▷ K.obj Q), BraidedCategory.braiding_naturality_left_assoc,
      BraidedCategory.braiding_naturality_right, braiding_tensorUnit_left,
      braiding_tensorUnit_right, Category.comp_id, Category.assoc, Category.assoc,
      Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% key, Functor.Monoidal.δ_μ]

variable (hθ' : IsTwist θ')

include h hne hend hI hri hθ' in
/-- **The twist of the object is trivial.** -/
theorem twist_of_retract_unit :
    (TensorIdeal.Quotient.natIsoId I (Karoubi.natIsoId θ)).hom.app
      (I.quotientFunctor.obj ⟨X, p, hp⟩) = 𝟙 _ := by
  refine (quotient_map_eq_of_map_eq G h hne hend I hI (f := (Karoubi.natIsoId θ).hom.app _)
    (g := 𝟙 (⟨X, p, hp⟩ : Karoubi C)) ?_).trans (I.quotientFunctor.map_id _)
  change G.map (p ≫ θ.hom.app X) = G.map p
  have hn : i ≫ θ'.hom.app (G.obj X) = i := by
    have := θ'.hom.naturality i
    rw [hθ'.app_unit] at this
    exact this.trans (Category.id_comp i)
  rw [G.map_comp, h X, ← hri, Category.assoc, hn]

include h hne hend hir hri hθ' in
omit [MonoidalPreadditive C] [MonoidalLinear k C] [MonoidalPreadditive D] in
/-- The dimension of the idempotent is the identity of the unit, before purification. -/
theorem ribbonDim_karoubi_of_retract_unit :
    ribbonDim (Karoubi.natIsoId θ) (⟨X, p, hp⟩ : Karoubi C) = 𝟙 _ := by
  let K := (functorExtension₂ C D).obj G
  let _ : K.Braided := Karoubi.functorExtensionBraided G
  have hK : PreservesTwist K (Karoubi.natIsoId θ) (Karoubi.natIsoId θ') := fun P =>
    Karoubi.Hom.ext (by
      change G.map (P.p ≫ θ.hom.app P.X) = G.map P.p ≫ θ'.hom.app (G.obj P.X)
      rw [G.map_comp, h P.X])
  obtain ⟨e⟩ := nonempty_image_iso_unit G hp i r hir hri
  have h1 : K.map (ribbonDim (Karoubi.natIsoId θ) (⟨X, p, hp⟩ : Karoubi C)) = 𝟙 _ := by
    have hd := ribbonDim_map K hK ⟨X, p, hp⟩
    rw [ribbonDim_eq_of_iso _ e, ribbonDim_unit _ (Karoubi.isTwist_natIsoId hθ').app_unit] at hd
    rw [← cancel_epi (Functor.LaxMonoidal.ε K), ← cancel_mono (Functor.OplaxMonoidal.η K),
      Category.assoc, ← hd]
    simp
  obtain ⟨c, hc⟩ := hend (ribbonDim (Karoubi.natIsoId θ) (⟨X, p, hp⟩ : Karoubi C)).f
  have hc1 : c = 1 := sub_eq_zero.1 (eq_zero_of_map_smul_id_eq_zero G hne (by
    rw [sub_smul, one_smul, G.map_sub, ← hc, sub_eq_zero]
    exact congrArg Karoubi.Hom.f h1))
  exact Karoubi.hom_ext _ _ (hc.trans (by rw [hc1, one_smul]; rfl))

include h hne hend hir hri hθ' in
omit [MonoidalPreadditive D] in
/-- **The dimension of the object is the identity of the unit.** -/
theorem ribbonDim_of_retract_unit :
    letI := I.quotientRightRigid
    ribbonDim (TensorIdeal.Quotient.natIsoId I (Karoubi.natIsoId θ))
      (I.quotientFunctor.obj ⟨X, p, hp⟩) = 𝟙 _ := by
  rw [ribbonDim_map I.quotientFunctor (θ := Karoubi.natIsoId θ) (fun _ => rfl) ⟨X, p, hp⟩,
    ribbonDim_karoubi_of_retract_unit G h hne hend hp i r hir hri hθ', I.quotientFunctor.map_id]
  simp

end SkeinStructure.Purification

end
