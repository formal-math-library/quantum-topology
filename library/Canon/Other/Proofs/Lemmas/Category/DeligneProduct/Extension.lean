import Canon.Other.Proofs.Category.RightExactLinear
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Extending families of functors along a base of a category

A functor `b : E ⥤ P` is a base for right exact linear functors when natural transformations of
such functors out of `P` are the ones of their restrictions to `E`, and every object of `P` is the
cokernel of a morphism between values of `b`. A Deligne product is such a base for its pairs.
Families of functors on `E` then extend to families of functors on `P`, and right exactness in the
parameter is inherited from the values of `b`, as a pointwise cokernel of right exact functors is
right exact.
-/

open CategoryTheory Limits

namespace Canon

universe w v v₁ v₂ v₃ u u₁ u₂ u₃

variable {k : Type w} [CommRing k]

/-- A pointwise cokernel of right exact linear functors is right exact linear. -/
theorem isRightExactLinear_of_isColimit {J : Type u₁} [Category.{v₁} J] [Abelian J] [Linear k J]
    {A : Type u₂} [Category.{v₂} A] [Abelian A] [Linear k A] {S T R : J ⥤ A}
    (hS : IsRightExactLinear k S) (hT : IsRightExactLinear k T) (σ : S ⟶ T) (π : T ⟶ R)
    (hw : ∀ j, σ.app j ≫ π.app j = 0)
    (hc : ∀ j, Nonempty (IsColimit (CokernelCofork.ofπ (π.app j) (hw j)))) :
    IsRightExactLinear k R := by
  obtain ⟨_, _, _⟩ := hS
  obtain ⟨_, _, _⟩ := hT
  have hepi : ∀ j, Epi (π.app j) := fun j ↦
    ⟨fun {_} g g' h ↦ Cofork.IsColimit.hom_ext (hc j).some h⟩
  have : R.Additive := ⟨fun {X Y f g} ↦ by
    rw [← cancel_epi (π.app X), ← π.naturality, T.map_add, Preadditive.add_comp,
      π.naturality, π.naturality, ← Preadditive.comp_add]⟩
  refine ⟨this, ⟨fun {X Y} f r ↦ by
    rw [← cancel_epi (π.app X), ← π.naturality, T.map_smul, Linear.smul_comp, π.naturality,
      Linear.comp_smul]⟩, ?_⟩
  refine (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi R).2 fun X hX ↦ ?_
  have hTX := (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi T).1 inferInstance X hX
  have := hX.epi_g
  have : Epi (S.map X.g) := inferInstance
  have : Epi (T.map X.g) := hTX.2
  have heR : Epi (R.map X.g) := by
    have : Epi (π.app X.X₂ ≫ R.map X.g) := by
      rw [← π.naturality]
      infer_instance
    exact epi_of_epi (π.app X.X₂) _
  obtain ⟨cT⟩ := (ShortComplex.exact_and_epi_g_iff_g_is_cokernel (X.map T)).1 hTX
  have : Epi (X.map R).g := heR
  refine (ShortComplex.exact_and_epi_g_iff_g_is_cokernel (X.map R)).2
    ⟨CokernelCofork.IsColimit.ofπ' _ (X.map R).zero fun {Q} u' hu' ↦ ?_⟩
  let u : R.obj X.X₂ ⟶ Q := u'
  have hu : R.map X.f ≫ u = 0 := hu'
  have hπu : T.map X.f ≫ π.app X.X₂ ≫ u = 0 := by rw [π.naturality_assoc, hu, comp_zero]
  let d := CokernelCofork.IsColimit.desc' cT (π.app X.X₂ ≫ u) hπu
  let d' : T.obj X.X₃ ⟶ Q := d.1
  have hd : T.map X.g ≫ d' = π.app X.X₂ ≫ u := d.2
  have hσ : σ.app X.X₃ ≫ d' = 0 := by
    rw [← cancel_epi (S.map X.g), σ.naturality_assoc, hd, reassoc_of% hw X.X₂, zero_comp,
      comp_zero]
  let e := CokernelCofork.IsColimit.desc' (hc X.X₃).some d' hσ
  let e' : R.obj X.X₃ ⟶ Q := e.1
  have he : π.app X.X₃ ≫ e' = d' := e.2
  exact ⟨e', by
    change R.map X.g ≫ e' = u
    rw [← cancel_epi (π.app X.X₂), ← π.naturality_assoc, he, hd]⟩

/-- A functor isomorphic to a right exact linear one is right exact linear. -/
theorem isRightExactLinear_of_natIso {J : Type u₁} [Category.{v₁} J] [Preadditive J] [Linear k J]
    {A : Type u₂} [Category.{v₂} A] [Preadditive A] [Linear k A] {F G : J ⥤ A} (e : F ≅ G)
    (hF : IsRightExactLinear k F) : IsRightExactLinear k G := by
  obtain ⟨_, _, _⟩ := hF
  have : G.Additive := Functor.additive_of_iso e
  exact ⟨this, Functor.linear_of_iso k e, preservesFiniteColimits_of_natIso e⟩

variable (k) {E : Type u₁} [Category.{v₁} E] {P : Type u} [Category.{v} P] [Abelian P]
  [Linear k P]

/-- A functor which determines the natural transformations of right exact linear functors out of
its target. -/
structure IsTransformationBase (b : E ⥤ P) : Prop where
  bijective : ∀ (A : Type u) [Category.{v} A] [Abelian A] [Linear k A] (G G' : P ⥤ A),
    IsRightExactLinear k G → IsRightExactLinear k G' →
      Function.Bijective fun η : G ⟶ G' ↦ Functor.whiskerLeft b η

/-- A functor which determines the natural transformations of right exact linear functors out of
its target and presents every object of it. -/
structure IsExtensionBase (b : E ⥤ P) : Prop extends IsTransformationBase k b where
  presentation : ∀ Z : P, ∃ (x y : E) (g : b.obj x ⟶ b.obj y) (π : b.obj y ⟶ Z) (h : g ≫ π = 0),
    Nonempty (IsColimit (CokernelCofork.ofπ π h))

variable {k}

namespace IsTransformationBase

variable {b : E ⥤ P} (hb : IsTransformationBase k b)
  {A : Type u} [Category.{v} A] [Abelian A] [Linear k A] {G G' : P ⥤ A}
include hb

/-- Transformations which agree on the base are equal. -/
theorem natTrans_ext (hG : IsRightExactLinear k G) (hG' : IsRightExactLinear k G')
    {η θ : G ⟶ G'} (h : ∀ x, η.app (b.obj x) = θ.app (b.obj x)) : η = θ :=
  (hb.bijective A G G' hG hG').1 (NatTrans.ext (funext h))

/-- Natural families which agree on the base are equal. -/
theorem app_eq (hG : IsRightExactLinear k G) (hG' : IsRightExactLinear k G')
    (f g : ∀ p, G.obj p ⟶ G'.obj p)
    (hf : ∀ {p q} (u : p ⟶ q), G.map u ≫ f q = f p ≫ G'.map u)
    (hg : ∀ {p q} (u : p ⟶ q), G.map u ≫ g q = g p ≫ G'.map u)
    (h : ∀ x, f (b.obj x) = g (b.obj x)) (p : P) : f p = g p :=
  congr_app (hb.natTrans_ext hG hG' (η := ⟨f, fun _ _ u ↦ hf u⟩) (θ := ⟨g, fun _ _ u ↦ hg u⟩) h) p

/-- A transformation on the base extends. -/
theorem exists_natTrans (hG : IsRightExactLinear k G) (hG' : IsRightExactLinear k G')
    (θ : b ⋙ G ⟶ b ⋙ G') : ∃ η : G ⟶ G', ∀ x, η.app (b.obj x) = θ.app x := by
  obtain ⟨η, hη⟩ := (hb.bijective A G G' hG hG').2 θ
  exact ⟨η, congr_app hη⟩

/-- An isomorphism on the base extends. -/
theorem exists_natIso (hG : IsRightExactLinear k G) (hG' : IsRightExactLinear k G')
    (θ : b ⋙ G ≅ b ⋙ G') : ∃ η : G ≅ G', ∀ x, η.hom.app (b.obj x) = θ.hom.app x := by
  obtain ⟨η, hη⟩ := hb.exists_natTrans hG hG' θ.hom
  obtain ⟨η', hη'⟩ := hb.exists_natTrans hG' hG θ.inv
  refine ⟨⟨η, η', hb.natTrans_ext hG hG fun x ↦ ?_, hb.natTrans_ext hG' hG' fun x ↦ ?_⟩, hη⟩
  · rw [NatTrans.comp_app, hη, hη', Iso.hom_inv_id_app]
    rfl
  · rw [NatTrans.comp_app, hη, hη', Iso.inv_hom_id_app]
    rfl

end IsTransformationBase

namespace IsExtensionBase

variable {b : E ⥤ P} (hb : IsExtensionBase k b)
  {A : Type u} [Category.{v} A] [Abelian A] [Linear k A] {G G' : P ⥤ A}
include hb

/-- A family of functors on the base, each of which is the restriction of a right exact linear
functor, is the restriction of a family of such functors. -/
theorem exists_parametrized {J : Type u₂} [Category.{v₂} J] (F : J ⥤ E ⥤ A)
    (hF : ∀ j, ∃ G : P ⥤ A, IsRightExactLinear k G ∧ Nonempty (b ⋙ G ≅ F.obj j)) :
    ∃ T : J ⥤ P ⥤ A, (∀ j, IsRightExactLinear k (T.obj j)) ∧
      Nonempty (T ⋙ (Functor.whiskeringLeft E P A).obj b ≅ F) := by
  choose G hG e using hF
  choose M hM using fun (j j' : J) (f : j ⟶ j') ↦
    hb.exists_natTrans (hG j) (hG j') ((e j).some.hom ≫ F.map f ≫ (e j').some.inv)
  have hM' : ∀ j j' (f : j ⟶ j') x, (M j j' f).app (b.obj x) =
      (e j).some.hom.app x ≫ (F.map f).app x ≫ (e j').some.inv.app x := fun j j' f x ↦ by
    rw [hM]
    rfl
  let T : J ⥤ P ⥤ A :=
    { obj := G
      map := fun f ↦ M _ _ f
      map_id := fun j ↦ hb.natTrans_ext (hG j) (hG j) fun x ↦ by
        rw [hM', F.map_id, NatTrans.id_app, Category.id_comp, Iso.hom_inv_id_app]
        rfl
      map_comp := fun f g ↦ hb.natTrans_ext (hG _) (hG _) fun x ↦ by
        rw [hM', NatTrans.comp_app, hM', hM', F.map_comp, NatTrans.comp_app]
        simp only [Category.assoc, Iso.inv_hom_id_app_assoc] }
  refine ⟨T, hG, ⟨NatIso.ofComponents (fun j ↦ (e j).some) fun {j j'} f ↦ ?_⟩⟩
  ext x
  change (M j j' f).app (b.obj x) ≫ (e j').some.hom.app x = (e j).some.hom.app x ≫ (F.map f).app x
  rw [hM', Category.assoc, Category.assoc, Iso.inv_hom_id_app]
  exact congrArg (_ ≫ ·) (Category.comp_id _)

/-- A family of right exact linear functors on the target is right exact linear in the parameter
as soon as it is at the values of the base. -/
theorem isRightExactLinear_flip {J : Type u₂} [Category.{v₂} J] [Abelian J] [Linear k J]
    (T : J ⥤ P ⥤ A) (hT : ∀ j, IsRightExactLinear k (T.obj j))
    (hTb : ∀ x, IsRightExactLinear k (T.flip.obj (b.obj x))) (Z : P) :
    IsRightExactLinear k (T.flip.obj Z) := by
  obtain ⟨x, y, g, π, hw, ⟨hc⟩⟩ := hb.presentation Z
  have hw' : ∀ j, (T.flip.map g).app j ≫ (T.flip.map π).app j = 0 := fun j ↦ by
    have := (hT j).additive
    change (T.obj j).map g ≫ (T.obj j).map π = 0
    rw [← Functor.map_comp, hw, Functor.map_zero]
  refine isRightExactLinear_of_isColimit (hTb x) (hTb y) (T.flip.map g) (T.flip.map π) hw'
    fun j ↦ ?_
  have := (hT j).additive
  have := (hT j).preservesFiniteColimits
  exact ⟨CokernelCofork.mapIsColimit _ hc (T.obj j)⟩

/-- A cokernel of restrictions of right exact linear functors is such a restriction: if this
holds of a family on the base at the values of the base, it holds at every object. -/
theorem exists_extension_of_presentation {E' : Type u₂} [Category.{v₂} E'] {P' : Type u}
    [Category.{v} P'] [Abelian P'] [Linear k P'] {b' : E' ⥤ P'} (hb' : IsExtensionBase k b')
    (T : P ⥤ E' ⥤ A) (hT : ∀ y, IsRightExactLinear k (T.flip.obj y))
    (hTb : ∀ x, ∃ G : P' ⥤ A, IsRightExactLinear k G ∧ Nonempty (b' ⋙ G ≅ T.obj (b.obj x)))
    (Z : P) : ∃ G : P' ⥤ A, IsRightExactLinear k G ∧ Nonempty (b' ⋙ G ≅ T.obj Z) := by
  obtain ⟨x, y, g, π, hw, ⟨hc⟩⟩ := hb.presentation Z
  obtain ⟨S, hS, ⟨eS⟩⟩ := hTb x
  obtain ⟨R, hR, ⟨eR⟩⟩ := hTb y
  obtain ⟨σ, hσ⟩ := hb'.exists_natTrans hS hR (eS.hom ≫ T.map g ≫ eR.inv)
  let Q : P' ⥤ A := cokernel σ
  have hwσ : ∀ z, σ.app z ≫ (cokernel.π σ).app z = 0 := fun z ↦
    congr_app (cokernel.condition σ) z
  have hcσ : ∀ z, Nonempty (IsColimit (CokernelCofork.ofπ ((cokernel.π σ).app z) (hwσ z))) :=
    fun z ↦ ⟨CokernelCofork.mapIsColimit _ (cokernelIsCokernel σ) ((evaluation P' A).obj z)⟩
  refine ⟨Q, isRightExactLinear_of_isColimit hS hR σ _ hwσ hcσ, ?_⟩
  have hT₀ : ∀ z, (T.flip.obj z).Additive := fun z ↦ (hT z).additive
  have hT₁ : ∀ z, PreservesFiniteColimits (T.flip.obj z) := fun z ↦
    (hT z).preservesFiniteColimits
  let hcT : ∀ z, IsColimit (CokernelCofork.ofπ ((T.map π).app z) (f := (T.map g).app z)
      (by change (T.flip.obj z).map g ≫ (T.flip.obj z).map π = 0
          rw [← Functor.map_comp, hw, Functor.map_zero])) := fun z ↦
    CokernelCofork.mapIsColimit _ hc (T.flip.obj z)
  have hsq : ∀ z, σ.app (b'.obj z) ≫ eR.hom.app z = eS.hom.app z ≫ (T.map g).app z := fun z ↦ by
    rw [hσ, NatTrans.comp_app, NatTrans.comp_app, Category.assoc, Category.assoc,
      Iso.inv_hom_id_app]
    exact congrArg (_ ≫ ·) (Category.comp_id _)
  let i : ∀ z, (b' ⋙ Q).obj z ≅ (T.obj Z).obj z := fun z ↦
    CokernelCofork.mapIsoOfIsColimit (hcσ (b'.obj z)).some (hcT z)
      (Arrow.isoMk (eS.app z) (eR.app z) (hsq z).symm)
  have hi : ∀ z, (cokernel.π σ).app (b'.obj z) ≫ (i z).hom = eR.hom.app z ≫ (T.map π).app z :=
    fun z ↦ CokernelCofork.π_mapOfIsColimit (hcσ (b'.obj z)).some _ _
  refine ⟨NatIso.ofComponents i fun {z z'} f ↦ ?_⟩
  have : Epi ((cokernel.π σ).app (b'.obj z)) :=
    ⟨fun {_} g g' h ↦ Cofork.IsColimit.hom_ext (hcσ _).some h⟩
  rw [← cancel_epi ((cokernel.π σ).app (b'.obj z)), reassoc_of% hi z, Functor.comp_map,
    ← (cokernel.π σ).naturality_assoc, hi z', ← (T.map π).naturality f]
  exact eR.hom.naturality_assoc f _

/-- A family on two bases which in each variable is a restriction of right exact linear functors
is the restriction of a bifunctor which is right exact linear in each variable. -/
theorem exists_bifunctor {E' : Type u₂} [Category.{v₂} E'] {P' : Type u}
    [Category.{v} P'] [Abelian P'] [Linear k P'] {b' : E' ⥤ P'} (hb' : IsExtensionBase k b')
    (F : E ⥤ E' ⥤ A)
    (hl : ∀ x, ∃ G : P' ⥤ A, IsRightExactLinear k G ∧ Nonempty (b' ⋙ G ≅ F.obj x))
    (hr : ∀ y, ∃ G : P ⥤ A, IsRightExactLinear k G ∧ Nonempty (b ⋙ G ≅ F.flip.obj y)) :
    ∃ (T : P ⥤ P' ⥤ A), (∀ Z, IsRightExactLinear k (T.obj Z)) ∧
      (∀ Z', IsRightExactLinear k (T.flip.obj Z')) ∧
      ∃ e : ∀ x y, (T.obj (b.obj x)).obj (b'.obj y) ≅ (F.obj x).obj y,
        (∀ {x x'} (f : x ⟶ x') y,
          (T.map (b.map f)).app (b'.obj y) ≫ (e x' y).hom = (e x y).hom ≫ (F.map f).app y) ∧
        ∀ x {y y'} (g : y ⟶ y'),
          (T.obj (b.obj x)).map (b'.map g) ≫ (e x y').hom = (e x y).hom ≫ (F.obj x).map g := by
  obtain ⟨R, hR, ⟨eR⟩⟩ := hb.exists_parametrized F.flip hr
  let e₀ : ∀ x y, (R.obj y).obj (b.obj x) ≅ (F.obj x).obj y := fun x y ↦ (eR.app y).app x
  have e₁ : ∀ x, R.flip.obj (b.obj x) ≅ F.obj x := fun x ↦
    NatIso.ofComponents (fun y ↦ e₀ x y) fun g ↦ congr_app (eR.hom.naturality g) x
  have hext : ∀ Z, ∃ G : P' ⥤ A, IsRightExactLinear k G ∧ Nonempty (b' ⋙ G ≅ R.flip.obj Z) :=
    fun Z ↦ hb.exists_extension_of_presentation hb' R.flip (fun y ↦ hR y) (fun x ↦ by
      obtain ⟨G, hG, ⟨i⟩⟩ := hl x
      exact ⟨G, hG, ⟨i ≪≫ (e₁ x).symm⟩⟩) Z
  obtain ⟨T, hT, ⟨eT⟩⟩ := hb'.exists_parametrized R.flip hext
  refine ⟨T, hT, hb'.isRightExactLinear_flip T hT fun y ↦ ?_,
    fun x y ↦ (eT.app (b.obj x)).app y ≪≫ e₀ x y, fun {x x'} f y ↦ ?_, fun x {y y'} g ↦ ?_⟩
  · exact isRightExactLinear_of_natIso (NatIso.ofComponents (fun Z ↦ ((eT.app Z).app y).symm)
      fun {Z Z'} u ↦ (congr_app (eT.inv.naturality u) y)) (hR y)
  · have h₁ : (T.map (b.map f)).app (b'.obj y) ≫ (eT.hom.app (b.obj x')).app y =
        (eT.hom.app (b.obj x)).app y ≫ (R.obj y).map (b.map f) :=
      congr_app (eT.hom.naturality (b.map f)) y
    have h₂ : (R.obj y).map (b.map f) ≫ (e₀ x' y).hom = (e₀ x y).hom ≫ (F.map f).app y :=
      (eR.hom.app y).naturality f
    simp only [Iso.trans_hom, Iso.app_hom, Category.assoc, reassoc_of% h₁, h₂]
  · have h₁ : (T.obj (b.obj x)).map (b'.map g) ≫ (eT.hom.app (b.obj x)).app y' =
        (eT.hom.app (b.obj x)).app y ≫ (R.map g).app (b.obj x) :=
      (eT.hom.app (b.obj x)).naturality g
    have h₂ : (R.map g).app (b.obj x) ≫ (e₀ x y').hom = (e₀ x y).hom ≫ (F.obj x).map g :=
      congr_app (eR.hom.naturality g) x
    simp only [Iso.trans_hom, Iso.app_hom, Category.assoc, reassoc_of% h₁, h₂]

end IsExtensionBase

/-- The identity functor is an extension base. -/
theorem isExtensionBase_id : IsExtensionBase k (𝟭 P) where
  bijective _ _ _ _ _ _ _ _ := ⟨fun _ _ h ↦ h, fun θ ↦ ⟨θ, rfl⟩⟩
  presentation Z := ⟨Z, Z, 0, 𝟙 Z, zero_comp,
    ⟨CokernelCofork.IsColimit.ofπ _ zero_comp (fun u _ ↦ u) (fun u _ ↦ Category.id_comp u)
      fun _ _ m hm ↦ (Category.id_comp m).symm.trans hm⟩⟩

end Canon
