import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.CommonZeros

/-!
# The functors of restriction to a closed part

The quotients of sheaves by the sections that vanish off an open part of a site form an exact
functor. It is the restriction to the complement.

## Main definitions

* `WebsterWilliamson.closedPart hP`: the functor.
* `WebsterWilliamson.closedPartπ hP`: the quotient map.
* `WebsterWilliamson.closedPartMap h`: the maps for a larger open part.
-/

universe w v u

open CategoryTheory Limits Opposite StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type w} [Ring R]
  [HasSheafify J (ModuleCat.{w} R)] {P Q : ObjectProperty C}
  (hP : ∀ ⦃X Y : C⦄, (X ⟶ Y) → P Y → P X) {hQ : ∀ ⦃X Y : C⦄, (X ⟶ Y) → Q Y → Q X}

section Sheaf

variable (X : Sheaf J (ModuleCat.{w} R))

/-- The quotient of a sheaf by the sections that vanish off an open part. -/
def closedPartObj : Sheaf J (ModuleCat.{w} R) := (exists_isOpenQuotient hP X).choose

/-- The quotient map. -/
def toClosedPart : X ⟶ closedPartObj hP X := (exists_isOpenQuotient hP X).choose_spec.choose

theorem isOpenQuotient_toClosedPart : IsOpenQuotient hP (toClosedPart hP X) :=
  (exists_isOpenQuotient hP X).choose_spec.choose_spec

instance : Epi (toClosedPart hP X) := (isOpenQuotient_toClosedPart hP X).epi

end Sheaf

variable {hP} {X Y : Sheaf J (ModuleCat.{w} R)}

/-- The map of quotients for a morphism of sheaves and a larger open part. -/
def closedPartHom (h : P ≤ Q) (f : X ⟶ Y) : closedPartObj hP X ⟶ closedPartObj hQ Y :=
  ((isOpenQuotient_toClosedPart hP X).exists_comp_eq (isOpenQuotient_toClosedPart hQ Y) h f).choose

@[reassoc]
theorem toClosedPart_closedPartHom (h : P ≤ Q) (f : X ⟶ Y) :
    toClosedPart hP X ≫ closedPartHom h f = f ≫ toClosedPart hQ Y :=
  ((isOpenQuotient_toClosedPart hP X).exists_comp_eq (isOpenQuotient_toClosedPart hQ Y) h
    f).choose_spec

theorem eq_closedPartHom (h : P ≤ Q) (f : X ⟶ Y) {g : closedPartObj hP X ⟶ closedPartObj hQ Y}
    (hg : toClosedPart hP X ≫ g = f ≫ toClosedPart hQ Y) : g = closedPartHom h f :=
  (cancel_epi (toClosedPart hP X)).1 (hg.trans (toClosedPart_closedPartHom h f).symm)

theorem closedPartHom_id (h : P ≤ P) :
    closedPartHom (hP := hP) (hQ := hP) h (𝟙 X) = 𝟙 (closedPartObj hP X) :=
  (eq_closedPartHom h _ ((Category.comp_id _).trans (Category.id_comp _).symm)).symm

theorem closedPartHom_comp {P' : ObjectProperty C} {hP' : ∀ ⦃X Y : C⦄, (X ⟶ Y) → P' Y → P' X}
    (h : P ≤ Q) (h' : Q ≤ P') (f : X ⟶ Y) {Z : Sheaf J (ModuleCat.{w} R)} (g : Y ⟶ Z) :
    closedPartHom (hP := hP) h f ≫ closedPartHom (hP := hQ) (hQ := hP') h' g =
      closedPartHom (h.trans h') (f ≫ g) := by
  refine eq_closedPartHom _ _ ?_
  rw [toClosedPart_closedPartHom_assoc, toClosedPart_closedPartHom, Category.assoc]

variable (hP) in
/-- The restriction of sheaves to the complement of an open part. -/
def closedPart : Sheaf J (ModuleCat.{w} R) ⥤ Sheaf J (ModuleCat.{w} R) where
  obj := closedPartObj hP
  map := closedPartHom le_rfl
  map_id _ := closedPartHom_id le_rfl
  map_comp f g := (closedPartHom_comp le_rfl le_rfl f g).symm

variable (hP) in
/-- The restriction of a sheaf is a quotient. -/
def closedPartπ : 𝟭 (Sheaf J (ModuleCat.{w} R)) ⟶ closedPart hP where
  app := toClosedPart hP
  naturality _ _ f := (toClosedPart_closedPartHom le_rfl f).symm

/-- The restriction to a smaller closed part. -/
def closedPartMap (h : P ≤ Q) : closedPart (J := J) (R := R) hP ⟶ closedPart hQ where
  app X := closedPartHom h (𝟙 X)
  naturality X Y f := by
    refine (closedPartHom_comp le_rfl h f (𝟙 Y)).trans (Eq.trans ?_
      (closedPartHom_comp h le_rfl (𝟙 X) f).symm)
    rw [Category.comp_id, Category.id_comp]

theorem closedPartMap_id (h : P ≤ P) :
    closedPartMap (J := J) (R := R) h = 𝟙 (closedPart hP) :=
  NatTrans.ext (funext fun _ ↦ closedPartHom_id h)

theorem closedPartMap_comp {P' : ObjectProperty C} {hP' : ∀ ⦃X Y : C⦄, (X ⟶ Y) → P' Y → P' X}
    (h : P ≤ Q) (h' : Q ≤ P') : closedPartMap (J := J) (R := R) (hP := hP) (hQ := hQ) h ≫
      closedPartMap (hQ := hP') h' = closedPartMap (h.trans h') :=
  NatTrans.ext (funext fun X ↦ (closedPartHom_comp h h' (𝟙 X) (𝟙 X)).trans
    (congrArg (closedPartHom (h.trans h')) (Category.comp_id (𝟙 X))))

instance : (closedPart (J := J) (R := R) hP).Additive where
  map_add {X Y f g} := by
    refine (eq_closedPartHom le_rfl (f + g) ((Preadditive.comp_add ..).trans ?_)).symm
    rw [Preadditive.add_comp]
    exact congrArg₂ (· + ·) (toClosedPart_closedPartHom le_rfl f)
      (toClosedPart_closedPartHom le_rfl g)

section Exact

variable [J.WEqualsLocallyBijective (ModuleCat.{w} R)]
  [J.HasSheafCompose (forget (ModuleCat.{w} R))]

/-- The sections of the restriction to a closed part are sections of the sheaf locally. -/
theorem exists_toClosedPart_eq {q : C} (y : (closedPartObj hP X).obj.obj (op q)) :
    ∃ T ∈ J q, ∀ ⦃q' : C⦄ (f : q' ⟶ q), T f →
      ∃ x, (toClosedPart hP X).hom.app (op q') x = (closedPartObj hP X).obj.map f.op y := by
  have : Sheaf.IsLocallySurjective (toClosedPart hP X) :=
    (Sheaf.isLocallySurjective_iff_epi' _ _).2 inferInstance
  exact ⟨_, Presheaf.imageSieve_mem J (toClosedPart hP X).hom y, fun _ _ h ↦ h⟩

/-- The restriction to a closed part is exact. -/
theorem shortExact_map_closedPart {S : ShortComplex (Sheaf J (ModuleCat.{w} R))}
    (hS : S.ShortExact) : (S.map (closedPart hP)).ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  let f := closedPartHom (hP := hP) (hQ := hP) le_rfl S.f
  let g := closedPartHom (hP := hP) (hQ := hP) le_rfl S.g
  have hf {q : Cᵒᵖ} (x : S.X₁.obj.obj q) :
      f.hom.app q ((toClosedPart hP S.X₁).hom.app q x) =
        (toClosedPart hP S.X₂).hom.app q (S.f.hom.app q x) :=
    ConcreteCategory.congr_hom (congr(($(toClosedPart_closedPartHom le_rfl S.f)).hom.app q)) x
  have hg {q : Cᵒᵖ} (x : S.X₂.obj.obj q) :
      g.hom.app q ((toClosedPart hP S.X₂).hom.app q x) =
        (toClosedPart hP S.X₃).hom.app q (S.g.hom.app q x) :=
    ConcreteCategory.congr_hom (congr(($(toClosedPart_closedPartHom le_rfl S.g)).hom.app q)) x
  have hf' {q : Cᵒᵖ} : Function.Injective (S.f.hom.app q) :=
    have := (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj q).map_mono S.f
    (ModuleCat.mono_iff_injective (S.f.hom.app q)).1 this
  have hS' {q : Cᵒᵖ} (x : S.X₂.obj.obj q) (hx : S.g.hom.app q x = 0) :
      ∃ y, S.f.hom.app q y = x :=
    (ShortComplex.moduleCat_exact_iff _).1 (hS.exact.map_of_mono_of_preservesKernel
      (sheafToPresheaf J (ModuleCat.{w} R) ⋙ (evaluation _ _).obj q) hS.mono_f inferInstance) x hx
  have key {q q' : C} (e : q' ⟶ q) {X Y : Sheaf J (ModuleCat.{w} R)} (f : X ⟶ Y)
      (x : X.obj.obj (op q)) : f.hom.app (op q') (X.obj.map e.op x) =
        Y.obj.map e.op (f.hom.app (op q) x) :=
    ConcreteCategory.congr_hom (f.hom.naturality e.op) x
  have h₁ : Mono f := mono_of_injective fun q ↦ (injective_iff_map_eq_zero
      (f.hom.app q).hom).2 fun y hy ↦ by
    obtain ⟨T, hT, h⟩ := exists_toClosedPart_eq (q := q.unop) y
    refine section_ext _ hT fun q' e he ↦ ?_
    obtain ⟨x, hx⟩ := h e he
    rw [map_zero, ← hx, (isOpenQuotient_toClosedPart hP S.X₁).app_eq_zero_iff]
    refine J.superset_covering ?_
      (((isOpenQuotient_toClosedPart hP S.X₂).app_eq_zero_iff (S.f.hom.app _ x)).1 ?_)
    · exact fun r e' ↦ .imp_right fun h ↦ hf' ((key e' S.f x).trans (h.trans (map_zero _).symm))
    · rw [← hf, hx]
      exact (key e f y).trans ((congrArg _ hy).trans (map_zero _))
  have h₂ : Epi g := epi_of_epi_fac (toClosedPart_closedPartHom le_rfl S.g)
  refine { exact := exact_of_locally _ fun q y hy ↦ ?_, mono_f := h₁, epi_g := h₂ }
  obtain ⟨T, hT, h⟩ := exists_toClosedPart_eq (hP := hP) y
  refine ⟨Presheaf.imageSieve f.hom y, J.transitive hT _ fun q' e he ↦ ?_, fun _ _ h ↦ h⟩
  obtain ⟨x, hx⟩ := h e he
  refine J.superset_covering ?_
    (((isOpenQuotient_toClosedPart hP S.X₃).app_eq_zero_iff (S.g.hom.app _ x)).1 ?_)
  · rintro r e' h
    have hx' : (closedPartObj hP S.X₂).obj.map (e' ≫ e).op y =
        (toClosedPart hP S.X₂).hom.app _ (S.X₂.obj.map e'.op x) :=
      (ConcreteCategory.congr_hom ((closedPartObj hP S.X₂).obj.map_comp e.op e'.op) y).trans
        ((congrArg _ hx.symm).trans (key e' _ x).symm)
    obtain h | h := h
    · refine ⟨0, (map_zero _).trans (hx'.trans ?_).symm⟩
      exact (isOpenQuotient_toClosedPart hP S.X₂).app_eq_zero h _
    · obtain ⟨x', h⟩ := hS' _ ((key e' S.g x).trans h)
      exact ⟨(toClosedPart hP S.X₁).hom.app _ x', (hf x').trans ((congrArg _ h).trans hx'.symm)⟩
  · rw [← hg, hx]
    exact (key e g y).trans ((congrArg _ hy).trans (map_zero _))

theorem exact_closedPart : PreservesFiniteLimits (closedPart (J := J) (R := R) hP) ∧
    PreservesFiniteColimits (closedPart (J := J) (R := R) hP) :=
  ((closedPart (J := J) (R := R) hP).exact_tfae.out 0 3).1 fun _ ↦ shortExact_map_closedPart

instance : PreservesFiniteLimits (closedPart (J := J) (R := R) hP) := exact_closedPart.1

instance : PreservesFiniteColimits (closedPart (J := J) (R := R) hP) := exact_closedPart.2

end Exact

namespace IsOpenQuotient

variable {s : X ⟶ Y} (hs : IsOpenQuotient hP s)

/-- Every quotient by the sections that vanish off the open part is the restriction. -/
def closedPartIso : closedPartObj hP X ≅ Y :=
  ((isOpenQuotient_toClosedPart hP X).exists_iso hs).choose

@[reassoc (attr := simp)]
theorem toClosedPart_closedPartIso_hom : toClosedPart hP X ≫ hs.closedPartIso.hom = s :=
  ((isOpenQuotient_toClosedPart hP X).exists_iso hs).choose_spec

theorem closedPartHom_comp_closedPartIso_hom {X' Y' : Sheaf J (ModuleCat.{w} R)} {s' : X' ⟶ Y'}
    (hs' : IsOpenQuotient hQ s') (h : P ≤ Q) {f : X ⟶ X'} {g : Y ⟶ Y'} (w : s ≫ g = f ≫ s') :
    closedPartHom h f ≫ hs'.closedPartIso.hom = hs.closedPartIso.hom ≫ g := by
  rw [← cancel_epi (toClosedPart hP X), toClosedPart_closedPartHom_assoc,
    toClosedPart_closedPartIso_hom, toClosedPart_closedPartIso_hom_assoc, w]

end IsOpenQuotient

end WebsterWilliamson
