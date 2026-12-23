/-
The scheme glued from the members of a stable affine cover.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.SmoothVariety
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# The scheme of a stable affine cover

The spectra of the rings of functions of the members of a cover glue to a scheme, in which the
members are affine opens that meet in members and have the given functions.

## Main definitions and results

* `FurtherTheory.EquivariantSheaf.coverScheme`: the scheme.
* `FurtherTheory.EquivariantSheaf.member`: the members, with `isAffineOpen_member`, `iSup_member`
  and `member_inf_member`.
* `FurtherTheory.EquivariantSheaf.sectionsHom`: their functions, with `map_sectionsHom`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

noncomputable section

namespace FurtherTheory.EquivariantSheaf

variable {P : Type} [Preorder P] (X : GradedRingDiagram P)

/-- The spectra of the rings of a diagram, with the maps given by restriction. -/
def specDiagram : Pᵒᵖ ⥤ Scheme.{0} where
  obj U := Spec (.of (X.ring U.unop))
  map f := Spec.map (CommRingCat.ofHom (X.res (leOfHom f.unop)).toRingHom)
  map_id U := by
    rw [← Spec.map_id]
    exact congrArg _ (CommRingCat.hom_ext (RingHom.ext fun x => X.res_self U.unop x))
  map_comp f g := by
    rw [← Spec.map_comp]
    exact congrArg _ (CommRingCat.hom_ext (RingHom.ext fun x =>
      (X.res_trans (leOfHom g.unop) (leOfHom f.unop) x).symm))

variable [hX : IsSmoothVariety X]

/-- A smaller member is cut out by one function. -/
theorem exists_isLocalizationAway {U V : P} (h : U ≤ V) : ∃ g : X.ring U,
    letI := (X.res h).toRingHom.toAlgebra
    IsLocalization.Away g (X.ring V) := by
  obtain ⟨g, hg⟩ := hX.exists_function h
  have h1 := hg (le_refl U) h ⟨by rintro _ (rfl | rfl); exacts [le_rfl, h],
    fun T hT => hT (Set.mem_insert V {U})⟩
  rw [X.res_self] at h1
  exact ⟨g, h1⟩

instance {U V : Pᵒᵖ} (f : U ⟶ V) : IsOpenImmersion ((specDiagram X).map f) := by
  obtain ⟨g, hg⟩ := exists_isLocalizationAway X (leOfHom f.unop)
  let := (X.res (leOfHom f.unop)).toRingHom.toAlgebra
  exact IsOpenImmersion.of_isLocalization g

omit hX in
/-- A function that cuts out a member is invertible on it. -/
theorem isUnit_res_of_exists_function {U V : P} (h : U ≤ V) {g : X.ring U}
    (hg : ∀ {W T : P} (hW : U ≤ W) (hT : W ≤ T), IsLUB {V, W} T →
      letI := (X.res hT).toRingHom.toAlgebra
      IsLocalization.Away (X.res hW g) (X.ring T)) : IsUnit (X.res h g) := by
  have h1 := hg h le_rfl ⟨by rintro _ (rfl | rfl) <;> exact le_rfl,
    fun T hT => hT (Set.mem_insert V {V})⟩
  let := (X.res (le_refl V)).toRingHom.toAlgebra
  exact X.res_self V (X.res h g) ▸ IsLocalization.Away.algebraMap_isUnit (X.res h g)

instance : (specDiagram X ⋙ Scheme.forget).IsLocallyDirected where
  cond {i j k} fi fj xi xj hx := by
    obtain ⟨W, hW⟩ := hX.exists_isLUB i.unop j.unop
    have hi : i.unop ≤ W := hW.1 (Set.mem_insert _ _)
    have hj : j.unop ≤ W := hW.1 (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    obtain ⟨g, hg⟩ := hX.exists_function (leOfHom fi.unop)
    have h1 := hg (leOfHom fj.unop) hj hW
    have h2 := isUnit_res_of_exists_function X (leOfHom fi.unop) hg
    let := (X.res hj).toRingHom.toAlgebra
    have h3 : (xj : PrimeSpectrum (X.ring j.unop)) ∈
        PrimeSpectrum.basicOpen (X.res (leOfHom fj.unop) g) := by
      intro h0
      have h4 : g ∈ ((specDiagram X).map fj xj : PrimeSpectrum (X.ring k.unop)).asIdeal := h0
      have h5 : g ∈ ((specDiagram X).map fi xi : PrimeSpectrum (X.ring k.unop)).asIdeal :=
        (show (specDiagram X).map fi xi = (specDiagram X).map fj xj from hx) ▸ h4
      exact (xi : PrimeSpectrum (X.ring i.unop)).2.ne_top (Ideal.eq_top_of_isUnit_mem _ h5 h2)
    obtain ⟨x, hx'⟩ := (PrimeSpectrum.localization_away_comap_range (X.ring W)
      (X.res (leOfHom fj.unop) g)).ge h3
    let y : (specDiagram X).obj (op W) := x
    have hy : (specDiagram X).map (homOfLE hj).op y = xj := hx'
    refine ⟨op W, (homOfLE hi).op, (homOfLE hj).op, y, ?_, hy⟩
    apply ((specDiagram X).map fi).isOpenEmbedding.injective
    refine Eq.trans ?_ (show (specDiagram X).map fj xj = (specDiagram X).map fi xi from hx.symm)
    rw [← hy]
    show (specDiagram X).map fi ((specDiagram X).map (homOfLE hi).op y) = _
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Functor.map_comp, ← Functor.map_comp,
      Subsingleton.elim ((homOfLE hi).op ≫ fi) ((homOfLE hj).op ≫ fj)]

/-- The scheme glued from the spectra of the rings of a diagram. -/
def coverScheme : Scheme.{0} :=
  colimit (specDiagram X)

/-- The inclusion of a member of the cover. -/
def memberHom (U : P) : Spec (.of (X.ring U)) ⟶ coverScheme X :=
  colimit.ι (specDiagram X) (op U)

instance (U : P) : IsOpenImmersion (memberHom X U) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (specDiagram X) (op U)))

/-- A member of the cover, as an open subscheme. -/
def member (U : P) : (coverScheme X).Opens :=
  (memberHom X U).opensRange

/-- The members are compatible with restriction. -/
theorem specMap_memberHom {U V : P} (h : U ≤ V) :
    Spec.map (CommRingCat.ofHom (X.res h).toRingHom) ≫ memberHom X U = memberHom X V :=
  colimit.w (specDiagram X) (homOfLE h).op

theorem member_anti {U V : P} (h : U ≤ V) : member X V ≤ member X U := by
  rintro _ ⟨x, rfl⟩
  rw [← specMap_memberHom X h]
  exact ⟨_, rfl⟩

/-- The members are affine. -/
theorem isAffineOpen_member (U : P) : IsAffineOpen (member X U) :=
  isAffineOpen_opensRange (memberHom X U)

/-- The members cover. -/
theorem iSup_member : ⨆ U, member X U = ⊤ :=
  top_unique fun x _ => by
    obtain ⟨U, y, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (specDiagram X) x
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨U.unop, y, rfl⟩

/-- Members meet in members. -/
theorem member_inf_member {U V W : P} (h : IsLUB {U, V} W) :
    member X U ⊓ member X V = member X W := by
  refine le_antisymm ?_ (le_inf (member_anti X (h.1 (Set.mem_insert _ _)))
    (member_anti X (h.1 (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
  rintro x ⟨⟨y, rfl⟩, z, hz⟩
  obtain ⟨T, f, g, t, rfl, rfl⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff (specDiagram X)).1 hz
  have hT : W ≤ T.unop :=
    h.2 (by rintro _ (rfl | rfl); exacts [leOfHom g.unop, leOfHom f.unop])
  refine member_anti X hT ⟨t, ?_⟩
  rw [← specMap_memberHom X (leOfHom g.unop)]
  rfl

theorem top_le_preimage_member (U : P) : ⊤ ≤ memberHom X U ⁻¹ᵁ member X U :=
  fun x _ => ⟨x, rfl⟩

/-- The functions on a member, as elements of the ring of the diagram. -/
def sectionsHom (U : P) : Γ(coverScheme X, member X U) ⟶ CommRingCat.of (X.ring U) :=
  (memberHom X U).appLE (member X U) ⊤ (top_le_preimage_member X U) ≫ (Scheme.ΓSpecIso _).hom

instance (U : P) : IsIso (sectionsHom X U) := by
  have h1 := (memberHom X U).isIso_app (member X U) le_rfl
  have h2 : ⊤ = memberHom X U ⁻¹ᵁ member X U := (Scheme.Hom.preimage_opensRange _).symm
  have h3 : IsIso ((Spec (CommRingCat.of (X.ring U))).presheaf.map (eqToHom h2).op) :=
    inferInstance
  exact inferInstanceAs (IsIso (((memberHom X U).app (member X U) ≫
    (Spec (CommRingCat.of (X.ring U))).presheaf.map (eqToHom h2).op) ≫
      (Scheme.ΓSpecIso _).hom))

/-- The functions on a member restrict as in the diagram. -/
theorem map_sectionsHom {U V : P} (h : U ≤ V) :
    (coverScheme X).presheaf.map (homOfLE (member_anti X h)).op ≫ sectionsHom X V =
      sectionsHom X U ≫ CommRingCat.ofHom (X.res h).toRingHom := by
  rw [sectionsHom, sectionsHom, Category.assoc, ← Scheme.ΓSpecIso_naturality, ← Category.assoc,
    Scheme.Hom.map_appLE, ← Category.assoc]
  refine congrArg (· ≫ (Scheme.ΓSpecIso (CommRingCat.of (X.ring V))).hom) ?_
  have key {A B C : Scheme.{0}} {f : A ⟶ B} {g : B ⟶ C} {k : A ⟶ C} (hk : f ≫ g = k)
      (W : C.Opens) (hW : ⊤ ≤ g ⁻¹ᵁ W) (hW' : ⊤ ≤ k ⁻¹ᵁ W) :
      k.appLE W ⊤ hW' = g.appLE W ⊤ hW ≫ f.appTop := by
    subst hk
    exact (Scheme.Hom.appLE_comp_appLE f g W ⊤ ⊤ hW le_rfl).symm.trans
      (congrArg (g.appLE W ⊤ hW ≫ ·) (Scheme.Hom.app_eq_appLE f).symm)
  exact key (specMap_memberHom X h) _ _ _

end FurtherTheory.EquivariantSheaf

end
