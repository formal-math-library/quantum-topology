import Canon.Lemmas.EtaleDuality.AffineComparison
import Canon.Lemmas.StatementNotions.WebsterWilliamson.SmallSite.Stratification
import Canon.StatementNotions.WebsterWilliamson.SimplicialSheaf
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Locally constant sheaves on affine étale schemes

A sheaf of modules on the affine étale schemes over a scheme `X` gives an abelian sheaf on the étale
site of `X`. On a subset of `X`, one of them is locally constant with finite stalks if and only if
the other is.

## Main definitions

* `WebsterWilliamson.SmallSite.affineSpectrum X`: the functor that takes an affine étale scheme to
  its space.
* `WebsterWilliamson.SmallSite.abelianSheaf X R`: the abelian sheaf on the étale site.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry Scheme EtaleDuality
open EtaleDuality.AffineEtale (ring ringMap)

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace WebsterWilliamson.SmallSite

section

variable (R : Type) [CommRing R] (X : Scheme.{0})

/-- The forgetful functor from modules to abelian groups has a left adjoint. -/
instance : PreservesLimitsOfSize.{0, 1} (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}) :=
  ((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).asEquivalence.symm.toAdjunction.comp
    (ModuleCat.extendRestrictScalarsAdj.{0, 0, 0} (algebraMap ℤ R))).rightAdjoint_preservesLimits

instance : X.smallEtaleTopology.HasSheafCompose (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}) :=
  hasSheafCompose_of_preservesLimitsOfSize _

/-- The abelian sheaf on the étale site of a sheaf of modules on the affine étale schemes. -/
abbrev abelianSheaf : Sheaf (Scheme.AffineEtale.topology X) (ModuleCat.{0} R) ⥤
    Sheaf X.smallEtaleTopology AddCommGrpCat.{0} :=
  (Scheme.AffineEtale.sheafEquiv X _).functor ⋙
    sheafCompose _ (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})

/-- The functor that takes an affine étale scheme to its space. -/
def affineSpectrum : X.AffineEtale ⥤ TopCat.{0} where
  obj c := .of (PrimeSpectrum (ring c))
  map f := TopCat.ofHom ⟨_, PrimeSpectrum.continuous_comap (ringMap f).hom⟩

end

/-- A finitely generated module is finite, if an element `a` with finite quotient `R/a` kills it. -/
theorem finite_span {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {a : R}
    [Finite (R ⧸ Ideal.span {a})] (h : ∀ x : M, a • x = 0) {A : Set M} (hA : A.Finite) :
    Finite (Submodule.span R A) := by
  have ha : Module.IsTorsionBySet R (Submodule.span R A) (Ideal.span {a}) :=
    (Module.isTorsionBySet_span_singleton_iff _).2 fun x ↦ Subtype.ext (h x)
  let := ha.module
  have : Module.Finite R (Submodule.span R A) := .span_of_finite R hA
  have : IsScalarTower R (R ⧸ Ideal.span {a}) (Submodule.span R A) := ha.isScalarTower
  have : Module.Finite (R ⧸ Ideal.span {a}) (Submodule.span R A) := .of_restrictScalars_finite R _ _
  exact Module.finite_of_finite (R ⧸ Ideal.span {a})

variable {R : Type} [CommRing R] {X : Scheme.{0}}
  {K : Sheaf (Scheme.AffineEtale.topology X) (ModuleCat.{0} R)} {c d : X.AffineEtale}

variable (K c) in
/-- The sections of a sheaf over an affine étale scheme. -/
def sectionEquiv : K.obj.obj (op c) ≃+
    ((abelianSheaf R X).obj K).obj.obj (op ((Scheme.AffineEtale.Spec _).obj c)) :=
  (affineSection K c).toLinearEquiv.toAddEquiv

theorem map_sectionEquiv (f : c ⟶ d) (s : K.obj.obj (op d)) :
    ((abelianSheaf R X).obj K).obj.map ((Scheme.AffineEtale.Spec _).map f).op (sectionEquiv K d s) =
      sectionEquiv K c (K.obj.map f.op s) :=
  map_affineSection (G := K) f s

theorem map_abelianSheaf_app {L : Sheaf (Scheme.AffineEtale.topology X) (ModuleCat.{0} R)}
    (f : K ⟶ L) (s : K.obj.obj (op c)) : ((abelianSheaf R X).map f).hom.app _ (sectionEquiv K c s) =
      sectionEquiv L c (f.hom.app _ s) :=
  congr(($((Scheme.AffineEtale.sheafEquiv X (ModuleCat R)).unitIso.hom.naturality f)).hom.app (op c)
    s).symm

/-- A section over an affine étale scheme vanishes near the same points on both sites. -/
theorem vanishesNear_sectionEquiv_iff {s : K.obj.obj (op c)} {x : PrimeSpectrum (ring c)} :
    VanishesNear (sectionEquiv K c s) x ↔
      SchemeSite.VanishesAt (affineSpectrum X) ⊤ K.obj s x := by
  constructor
  · rintro ⟨T, a, h, t, rfl⟩
    obtain ⟨d, b, y, rfl⟩ := exists_affineEtale T t
    obtain ⟨f, hf⟩ := (Scheme.AffineEtale.Spec _).map_surjective (b ≫ a)
    refine ⟨d, f, trivial, ⟨y, congr(($hf).left y)⟩, (sectionEquiv K d).injective ?_⟩
    rw [map_zero, ← map_sectionEquiv, hf, ← map_map, h, map_zero]
  · rintro ⟨d, f, -, ⟨y, rfl⟩, h⟩
    exact ⟨_, (Scheme.AffineEtale.Spec _).map f, by rw [map_sectionEquiv, h, map_zero], y, rfl⟩

/-- A group of sections contains all the sections near every point over `Z` on both sites. -/
theorem isBasisOver_map_iff {Z : Set X} {V : AddSubgroup (K.obj.obj (op c))} :
    IsBasisOver ((abelianSheaf R X).obj K) Z (V.map (sectionEquiv K c).toAddMonoidHom) ↔
      ∀ (d : X.AffineEtale) (g : d ⟶ c) (t : K.obj.obj (op d)) (T : PrimeSpectrum (ring d)),
        d.hom T ∈ Z → ∃! v : V, SchemeSite.VanishesAt (affineSpectrum X) ⊤ K.obj
          (t - K.obj.map g.op v) T := by
  let G := (abelianSheaf R X).obj K
  constructor
  · intro h d g t T hT
    refine (existsUnique_map_iff (sectionEquiv K c) V (fun w ↦ VanishesNear (sectionEquiv K d t -
      G.obj.map ((Scheme.AffineEtale.Spec _).map g).op w) T) (fun v ↦ SchemeSite.VanishesAt
        (affineSpectrum X) ⊤ K.obj (t - K.obj.map g.op v) T) fun v ↦ ?_).1
          (h ((Scheme.AffineEtale.Spec _).map g) (sectionEquiv K d t) T hT)
    rw [map_sectionEquiv, ← map_sub, vanishesNear_sectionEquiv_iff]
  · intro h T a d x hx
    obtain ⟨e, b, y, rfl⟩ := exists_affineEtale T x
    obtain ⟨u, hu⟩ := (Scheme.AffineEtale.Spec _).map_surjective (b ≫ a)
    let t := (sectionEquiv K e).symm (G.obj.map b.op d)
    refine (existsUnique_map_iff (sectionEquiv K c) V
      (fun w ↦ VanishesNear (d - G.obj.map a.op w) (b.left y)) (fun v ↦ SchemeSite.VanishesAt
        (affineSpectrum X) ⊤ K.obj (t - K.obj.map u.op v) y) fun v ↦ ?_).2
          (h e u t y (congr($(MorphismProperty.Over.w b) y) ▸ hx))
    rw [← vanishesNear_sectionEquiv_iff, map_sub, AddEquiv.apply_symm_apply, ← map_sectionEquiv,
      hu, ← map_map, ← map_sub, vanishesNear_map_iff]

theorem hom_affineSpectrum_map (f : d ⟶ c) (x : PrimeSpectrum (ring d)) :
    c.hom ((affineSpectrum X).map f x) = d.hom x :=
  congr($(EtaleDuality.AffineEtale.specMap_ringMap f) x)

variable {Z : Set X}

/-- Where a sheaf on affine étale schemes is locally constant with finite stalks, the abelian sheaf
is. -/
theorem isLocallyConstantOn_abelianSheaf
    (h : SchemeSite.IsLocallyConstantOn (p := c) (affineSpectrum X) ⊤ K.obj (c.hom ⁻¹' Z)) :
    IsLocallyConstantOn ((abelianSheaf R X).obj K) (Z ∩ Set.range c.hom) := by
  rintro _ ⟨hP, P, rfl⟩
  obtain ⟨d, f, -, ⟨Q, rfl⟩, V, hV, h⟩ := h P hP
  exact ⟨(Scheme.AffineEtale.Spec _).obj d, V.toAddSubgroup.map (sectionEquiv K d).toAddMonoidHom,
    ⟨Q, (hom_affineSpectrum_map f Q).symm⟩,
      .of_surjective _ (AddMonoidHom.addSubgroupMap_surjective _ V.toAddSubgroup),
        isBasisOver_map_iff.2 fun e g t T hT ↦ h e g trivial t T
          ((congrArg (· ∈ Z) (hom_affineSpectrum_map (g ≫ f) T)).mpr hT.1)⟩

/-- If the abelian sheaf is locally constant with finite stalks on a subset, then the sheaf on
affine étale schemes is. -/
theorem isLocallyConstantOn_of_abelianSheaf {a : R} [Finite (R ⧸ Ideal.span {a})]
    (ha : ∀ (d : X.AffineEtale) (s : K.obj.obj (op d)), a • s = 0)
    (h : IsLocallyConstantOn ((abelianSheaf R X).obj K) Z) :
    SchemeSite.IsLocallyConstantOn (p := c) (affineSpectrum X) ⊤ K.obj (c.hom ⁻¹' Z) := by
  intro x hx
  let G := (abelianSheaf R X).obj K
  obtain ⟨U, V, ⟨u, hu⟩, hV, h⟩ := h _ hx
  let T : X.Etale := Etale.mk (𝟙 X)
  let π (S : X.Etale) : S ⟶ T := MorphismProperty.Over.homMk S.hom (Category.comp_id S.hom)
  obtain ⟨P, p, q, z, -, rfl, hz⟩ :=
    exists_etale_pullback (π U) (π ((Scheme.AffineEtale.Spec _).obj c)) hu
  obtain ⟨d, b, y, rfl⟩ := exists_affineEtale P z
  obtain ⟨f, hf⟩ := (Scheme.AffineEtale.Spec _).map_surjective (b ≫ q)
  have hx' : (affineSpectrum X).map f y = x := (congr(($hf).left y)).trans hz
  have hy : d.hom y ∈ Z := (congrArg (· ∈ Z) ((hom_affineSpectrum_map f y).symm.trans
    (congrArg c.hom hx'))).mpr hx
  let e := sectionEquiv K d
  let W := Submodule.span R (Set.range fun v : V ↦ e.symm (G.obj.map (b ≫ p).op v))
  have : Finite W := finite_span (ha _) (Set.finite_range _)
  choose v hv _ using fun w : W ↦ h (b ≫ p) (e w) y hy
  obtain ⟨T, a, ⟨t, rfl⟩, hT⟩ := exists_forall_map_eq_zero hv
  obtain ⟨d', b', y, rfl⟩ := exists_affineEtale T t
  obtain ⟨g, hg⟩ := (Scheme.AffineEtale.Spec _).map_surjective (b' ≫ a)
  let φ := (K.obj.map g.op).hom
  let W' := W.map φ
  have hW (w : K.obj.obj (op d)) :
      sectionEquiv K d' (K.obj.map g.op w) = G.obj.map b'.op (G.obj.map a.op (e w)) := by
    rw [← map_sectionEquiv, hg, map_map]
  have hb (v : V) : G.obj.map (b' ≫ a ≫ b ≫ p).op v =
      G.obj.map b'.op (G.obj.map a.op (G.obj.map (b ≫ p).op v)) := by
    rw [map_map, map_map, Category.assoc]
  have hW' : W'.toAddSubgroup.map (sectionEquiv K d').toAddMonoidHom =
      V.map (G.obj.map (b' ≫ a ≫ b ≫ p).op).hom := by
    ext s
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨v ⟨w, hw⟩, (v ⟨w, hw⟩).2, (hb _).trans ?_⟩
      refine (congrArg (G.obj.map b'.op) ?_).trans (hW w).symm
      exact (sub_eq_zero.1 ((map_sub _ _ _).symm.trans (hT ⟨w, hw⟩))).symm
    · rintro ⟨v, hv, rfl⟩
      refine ⟨_, ⟨e.symm (G.obj.map (b ≫ p).op v), Submodule.subset_span ⟨⟨v, hv⟩, rfl⟩, rfl⟩, ?_⟩
      refine (hW _).trans ((congrArg (fun s ↦ G.obj.map b'.op (G.obj.map a.op s))
        (e.apply_symm_apply _)).trans (hb ⟨v, hv⟩).symm)
  have h' : IsBasisOver G Z (W'.toAddSubgroup.map (sectionEquiv K d').toAddMonoidHom) :=
    hW' ▸ h.map _
  refine ⟨d', g ≫ f, trivial, ⟨y, ?_⟩, W', .of_surjective _ (φ.submoduleMap_surjective W),
    fun e i _ t T hT ↦ isBasisOver_map_iff.1 h' e i t T ?_⟩
  · refine Eq.trans ?_ hx'
    refine (Functor.map_comp_apply (affineSpectrum X) g f y).trans ?_
    exact congrArg ((affineSpectrum X).map f) (congr(($hg).left y))
  · exact (congrArg (· ∈ Z) (hom_affineSpectrum_map (i ≫ g ≫ f) T)).mp hT

end WebsterWilliamson.SmallSite
