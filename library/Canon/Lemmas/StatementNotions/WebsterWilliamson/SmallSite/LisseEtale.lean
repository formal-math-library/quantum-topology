import Canon.Lemmas.StatementNotions.WebsterWilliamson.Simplicial.Sites
import Canon.Lemmas.StatementNotions.WebsterWilliamson.SmallSite.AffineSite
import Canon.Lemmas.WeightDuality.InverseImage

/-!
# Locally constant sheaves on a quotient stack and on the étale sites of schemes

Let `K` be a sheaf of modules on the lisse-étale site of a quotient stack. On a subset of a scheme
over the stack, `K` is locally constant with finite stalks if and only if its restriction to the
étale site of the scheme is.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry Scheme WeightDuality EtaleDuality
open EtaleDuality.AffineEtale (ring ringMap)

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

attribute [local instance] WebsterWilliamson.QuotientStack.smallAlgebra
  WebsterWilliamson.QuotientStack.smallBaseAlgebra

namespace WebsterWilliamson.SmallSite

open QuotientStack LisseEtale

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {p : LisseEtale S F} {R : Type} [CommRing R]

variable (p R) in
/-- The restriction of sheaves of modules on the lisse-étale site to the étale site of a scheme, as
sheaves of abelian groups. -/
abbrev toEtale : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R) ⥤
    Sheaf p.spectrum.smallEtaleTopology AddCommGrpCat.{0} :=
  siteRestriction _ _ (smallToLisse p) R ⋙ abelianSheaf R p.spectrum

variable (p) in
/-- The étale morphisms to a scheme that is étale over `p` are the same on both sites. -/
theorem isEtaleFibration_smallToLisse :
    IsEtaleFibration (smallToLisse p) ⊤ (LisseEtale.etale S F) where
  map_mem _ := isEtale_ofSmall_map _
  exists_lift {c r} b hb := by
    obtain ⟨U, ⟨i⟩⟩ := exists_iso_post (Y := Over.mk b) hb
    exact ⟨U.left, U.hom, (Over.forget _).mapIso i.symm, trivial, (Over.w i.inv).symm⟩
  exists_map {c d e} h b _ g w := by
    let g' : (ofSmall p).obj c ⟶ (ofSmall p).obj d := Over.homMk g <|
      (congrArg (g ≫ ·) (Over.w ((ofSmall p).map b)).symm).trans <|
        (Category.assoc _ _ _).symm.trans <|
          (congrArg (· ≫ _) w).trans (Over.w ((ofSmall p).map h))
    obtain ⟨f, hf⟩ := (ofSmall p).map_surjective g'
    have hf' : (smallToLisse p).map f = g := congrArg Over.Hom.left hf
    refine ⟨f, (ofSmall p).map_injective (Over.OverMorphism.ext ?_), hf'⟩
    exact ((smallToLisse p).map_comp f b).trans ((congrArg (· ≫ _) hf').trans w)

variable {K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)} {Z : Set (PrimeSpectrum p.ring)}

theorem toTop_ofSmall_hom (c : p.spectrum.AffineEtale) (y : PrimeSpectrum (ring c)) :
    (toTop S F).map ((ofSmall p).obj c).hom y = c.hom y :=
  congr($(QuotientStack.specMap_algebraMap c) y)

theorem toTop_ofSmall_preimage (c : p.spectrum.AffineEtale) :
    (toTop S F).map ((ofSmall p).obj c).hom ⁻¹' Z = c.hom ⁻¹' Z :=
  Set.preimage_congr (toTop_ofSmall_hom c)

/-- Where a sheaf on the lisse-étale site is locally constant with finite stalks, its restriction to
the étale site of the scheme is. -/
theorem isLocallyConstantOn_toEtale (hK : IsCartesian S F R K) (h : Weil.IsLocallyConstantOn K Z) :
    IsLocallyConstantOn ((toEtale p R).obj K) Z := by
  have h₁ := (isSchemeSite S F).isLocallyConstantOn_preimage (K := K.obj) (fun f ↦ hK f)
    ((ofSmall p).obj (smallSelf p)).hom h
  rw [toTop_ofSmall_preimage] at h₁
  have h₂ := ((isEtaleFibration_smallToLisse p).isLocallyConstantOn_iff (isSchemeSite S F)
    (p := smallSelf p)).2 h₁
  exact (isLocallyConstantOn_abelianSheaf (K := smallSheaf p K)
    (c := smallSelf p) h₂).mono fun y hy ↦ ⟨hy, y,
      (toTop_ofSmall_hom (smallSelf p) y).symm.trans (comap_smallSelf y)⟩

/-- If the restriction of a sheaf to the étale site of a scheme is locally constant with finite
stalks on a subset, then the sheaf on the lisse-étale site is. -/
theorem isLocallyConstantOn_of_toEtale {a : R} [Finite (R ⧸ Ideal.span {a})]
    (ha : ∀ (q : LisseEtale S F) (s : K.obj.obj (op q)), a • s = 0)
    (h : IsLocallyConstantOn ((toEtale p R).obj K) Z) : Weil.IsLocallyConstantOn K Z := by
  have h₁ := isLocallyConstantOn_of_abelianSheaf (c := smallSelf p) (fun d s ↦ ha _ s) h
  have h₂ : SchemeSite.IsLocallyConstantOn (toTop S F) (etale S F) K.obj
      ((toTop S F).map ((ofSmall p).obj (smallSelf p)).hom ⁻¹' Z) := by
    rw [toTop_ofSmall_preimage]
    exact ((isEtaleFibration_smallToLisse p).isLocallyConstantOn_iff (isSchemeSite S F)
      (p := smallSelf p)).1 h₁
  exact ((isSchemeSite S F).isLocallyConstantOn_inter_range (isEtale_ofSmall_hom (smallSelf p))
    h₂).mono fun y hy ↦ ⟨hy, y, comap_smallSelf y⟩

end WebsterWilliamson.SmallSite
