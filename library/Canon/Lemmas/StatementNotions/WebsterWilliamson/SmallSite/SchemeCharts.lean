import Canon.Lemmas.AlgebraicGeometry.SmoothLifting
import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiniteHom.SmallSite
import Canon.Lemmas.StatementNotions.WebsterWilliamson.TrivialQuotients

/-!
# Étale schemes in the lisse-étale site of a scheme

Let `X` be a scheme over a field `k`, regarded as the quotient of `X` by the trivial group. The
affine schemes that are étale over the base change of `X` to a separable extension field `F` are
objects of the lisse-étale site of `X` over `F`. This gives a fully faithful functor.

## Main definitions

* `WebsterWilliamson.SmallSite.baseChange X F`: the base change of `X` to `F`.
* `WebsterWilliamson.SmallSite.etaleToLisse X F`: the functor from the étale site of the base change
  to the lisse-étale site of `X`.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry
open EtaleDuality.AffineEtale (ring ringMap specMap_ringMap)

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace WebsterWilliamson.SmallSite

open QuotientStack LisseEtale

variable {k : Type} [Field k] (X : Over (Spec (.of k))) (F : Type) [Field F] [Algebra k F]

/-- The base change of a scheme over `k` to an extension field `F`. -/
abbrev baseChange : Scheme.{0} :=
  pullback X.hom (Spec.map (CommRingCat.ofHom (algebraMap k F)))

variable {X F} [Algebra.IsSeparable k F] {p q r : LisseEtale (schemeStack X) F}

section

variable (p)

/-- The morphism to `X` of a scheme over the quotient of `X` by the trivial group. -/
def toScheme : (algSpec (.of k)).obj (op p.ring) ⟶ X := p.point

/-- The morphism to the base change of `X` of a scheme over the quotient of `X` by the trivial
group. -/
def toBase : p.spectrum ⟶ baseChange X F :=
  pullback.lift (toScheme p).left (Spec.map (CommRingCat.ofHom p.structureMap.toRingHom)) <| by
    refine (Over.w (toScheme p)).trans ?_
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) p.structureMap.comp_algebraMap.symm

theorem toBase_fst : toBase p ≫ pullback.fst _ _ = (toScheme p).left :=
  pullback.lift_fst _ _ _

theorem toBase_snd :
    toBase p ≫ pullback.snd _ _ = Spec.map (CommRingCat.ofHom p.structureMap.toRingHom) :=
  pullback.lift_snd _ _ _

end

/-- The morphism of schemes of a morphism in the lisse-étale site. -/
abbrev specHom (f : p ⟶ q) : p.spectrum ⟶ q.spectrum :=
  Spec.map (CommRingCat.ofHom f.algHom.toRingHom)

theorem specHom_comp (f : p ⟶ q) (g : q ⟶ r) : specHom (f ≫ g) = specHom f ≫ specHom g :=
  Spec.map_comp (CommRingCat.ofHom g.algHom.toRingHom) (CommRingCat.ofHom f.algHom.toRingHom)

theorem specHom_comp_toBase (f : p ⟶ q) : specHom f ≫ toBase q = toBase p := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, toBase_fst, toBase_fst]
    exact congrArg (fun x : (algSpec (.of k)).obj (op p.ring) ⟶ X ↦ x.left) f.translation_smul.symm
  · rw [Category.assoc, toBase_snd, toBase_snd, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f : F →ₐ[k] p.ring ↦ Spec.map (CommRingCat.ofHom f.toRingHom))
      f.comp_structureMap

theorem specHom_injective : Function.Injective (specHom : (p ⟶ q) → (p.spectrum ⟶ q.spectrum)) :=
  fun _ _ h ↦ LisseEtale.Hom.ext
    (AlgHom.coe_ringHom_injective (congrArg CommRingCat.Hom.hom (Spec.map_injective h))) rfl

section

variable {φ : q.ring →+* p.ring} (h : Spec.map (CommRingCat.ofHom φ) ≫ toBase q = toBase p)

include h

theorem apply_structureMap (c : F) : φ (q.structureMap c) = p.structureMap c := by
  have h' := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.snd _ _) h)
  rw [toBase_snd, toBase_snd, ← Spec.map_comp] at h'
  exact congr(($(Spec.map_injective h')).hom c)

/-- A morphism of schemes over the base change of `X` is a morphism in the lisse-étale site. -/
def homOfSpec : p ⟶ q :=
  .mk ⟨φ, fun c ↦ (congrArg φ (q.structureMap.commutes c).symm).trans
    ((apply_structureMap h _).trans (p.structureMap.commutes c))⟩
      (AlgHom.ext (apply_structureMap h)) 1 <| Over.OverMorphism.ext <| by
        have h' := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.fst _ _) h)
        rw [toBase_fst, toBase_fst] at h'
        exact h'.symm

end

theorem exists_specHom_eq {v : p.spectrum ⟶ q.spectrum} (h : v ≫ toBase q = toBase p) :
    ∃ f : p ⟶ q, specHom f = v := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective v
  exact ⟨homOfSpec (φ := φ.hom) h, rfl⟩

theorem isEtale_iff (f : p ⟶ q) : IsEtale f ↔ Etale (specHom f) :=
  (HasRingHomProperty.Spec_iff (P := @Etale) (φ := CommRingCat.ofHom f.algHom.toRingHom)).symm

section

variable (c : (baseChange X F).AffineEtale)

/-- The functions on an étale scheme over the base change of `X` are an algebra over `F`. -/
def chartMap : F →+* ring c := (Spec.preimage (c.hom ≫ pullback.snd _ _)).hom

omit [Algebra.IsSeparable k F] in
theorem specMap_chartMap :
    Spec.map (CommRingCat.ofHom (chartMap c)) = c.hom ≫ pullback.snd _ _ :=
  Spec.map_preimage _

/-- The functions on an étale scheme over the base change of `X` are an algebra over `k`. -/
abbrev chartAlgebra : Algebra k (ring c) := ((chartMap c).comp (algebraMap k F)).toAlgebra

attribute [local instance] chartAlgebra

/-- The morphism to `X` of an étale scheme over the base change. -/
def chartPoint : (schemeStack X).Points (ring c) :=
  Over.homMk (U := (algSpec (.of k)).obj (op (.of k (ring c)))) (c.hom ≫ pullback.fst _ _) <|
    (Category.assoc _ _ _).trans ((congrArg (c.hom ≫ ·) pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (specMap_chartMap c).symm).trans
        (Spec.map_comp _ _).symm)))

/-- Étale schemes over the base change are smooth over `X`, since the extension is separable. -/
theorem isSmooth_chartPoint : IsSmooth (chartPoint c) := by
  intro B _ _ I hI (y : (algSpec (.of k)).obj (op (.of k B)) ⟶ X) f _ h
  have : Algebra.FormallyEtale k F := .of_isSeparable k F
  let s : F →ₐ[k] ring c := ⟨chartMap c, fun _ ↦ rfl⟩
  obtain ⟨ψ, hψ⟩ := (Algebra.FormallyEtale.comp_bijective (R := k) (A := F) I hI).2 (f.comp s)
  let i : Spec (.of (B ⧸ I)) ⟶ Spec (.of B) := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let φ : Spec (.of (B ⧸ I)) ⟶ Spec (ring c) := Spec.map (CommRingCat.ofHom f.toRingHom)
  let c' : Spec (ring c) ⟶ baseChange X F := c.hom
  let b : Spec (.of B) ⟶ baseChange X F :=
    pullback.lift y.left (Spec.map (CommRingCat.ofHom ψ.toRingHom)) <| by
      refine (Over.w y).trans ?_
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) ψ.comp_algebraMap.symm
  have hb : φ ≫ c' = i ≫ b := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, pullback.lift_fst]
      exact congrArg (fun x : (algSpec (.of k)).obj (op (.of k (B ⧸ I))) ⟶ X ↦ x.left) h
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, ← Spec.map_comp]
      refine (congrArg (φ ≫ ·) (specMap_chartMap c).symm).trans ((Spec.map_comp _ _).symm.trans ?_)
      exact congrArg (fun f : F →ₐ[k] B ⧸ I ↦ Spec.map (CommRingCat.ofHom f.toRingHom)) hψ.symm
  obtain ⟨l, hl, hl'⟩ := Smooth.exists_lift_of_isNilpotent c' I ⟨2, hI⟩ φ b hb
  obtain ⟨l, rfl⟩ := Spec.map_surjective l
  have h₁ : Spec.map l ≫ c' ≫ pullback.fst _ _ = y.left :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hl').trans (pullback.lift_fst _ _ _))
  have h₂ : Spec.map l ≫ c' ≫ pullback.snd _ _ = Spec.map (CommRingCat.ofHom ψ.toRingHom) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hl').trans (pullback.lift_snd _ _ _))
  rw [← specMap_chartMap, ← Spec.map_comp] at h₂
  have h₃ (a : F) : l.hom (chartMap c a) = ψ a := congr(($(Spec.map_injective h₂)).hom a)
  let f' : ring c →ₐ[k] B := ⟨l.hom, fun a ↦ (h₃ _).trans (ψ.commutes a)⟩
  refine ⟨f', 1, AlgHom.ext fun a ↦ ?_, rfl, Over.OverMorphism.ext h₁⟩
  rw [← Spec.map_comp] at hl
  exact congr(($(Spec.map_injective hl)).hom a)

variable [LocallyOfFiniteType X.hom]

omit [Algebra.IsSeparable k F] in
theorem finiteType_chartMap : (chartMap c).FiniteType := by
  let b := Spec.map (CommRingCat.ofHom (algebraMap k F))
  have : LocallyOfFiniteType (pullback.snd X.hom b) := inferInstance
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (chartMap c))) := by
    rw [specMap_chartMap]
    exact inferInstanceAs (LocallyOfFiniteType (_ ≫ _))
  exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 this

/-- An étale scheme over the base change of `X`, as an object of the lisse-étale site of `X`. -/
def lisseChart : LisseEtale (schemeStack X) F :=
  ⟨⟨.of k (ring c), ⟨chartMap c, fun _ ↦ rfl⟩, chartPoint c⟩, finiteType_chartMap c,
    isSmooth_chartPoint c⟩

theorem toBase_lisseChart : toBase (lisseChart c) = c.hom := by
  let c' : Spec (ring c) ⟶ baseChange X F := c.hom
  have h : (toScheme (lisseChart c)).left = c' ≫ pullback.fst _ _ := rfl
  have h' : Spec.map (CommRingCat.ofHom (lisseChart c).structureMap.toRingHom) =
      c' ≫ pullback.snd _ _ := specMap_chartMap c
  suffices h₀ : toBase (lisseChart c) = c' from h₀
  refine pullback.hom_ext ?_ ?_
  · rw [toBase_fst, h]
    rfl
  · rw [toBase_snd, h']
    rfl

end

variable [LocallyOfFiniteType X.hom]

section

variable {c d : (baseChange X F).AffineEtale}

/-- A morphism of étale schemes over the base change of `X` in the lisse-étale site. -/
def chartHom (f : c ⟶ d) : lisseChart c ⟶ lisseChart d :=
  homOfSpec (p := lisseChart c) (q := lisseChart d) (φ := (ringMap f).hom)
    ((congrArg (Spec.map (ringMap f) ≫ ·) (toBase_lisseChart d)).trans
      ((specMap_ringMap f).trans (toBase_lisseChart c).symm))

theorem specHom_chartHom (f : c ⟶ d) : specHom (chartHom f) = Spec.map (ringMap f) := rfl

end

variable (X F) in
/-- The functor that takes the étale schemes over the base change of `X` to the lisse-étale site of
`X`. -/
def etaleToLisse : (baseChange X F).AffineEtale ⥤ LisseEtale (schemeStack X) F where
  obj c := lisseChart c
  map f := chartHom f
  map_id c := specHom_injective (specHom_chartHom (𝟙 c))
  map_comp f g := specHom_injective <| (specHom_chartHom (f ≫ g)).trans <| (Spec.map_comp _ _).trans
    ((congrArg₂ (· ≫ ·) (specHom_chartHom f) (specHom_chartHom g)).symm.trans
      (specHom_comp _ _).symm)

section

variable {c d : (baseChange X F).AffineEtale}

theorem specHom_map (f : c ⟶ d) : specHom ((etaleToLisse X F).map f) = Spec.map (ringMap f) :=
  specHom_chartHom f

variable (c) in
theorem toBase_obj : toBase ((etaleToLisse X F).obj c) = c.hom := toBase_lisseChart c

omit [Algebra.IsSeparable k F] [LocallyOfFiniteType X.hom] in
/-- The morphisms of étale schemes over the base change of `X` are those of schemes. -/
theorem exists_specMap_ringMap_eq {v : Spec (ring c) ⟶ Spec (ring d)} (h : v ≫ d.hom = c.hom) :
    ∃ f : c ⟶ d, Spec.map (ringMap f) = v := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective v
  exact ⟨EtaleDuality.AffineEtale.homMk φ h, rfl⟩

instance : (etaleToLisse X F).Faithful where
  map_injective {_ _ f g} h := EtaleDuality.AffineEtale.hom_ext <| Spec.map_injective <|
    (specHom_map f).symm.trans ((congrArg specHom h).trans (specHom_map g))

instance : (etaleToLisse X F).Full where
  map_surjective {c d} g := by
    obtain ⟨f, hf⟩ := exists_specMap_ringMap_eq (c := c) (d := d) (v := specHom g)
      ((congrArg (specHom g ≫ ·) (toBase_obj d)).symm.trans
        ((specHom_comp_toBase g).trans (toBase_obj c)))
    exact ⟨f, specHom_injective ((specHom_map f).trans hf)⟩

end

end WebsterWilliamson.SmallSite
