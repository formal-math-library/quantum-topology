import Canon.Lemmas.EtaleDuality.Engine.FlasqueSheaf
import Canon.Lemmas.MainEquivalence.Isogeny.EtaleLifts
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Simplicial.Sites
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Torsors.SchemesSmooth

/-!
# The étale sites of the schemes of a simplicial scheme

The objects of the étale site of a simplicial scheme are the affine schemes that are étale over one
of its schemes. Its sheaves are the presheaves whose restrictions to the étale sites of all these
schemes are sheaves.

## Main definitions

* `WebsterWilliamson.SimplicialEtale.ofScheme e`: the functor from the affine étale site of a scheme
  of the simplicial scheme.

## Main results

* `WebsterWilliamson.isEtalePoint_iff_etale`: the infinitesimal criterion for étale morphisms.
* `WebsterWilliamson.SimplicialEtale.exists_iso_ofScheme`
* `WebsterWilliamson.SimplicialEtale.isSheaf_iff`
-/

open AlgebraicGeometry CategoryTheory EtaleDuality Limits Opposite TensorProduct

noncomputable section

namespace WebsterWilliamson

variable {k : Type} [Field k]

section Etale

variable {Z : Over (Spec (.of k))} [LocallyOfFiniteType Z.hom] {A : CommAlgCat.{0} k}

/-- **The infinitesimal criterion for étale morphisms.** A morphism from an affine scheme of finite
type to a scheme has the unique lifting property if and only if it is étale. -/
theorem isEtalePoint_iff_etale (hA : Algebra.FiniteType k A) (z : spec k A ⟶ Z) :
    IsEtalePoint (X := (algSpec (.of k)).rightOp ⋙ yoneda.obj Z) (A := A) z ↔ Etale z.left := by
  have h₀ : LocallyOfFiniteType (spec k A).hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
      (φ := CommRingCat.ofHom (algebraMap k A))).2 (RingHom.finiteType_algebraMap.2 hA)
  have : LocallyOfFiniteType z.left := by
    have : LocallyOfFiniteType (z.left ≫ Z.hom) := by rwa [Over.w]
    exact locallyOfFiniteType_of_comp z.left Z.hom
  have : IsLocallyNoetherian Z.left := LocallyOfFiniteType.isLocallyNoetherian Z.hom
  have : IsSeparated (spec k A).hom := inferInstanceAs (IsSeparated (Spec.map _))
  constructor
  · intro h
    have : Smooth z.left := (smooth_left_iff z).2 fun B I hI g y hg ↦ by
      obtain ⟨f, rfl⟩ := specMap_surjective (A := A) (B := B ⧸ I) g
      obtain ⟨f', ⟨h₁, h₂⟩, -⟩ := h B I hI y f hg
      exact ⟨specMap f', (specMap_comp f' (Ideal.Quotient.mkₐ k I)).symm.trans
        (congrArg specMap h₁), h₂⟩
    have : FormallyUnramified z.left := .of_hom_ext _ fun R T φ _ hI g₁ g₂ h₁ h₂ ↦ by
      obtain ⟨a, rfl⟩ : ∃ a : CommRingCat.of A ⟶ R, Spec.map a = g₁ := Spec.map_surjective g₁
      obtain ⟨b, rfl⟩ : ∃ b : CommRingCat.of A ⟶ R, Spec.map b = g₂ := Spec.map_surjective g₂
      let : Algebra k R := (a.hom.comp (algebraMap k A)).toAlgebra
      let a' : A →ₐ[k] R := ⟨a.hom, fun _ ↦ rfl⟩
      have hb : Spec.map b ≫ (spec k A).hom = Spec.map a ≫ (spec k A).hom :=
        (congrArg (Spec.map b ≫ ·) (Over.w z)).symm.trans <| (Category.assoc _ _ _).symm.trans <|
          (congrArg (· ≫ Z.hom) h₂.symm).trans <| (Category.assoc _ _ _).trans <|
            congrArg (Spec.map a ≫ ·) (Over.w z)
      have hb' : CommRingCat.ofHom (algebraMap k A) ≫ b = CommRingCat.ofHom (algebraMap k A) ≫ a :=
        Spec.map_injective ((Spec.map_comp _ _).trans (hb.trans (Spec.map_comp _ _).symm))
      let b' : A →ₐ[k] R := ⟨b.hom, fun c ↦ congr(($hb').hom c)⟩
      have h₃ : a ≫ φ = b ≫ φ := Spec.map_injective
        ((Spec.map_comp a φ).trans (h₁.trans (Spec.map_comp b φ).symm))
      let I := RingHom.ker φ.hom
      have h₄ : (Ideal.Quotient.mkₐ k I).comp b' = (Ideal.Quotient.mkₐ k I).comp a' :=
        AlgHom.ext fun x ↦ Ideal.Quotient.eq.2 <| by
          exact (map_sub φ.hom _ _).trans (sub_eq_zero.2 congr(($h₃.symm).hom x))
      have h₅ : specMap b' ≫ z = specMap a' ≫ z := Over.OverMorphism.ext h₂.symm
      have h₆ := (h (.of k R) I hI (specMap a' ≫ z) ((Ideal.Quotient.mkₐ k I).comp a') (by
        exact (congrArg (· ≫ z) (specMap_comp _ _)).trans (Category.assoc _ _ _))).unique
          ⟨rfl, rfl⟩ ⟨h₄, h₅⟩
      exact congrArg Spec.map (CommRingCat.hom_ext congr(RingHomClass.toRingHom $h₆))
    exact .of_formallyUnramified_of_flat z.left
  · intro h B I hI y f hf
    obtain ⟨g, hg, hg'⟩ := (smooth_left_iff z).1 inferInstance B I hI (specMap f) y hf
    obtain ⟨f', rfl⟩ := specMap_surjective (A := A) (B := B) g
    refine ⟨f', ⟨specMap_injective ((specMap_comp _ _).trans hg), hg'⟩, fun f'' h' ↦ ?_⟩
    let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mkₐ k I).toRingHom)
    have hi : IsNilpotent i.ker := isNilpotent_ker_SpecMap Ideal.Quotient.mk_surjective
      ⟨2, (congrArg (· ^ 2) I.mk_ker).trans hI⟩
    have : IsClosedImmersion i := .spec_of_surjective _ Ideal.Quotient.mk_surjective
    have h₁ : specMap (Ideal.Quotient.mkₐ k I) ≫ specMap f'' =
        specMap (Ideal.Quotient.mkₐ k I) ≫ specMap f' :=
      (specMap_comp _ _).symm.trans ((congrArg specMap h'.1).trans hg.symm)
    exact specMap_injective (Over.OverMorphism.ext (FormallyUnramified.hom_ext i hi z.left
      congr(($h₁).left) congr(($(h'.2.trans hg'.symm)).left)))

end Etale

section Iso

variable {X Y : CommAlgCat.{0} k ⥤ Type} {A : CommAlgCat.{0} k}

/-- Isomorphic spaces have the same étale maps. -/
theorem IsEtalePoint.iso {x : X.obj A} (hx : IsEtalePoint x) (e : X ≅ Y) :
    IsEtalePoint (e.hom.app A x) := by
  have hn {B C : CommAlgCat.{0} k} (g : B →ₐ[k] C) (y : X.obj B) :
      Y.map (CommAlgCat.ofHom g) (e.hom.app B y) = e.hom.app C (X.map (CommAlgCat.ofHom g) y) :=
    (NatTrans.naturality_apply e.hom (CommAlgCat.ofHom g) y).symm
  have he (B : CommAlgCat.{0} k) : Function.Bijective (e.hom.app B) := (e.app B).toEquiv.bijective
  intro B I hI y f h
  obtain ⟨y, rfl⟩ := (he B).2 y
  obtain ⟨f', ⟨h₁, h₂⟩, h₃⟩ := hx B I hI y f <| (he (.of k (B ⧸ I))).1 <|
    (hn (C := .of k (B ⧸ I)) f x).symm.trans (h.trans (hn (C := .of k (B ⧸ I)) _ y))
  exact ⟨f', ⟨h₁, (hn f' x).trans (congrArg _ h₂)⟩, fun g hg ↦
    h₃ g ⟨hg.1, (he B).1 ((hn g x).symm.trans hg.2)⟩⟩

end Iso

section Functions

variable {Z : Over (Spec (.of k))} {c d : Z.left.AffineEtale}

variable (c) in
/-- An affine étale scheme over a scheme `Z`, with its morphism to `Z`. -/
def structureHom : spec k ((functions Z.hom).obj (op c)) ⟶ Z :=
  Over.homMk c.hom (Spec.map_preimage (c.hom ≫ Z.hom)).symm

theorem specMap_comp_structureHom (f : c ⟶ d) :
    specMap ((functions Z.hom).map f.op).hom ≫ structureHom d = structureHom c :=
  Over.OverMorphism.ext (AffineEtale.specMap_ringMap f)

variable (c) in
theorem finiteType_functions [LocallyOfFiniteType Z.hom] :
    Algebra.FiniteType k ((functions Z.hom).obj (op c)) := by
  have : LocallyOfFiniteType (spec k ((functions Z.hom).obj (op c))).hom := by
    rw [← Over.w (structureHom c)]
    exact inferInstanceAs (LocallyOfFiniteType (c.hom ≫ Z.hom))
  exact RingHom.finiteType_algebraMap.1 (HasRingHomProperty.Spec_iff.1 this)

end Functions

namespace SimplicialEtale

section

variable {X : CommAlgCat.{0} k ⥤ SSet.{0}} {p q : SimplicialEtale X}

/-- The morphisms that stay in one degree are étale. -/
theorem isEtale_of_isIso_face (f : q ⟶ p) [IsIso f.face] : IsEtale f := by
  let : Algebra p.ring q.ring := f.algHom.toRingHom.toAlgebra
  have hp := p.finiteType
  have hq := q.finiteType
  have : IsScalarTower k p.ring q.ring := .of_algebraMap_eq fun c ↦ (f.algHom.commutes c).symm
  have : IsNoetherianRing p.ring := Algebra.FiniteType.isNoetherianRing k p.ring
  have : Algebra.FinitePresentation p.ring q.ring := Algebra.FinitePresentation.of_finiteType.1
    (.of_restrictScalars_finiteType k p.ring q.ring)
  have key (C : CommAlgCat.{0} k) (b : q.ring →ₐ[k] C) : mapSimplex b q.simplex =
      faceSimplex (inv f.face) (mapSimplex (b.comp f.algHom) p.simplex) := by
    rw [mapSimplex_comp, ← faceSimplex_simplex, mapSimplex_faceSimplex, ← faceSimplex_comp,
      IsIso.inv_hom_id, faceSimplex_id]
  have : Algebra.FormallyEtale p.ring q.ring := by
    refine Algebra.FormallyEtale.iff_comp_bijective.2 fun C _ _ I hI ↦ ?_
    let : Algebra k C := ((algebraMap p.ring C).comp (algebraMap k p.ring)).toAlgebra
    have : IsScalarTower k p.ring C := .of_algebraMap_eq fun _ ↦ rfl
    let C' : CommAlgCat.{0} k := .of k C
    let D : CommAlgCat.{0} k := .of k (C ⧸ I)
    let a : p.ring →ₐ[k] C' := IsScalarTower.toAlgHom k p.ring C
    let ρ : C' →ₐ[k] D := Ideal.Quotient.mkₐ k I
    let y := faceSimplex (inv f.face) (mapSimplex a p.simplex)
    have hb (b : q.ring →ₐ[k] D) (h : b.comp f.algHom = ρ.comp a) :
        mapSimplex b q.simplex = mapSimplex ρ y := by
      rw [key, h, mapSimplex_comp, mapSimplex_faceSimplex]
    constructor
    · intro b₁ b₂ h
      have hb₁ (b : q.ring →ₐ[p.ring] C) : (b.restrictScalars k).comp f.algHom = a :=
        AlgHom.ext b.commutes
      have h₁ := (existsUnique_of_isEtalePoint (B := C') q.isEtalePoint hI (y := y)
        (f := ρ.comp (b₁.restrictScalars k)) (hb _ (by rw [AlgHom.comp_assoc, hb₁]))).unique
          (y₁ := b₁.restrictScalars k) (y₂ := b₂.restrictScalars k) ⟨rfl, by rw [key, hb₁]⟩
            ⟨AlgHom.ext fun r ↦ congr($(h.symm) r), by rw [key, hb₁]⟩
      exact AlgHom.ext fun r ↦ congr($h₁ r)
    · intro b
      let b' : q.ring →ₐ[k] D := b.restrictScalars k
      have hb' : b'.comp f.algHom = ρ.comp a := AlgHom.ext b.commutes
      obtain ⟨c, ⟨h₁, h₂⟩, -⟩ :=
        existsUnique_of_isEtalePoint (B := C') q.isEtalePoint hI (hb b' hb')
      have h₃ : mapSimplex (c.comp f.algHom) p.simplex = mapSimplex a p.simplex := by
        rw [mapSimplex_comp, ← faceSimplex_simplex, mapSimplex_faceSimplex, h₂, ← faceSimplex_comp,
          IsIso.hom_inv_id, faceSimplex_id]
      have h₄ : c.comp f.algHom = a := (existsUnique_of_isEtalePoint (B := C') p.isEtalePoint hI
        (y := mapSimplex a p.simplex) (f := ρ.comp a) (mapSimplex_comp (C := D) a ρ _)).unique
          ⟨by rw [← hb', ← h₁]; rfl, h₃⟩ ⟨rfl, rfl⟩
      exact ⟨⟨c.toRingHom, fun r ↦ congr($h₄ r)⟩, AlgHom.ext fun r ↦ congr($h₁ r)⟩
  exact ⟨inferInstance, (RingHom.etale_algebraMap (R := p.ring) (S := q.ring)).2 ⟨‹_›, ‹_›⟩⟩

/-- Morphisms that stay in one degree cover a scheme if and only if they are jointly surjective. -/
theorem ofArrows_mem_topology_iff {ι : Type*} (q : ι → SimplicialEtale X) (f : ∀ i, q i ⟶ p)
    [∀ i, IsIso (f i).face] : Sieve.ofArrows q f ∈ topology X p ↔
      ∀ P, ∃ i, P ∈ Set.range (PrimeSpectrum.comap (f i).algHom.toRingHom) := by
  refine ⟨fun h P ↦ ?_, fun h P ↦ ?_⟩
  · obtain ⟨r, g, hg, -, Q, rfl⟩ := h P
    obtain ⟨i, a, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hg
    exact ⟨i, Q.comap a.algHom.toRingHom, rfl⟩
  · obtain ⟨i, hi⟩ := h P
    exact ⟨q i, f i, Sieve.ofArrows_mk _ _ i, isEtale_of_isIso_face (f i), hi⟩

end

open EtaleDuality.AffineEtale renaming ring → etaleRing, ringMap → etaleMap

open EtaleDuality.AffineEtale (specMap_ringMap)

variable {X : CommAlgCat.{0} k ⥤ SSet.{0}} {n : SimplexCategory} {Z : Over (Spec (.of k))}
  [LocallyOfFiniteType Z.hom]
  (e : X ⋙ (evaluation _ _).obj (op n) ≅ (algSpec (.of k)).rightOp ⋙ yoneda.obj Z)

/-- An affine scheme that is étale over the `n`-th scheme of a simplicial scheme, as a simplex. -/
def schemeSimplex (c : Z.left.AffineEtale) :
    (X.obj ((functions Z.hom).obj (op c))).obj (op n) :=
  e.inv.app _ (structureHom c)

theorem isEtalePoint_schemeSimplex (c : Z.left.AffineEtale) :
    IsEtalePoint (X := X ⋙ (evaluation _ _).obj (op n)) (schemeSimplex e c) := by
  have h : IsEtalePoint (X := (algSpec (.of k)).rightOp ⋙ yoneda.obj Z)
      (A := (functions Z.hom).obj (op c)) (structureHom c) :=
    (isEtalePoint_iff_etale (finiteType_functions c) (structureHom c)).2
      (inferInstanceAs (Etale c.hom))
  exact h.iso e.symm

/-- The affine schemes that are étale over the `n`-th scheme `Z` of a simplicial scheme are étale
over the simplicial scheme. -/
def ofScheme : Z.left.AffineEtale ⥤ SimplicialEtale X where
  obj c := ⟨n, (functions Z.hom).obj (op c), schemeSimplex e c, finiteType_functions c,
    isEtalePoint_schemeSimplex e c⟩
  map {_ d} f := homMk (𝟙 n) ((functions Z.hom).map f.op).hom <| (faceSimplex_id _).trans <|
    (congrArg (e.inv.app _) (specMap_comp_structureHom f).symm).trans
      (NatTrans.naturality_apply e.inv ((functions Z.hom).map f.op) (structureHom d))
  map_id _ := rfl
  map_comp _ _ := Hom.ext (Category.comp_id _).symm rfl

theorem isEtale_ofScheme_map {c d : Z.left.AffineEtale} (f : c ⟶ d) :
    IsEtale ((ofScheme e).map f) := by
  refine ⟨inferInstanceAs (IsIso (𝟙 n)), ?_⟩
  have : Etale (Spec.map (etaleMap f) ≫ d.hom) := by
    rw [specMap_ringMap]
    infer_instance
  have : Etale (Spec.map (etaleMap f)) := .of_comp _ d.hom
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).1 this

theorem coverPreserving_ofScheme :
    CoverPreserving (Scheme.AffineEtale.topology Z.left) (topology X) (ofScheme e) where
  cover_preserve {c R} hR P := by
    obtain ⟨d, f, hf, hP⟩ := EtaleDuality.AffineEtale.mem_topology_iff.1 hR P
    exact ⟨(ofScheme e).obj d, (ofScheme e).map f, Sieve.image_mem_functorPushforward _ _ hf,
      isEtale_ofScheme_map e f, hP⟩

section Pullback

open EtaleDuality.AffineEtale in
attribute [local instance] overAlgebra

/-- Étale schemes over one of the schemes have fibre products over the simplicial scheme. -/
theorem exists_ofScheme_pullback {c d₁ d₂ : Z.left.AffineEtale} {g₁ : d₁ ⟶ c} {g₂ : d₂ ⟶ c}
    {p : SimplicialEtale X} {f₁ : p ⟶ (ofScheme e).obj d₁} {f₂ : p ⟶ (ofScheme e).obj d₂}
    (h : f₁ ≫ (ofScheme e).map g₁ = f₂ ≫ (ofScheme e).map g₂) :
    ∃ (d : Z.left.AffineEtale) (a₁ : d ⟶ d₁) (a₂ : d ⟶ d₂) (f : p ⟶ (ofScheme e).obj d),
      a₁ ≫ g₁ = a₂ ≫ g₂ ∧ f ≫ (ofScheme e).map a₁ = f₁ ∧ f ≫ (ofScheme e).map a₂ = f₂ := by
  let E₁ := Over.mk g₁
  let E₂ := Over.mk g₂
  let T := etaleRing E₁.left ⊗[etaleRing c]
    etaleRing E₂.left
  let D := EtaleDuality.AffineEtale.baseChangeObj E₂ E₁
  let a₁ : D ⟶ d₁ := EtaleDuality.AffineEtale.baseChangeFst E₂ E₁
  have e₀ : etaleMap g₂ ≫
      CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom : _ →+* T) =
        etaleMap g₁ ≫ CommRingCat.ofHom (algebraMap (etaleRing E₁.left) T) := by
    ext r
    exact (Algebra.TensorProduct.tmul_one_eq_one_tmul r).symm
  let a₂ : D ⟶ d₂ := EtaleDuality.AffineEtale.homMk
    (CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom : _ →+* T)) (by
      rw [← specMap_ringMap g₂]
      exact EtaleDuality.AffineEtale.specMap_comp_eq e₀ (specMap_ringMap g₁))
  have ha : a₁ ≫ g₁ = a₂ ≫ g₂ := EtaleDuality.AffineEtale.hom_ext e₀.symm
  let b := f₁ ≫ (ofScheme e).map g₁
  let : Algebra (etaleRing c) p.ring := b.algHom.toRingHom.toAlgebra
  let u₁ : etaleRing E₁.left →ₐ[etaleRing c] p.ring :=
    ⟨f₁.algHom.toRingHom, fun _ ↦ rfl⟩
  let u₂ : etaleRing E₂.left →ₐ[etaleRing c] p.ring :=
    ⟨f₂.algHom.toRingHom, fun r ↦ congr(($h.symm).algHom r)⟩
  let u : T →ₐ[etaleRing c] p.ring := Algebra.TensorProduct.productMap u₁ u₂
  have hu₁ (r : etaleRing d₁) : u (algebraMap (etaleRing E₁.left) T r) = f₁.algHom r :=
    Algebra.TensorProduct.productMap_left_apply u₁ u₂ r
  have hu₂ (r : etaleRing d₂) : u (Algebra.TensorProduct.includeRight r) = f₂.algHom r :=
    Algebra.TensorProduct.productMap_right_apply u₁ u₂ r
  let v : (functions Z.hom).obj (op D) →ₐ[k] p.ring := ⟨u.toRingHom, fun r ↦
    (congrArg u (((functions Z.hom).map a₁.op).hom.commutes r).symm).trans
      ((hu₁ _).trans (f₁.algHom.commutes r))⟩
  have : IsIso ((ofScheme e).map a₁).face := inferInstanceAs (IsIso (𝟙 n))
  obtain ⟨f, hf, hf'⟩ := exists_hom f₁ ((ofScheme e).map a₁) v (AlgHom.ext hu₁)
  refine ⟨D, a₁, a₂, f, ha, hf, Hom.ext ?_ (AlgHom.ext fun r ↦ ?_)⟩
  · have h₁ : 𝟙 n ≫ f₁.face = 𝟙 n ≫ f₂.face := congrArg Hom.face h
    have h₂ : 𝟙 n ≫ f.face = f₁.face := congrArg Hom.face hf
    exact h₂.trans ((Category.id_comp _).symm.trans (h₁.trans (Category.id_comp _)))
  · exact congr($hf' _).trans (hu₂ r)

end Pullback

/-- The restriction of a sheaf on a simplicial scheme to one of the schemes is a sheaf. -/
instance isContinuous_ofScheme :
    (ofScheme e).IsContinuous (Scheme.AffineEtale.topology Z.left) (topology X) :=
  Functor.isContinuous_of_coverPreserving ⟨fun G _ _ _ hx _ _ _ _ _ _ _ hg₁ hg₂ h ↦ by
    obtain ⟨d, a₁, a₂, f, ha, rfl, rfl⟩ := exists_ofScheme_pullback e h
    rw [op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
    exact congrArg (G.obj.map f.op) (hx a₁ a₂ hg₁ hg₂ ha)⟩ (coverPreserving_ofScheme e)

/-- A morphism over a scheme that is étale over a simplicial scheme is an isomorphism, if the
simplicial map and the map of functions are. -/
theorem isIso_of_bijective {p q : SimplicialEtale X} {f : p ⟶ q} [IsIso f.face]
    (hf : Function.Bijective f.algHom) : IsIso f := by
  let a : q.ring ≃ₐ[k] p.ring := .ofBijective f.algHom hf
  obtain ⟨g, hg, hg'⟩ := exists_hom (𝟙 q) f a.symm.toAlgHom (AlgHom.ext a.symm_apply_apply)
  have h : f.face ≫ g.face = 𝟙 _ := congrArg Hom.face hg
  refine ⟨g, Hom.ext ?_ ?_, hg⟩
  · rw [face_comp, ← IsIso.inv_eq_of_hom_inv_id h, IsIso.inv_hom_id, face_id]
  · rw [algHom_comp, hg']
    exact AlgHom.ext a.apply_symm_apply

/-- Every affine scheme that is étale over a simplicial scheme is étale over one of the schemes. -/
theorem exists_iso_ofScheme (p : SimplicialEtale X)
    (e : X ⋙ (evaluation _ _).obj (op p.degree) ≅ (algSpec (.of k)).rightOp ⋙ yoneda.obj Z) :
    ∃ c, Nonempty ((ofScheme e).obj c ≅ p) := by
  let z : spec k p.ring ⟶ Z := e.hom.app p.ring p.simplex
  have hz : Etale z.left := (isEtalePoint_iff_etale p.finiteType z).1 (p.isEtalePoint.iso e)
  let c : Z.left.AffineEtale := @Scheme.AffineEtale.mk Z.left (.of p.ring) z.left hz
  have hc : Spec.preimage (c.hom ≫ Z.hom) = CommRingCat.ofHom (algebraMap k p.ring) :=
    Spec.map_injective ((Spec.map_preimage _).trans (Over.w z))
  let a : p.ring →ₐ[k] (functions Z.hom).obj (op c) :=
    ⟨RingHom.id p.ring, fun r ↦ congr(($hc.symm).hom r)⟩
  have ha : specMap a ≫ z = structureHom c :=
    Over.OverMorphism.ext ((congrArg (· ≫ z.left) (Spec.map_id _)).trans (Category.id_comp _))
  have hp : e.inv.app p.ring z = p.simplex := (e.app p.ring).toEquiv.symm_apply_apply p.simplex
  let f : (ofScheme e).obj c ⟶ p := homMk (𝟙 _) a <| (faceSimplex_id _).trans <|
    (congrArg (e.inv.app _) ha.symm).trans <|
      (NatTrans.naturality_apply e.inv (CommAlgCat.ofHom a) z).trans
        (congrArg (mapSimplex (B := (functions Z.hom).obj (op c)) a) hp)
  have : IsIso f.face := inferInstanceAs (IsIso (𝟙 _))
  have := isIso_of_bijective (f := f) Function.bijective_id
  exact ⟨c, ⟨asIso f⟩⟩

/-- A covering of an étale scheme over one of the schemes comes from a covering there. -/
theorem functorPullback_mem_topology {c : Z.left.AffineEtale} {T : Sieve ((ofScheme e).obj c)}
    (hT : T ∈ topology X ((ofScheme e).obj c)) :
    T.functorPullback (ofScheme e) ∈ Scheme.AffineEtale.topology Z.left c := by
  refine EtaleDuality.AffineEtale.mem_topology_iff.2 fun x ↦ ?_
  obtain ⟨q, f, hf, hf', Q, hQ⟩ := hT x
  have := hf'.1
  let : Algebra (etaleRing c) q.ring := f.algHom.toRingHom.toAlgebra
  have : Algebra.Etale (etaleRing c) q.ring := hf'.2
  let d := EtaleDuality.AffineEtale.ofEtale c q.ring
  let a : d ⟶ c := EtaleDuality.AffineEtale.ofEtaleMap c q.ring
  let g : q.ring →ₐ[k] (functions Z.hom).obj (op d) := ⟨RingHom.id q.ring, fun r ↦
    (f.algHom.commutes r).symm.trans (((functions Z.hom).map a.op).hom.commutes r)⟩
  obtain ⟨u, hu, -⟩ := exists_hom ((ofScheme e).map a) f g rfl
  refine ⟨d, a, ?_, Q, hQ⟩
  change T ((ofScheme e).map a)
  rw [← hu]
  exact T.downward_closed hf u

variable {Z : SimplexCategory → Over (Spec (.of k))} [∀ n, LocallyOfFiniteType (Z n).hom]
  (e : ∀ n, X ⋙ (evaluation _ _).obj (op n) ≅ (algSpec (.of k)).rightOp ⋙ yoneda.obj (Z n))

/-- **Sheaves on a simplicial scheme.** A presheaf on the affine schemes that are étale over a
simplicial scheme is a sheaf if and only if its restriction to the étale site of each of the schemes
is a sheaf. -/
theorem isSheaf_iff {D : Type*} [Category* D] (P : (SimplicialEtale X)ᵒᵖ ⥤ D) :
    Presheaf.IsSheaf (topology X) P ↔ ∀ n,
      Presheaf.IsSheaf (Scheme.AffineEtale.topology (Z n).left) ((ofScheme (e n)).op ⋙ P) := by
  refine ⟨fun h n ↦ Functor.op_comp_isSheaf_of_isSheaf _ _ _ P h, fun h E ↦ ?_⟩
  let G := P ⋙ coyoneda.obj (op E)
  have hG n : Presieve.IsSheaf (Scheme.AffineEtale.topology (Z n).left) ((ofScheme (e n)).op ⋙ G) :=
    h n E
  have hs : Presieve.IsSeparated (topology X) G := fun p T hT x s s' hs hs' ↦ by
    obtain ⟨c, ⟨i⟩⟩ := exists_iso_ofScheme p (e p.degree)
    have hT' := functorPullback_mem_topology (e p.degree) ((topology X).pullback_stable i.hom hT)
    refine (G.mapIso i.op).toEquiv.injective (((hG p.degree).isSeparated _ hT').ext
      fun d a ha ↦ ?_)
    have key (t : G.obj (op p)) (ht : x.IsAmalgamation t) :
        G.map ((ofScheme (e p.degree)).map a).op (G.map i.hom.op t) = x _ ha := by
      rw [← Functor.map_comp_apply, ← op_comp]
      exact ht _ ha
    exact (key s hs).trans (key s' hs').symm
  refine hs.isSheaf fun p T hT x hx ↦ ?_
  obtain ⟨c, ⟨i⟩⟩ := exists_iso_ofScheme p (e p.degree)
  let Φ := ofScheme (e p.degree)
  have hT' := functorPullback_mem_topology (e p.degree) ((topology X).pullback_stable i.hom hT)
  let y : Presieve.FamilyOfElements (Φ.op ⋙ G) ((T.pullback i.hom).functorPullback Φ).arrows :=
    fun d a ha ↦ x (Φ.map a ≫ i.hom) ha
  have hy : y.Compatible := fun d₁ d₂ d a₁ a₂ g₁ g₂ h₁ h₂ h ↦
    hx (Φ.map a₁) (Φ.map a₂) h₁ h₂ (by
      rw [← Category.assoc, ← Φ.map_comp, h, Φ.map_comp, Category.assoc])
  obtain ⟨t, ht, -⟩ := hG p.degree _ hT' y hy
  refine ⟨G.map i.inv.op t, fun q f hf ↦ (hs _ ((topology X).pullback_stable (f ≫ i.inv)
    ((coverPreserving_ofScheme (e p.degree)).cover_preserve hT'))).ext ?_⟩
  rintro r g ⟨d, a, u, ha, h⟩
  have h' : u ≫ Φ.map a ≫ i.hom = g ≫ f := by
    rw [← Category.assoc, ← h, Category.assoc, Category.assoc, i.inv_hom_id, Category.comp_id]
  refine Eq.trans ?_ (hx u g ha hf h')
  have h'' : (g ≫ f) ≫ i.inv = u ≫ Φ.map a := (Category.assoc _ _ _).trans h
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, h'', op_comp,
    Functor.map_comp_apply]
  exact congrArg (G.map u.op) (ht a ha)

end SimplicialEtale

end WebsterWilliamson
