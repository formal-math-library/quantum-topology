import Canon.LanglandsStatement.SatakeFunctor.DiscSections
import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.SchemeRestriction
import Canon.Lemmas.SatakeTheory.DerivedFoundations.QuotientPrestacks
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.JetPowers
import Canon.Lemmas.SatakeTheory.Existence.Values.CoveredLocus

/-!
# Points of a product with the ambient over an algebra

The points of the product of a scheme with the lattice ambient over an algebra `K` are the points of
the product with the lattice ambient, with a map out of `K`.

## Main definitions and results

* `SatakeTheory.OneLabel.productPoint`: the point of the product, with
  `SatakeTheory.OneLabel.exists_productPoint`: every point is one of these.
* `SatakeTheory.OneLabel.productPoints`: the points of a prestack over the product with the lattice
  ambient, with maps out of `K`, as points of the product over `K`.
* `SatakeTheory.OneLabel.coversLocus_productPoints`: the locus that they cover.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement DerivedGeometry
open DerivedGeometry.ClassicalPrestack (elementsPrestack elementsProj ofFunctorMap)
open LanglandsTheory.CrystalPoint (schemePrestack)

namespace SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {N : ℕ} {Y : Over (Spec (CommRingCat.of k))} {K R S : CommAlgCat.{u} k}

section Points

/-- A point of the product and a map to its algebra, as a point of the product over the algebra. -/
def productPoint (a : testScheme R ⟶ Y ⨯ ρ.latticeAmbient N k) (φ : K →ₐ[k] R) :
    testScheme R ⟶ Y ⨯ ambientFamily ρ N K :=
  prod.lift (a ≫ prod.fst) (familyPoint ρ N (a ≫ prod.snd) φ)

variable (a : testScheme R ⟶ Y ⨯ ρ.latticeAmbient N k) (φ : K →ₐ[k] R)

theorem productPoint_map (f : ambientFamily ρ N K ⟶ ρ.latticeAmbient N k) :
    productPoint a φ ≫ prod.map (𝟙 Y) f =
      prod.lift (a ≫ prod.fst) (familyPoint ρ N (a ≫ prod.snd) φ ≫ f) := by
  rw [productPoint, prod.lift_map, Category.comp_id]

theorem productPoint_projection :
    productPoint a φ ≫ prod.map (𝟙 Y) (ρ.ambientProjection N K) = a := by
  rw [productPoint_map, familyPoint_projection]
  exact prod.hom_ext (prod.lift_fst _ _) (prod.lift_snd _ _)

theorem productPoint_mem_iff {U : (Y ⨯ ρ.latticeAmbient N k).left.Opens}
    (p : (testScheme R).left) :
    (productPoint a φ).left p ∈ (prod.map (𝟙 Y) (ρ.ambientProjection N K)).left ⁻¹ᵁ U ↔
      a.left p ∈ U :=
  Eq.to_iff congr(($(productPoint_projection a φ)).left p ∈ U)

theorem map_productPoint (f : R ⟶ S) :
    testHom f ≫ productPoint a φ = productPoint (testHom f ≫ a) (f.hom.comp φ) := by
  rw [productPoint, productPoint, prod.comp_lift, Category.assoc, Category.assoc]
  exact congrArg (prod.lift _) (map_familyPoint ρ (a ≫ prod.snd) φ f)

variable {a φ}

theorem productPoint_injective {a' : testScheme R ⟶ Y ⨯ ρ.latticeAmbient N k} {φ' : K →ₐ[k] R}
    (h : productPoint a φ = productPoint a' φ') : a = a' ∧ φ = φ' := by
  refine ⟨by rw [← productPoint_projection a φ, h, productPoint_projection], ?_⟩
  have e : familyPoint ρ N (a ≫ prod.snd) φ = familyPoint ρ N (a' ≫ prod.snd) φ' :=
    (prod.lift_snd _ _).symm.trans ((congrArg (· ≫ prod.snd) h).trans (prod.lift_snd _ _))
  have e' := (familyPoint_hom ρ (a ≫ prod.snd) φ).symm.trans
    ((congrArg (fun x => x.left ≫ (ρ.latticeAmbient N K).hom) e).trans
      (familyPoint_hom ρ (a' ≫ prod.snd) φ'))
  exact AlgHom.coe_ringHom_injective congr(($(Spec.map_injective e')).hom)

theorem exists_productPoint (y : testScheme R ⟶ Y ⨯ ambientFamily ρ N K) :
    ∃ a φ, productPoint a φ = y := by
  obtain ⟨x, φ, h⟩ := exists_familyPoint ρ (y ≫ prod.snd)
  refine ⟨prod.lift (y ≫ prod.fst) x, φ, ?_⟩
  rw [productPoint, prod.lift_fst, prod.lift_snd, h]
  exact (prod.comp_lift _ _ _).symm.trans ((congrArg (y ≫ ·) prod.lift_fst_snd).trans
    (Category.comp_id y))

end Points

variable {E : ClassicalPrestack k} (K)
  (Φ : E.toBasedCategory ⥤ᵇ (schemePrestack (Y ⨯ ρ.latticeAmbient N k)).toBasedCategory)

/-- The maps of an algebra to those of the points. -/
def mapsOutOf : E.obj ⥤ Type u where
  obj a := K →ₐ[k] (Φ.obj a).1
  map f := TypeCat.ofHom fun φ => (Φ.map f).1.hom.comp φ
  map_id a := by rw [Φ.map_id]; rfl
  map_comp f g := by rw [Φ.map_comp]; rfl

/-- **The points with a map out of an algebra** as points of the product over it. -/
def productPoints : (elementsPrestack E (mapsOutOf K Φ)).toBasedCategory ⥤ᵇ
    (schemePrestack (Y ⨯ ambientFamily ρ N K)).toBasedCategory where
  obj x := ⟨(Φ.obj x.1).1, productPoint (Φ.obj x.1).2 x.2⟩
  map f := ⟨(Φ.map f.1).1, (map_productPoint _ _ _).trans
    (congrArg₂ productPoint (Φ.map f.1).2 f.2)⟩
  map_id x := Subtype.ext congr(($(Φ.map_id x.1)).1)
  map_comp f g := Subtype.ext congr(($(Φ.map_comp f.1 g.1)).1)
  w := congrArg (CategoryOfElements.π (mapsOutOf K Φ) ⋙ ·) Φ.w

variable {K}

/-- Morphisms over the points with a map out of an algebra, given by a map of the ambient. -/
theorem eq_productPoints_comp {f : ambientFamily ρ N K ⟶ ρ.latticeAmbient N k}
    {Ψ : (elementsPrestack E (mapsOutOf K Φ)).toBasedCategory ⥤ᵇ
      (schemePrestack (Y ⨯ ρ.latticeAmbient N k)).toBasedCategory}
    (h : ∀ x, Ψ.obj x = ⟨(Φ.obj x.1).1, prod.lift ((Φ.obj x.1).2 ≫ prod.fst)
      (familyPoint ρ N ((Φ.obj x.1).2 ≫ prod.snd) x.2 ≫ f)⟩) :
    Ψ = (productPoints K Φ).comp
      (ofFunctorMap ((Scheme.schemePoints (.of k)).map (prod.map (𝟙 Y) f))) := by
  have : (schemePrestack (Y ⨯ ρ.latticeAmbient N k)).p.Faithful :=
    inferInstanceAs (CategoryOfElements.π _).Faithful
  exact DerivedFoundations.basedFunctor_ext fun x =>
    (h x).trans (congrArg (Sigma.mk _) (productPoint_map _ _ f).symm)

theorem elementsProj_comp_eq : (elementsProj E (mapsOutOf K Φ)).comp Φ =
    (productPoints K Φ).comp (ofFunctorMap
      ((Scheme.schemePoints (.of k)).map (prod.map (𝟙 Y) (ρ.ambientProjection N K)))) :=
  eq_productPoints_comp Φ fun _ => congrArg (Sigma.mk _)
    ((productPoint_projection _ _).symm.trans (productPoint_map _ _ _))

variable {Φ}

/-- **Maps of points with maps out of an algebra** are maps of their images. -/
theorem bijective_productPoints_map {a b : (elementsPrestack E (mapsOutOf K Φ)).obj}
    (h : Function.Bijective (Φ.map : (a.1 ⟶ b.1) → _)) :
    Function.Bijective ((productPoints K Φ).map : (a ⟶ b) → _) := by
  refine ⟨fun f g e => Subtype.ext (h.1 (Subtype.ext congr(($e).1))), fun g => ?_⟩
  obtain ⟨h₁, h₂⟩ := productPoint_injective ((map_productPoint _ _ _).symm.trans g.2)
  obtain ⟨f, hf⟩ := h.2 ⟨g.1, h₁⟩
  exact ⟨⟨f, (congrArg (fun f => f.1.hom.comp a.2) hf).trans h₂⟩, Subtype.ext congr(($hf).1)⟩

/-- **The points with a map out of an algebra cover the locus over that of the points.** -/
theorem coversLocus_productPoints {U : (Y ⨯ ρ.latticeAmbient N k).left.Opens}
    (h : CoversLocus Φ {a | Set.range a.2.left ⊆ (U : Set (Y ⨯ ρ.latticeAmbient N k).left)ᶜ}) :
    CoversLocus (productPoints K Φ) {a | Set.range a.2.left ⊆
      (((prod.map (𝟙 Y) (ρ.ambientProjection N K)).left ⁻¹ᵁ U :
        (Y ⨯ ambientFamily ρ N K).left.Opens) : Set _)ᶜ} where
  mem b hb := by
    rintro _ ⟨p, rfl⟩ hp
    exact h.mem b.1 hb ⟨p, rfl⟩ ((productPoint_mem_iff _ _ p).1 hp)
  exists_smooth y hy hR p := by
    obtain ⟨R, y⟩ := y
    obtain ⟨a, φ, rfl⟩ := exists_productPoint y
    obtain ⟨b, m, hm, hp⟩ := h.exists_smooth ⟨R, a⟩ (by
      rintro _ ⟨p, rfl⟩ hp
      exact hy ⟨p, rfl⟩ ((productPoint_mem_iff a φ p).2 hp)) hR p
    exact ⟨⟨b, m.1.hom.comp φ⟩, ⟨m.1, (map_productPoint _ _ _).trans
      (congrArg (productPoint · _) m.2)⟩, hm, hp⟩

end SatakeTheory.OneLabel

end
