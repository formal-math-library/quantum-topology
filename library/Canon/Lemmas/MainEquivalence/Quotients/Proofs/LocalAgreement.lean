import Canon.Lemmas.MainEquivalence.Hecke.Proofs.PointsAlong
import Canon.Lemmas.MainEquivalence.Quotients.Proofs.LocalPowers
import Canon.Lemmas.SatakeTheory.Existence.Values.CoveredLocus
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.CutTransport

/-!
# Crystals on affine schemes that agree smooth locally

Crystals on an affine scheme may become isomorphic over smooth algebras that cover the spectrum.
This is kept by products and is local itself.

## Main definition and results

* `MainEquivalence.AgreeLocally`: the condition.
* `MainEquivalence.AgreeLocally.prod`: products.
* `MainEquivalence.AgreeLocally.of_smooth`: it is smooth local.
* `MainEquivalence.AgreeLocally.exists_pow_eq`: equal powers, over smooth domains.
* `MainEquivalence.AgreeLocally.exists_pow_eq_of_finiteType`: the same for crystals that agree on an
  algebra that reaches the generic point.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite DerivedGeometry LanglandsSpectral
open SatakeTheory.MainEquivalence
open DerivedGeometry.Prestack (SheafClasses pullbackClass)
open DerivedGeometry.ClassicalPrestack (ofFunctorMap deRhamMap)

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {B A A' : CommAlgCat.{u} k}

/-- The pullback of crystals along a map of algebras. -/
abbrev alongMap (f : B ⟶ A) :
    SheafClasses (affineBase B).deRham →* SheafClasses (affineBase A).deRham :=
  pullbackClass (deRhamMap (ofFunctorMap (coyoneda.map f.op)))

theorem alongMap_comp (f : B ⟶ A) (g : A ⟶ A') (c : SheafClasses (affineBase B).deRham) :
    alongMap (f ≫ g) c = alongMap g (alongMap f c) := by
  have h : deRhamMap (ofFunctorMap (coyoneda.map (f ≫ g).op)) =
      deRhamMap (ofFunctorMap (coyoneda.map g.op)) ≫
        deRhamMap (ofFunctorMap (coyoneda.map f.op)) :=
    (coyoneda ⋙ functorDeRham k).map_comp g.op f.op
  rw [alongMap, h, ← Prestack.pullbackClass_pullbackClass]

/-- The classes of a crystal at two points with a map between their images. -/
theorem alongMap_pullbackClass_pointsTo {Z Z' : ClassicalPrestack k}
    {G : Z.toBasedCategory ⥤ᵇ Z'.toBasedCategory} {a : Z.obj} {b : Z'.obj}
    {f : Z.p.obj a ⟶ Z'.p.obj b} {m : G.obj a ⟶ b} (hm : Z'.p.IsHomLift f m)
    (c : SheafClasses Z'.deRham) : alongMap f (pullbackClass (deRhamMap ((pointsTo a).comp G)) c) =
      pullbackClass (deRhamMap (pointsTo b)) c := by
  obtain ⟨α⟩ := nonempty_pointsAlong_pointsTo_natTrans (G' := BasedFunctor.id _) hm
  exact (Prestack.pullbackClass_pullbackClass _ _ c).trans
    (DFunLike.congr_fun (SatakeTheory.Tori.pullbackClass_eq_of_natTrans α) c)

/-- The classes of a crystal at two points of a prestack with a map. -/
theorem alongMap_map {Z : ClassicalPrestack k} {a b : Z.obj} (m : a ⟶ b)
    (c : SheafClasses Z.deRham) :
    alongMap (Z.p.map m) (pullbackClass (deRhamMap (pointsTo a)) c) =
      pullbackClass (deRhamMap (pointsTo b)) c :=
  alongMap_pullbackClass_pointsTo (G := BasedFunctor.id _) (m := m) (.map m) c

/-- The class of a crystal at a point under an image of a point. -/
theorem alongMap_of_hom {Z Z' : ClassicalPrestack k} {G : Z.toBasedCategory ⥤ᵇ Z'.toBasedCategory}
    {a : Z.obj} {b : Z'.obj} (m : G.obj a ⟶ b) (c : SheafClasses Z'.deRham) :
    alongMap (eqToHom (G.w_obj a).symm ≫ Z'.p.map m)
        (pullbackClass (deRhamMap ((pointsTo a).comp G)) c) =
      pullbackClass (deRhamMap (pointsTo b)) c :=
  alongMap_pullbackClass_pointsTo (m := m)
    (IsHomLift.of_fac' _ _ _ (G.w_obj a) rfl (by simp)) c

/-- The classes of a crystal at the images of two points with a map. -/
theorem alongMap_map_comp {Z Z' : ClassicalPrestack k} (G : Z.toBasedCategory ⥤ᵇ Z'.toBasedCategory)
    {a b : Z.obj} (m : a ⟶ b) (c : SheafClasses Z'.deRham) :
    alongMap (Z.p.map m) (pullbackClass (deRhamMap ((pointsTo a).comp G)) c) =
      pullbackClass (deRhamMap ((pointsTo b).comp G)) c := by
  obtain ⟨α⟩ := nonempty_pointsAlong_pointsTo_natTrans (G := G) (G' := G) (a := a) (b := b)
    (m := G.map m) ((G.isHomLift_iff _ _).2 (.map m))
  exact (Prestack.pullbackClass_pullbackClass _ _ c).trans
    (DFunLike.congr_fun (SatakeTheory.Tori.pullbackClass_eq_of_natTrans α) c)

/-- Two crystals on an affine scheme **agree smooth locally**. -/
def AgreeLocally (c d : SheafClasses (affineBase B).deRham) : Prop :=
  ∀ p : PrimeSpectrum B, ∃ (A : CommAlgCat.{u} k) (f : B ⟶ A), f.hom.toRingHom.Smooth ∧
    p ∈ Set.range (PrimeSpectrum.comap f.hom.toRingHom) ∧ alongMap f c = alongMap f d

variable {c d c' d' : SheafClasses (affineBase B).deRham}

theorem AgreeLocally.refl (c : SheafClasses (affineBase B).deRham) : AgreeLocally c c := fun p =>
  ⟨B, 𝟙 B, .id _, ⟨p, rfl⟩, rfl⟩

/-- Crystals that agree smooth locally do so after pullback. -/
theorem AgreeLocally.map (h : AgreeLocally c d) (f : B ⟶ A) :
    AgreeLocally (alongMap f c) (alongMap f d) := fun p => by
  obtain ⟨A', f', hf', hp, e⟩ := h (PrimeSpectrum.comap f.hom.toRingHom p)
  obtain ⟨C, i, j, hij, hi, hp'⟩ := SatakeTheory.exists_smooth_square f f' hf' hp
  exact ⟨C, i, hi, hp', by rw [← alongMap_comp, ← alongMap_comp, hij, alongMap_comp, e,
    alongMap_comp]⟩

/-- Products of crystals that agree smooth locally do so. -/
theorem AgreeLocally.mul (h : AgreeLocally c d) (h' : AgreeLocally c' d') :
    AgreeLocally (c * c') (d * d') := fun p => by
  obtain ⟨A, f, hf, ⟨q, rfl⟩, e⟩ := h p
  obtain ⟨A', f', hf', hq, e'⟩ := h' (PrimeSpectrum.comap f.hom.toRingHom q)
  obtain ⟨C, i, j, hij, hi, r, rfl⟩ := SatakeTheory.exists_smooth_square f f' hf' hq
  refine ⟨C, f ≫ i, hf.comp hi, ⟨r, rfl⟩, ?_⟩
  rw [map_mul, map_mul, alongMap_comp f i c, e, ← alongMap_comp, hij, alongMap_comp f' j c', e',
    ← alongMap_comp]

/-- **Finite products of crystals that agree smooth locally** do so. -/
theorem AgreeLocally.prod {I : Type*} {s : Finset I} {c d : I → SheafClasses (affineBase B).deRham}
    (h : ∀ i ∈ s, AgreeLocally (c i) (d i)) : AgreeLocally (∏ i ∈ s, c i) (∏ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .refl _
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- **Agreement smooth locally is smooth local.** -/
theorem AgreeLocally.of_smooth
    (h : ∀ p : PrimeSpectrum B, ∃ (A : CommAlgCat.{u} k) (f : B ⟶ A), f.hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap f.hom.toRingHom) ∧
        AgreeLocally (alongMap f c) (alongMap f d)) : AgreeLocally c d := fun p => by
  obtain ⟨A, f, hf, ⟨q, rfl⟩, e⟩ := h p
  obtain ⟨A', g, hg, ⟨r, rfl⟩, e'⟩ := e q
  exact ⟨A', f ≫ g, hf.comp hg, ⟨r, rfl⟩, by rw [alongMap_comp, alongMap_comp, e']⟩

/-- **Crystals agree smooth locally** if they do so at points under an image of a point. -/
theorem AgreeLocally.of_points {Z Z' : ClassicalPrestack k}
    {G : Z.toBasedCategory ⥤ᵇ Z'.toBasedCategory} {a : Z.obj} {c : SheafClasses Z'.deRham}
    {d : SheafClasses (affineBase (Z.p.obj a)).deRham}
    (h : ∀ p : PrimeSpectrum (Z'.p.obj (G.obj a)), ∃ (b : Z'.obj) (m : G.obj a ⟶ b),
      (Z'.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (Z'.p.map m).hom.toRingHom) ∧
          pullbackClass (deRhamMap (pointsTo b)) c =
            alongMap (eqToHom (G.w_obj a).symm ≫ Z'.p.map m) d) :
    AgreeLocally (pullbackClass (deRhamMap ((pointsTo a).comp G)) c) d := fun p => by
  have e : Z'.p.obj (G.obj a) = Z.p.obj a := G.w_obj a
  obtain ⟨b, m, hm, hp, hb⟩ := h (PrimeSpectrum.comap (eqToHom e).hom.toRingHom p)
  obtain ⟨hs, hp'⟩ := SatakeTheory.smooth_eqToHom_comp e.symm rfl hm hp
  rw [eqToHom_refl, Category.comp_id] at hs hp'
  exact ⟨_, _, hs, hp', (alongMap_of_hom m c).trans hb⟩

/-- Crystals that agree smooth locally with invertible ones are invertible. -/
theorem AgreeLocally.isUnit (h : AgreeLocally c d) (hd : IsUnit d) : IsUnit c :=
  isUnit_of_smoothLocally fun p =>
    let ⟨A, f, hf, hp, he⟩ := h p
    ⟨A, f, hf, hp, he ▸ hd.map _⟩

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  [IsDomain B] [Algebra.Smooth k B]

/-- **Invertible crystals on a smooth domain have equal powers** if they agree smooth locally on an
algebra of finite type that reaches the generic point. -/
theorem AgreeLocally.exists_pow_eq_of_finiteType {f : B ⟶ A}
    (h : AgreeLocally (alongMap f c) (alongMap f d)) (hc : IsUnit c) (hd : IsUnit d)
    (hf : f.hom.toRingHom.FiniteType)
    (hp : ⊥ ∈ Set.range (PrimeSpectrum.comap f.hom.toRingHom)) : ∃ m ≠ 0, c ^ m = d ^ m := by
  obtain ⟨d, rfl⟩ := hd
  obtain ⟨p, hp⟩ := hp
  obtain ⟨A', g, hg, ⟨q, rfl⟩, he⟩ := h p
  have hg' : g.hom.toRingHom.FiniteType := .of_finitePresentation hg.finitePresentation
  obtain ⟨m, hm, h₁⟩ := exists_pow_eq_one_of_finiteType (hc.mul d⁻¹.isUnit) (f := f ≫ g)
    (hg'.comp hf) ⟨q, hp⟩ (by
      change alongMap (f ≫ g) (c * _) = 1
      rw [map_mul, alongMap_comp, he, ← alongMap_comp, ← map_mul, d.mul_inv, map_one])
  refine ⟨m, hm, ?_⟩
  rwa [mul_pow, ← Units.val_pow_eq_pow_val, inv_pow, Units.mul_inv_eq_one] at h₁

/-- **Crystals on a smooth domain that agree smooth locally** have equal powers if one of them is
invertible. -/
theorem AgreeLocally.exists_pow_eq (h : AgreeLocally c d) (hd : IsUnit d) :
    ∃ m ≠ 0, c ^ m = d ^ m :=
  (h.map (𝟙 B)).exists_pow_eq_of_finiteType (h.isUnit hd) hd (.id _) ⟨⊥, rfl⟩

end MainEquivalence

end
