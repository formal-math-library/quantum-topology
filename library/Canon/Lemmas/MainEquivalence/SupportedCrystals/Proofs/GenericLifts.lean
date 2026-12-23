import Canon.Lemmas.LanglandsTheory.ChartDetect.Proofs.Detection
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.LiftedPoints
import Canon.Lemmas.SatakeTheory.Values.QuasiFiniteLifts

/-!
# Generic lifts from smooth lifts

Let the points over fields of a prestack have models of finite type.  Points over domains lift
generically or not at all along a morphism from it, if maps to the images of points over fields come
smooth locally from maps to the images of the models.

## Main results

* `MainEquivalence.exists_model_of_hom`: models of finite type become larger.
* `MainEquivalence.exists_field_of_hom`: lifts at fields of points over larger domains.
* `MainEquivalence.liftsGenerically_of_exists_smooth`: the criterion.
-/

universe u

open CategoryTheory DerivedGeometry LanglandsTheory

namespace MainEquivalence

variable {k : Type u} [Field k] {E P : ClassicalPrestack k}
  (Φ : E.toBasedCategory ⥤ᵇ P.toBasedCategory)

/-- If a point `c` and an algebra `R`, both of finite type, map to a point `x`, then a point of
finite type maps to `x` by an injective map of algebras through which that of `R` factors. -/
theorem exists_model_of_hom {c x : E.obj} (φ : c ⟶ x) (hc : Algebra.FiniteType k (E.p.obj c))
    {R : CommAlgCat.{u} k} (hR : Algebra.FiniteType k R) (w : R ⟶ E.p.obj x) :
    ∃ (c' : E.obj) (φ' : c' ⟶ x) (g : R ⟶ E.p.obj c'), Algebra.FiniteType k (E.p.obj c') ∧
      Function.Injective (E.p.map φ').hom ∧ g ≫ E.p.map φ' = w := by
  let f := Algebra.TensorProduct.productMap w.hom (E.p.map φ).hom
  obtain ⟨c', m, e, hm⟩ := exists_pushforward c (A := CommAlgCat.of k f.range)
    (CommAlgCat.ofHom (f.rangeRestrict.comp Algebra.TensorProduct.includeRight))
  obtain ⟨φ', ⟨hφ', -⟩, -⟩ := E.existsUnique_factor m φ (e.hom ≫ CommAlgCat.ofHom f.range.val) (by
    rw [← Category.assoc, hm]
    exact CommAlgCat.hom_ext (AlgHom.ext fun b =>
      Algebra.TensorProduct.productMap_right_apply (f := w.hom) (g := (E.p.map φ).hom) b))
  have := hR.trans (hc.baseChange R)
  have hfin : Algebra.FiniteType k f.range :=
    .of_surjective f.rangeRestrict f.rangeRestrict_surjective
  refine ⟨c', φ', CommAlgCat.ofHom (f.rangeRestrict.comp Algebra.TensorProduct.includeLeft) ≫ e.inv,
    hfin.equiv (CommAlgCat.algEquivOfIso e).symm, ?_, ?_⟩
  · rw [hφ']
    exact Subtype.val_injective.comp (CommAlgCat.algEquivOfIso e).injective
  · rw [hφ', Category.assoc, e.inv_hom_id_assoc]
    exact CommAlgCat.hom_ext (AlgHom.ext fun b =>
      Algebra.TensorProduct.productMap_left_apply (f := w.hom) (g := (E.p.map φ).hom) b)

/-- If a point over a domain lifts at an extension field, so do the points over larger domains. -/
theorem exists_field_of_hom {a a' : P.obj} (μ : a ⟶ a') (hd : IsDomain (P.p.obj a'))
    (hμ : Function.Injective (P.p.map μ).hom) {e : E.obj} (he : IsField (E.p.obj e))
    (m : a ⟶ Φ.obj e) (hm : Function.Injective (P.p.map m).hom) :
    ∃ (e' : E.obj) (χ : a' ⟶ Φ.obj e'), IsField (E.p.obj e') ∧
      Function.Injective (P.p.map χ).hom := by
  let := he.toField
  let ι := IsScalarTower.toAlgHom k (P.p.obj a') (FractionRing (P.p.obj a'))
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  obtain ⟨N, _, _, g, h, hgh⟩ := exists_extension_pair (L := E.p.obj e)
    (P.p.map m ≫ eqToHom (Φ.w_obj e)).hom (ι.comp (P.p.map μ).hom)
    ((ConcreteCategory.bijective_of_isIso (eqToHom (Φ.w_obj e))).1.comp hm) (hι.comp hμ)
  obtain ⟨e', n, j, hn⟩ := exists_pushforward e (A := CommAlgCat.of k N) (CommAlgCat.ofHom g)
  obtain ⟨χ, ⟨hχ, -⟩, -⟩ := P.existsUnique_factor μ (m ≫ Φ.map n)
    (CommAlgCat.ofHom (h.comp ι) ≫ j.inv ≫ eqToHom (Φ.w_obj e').symm) (by
      have h₁ : P.p.map (Φ.map n) = eqToHom (Φ.w_obj e) ≫ E.p.map n ≫ eqToHom (Φ.w_obj e').symm :=
        CategoryTheory.Functor.congr_hom Φ.w n
      have h₂ : P.p.map μ ≫ CommAlgCat.ofHom (h.comp ι) =
        (P.p.map m ≫ eqToHom (Φ.w_obj e)) ≫ CommAlgCat.ofHom g := CommAlgCat.hom_ext hgh.symm
      rw [P.p.map_comp, h₁, (Iso.eq_comp_inv j).2 hn, reassoc_of% h₂]
      simp only [Category.assoc])
  refine ⟨e', χ, (CommAlgCat.algEquivOfIso j).toMulEquiv.isField (Field.toIsField N), ?_⟩
  rw [hχ]
  exact (ConcreteCategory.bijective_of_isIso (j.inv ≫ eqToHom (Φ.w_obj e').symm)).1.comp
    (h.toRingHom.injective.comp hι)

/-- **Points over domains lift generically or not at all** along a morphism from a prestack whose
points over fields have models of finite type, if maps to the images of points over fields come
smooth locally from maps to the images of the models. -/
theorem liftsGenerically_of_exists_smooth
    (hE : ∀ y : E.obj, IsField (E.p.obj y) → ∃ (c x : E.obj) (φ : c ⟶ x) (_ : y ⟶ x),
      Algebra.FiniteType k (E.p.obj c) ∧ IsField (E.p.obj x) ∧ Function.Injective (E.p.map φ).hom)
    (hP : ∀ a : P.obj, IsDomain (P.p.obj a) → Algebra.FiniteType k (P.p.obj a) →
      ∃ (a' : P.obj) (μ : a ⟶ a'), IsDomain (P.p.obj a') ∧ Algebra.FiniteType k (P.p.obj a') ∧
        Function.Injective (P.p.map μ).hom ∧ ∀ (c x : E.obj) (φ : c ⟶ x) (χ : a' ⟶ Φ.obj x)
          (g : P.p.obj a' ⟶ P.p.obj (Φ.obj c)), Function.Injective (P.p.map (Φ.map φ)).hom →
          g ≫ P.p.map (Φ.map φ) = P.p.map χ → ∀ p : PrimeSpectrum (E.p.obj c),
            ∃ (z : E.obj) (m : c ⟶ z) (l : a' ⟶ Φ.obj z), P.p.map l = g ≫ P.p.map (Φ.map m) ∧
              (E.p.map m).hom.toRingHom.Smooth ∧
                p ∈ Set.range (PrimeSpectrum.comap (E.p.map m).hom.toRingHom)) :
    LiftsGenerically Φ := by
  have hw {y z : E.obj} (m : y ⟶ z) :
      P.p.map (Φ.map m) = eqToHom (Φ.w_obj y) ≫ E.p.map m ≫ eqToHom (Φ.w_obj z).symm :=
    CategoryTheory.Functor.congr_hom Φ.w m
  have hi {A B : CommAlgCat.{u} k} (h : A = B) : Function.Injective (eqToHom h).hom :=
    (ConcreteCategory.bijective_of_isIso (eqToHom h)).1
  have hF {e : E.obj} (he : IsField (E.p.obj e)) : IsField (P.p.obj (Φ.obj e)) :=
    (congrArg (fun A : CommAlgCat.{u} k => IsField A) (Φ.w_obj e)).mpr he
  have hinj {b c : P.obj} (hb : IsField (P.p.obj b)) (hc : IsField (P.p.obj c)) (ν : b ⟶ c) :
      Function.Injective (P.p.map ν).hom :=
    letI := hb.toField
    letI := hc.nontrivial
    (P.p.map ν).hom.toRingHom.injective
  refine fun a hd hf hfin => or_iff_not_imp_left.2 fun h => ?_
  simp only [pointsOff, Set.mem_ofPred_eq, not_forall, not_isEmpty_iff, exists_prop] at h
  obtain ⟨b, m₀, hb, hm₀, e, he, ⟨ν⟩⟩ := h
  obtain ⟨a', μ, hd', hf', hμ, h⟩ := hP a hd hf
  obtain ⟨e', χ, he', hχ⟩ := exists_field_of_hom Φ μ hd' hμ he (m₀ ≫ ν)
    (P.p.map_comp m₀ ν ▸ (hinj hb (hF he) ν).comp hm₀)
  obtain ⟨c, x, φ, ψ, hc, hx, hφ⟩ := hE e' he'
  obtain ⟨c₁, φ₁, g, hc₁, hφ₁, hg⟩ := exists_model_of_hom φ hc hf'
    (P.p.map (χ ≫ Φ.map ψ) ≫ eqToHom (Φ.w_obj x))
  have := hx.isDomain
  have : IsDomain (E.p.obj c₁) := hφ₁.isDomain (E.p.map φ₁).hom.toRingHom
  obtain ⟨z, m, l, hl, hm, q, hq⟩ := h c₁ x φ₁ (χ ≫ Φ.map ψ) (g ≫ eqToHom (Φ.w_obj c₁).symm)
    (hw φ₁ ▸ (hi (Φ.w_obj x).symm).comp (hφ₁.comp (hi (Φ.w_obj c₁))))
    (by simp [hw, reassoc_of% hg]) ⊥
  have hl' : P.p.map (μ ≫ l) ≫ eqToHom (Φ.w_obj z) = P.p.map μ ≫ g ≫ E.p.map m := by
    simp [hl, hw]
  refine SatakeTheory.exists_quasiFinite_lift Φ hd hf hfin (μ ≫ l) ?_
    (q := PrimeSpectrum.comap (eqToHom (Φ.w_obj z)).hom.toRingHom q) ?_
  · have hz : Algebra.FiniteType k (E.p.obj z) := RingHom.finiteType_algebraMap.1 <|
      (E.p.map m).hom.comp_algebraMap ▸
        (RingHom.FiniteType.of_finitePresentation hm.finitePresentation).comp
          (RingHom.finiteType_algebraMap.2 hc₁)
    refine .of_comp_finiteType (f := algebraMap k _) ?_
    rw [AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap, RingHom.finiteType_algebraMap, Φ.w_obj]
    exact hz
  · have hg' : Function.Injective g.hom := .of_comp (f := (E.p.map φ₁).hom) <|
      show Function.Injective (g ≫ E.p.map φ₁).hom from hg ▸ (hi _).comp
        (P.p.map_comp χ _ ▸ (hinj (hF he') (hF hx) (Φ.map ψ)).comp hχ)
    have h₁ : PrimeSpectrum.comap (P.p.map (μ ≫ l)).hom.toRingHom
        (PrimeSpectrum.comap (eqToHom (Φ.w_obj z)).hom.toRingHom q) =
      PrimeSpectrum.comap (P.p.map μ ≫ g).hom.toRingHom ⊥ :=
        (congrArg (fun f => PrimeSpectrum.comap f.hom.toRingHom q) hl').trans
          (congrArg (PrimeSpectrum.comap (P.p.map μ ≫ g).hom.toRingHom) hq)
    rw [h₁]
    exact Ideal.comap_bot_of_injective _ (hg'.comp hμ)

end MainEquivalence
