import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.ProductCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.Characteristic

/-!
# Charts of schemes and of products of prestacks

The points of a separated scheme have fibre products.  Affine open sets of a smooth scheme are
smooth charts of its prestack of points, and products of prestacks with smooth charts have them.

## Main results

* `SatakeTheory.Transforms.hasFibreProducts_schemePoints`: fibre products.
* `SatakeTheory.Transforms.hasChartAt_schemePoints`, `SatakeTheory.Transforms.IsProduct.hasChartAt`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite DerivedGeometry
  DerivedGeometry.ClassicalPrestack
open TensorProduct

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k]

/-- Products of points with smooth charts have them. -/
theorem IsProduct.hasChartAt {E X Y : ClassicalPrestack k}
    {s : E.toBasedCategory ⥤ᵇ X.toBasedCategory} {t : E.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    (h : IsProduct s t) {e : E.obj} (hs : Crystals.HasChartAt (s.obj e))
    (ht : Crystals.HasChartAt (t.obj e)) : Crystals.HasChartAt e := by
  obtain ⟨x, hx, _, ⟨f⟩⟩ := hs
  obtain ⟨y, hy, _, ⟨g⟩⟩ := ht
  obtain ⟨z, m, n, hz⟩ := h.exists_tensorPoint x y
  obtain ⟨φ, -, -⟩ := h.existsUnique_of_tensorPoint hz f g
  have : Algebra.Smooth k (Y.p.obj y ⊗[k] X.p.obj x) := .comp k (Y.p.obj y) _
  exact ⟨z, h.hasInfinitesimalLifting hx hy hz, .of_equiv (AlgEquiv.ofBijective _ hz), ⟨φ⟩⟩

/-- An algebra is of finite type if its spectrum is. -/
theorem finiteType_iff_algSpec (A : CommAlgCat.{u} k) : Algebra.FiniteType k A ↔
    LocallyOfFiniteType ((algSpec (.of k)).obj (op A)).hom :=
  RingHom.finiteType_algebraMap.symm.trans (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
    (φ := CommRingCat.ofHom (algebraMap k A))).symm

/-- An algebra is smooth if its spectrum is. -/
theorem smooth_iff_algSpec (A : CommAlgCat.{u} k) : Algebra.Smooth k A ↔
    AlgebraicGeometry.Smooth ((algSpec (.of k)).obj (op A)).hom :=
  RingHom.smooth_algebraMap.symm.trans (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth)
    (φ := CommRingCat.ofHom (algebraMap k A))).symm

/-- Maps of spectra are given by maps of algebras. -/
theorem exists_hom_algSpec {A B : CommAlgCat.{u} k}
    (f : (algSpec (.of k)).obj (op B) ⟶ (algSpec (.of k)).obj (op A)) :
    ∃ g : A ⟶ B, (algSpec (.of k)).map g.op = f := by
  obtain ⟨g, hg⟩ := (algSpec.fullyFaithful (R := .of k)).map_surjective f
  exact ⟨g.unop, hg⟩

theorem eq_of_algSpec_map_eq {A B : CommAlgCat.{u} k} {f g : A ⟶ B}
    (h : (algSpec (.of k)).map f.op = (algSpec (.of k)).map g.op) : f = g :=
  Quiver.Hom.op_inj ((algSpec.fullyFaithful (R := .of k)).map_injective h)

/-- The points of a separated scheme have fibre products. -/
theorem hasFibreProducts_schemePoints (Q : Over (Spec (.of k))) [IsSeparated Q.hom] :
    (schemePoints Q).HasFibreProducts := by
  rintro ⟨A, x⟩ ⟨B, y⟩
  change (algSpec (.of k)).obj (op A) ⟶ Q at x
  change (algSpec (.of k)).obj (op B) ⟶ Q at y
  have hP : IsPullback (pullback.fst x y).left (pullback.snd x y).left x.left y.left :=
    (IsPullback.of_hasPullback x y).map (Over.forget _)
  have : IsAffineHom x.left := by
    have : IsAffineHom (x.left ≫ Q.hom) := by
      rw [Over.w x]
      exact inferInstanceAs (IsAffineHom (Spec.map _))
    exact .of_comp x.left Q.hom
  have : IsAffineHom (pullback.snd x y).left := MorphismProperty.of_isPullback hP ‹_›
  have : IsAffine ((algSpec (.of k)).obj (op B)).left := inferInstanceAs (IsAffine (Spec _))
  obtain ⟨⟨C⟩, ⟨e⟩⟩ := essImage_algSpec.2 (isAffine_of_isAffineHom (pullback.snd x y).left)
  obtain ⟨m, hm⟩ := exists_hom_algSpec (e.hom ≫ pullback.fst x y)
  obtain ⟨n, hn⟩ := exists_hom_algSpec (e.hom ≫ pullback.snd x y)
  refine ⟨⟨C, e.hom ≫ pullback.fst x y ≫ x⟩, CategoryOfElements.homMk _ _ m ?_,
    CategoryOfElements.homMk _ _ n ?_, ?_, ?_⟩
  · exact (congrArg (· ≫ x) hm).trans (Category.assoc _ _ _)
  · exact (congrArg (· ≫ y) hn).trans ((Category.assoc _ _ _).trans
      (congrArg (e.hom ≫ ·) pullback.condition.symm))
  · rintro ⟨D, z⟩ ⟨f, hf⟩ ⟨g, hg⟩
    change (algSpec (.of k)).map f.op ≫ x = z at hf
    change (algSpec (.of k)).map g.op ≫ y = z at hg
    obtain ⟨t, ht⟩ := exists_hom_algSpec (pullback.lift _ _ (hf.trans hg.symm) ≫ e.inv)
    have ht₁ : (algSpec (.of k)).map t.op ≫ e.hom = pullback.lift _ _ (hf.trans hg.symm) := by
      rw [ht, Category.assoc, e.inv_hom_id, Category.comp_id]
    refine ⟨CategoryOfElements.homMk _ _ t ?_, ⟨?_, ?_⟩, ?_⟩
    · change (algSpec (.of k)).map t.op ≫ e.hom ≫ pullback.fst x y ≫ x = z
      rw [reassoc_of% ht₁, pullback.lift_fst_assoc, hf]
    · refine CategoryOfElements.ext _ _ _ (eq_of_algSpec_map_eq ?_)
      change (algSpec (.of k)).map (m ≫ t).op = (algSpec (.of k)).map f.op
      rw [op_comp, Functor.map_comp, hm, reassoc_of% ht₁, pullback.lift_fst]
    · refine CategoryOfElements.ext _ _ _ (eq_of_algSpec_map_eq ?_)
      change (algSpec (.of k)).map (n ≫ t).op = (algSpec (.of k)).map g.op
      rw [op_comp, Functor.map_comp, hn, reassoc_of% ht₁, pullback.lift_snd]
    · rintro ⟨t', ht'⟩ ⟨h₁, h₂⟩
      refine CategoryOfElements.ext _ _ _ (eq_of_algSpec_map_eq ?_)
      change (algSpec (.of k)).map t'.op = (algSpec (.of k)).map t.op
      have h₁' : m ≫ t' = f := congrArg Subtype.val h₁
      have h₂' : n ≫ t' = g := congrArg Subtype.val h₂
      rw [← cancel_mono e.hom, ht₁]
      refine pullback.hom_ext ?_ ?_
      · rw [pullback.lift_fst, ← h₁', op_comp, Functor.map_comp, hm, Category.assoc]
      · rw [pullback.lift_snd, ← h₂', op_comp, Functor.map_comp, hn, Category.assoc]
  · intro hA hB
    have hA' := (finiteType_iff_algSpec A).1 hA
    have hB' := (finiteType_iff_algSpec B).1 hB
    refine (finiteType_iff_algSpec C).2 ?_
    have : LocallyOfFiniteType x.left := by
      rw [← Over.w x] at hA'
      exact locallyOfFiniteType_of_comp x.left Q.hom
    have : LocallyOfFiniteType (pullback.snd x y).left := MorphismProperty.of_isPullback hP ‹_›
    have : IsIso e.hom.left := (Over.forget _).map_isIso e.hom
    rw [← Over.w (e.hom ≫ pullback.snd x y), Over.comp_left]
    have := MorphismProperty.comp_mem @LocallyOfFiniteType e.hom.left (pullback.snd x y).left
      inferInstance inferInstance
    exact MorphismProperty.comp_mem @LocallyOfFiniteType _ _ this hB'

section Open

variable {Q : Over (Spec (.of k))} {B : CommAlgCat.{u} k} (ι : (algSpec (.of k)).obj (op B) ⟶ Q)
  [IsOpenImmersion ι.left]

/-- Points whose space lies in an affine open set are given by maps of algebras. -/
theorem exists_hom_of_range_subset {T : CommAlgCat.{u} k} (τ : (algSpec (.of k)).obj (op T) ⟶ Q)
    (h : Set.range τ.left ⊆ Set.range ι.left) :
    ∃ g : B ⟶ T, (algSpec (.of k)).map g.op ≫ ι = τ := by
  obtain ⟨g, hg⟩ := exists_hom_algSpec (Over.homMk (IsOpenImmersion.lift ι.left τ.left h) (by
    rw [← Over.w ι, IsOpenImmersion.lift_fac_assoc, Over.w τ]) :
      (algSpec (.of k)).obj (op T) ⟶ (algSpec (.of k)).obj (op B))
  refine ⟨g, Over.OverMorphism.ext ?_⟩
  rw [hg]
  exact IsOpenImmersion.lift_fac ι.left τ.left h

/-- Affine open sets of a scheme are points that lift along thickenings. -/
theorem hasInfinitesimalLifting_of_isOpenImmersion :
    (schemePoints Q).HasInfinitesimalLifting ⟨B, ι⟩ := by
  rintro ⟨T, τ⟩ ⟨T₀, τ₀⟩ ⟨p, hp⟩ hs hz ⟨f, hf⟩
  change (algSpec (.of k)).map p.op ≫ τ = τ₀ at hp
  change (algSpec (.of k)).map f.op ≫ ι = τ₀ at hf
  change Function.Surjective p.hom at hs
  change ∀ x y, p.hom x = 0 → p.hom y = 0 → x * y = 0 at hz
  have key (z : PrimeSpectrum T) : z ∈ Set.range (PrimeSpectrum.comap p.hom.toRingHom) := by
    rw [range_comap_of_surjective _ _ hs]
    exact fun a ha => z.2.mem_of_pow_mem 2 (by rw [pow_two, hz a a ha ha]; exact z.1.zero_mem)
  have hsurj : Function.Surjective ((algSpec (.of k)).map p.op).left := key
  obtain ⟨g, hg⟩ := exists_hom_of_range_subset ι τ (by
    rw [← hsurj.range_comp τ.left]
    rintro _ ⟨z, rfl⟩
    exact ⟨((algSpec (.of k)).map f.op).left z, congrArg (fun h => h.left z) (hf.trans hp.symm)⟩)
  have : Mono ι := Over.mono_of_mono_left ι
  refine ⟨CategoryOfElements.homMk _ _ g hg, CategoryOfElements.ext _ _ _ (eq_of_algSpec_map_eq ?_)⟩
  change (algSpec (.of k)).map (g ≫ p).op = (algSpec (.of k)).map f.op
  rw [← cancel_mono ι, op_comp, Functor.map_comp, Category.assoc, hg, hp, hf]

end Open

/-- Points with values in a field lie in an affine open set. -/
theorem exists_affine_point {Q : Over (Spec (.of k))} {q : (schemePoints Q).obj}
    (hq : IsField ((schemePoints Q).p.obj q)) :
    ∃ y : (schemePoints Q).obj, IsOpenImmersion (y.2 : (algSpec (.of k)).obj (op y.1) ⟶ Q).left ∧
      Nonempty (y ⟶ q) := by
  obtain ⟨K, x⟩ := q
  change (algSpec (.of k)).obj (op K) ⟶ Q at x
  change IsField K at hq
  let := hq.toField
  let z : PrimeSpectrum K := ⊥
  let 𝒰 := Q.left.affineCover
  let i := 𝒰.idx (x.left z)
  let j : Over.mk (𝒰.f i ≫ Q.hom) ⟶ Q := Over.homMk (𝒰.f i)
  obtain ⟨⟨B⟩, ⟨e⟩⟩ := essImage_algSpec.2 (inferInstanceAs (IsAffine (𝒰.X i)) :
    IsAffine (Over.mk (𝒰.f i ≫ Q.hom)).left)
  have : IsIso e.hom.left := (Over.forget _).map_isIso e.hom
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion (𝒰.f i))
  have : IsOpenImmersion (e.hom ≫ j).left := by
    rw [Over.comp_left]
    infer_instance
  obtain ⟨g, hg⟩ := exists_hom_of_range_subset (e.hom ≫ j) x (by
    rintro _ ⟨z', rfl⟩
    obtain ⟨v, hv⟩ := 𝒰.covers (x.left z)
    exact ⟨e.inv.left v, ((congrArg (fun h => h.left v) (e.inv_hom_id_assoc j)).trans hv).trans
      (congrArg x.left (Subsingleton.elim (α := PrimeSpectrum K) z z'))⟩)
  exact ⟨⟨B, e.hom ≫ j⟩, this, ⟨CategoryOfElements.homMk _ _ g hg⟩⟩

/-- Points of smooth schemes with values in a field have smooth charts. -/
theorem hasChartAt_schemePoints {Q : Over (Spec (.of k))} [AlgebraicGeometry.Smooth Q.hom]
    {q : (schemePoints Q).obj} (hq : IsField ((schemePoints Q).p.obj q)) :
    Crystals.HasChartAt q := by
  obtain ⟨⟨B, ι⟩, hι, h⟩ := exists_affine_point hq
  change (algSpec (.of k)).obj (op B) ⟶ Q at ι
  refine ⟨⟨B, ι⟩, hasInfinitesimalLifting_of_isOpenImmersion ι, (smooth_iff_algSpec B).2 ?_, h⟩
  rw [← Over.w ι]
  infer_instance

/-- Points of schemes of finite type with values in a field come from algebras of finite type. -/
theorem exists_finiteType_point {Q : Over (Spec (.of k))} [LocallyOfFiniteType Q.hom]
    {q : (schemePoints Q).obj} (hq : IsField ((schemePoints Q).p.obj q)) :
    ∃ y : (schemePoints Q).obj, Algebra.FiniteType k ((schemePoints Q).p.obj y) ∧
      Nonempty (y ⟶ q) := by
  obtain ⟨⟨B, ι⟩, hι, h⟩ := exists_affine_point hq
  change (algSpec (.of k)).obj (op B) ⟶ Q at ι
  refine ⟨⟨B, ι⟩, (finiteType_iff_algSpec B).2 ?_, h⟩
  rw [← Over.w ι]
  infer_instance

end SatakeTheory.Transforms

end
