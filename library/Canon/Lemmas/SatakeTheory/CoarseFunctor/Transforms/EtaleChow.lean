import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ChowLines
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Chow covers that are étale over a product of lines

An integral proper scheme over an algebraically closed field has, near its generic point, an étale
map to affine space.  By Chow's lemma it extends to a modification of the scheme that is closed in a
product of projective lines.

## Main results

* `AlgebraicGeometry.exists_isOpenImmersion_lineProduct`: affine space is open in a product of
  projective lines.
* `AlgebraicGeometry.exists_etale_lineProduct`: étale maps from smooth schemes to such products.
* `SatakeTheory.Transforms.exists_chow_etale`
-/

noncomputable section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

/-- A separated map from an irreducible scheme is an isomorphism over an open set where it has a
section that is an open immersion. -/
theorem isIso_morphismRestrict_of_comp_eq {W S X : Scheme.{u}} [IrreducibleSpace S] [Nonempty W]
    (g : S ⟶ X) [IsSeparated g] (s : W ⟶ S) [IsOpenImmersion s] (w : W ⟶ X) [IsOpenImmersion w]
    (h : s ≫ g = w) : IsIso (g ∣_ w.opensRange) ∧
      (g ⁻¹ᵁ w.opensRange).ι = (g ∣_ w.opensRange) ≫ w.isoOpensRange.inv ≫ s := by
  set U := w.opensRange
  have h0 : (w.isoOpensRange.inv ≫ s) ≫ g = U.ι := by
    rw [Category.assoc, h, Scheme.Hom.isoOpensRange_inv_comp]
  let σ : U.toScheme ⟶ (g ⁻¹ᵁ U).toScheme :=
    IsOpenImmersion.lift (g ⁻¹ᵁ U).ι (w.isoOpensRange.inv ≫ s) (by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι]
      change g ((w.isoOpensRange.inv ≫ s) x) ∈ U
      rw [← Scheme.Hom.comp_apply, h0]
      exact x.2)
  have hσ : σ ≫ (g ⁻¹ᵁ U).ι = w.isoOpensRange.inv ≫ s := IsOpenImmersion.lift_fac _ _ _
  have hσg : σ ≫ (g ∣_ U) = 𝟙 _ := by
    rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hσ, h0,
      Category.id_comp]
  have h1 : IsOpenImmersion (σ ≫ (g ⁻¹ᵁ U).ι) := hσ ▸ inferInstance
  have : IsOpenImmersion σ := .of_comp σ (g ⁻¹ᵁ U).ι
  have : IsClosedImmersion (σ ≫ (g ∣_ U)) := hσg ▸ inferInstance
  have : IsClosedImmersion σ := .of_comp σ (g ∣_ U)
  have : Nonempty U := .map w.isoOpensRange.hom inferInstance
  have : Nonempty (g ⁻¹ᵁ U).toScheme := .map σ inferInstance
  have : PreconnectedSpace (g ⁻¹ᵁ U).toScheme := isPreconnected_iff_preconnectedSpace.1
    ((PreirreducibleSpace.isPreirreducible_univ (X := S)).open_subset (g ⁻¹ᵁ U).2
      (Set.subset_univ _)).isPreconnected
  have : Surjective σ := ⟨Set.range_eq_univ.1 <| IsClopen.eq_univ
    ⟨σ.isClosedEmbedding.isClosed_range, σ.isOpenEmbedding.isOpen_range⟩ (Set.range_nonempty _)⟩
  have : IsIso σ := (isIso_iff_isOpenImmersion_and_surjective σ).2 ⟨inferInstance, inferInstance⟩
  have h2 : g ∣_ U = inv σ := (IsIso.inv_eq_of_hom_inv_id hσg).symm
  refine ⟨h2 ▸ inferInstance, ?_⟩
  rw [h2, IsIso.eq_inv_comp, hσ]

section Lines

attribute [local instance] MvPolynomial.algebraMvPolynomial

variable {A : Type u} [CommRing A]

/-- **Affine space is open in a product of projective lines.** -/
theorem exists_isOpenImmersion_lineProduct (C : ∀ ⦃Q : Scheme.{u}⦄, (Q ⟶ Spec (.of A)) → Prop)
    (hpoint : C (𝟙 (Spec (.of A)))) (hline : C (projectiveLine A).hom)
    (hprod : ∀ ⦃Q R : Scheme.{u}⦄ (q : Q ⟶ Spec (.of A)) (r : R ⟶ Spec (.of A)),
      C q → C r → C (pullback.fst q r ≫ q)) (n : ℕ) :
    ∃ (T : Scheme.{u}) (t : T ⟶ Spec (.of A)) (j : Spec (.of (MvPolynomial (Fin n) A)) ⟶ T),
      C t ∧ IsProper t ∧ IsOpenImmersion j ∧
        j ≫ t = Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin n) A))) := by
  induction n with
  | zero =>
    let e := (MvPolynomial.isEmptyAlgEquiv A (Fin 0)).toRingEquiv.toCommRingCatIso
    refine ⟨_, 𝟙 _, Spec.map e.inv, hpoint, inferInstance, inferInstance, ?_⟩
    rw [Category.comp_id]
    congr 1
  | succ n ih =>
    obtain ⟨T, t, j, hC, ht, hj, hjt⟩ := ih
    let l := (projectiveLine A).hom
    let c := projectiveLine.chart A 0
    let P := MvPolynomial (Fin 1) A
    let B := MvPolynomial (Fin n) A
    let Q := MvPolynomial (Fin n) P
    have h1 : IsPullback (Spec.map (CommRingCat.ofHom (algebraMap B Q)))
        (Spec.map (CommRingCat.ofHom (algebraMap P Q)))
        (Spec.map (CommRingCat.ofHom (algebraMap A B)))
        (Spec.map (CommRingCat.ofHom (algebraMap A P))) :=
      isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isPushout A B P Q)
    let e : MvPolynomial (Fin (n + 1)) A ≃ₐ[A] Q :=
      (MvPolynomial.renameEquiv A finSumFinEquiv.symm).trans (MvPolynomial.sumAlgEquiv A _ _)
    have hc : Spec.map (CommRingCat.ofHom (algebraMap A P)) = c ≫ l :=
      (projectiveLine.chart_hom A 0).symm
    let m := pullback.map _ _ t l j c (𝟙 _) ((Category.comp_id _).trans hjt.symm)
      ((Category.comp_id _).trans hc)
    have : IsOpenImmersion m :=
      MorphismProperty.pullbackMap (P := @IsOpenImmersion) hj inferInstance hjt.symm hc
    refine ⟨_, pullback.fst t l ≫ t, Spec.map e.toRingEquiv.toCommRingCatIso.inv ≫
      h1.isoPullback.hom ≫ m, hprod t l hC hline, inferInstance, inferInstance, ?_⟩
    rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, Category.assoc, hjt,
      h1.isoPullback_hom_fst_assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
    exact (congrArg e.symm (IsScalarTower.algebraMap_apply A B Q a).symm).trans (e.symm.commutes a)

end Lines

variable {k : Type u} [Field k]

/-- **An étale map to a product of projective lines** near a point of a smooth scheme. -/
theorem exists_etale_lineProduct (C : ∀ ⦃Q : Scheme.{u}⦄, (Q ⟶ Spec (.of k)) → Prop)
    (hpoint : C (𝟙 (Spec (.of k)))) (hline : C (projectiveLine k).hom)
    (hprod : ∀ ⦃Q R : Scheme.{u}⦄ (q : Q ⟶ Spec (.of k)) (r : R ⟶ Spec (.of k)),
      C q → C r → C (pullback.fst q r ≫ q))
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [Smooth f] (x : X) :
    ∃ (T : Scheme.{u}) (t : T ⟶ Spec (.of k)) (V : X.Opens) (u : V.toScheme ⟶ T),
      C t ∧ IsProper t ∧ IsAffineOpen V ∧ x ∈ V ∧ Etale u ∧ u ≫ t = V.ι ≫ f := by
  obtain ⟨U, hU, V, hV, hxV, e, h1⟩ := Smooth.exists_isStandardSmooth f x
  obtain rfl : U = ⊤ := eq_top_iff.2 fun y _ =>
    (Subsingleton.elim (α := PrimeSpectrum k) _ y) ▸ e hxV
  have h2 : ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ V e).hom.IsStandardSmooth :=
    (RingHom.isStandardSmooth_respectsIso.cancel_left_isIso _ _).2 h1
  obtain ⟨n, g, hgC, hg⟩ := h2.exists_etale_mvPolynomial
  let G : CommRingCat.of (MvPolynomial (Fin n) k) ⟶ Γ(X, V) := CommRingCat.ofHom g
  obtain ⟨T, t, j, hC, ht, hj, hjt⟩ := exists_isOpenImmersion_lineProduct C hpoint hline hprod n
  have : Etale (Spec.map G) := (HasRingHomProperty.Spec_iff (P := @Etale)).2 hg
  refine ⟨T, t, V, hV.isoSpec.hom ≫ Spec.map G ≫ j, hC, ht, hV, hxV, inferInstance, ?_⟩
  have h3 := IsAffineOpen.SpecMap_appLE_fromSpec f hU hV e
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at h3
  have h4 : CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k)) ≫ G =
      (Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ V e := CommRingCat.hom_ext hgC
  rw [Category.assoc, Category.assoc, hjt, ← Spec.map_comp, h4, h3,
    IsAffineOpen.isoSpec_hom_fromSpec_assoc]

end AlgebraicGeometry

open AlgebraicGeometry

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- **Chow covers that are étale over a product of lines** on an open set. -/
theorem exists_chow_etale (C : ∀ ⦃Q : Scheme.{u}⦄, (Q ⟶ Spec (.of k)) → Prop)
    (hpoint : C (𝟙 (Spec (.of k)))) (hline : C (projectiveLine k).hom)
    (hprod : ∀ ⦃Q R : Scheme.{u}⦄ (q : Q ⟶ Spec (.of k)) (r : R ⟶ Spec (.of k)),
      C q → C r → C (pullback.fst q r ≫ q))
    {Γ : Over (Spec (.of k))} [IsProper Γ.hom] [IsIntegral Γ.left] (U₀ : Γ.left.Opens)
    [Nonempty U₀] :
    ∃ (T T' : Scheme.{u}) (p : T ⟶ Spec (.of k)) (p' : T' ⟶ Spec (.of k)) (S : Over (Spec (.of k)))
      (g : S ⟶ Γ) (i : S ⟶ Over.mk (pullback.fst p p' ≫ p)) (U : Γ.left.Opens),
      C p ∧ C p' ∧ IsProper g.left ∧ IsClosedImmersion i.left ∧ U ≤ U₀ ∧ Nonempty U ∧
        IsIso (g.left ∣_ U) ∧ Etale ((g.left ⁻¹ᵁ U).ι ≫ i.left ≫ pullback.fst p p') := by
  let W := Γ.hom.smoothLocus ⊓ U₀
  have hη : genericPoint Γ.left ∈ W := ⟨Γ.hom.genericPoint_mem_smoothLocus_of_perfectField,
    ((genericPoint_spec Γ.left).mem_open_set_iff U₀.2).2
      (by simpa using Set.nonempty_coe_sort.1 ‹_›)⟩
  have : Smooth (W.ι ≫ Γ.hom) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq, eq_top_iff]
    exact fun x _ => x.2.1
  obtain ⟨T, t, V, u, hC, ht, hV, hxV, hu, hut⟩ :=
    exists_etale_lineProduct C hpoint hline hprod (W.ι ≫ Γ.hom) ⟨_, hη⟩
  have : IsAffine V := hV
  have : Nonempty V := ⟨_, hxV⟩
  let v : V.toScheme ⟶ Γ.left := V.ι ≫ W.ι
  have : AlgebraicGeometry.IsIntegral V := isIntegral_of_isOpenImmersion v
  -- the closure of the graph
  let γ : V.toScheme ⟶ pullback Γ.hom t := pullback.lift v u (by rw [hut, Category.assoc])
  have hγ₁ : γ ≫ pullback.fst _ _ = v := pullback.lift_fst _ _ _
  have hγ₂ : γ ≫ pullback.snd _ _ = u := pullback.lift_snd _ _ _
  have : IsImmersion (γ ≫ pullback.fst _ _) := hγ₁ ▸ inferInstance
  have : IsImmersion γ := .of_comp γ (pullback.fst _ _)
  have : QuasiCompact (γ ≫ pullback.fst _ _ ≫ Γ.hom) := by
    rw [← Category.assoc, hγ₁]
    infer_instance
  have : QuasiCompact γ := .of_comp γ (pullback.fst _ _ ≫ Γ.hom)
  have := γ.isIntegral_image
  obtain ⟨T', t', S, π, h, U, hC', ht', hS, hπ, -, hU, hiso, -, hh, hhπ⟩ :=
    exists_chow_lineProduct t (pullback.snd Γ.hom t) C hline hprod γ.imageι
  let i := h ≫ pullback.map (pullback.snd Γ.hom t ≫ t) t' t t' (pullback.snd Γ.hom t) (𝟙 T') (𝟙 _)
    (by simp) (by simp)
  let g : S ⟶ Γ.left := π ≫ γ.imageι ≫ pullback.fst _ _
  have hi : i ≫ pullback.fst t t' = π ≫ γ.imageι ≫ pullback.snd _ _ := by
    rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hhπ, Category.assoc]
  have hg : IsProper g := inferInstance
  -- the section
  let s : (γ.toImage ⁻¹ᵁ U).toScheme ⟶ S := (γ.toImage ∣_ U) ≫ inv (π ∣_ U) ≫ (π ⁻¹ᵁ U).ι
  have hs : s ≫ π = (γ.toImage ⁻¹ᵁ U).ι ≫ γ.toImage := by
    rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc,
      morphismRestrict_ι]
  have hsg : s ≫ g = (γ.toImage ⁻¹ᵁ U).ι ≫ v := by
    rw [reassoc_of% hs, Scheme.Hom.toImage_imageι_assoc, hγ₁]
  have : Nonempty (γ.toImage ⁻¹ᵁ U).toScheme :=
    have ⟨x, hx⟩ := γ.toImage.denseRange.exists_mem_open U.2 (Set.nonempty_coe_sort.1 hU)
    ⟨x, hx⟩
  obtain ⟨h1, h2⟩ := isIso_morphismRestrict_of_comp_eq g s _ hsg
  refine ⟨T, T', t, t', Over.mk (g ≫ Γ.hom), Over.homMk g, Over.homMk i ?_, _, hC, hC', hg, hh,
    ?_, .map (Scheme.Hom.isoOpensRange _).hom inferInstance, h1, ?_⟩
  · change i ≫ pullback.fst t t' ≫ t = g ≫ Γ.hom
    rw [reassoc_of% hi, ← pullback.condition, Category.assoc, Category.assoc]
  · rintro _ ⟨x, rfl⟩
    exact (V.ι ((γ.toImage ⁻¹ᵁ U).ι x)).2.2
  · change Etale ((g ⁻¹ᵁ _).ι ≫ i ≫ pullback.fst t t')
    rw [h2, hi, Category.assoc, Category.assoc, reassoc_of% hs, Scheme.Hom.toImage_imageι_assoc,
      hγ₂]
    infer_instance

end SatakeTheory.Transforms

end
