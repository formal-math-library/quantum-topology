import Canon.Lemmas.ClassicalLanglands.LocalFrame.AffineSubscheme
import Canon.Lemmas.LanglandsSatake.Convolution.ImageDimension
import Canon.Lemmas.LanglandsSatake.CriticalDegree
import Canon.Lemmas.SatakeTheory.PinningPart2.IntegrateSection
import Canon.Lemmas.SatakeTheory.PinningPart2.IntegrateSemipurity

/-!
# Cells as varieties, and their sections as data for integration

A cell is an affine space closed in any open in which it is closed. Hence a family of sections of
a map smooth of relative dimension `d` over a cell of codimension `m` gives, in degree `q ≤ 2 m`,
the data of a step of integration over cells: the boundary of the closure of a section is a proper
closed subset of an irreducible set of the dimension of the cell, so it has no classes in degree
`q + 2 d + 1`.

## Main results

* `SatakeTheory.IsCellChart.exists_closedImmersion`: a cell as a smooth variety.
* `SatakeTheory.subsingleton_ext_closure_inter`: the boundary of a section.
* `SatakeTheory.IsCellChart.exists_section_data`: the data of a step.
* `SatakeTheory.exists_section_openInclusion`: sections over an open that contains their values.
* `SatakeTheory.exists_section_data_iwahoriStratum`: the data over a stratum of the paving, for the
  projection of an open of the pairs.
-/

noncomputable section

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Topology DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement Semipurity
  LanglandsSatake

universe u

namespace SatakeTheory

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k]

/-- **A cell is an affine space, closed in every open in which it is closed.** -/
theorem IsCellChart.exists_closedImmersion {X : SmoothVariety k} {Y : Set X.obj.left} {m n : ℕ}
    (h : IsCellChart X.obj Y m) (hn : Y ⊆ dimensionLocus X.obj n) (Ω : X.obj.left.Opens)
    (hYΩ : Y ⊆ Ω) (hcl : IsClosed (Ω.ι ⁻¹' Y)) :
    m ≤ n ∧ ∃ (V : SmoothVariety k) (i : V ⟶ restrictOpen X Ω),
      IsClosedImmersion (toSchemeHom i) ∧
      Set.range (toSchemeHom (i ≫ openInclusion X Ω)) = Y ∧
      IrreducibleSpace V.obj.left ∧
      ∀ (T : SmoothVariety k) (f : V ⟶ T),
        topologicalKrullDim (closure (Set.range (toSchemeHom f))) ≤ (n - m : ℕ) := by
  classical
  obtain ⟨U, hU, n', c, hpoly, e, rfl⟩ := h
  let σ := {i : Fin n' // i ∉ Set.range e}
  let B := MvPolynomial σ k
  let val : Fin n' → B := fun i => if h : i ∈ Set.range e then 0 else MvPolynomial.X ⟨i, h⟩
  let A := AlgEquiv.ofBijective _ hpoly
  let φ : Γ(X.obj.left, U) →ₐ[k] B := (MvPolynomial.aeval val).comp A.symm.toAlgHom
  let ψ : B →ₐ[k] Γ(X.obj.left, U) := MvPolynomial.aeval fun i => c.coord i.1
  have hφc : ∀ i, φ (c.coord i) = val i := fun i => by
    have : A.symm (c.coord i) = MvPolynomial.X i :=
      A.symm_apply_eq.2 (MvPolynomial.aeval_X c.coord i).symm
    simp [φ, this]
  have hφψ : φ.comp ψ = AlgHom.id k B := MvPolynomial.algHom_ext fun i => by
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, hφc, AlgHom.id_apply]
    exact dif_neg i.2
  have hsurj : Function.Surjective φ := fun b => ⟨ψ b, DFunLike.congr_fun hφψ b⟩
  let J : Ideal Γ(X.obj.left, U) := Ideal.span (Set.range fun j => c.coord (e j))
  have hJ : RingHom.ker φ.toRingHom = J := by
    refine le_antisymm (fun p hp => ?_) (Ideal.span_le.2 ?_)
    · have hA : ((Ideal.Quotient.mkₐ k J).comp (ψ.comp φ)).comp A.toAlgHom =
          (Ideal.Quotient.mkₐ k J).comp A.toAlgHom := MvPolynomial.algHom_ext fun i => by
        have hAi : A (MvPolynomial.X i) = c.coord i := MvPolynomial.aeval_X c.coord i
        change Ideal.Quotient.mkₐ k J (ψ (φ (A (MvPolynomial.X i)))) =
          Ideal.Quotient.mkₐ k J (A (MvPolynomial.X i))
        rw [hAi, hφc]
        by_cases hi : i ∈ Set.range e
        · obtain ⟨j, rfl⟩ := hi
          rw [show val (e j) = 0 from dif_pos ⟨j, rfl⟩, map_zero, map_zero]
          exact ((Ideal.Quotient.eq_zero_iff_mem (I := J)).2
            (Ideal.subset_span (Set.mem_range_self j))).symm
        · rw [show val i = MvPolynomial.X ⟨i, hi⟩ from dif_neg hi, MvPolynomial.aeval_X]
      obtain ⟨p, rfl⟩ := A.surjective p
      have hp : φ (A p) = 0 := hp
      refine Ideal.Quotient.eq_zero_iff_mem.1 ((DFunLike.congr_fun hA p).symm.trans ?_)
      simp [hp]
    · rintro _ ⟨j, rfl⟩
      exact (hφc (e j)).trans (dif_pos ⟨j, rfl⟩)
  let g : Spec (CommRingCat.of B) ⟶ X.obj.left :=
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ hU.fromSpec
  have hg : Set.range g =
      (U : Set X.obj.left) \ ⋃ j, ↑(X.obj.left.basicOpen (c.coord (e j))) := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_iUnion, not_exists, SetLike.mem_coe]
    constructor
    · rintro ⟨b, rfl⟩
      let z : Spec Γ(X.obj.left, U) := PrimeSpectrum.comap φ.toRingHom b
      refine ⟨hU.range_fromSpec.le ⟨z, rfl⟩, fun j hj => ?_⟩
      have hj' : z ∈ hU.fromSpec ⁻¹ᵁ X.obj.left.basicOpen (c.coord (e j)) := hj
      rw [hU.fromSpec_preimage_basicOpen] at hj'
      have h0 : φ (c.coord (e j)) = 0 := (hφc (e j)).trans (dif_pos ⟨j, rfl⟩)
      exact hj' (show φ (c.coord (e j)) ∈ b.asIdeal from h0 ▸ zero_mem _)
    · rintro ⟨hxU, hx⟩
      obtain ⟨z, rfl⟩ := hU.range_fromSpec.ge hxU
      obtain ⟨b, hb⟩ : z ∈ Set.range (PrimeSpectrum.comap φ.toRingHom) := by
        rw [range_comap_of_surjective _ _ hsurj]
        refine fun p hp => (?_ : J ≤ z.asIdeal) (hJ.le hp)
        refine Ideal.span_le.2 ?_
        rintro _ ⟨j, rfl⟩
        by_contra hne
        refine hx j (show z ∈ hU.fromSpec ⁻¹ᵁ X.obj.left.basicOpen (c.coord (e j)) from ?_)
        rw [hU.fromSpec_preimage_basicOpen]
        exact hne
      exact ⟨b, congrArg hU.fromSpec hb⟩
  obtain ⟨η⟩ : Nonempty (Spec (CommRingCat.of B)) := inferInstanceAs (Nonempty (PrimeSpectrum B))
  have hη : g η ∈ (U : Set X.obj.left) \ ⋃ j, ↑(X.obj.left.basicOpen (c.coord (e j))) :=
    hg.le ⟨η, rfl⟩
  have hnn : n' = n := coordinateSystem_card_eq hU c hη.1 (hn hη)
  subst hnn
  have hσ : Nat.card σ = n' - m := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin]
    exact congrArg (n' - ·) ((Fintype.card_congr (Equiv.ofInjective e e.injective)).symm.trans
      (Fintype.card_fin m))
  have hover : g ≫ X.obj.hom = Spec.map (CommRingCat.ofHom (algebraMap k B)) := by
    rw [Category.assoc, fromSpec_comp_hom X.obj hU, ← Spec.map_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) φ.comp_algebraMap
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom φ.toRingHom)) :=
    IsClosedImmersion.spec_of_surjective _ hsurj
  have : IsPreimmersion g := inferInstanceAs (IsPreimmersion (_ ≫ hU.fromSpec))
  have hsub : Set.range g ⊆ Set.range Ω.ι := (hg.le.trans hYΩ).trans Ω.range_ι.ge
  let gΩ : Spec (CommRingCat.of B) ⟶ Ω.toScheme := IsOpenImmersion.lift Ω.ι g hsub
  have hgΩ : gΩ ≫ Ω.ι = g := IsOpenImmersion.lift_fac Ω.ι g hsub
  have : Algebra.Smooth k B := {}
  let V : SmoothVariety k := ⟨Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k B))),
    (HasRingHomProperty.Spec_iff (P := @Smooth)).2 ((RingHom.smooth_algebraMap (R := k) (S := B)).2 inferInstance),
    inferInstanceAs (IsSeparated (Spec.map _)), inferInstanceAs (QuasiCompact (Spec.map _))⟩
  let i : V ⟶ restrictOpen X Ω := ObjectProperty.homMk (Over.homMk gΩ
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hgΩ).trans hover)))
  have hi : toSchemeHom (i ≫ openInclusion X Ω) = g := hgΩ
  refine ⟨by simpa using Fintype.card_le_of_embedding e, V, i, ?_, ?_, ?_, fun T f => ?_⟩
  · have : IsPreimmersion (gΩ ≫ Ω.ι) := hgΩ ▸ inferInstance
    have : IsPreimmersion gΩ := IsPreimmersion.of_comp gΩ Ω.ι
    refine IsClosedImmersion.of_isPreimmersion gΩ ?_
    have e' : Set.range gΩ = Ω.ι ⁻¹' Set.range g := by
      rw [← hgΩ]
      exact ((Ω.ι.isOpenEmbedding.injective.preimage_image _).symm.trans
        (congrArg _ (Set.range_comp (Ω.ι : Ω.toScheme → X.obj.left) gΩ).symm))
    rw [e', hg]
    exact hcl
  · exact (congrArg (fun q : V.obj.left ⟶ X.obj.left => Set.range q) hi).trans hg
  · exact inferInstanceAs (IrreducibleSpace (PrimeSpectrum B))
  · have := T.property.1
    refine (topologicalKrullDim_closure_range_le (Y := T.obj) f.hom).trans_eq ?_
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add, hσ]

/-- Smooth maps of relative dimension `d` add `d` to the dimensions of the parts. -/
theorem preimage_dimensionLocus_le_of_smooth {A B : SmoothVariety k} (f : A ⟶ B) (d n : ℕ)
    [SmoothOfRelativeDimension d f.hom.left] :
    toSchemeHom f ⁻¹ᵁ dimensionLocus B.obj n ≤ dimensionLocus A.obj (d + n) := fun x hx => by
  obtain ⟨U, hU, hxU⟩ := Opens.mem_sSup.1 hx
  refine Opens.mem_sSup.2 ⟨toSchemeHom f ⁻¹ᵁ U, ?_, hxU⟩
  let U' : B.obj.left.Opens := U
  change SmoothOfRelativeDimension (d + n) ((toSchemeHom f ⁻¹ᵁ U').ι ≫ A.obj.hom)
  have : SmoothOfRelativeDimension n (U'.ι ≫ B.obj.hom) := hU
  have : SmoothOfRelativeDimension d (toSchemeHom f ∣_ U') :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := d)).of_isPullback
      (isPullback_morphismRestrict (toSchemeHom f) U').flip ‹_›
  rw [← Over.w f.hom, ← Category.assoc, ← morphismRestrict_ι, Category.assoc]
  exact smoothOfRelativeDimension_comp d n (toSchemeHom f ∣_ U') (U'.ι ≫ B.obj.hom)

variable [CharZero k]

/-- **The boundary of the closure of a section of a cell has no classes in the degree of
integration.** -/
theorem subsingleton_ext_closure_inter {A : SmoothVariety k}
    [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf A.obj))] {V : SmoothVariety k}
    [IrreducibleSpace V.obj.left] (s : V ⟶ A) {E : ℕ}
    (hdim : topologicalKrullDim (closure (Set.range (toSchemeHom s))) ≤ (E : ℕ))
    {Z : Set A.obj.left} (hZ : IsClosed Z) (hdisj : ∀ v, toSchemeHom s v ∉ Z) {n : ℕ}
    (hn : Set.range (toSchemeHom s) ⊆ dimensionLocus A.obj n) {q : ℕ}
    (hq : q + 2 * E ≤ 2 * n + 1) :
    Subsingleton (Ext.{u} ((extendByZero (isClosed_closure.inter hZ).isLocallyClosed
      (Z := closure (Set.range (toSchemeHom s)) ∩ Z)).obj (structureModule A.obj))
      (structureModule A.obj) q) := by
  have := A.property.1
  have := A.property.2.2
  have : CompactSpace A.obj.left := compactSpace_of_quasiCompact A.obj
  have := LocallyOfFiniteType.isLocallyNoetherian A.obj.hom
  have : IsNoetherian A.obj.left := {}
  have hnA : closure (Set.range (toSchemeHom s)) ⊆ dimensionLocus A.obj n :=
    closure_minimal hn (Semipurity.isClosed_dimensionLocus n)
  rcases (closure (Set.range (toSchemeHom s)) ∩ Z).eq_empty_or_nonempty with h | h
  · exact (h ▸ vanishBelow_empty (b := q + 1)
      (M := structureModule A.obj) (N := structureModule A.obj)) _ q (Nat.lt_succ_self q)
  let η : V.obj.left := genericPoint V.obj.left
  have hsub : closure (Set.range (toSchemeHom s)) ⊆ closure {toSchemeHom s η} := by
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨v, rfl⟩
    exact ((genericPoint_specializes v).map (toSchemeHom s).continuous).mem_closure
  obtain ⟨E', hlt, hE'⟩ := exists_topologicalKrullDim_lt (d := E)
    (subset_closure (Set.mem_range_self η)) hsub hdim hZ.isOpen_compl (hdisj η)
    (Set.inter_subset_left (t := Z))
    (Set.disjoint_left.2 fun x hx hx' => hx' hx.2) h
  exact subsingleton_ext_of_topologicalKrullDim_le _
    (Set.inter_subset_left.trans hnA) hE' (by omega)

/-- **The data of a step of integration over a cell with sections.** -/
theorem IsCellChart.exists_section_data {A B : SmoothVariety k} (f : A ⟶ B) (d : ℕ)
    [SmoothOfRelativeDimension d f.hom.left]
    [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf A.obj))]
    {Z₁ Z₀ : Closeds B.obj.left} {m n q : ℕ}
    (hC : IsCellChart B.obj ((Z₁ : Set B.obj.left) \ Z₀) m)
    (hn : (Z₁ : Set B.obj.left) \ Z₀ ⊆ dimensionLocus B.obj n) (hq : q ≤ 2 * m)
    {UA : A.obj.left.Opens}
    (hsec : ∀ (V : SmoothVariety k) (i : V ⟶ restrictOpen B Z₀.compl),
      IsClosedImmersion (toSchemeHom i) →
      Set.range (toSchemeHom (i ≫ openInclusion B _)) ⊆ (Z₁ : Set B.obj.left) \ Z₀ →
      ∃ s : V ⟶ restrictOpen A (toSchemeHom f ⁻¹ᵁ Z₀.compl),
        IsClosedImmersion (toSchemeHom s) ∧ s ≫ restrictHom f Z₀.compl _ le_rfl = i ∧
        Set.range (toSchemeHom (s ≫ openInclusion A _)) ⊆ (UA : Set A.obj.left)ᶜ) :
    ∃ (S : Closeds A.obj.left) (_ : UA ≤ S.compl)
      (_ : toSchemeHom f ⁻¹ᵁ Z₁.compl ≤ S.compl) (C : SmoothVariety k)
      (s : C ⟶ restrictOpen A (toSchemeHom f ⁻¹ᵁ Z₀.compl))
      (_ : IsClosedImmersion (toSchemeHom s)) (i : C ⟶ restrictOpen B Z₀.compl)
      (_ : IsClosedImmersion (toSchemeHom i)),
      s ≫ restrictHom f Z₀.compl _ le_rfl = i ∧
      (∀ p, p ∈ toSchemeHom (openInclusion A (toSchemeHom f ⁻¹ᵁ Z₀.compl)) ⁻¹ᵁ S.compl ↔
        p ∉ Set.range (toSchemeHom s)) ∧
      (∀ p, p ∈ toSchemeHom (openInclusion B Z₀.compl) ⁻¹ᵁ Z₁.compl ↔
        p ∉ Set.range (toSchemeHom i)) ∧
      Subsingleton (Ext.{u} ((extendByZero
        (S.isClosed.inter (Z₀.isClosed.preimage (toSchemeHom f).continuous)).isLocallyClosed).obj
          (structureModule A.obj)) (structureModule A.obj) (q + 2 * d + 1)) := by
  let Ω : B.obj.left.Opens := Z₀.compl
  have hcl : IsClosed (Ω.ι ⁻¹' ((Z₁ : Set B.obj.left) \ Z₀)) := by
    convert Z₁.isClosed.preimage Ω.ι.continuous using 1
    exact Set.ext fun p => ⟨fun h => h.1, fun h => ⟨h, p.2⟩⟩
  obtain ⟨hmn, V, i, hi, hrange, hV, hdim⟩ :=
    hC.exists_closedImmersion hn Ω (fun _ h => h.2) hcl
  obtain ⟨s, hs, hsi, hsUA⟩ := hsec V i hi hrange.le
  let W : A.obj.left.Opens := toSchemeHom f ⁻¹ᵁ Z₀.compl
  let σ : V ⟶ A := s ≫ openInclusion A W
  have hσ : ∀ v, toSchemeHom f (toSchemeHom σ v) ∈ (Z₁ : Set B.obj.left) \ Z₀ := fun v => by
    refine hrange.le ⟨v, ?_⟩
    rw [← hsi, Category.assoc, restrictHom_comp]
    rfl
  let S : Closeds A.obj.left := ⟨closure (Set.range (toSchemeHom σ)), isClosed_closure⟩
  have hUA : closure (Set.range (toSchemeHom σ)) ⊆ (UA : Set A.obj.left)ᶜ :=
    closure_minimal hsUA UA.isOpen.isClosed_compl
  have hZ₁ : closure (Set.range (toSchemeHom σ)) ⊆ toSchemeHom f ⁻¹' (Z₁ : Set B.obj.left) :=
    closure_minimal (by rintro _ ⟨v, rfl⟩; exact (hσ v).1)
      (Z₁.isClosed.preimage (toSchemeHom f).continuous)
  refine ⟨S, fun p hp hpS => hUA hpS hp, fun p hp hpS => hp (hZ₁ hpS), V, s, hs, i, hi, hsi,
    mem_iff_notMem_range_section s, fun p => not_congr ⟨fun h => ?_, ?_⟩, ?_⟩
  · obtain ⟨v, hv⟩ := hrange.ge ⟨h, p.2⟩
    exact ⟨v, Ω.ι.isOpenEmbedding.injective hv⟩
  · rintro ⟨v, rfl⟩
    exact (hrange.le ⟨v, rfl⟩).1
  · exact subsingleton_ext_closure_inter σ (hdim A σ)
      (Z₀.isClosed.preimage (toSchemeHom f).continuous) (fun v h => (hσ v).2 h)
      (n := d + n)
      (by rintro _ ⟨v, rfl⟩; exact preimage_dimensionLocus_le_of_smooth f d n (hn (hσ v)))
      (by omega)

omit [CharZero k] in
/-- Sections with values in a closed subset are sections over an open containing it. -/
theorem exists_section_openInclusion {A B : SmoothVariety k} (f : A ⟶ B) (W : A.obj.left.Opens)
    (Ω : B.obj.left.Opens) {T : Set A.obj.left} (hT : T ⊆ W) {V : SmoothVariety k}
    {i : V ⟶ restrictOpen B Ω} [IsClosedImmersion (toSchemeHom i)]
    (s : V ⟶ restrictOpen A (toSchemeHom f ⁻¹ᵁ Ω))
    (hsi : s ≫ restrictHom f Ω _ le_rfl = i)
    (hs : Set.range (toSchemeHom (s ≫ openInclusion A _)) ⊆ T) :
    ∃ s' : V ⟶ restrictOpen (restrictOpen A W) (toSchemeHom (openInclusion A W ≫ f) ⁻¹ᵁ Ω),
      IsClosedImmersion (toSchemeHom s') ∧
      s' ≫ restrictHom (openInclusion A W ≫ f) Ω _ le_rfl = i ∧
      Set.range (toSchemeHom (s' ≫ openInclusion (restrictOpen A W) _)) ⊆
        toSchemeHom (openInclusion A W) ⁻¹' T := by
  let σ : V ⟶ A := s ≫ openInclusion A _
  let σW : V.obj.left ⟶ W.toScheme :=
    IsOpenImmersion.lift W.ι (toSchemeHom σ) ((hs.trans hT).trans W.range_ι.ge)
  have hσW : σW ≫ W.ι = toSchemeHom σ :=
    IsOpenImmersion.lift_fac W.ι (toSchemeHom σ) ((hs.trans hT).trans W.range_ι.ge)
  let t : V ⟶ restrictOpen A W := ObjectProperty.homMk (Over.homMk σW
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hσW).trans (Over.w σ.hom))))
  have ht : t ≫ openInclusion A W = σ := ObjectProperty.hom_ext _ (Over.OverMorphism.ext hσW)
  have hσf : σ ≫ f = i ≫ openInclusion B Ω := by
    rw [← hsi, Category.assoc, Category.assoc, restrictHom_comp]
  let g := openInclusion A W ≫ f
  let W' : (restrictOpen A W).obj.left.Opens := toSchemeHom g ⁻¹ᵁ Ω
  have htW : Set.range (toSchemeHom t) ⊆ Set.range W'.ι := by
    rintro _ ⟨v, rfl⟩
    rw [W'.range_ι]
    change toSchemeHom (t ≫ openInclusion A W ≫ f) v ∈ Ω
    rw [← Category.assoc, ht, hσf]
    exact (toSchemeHom i v).2
  let tW : V.obj.left ⟶ W'.toScheme := IsOpenImmersion.lift W'.ι (toSchemeHom t) htW
  have htW' : tW ≫ W'.ι = toSchemeHom t := IsOpenImmersion.lift_fac W'.ι (toSchemeHom t) htW
  let s' : V ⟶ restrictOpen (restrictOpen A W) W' := ObjectProperty.homMk (Over.homMk tW
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) htW').trans (Over.w t.hom))))
  have hs' : s' ≫ openInclusion _ W' = t :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext htW')
  have hsi' : s' ≫ restrictHom g Ω W' le_rfl = i := by
    refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ((cancel_mono Ω.ι).1 ?_))
    refine congrArg toSchemeHom (?_ : (s' ≫ restrictHom g Ω W' le_rfl) ≫ openInclusion B Ω =
      i ≫ openInclusion B Ω)
    rw [Category.assoc, restrictHom_comp, ← Category.assoc, hs', ← Category.assoc, ht, hσf]
  refine ⟨s', ?_, hsi', ?_⟩
  · let r := toSchemeHom (restrictHom g Ω W' le_rfl)
    have : IsClosedImmersion (toSchemeHom s' ≫ r) := by
      rw [show toSchemeHom s' ≫ r = toSchemeHom i from congrArg toSchemeHom hsi']
      infer_instance
    have : IsSeparated (r ≫ (restrictOpen B Ω).obj.hom) := by
      rw [Over.w (restrictHom g Ω W' le_rfl).hom]
      exact (restrictOpen (restrictOpen A W) W').property.2.1
    have : IsSeparated r := IsSeparated.of_comp r (restrictOpen B Ω).obj.hom
    exact IsClosedImmersion.of_comp (toSchemeHom s') r
  · rw [hs']
    rintro _ ⟨v, rfl⟩
    change toSchemeHom (t ≫ openInclusion A W) v ∈ T
    rw [ht]
    exact hs ⟨v, rfl⟩

section Iwahori

attribute [local instance] zariskiTopologyPoints

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (P : HopfAlgebra.BorelTorus k H X)
  (ρ : MatrixRealisation k H) {M N : ℕ} {ι : Type u} [Finite ι]
  {D : HopfAlgebra.CellDatum k H ι X (X →+ ℤ)} {b : D.P.Base} [D.P.IsReduced]
  (hev : ∀ x l, D.P.toLinearMap x l = l x) (htor : D.torus = P.torus)

open MatrixRealisation in
include hev htor in
/-- **The data of a step over a stratum of the paving**, for the second projection of an open `W`
of the pairs containing the closure of the pairs `(g, g h)` over the orbits of `a` and `l - a`. -/
theorem exists_section_data_iwahoriStratum {l a : X →+ ℤ} (hbl : ρ.IsBounded N (P.loopPoint l))
    (hba : ρ.IsBounded M (P.loopPoint a)) (W : (ambientPair ρ M N).obj.left.Opens)
    (hW : closure (pairPoints ρ P M N a (l - a)) ⊆ W) (d : ℕ)
    [SmoothOfRelativeDimension d (openInclusion _ W ≫ pairSnd ρ M N).hom.left]
    [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf
      (restrictOpen (ambientPair ρ M N) W).obj))]
    {Z₁ Z₀ : Closeds (ambientVariety ρ N).obj.left} {m n q : ℕ}
    (hC : IsCellChart (ambientVariety ρ N).obj
      ((Z₁ : Set (ambientVariety ρ N).obj.left) \ Z₀) m)
    (hcl : ((Z₁ : Set (ambientVariety ρ N).obj.left) \ Z₀) ∩
        closedPoints (ρ.latticeAmbient N k).left =
      ρ.levelPoints N (loopQuotientPoint k H (CommAlgCat.of k k) '' (D.iwahoriDatum b).cell l))
    (hn : (Z₁ : Set (ambientVariety ρ N).obj.left) \ Z₀ ⊆
      dimensionLocus (ambientVariety ρ N).obj n) (hq : q ≤ 2 * m)
    {UA : (restrictOpen (ambientPair ρ M N) W).obj.left.Opens}
    (hUA : toSchemeHom (openInclusion _ W) ⁻¹' closure (pairPoints ρ P M N a (l - a)) ⊆
      (UA : Set (restrictOpen (ambientPair ρ M N) W).obj.left)ᶜ) :
    ∃ (S : Closeds (restrictOpen (ambientPair ρ M N) W).obj.left) (_ : UA ≤ S.compl)
      (_ : toSchemeHom (openInclusion _ W ≫ pairSnd ρ M N) ⁻¹ᵁ Z₁.compl ≤ S.compl)
      (C : SmoothVariety k)
      (s : C ⟶ restrictOpen (restrictOpen (ambientPair ρ M N) W)
        (toSchemeHom (openInclusion _ W ≫ pairSnd ρ M N) ⁻¹ᵁ Z₀.compl))
      (_ : IsClosedImmersion (toSchemeHom s)) (i : C ⟶ restrictOpen (ambientVariety ρ N) Z₀.compl)
      (_ : IsClosedImmersion (toSchemeHom i)),
      s ≫ restrictHom (openInclusion _ W ≫ pairSnd ρ M N) Z₀.compl _ le_rfl = i ∧
      (∀ p, p ∈ toSchemeHom (openInclusion _
          (toSchemeHom (openInclusion _ W ≫ pairSnd ρ M N) ⁻¹ᵁ Z₀.compl)) ⁻¹ᵁ S.compl ↔
        p ∉ Set.range (toSchemeHom s)) ∧
      (∀ p, p ∈ toSchemeHom (openInclusion (ambientVariety ρ N) Z₀.compl) ⁻¹ᵁ Z₁.compl ↔
        p ∉ Set.range (toSchemeHom i)) ∧
      Subsingleton (Ext.{u} ((extendByZero
        (S.isClosed.inter (Z₀.isClosed.preimage
          (toSchemeHom (openInclusion _ W ≫ pairSnd ρ M N)).continuous)).isLocallyClosed).obj
          (structureModule (restrictOpen (ambientPair ρ M N) W).obj))
        (structureModule (restrictOpen (ambientPair ρ M N) W).obj) (q + 2 * d + 1)) :=
  hC.exists_section_data _ d hn hq fun V i hi hr =>
    have ⟨s, _, hsi, hs⟩ := exists_section_iwahoriStratum P ρ hev htor hbl hba
      (Z₁.isClosed.isLocallyClosed.inter Z₀.isClosed.isOpen_compl.isLocallyClosed) hcl _ V i hi hr
    have ⟨s', hs', hsi', h'⟩ := exists_section_openInclusion (pairSnd ρ M N) W _ hW s hsi hs
    ⟨s', hs', hsi', h'.trans hUA⟩

end Iwahori

end SatakeTheory
