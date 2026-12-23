import Canon.Lemmas.CategoryTheory.Sites.LocallyFlat
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Simplicial.Sites
import Canon.Lemmas.StatementNotions.WebsterWilliamson.SmallSite.SchemeCharts

/-!
# The étale site of a scheme and the lisse-étale site

The étale morphisms to an étale scheme over a scheme `X` are the same in the étale site and in the
lisse-étale site of `X`. The functor between these sites is locally flat, continuous and
cocontinuous.

## Main results

* `WebsterWilliamson.SmallSite.isEtaleFibration_etaleToLisse`
* `WebsterWilliamson.SmallSite.exists_isOpenEmbedding`: the schemes with a morphism to an étale
  scheme over the base change cover the lisse-étale site.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry
open EtaleDuality.AffineEtale (ring ringMap specMap_ringMap mem_topology_iff)

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace WebsterWilliamson.SmallSite

open QuotientStack LisseEtale

variable {k : Type} [Field k] {X : Over (Spec (.of k))} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] {p : LisseEtale (schemeStack X) F} [LocallyOfFiniteType X.hom]

/-- A morphism to an affine étale scheme over the base change of `X` is a morphism in the
lisse-étale site. -/
theorem exists_hom_etaleToLisse {T : Scheme.{0}} [IsAffine T] (g : T ⟶ baseChange X F) [Etale g]
    {u : p.spectrum ⟶ T} (hu : u ≫ g = toBase p) :
    ∃ (c : (baseChange X F).AffineEtale) (e : Spec (ring c) ⟶ T)
      (x : p ⟶ (etaleToLisse X F).obj c), IsIso e ∧ e ≫ g = c.hom ∧ specHom x ≫ e = u := by
  let c : (baseChange X F).AffineEtale := .mk (T.isoSpec.inv ≫ g)
  let w : p.spectrum ⟶ Spec Γ(T, ⊤) := u ≫ T.isoSpec.hom
  have hw : w ≫ T.isoSpec.inv = u := by simp [w]
  have hw' : w ≫ T.isoSpec.inv ≫ g = toBase p := by rw [← Category.assoc, hw, hu]
  obtain ⟨x, hx⟩ := exists_specHom_eq (p := p) (q := (etaleToLisse X F).obj c) (v := w)
    ((congrArg (w ≫ ·) (toBase_obj c)).trans hw')
  exact ⟨c, T.isoSpec.inv, x, inferInstance, rfl, (congrArg (· ≫ T.isoSpec.inv) hx).trans hw⟩

/-- The objects of the lisse-étale site that are étale over the base change of `X` come from its
étale site. -/
theorem exists_iso_etaleToLisse (hp : Etale (toBase p)) :
    ∃ c, Nonempty ((etaleToLisse X F).obj c ≅ p) := by
  let c : (baseChange X F).AffineEtale := .mk (toBase p)
  obtain ⟨f, hf⟩ := exists_specHom_eq (p := (etaleToLisse X F).obj c) (q := p) (v := 𝟙 p.spectrum)
    ((Category.id_comp _).trans (toBase_obj c).symm)
  have h (a : p.ring) : LisseEtale.Hom.algHom f a = a :=
    congr(($(Spec.map_injective (hf.trans (Spec.map_id _).symm))).hom a)
  have : IsIso f := isIso_of_bijective ((funext h : _ = id) ▸ Function.bijective_id)
  exact ⟨c, ⟨asIso f⟩⟩

theorem isEtale_map {c d : (baseChange X F).AffineEtale} (f : c ⟶ d) :
    IsEtale ((etaleToLisse X F).map f) := by
  let c' : Spec (ring c) ⟶ baseChange X F := c.hom
  let d' : Spec (ring d) ⟶ baseChange X F := d.hom
  have h : Spec.map (ringMap f) ≫ d' = c' := specMap_ringMap f
  have : Etale d' := d.prop
  have : Etale (Spec.map (ringMap f) ≫ d') := h ▸ c.prop
  have h' : Etale (Spec.map (ringMap f)) := .of_comp _ d'
  exact (isEtale_iff _).2 (specHom_map f ▸ h')

variable (X F) in
/-- The étale morphisms to an étale scheme over the base change of `X` are the same on both sites.
-/
theorem isEtaleFibration_etaleToLisse :
    IsEtaleFibration (etaleToLisse X F) ⊤ (LisseEtale.etale (schemeStack X) F) where
  map_mem _ := isEtale_map _
  exists_lift {c r} b hb := by
    have h₁ : Etale (specHom b) := (isEtale_iff b).1 hb
    have h₂ : Etale (toBase ((etaleToLisse X F).obj c)) := toBase_obj c ▸ c.prop
    have h₃ : Etale (toBase r) := by
      rw [← specHom_comp_toBase b]
      infer_instance
    obtain ⟨d, ⟨e⟩⟩ := exists_iso_etaleToLisse h₃
    obtain ⟨f, hf⟩ := (etaleToLisse X F).map_surjective (e.hom ≫ b)
    exact ⟨d, f, e, trivial, hf⟩
  exists_map {c d e} h b _ g w := by
    obtain ⟨f, rfl⟩ := (etaleToLisse X F).map_surjective g
    exact ⟨f, (etaleToLisse X F).map_injective (((etaleToLisse X F).map_comp _ _).trans w), rfl⟩

/-- Every scheme over `X` is covered by open subschemes with a morphism to an étale scheme over the
base change of `X`. -/
theorem exists_isOpenEmbedding (P : PrimeSpectrum p.ring) :
    ∃ (q : LisseEtale (schemeStack X) F) (a : q ⟶ p) (c : (baseChange X F).AffineEtale),
      IsEtale a ∧ Topology.IsOpenEmbedding (PrimeSpectrum.comap a.algHom.toRingHom) ∧
        P ∈ Set.range (PrimeSpectrum.comap a.algHom.toRingHom) ∧
          Nonempty (q ⟶ (etaleToLisse X F).obj c) := by
  obtain ⟨A, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (X := baseChange X F) (x := toBase p P) (U := ⊤) trivial
  obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hf, hf'⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open (a := P)
      (u := toBase p ⁻¹' Set.range j) hj
        (j.isOpenEmbedding.isOpen_range.preimage (toBase p).continuous)
  let a := p.ofEtaleMap (Localization.Away f)
  have h₁ : Set.range (PrimeSpectrum.comap a.algHom.toRingHom) = PrimeSpectrum.basicOpen f :=
    PrimeSpectrum.localization_away_comap_range (Localization.Away f) f
  have h₂ : Set.range (specHom a ≫ toBase p) ⊆ Set.range j := by
    rintro _ ⟨Q, rfl⟩
    exact hf' (h₁.subset ⟨Q, rfl⟩)
  obtain ⟨c, -, x, -⟩ := exists_hom_etaleToLisse (p := p.ofEtale (Localization.Away f)) j
    (u := IsOpenImmersion.lift j (specHom a ≫ toBase p) h₂)
      ((IsOpenImmersion.lift_fac _ _ _).trans (specHom_comp_toBase a))
  exact ⟨_, a, c, p.isEtale_ofEtaleMap _,
    PrimeSpectrum.localization_away_isOpenEmbedding (Localization.Away f) f, h₁.superset hf, ⟨x⟩⟩

variable (X F) in
/-- Coverings in the étale site are coverings in the lisse-étale site. -/
theorem coverPreserving_etaleToLisse :
    CoverPreserving (Scheme.AffineEtale.topology (baseChange X F))
      (lisseEtaleTopology (schemeStack X) F) (etaleToLisse X F) where
  cover_preserve {c R} hR P := by
    obtain ⟨d, f, hf, Q, rfl⟩ := mem_topology_iff.1 hR P
    exact ⟨_, _, Sieve.image_mem_functorPushforward _ _ hf, isEtale_map f, Q,
      congr($(specHom_map f) Q)⟩

instance : (etaleToLisse X F).IsCocontinuous (Scheme.AffineEtale.topology (baseChange X F))
    (lisseEtaleTopology (schemeStack X) F) where
  cover_lift {c R} hR := mem_topology_iff.2 fun P ↦ by
    obtain ⟨q, b, hb, hb', Q, hQ⟩ := hR P
    obtain ⟨d, f, e, -, h⟩ := (isEtaleFibration_etaleToLisse X F).exists_lift b hb'
    have h' : specHom e.inv ≫ Spec.map (ringMap f) = specHom b :=
      (congrArg (specHom e.inv ≫ ·) (specHom_map f)).symm.trans
        ((specHom_comp _ _).symm.trans (congrArg specHom ((Iso.inv_comp_eq e).2 h)))
    refine ⟨d, f, ?_, specHom e.inv Q, congr($h' Q).trans hQ⟩
    change R ((etaleToLisse X F).map f)
    rw [h]
    exact R.downward_closed hb e.hom

theorem specHom_comp_hom {c : (baseChange X F).AffineEtale} (x : p ⟶ (etaleToLisse X F).obj c) :
    specHom x ≫ c.hom = toBase p :=
  (congrArg (specHom x ≫ ·) (toBase_obj c)).symm.trans (specHom_comp_toBase x)

section Separated

variable [IsSeparated X.hom]

omit [LocallyOfFiniteType X.hom] [Algebra.IsSeparable k F] in
theorem isAffineHom_of_isSeparated {A : CommRingCat.{0}} (g : Spec A ⟶ baseChange X F) :
    IsAffineHom g :=
  .of_comp g (pullback.snd X.hom (Spec.map (CommRingCat.ofHom (algebraMap k F))))

/-- If an object of the lisse-étale site has a morphism to an étale scheme over the base change of
`X`, the category of all these morphisms is cofiltered. -/
theorem isCofiltered_structuredArrow {c : (baseChange X F).AffineEtale}
    (x : p ⟶ (etaleToLisse X F).obj c) : IsCofiltered (StructuredArrow p (etaleToLisse X F)) where
  nonempty := ⟨.mk x⟩
  cone_objs A B := by
    let a : Spec (ring A.right) ⟶ baseChange X F := A.right.hom
    let b : Spec (ring B.right) ⟶ baseChange X F := B.right.hom
    have : Etale a := A.right.prop
    have : Etale b := B.right.prop
    have := isAffineHom_of_isSeparated a
    let u : p.spectrum ⟶ Spec (ring A.right) := specHom A.hom
    let v : p.spectrum ⟶ Spec (ring B.right) := specHom B.hom
    have hu : u ≫ a = toBase p := specHom_comp_hom A.hom
    have hv : v ≫ b = toBase p := specHom_comp_hom B.hom
    obtain ⟨c, e, x, -, h₁, h₂⟩ := exists_hom_etaleToLisse (pullback.fst a b ≫ a)
      (u := pullback.lift u v (hu.trans hv.symm)) (by rw [pullback.lift_fst_assoc, hu])
    obtain ⟨f, hf⟩ := exists_specMap_ringMap_eq (c := c) (d := A.right)
      (v := e ≫ pullback.fst a b) ((Category.assoc _ _ _).trans h₁)
    obtain ⟨g, hg⟩ := exists_specMap_ringMap_eq (c := c) (d := B.right)
      (v := e ≫ pullback.snd a b) ((Category.assoc _ _ _).trans
        ((congrArg (e ≫ ·) pullback.condition.symm).trans h₁))
    have h {U : (baseChange X F).AffineEtale} {f : c ⟶ U} {t : pullback a b ⟶ Spec (ring U)}
        (hf : Spec.map (ringMap f) = e ≫ t) :
        specHom (x ≫ (etaleToLisse X F).map f) = pullback.lift u v (hu.trans hv.symm) ≫ t := by
      refine (specHom_comp _ _).trans
        ((congrArg (specHom x ≫ ·) ((specHom_map f).trans hf)).trans ?_)
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ t) h₂)
    exact ⟨.mk x,
      StructuredArrow.homMk f (specHom_injective ((h hf).trans (pullback.lift_fst _ _ _))),
      StructuredArrow.homMk g (specHom_injective ((h hg).trans (pullback.lift_snd _ _ _))), trivial⟩
  cone_maps A B f g := by
    let a : Spec (ring A.right) ⟶ baseChange X F := A.right.hom
    let b : Spec (ring B.right) ⟶ baseChange X F := B.right.hom
    have : Etale a := A.right.prop
    have : Etale b := B.right.prop
    have := isAffineHom_of_isSeparated b
    let u : p.spectrum ⟶ Spec (ring A.right) := specHom A.hom
    let v : p.spectrum ⟶ Spec (ring B.right) := specHom B.hom
    let f' : Spec (ring A.right) ⟶ Spec (ring B.right) := Spec.map (ringMap f.right)
    let g' : Spec (ring A.right) ⟶ Spec (ring B.right) := Spec.map (ringMap g.right)
    have h (f : A ⟶ B) : u ≫ Spec.map (ringMap f.right) = v :=
      (congrArg (u ≫ ·) (specHom_map f.right)).symm.trans
        ((specHom_comp _ _).symm.trans (congrArg specHom (StructuredArrow.w f)))
    obtain ⟨d, hd₁, hd₂⟩ : ∃ d : Spec (ring A.right) ⟶ pullback b b, d ≫ pullback.fst b b = f' ∧
        d ≫ pullback.snd b b = g' :=
      ⟨pullback.lift f' g' ((specMap_ringMap f.right).trans (specMap_ringMap g.right).symm),
        pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
    have hd : u ≫ d = v ≫ pullback.diagonal b := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, hd₁, Category.assoc, pullback.diagonal_fst, Category.comp_id]
        exact h f
      · rw [Category.assoc, hd₂, Category.assoc, pullback.diagonal_snd, Category.comp_id]
        exact h g
    let t := pullback.fst d (pullback.diagonal b)
    obtain ⟨c, e, x, -, h₁, h₂⟩ := exists_hom_etaleToLisse (t ≫ a) (u := pullback.lift u v hd)
      ((pullback.lift_fst_assoc _ _ _ _).trans (specHom_comp_hom A.hom))
    obtain ⟨i, hi⟩ := exists_specMap_ringMap_eq (c := c) (d := A.right) (v := e ≫ t)
      ((Category.assoc _ _ _).trans h₁)
    have ht : t ≫ f' = t ≫ g' := by
      rw [← hd₁, ← hd₂, pullback.condition_assoc, pullback.condition_assoc, pullback.diagonal_fst,
        pullback.diagonal_snd]
    have h' : Spec.map (ringMap i) ≫ f' = Spec.map (ringMap i) ≫ g' := by
      rw [hi, Category.assoc, Category.assoc, ht]
    refine ⟨.mk x, StructuredArrow.homMk i (specHom_injective ?_), StructuredArrow.ext _ _
      (EtaleDuality.AffineEtale.hom_ext (Spec.map_injective ((Spec.map_comp _ _).trans
        (h'.trans (Spec.map_comp _ _).symm))))⟩
    refine (specHom_comp _ _).trans ((congrArg (specHom x ≫ ·) ((specHom_map i).trans hi)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t) h₂).trans (pullback.lift_fst _ _ _))

instance : GrothendieckTopology.IsLocallyFlat (lisseEtaleTopology (schemeStack X) F)
    (etaleToLisse X F) where
  generate_mem p P := by
    obtain ⟨q, a, c, ha, -, hP, ⟨x⟩⟩ := exists_isOpenEmbedding P
    exact ⟨q, a, Sieve.le_generate _ _ _ (isCofiltered_structuredArrow x), ha, hP⟩

instance : (etaleToLisse X F).IsContinuous (Scheme.AffineEtale.topology (baseChange X F))
    (lisseEtaleTopology (schemeStack X) F) :=
  GrothendieckTopology.IsLocallyFlat.isContinuous _ (coverPreserving_etaleToLisse X F)

end Separated

end WebsterWilliamson.SmallSite
