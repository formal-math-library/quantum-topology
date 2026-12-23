import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SourceCharts

/-!
# Charts of pairs from charts of their first factor

Let `q : G ⨯ S ⟶ Y ⨯ S`, `e` be a family with a source chart over an open `U` of `X`, let
`u : W ⟶ X` be an open immersion onto `U` and let `π : (G ⨯ V) ⨯ S ⟶ (Y ⨯ V') ⨯ S` lie over `q`.
If on the chart `π` is an automorphism, a projection to `(W ⨯ V) ⨯ S` and a closed immersion `Φ`
into `(W ⨯ V') ⨯ S` over `W ⨯ S`, this gives a chart of `π` whose target is a closed part of it.

## Main definitions

* `LanglandsSatake.SourceChart.pairSource`, `LanglandsSatake.pairTarget`: the maps of
  the chart.
* `LanglandsSatake.SourceChart.pairChart`: the chart.

## Main results

* `LanglandsSatake.SourceChart.isClosedImmersion_pairChart_ι`
* `LanglandsSatake.mem_of_mem_familyOpen_pair`: the support condition.
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison

noncomputable section

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

variable {k : Type u} [Field k] {G X Y V V' W S : SmoothVariety k}

/-- The range of a map times the identity. -/
theorem range_prodVarietyMap {A B : SmoothVariety k} (f : A ⟶ B) (C : SmoothVariety k) :
    Set.range (toSchemeHom (prodVarietyMap f C)) =
      toSchemeHom (prodVarietyFst B C) ⁻¹' Set.range (toSchemeHom f) :=
  range_eq_preimage_of_isPullback (isPullback_prodVarietyFst A B C f).flip

/-- An open immersion times the identity is one. -/
theorem isOpenImmersion_prodVarietyMap {A B : SmoothVariety k} (f : A ⟶ B)
    [IsOpenImmersion (toSchemeHom f)] (C : SmoothVariety k) :
    IsOpenImmersion (toSchemeHom (prodVarietyMap f C)) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (isPullback_prodVarietyFst A B C f) ‹_›

variable {q : prodVariety G S ⟶ prodVariety Y S} {e : prodVariety X S ⟶ prodVariety Y S}
  [IsClosedImmersion (toSchemeHom e)] {D : (prodVariety G S).obj.left.Opens}
  {off U : X.obj.left.Opens} (F : SourceChart q e D off U)
  (hq : q ≫ prodVarietySnd _ _ = prodVarietySnd _ _)
  (he : e ≫ prodVarietySnd _ _ = prodVarietySnd _ _)

variable (V) in
/-- The chart with a constant factor. -/
def SourceChart.pairSource :
    prodVariety (prodVariety F.source V) S ⟶ prodVariety (prodVariety G V) S :=
  prodVarietyParameterMap (F.γ ≫ openInclusion (prodVariety G S) _) (𝟙 _)

omit [IsClosedImmersion (toSchemeHom e)] in
/-- The target of a chart: `((x, v), s) ↦ ((e (x, s), v), s)`. -/
def pairTarget (e₀ : prodVariety X S ⟶ prodVariety Y S) (V' : SmoothVariety k) (u : W ⟶ X) :
    prodVariety (prodVariety W V') S ⟶ prodVariety (prodVariety Y V') S :=
  prodVarietyParameterMap (prodVarietyMap u S ≫ e₀) (𝟙 _)

include hq he in
/-- The chart keeps the parameter. -/
theorem SourceChart.γ_snd :
    (F.γ ≫ openInclusion (prodVariety G S) _) ≫ prodVarietySnd G S =
      prodVarietySnd F.source S := by
  rw [← hq, ← Category.assoc, show (F.γ ≫ openInclusion (prodVariety G S) _) ≫ q =
    prodVarietyMap F.point₀ S ≫ e from (Category.assoc _ _ _).trans F.γ_comp, Category.assoc, he]
  exact ObjectProperty.hom_ext _ ((prod.map_snd _ _).trans (Category.comp_id _))

variable (π : prodVariety (prodVariety G V) S ⟶ prodVariety (prodVariety Y V') S)
  (hπ : π ≫ parameterFst Y V' S = parameterFst G V S ≫ q)

include hπ in
/-- Over the open of a chart the first factor lies in the open of its chart. -/
theorem mem_familyOpen_pair_iff {U' : X.obj.left.Opens}
    {o : (prodVariety (prodVariety G V) S).obj.left} :
    toSchemeHom π o ∈ familyOpen (parameterFst Y V' S) e (prodVarietyFst X S) U' ↔
      toSchemeHom (parameterFst G V S) o ∈ familyOpen q e (prodVarietyFst X S) U' := by
  have h : toSchemeHom (parameterFst Y V' S) (toSchemeHom π o) =
      toSchemeHom q (toSchemeHom (parameterFst G V S) o) :=
    congr(toSchemeHom $hπ o)
  rw [mem_familyOpen, mem_familyOpen, h]

include hπ in
/-- **The support condition of pairs.** -/
theorem mem_of_mem_familyOpen_pair {U₀ : X.obj.left.Opens}
    (hsupp : ∀ o, o ∈ familyOpen q e (prodVarietyFst X S) U₀ → o ∈ D)
    {o : (prodVariety (prodVariety G V) S).obj.left}
    (ho : toSchemeHom π o ∈ familyOpen (parameterFst Y V' S) e (prodVarietyFst X S) U₀) :
    o ∈ toSchemeHom (parameterFst G V S) ⁻¹ᵁ D :=
  hsupp _ ((mem_familyOpen_pair_iff π hπ).1 ho)

include hq he in
/-- The chart with a constant factor lies over the chart. -/
theorem SourceChart.pairSource_fst :
    F.pairSource V ≫ parameterFst G V S =
      parameterFst F.source V S ≫ F.γ ≫ openInclusion (prodVariety G S) _ :=
  ObjectProperty.hom_ext _
    (parameterProdMap_map_fst (congrArg (fun h => h.hom) (F.γ_snd hq he)))

variable (u : W ⟶ X)

omit [IsClosedImmersion (toSchemeHom e)] in
include he in
/-- The target lies over `e`. -/
theorem pairTarget_fst :
    pairTarget e V' u ≫ parameterFst Y V' S =
      parameterFst W V' S ≫ prodVarietyMap u S ≫ e := by
  refine ObjectProperty.hom_ext _ (parameterProdMap_map_fst ?_)
  refine congrArg (fun h => h.hom) (show (prodVarietyMap u S ≫ e) ≫ prodVarietySnd Y S =
    prodVarietySnd W S from ?_)
  rw [Category.assoc, he]
  exact ObjectProperty.hom_ext _ ((prod.map_snd _ _).trans (Category.comp_id _))

variable [IsOpenImmersion (toSchemeHom u)] (hu : Set.range (toSchemeHom u) = U)
  (w : prodVariety F.source V ⟶ prodVariety W V)
  (τ : prodVariety (prodVariety F.source V) S ≅ prodVariety (prodVariety F.source V) S)
  (Φ : prodVariety (prodVariety W V) S ⟶ prodVariety (prodVariety W V') S)
  (hΦ : Φ ≫ parameterFst W V' S = parameterFst W V S) [IsClosedImmersion (toSchemeHom Φ)]
  (hsq : F.pairSource V ≫ π = τ.hom ≫ prodVarietyMap w S ≫ Φ ≫ pairTarget e V' u)

include hq he hπ in
/-- The source lies in the open of the chart. -/
theorem SourceChart.range_pairSource_subset :
    Set.range (toSchemeHom (F.pairSource V)) ⊆
      toSchemeHom π ⁻¹' familyOpen (parameterFst Y V' S) e (prodVarietyFst X S) U := by
  rintro _ ⟨z, rfl⟩
  refine (mem_familyOpen_pair_iff π hπ).2 ?_
  rw [show toSchemeHom (parameterFst G V S) (toSchemeHom (F.pairSource V) z) =
    toSchemeHom (openInclusion (prodVariety G S) _)
      (toSchemeHom F.γ (toSchemeHom (parameterFst F.source V S) z)) from
    congr(toSchemeHom $(F.pairSource_fst hq he) z)]
  exact (toSchemeHom F.γ _).2

include hq he hπ in
/-- The range of the source is closed in the open of the chart. -/
theorem SourceChart.closure_range_pairSource_inter_subset :
    closure (Set.range (toSchemeHom (F.pairSource V))) ∩
        toSchemeHom π ⁻¹' familyOpen (parameterFst Y V' S) e (prodVarietyFst X S) U ⊆
      Set.range (toSchemeHom (F.pairSource V)) := by
  rintro o ⟨ho, hoU⟩
  have := F.isClosedImmersion_γ
  have hr := range_parameterProdMap (g := 𝟙 (prodVariety V S).obj)
    (congrArg (fun h => h.hom) (F.γ_snd hq he)) (Category.id_comp _)
  refine (Set.ext_iff.1 hr o).2 ⟨closure_range_inter_subset _ F.γ
    ⟨map_mem_closure (toSchemeHom (parameterFst G V S)).continuous ho fun t ht =>
      ((Set.ext_iff.1 hr t).1 ht).1, (mem_familyOpen_pair_iff π hπ).1 hoU⟩, ⟨_, rfl⟩⟩

omit [IsOpenImmersion (toSchemeHom u)] [IsClosedImmersion (toSchemeHom Φ)] in
include he hu hΦ in
/-- The target lies in the open of the chart. -/
theorem range_comp_pairTarget_subset :
    Set.range (toSchemeHom (Φ ≫ pairTarget e V' u)) ⊆
      familyOpen (parameterFst Y V' S) e (prodVarietyFst X S) U := by
  rintro _ ⟨z, rfl⟩
  refine (mem_familyOpen _ _ _).2 fun b hb => ?_
  have h : (Φ ≫ pairTarget e V' u) ≫ parameterFst Y V' S =
      parameterFst W V S ≫ prodVarietyMap u S ≫ e := by
    rw [Category.assoc, pairTarget_fst he, ← Category.assoc, hΦ]
  obtain rfl := (toSchemeHom e).injective (hb.trans congr(toSchemeHom $h z))
  exact hu.le ((range_prodVarietyMap u S).le ⟨_, rfl⟩)

include he hu in
/-- The range of the target is closed in the open of the chart. -/
theorem closure_range_comp_pairTarget_inter_subset :
    closure (Set.range (toSchemeHom (Φ ≫ pairTarget e V' u))) ∩
        familyOpen (parameterFst Y V' S) e (prodVarietyFst X S) U ⊆
      Set.range (toSchemeHom (Φ ≫ pairTarget e V' u)) := by
  rintro t ⟨ht, htU⟩
  have hg : (prodVarietyMap u S ≫ e).hom ≫ Limits.prod.snd = Limits.prod.snd :=
    congrArg (fun h => h.hom) (show (prodVarietyMap u S ≫ e) ≫ prodVarietySnd Y S =
      prodVarietySnd W S by
        rw [Category.assoc, he]
        exact ObjectProperty.hom_ext _ ((prod.map_snd _ _).trans (Category.comp_id _)))
  have hr := range_parameterProdMap (g := 𝟙 (prodVariety V' S).obj) hg (Category.id_comp _)
  have htm : toSchemeHom (parameterFst Y V' S) t ∈ Set.range (toSchemeHom e) := by
    refine (toSchemeHom e).isClosedEmbedding.isClosed_range.closure_subset
      (map_mem_closure (toSchemeHom (parameterFst Y V' S)).continuous ht ?_)
    rintro _ ⟨z, rfl⟩
    exact ⟨_, (congr(toSchemeHom $(pairTarget_fst he u) (toSchemeHom Φ z))).symm⟩
  obtain ⟨b, hb⟩ := htm
  obtain ⟨y, rfl⟩ := (range_prodVarietyMap u S).ge
    (show toSchemeHom (prodVarietyFst X S) b ∈ Set.range (toSchemeHom u) from
      hu.ge ((mem_familyOpen _ _ _).1 htU b hb))
  obtain ⟨z, rfl⟩ := (Set.ext_iff.1 hr t).2 ⟨⟨y, hb⟩, ⟨_, rfl⟩⟩
  have : IsOpenImmersion (toSchemeHom (prodVarietyMap u S)) := isOpenImmersion_prodVarietyMap u S
  have : IsImmersion (toSchemeHom (prodVarietyMap u S ≫ e)) :=
    IsImmersion.comp (toSchemeHom (prodVarietyMap u S)) (toSchemeHom e)
  have : IsImmersion (toSchemeHom (pairTarget e V' u)) :=
    property_parameterProdMap hg (Category.id_comp _) @IsImmersion
      (fun a b (_ : IsImmersion a) (_ : IsImmersion b) => IsImmersion.comp a b) ‹_›
      (inferInstanceAs (IsImmersion (𝟙 (prodVariety V' S).obj.left)))
  have hrange : Set.range (toSchemeHom (Φ ≫ pairTarget e V' u)) =
      toSchemeHom (pairTarget e V' u) '' Set.range (toSchemeHom Φ) :=
    Set.range_comp (toSchemeHom (pairTarget e V' u)) (toSchemeHom Φ)
  rw [hrange] at ht ⊢
  refine ⟨z, (toSchemeHom Φ).isClosedEmbedding.isClosed_range.closure_subset ?_, rfl⟩
  exact (toSchemeHom
    (pairTarget e V' u)).isEmbedding.isInducing.closure_eq_preimage_closure_image _ ▸ ht

variable {q' : prodVariety (prodVariety G V) S ⟶ prodVariety (prodVariety Y V) S}
  {e' : prodVariety (prodVariety X V) S ⟶ prodVariety (prodVariety Y V) S}
  [IsClosedImmersion (toSchemeHom e')] (hq' : q' = prodVarietyParameterMap q (𝟙 _))
  (he' : e' = prodVarietyParameterMap e (𝟙 _))

include hq he hq' he' in
/-- The chart with a constant factor lies over the points. -/
theorem SourceChart.pairSource_comp :
    F.pairSource V ≫ q' = prodVarietyMap (prodVarietyMap F.point₀ V) S ≫ e' := by
  subst hq' he'
  refine ObjectProperty.hom_ext _ ((parameterProdMap_comp
    (congrArg (fun h => h.hom) (F.γ_snd hq he)) (Category.id_comp _)).trans ?_)
  have h : (prodVarietyMap (prodVarietyMap F.point₀ V) S).hom =
      parameterProdMap (prodVarietyMap F.point₀ S).hom (𝟙 (prodVariety V S).obj) := by
    apply Limits.prod.hom_ext
    · apply Limits.prod.hom_ext <;>
        simp [prodVarietyMap, parameterProdMap, prod.lift_fst, prod.lift_snd, prod.map_fst,
          prod.map_snd, prod.map_fst_assoc]
    · simp [prodVarietyMap, parameterProdMap, prod.lift_snd, prod.map_snd]
  refine Eq.trans ?_ (congrArg (· ≫ (prodVarietyParameterMap e (𝟙 _)).hom) h).symm
  refine Eq.trans ?_ (parameterProdMap_comp
    ((prod.map_snd _ _).trans (Category.comp_id _)) (Category.id_comp _)).symm
  exact congrArg₂ parameterProdMap
    (congrArg (fun h => h.hom) ((Category.assoc _ _ _).trans F.γ_comp)) rfl

/-- **The chart of pairs.** -/
def SourceChart.pairChart :
    FamilyChart (prodVarietyFst (prodVariety X V) S) e' q'
      (toSchemeHom (parameterFst G V S) ⁻¹ᵁ D) (toSchemeHom (prodVarietyFst X V) ⁻¹ᵁ off) π
      (prodVarietySnd (prodVariety Y V') S) (parameterFst Y V' S) e (prodVarietyFst X S) U :=
  let f := F.pairSource V
  let T := familyOpen (parameterFst Y V' S) e (prodVarietyFst X S) U
  let γ := openLift f (toSchemeHom π ⁻¹ᵁ T) (F.range_pairSource_subset hq he π hπ)
  let ι := openLift (Φ ≫ pairTarget e V' u) T
    (range_comp_pairTarget_subset he u hu Φ hΦ)
  have hι : ι ≫ openInclusion _ T ≫ parameterFst Y V' S =
      (parameterFst W V S ≫ prodVarietyMap u S) ≫ e := by
    rw [openLift_comp_assoc, Category.assoc, pairTarget_fst he, ← Category.assoc, hΦ,
      ← Category.assoc]
  have : IsClosedImmersion (toSchemeHom γ) :=
    have := F.isClosedImmersion_γ
    have i₁ : IsImmersion (toSchemeHom (F.γ ≫ openInclusion (prodVariety G S) _)) :=
      IsImmersion.comp (toSchemeHom F.γ) (toSchemeHom (openInclusion (prodVariety G S) _))
    have : IsImmersion (toSchemeHom f) :=
      property_parameterProdMap (congrArg (fun h => h.hom) (F.γ_snd hq he)) (Category.id_comp _)
        @IsImmersion (fun a b (_ : IsImmersion a) (_ : IsImmersion b) => IsImmersion.comp a b) i₁
        (inferInstanceAs (IsImmersion (𝟙 (prodVariety V S).obj.left)))
    isClosedImmersion_openLift _ _ _ (F.closure_range_pairSource_inter_subset hq he π hπ)
  FamilyChart.ofProduct _ e' q' _ _ π (prodVarietySnd (prodVariety Y V') S) _ e _ γ
    (prodVarietyMap (prodVarietyMap F.point₀ V) S) (prodVarietyMap F.point₀ V) w τ ι
    (parameterFst W V S ≫ prodVarietyMap u S) (prodVarietyFst W V ≫ u)
    ((openLift_comp_assoc _ _ _ _).trans (F.pairSource_comp hq he hq' he'))
    (ObjectProperty.hom_ext _ (prod.map_fst _ _))
    (fun x hx => by
      have hx' : pointImage (x ≫ f) ∈ toSchemeHom (parameterFst G V S) ⁻¹ᵁ D := by
        rw [← openLift_comp f (toSchemeHom π ⁻¹ᵁ T) (F.range_pairSource_subset hq he π hπ)]
        exact hx
      have h := F.mem_off (x ≫ parameterFst F.source V S) (by
        rw [Category.assoc, ← F.pairSource_fst hq he]
        exact hx')
      have h' : x ≫ parameterFst F.source V S ≫ prodVarietyFst _ S ≫ F.point₀ =
          x ≫ prodVarietyFst _ S ≫ prodVarietyMap F.point₀ V ≫ prodVarietyFst X V :=
        ObjectProperty.hom_ext _ (by simp [prodVarietyMap, prodVarietyFst])
      rw [Category.assoc, h'] at h
      exact h)
    (by
      refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
      refine (cancel_mono T.ι).1 ?_
      refine congrArg (fun h => toSchemeHom h) (show (γ ≫ restrictHom π T _ le_rfl) ≫
        openInclusion _ T = (τ.hom ≫ prodVarietyMap w S ≫ ι) ≫ openInclusion _ T from ?_)
      refine (Category.assoc _ _ _).trans
        (((congrArg (γ ≫ ·) (restrictHom_comp π T _ le_rfl)).trans
          ((openLift_comp_assoc f _ _ π).trans hsq)).trans ?_)
      simp only [Category.assoc, ι, openLift_comp])
    (fun o => by
      rcases F.cover _ ((mem_familyOpen_pair_iff π hπ).1 o.2) with h | h
      · exact Or.inl h
      · obtain ⟨z, hz⟩ : o.1 ∈ Set.range (toSchemeHom f) :=
          (Set.ext_iff.1 (range_parameterProdMap (g := 𝟙 (prodVariety V S).obj)
            (congrArg (fun h => h.hom) (F.γ_snd hq he)) (Category.id_comp _)) _).2
            ⟨h, ⟨_, rfl⟩⟩
        refine Or.inr ⟨z, Subtype.ext ?_⟩
        exact (congr(toSchemeHom $(openLift_comp f _ (F.range_pairSource_subset hq he π hπ)) z)
          ).trans hz)
    (by
      have h : prodVarietySnd (prodVariety Y V') S =
          parameterFst Y V' S ≫ prodVarietySnd Y S :=
        ObjectProperty.hom_ext _ ((prod.map_snd _ _).trans (Category.comp_id _)).symm
      rw [h, ← Category.assoc (openInclusion _ T), ← Category.assoc ι, hι, Category.assoc, he,
        Category.assoc]
      exact ObjectProperty.hom_ext _ (by simp [prodVarietyMap, prodVarietySnd]))
    hι
    (ObjectProperty.hom_ext _ (by simp [prodVarietyMap, prodVarietyFst]))

/-- **The target of the chart is a closed part of the open.** -/
theorem SourceChart.isClosedImmersion_pairChart_ι :
    IsClosedImmersion
      (toSchemeHom (F.pairChart hq he π hπ u hu w τ Φ hΦ hsq hq' he').ι) := by
  have : IsOpenImmersion (toSchemeHom (prodVarietyMap u S)) := isOpenImmersion_prodVarietyMap u S
  have i₁ : IsImmersion (toSchemeHom (prodVarietyMap u S ≫ e)) :=
    IsImmersion.comp (toSchemeHom (prodVarietyMap u S)) (toSchemeHom e)
  have : IsImmersion (toSchemeHom (pairTarget e V' u)) :=
    property_parameterProdMap
      (congrArg (fun h => h.hom) (show (prodVarietyMap u S ≫ e) ≫ prodVarietySnd Y S =
        prodVarietySnd W S by
          rw [Category.assoc, he]
          exact ObjectProperty.hom_ext _ ((prod.map_snd _ _).trans (Category.comp_id _))))
      (Category.id_comp _) @IsImmersion
      (fun a b (_ : IsImmersion a) (_ : IsImmersion b) => IsImmersion.comp a b) i₁
      (inferInstanceAs (IsImmersion (𝟙 (prodVariety V' S).obj.left)))
  have : IsImmersion (toSchemeHom (Φ ≫ pairTarget e V' u)) :=
    IsImmersion.comp (toSchemeHom Φ) (toSchemeHom (pairTarget e V' u))
  change IsClosedImmersion (toSchemeHom (openLift (Φ ≫ pairTarget e V' u) _
    (range_comp_pairTarget_subset he u hu Φ hΦ)))
  exact isClosedImmersion_openLift _ _ _ (closure_range_comp_pairTarget_inter_subset he u hu Φ)

end SatakePackage.LanglandsSatake

end
