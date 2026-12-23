import Canon.LanglandsSatake.GraphComposition
import Canon.Lemmas.LanglandsSatake.Convolution.SmoothOfLifts

/-!
# Smoothness of images and composites of graphs

For a map `h` from a smooth variety `T` to the Grassmannians of `K^ι`, the map that takes a graph
and a point `t` to the image of `h t` under the graph is smooth, and so is the composition of
graphs: in both cases any deformation of the value comes from one of the second block of a graph.

## Main results

* `LanglandsSatake.smooth_map_imageHom`
* `LanglandsSatake.smooth_compHom`
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement Grassmannian

universe u v w

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {K : Type u} [Field K] {ι κ ν : Type u} [Fintype ι] [Fintype κ] [Fintype ν]

variable (K ι κ) in
/-- The scheme of graphs is smooth. -/
theorem smooth_graphFactor : Smooth (graphFactor K ι κ).hom := by
  have := isZariskiLocalAtSource_smooth.{u}
  have h : Smooth (latticeFactor K (ι ⊕ κ)).hom :=
    IsZariskiLocalAtSource.sigmaDesc (P := @Smooth.{u}) fun d =>
      Grassmannian.smooth_toBase K (ι ⊕ κ) d
  exact inferInstanceAs (Smooth ((graphOpens K ι κ).ι ≫ (latticeFactor K (ι ⊕ κ)).hom))

/-- A binary product of varieties smooth over a field is smooth. -/
theorem smooth_prod_hom {X Y : Over (Spec (CommRingCat.of K))} (hX : Smooth X.hom)
    (hY : Smooth Y.hom) : Smooth (X ⨯ Y).hom := by
  have := isMultiplicative_smooth.{u}
  have := isClosedUnderFiniteProducts_overObj (S := Spec (CommRingCat.of K)) @Smooth.{u}
  exact ObjectProperty.prop_prod (MorphismProperty.overObj @Smooth.{u}) X Y hX hY

/-- A neighbourhood of a point in an open set is an affine scheme over the base. -/
theorem exists_affine_nhd (X : Over (Spec (CommRingCat.of K))) (U : X.left.Opens) {y : X.left}
    (hy : y ∈ U) : ∃ (A : Type u) (_ : CommRing A) (_ : Algebra K A)
      (j : Spec (CommRingCat.of A) ⟶ X.left), IsOpenImmersion j ∧ y ∈ Set.range j ∧
        Set.range j ⊆ U ∧ j ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap K A)) := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVU⟩ :=
    X.left.isBasis_affineOpens.exists_subset_of_mem_open hy U.isOpen
  let _ : Algebra K Γ(X.left, V) := (Spec.preimage (hV.fromSpec ≫ X.hom)).hom.toAlgebra
  refine ⟨Γ(X.left, V), inferInstance, inferInstance, hV.fromSpec, hV.isOpenImmersion_fromSpec,
    ?_, ?_, (Spec.map_preimage _).symm⟩
  · rw [hV.range_fromSpec]
    exact hyV
  · rw [hV.range_fromSpec]
    exact hVU

/-- Points of a product over the base agree when their components do. -/
theorem prod_left_hom_ext {S : Scheme.{u}} {X Y : Over S} {Z : Scheme.{u}}
    {f g : Z ⟶ (X ⨯ Y).left}
    (h₁ : f ≫ (prod.fst : X ⨯ Y ⟶ X).left = g ≫ (prod.fst : X ⨯ Y ⟶ X).left)
    (h₂ : f ≫ (prod.snd : X ⨯ Y ⟶ Y).left = g ≫ (prod.snd : X ⨯ Y ⟶ Y).left) : f = g := by
  have w : f ≫ (X ⨯ Y).hom = g ≫ (X ⨯ Y).hom := by
    rw [← Over.w (prod.fst : X ⨯ Y ⟶ X), ← Category.assoc, h₁, Category.assoc]
  exact congrArg CommaMorphism.left (prod.hom_ext
    (f := (Over.homMk f rfl : Over.mk (f ≫ (X ⨯ Y).hom) ⟶ _)) (g := Over.homMk g w.symm)
    (Over.OverMorphism.ext h₁) (Over.OverMorphism.ext h₂))

/-- Two points over the base give one of the product. -/
theorem exists_prod_point {S : Scheme.{u}} {X Y : Over S} {Z : Scheme.{u}} (z₁ : Z ⟶ X.left)
    (z₂ : Z ⟶ Y.left) (h : z₁ ≫ X.hom = z₂ ≫ Y.hom) :
    ∃ z : Z ⟶ (X ⨯ Y).left,
      z ≫ (prod.fst : X ⨯ Y ⟶ X).left = z₁ ∧ z ≫ (prod.snd : X ⨯ Y ⟶ Y).left = z₂ := by
  refine ⟨(prod.lift (Over.homMk z₁ rfl : Over.mk (z₁ ≫ X.hom) ⟶ X)
    (Over.homMk z₂ h.symm)).left, ?_, ?_⟩
  · rw [← Over.comp_left, prod.lift_fst]
    rfl
  · rw [← Over.comp_left, prod.lift_snd]
    rfl

/-- Near every prime a graph point is the kernel of a graph matrix. -/
theorem exists_away_isPointOf_graph [DecidableEq ι] {A : Type u} [CommRing A] [Algebra K A]
    {z : Spec (CommRingCat.of A) ⟶ (graphFactor K ι κ).left} {N : Submodule A (ι ⊕ κ → A)}
    (hN : IsPointOf (z ≫ (graphFactorι K ι κ).left) N) (p : PrimeSpectrum A) :
    ∃ g ∉ p.asIdeal, ∃ (d : ℕ)
      (G : GraphMatrix (Localization.Away g) ι κ (Fin d) (Fin (d - Fintype.card ι))),
      IsPointOf (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g))) ≫
        z ≫ (graphFactorι K ι κ).left) (LinearMap.ker G.matrix.mulVecLin) := by
  have hz := hN
  obtain ⟨d, φ, rfl, e⟩ := hz
  have hmem : ∀ x, (φ.1 ≫ latticeFactorι K (ι ⊕ κ) d) x ∈ graphOpens K ι κ := fun x => by
    rw [← e]
    exact (Scheme.Opens.range_ι _).le ⟨z x, rfl⟩
  obtain ⟨g, hg, G, hG⟩ := exists_away_graphMatrix φ hmem p
  exact ⟨g, hg, d, G, hG ▸ hN.map (Localization.Away g)⟩

/-- Near a point a map into the subspaces is given by a matrix with a unit minor. -/
theorem exists_matrix_chart {X : Over (Spec (CommRingCat.of K))} (f : X ⟶ latticeFactor K ι)
    (U : X.left.Opens) {y : X.left} (hy : y ∈ U) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra K B) (i : Spec (CommRingCat.of B) ⟶ X.left),
      IsOpenImmersion i ∧ y ∈ Set.range i ∧ Set.range i ⊆ U ∧
      i ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap K B)) ∧
      ∃ (e : ℕ) (L : Matrix (Fin e) ι B) (J : Fin e → ι), IsUnit (L.submatrix id J).det ∧
        IsPointOf (i ≫ f.left) (LinearMap.ker L.mulVecLin) := by
  obtain ⟨A, _, _, j, _, ⟨t, rfl⟩, hU, hj⟩ := exists_affine_nhd X U hy
  obtain ⟨g, hg, e, L, J, hJ, -, hL⟩ := exists_away_isPointOf (j ≫ f.left)
    ((comp_left_comp_hom f j).trans hj) t
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g)))) :=
    IsOpenImmersion.of_isLocalization g
  refine ⟨Localization.Away g, inferInstance, inferInstance,
    Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g))) ≫ j, inferInstance, ?_, ?_,
    ?_, e, L, J, hJ, ?_⟩
  · obtain ⟨q, hq⟩ := exists_comap_eq t hg
    exact ⟨q, congrArg j hq⟩
  · rintro _ ⟨q, rfl⟩
    exact hU ⟨_, rfl⟩
  · rw [Category.assoc, hj, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq]
  · rwa [Category.assoc]

/-- Near a point a map into the scheme of graphs is given by a graph matrix. -/
theorem exists_graph_chart [DecidableEq ι] {X : Over (Spec (CommRingCat.of K))}
    (f : X ⟶ graphFactor K ι κ) (U : X.left.Opens) {y : X.left} (hy : y ∈ U) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra K B) (j : Spec (CommRingCat.of B) ⟶ X.left),
      IsOpenImmersion j ∧ y ∈ Set.range j ∧ Set.range j ⊆ U ∧
      j ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap K B)) ∧
      ∃ (d : ℕ) (G : GraphMatrix B ι κ (Fin d) (Fin (d - Fintype.card ι))),
        IsPointOf ((j ≫ f.left) ≫ (graphFactorι K ι κ).left)
          (LinearMap.ker G.matrix.mulVecLin) := by
  obtain ⟨A, _, _, i, _, ⟨t, rfl⟩, hU, hi, _, _, _, _, hM⟩ :=
    exists_matrix_chart (f ≫ graphFactorι K ι κ) U hy
  rw [Over.comp_left, ← Category.assoc] at hM
  obtain ⟨g, hg, d, G, hG⟩ := exists_away_isPointOf_graph hM t
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g)))) :=
    IsOpenImmersion.of_isLocalization g
  refine ⟨Localization.Away g, inferInstance, inferInstance,
    Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g))) ≫ i, inferInstance, ?_, ?_,
    ?_, d, G, ?_⟩
  · obtain ⟨q, hq⟩ := exists_comap_eq t hg
    exact ⟨q, congrArg i hq⟩
  · rintro _ ⟨q, rfl⟩
    exact hU ⟨_, rfl⟩
  · rw [Category.assoc, hi, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq]
  · simpa only [Category.assoc] using hG

/-- A graph matrix has a point in the scheme of graphs. -/
theorem exists_graphFactor_point [DecidableEq ι] {A : Type u} [CommRing A] [Algebra K A]
    {n : Type v} [Fintype n] [DecidableEq n] {r : Type w} [Fintype r] [DecidableEq r]
    (G : GraphMatrix A ι κ n r) : ∃ z : Spec (CommRingCat.of A) ⟶ (graphFactor K ι κ).left,
      IsPointOf (z ≫ (graphFactorι K ι κ).left) (LinearMap.ker G.matrix.mulVecLin) := by
  classical
  obtain ⟨y, hy⟩ := exists_isPointOf_ker (k := K) G.matrix_mul_eq_one
  have := isOpenImmersion_graphFactorι K ι κ
  refine ⟨IsOpenImmersion.lift (graphFactorι K ι κ).left y ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact (Scheme.Opens.range_ι _).ge (IsPointOf.mem_graphOpens G hy p)
  · exact Eq.subst (motive := fun t => IsPointOf t _) (IsOpenImmersion.lift_fac _ _ _).symm hy

variable {T : Over (Spec (CommRingCat.of K))}

/-- The value of a composite with the image at a point. -/
theorem isPointOf_map_imageHom (h : T ⟶ latticeFactor K ι) {A : Type u} [CommRing A]
    [Algebra K A] {x : Spec (CommRingCat.of A) ⟶ (graphFactor K ι κ ⨯ T).left}
    {N : Submodule A (ι ⊕ κ → A)} {V : Submodule A (ι → A)}
    (hN : IsPointOf ((x ≫ (prod.fst : graphFactor K ι κ ⨯ T ⟶ _).left) ≫
      (graphFactorι K ι κ).left) N)
    (hV : IsPointOf ((x ≫ (prod.snd : graphFactor K ι κ ⨯ T ⟶ T).left) ≫ h.left) V) :
    IsPointOf (x ≫ (prod.map (𝟙 _) h ≫ imageHom K ι κ).left) (relationImage N V) := by
  have e₁ : (x ≫ (prod.map (𝟙 (graphFactor K ι κ)) h).left) ≫
      (prod.fst ≫ graphFactorι K ι κ).left =
        (x ≫ (prod.fst : graphFactor K ι κ ⨯ T ⟶ _).left) ≫ (graphFactorι K ι κ).left := by
    rw [Category.assoc, Category.assoc, ← Over.comp_left, ← Over.comp_left, prod.map_fst_assoc,
      Category.id_comp]
  have e₂ : (x ≫ (prod.map (𝟙 (graphFactor K ι κ)) h).left) ≫
      (prod.snd : graphFactor K ι κ ⨯ latticeFactor K ι ⟶ _).left =
        (x ≫ (prod.snd : graphFactor K ι κ ⨯ T ⟶ T).left) ≫ h.left := by
    rw [Category.assoc, Category.assoc, ← Over.comp_left, ← Over.comp_left, prod.map_snd]
  rw [Over.comp_left, ← Category.assoc]
  exact isPointOf_imageHom (e₁ ▸ hN) (e₂ ▸ hV)

/-- **The image under graphs is smooth**, also along a map from a smooth variety to the
subspaces. -/
theorem smooth_map_imageHom [Smooth T.hom] (h : T ⟶ latticeFactor K ι) :
    Smooth (prod.map (𝟙 (graphFactor K ι κ)) h ≫ imageHom K ι κ).left := by
  classical
  have hX := smooth_prod_hom (smooth_graphFactor K ι κ) ‹Smooth T.hom›
  refine smooth_of_exists_matrix_lift (prod.map (𝟙 (graphFactor K ι κ)) h ≫ imageHom K ι κ)
    fun y => ?_
  -- a chart of `T` with a matrix of the subspace
  obtain ⟨BT, _, _, iT, _, hyT, -, hiT, e, L, J, hJ, hL'⟩ := exists_matrix_chart h ⊤
    (y := (prod.snd : graphFactor K ι κ ⨯ T ⟶ T).left y) trivial
  obtain ⟨L', hLL⟩ := exists_rightInverse hJ
  have : Algebra.Smooth K BT := by
    have hs : Smooth (Spec.map (CommRingCat.ofHom (algebraMap K BT))) := hiT ▸ inferInstance
    exact RingHom.smooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth.{u})).1 hs)
  -- a chart of the product with a matrix of the graph
  obtain ⟨B, _, _, j, _, hjy, hjsub, hj, c, G, hGj⟩ := exists_graph_chart
    (prod.fst : graphFactor K ι κ ⨯ T ⟶ _)
    ((prod.snd : graphFactor K ι κ ⨯ T ⟶ T).left ⁻¹ᵁ iT.opensRange) (y := y) hyT
  have hrange : Set.range (j ≫ (prod.snd : graphFactor K ι κ ⨯ T ⟶ T).left) ⊆ Set.range iT := by
    rintro _ ⟨q, rfl⟩
    exact hjsub ⟨q, rfl⟩
  obtain ⟨τ, hτ⟩ := Spec.map_surjective (IsOpenImmersion.lift iT _ hrange)
  have hτi : Spec.map τ ≫ iT = j ≫ (prod.snd : graphFactor K ι κ ⨯ T ⟶ T).left := by
    rw [hτ]
    exact IsOpenImmersion.lift_fac _ _ _
  have hτK : CommRingCat.ofHom (algebraMap K BT) ≫ τ = CommRingCat.ofHom (algebraMap K B) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← hiT, ← Category.assoc, hτi, Category.assoc, Over.w, hj]
  let τ' : BT →ₐ[K] B := { τ.hom with
    commutes' := fun r => congrArg (fun t : CommRingCat.of K ⟶ CommRingCat.of B => t.hom r) hτK }
  have hLj : IsPointOf ((j ≫ (prod.snd : graphFactor K ι κ ⨯ T ⟶ T).left) ≫ h.left)
      (LinearMap.ker (L.map τ').mulVecLin) := by
    rw [← hτi, Category.assoc]
    exact hL'.map_ker hLL τ'
  have hLB : L.map τ' * L'.map τ' = 1 := by
    rw [← Matrix.map_mul, hLL, Matrix.map_one _ (map_zero τ') (map_one τ')]
  obtain ⟨U, hU⟩ := G.exists_image_mul_eq_one hLB
  refine ⟨B, inferInstance, inferInstance, j, Fin e ⊕ Fin (c - Fintype.card ι), inferInstance,
    inferInstance, G.image (L.map τ'), U, inferInstance, hjy, hU, ?_, ?_⟩
  · rw [← G.relationImage_ker]
    exact isPointOf_map_imageHom h hGj hLj
  intro C _ _ I hI θ W hW
  let q := Ideal.Quotient.mk I
  have : IsLocalHom q := isLocalHom_quotient_mk hI
  obtain ⟨ζ, hζ⟩ := Algebra.FormallySmooth.comp_surjective K BT I hI (θ.comp τ')
  obtain ⟨S₀, hS₀⟩ := exists_matrix_map_eq (q := q) Ideal.Quotient.mk_surjective
    (G.map θ.toRingHom).source
  obtain ⟨T₀, hT₀⟩ := exists_matrix_map_eq (q := q) Ideal.Quotient.mk_surjective
    (G.map θ.toRingHom).target
  obtain ⟨G₀, hs, ht, hl, hr⟩ :=
    GraphMatrix.exists_of_map (q := q) Ideal.Quotient.mk_surjective _ hS₀ hT₀
  have hζ' : (L.map ζ).map q = (L.map τ').map θ := by
    rw [Matrix.map_map, Matrix.map_map]
    exact congrArg L.map (funext fun r => AlgHom.congr_fun hζ r)
  have hLC : L.map ζ * L'.map ζ = 1 := by
    rw [← Matrix.map_mul, hLL, Matrix.map_one _ (map_zero ζ) (map_one ζ)]
  have hW' : W.map q = (G₀.image (L.map ζ)).map q := by
    refine hW.trans ?_
    rw [← GraphMatrix.map_image G₀ (L.map ζ) q]
    refine (GraphMatrix.map_image G (L.map τ') θ.toRingHom).symm.trans ?_
    simp only [GraphMatrix.image]
    show Matrix.fromRows ((L.map τ').map θ * (G.leftInv.map θ * G.target.map θ))
        (G.rest.map θ * G.target.map θ) =
      Matrix.fromRows ((L.map ζ).map q * (G₀.leftInv.map q * G₀.target.map q))
        (G₀.rest.map q * G₀.target.map q)
    rw [hζ', hl, hr, ht, hT₀]
    rfl
  obtain ⟨G₁, hG₁, hG₁W⟩ := G₀.exists_image_eq q hLC W hW'
  obtain ⟨z₁, hz₁⟩ := exists_graphFactor_point (K := K) G₁
  let z₂ : Spec (CommRingCat.of C) ⟶ T.left := Spec.map (CommRingCat.ofHom ζ.toRingHom) ≫ iT
  have hz₂ : IsPointOf (z₂ ≫ h.left) (LinearMap.ker (L.map ζ).mulVecLin) := by
    rw [Category.assoc]
    exact hL'.map_ker hLL ζ
  obtain ⟨z, hz1, hz2⟩ := exists_prod_point (X := graphFactor K ι κ) (Y := T) z₁ z₂
    (((comp_left_comp_hom _ z₁).symm.trans hz₁.comp_hom).trans
      ((comp_left_comp_hom _ z₂).symm.trans hz₂.comp_hom).symm)
  refine ⟨z, prod_left_hom_ext ?_ ?_, ?_⟩
  · have := isOpenImmersion_graphFactorι K ι κ
    rw [← cancel_mono (graphFactorι K ι κ).left, Category.assoc _ z, hz1]
    have h₁ := hz₁.map_ker G₁.matrix_mul_eq_one (Ideal.Quotient.mkₐ K I)
    have h₂ := hGj.map_ker G.matrix_mul_eq_one θ
    have hm : G₁.matrix.map (Ideal.Quotient.mkₐ K I) = G.matrix.map θ := by
      refine hG₁.trans ?_
      rw [← GraphMatrix.map_matrix]
      refine Eq.trans ?_ (GraphMatrix.map_matrix G θ.toRingHom)
      show Matrix.fromCols (G₀.source.map q) (G₀.target.map q) = _
      rw [hs, ht, hS₀, hT₀]
      rfl
    rw [hm] at h₁
    simp only [Category.assoc] at h₁ h₂ ⊢
    exact h₁.unique h₂
  · rw [Category.assoc, hz2, Category.assoc, ← hτi]
    have e : CommRingCat.ofHom ζ.toRingHom ≫ CommRingCat.ofHom q =
        τ ≫ CommRingCat.ofHom θ.toRingHom :=
      CommRingCat.hom_ext (RingHom.ext fun r => AlgHom.congr_fun hζ r)
    rw [← Category.assoc, ← Category.assoc (Spec.map _) (Spec.map τ), ← Spec.map_comp,
      ← Spec.map_comp, e]
  · rw [← hG₁W, ← G₁.relationImage_ker]
    exact isPointOf_map_imageHom h (hz1.symm ▸ hz₁) (hz2.symm ▸ hz₂)

/-- **The composition of graphs is smooth.** -/
theorem smooth_compHom : Smooth (compHom K ι κ ν).left := by
  classical
  have hX := smooth_prod_hom (smooth_graphFactor K κ ν) (smooth_graphFactor K ι κ)
  have := isOpenImmersion_graphFactorι K ι ν
  suffices hs : Smooth (compHom K ι κ ν ≫ graphFactorι K ι ν).left by
    have hpb : IsPullback (𝟙 _) (compHom K ι κ ν).left
        (compHom K ι κ ν ≫ graphFactorι K ι ν).left (graphFactorι K ι ν).left :=
      IsPullback.of_isLimit' ⟨by rw [Category.id_comp, Over.comp_left]⟩
        (PullbackCone.IsLimit.mk _ (fun s => s.fst) (fun s => Category.comp_id _)
          (fun s => by
            rw [← cancel_mono (graphFactorι K ι ν).left, Category.assoc, ← Over.comp_left,
              s.condition])
          fun s m h1 _ => (Category.comp_id m).symm.trans h1)
    exact MorphismProperty.of_isPullback (P := @Smooth.{u}) hpb hs
  refine smooth_of_exists_matrix_lift (compHom K ι κ ν ≫ graphFactorι K ι ν) fun y => ?_
  obtain ⟨A, x, _, ⟨p, hp⟩, _, N', N, hN', hN⟩ :=
    exists_nhd_isPointOf (prod.fst ≫ graphFactorι K κ ν) (prod.snd ≫ graphFactorι K ι κ) y
  obtain ⟨d', d, hd⟩ := exists_away_graphMatrices
    (z' := x ≫ (prod.fst : graphFactor K κ ν ⨯ graphFactor K ι κ ⟶ _).left)
    (z := x ≫ (prod.snd : graphFactor K κ ν ⨯ graphFactor K ι κ ⟶ _).left)
    (by rwa [Category.assoc]) (by rwa [Category.assoc])
  obtain ⟨g, hg, G', G, hG', hG⟩ := hd p
  let B := Localization.Away g
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B))) :=
    IsOpenImmersion.of_isLocalization g
  let j := Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ x
  have hj₁ : IsPointOf (j ≫ (prod.fst ≫ graphFactorι K κ ν).left)
      (LinearMap.ker G'.matrix.mulVecLin) := by
    have := hN'.map B
    rwa [hG', ← Category.assoc] at this
  have hj₂ : IsPointOf (j ≫ (prod.snd ≫ graphFactorι K ι κ).left)
      (LinearMap.ker G.matrix.mulVecLin) := by
    have := hN.map B
    rwa [hG, ← Category.assoc] at this
  have hjy : y ∈ Set.range j := by
    obtain ⟨p₁, hp₁⟩ := exists_comap_eq p hg
    exact ⟨p₁, (congrArg x hp₁).trans hp⟩
  refine ⟨B, inferInstance, inferInstance, j, Fin d ⊕ Fin (d' - Fintype.card κ), inferInstance,
    inferInstance, (G'.comp G).matrix, _, inferInstance, hjy, (G'.comp G).matrix_mul_eq_one,
    ?_, ?_⟩
  · rw [← G'.relationComp_ker G]
    exact isPointOf_compHom hj₁ hj₂
  intro C _ _ I hI θ W hW
  let q := Ideal.Quotient.mk I
  have : IsLocalHom q := isLocalHom_quotient_mk hI
  have lift : ∀ {α β : Type u} [Fintype α] [Fintype β] [DecidableEq α] {m r : Type} [Fintype m]
      [DecidableEq m] [Fintype r] [DecidableEq r] (G : GraphMatrix B α β m r),
      ∃ G₀ : GraphMatrix C α β m r, G₀.source.map q = G.source.map θ ∧
        G₀.target.map q = G.target.map θ ∧ G₀.leftInv.map q = G.leftInv.map θ ∧
        G₀.rest.map q = G.rest.map θ := by
    intro α β _ _ _ m r _ _ _ _ G
    obtain ⟨S₀, hS₀⟩ := exists_matrix_map_eq (q := q) Ideal.Quotient.mk_surjective
      (G.map θ.toRingHom).source
    obtain ⟨T₀, hT₀⟩ := exists_matrix_map_eq (q := q) Ideal.Quotient.mk_surjective
      (G.map θ.toRingHom).target
    obtain ⟨G₀, hs, ht, hl, hr⟩ :=
      GraphMatrix.exists_of_map (q := q) Ideal.Quotient.mk_surjective _ hS₀ hT₀
    exact ⟨G₀, by rw [hs, hS₀]; rfl, by rw [ht, hT₀]; rfl, hl, hr⟩
  obtain ⟨G₀', s', t', l', r'⟩ := lift G'
  obtain ⟨G₀, s, t, -, -⟩ := lift G
  have hW' : W.map q = (G₀'.comp G₀).matrix.map q := by
    refine hW.trans ?_
    rw [← GraphMatrix.map_comp_matrix G₀' G₀ q]
    refine (GraphMatrix.map_comp_matrix G' G θ.toRingHom).symm.trans ?_
    show Matrix.fromCols (Matrix.fromRows (G.source.map θ) 0)
        (Matrix.fromRows (G.target.map θ * G'.leftInv.map θ) (G'.rest.map θ) * G'.target.map θ) =
      Matrix.fromCols (Matrix.fromRows (G₀.source.map q) 0)
        (Matrix.fromRows (G₀.target.map q * G₀'.leftInv.map q) (G₀'.rest.map q) *
          G₀'.target.map q)
    rw [s, t, t', l', r']
  obtain ⟨G₁', G₁, h₁', h₁, hker⟩ :=
    GraphMatrix.exists_comp_eq (q := q) Ideal.Quotient.mk_surjective G₀' G₀ W hW'
  obtain ⟨z₁', hz₁'⟩ := exists_graphFactor_point (K := K) G₁'
  obtain ⟨z₁, hz₁⟩ := exists_graphFactor_point (K := K) G₁
  obtain ⟨z, hz1, hz2⟩ := exists_prod_point (X := graphFactor K κ ν) (Y := graphFactor K ι κ)
    z₁' z₁ (((comp_left_comp_hom _ z₁').symm.trans hz₁'.comp_hom).trans
      ((comp_left_comp_hom _ z₁).symm.trans hz₁.comp_hom).symm)
  have m' : G₁'.matrix.map (Ideal.Quotient.mkₐ K I) = G'.matrix.map θ := by
    refine h₁'.trans ?_
    rw [← GraphMatrix.map_matrix]
    refine Eq.trans ?_ (GraphMatrix.map_matrix G' θ.toRingHom)
    show Matrix.fromCols (G₀'.source.map q) (G₀'.target.map q) = _
    rw [s', t']
    rfl
  have m : G₁.matrix.map (Ideal.Quotient.mkₐ K I) = G.matrix.map θ := by
    refine h₁.trans ?_
    rw [← GraphMatrix.map_matrix]
    refine Eq.trans ?_ (GraphMatrix.map_matrix G θ.toRingHom)
    show Matrix.fromCols (G₀.source.map q) (G₀.target.map q) = _
    rw [s, t]
    rfl
  refine ⟨z, prod_left_hom_ext ?_ ?_, ?_⟩
  · have := isOpenImmersion_graphFactorι K κ ν
    rw [← cancel_mono (graphFactorι K κ ν).left, Category.assoc _ z, hz1]
    have h₁ := hz₁'.map_ker G₁'.matrix_mul_eq_one (Ideal.Quotient.mkₐ K I)
    have h₂ := hj₁.map_ker G'.matrix_mul_eq_one θ
    rw [m'] at h₁
    simp only [Category.assoc, Over.comp_left] at h₁ h₂ ⊢
    exact h₁.unique h₂
  · have := isOpenImmersion_graphFactorι K ι κ
    rw [← cancel_mono (graphFactorι K ι κ).left, Category.assoc _ z, hz2]
    have h₁ := hz₁.map_ker G₁.matrix_mul_eq_one (Ideal.Quotient.mkₐ K I)
    have h₂ := hj₂.map_ker G.matrix_mul_eq_one θ
    rw [m] at h₁
    simp only [Category.assoc, Over.comp_left] at h₁ h₂ ⊢
    exact h₁.unique h₂
  · rw [← hker, ← G₁'.relationComp_ker G₁]
    refine isPointOf_compHom ?_ ?_
    · rw [Over.comp_left, ← Category.assoc, hz1]
      exact hz₁'
    · rw [Over.comp_left, ← Category.assoc, hz2]
      exact hz₁

end SatakePackage.LanglandsSatake
