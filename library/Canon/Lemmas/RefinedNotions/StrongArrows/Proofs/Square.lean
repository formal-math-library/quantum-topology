import Canon.Lemmas.RefinedNotions.StrongArrows.Proofs.Levels

/-!
# The algebras of strong arrows as a pullback

## Main results

* `RefinedNotions.exists_isPullback_compositeAlg`: the algebras of strong arrows of shape `(K, l)` are
  the diagrams of shape `K` in the algebras of the row `l` with algebras of the row at `(0, …, 0)`
  at the vertices.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite HigherCat HigherCat.Bridge InfinityCat
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open CartesianMonoidalCategory (fst snd lift)
open ComparisonTheorems.TCPresentation.StrongArrows

namespace RefinedNotions

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {K T : SSet.{u}} {l : Fin m → SimplexCategory}
  {k : SegalGamma} {I : Fin n → SimplexCategory}

/-- The algebras of a row lie over the base. -/
private theorem uncurry_comp_rowMaps (G : T ⟶ (rowAlg π n k I l : SSet.{u})) :
    MonoidalClosed.uncurry (G ≫ rowMaps π n k I l) ≫ snd _ _ =
      fst _ _ ≫ NDelta.overProj.{u} I := by
  have h : Subcomplex.range (G ≫ (rowAlg π n k I l).ι) ≤
      fibre ((ihom (NDelta.over.{u} I)).map (deltaPower.proj (π.app (op l)) n k))
        (homVertexEquiv _ _ (NDelta.overProj.{u} I)) := by
    rintro Δ _ ⟨x, rfl⟩
    exact (G.app Δ x).2.1.1
  refine (MonoidalClosed.uncurry_natural_right _ _).symm.trans ?_
  refine Eq.trans (congrArg MonoidalClosed.uncurry ?_) (MonoidalClosed.uncurry_curry _)
  refine Eq.trans ?_ (HigherCat.const_homVertexEquiv _)
  have e := congrArg (Subcomplex.lift _ h ≫ ·) (fibre_ι_comp
    ((ihom (NDelta.over.{u} I)).map (deltaPower.proj (π.app (op l)) n k))
      (homVertexEquiv _ _ (NDelta.overProj.{u} I)))
  refine Eq.trans ?_ (e.trans (comp_const _ _))
  refine Eq.trans ?_ ((congrArg (· ≫ _) (Subcomplex.lift_ι _ h)).symm.trans (Category.assoc _ _ _))
  simp only [Category.assoc, deltaPower.proj, Functor.map_comp]

/-- Diagrams in the algebras of a row, with given algebras at the vertices, as families of strong
arrows. -/
theorem exists_total_strongArrows {s : (rowAlg π n k I (zeroIndex m) : SSet.{u}) ⟶
      (rowAlg π n k I l : SSet.{u})}
    (hs : s ≫ rowMaps π n k I l = rowMaps π n k I (zeroIndex m) ≫ (ihom (NDelta.over.{u} I)).map
      ((ihom _).map (𝒱.map (toZero l).op) ▷ NDelta.{u} n))
    (y : K ⊗ T ⟶ (rowAlg π n k I l : SSet.{u}))
    (x : K _⦋0⦌ → (T ⟶ (rowAlg π n k I (zeroIndex m) : SSet.{u})))
    (h : ∀ v, x v ≫ s = lift (SSet.const v) (𝟙 T) ≫ y) :
    ∃ F : _ ⊗ (_ ⊗ T) ⟶ (strongArrows π K l : SSet.{u}),
      (reorder K _ _ T).hom ≫ MonoidalClosed.uncurry (F ≫ (strongArrows π K l).ι) =
        total (y ≫ rowMaps π n k I l) ∧
      ∀ v, F ≫ strongEval π K l v = total (x v ≫ rowMaps π n k I (zeroIndex m)) := by
  let w := gammaUnder.{u}.obj (op k) ◁ (fst (NDelta.over.{u} I) T ≫ NDelta.overProj.{u} I) ≫
    gammaBase.{u} n k
  let g := MonoidalClosed.curry ((reorder K _ _ T).inv ≫ total (y ≫ rowMaps π n k I l))
  have hg : g ≫ (ihom K).map (π.app (op l)) = w ≫ MonoidalClosed.curry (snd K NFin.{u}) := by
    refine (MonoidalClosed.curry_natural_right _ _).symm.trans ?_
    refine Eq.trans ?_ (MonoidalClosed.curry_natural_left _ _)
    refine congrArg MonoidalClosed.curry ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (total_comp_rowMaps y)).trans ?_))
    refine Eq.trans ?_ (CartesianMonoidalCategory.whiskerLeft_snd _ _).symm
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) (by cat_disch)
  have he (v : K _⦋0⦌) : g ≫ evalVertex _ v =
      total (x v ≫ rowMaps π n k I (zeroIndex m)) ≫ 𝒱.map (toZero l).op := by
    rw [← total_comp_map, Category.assoc, ← hs, ← Category.assoc, h, Category.assoc, total_comp,
      comp_evalVertex, MonoidalClosed.uncurry_curry, ← Category.assoc]
    exact congrArg (· ≫ _) (by cat_disch)
  obtain ⟨F, hF, hFe⟩ := exists_strongHom hg he
  refine ⟨F, ?_, hFe⟩
  rw [hF, MonoidalClosed.uncurry_curry, Iso.hom_inv_id_assoc]

variable
  (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l : 𝒱.obj l ⟶ NFin.{u}))
  (hdeg : ∀ (l : Fin m → SimplexCategory) (e : (𝒱.obj (op (zeroIndex m))) _⦋1⦌),
    IsCoCartesianEdge (π.app (op (zeroIndex m))) e →
      IsCoCartesianEdge (π.app (op l)) ((𝒱.map (toZero l).op).app _ e))
  (hc : IsCompatibleRows (nerve (DeltaCat.{u} 1)ᵒᵖ) π)
  (hI : ∀ ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I, IsCompatibleRows (nerve (DeltaN.ActCell ξ)ᵒᵖ) π)
  (hn : 1 ≤ n) (v₀ : K _⦋0⦌)

include hc hI hn

/-- Diagrams in the algebras of a row, with given algebras at the vertices, as algebras of strong
arrows. -/
theorem exists_hom_strongArrows (y : K ⊗ T ⟶ (rowAlg π n k I l : SSet.{u}))
    (x : K _⦋0⦌ → (T ⟶ (rowAlg π n k I (zeroIndex m) : SSet.{u})))
    (h : ∀ v, x v ≫ rowAlgShift k I hπ hdeg (toZero l) = lift (SSet.const v) (𝟙 T) ≫ y) :
    ∃ G : T ⟶ (compositeAlg (deltaPower.proj (strongProj π K l v₀) n k) I : SSet.{u}),
      exchanged (G ≫ algMaps (strongProj π K l v₀) n k I ≫
        (ihom _).map ((ihom _).map (strongArrows π K l).ι ▷ _)) = y ≫ rowMaps π n k I l ∧
      ∀ v, G ≫ algMaps (strongProj π K l v₀) n k I ≫
        (ihom _).map ((ihom _).map (strongEval π K l v) ▷ _) =
          x v ≫ rowMaps π n k I (zeroIndex m) := by
  obtain ⟨F, hF, hFe⟩ := exists_total_strongArrows (rowAlgShift_incl k I hπ hdeg (toZero l)) y x h
  let g := ofTotal F (fst _ _ ≫ NDelta.overProj.{u} I)
  have hg (v : K _⦋0⦌) : g ≫ (ihom _).map ((ihom _).map (strongEval π K l v) ▷ _) =
      x v ≫ rowMaps π n k I (zeroIndex m) := hom_ext_total
    (by rw [total_comp_map, total_ofTotal, hFe])
    (by rw [uncurry_comp_map_snd, uncurry_ofTotal_snd, uncurry_comp_rowMaps])
  obtain ⟨G, hG⟩ := exists_hom_compositeAlg (q := strongProj π K l v₀) g
    (by
      rw [total_ofTotal]
      refine (congrArg (F ≫ ·) (strongEval_over v₀ v₀).symm).trans ?_
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hFe v₀)).trans ?_)
      exact total_comp_rowMaps (x v₀))
    (uncurry_ofTotal_snd _ _) fun t =>
      exists_isComposite_of_values hπ hdeg hc hI hn v₀ _ fun v => by
        obtain ⟨c, hc, e⟩ := exists_isComposite (q := π.app (op (zeroIndex m)))
          ⟨_, (rowAlg_zeroIndex π n k I).le _ ((x v).app _ t).2⟩
        exact ⟨c, hc, e.trans ((congrArg (fun φ => (homVertexEquiv _ _).symm (φ.app _ t))
          (hg v).symm).trans (homVertexEquiv_symm_ihom_map _ _))⟩
  refine ⟨G, hom_ext_total ?_ ?_, fun v => by rw [← Category.assoc, hG, hg]⟩
  · rw [total_exchanged, ← Category.assoc, hG, total_comp_map, total_ofTotal, hF]
  · rw [uncurry_exchanged_snd, ← Category.assoc G, hG, uncurry_comp_map_snd, uncurry_ofTotal_snd,
      uncurry_comp_rowMaps, CartesianMonoidalCategory.whiskerLeft_fst_assoc]

/-- **The algebras of strong arrows** of shape `(K, l)` are the diagrams of shape `K` in the
algebras of the row `l` with algebras of the row at `(0, …, 0)` at the vertices. -/
theorem exists_isPullback_compositeAlg :
    ∃ (a : (compositeAlg (deltaPower.proj (strongProj π K l v₀) n k) I : SSet.{u}) ⟶
        (ihom (vertexPart K : SSet.{u})).obj (rowAlg π n k I (zeroIndex m) : SSet.{u}))
      (b : (compositeAlg (deltaPower.proj (strongProj π K l v₀) n k) I : SSet.{u}) ⟶
        (ihom K).obj (rowAlg π n k I l : SSet.{u})),
      MonoidalClosed.uncurry b ≫ rowMaps π n k I l =
        exchanged (algMaps (strongProj π K l v₀) n k I ≫
          (ihom _).map ((ihom _).map (strongArrows π K l).ι ▷ _)) ∧
      IsPullback a b ((ihom _).map (rowAlgShift k I hπ hdeg (toZero l)))
        ((MonoidalClosed.pre (vertexPart K).ι).app _) := by
  have hm (l) : Mono (rowMaps π n k I l) := mono_comp _ _
  have : Mono (algMaps (strongProj π K l v₀) n k I) := mono_comp _ _
  choose a ha using exists_value (k := k) (l := l) hπ hdeg hc hI hn v₀
  obtain ⟨b, hb⟩ := exists_chains (k := k) (l := l) hπ hdeg hc hI hn v₀
  refine ⟨vertexFamily a, MonoidalClosed.curry b, by rwa [MonoidalClosed.uncurry_curry],
    IsPullback.mk' (vertexPart_hom_ext fun v => ?_) (fun T t t' _ h => ?_) fun T x y h => ?_⟩
  · rw [Category.assoc, map_evalVertex, ← Category.assoc, vertexFamily_evalVertex, Category.assoc,
      pre_vertexPart_evalVertex, comp_evalVertex, MonoidalClosed.uncurry_curry]
    exact (cancel_mono (rowMaps π n k I l)).1 ((value_shift hπ hdeg v₀ v (ha v)).trans
      ((congrArg (_ ≫ ·) hb.symm).trans (Category.assoc _ _ _).symm))
  · have e (t : T ⟶ _) : (reorder K _ _ T).hom ≫ MonoidalClosed.uncurry
        (total (t ≫ algMaps (strongProj π K l v₀) n k I) ≫ (strongArrows π K l).ι) =
          total ((K ◁ t ≫ b) ≫ rowMaps π n k I l) := by
      refine Eq.trans ?_ (congrArg total ((congrArg (K ◁ t ≫ ·) hb).trans
        (exchanged_comp _ _).symm)).symm
      rw [total_exchanged, ← total_comp_map]
      exact congrArg (fun φ => _ ≫ MonoidalClosed.uncurry (total φ)) (Category.assoc _ _ _)
    have h' : K ◁ t ≫ b = K ◁ t' ≫ b := by
      refine MonoidalClosed.curry_injective ?_
      rwa [MonoidalClosed.curry_natural_left, MonoidalClosed.curry_natural_left]
    have e' := (cancel_epi (reorder K _ _ T).hom).1 ((e t).trans ((congrArg
      (fun φ => total (φ ≫ rowMaps π n k I l)) h').trans (e t').symm))
    refine (cancel_mono (algMaps (strongProj π K l v₀) n k I)).1 (hom_ext_total
      ((cancel_mono (strongArrows π K l).ι).1 (MonoidalClosed.uncurry_injective e')) ?_)
    rw [uncurry_comp_algMaps_snd, uncurry_comp_algMaps_snd]
  · obtain ⟨G, hG, hGv⟩ := exists_hom_strongArrows hπ hdeg hc hI hn v₀ (MonoidalClosed.uncurry y)
      (fun v => x ≫ evalVertex _ (vertexIn v)) fun v => by
        rw [Category.assoc, ← map_evalVertex, ← Category.assoc, h, Category.assoc,
          pre_vertexPart_evalVertex, comp_evalVertex]
    refine ⟨G, vertexPart_hom_ext fun v => ?_, MonoidalClosed.uncurry_injective ?_⟩
    · rw [Category.assoc, vertexFamily_evalVertex]
      exact (cancel_mono (rowMaps π n k I (zeroIndex m))).1 ((Category.assoc _ _ _).trans
        ((congrArg (G ≫ ·) (ha v)).trans (hGv v)))
    · rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
      exact (cancel_mono (rowMaps π n k I l)).1 ((Category.assoc _ _ _).trans
        ((congrArg (K ◁ G ≫ ·) hb).trans ((exchanged_comp _ _).symm.trans hG)))

end RefinedNotions
