import Canon.CobordismLurie.AnyUniverse.Proofs.Small.Countable
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Compatible.Rows
import Canon.Lemmas.RefinedNotions.StrongArrows.Proofs.Algebras

/-!
# Existence of the composite algebras of strong arrows

The composite algebras in the categories of strong arrows are stable under restriction along maps
of shapes, under the maps of `Γ` and under the maps between the categories of strong arrows. So
their cores form a `Γ`-object in uple simplicial spaces.

## Main results

* `RefinedNotions.exists_isAlgArrowsEmbedding_of`
* `RefinedNotions.exists_isAlgArrowsEmbedding`: the case of `Rex_k`.
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory Opposite HigherCat InfinityCat
open HigherCat.Bridge
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace RefinedNotions

/-- A map that restricts to simplicial subsets restricts to their cores. -/
theorem image_range_core_le {X X' Y Y' : SSet.{u}} {A : X.Subcomplex} {A' : X'.Subcomplex}
    {i : X ⟶ Y} {i' : X' ⟶ Y'} {φ : X ⟶ X'} {ψ : Y ⟶ Y'} (h : Subcomplex.range (A.ι ≫ φ) ≤ A')
    (hi : φ ≫ i' = i ≫ ψ) : (Subcomplex.range ((core (A : SSet.{u})).ι ≫ A.ι ≫ i)).image ψ ≤
      Subcomplex.range ((core (A' : SSet.{u})).ι ≫ A'.ι ≫ i') := by
  have e : (core (A : SSet.{u})).ι ≫ A.ι ≫ i ≫ ψ =
      coreMap (Subcomplex.lift _ h) ≫ (core (A' : SSet.{u})).ι ≫ A'.ι ≫ i' := by
    rw [coreMap_ι_assoc, Subcomplex.lift_ι_assoc, Category.assoc, hi]
  rw [← Subcomplex.range_comp, Category.assoc, Category.assoc, e, Subcomplex.range_comp]
  exact Subcomplex.image_le_range _ _

section

variable {V V' : SSet.{u}} {q : V ⟶ NFin.{u}} {q' : V' ⟶ NFin.{u}} {n : ℕ} {k k' : SegalGamma}

/-- Restriction along maps of shapes keeps the composite algebras. -/
theorem image_algebraSpace_pre_le
    (h : PredStable (deltaPower.proj q n k) (DeltaAlg.IsComposite (deltaPower.proj q n k)))
    {I J : Fin n → SimplexCategory} (g : I ⟶ J) : (algebraSpace q n k J).image
      ((MonoidalClosed.pre ((NDelta.overFunctor.{u} n).map g)).app _) ≤ algebraSpace q n k I := by
  have hle := range_restrAlg_le h g
  rw [predAlg_isComposite, predAlg_isComposite] at hle
  exact image_range_core_le hle ((MonoidalClosed.pre _).naturality _).symm

/-- Maps between the powers that keep composite algebras keep their cores. -/
theorem image_algebraSpace_map_le
    {φ : (deltaPower q n k : SSet.{u}) ⟶ (deltaPower q' n k' : SSet.{u})}
    {ψ : (ihom (gammaUnder.{u}.obj (op k))).obj V ⊗ NDelta.{u} n ⟶
      (ihom (gammaUnder.{u}.obj (op k'))).obj V' ⊗ NDelta.{u} n}
    (hψ : φ ≫ (deltaPower q' n k').ι = (deltaPower q n k).ι ≫ ψ)
    (hφ : φ ≫ deltaPower.proj q' n k' = deltaPower.proj q n k)
    (h : ∀ I M, M ≫ deltaPower.proj q n k = NDelta.overProj.{u} I →
      DeltaAlg.IsComposite (deltaPower.proj q n k) I M →
        DeltaAlg.IsComposite (deltaPower.proj q' n k') I (M ≫ φ)) (I : Fin n → SimplexCategory) :
    (algebraSpace q n k I).image ((ihom _).map ψ) ≤ algebraSpace q' n k' I := by
  have hle := range_mapAlg_le φ hφ h I
  rw [predAlg_isComposite, predAlg_isComposite] at hle
  exact image_range_core_le hle (by rw [← Functor.map_comp, hψ, Functor.map_comp])

/-- Maps between the powers induced by a composite. -/
theorem deltaPowerPush_comp {V'' : SSet.{u}} {q'' : V'' ⟶ NFin.{u}} {F : V ⟶ V'} {G : V' ⟶ V''}
    {H : V ⟶ V''} (e : F ≫ G = H) (hF : F ≫ q' = q) (hG : G ≫ q'' = q') (hH : H ≫ q'' = q)
    (cF : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge q' (F.app _ e))
    (cG : ∀ e, IsCoCartesianEdge q' e → IsCoCartesianEdge q'' (G.app _ e))
    (cH : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge q'' (H.app _ e)) (n : ℕ)
    (k : SegalGamma) :
    deltaPowerPush hF cF n k ≫ deltaPowerPush hG cG n k = deltaPowerPush hH cH n k := by
  rw [← cancel_mono (deltaPower q'' n k).ι, Category.assoc, deltaPowerPush_ι,
    deltaPowerPush_ι_assoc, deltaPowerPush_ι, ← comp_whiskerRight, ← Functor.map_comp, e]

end

section

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}

/-- The values at the vertices commute with the restriction of strong arrows. -/
theorem lift_comp_strongEval {K L : SSet.{u}} {l l' : Fin m → SimplexCategory} (a : L ⟶ K)
    (f : l' ⟶ l) (v : L _⦋0⦌) :
    Subcomplex.lift _ (range_strongArrows_comp_le π a f) ≫ strongEval π L l' v =
      strongEval π K l (a.app _ v) := by
  have e : 𝒱.map (toZero l).op ≫ 𝒱.map f.op = 𝒱.map (toZero l').op := by
    rw [← 𝒱.map_comp, ← op_comp]
    exact congrArg (fun g => 𝒱.map (Quiver.Hom.op g)) (hom_zeroIndex_ext _ _)
  rw [← cancel_mono (𝒱.map (toZero l').op), Category.assoc, strongEval_comp_map,
    Subcomplex.lift_ι_assoc, ← e, strongEval_comp_map_assoc, Category.assoc, Category.assoc,
    map_evalVertex, ← Category.assoc ((MonoidalClosed.pre a).app _), SectionKan.pre_evalVertex]

/-- The transition maps of all maps to the powers of strong arrows. -/
theorem arrowsAmbient_obj_map (k : SegalGamma) {K K' : Fin (n + 1 + m) → SimplexCategory}
    (f : K ⟶ K') : ((arrowsAmbient π n).obj k).map f.op =
      (ihom (NDelta.over.{u} ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K')))).map
        ((ihom (gammaUnder.{u}.obj (op k))).map ((arrows π).map ((arrowIndex n m).map f).op) ▷
          NDelta.{u} n) ≫ (MonoidalClosed.pre ((NDelta.overFunctor.{u} n).map
            ((initFunctor n).map ((takeFunctor (n + 1) m).map f)))).app _ :=
  rfl

variable (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l : 𝒱.obj l ⟶ NFin.{u}))
  (hdeg : ∀ (l : Fin m → SimplexCategory) (e : (𝒱.obj (op (zeroIndex m))) _⦋1⦌),
    IsCoCartesianEdge (π.app (op (zeroIndex m))) e →
      IsCoCartesianEdge (π.app (op l)) ((𝒱.map (toZero l).op).app _ e))

include hπ hdeg

/-- The restriction of strong arrows keeps coCartesian edges. -/
theorem isCoCartesianEdge_arrows_map {a b : (SimplexCategory × (Fin m → SimplexCategory))ᵒᵖ}
    (f : a ⟶ b) (e : ((arrows π).obj a) _⦋1⦌) (he : IsCoCartesianEdge ((arrowsProj π).app a) e) :
    IsCoCartesianEdge ((arrowsProj π).app b) (((arrows π).map f).app _ e) := by
  have h := fun l => (hπ l).isCoCartesianFibration
  refine (isCoCartesianEdge_strongProj_iff h hdeg _).2 fun v => ?_
  have := (isCoCartesianEdge_strongProj_iff h hdeg _).1 he ((stdSimplex.{u}.map f.unop.1).app _ v)
  rwa [← lift_comp_strongEval _ f.unop.2] at this

variable (hc : IsCompatibleRows (nerve (DeltaCat.{u} 1)ᵒᵖ) π) (hn : 1 ≤ n)
  (hI : ∀ (I : Fin n → SimplexCategory) (ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I),
    IsCompatibleRows (nerve (DeltaN.ActCell ξ)ᵒᵖ) π)

include hc hn hI

/-- The restriction of strong arrows keeps composite algebras. -/
theorem isComposite_comp_deltaPowerPush_arrows_map
    {a b : (SimplexCategory × (Fin m → SimplexCategory))ᵒᵖ} (f : a ⟶ b)
    (hf : (arrows π).map f ≫ (arrowsProj π).app b = (arrowsProj π).app a) (k : SegalGamma)
    (I : Fin n → SimplexCategory)
    (M : NDelta.over.{u} I ⟶ (deltaPower ((arrowsProj π).app a) n k : SSet.{u}))
    (hM : DeltaAlg.IsComposite (deltaPower.proj ((arrowsProj π).app a) n k) I M) :
    DeltaAlg.IsComposite (deltaPower.proj ((arrowsProj π).app b) n k) I
      (M ≫ deltaPowerPush hf (isCoCartesianEdge_arrows_map hπ hdeg f) n k) := by
  refine (isComposite_strongProj_iff hπ hdeg hc (hI I) hn k _ _).2 fun v => ?_
  have := (isComposite_strongProj_iff hπ hdeg hc (hI I) hn k _ _).1 hM
    ((stdSimplex.{u}.map f.unop.1).app _ v)
  exact (congrArg (DeltaAlg.IsComposite _ I) ((congrArg (M ≫ ·) (deltaPowerPush_comp
    (lift_comp_strongEval _ f.unop.2 v) _ _ _ _ _ _ n k)).symm.trans
      (Category.assoc _ _ _).symm)).mp this

/-- **The composite algebras of strong arrows exist.** -/
theorem exists_isAlgArrowsEmbedding_of : ∃ (Z : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m))
    (κ : Z ⟶ arrowsAmbient π n), IsAlgArrowsEmbedding π κ := by
  have hq (a) : InfinityCat.IsSymmetricMonoidal ((arrowsProj π).app a) :=
    isSymmetricMonoidal_strongProj hπ hdeg _
  have hP (a) := exists_predStable_deltaPower (hq a) hn fun D r hr =>
    hasGoodRelativeTensorProducts_strongProj hπ hdeg hc _ hr
  let S (k : SegalGamma) (K : Fin (n + 1 + m) → SimplexCategory) :=
    algebraSpace ((arrowsProj π).app (op ((arrowIndex n m).obj K))) n k
      ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K))
  have h₁ (k : SegalGamma) {K K' : Fin (n + 1 + m) → SimplexCategory} (f : K ⟶ K') :
      (S k K').image (((arrowsAmbient π n).obj k).map f.op) ≤ S k K := by
    have hf : (arrows π).map ((arrowIndex n m).map f).op ≫ (arrowsProj π).app _ =
        (arrowsProj π).app _ := ((arrowsProj π).naturality _).trans (Category.comp_id _)
    rw [arrowsAmbient_obj_map]
    refine (Subcomplex.image_comp _ _ _).le.trans ((Subcomplex.image_monotone _
      (image_algebraSpace_map_le (deltaPowerPush_ι hf (isCoCartesianEdge_arrows_map hπ hdeg _) n k)
        (deltaPowerPush_proj _ _ n k) (fun I M _ hM =>
          isComposite_comp_deltaPowerPush_arrows_map hπ hdeg hc hn hI _ hf k I M hM) _)).trans ?_)
    exact image_algebraSpace_pre_le ((hP _).1 k) _
  have h₂ {k k' : SegalGamma} (g : k ⟶ k') (K : Fin (n + 1 + m) → SimplexCategory) :
      (S k K).image (((arrowsAmbient π n).map g).app (op K)) ≤ S k' K :=
    image_algebraSpace_map_le (deltaPowerMap_ι _ n g) (deltaPowerMap_proj _ n g)
      (fun I M hM => (hP _).2 g I M hM) _
  exact exists_functor_range_eq (arrowsAmbient π n) S h₁ h₂

end

section

open CobordismLurie.AnyUniverse

/-- The factorisations of a morphism from the corolla have countably many chains. -/
theorem small_nerve_actCell {n : ℕ} {I : Fin n → SimplexCategory}
    (ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I) (d : SimplexCategoryᵒᵖ) :
    Small.{w} ((nerve (DeltaN.ActCell ξ)ᵒᵖ).obj d) := by
  have : Countable (DeltaN.{u} n) := inferInstanceAs (Countable (ULift (Fin n → SimplexCategory)))
  have (X Y : DeltaN.{u} n) : Countable (X ⟶ Y) := inferInstanceAs (Countable (X.shape ⟶ Y.shape))
  have : Countable (DeltaN.ActCell ξ) := inferInstanceAs (Countable (Subtype _))
  have : Countable (DeltaN.ActCell ξ)ᵒᵖ := unop_injective.countable
  have (X Y : (DeltaN.ActCell ξ)ᵒᵖ) : Countable (X ⟶ Y) :=
    Function.Injective.countable (f := fun f => f.unop.1) fun _ _ h =>
      Quiver.Hom.unop_inj (Subtype.ext h)
  have := InfinityCat.countable_nerve_obj (C := (DeltaN.ActCell ξ)ᵒᵖ) d
  exact Countable.toSmall _

end

open ComparisonTheorems.TCPresentation in
/-- The composite algebras of strong arrows in `Rex_k` exist, for every commutative ring `k`. -/
theorem exists_isAlgArrowsEmbedding (k : Type w) [CommRing k] :
    ∃ (Z : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1))
      (κ : Z ⟶ arrowsAmbient (rexProj k) 1), IsAlgArrowsEmbedding (rexProj k) κ :=
  exists_isAlgArrowsEmbedding_of (RexOp.isSymmetricMonoidal_rowsProj k)
    (fun _ e he => RexOp.isCoCartesianEdge_rows_map _ e he)
    (isCompatibleRows_rexProj_realizations k) le_rfl
    fun _ ξ => isCompatibleRows_rexProj k (small_nerve_actCell ξ)

end RefinedNotions
