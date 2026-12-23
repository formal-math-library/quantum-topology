import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.SliceData
import Canon.Lemmas.DerivedGeometry.BaseChange.Proofs.BundleComonad
import Canon.Lemmas.DerivedGeometry.BaseChange.Proofs.LocallyProduct
import Canon.Lemmas.DerivedGeometry.IndProper.PointwiseEquivalences
import Canon.Lemmas.InfinityCat.ConservativeHo
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.Relative.Affine
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.Relative.BaseChange
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.Relative.Detection
import Canon.Lemmas.LanglandsTheory.Tori.Relative.Correspondence
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.AffineOverPerfect
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.Products

/-!
# Conservative pullbacks on products

If pullback of sheaves along `q : Y ⟶ T` detects isomorphisms, so does pullback along
`D × Y ⟶ D × T` for every prestack `D`: over an affine `D` the projections to `T` and `Y` are
affine, so pushforward along them detects isomorphisms and commutes with pullback along `q`.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3, 2.2.

## Main results

* `SatakeTheory.CoarseFunctor.reflectsIsomorphisms_sheafPullback_prodMap`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory DerivedGeometry DerivedGeometry.Prestack
open LanglandsTheory LanglandsSpectral

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {Y T : Prestack k}

/-- Pushforward from a product with a perfect stack to the other factor is pointwise. -/
theorem hasPointwisePushforward_prodSnd [Quasicategory (DGAlgebra k)]
    (hq : IsCoCartesianFamily (moduleFamilyProj k)) (hY : IsPerfectArtinStack Y) (T : Prestack k) :
    HasPointwisePushforward (prod.snd Y T) := by
  obtain ⟨G, adj, hG⟩ := exists_pushforward_toPoint hq Y hY.2.1 hY.2.2
  exact hasPointwisePushforward_of_isSliceProduct hq (IsSliceProduct.of_isPullback_toPoint
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp)
      (isPullback_points_prodSnd Y T).flip Y.property)
    (isPullback_dgPointsMap_of_points (t := prod.fst Y T) (b := toPoint Y) (s := toPoint T)
      (isPullback_points_prodFst Y T) (toPoint_ext _ _))) adj hG

/-- An arrow bijective on maps out of all sheaves pulled back along an affine left fibration is
invertible. -/
theorem isIso_of_bijective_sheafPullback [Quasicategory (DGAlgebra k)]
    (hq : IsCoCartesianFamily (moduleFamilyProj k)) (j : Y ⟶ T)
    (hj : SSet.leftFibrations (dgPointsMap j)) (ha : IsAffineMorphism (dgPointsMap j))
    {M N : qcohHo.obj (op Y)} (f : M ⟶ N)
    (h : ∀ Z, Function.Bijective fun g : (sheafPullback j).obj Z ⟶ M => g ≫ f) : IsIso f := by
  have : Quasicategory (QCoh Y : SSet.{u + 1}) := (underlyingQCat (qcohMonoidal hq Y)).property
  have : Quasicategory (QCoh T : SSet.{u + 1}) := (underlyingQCat (qcohMonoidal hq T)).property
  obtain ⟨G, adj, -, hG⟩ := exists_adjunction_affine hq j hj ha
  let R : qcohHo.obj (op Y) ⥤ qcohHo.obj (op T) := HoCat.functor G
  let E : sheafPullback j ⊣ R := adj.homotopyCategoryAdjunction
  exact @LanglandsTheory.isIso_of_bijective_comp _ _ _ _ (sheafPullback j) R E
    hG.reflectsIsomorphisms_hoFunctor _ _ f h

/-- The case of an affine further factor and a left fibration. -/
theorem isIso_of_isIso_map_prodMap_affine {U : Prestack k}
    {y : (dgPoints U : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y) {g : Y ⟶ T}
    (hg : SSet.leftFibrations (dgPointsMap g)) [(sheafPullback g).ReflectsIsomorphisms]
    {M N : qcohHo.obj (op (prod U T))} (f : M ⟶ N)
    (hf : IsIso ((sheafPullback (prod.map (𝟙 U) g)).map f)) : IsIso f := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have w : prod.map (𝟙 U) g ≫ prod.snd U T = prod.snd U Y ≫ g := prod.map_snd _ _
  have sq := isPullback_dgPoints_of_bases (isPullback_points_prodSnd U T)
    (isPullback_points_prodSnd U Y) w ((prod.map_fst _ _).trans (Category.comp_id _))
  have hP := hasPointwisePushforward_prodSnd hq (isPerfectArtinStack_of_isStronglyInitial hy) T
  obtain ⟨M', ε, hε, hε'⟩ := exists_couniversal_pushed hP hg sq w M
  obtain ⟨N', δ, hδ, hδ'⟩ := exists_couniversal_pushed hP hg sq w N
  obtain ⟨f', hf' : (sheafPullback (prod.snd U T)).map f' ≫ δ = ε ≫ f⟩ := (hδ M').2 (ε ≫ f)
  have hn := CategoryTheory.Functor.congr_hom (sheafPullback_square w).symm f'
  dsimp at hn
  have : IsIso ((sheafPullback g).map f') := isIso_of_yoneda_map_bijective _ fun Z =>
    (Function.Bijective.of_comp_iff' (hδ' Z) _).1 (by
      refine (congrArg Function.Bijective (funext fun φ => ?_)).mp
        (((asIso ((sheafPullback (prod.map (𝟙 U) g)).map f)).homToEquiv).bijective.comp (hε' Z))
      simp only [Function.comp_apply, Iso.homToEquiv_apply, asIso_hom, Functor.map_comp,
        Category.assoc]
      rw [← Functor.map_comp, ← hf', Functor.map_comp, hn]
      simp)
  have : IsIso f' := isIso_of_reflects_iso f' (sheafPullback g)
  exact isIso_of_bijective_sheafPullback hq (prod.snd U T) (leftFibrations_dgPointsMap_prodSnd U T)
    (LanglandsTheory.isAffineMorphism_dgPointsMap_prodSnd hy T) f fun Z =>
      (Function.Bijective.of_comp_iff _ (hε Z)).1 (by
        refine (congrArg Function.Bijective (funext fun φ => ?_)).mp
          ((hδ Z).comp ((asIso f').homToEquiv (Z := Z)).bijective)
        simp [hf'])

/-- **Pullback along `D × Y ⟶ D × T` detects isomorphisms** if pullback along `Y ⟶ T` does. -/
theorem reflectsIsomorphisms_sheafPullback_prodMap (D : Prestack k) (q : Y ⟶ T)
    [(sheafPullback q).ReflectsIsomorphisms] :
    (sheafPullback (prod.map (𝟙 D) q)).ReflectsIsomorphisms where
  reflects {M N} f hf := by
    have := quasicategory_dgAlgebra k
    have := (isCoCartesianFamily_moduleFamilyProj k).1.1
    have := quasicategory_moduleFamily k
    -- a pointwise equivalence followed by a left fibration
    let g := pathReplacement.proj q
    let i := pathReplacement.incl q
    have hi : i ≫ g = q := pathReplacement.incl_proj q
    have hgi : sheafPullback g ⋙ sheafPullback i = sheafPullback q := by
      rw [← sheafPullback_comp, hi]
    have : (sheafPullback g).ReflectsIsomorphisms :=
      have : (sheafPullback g ⋙ sheafPullback i).ReflectsIsomorphisms := hgi ▸ inferInstance
      reflectsIsomorphisms_of_comp (sheafPullback g) (sheafPullback i)
    have : (sheafPullback (prod.map (𝟙 D) i)).IsEquivalence :=
      IsPointwiseEquivalence.isEquivalence_qcohHo_map_of_isPullback
        (isPointwiseEquivalence_of_section (pathReplacement.incl_snd q)
          (InfinityCat.pathFibreProduct.trivialFibrations_snd_id q.hom T.property))
        (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp)
          (isPullback_points_prodSnd D _).flip D.property)
        (isPullback_points_of_bases (isPullback_points_prodSnd D _) (isPullback_points_prodSnd D Y)
          (prod.map_snd (𝟙 D) i) ((prod.map_fst _ _).trans (Category.comp_id _)))
    have hf' : IsIso ((sheafPullback (prod.map (𝟙 D) g)).map f) := by
      refine @isIso_of_reflects_iso _ _ _ _ _ _ _ (sheafPullback (prod.map (𝟙 D) i)) ?_ _
      have e : sheafPullback (prod.map (𝟙 D) g) ⋙ sheafPullback (prod.map (𝟙 D) i) =
          sheafPullback (prod.map (𝟙 D) q) := by
        rw [← sheafPullback_comp, prodMap_comp_prodMap, hi, Category.comp_id]
      exact (congrArg (fun F : _ ⥤ _ => IsIso (F.map f)) e).mpr hf
    refine isIso_of_forall_sheafPullback_slice_prod f fun t => isIso_of_isIso_map_prodMap_affine
      (pointSlice.isStronglyInitial_identityDGPoint D t (isEquivalence_toAnimated k))
      (pathReplacement.leftFibrations_dgPoints q) _ ?_
    have e : sheafPullback (prod.map (pointSlice.toBase D t.1.1) (𝟙 T)) ⋙
        sheafPullback (prod.map (𝟙 _) g) = sheafPullback (prod.map (𝟙 D) g) ⋙
          sheafPullback (prod.map (pointSlice.toBase D t.1.1) (𝟙 _)) :=
      sheafPullback_square (by
        rw [prodMap_comp_prodMap, prodMap_comp_prodMap, Category.id_comp, Category.id_comp,
          Category.comp_id, Category.comp_id])
    refine (congrArg (fun F : _ ⥤ _ => IsIso (F.map f)) e).mpr ?_
    exact inferInstanceAs (IsIso ((sheafPullback _).map ((sheafPullback (prod.map (𝟙 D) g)).map f)))

end SatakeTheory.CoarseFunctor
