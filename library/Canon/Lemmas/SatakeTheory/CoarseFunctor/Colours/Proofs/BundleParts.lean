import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ConnectiveBaseChange
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.BundleClasses
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.PartRestriction
import Canon.Lemmas.SatakeTheory.Tori.Characters.CouniversalFamilies
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.EvaluationFibres

/-!
# Parts of pushforwards from an affine

Let `M` be the pushforward of a module `N` along a map from an affine `S` to a stack `Y` with affine
diagonal, and `E` the sheaf on `T` of the maps from a vector bundle `O` on `Y × T` to `M`.  Then `E`
is the sheaf of the maps from a vector bundle on `S × T` to `N`, and likewise on every part of `T`.

## Main results

* `SatakeTheory.CoarseFunctor.exists_couniversal_bundle`: these sheaves.
* `SatakeTheory.CoarseFunctor.exists_couniversal_restrictToTuple`: parts of a pushforward along the
  restriction of local systems to tuples.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, 3.10.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  AlgebraicGeometry LanglandsStatement LanglandsSpectral SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k]

/-- **Maps from a vector bundle to a pushforward** from an affine, on a part of the base. -/
theorem exists_couniversal_bundle {S Y T D : Prestack k} {w : (dgPoints S : SSet.{u + 1}) _⦋0⦌}
    (hw : IsStronglyInitial w) (hY : HasAffineDiagonal Y.proj) {f : S ⟶ Y} {M : qcohHo.obj (op Y)}
    {N : qcohHo.obj (op S)} (u : (sheafPullback f).obj M ⟶ N)
    (hu : ∀ Z, Function.Bijective fun g : Z ⟶ M => (sheafPullback f).map g ≫ u)
    {c : SheafClasses (prod Y T)} (hc : c ∈ bundleClasses (prod Y T)) {E : qcohHo.obj (op T)}
    (e : (sheafPullback (prod.snd Y T) ⋙ tensorClass c).obj E ⟶
      (sheafPullback (prod.fst Y T)).obj M)
    (he : ∀ Z, Function.Bijective fun g : Z ⟶ E =>
      (sheafPullback (prod.snd Y T) ⋙ tensorClass c).map g ≫ e)
    {s : D ⟶ T} (hs : SSet.leftFibrations s.hom.left) :
    ∃ c' ∈ bundleClasses (prod S D), ∃ e' : (sheafPullback (prod.snd S D) ⋙ tensorClass c').obj
        ((sheafPullback s).obj E) ⟶ (sheafPullback (prod.fst S D)).obj N,
      ∀ Z, Function.Bijective fun g : Z ⟶ (sheafPullback s).obj E =>
        (sheafPullback (prod.snd S D) ⋙ tensorClass c').map g ≫ e' := by
  have h₁ := couniversal_of_isPullback (hasPerfectFibres_of_isStronglyInitial hY
    ((isEquivalence_dgPoints_fst (isEquivalence_toAnimated k) S).isStronglyInitial_app hw) f)
    (leftFibrations_points_prodFst Y T) (isPullback_prodMap_fst f T) (prod.map_fst _ _) rfl rfl
      (sheafPullback_square (prod.map_fst f (𝟙 T)).symm) u hu
  obtain ⟨κ⟩ := nonempty_tensorClass_comp_sheafPullback_iso (prod.map f (𝟙 T)) c
  have w₂ : sheafPullback (prod.snd Y T) ⋙ sheafPullback (prod.map f (𝟙 T)) =
      sheafPullback (prod.snd S T) := by
    rw [← sheafPullback_comp, prod.map_snd, Category.comp_id]
  have h₂ := bijective_map_comp_of_iso (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ κ ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (eqToIso w₂) _) e he _ h₁
  have hc' := pullbackClass_mem_bundleClasses (prod.map f (𝟙 T)) hc
  obtain ⟨θ, hθ⟩ := exists_keepsCouniversal_of_perfect (bundleClasses_le _ hc') hs
    (isPullback_prodMap_id S s).flip (prod.map_snd _ _).symm
      (hasPerfectFibres_prodSnd (isPerfectArtinStack_of_isStronglyInitial hw) T)
  have w₃ : sheafPullback (prod.fst S T) ⋙ sheafPullback (prod.map (𝟙 S) s) =
      sheafPullback (prod.fst S D) := by
    rw [← sheafPullback_comp, prod.map_fst, Category.comp_id]
  refine ⟨_, pullbackClass_mem_bundleClasses (prod.map (𝟙 S) s) hc', ?_⟩
  rw [← w₃]
  exact ⟨_, hθ _ _ h₂⟩

/-- **The parts of a pushforward** along the restriction of local systems to tuples. -/
theorem exists_couniversal_restrictToTuple (X : Over (Spec (CommRingCat.of k))) {B : Prestack k}
    {J : Type u} {V : qcohHo.obj (op (spreadPrestack X B J))}
    {M : qcohHo.obj (op (localSystemsWithTuples X B J))}
    (v : (sheafPullback (restrictToTuple X B J)).obj V ⟶ M)
    (hv : ∀ Z, Function.Bijective
      fun g : Z ⟶ V => (sheafPullback (restrictToTuple X B J)).map g ≫ v)
    (c : SheafClasses (spreadPrestack X B J)) {E : qcohHo.obj (op (tuplesDeRham X J))}
    (a : (sheafPullback (spreadProj X B J) ⋙ tensorClass c).obj E ⟶ V)
    (ha : ∀ Z, Function.Bijective fun g : Z ⟶ E =>
      (sheafPullback (spreadProj X B J) ⋙ tensorClass c).map g ≫ a) :
    ∃ e : (sheafPullback (prod.snd (localSystems X B) (tuplesDeRham X J)) ⋙
        tensorClass (pullbackClass (restrictToTuple X B J) c)).obj E ⟶ M,
      ∀ Z, Function.Bijective fun g : Z ⟶ E =>
        (sheafPullback (prod.snd (localSystems X B) (tuplesDeRham X J)) ⋙
          tensorClass (pullbackClass (restrictToTuple X B J) c)).map g ≫ e := by
  obtain ⟨κ⟩ := nonempty_tensorClass_comp_sheafPullback_iso (restrictToTuple X B J) c
  have w : sheafPullback (spreadProj X B J) ⋙ sheafPullback (restrictToTuple X B J) =
      sheafPullback (prod.snd (localSystems X B) (tuplesDeRham X J)) :=
    (sheafPullback_comp _ _).symm.trans
      (congrArg sheafPullback (restrictToTuple_comp_spreadProj X B J))
  exact ⟨_, bijective_map_comp_of_iso (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ κ ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (eqToIso w) _) a ha v hv⟩

end SatakeTheory.CoarseFunctor

end
