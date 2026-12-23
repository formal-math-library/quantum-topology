import Canon.Lemmas.SatakeTheory.Tori.Characters.AdjointCounits
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.DistinctCharacters
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.LocusBaseChange
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.Resolution
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.Rigidity

/-!
# Sheaves on the spread prestack of one label are sums of characters

For a set `J` with one element all tuples are tuples of distinct points.  So sheaves on `B_{X^J}`
are the sums of their parts for the characters, and functors with the same parts are isomorphic.

## Main results

* `SatakeTheory.Tori.isIso_sigmaDesc_characters`: sheaves are sums of their parts;
* `SatakeTheory.Tori.nonempty_iso_of_haveSameParts`: functors with the same parts.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite DerivedGeometry
open DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral

noncomputable section

namespace SatakeTheory.Tori

/-- Functors whose values are sums of the same terms are isomorphic. -/
theorem exists_iso_of_isIso_sigmaDesc {𝓜 C I : Type*} [Category* 𝓜] [Category* C] {A : I → 𝓜 ⥤ C}
    {F G : 𝓜 ⥤ C} [∀ M, HasCoproduct fun i => (A i).obj M] (a : ∀ i, A i ⟶ F) (b : ∀ i, A i ⟶ G)
    (ha : ∀ M, IsIso (Sigma.desc fun i => (a i).app M))
    (hb : ∀ M, IsIso (Sigma.desc fun i => (b i).app M)) :
    ∃ φ : F ≅ G, ∀ i, a i ≫ φ.hom = b i := by
  have h : ∀ i M, (a i).app M ≫ inv (Sigma.desc fun i => (a i).app M) ≫
      Sigma.desc (fun i => (b i).app M) = (b i).app M := fun i M => by
    rw [← Sigma.ι_desc (fun i => (a i).app M) i, Category.assoc, IsIso.hom_inv_id_assoc,
      Sigma.ι_desc]
  refine ⟨NatIso.ofComponents (fun M => (asIso (Sigma.desc fun i => (a i).app M)).symm ≪≫
    asIso (Sigma.desc fun i => (b i).app M)) fun {M M'} m => ?_,
    fun i => NatTrans.ext (funext (h i))⟩
  rw [← cancel_epi (Sigma.desc fun i => (a i).app M)]
  refine Sigma.hom_ext _ _ fun i => ?_
  have h₁ := h i M
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom, colimit.ι_desc_assoc,
    Cofan.mk_ι_app, Category.assoc]
  rw [← NatTrans.naturality_assoc, h i M', reassoc_of% h₁, NatTrans.naturality]

variable {k : Type u} [Field k] [CharZero k] {B : Prestack k} (X : Over (Spec (CommRingCat.of k)))
  [IsSeparated X.hom] (hB : IsDerivedStack B.obj) {Λ : Type u} [AddCommGroup Λ]
  (χ : Multiplicative Λ →* (SheafClasses B)ˣ)
  (hχ : HasWeights B fun l : Λ => (χ (.ofAdd l) : SheafClasses B)) (hP : IsPerfectArtinStack B)
  {J : Type u} [Fintype J] [Subsingleton J]
  [∀ T : Prestack k, HasCoproducts.{u} (qcohHo.obj (op T))]
  [∀ {S T : Prestack k} (φ : S ⟶ T) (I : Type u),
    PreservesColimitsOfShape (Discrete I) (sheafPullback φ)]

include hB hχ hP in
/-- **Sheaves on the spread prestack of one label are the sums of their parts** for the
characters. -/
theorem isIso_sigmaDesc_characters {V : qcohHo.obj (op (spreadPrestack X B J))}
    {E : (J → Λ) → qcohHo.obj (op (tuplesDeRham X J))}
    (a : ∀ l, (characterFunctor X χ l).obj (E l) ⟶ V)
    (ha : ∀ l N, Function.Bijective fun f : N ⟶ E l => (characterFunctor X χ l).map f ≫ a l) :
    IsIso (Sigma.desc a) := by
  have hJ : distinctPoints X J = Set.univ :=
    Set.eq_univ_of_forall fun _ _ _ _ => Function.injective_of_subsingleton _
  have h₁ : IsIso (distinctInclusion X J) := isIso_subprestackMap distinctPoints_closed hJ
  have h₂ : IsIso (distinctSpreadInclusion X B J) := isIso_subprestackMap
    (subprestack.preimage_closed distinctPoints_closed (spreadProj X B J)) (by rw [hJ]; rfl)
  have e₁ := isEquivalence_sheafPullback_of_isIso (distinctInclusion X J)
  have e₂ := isEquivalence_sheafPullback_of_isIso (distinctSpreadInclusion X B J)
  have hθ := fun l : J → Λ => nonempty_line_comp_sheafPullback_iso
    (subprestack.map_ι distinctPoints_closed (spreadProj X B J)
      (subprestack.preimage_closed distinctPoints_closed (spreadProj X B J)) fun _ h => h).symm
    (characterClass X χ J (.ofAdd l) : SheafClasses (spreadPrestack X B J))
  let θ := fun l => (hθ l).some
  have h := isIso_sigmaDesc_distinctCharacters X hB χ hχ hP
    (fun l => (sheafPullback (distinctInclusion X J)).obj (E l))
    (fun l => (θ l).inv.app (E l) ≫ (sheafPullback (distinctSpreadInclusion X B J)).map (a l))
    fun l N => bijective_restrict_of_lifts (θ l) (ha l)
      ((sheafPullback (distinctInclusion X J)).objObjPreimageIso N)
      ⟨Functor.map_injective _, Functor.map_surjective _⟩
      ⟨Functor.map_injective _, Functor.map_surjective _⟩
  have := isIso_map_sigmaDesc (sheafPullback (distinctSpreadInclusion X B J)) a (Equiv.refl _)
    (fun l => ((θ l).app (E l)).symm) (fun _ => rfl) h
  exact isIso_of_reflects_iso _ (sheafPullback (distinctSpreadInclusion X B J))

include hB hχ hP in
/-- **Functors with the same parts are isomorphic** over one label. -/
theorem nonempty_iso_of_haveSameParts {𝓜 𝒟 : Type*} [Category* 𝓜] [Category* 𝒟]
    {P : qcohHo.obj (op (spreadPrestack X B J)) ⥤ 𝒟} {Q : 𝓜 ⥤ 𝒟}
    {F G : 𝓜 ⥤ qcohHo.obj (op (spreadPrestack X B J))}
    (h : HaveSameParts P Q (characterFunctor X χ) F G) : Nonempty (F ≅ G) := by
  obtain ⟨-, E, a, b, -, ha, hb⟩ := h
  exact ⟨(exists_iso_of_isIso_sigmaDesc a b
    (fun M => isIso_sigmaDesc_characters X hB χ hχ hP (fun l => (a l).app M) fun l => ha l M)
    fun M => isIso_sigmaDesc_characters X hB χ hχ hP (fun l => (b l).app M) fun l => hb l M).choose⟩

end SatakeTheory.Tori

end
