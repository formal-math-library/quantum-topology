import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.KeptCouniversal
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.SplitInvariants
import Canon.Lemmas.SatakeTheory.Tori.Characters.DistinctSpread
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.Resolution

/-!
# Crystals split off pushforwards on strata

Let invariants split off on products with `B`, as for the classifying stack of a reductive group.
Over the tuples of distinct points the spread prestack `B_{X^J}` is a product with a power of `B`,
so pullback from the tuples is a split embedding there.  Let `σ` be a map to `B_{X^J}` with a
section of the tuples of points, as the restriction of local systems with the trivial local system.
A morphism from a crystal on the tuples to a pushforward along `σ` that splits after pullback along
`σ` splits over every stratum.

## Main results

* `SatakeTheory.CoarseFunctor.keepsCouniversal_of_pushforward`: base change of pushforwards.
* `SatakeTheory.CoarseFunctor.isSplitEmbedding_distinctSpreadProj`: tuples of distinct points.
* `SatakeTheory.CoarseFunctor.isSplitMono_map_stratum`: morphisms from crystals to pushforwards.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite DerivedGeometry DerivedGeometry.Prestack
  InfinityCat InfinityCat.Operators LanglandsStatement LanglandsSpectral SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- Let `Φ` have a retraction `r` and let every morphism `Φ N ⟶ V` factor through `a`.  If a functor
splits `a`, then it splits every morphism `Φ N ⟶ V` that `r` splits. -/
theorem isSplitMono_map_of_factor {A S Q : Type*} [Category* A] [Category* S] [Category* Q]
    {Φ : A ⥤ S} {r : S ⥤ A} (i : Φ ⋙ r ≅ 𝟭 A) (t : S ⥤ Q) {N E : A} {V : S} {a : Φ.obj E ⟶ V}
    (ha : Function.Surjective fun f : N ⟶ E => Φ.map f ≫ a) [IsSplitMono (t.map a)]
    (u : Φ.obj N ⟶ V) [IsSplitMono (r.map u)] : IsSplitMono (t.map u) := by
  obtain ⟨f, rfl⟩ := ha u
  have : IsSplitMono (r.map (Φ.map f)) :=
    ⟨⟨r.map a ≫ retraction (r.map (Φ.map f ≫ a)), by
      rw [← Category.assoc, ← r.map_comp, IsSplitMono.id]⟩⟩
  have h : f = i.inv.app N ≫ r.map (Φ.map f) ≫ i.hom.app E := by
    simpa using i.inv.naturality_assoc f (i.hom.app E)
  have : IsSplitMono f := h ▸ inferInstance
  simp only [Functor.map_comp]
  infer_instance

variable {k : Type u} [Field k] [CharZero k] {B Y Z : Prestack k}

/-- Pullback of sheaves is a split embedding if pullback of colours is. -/
theorem isSplitEmbedding_sheafPullback {f : Y ⟶ Z}
    (h : IsSplitEmbedding (LanglandsSpectral.colourPullback f)) :
    IsSplitEmbedding (sheafPullback f) := by
  have : ∀ Y : Prestack k, (toSheafColours Y).IsEquivalence := fun Y =>
    isEquivalence_underlyingToColours _
  exact h.of_equivalences (K := toSheafColours Z) (L := toSheafColours Y)
    (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback f))

/-- **Base change along a left fibration** of the couniversal arrows from a base to a pushforward
along a map `σ`, if `σ` and its composite to the base have perfect fibres. -/
theorem keepsCouniversal_of_pushforward {D T Y₀ D₀ : Prestack k} {p : Y ⟶ D} {σ : T ⟶ Y}
    {p₀ : Y₀ ⟶ D₀} {s : D₀ ⟶ D} {t : Y₀ ⟶ Y} (hs : SSet.leftFibrations s.hom.left)
    (hY : IsPullback p₀.hom.left t.hom.left s.hom.left p.hom.left) (wY : p₀ ≫ s = t ≫ p)
    (hσ : HasPerfectFibres σ) (hq : HasPerfectFibres (σ ≫ p))
    (e : sheafPullback p ⋙ sheafPullback t = sheafPullback s ⋙ sheafPullback p₀)
    {V : qcohHo.obj (op Y)} {L : qcohHo.obj (op T)} (v : (sheafPullback σ).obj V ⟶ L)
    (hv : ∀ Z, Function.Bijective fun f : Z ⟶ V => (sheafPullback σ).map f ≫ v) :
    KeepsCounits (eqToIso e) V := by
  have ht : SSet.leftFibrations t.hom.left :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) hY hs
  have hT := (strictPullback.isPullback_points σ t ht).flip
  have wT := (strictPullback.condition σ t ht).symm
  have e' := sheafPullback_square wT.symm
  exact keepsCouniversal_eqToIso e fun M η hη => couniversal_of_comp e e' hv
    (couniversal_of_isPullback hσ ht hT wT rfl rfl e' v hv)
    (fun q hq' => couniversal_of_isPullback hq hs (hT.paste_horiz hY)
      (by rw [Category.assoc, wY, ← Category.assoc, wT, Category.assoc])
      (sheafPullback_comp _ _).symm (sheafPullback_comp _ _).symm
      (by rw [Functor.assoc, e', ← Functor.assoc, e, Functor.assoc]) q hq') hη

variable (X : Over (Spec (CommRingCat.of k))) [IsSeparated X.hom] (hB : IsDerivedStack B.obj)
  (hI : SplitsInvariants B)

include hB hI in
/-- **Over the tuples of distinct points** pullback is a split embedding. -/
theorem isSplitEmbedding_distinctSpreadProj (K : Type u) [Finite K] :
    IsSplitEmbedding (sheafPullback (distinctSpreadProj X B K)) := by
  have := hasFiniteProducts_prestack k
  have := SplitsInvariants.isClosedUnderFiniteProducts (k := k)
  exact isSplitEmbedding_sheafPullback (ObjectProperty.prop_product _ (fun _ : K => hI) _ _
    (isPointwiseEquivalence_distinctSpread hB (Limits.productIsProduct fun _ : K => B)))

include hB hI in
/-- **A morphism from a crystal to a pushforward splits over every stratum** if it does after
pullback. -/
theorem isSplitMono_map_stratum {J : Type u} [Finite J]
    [(sheafPullback (spreadProj X B J)).IsLeftAdjoint] {T : Prestack k}
    {σ : T ⟶ spreadPrestack X B J} (hσ : HasPerfectFibres σ)
    (hq : HasPerfectFibres (σ ≫ spreadProj X B J)) {s : tuplesDeRham X J ⟶ T}
    (hs : s ≫ σ ≫ spreadProj X B J = 𝟙 _) {V : qcohHo.obj (op (spreadPrestack X B J))}
    {L : qcohHo.obj (op T)} (v : (sheafPullback σ).obj V ⟶ L)
    (hv : ∀ Z, Function.Bijective fun f : Z ⟶ V => (sheafPullback σ).map f ≫ v)
    {N : qcohHo.obj (op (tuplesDeRham X J))} (u : (sheafPullback (spreadProj X B J)).obj N ⟶ V)
    [IsSplitMono ((sheafPullback σ).map u)] (r : Setoid J) :
    IsSplitMono ((sheafPullback (distinctSpreadInclusion X B (Quotient r) ≫
      spreadDiagonal X B (Quotient.mk r : J → Quotient r))).map u) := by
  let t := distinctSpreadInclusion X B (Quotient r) ≫
    spreadDiagonal X B (Quotient.mk r : J → Quotient r)
  let t₀ := distinctInclusion X (Quotient r) ≫ tuplesDiagonal X (Quotient.mk r : J → Quotient r)
  have hY := isPullback_distinct_diagonal (B := B) X r
  have ht₀ : SSet.leftFibrations t₀.hom.left :=
    MorphismProperty.comp_mem SSet.leftHornInclusions.{u + 1}.rlp _ _
      (leftFibrations_fullSubcomplex_ι _ distinctPoints_closed)
      (isDiscreteLeftFibration_tuplesDiagonal X _).leftFibrations
  have wY : distinctSpreadProj X B (Quotient r) ≫ t₀ = t ≫ spreadProj X B J :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext hY.w)
  let e := eqToIso (sheafPullback_square wY.symm)
  let adj := Adjunction.ofIsLeftAdjoint (sheafPullback (spreadProj X B J))
  have ha : ∀ N, Function.Bijective fun f : N ⟶ _ =>
      (sheafPullback (spreadProj X B J)).map f ≫ adj.counit.app V :=
    fun N => (adj.homEquiv N V).symm.bijective
  have : IsSplitMono (e.inv.app _ ≫ (sheafPullback t).map (adj.counit.app V)) :=
    (isSplitEmbedding_distinctSpreadProj X hB hI (Quotient r)).isSplitMono _
      (keepsCouniversal_of_pushforward ht₀ hY wY hσ hq _ v hv _ ha)
  have : IsSplitMono ((sheafPullback t).map (adj.counit.app V)) := by
    rw [← e.hom_inv_id_app_assoc _ ((sheafPullback t).map (adj.counit.app V))]
    infer_instance
  have h : sheafPullback (spreadProj X B J) ⋙ sheafPullback σ ⋙ sheafPullback s = 𝟭 _ := by
    rw [← sheafPullback_comp, ← sheafPullback_comp, Category.assoc, hs, sheafPullback_id]
  have : IsSplitMono ((sheafPullback σ ⋙ sheafPullback s).map u) :=
    inferInstanceAs (IsSplitMono ((sheafPullback s).map ((sheafPullback σ).map u)))
  exact isSplitMono_map_of_factor (eqToIso h) (sheafPullback t) (ha N).2 u

end SatakeTheory.CoarseFunctor

end
