import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.LineClasses
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Bounds.Proofs.DisjointPieces
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Bounds.Proofs.FieldSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.AddedPoints

/-!
# Pushforward along unions keeps bounds

A finite set of points of a curve over a field is in finitely many ways the set of entries of a
tuple, or the union of two subsets, and an extension of the field gives no others.  So the left
adjoints of pullback along such maps of families keep the bounds of sheaves at field points: the
values of a pushforward are summands of finite sums of values.

## Main results

* `SatakeTheory.CoarseFunctor.fieldBound_of_sections`: the summands.
* `SatakeTheory.CoarseFunctor.fieldBound_of_hasFiniteFieldFibres`: the bound, for maps with finite
  fibres over fields.
* `SatakeTheory.CoarseFunctor.FramedFamily.fieldBound_toAll`: the bound, for families of subsets.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Opposite InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsTheory FurtherNotions

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k]

/-- The first of two maps has finite fibres over fields if the composite has and the second is
injective. -/
theorem HasFiniteFieldFibres.of_comp {F G H : CommAlgCat.{u} k ⥤ Type u} {f : F ⟶ G} {g : G ⟶ H}
    (hg : ∀ R, Function.Injective (g.app R)) (h : HasFiniteFieldFibres (f ≫ g)) :
    HasFiniteFieldFibres f := fun K b hK => by
  have e : ∀ c, (f ≫ g).app K c = g.app K b ↔ f.app K c = b := fun c => (hg K).eq_iff
  obtain ⟨h₁, h₂⟩ := h K (g.app K b) hK
  simp only [e] at h₁ h₂
  exact ⟨h₁, fun L _ i a ha => h₂ L i a ((congrArg (g.app L) ha).trans
    (NatTrans.naturality_apply g i b))⟩

variable [CharZero k]

/-- **Values of pushforwards as summands.**  Let pullback along sections `σ i` of `s` be faithful on
sheaves, jointly.  If a sheaf `M` has a universal arrow to the pullback of `N` along `s`, then `N`
is a summand of the sum of the pullbacks of `M` along the `σ i`, so it has the bounds of `M`. -/
theorem fieldBound_of_sections {T U : Prestack k} {s : T ⟶ U} {ι : Type u} {σ : ι → (U ⟶ T)}
    (hσs : ∀ i, σ i ≫ s = 𝟙 U)
    (hσ : ∀ {A B : qcohHo.obj (op T)} {φ ψ : A ⟶ B},
      (∀ i, (sheafPullback (σ i)).map φ = (sheafPullback (σ i)).map ψ) → φ = ψ)
    {M : qcohHo.obj (op T)} {N : qcohHo.obj (op U)} {η : M ⟶ (sheafPullback s).obj N}
    (hη : (sheafPullback s).IsUniversalArrowTo η) {m : ℤ} (hM : fieldBound T m M) :
    fieldBound U m N := by
  obtain ⟨_, _, _, _, _, _, -, -, hcop, -⟩ := exists_triangulated_qcohHo (k := k)
  have e : ∀ i, sheafPullback s ⋙ sheafPullback (σ i) = 𝟭 _ := fun i => by
    rw [← sheafPullback_comp, hσs, sheafPullback_id]
  let q : ∀ i, (sheafPullback (σ i)).obj M ⟶ N := fun i =>
    (sheafPullback (σ i)).map η ≫ eqToHom (Functor.congr_obj (e i) N)
  have : Epi (Limits.Sigma.desc q) := ⟨fun α β h => (hη _).1 (hσ fun i => by
    have hi : q i ≫ α = q i ≫ β := by
      rw [← Limits.Sigma.ι_desc q i, Category.assoc, h, Category.assoc]
    have key : ∀ {W : qcohHo.obj (op U)} (γ : N ⟶ W),
        (sheafPullback (σ i)).map (η ≫ (sheafPullback s).map γ) =
          (q i ≫ γ) ≫ eqToHom (Functor.congr_obj (e i) W).symm := fun γ => by
      rw [Functor.map_comp, Category.assoc, Category.assoc]
      exact congrArg (_ ≫ ·) (Functor.congr_hom (e i) γ)
    rw [key, key, hi])⟩
  obtain ⟨⟨i, hi⟩⟩ := isSplitEpi_of_epi (Limits.Sigma.desc q)
  let B : ObjectProperty (qcohHo.obj (op U)) := fieldBound U m
  have : B.IsClosedUnderColimitsOfShape (Discrete ι) :=
    isClosedUnderColimitsOfShape_fieldBound (Z := U) m ι
  have hc : B (∐ fun i => (sheafPullback (σ i)).obj M) :=
    B.prop_colimit _ fun i => fieldBound_sheafPullback (σ i.as) hM
  exact fun R p hp hR n hn => forall_valueTuple_of_retract (F := N.as.as) ⟨i, _, hi⟩ p
    (fun M => M.HomologyVanishes n) (fun g h hg hN => hN.of_maps g h hg) (hc R p hp hR n hn)

/-- **The left adjoint of pullback keeps bounds** at field points, along maps with finite fibres. -/
theorem fieldBound_of_hasFiniteFieldFibres {F G : CommAlgCat.{u} k ⥤ Type u} {f : F ⟶ G}
    (hf : HasFiniteFieldFibres f)
    (hf' : IsUniversallyLeftAdjointable ((functorDeRham k).map f)) {Y Z : Prestack k} {g : Y ⟶ Z}
    {a : Y ⟶ (functorDeRham k).obj F} {b : Z ⟶ (functorDeRham k).obj G}
    (sq : IsPullback (Hom.points a) (Hom.points g) (Hom.points ((functorDeRham k).map f))
      (Hom.points b)) {M : qcohHo.obj (op Y)} {N : qcohHo.obj (op Z)}
    {η : M ⟶ (sheafPullback g).obj N} (hη : (sheafPullback g).IsUniversalArrowTo η) {m : ℤ}
    (hM : fieldBound Y m M) : fieldBound Z m N := by
  intro R y hy hR n hn
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have hK : IsField (reducedComponents R) := by
    obtain ⟨e, -⟩ := exists_zeroHomology_reducedComponents R
    let _ : Field R.1.zeroHomology := hR.1.toField
    exact (((AlgEquiv.quotientBot k R.1.zeroHomology).symm.trans (Ideal.quotientEquivAlgOfEq k
      (nilradical_eq_zero R.1.zeroHomology).symm)).trans e).symm.toMulEquiv.isField hR.1
  have hleft := (isDiscreteLeftFibration_functorDeRham G).leftFibrations_of_comp
    (Hom.points_proj ((functorDeRham k).map f)) ((functorDeRham k).obj F).property
  -- the fibre product of `g` with the slice under the point
  let t := pointSlice.toBase Z y.1.1
  let z := pointSlice.identityDGPoint Z y
  have hz : (dgPointsMap t).app _ z = y := pointSlice.dgPointsMap_identityDGPoint Z y
  let a' := fibreProduct.fst ((functorDeRham k).map f) (t ≫ b)
  let s := fibreProduct.snd ((functorDeRham k).map f) (t ≫ b)
  have sqT : IsPullback (Hom.points a') (Hom.points s) _ _ :=
    fibreProduct.isPullback_of_discrete (isDiscreteLeftFibration_functorDeRham G) _ _
  obtain ⟨t', hta, htg⟩ := exists_hom_of_isPullback sq a' (s ≫ t)
    ((ObjectProperty.hom_ext _ (Over.OverMorphism.ext sqT.w)).trans (Category.assoc s t b).symm)
  have sqT' : IsPullback (Hom.points t') (Hom.points s) (Hom.points g) (Hom.points t) := by
    refine .of_right ?_ (congrArg Hom.points htg) sq
    rw [show Hom.points t' ≫ Hom.points a = Hom.points a' from congrArg Hom.points hta]
    exact sqT
  have hη' : IsKeptUniversal htg η :=
    ((hf'.of_isPullback hleft sq).isLeftAdjointableAt_field (𝟙 _)).isKeptUniversal_of_isPullback
      (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sq hleft) sqT' htg hη
  obtain ⟨r, σ, hσs, hσ⟩ := hf.exists_sections sqT (z := z)
    (HomInitial.isStronglyInitial_identity y.1.1) hy hK
  have h := fieldBound_of_sections (ι := ULift.{u} (Fin r)) (fun i => hσs i.down)
    (fun h => eq_of_forall_sheafPullback_eq σ hσ fun i => h ⟨i⟩) hη'
    (fieldBound_sheafPullback t' hM) R z hy hR n hn
  obtain ⟨E, rfl⟩ : ∃ E, SSet.hoObj (X := (QCoh Z : SSet.{u + 1})) E = N :=
    SSet.Truncated.HomotopyCategory.mk_surjective N
  rw [← hz]
  exact valueTuple_pullback t E z ▸ h

variable {X : Over (Spec (CommRingCat.of k))} {x : (algebraPoints X).sections}

/-- **Pushforward to all subsets that contain a point** keeps bounds at field points. -/
theorem FramedFamily.fieldBound_toAll {A : FramedFamily x} (hA : A.obj.IsAdjointable)
    (hA' : HasFiniteFieldFibres A.obj.subset) {W E : Prestack k} (e : E ⟶ W)
    (he : SSet.leftFibrations (Hom.points e)) {M : qcohHo.obj (op ((framedSpreads x e he).obj A))}
    {N : qcohHo.obj (op ((framedSpreads x e he).obj (all x)))}
    {η : M ⟶ (sheafPullback ((framedSpreads x e he).map A.toAll)).obj N}
    (hη : (sheafPullback ((framedSpreads x e he).map A.toAll)).IsUniversalArrowTo η) {m : ℤ}
    (hM : fieldBound _ m M) : fieldBound _ m N := by
  let f := A.toAll
  have hf : IsAdjointableMap f.hom := .toKind (U := subsetsContaining x) hA A.property
  have sq₁ : IsPullback (Hom.points ((framedSpreads x e he).map f)) _ _
    (Hom.points ((spreads X W).map f.hom)) := isPullback_forgetFrame (pointValue x W) e he f
  have sq₂ : IsPullback (Hom.points ((spreads X W).map f.hom)) _ _ _ :=
    spreadOver.isPullback_shrink_toBase W f.hom.index hf.subset f.hom.subset_le
  have sq : IsPullback
      (Hom.points ((forgetFrame _ (pointValue x W) e he).app A ≫ spreadOver.toBase X W _))
      (Hom.points ((framedSpreads x e he).map f)) (Hom.points ((functorDeRham k).map f.hom.index))
      (Hom.points ((forgetFrame _ (pointValue x W) e he).app (all x) ≫ spreadOver.toBase X W _)) :=
    (sq₁.paste_vert sq₂).flip
  exact fieldBound_of_hasFiniteFieldFibres
    (.of_comp (f := f.hom.index) (g := (all x).obj.subset) (fun _ => Subtype.val_injective) hA')
    hf.index sq hη hM

end SatakeTheory.CoarseFunctor

end
