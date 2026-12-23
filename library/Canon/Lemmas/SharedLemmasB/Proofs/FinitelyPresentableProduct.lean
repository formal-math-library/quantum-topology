import Canon.AlgebraicTopology.FactorizationHomology.QuantumModule
import Canon.Bridge.Proofs.SkeinHomology.LFPPair
import Canon.Lemmas.PrTensor.DeligneKellyGenerators
import Canon.Lemmas.PrTensor.PrComparison
import Canon.Lemmas.PrTensor.ProductUnique
import Canon.PrTensor.KellyDeligne

/-!
# The Deligne–Kelly products of locally finitely presentable categories

Three definitions describe the product `A ⊠ B` of two linear categories:
`PrTensor.IsDeligneKellyProduct` tests it on all locally presentable categories,
`PrTensor.IsKellyDeligneProduct` and the structure `CategoryTheory.Pr.KellyDeligneTensor` on the
locally finitely presentable ones alone. When `A` and `B` are locally finitely presentable, all
three say the same.

* `SharedLemmasB.isKellyDeligneProduct_iff`: the two conditions on a functor agree.
* `SharedLemmasB.exists_kellyDeligneTensor_iff`: the structure is made of the same functors.
-/

open CategoryTheory CategoryTheory.Limits PrTensor FactorizationHomology.Bridge

universe u

namespace SharedLemmasB

variable {k : Type u} [Field k] {A B : Pr.{u, u, u + 1} k}

/-- Two locally finitely presentable linear categories have a Deligne–Kelly product. It is locally
finitely presentable, and the products of compact objects are compact. -/
theorem exists_isDeligneKellyProduct [hA : IsLocallyFinitelyPresentable.{u} A]
    [hB : IsLocallyFinitelyPresentable.{u} B] :
    ∃ (P : Pr.{u, u, u + 1} k) (T : A ⥤ B ⥤ P), IsLocallyFinitelyPresentable.{u} P ∧
      IsDeligneKellyProduct k T ∧ ∀ (a : A) (b : B), IsFinitelyPresentable.{u} a →
        IsFinitelyPresentable.{u} b → IsFinitelyPresentable.{u} ((T.obj a).obj b) := by
  obtain ⟨P, T, hT, hP, hc, -⟩ := exists_isUniversal_pair_compact hA hB
  have h1 : Canon.IsCocontinuousLinear k (𝟭 P.carrier) :=
    ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨hl, hr⟩ := isTested_prod_iff.1 (hT.tested (isTested_id_iff.2 h1))
  have hbil : IsCocontinuousBilinear k (Functor.curry.obj T) :=
    ⟨fun a => ⟨(isTested_id_iff.1 (hr a)).1, (isTested_id_iff.1 (hr a)).2,
      (isTested_id_iff.1 (hr a)).3⟩, fun b => ⟨(isTested_id_iff.1 (hl b)).1,
        (isTested_id_iff.1 (hl b)).2, (isTested_id_iff.1 (hl b)).3⟩⟩
  refine ⟨P, Functor.curry.obj T, hP, ⟨P.isLocallyPresentable, hbil, fun L _ _ _ _ => ?_⟩, hc⟩
  let D : Pr.{u, u, u + 1} k := ⟨L⟩
  have tested (G : (cocontinuousLinear k P L).FullSubcategory) :
      IsTested (D := D) (idTests P) G.obj :=
    isTested_id_iff.2 ⟨G.property.1, G.property.2.1, G.property.2.2⟩
  exact
    { faithful := ⟨fun {G G'} α β h => ObjectProperty.hom_ext _
        ((hT.bijective (tested G) (tested G')).1 (NatTrans.ext (funext fun x =>
          congr_app (congr_app (congrArg (fun f => f.hom) h) x.1) x.2)))⟩
      full := ⟨fun {G G'} θ => by
        obtain ⟨σ, hσ⟩ := Functor.curry.map_surjective (X := T ⋙ G.obj) (Y := T ⋙ G'.obj) θ.hom
        obtain ⟨η, hη⟩ := (hT.bijective (tested G) (tested G')).2 σ
        refine ⟨ObjectProperty.homMk η, ObjectProperty.hom_ext _ (Eq.trans ?_ hσ)⟩
        rw [← hη]
        rfl⟩
      essSurj := ⟨fun F => by
        have hF : IsCocontinuousBilinear k (Functor.curry.obj (Functor.uncurry.obj F.obj)) :=
          (Functor.curry_obj_uncurry_obj F.obj).symm ▸ F.property
        obtain ⟨G, hG, ⟨e⟩⟩ := hT.exists_factor (D := D) (F := Functor.uncurry.obj F.obj)
          (isTested_prod_iff.2
            ⟨fun b => isTested_id_iff.2 ⟨(hF.2 b).1, (hF.2 b).2.1, (hF.2 b).2.2⟩,
              fun a => isTested_id_iff.2 ⟨(hF.1 a).1, (hF.1 a).2.1, (hF.1 a).2.2⟩⟩)
        obtain ⟨h₁, h₂, h₃⟩ := isTested_id_iff.1 hG
        exact ⟨⟨G, h₁, h₂, h₃⟩, ⟨ObjectProperty.isoMk _
          (Functor.curry.mapIso e ≪≫ eqToIso (Functor.curry_obj_uncurry_obj F.obj))⟩⟩⟩ }

section Unique

variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]

/-- Two functors of two variables that are universal among those with values in their two targets
differ by an equivalence of the targets. -/
theorem exists_equivalence {T : M ⥤ N ⥤ P} {S : M ⥤ N ⥤ Q} (hT : IsCocontinuousBilinear k T)
    (hS : IsCocontinuousBilinear k S) (hTP : (postcompBilinear k P T hT).IsEquivalence)
    (hTQ : (postcompBilinear k Q T hT).IsEquivalence)
    (hSP : (postcompBilinear k P S hS).IsEquivalence)
    (hSQ : (postcompBilinear k Q S hS).IsEquivalence) :
    ∃ e : P ≌ Q, IsCocontinuousLinear k e.functor ∧
      Nonempty (T ⋙ (Functor.whiskeringRight N P Q).obj e.functor ≅ S) := by
  let F := (postcompBilinear k Q T hT).objPreimage ⟨S, hS⟩
  let G := (postcompBilinear k P S hS).objPreimage ⟨T, hT⟩
  let a : T ⋙ (Functor.whiskeringRight N P Q).obj F.obj ≅ S :=
    (cocontinuousBilinear k M N Q).ι.mapIso
      ((postcompBilinear k Q T hT).objObjPreimageIso ⟨S, hS⟩)
  let b : S ⋙ (Functor.whiskeringRight N Q P).obj G.obj ≅ T :=
    (cocontinuousBilinear k M N P).ι.mapIso
      ((postcompBilinear k P S hS).objObjPreimageIso ⟨T, hT⟩)
  let c : F.obj ⋙ G.obj ≅ 𝟭 P := (cocontinuousLinear k P P).ι.mapIso
    ((postcompBilinear k P T hT).preimageIso (X := ⟨F.obj ⋙ G.obj, F.property.comp k G.property⟩)
      (Y := ⟨𝟭 P, inferInstance, inferInstance, inferInstance⟩) (ObjectProperty.isoMk _
        (Functor.isoWhiskerRight a ((Functor.whiskeringRight N Q P).obj G.obj) ≪≫ b)))
  let d : G.obj ⋙ F.obj ≅ 𝟭 Q := (cocontinuousLinear k Q Q).ι.mapIso
    ((postcompBilinear k Q S hS).preimageIso (X := ⟨G.obj ⋙ F.obj, G.property.comp k F.property⟩)
      (Y := ⟨𝟭 Q, inferInstance, inferInstance, inferInstance⟩) (ObjectProperty.isoMk _
        (Functor.isoWhiskerRight b ((Functor.whiskeringRight N P Q).obj F.obj) ≪≫ a)))
  exact ⟨CategoryTheory.Equivalence.mk F.obj G.obj c.symm d, F.property, ⟨a⟩⟩

variable [IsLocallyFinitelyPresentable.{u} A] [IsLocallyFinitelyPresentable.{u} B]

/-- **The two universal properties.** A functor of two variables on locally finitely presentable
linear categories is universal among all locally presentable categories exactly when its target is
locally finitely presentable and it is universal among the locally finitely presentable ones. -/
theorem isKellyDeligneProduct_iff {S : A ⥤ B ⥤ P} :
    IsKellyDeligneProduct k S ↔ IsDeligneKellyProduct k S := by
  have presentable (L : Type (u + 1)) [Category.{u} L] [h : IsLocallyFinitelyPresentable.{u} L] :
      IsLocallyPresentable.{u} L := ⟨Cardinal.aleph0, Cardinal.fact_isRegular_aleph0, h⟩
  obtain ⟨P₀, T, hP₀, hT, -⟩ := exists_isDeligneKellyProduct (A := A) (B := B)
  constructor
  · intro h
    have := h.isLocallyFinitelyPresentable
    have := presentable P
    obtain ⟨e, ⟨_, _, _⟩, ⟨i⟩⟩ := exists_equivalence hT.isCocontinuousBilinear h.cocontBifunctor
      (hT.isEquivalence P₀) (hT.isEquivalence P) (h.isEquivalence P₀) (h.isEquivalence P)
    exact (PrTensorLemmas.isDeligneKellyProduct_comp_equivalence k hT e).of_iso i
  · intro h
    have := h.isLocallyPresentable
    have := Cardinal.fact_isRegular_aleph0.{u}
    obtain ⟨e, -, -⟩ := exists_equivalence hT.isCocontinuousBilinear h.isCocontinuousBilinear
      (hT.isEquivalence P₀) (hT.isEquivalence P) (h.isEquivalence P₀) (h.isEquivalence P)
    exact ⟨e.isCardinalLocallyPresentable _, h.isCocontinuousBilinear, fun L _ _ _ _ =>
      have := presentable L
      h.isEquivalence L⟩

end Unique

section Structure

variable {P : Pr.{u, u, u + 1} k} {S : A ⥤ B ⥤ P} [IsLocallyFinitelyPresentable.{u} A]
  [IsLocallyFinitelyPresentable.{u} B]

/-- A cocontinuous linear functor as a morphism of `Pr`. -/
def toHom {D E : Pr.{u, u, u + 1} k} (G : (cocontFunctors k D E).FullSubcategory) : D ⟶ E where
  functor := G.obj
  additive := G.property.1
  linear := G.property.2.1
  preservesColimits := G.property.2.2

/-- A morphism of `Pr` as a cocontinuous linear functor. -/
def ofHom {D E : Pr.{u, u, u + 1} k} (F : D ⟶ E) : (cocontFunctors k D E).FullSubcategory :=
  ⟨F.functor, F.additive, F.linear, F.preservesColimits⟩

/-- **The structure and the condition.** A functor of two variables on locally finitely
presentable linear categories underlies a Kelly–Deligne tensor product exactly when it exhibits
its target as their Deligne–Kelly product. -/
theorem exists_kellyDeligneTensor_iff :
    (∃ K : Pr.KellyDeligneTensor A B,
      (⟨K.pt, K.ι⟩ : Σ P : Pr.{u, u, u + 1} k, A ⥤ B ⥤ P) = ⟨P, S⟩) ↔
      IsDeligneKellyProduct k S := by
  rw [← isKellyDeligneProduct_iff]
  constructor
  · rintro ⟨K, h⟩
    cases h
    have hK : cocontBifunctors k A B K.pt K.ι :=
      PrTensorLemmas.isCocontinuousBilinear_of_isBilinearCocontinuous _ K.isBilinearCocontinuous
    refine ⟨inferInstance, hK, fun L _ _ _ hL => ?_⟩
    have : IsLocallyPresentable.{u} L := ⟨Cardinal.aleph0, Cardinal.fact_isRegular_aleph0, hL⟩
    let D : Pr.{u, u, u + 1} k := ⟨L⟩
    have : IsLocallyFinitelyPresentable.{u} D := hL
    have := K.full D
    have := K.faithful D
    exact
      { faithful := ⟨fun {G G'} α β h => ObjectProperty.hom_ext _
          ((Pr.precomp K.ι D).map_injective (X := toHom G) (Y := toHom G')
            (congrArg (fun f => f.hom) h))⟩
        full := ⟨fun {G G'} θ => by
          obtain ⟨η, hη⟩ := (Pr.precomp K.ι D).map_surjective (X := toHom (E := D) G)
            (Y := toHom (E := D) G') θ.hom
          exact ⟨ObjectProperty.homMk η, ObjectProperty.hom_ext _ hη⟩⟩
        essSurj := ⟨fun F => by
          obtain ⟨G, ⟨e⟩⟩ := K.exists_iso D F.obj
            (PrTensorLemmas.isBilinearCocontinuous_of_isCocontinuousBilinear _ F.property)
          exact ⟨⟨G.functor, G.additive, G.linear, G.preservesColimits⟩,
            ⟨ObjectProperty.isoMk _ e⟩⟩⟩ }
  · intro h
    have := h.isLocallyFinitelyPresentable
    exact ⟨{ pt := P
             ι := S
             isBilinearCocontinuous :=
              PrTensorLemmas.isBilinearCocontinuous_of_isCocontinuousBilinear _ h.cocontBifunctor
             full := fun E _ => by
              have := h.isEquivalence E
              let Φ := restrictCocont k E S h.cocontBifunctor
              refine ⟨fun {F F'} θ => ?_⟩
              let θ' : Φ.obj (ofHom F) ⟶ Φ.obj (ofHom F') := ObjectProperty.homMk θ
              exact ⟨(Φ.preimage θ').hom, congrArg (fun f => f.hom) (Φ.map_preimage θ')⟩
             faithful := fun E _ => by
              have := h.isEquivalence E
              let Φ := restrictCocont k E S h.cocontBifunctor
              refine ⟨fun {F F'} α β e => ?_⟩
              let α' : ofHom F ⟶ ofHom F' := ObjectProperty.homMk α
              let β' : ofHom F ⟶ ofHom F' := ObjectProperty.homMk β
              have h' : Φ.map α' = Φ.map β' := ObjectProperty.hom_ext _ e
              exact congrArg (fun f => f.hom) (Φ.map_injective h')
             exists_iso := fun E _ G hG => by
              have := h.isEquivalence E
              let Φ := restrictCocont k E S h.cocontBifunctor
              let F : (cocontBifunctors k A B E).FullSubcategory :=
                ⟨G, PrTensorLemmas.isCocontinuousBilinear_of_isBilinearCocontinuous _ hG⟩
              exact ⟨toHom (Φ.objPreimage F),
                ⟨(cocontBifunctors k A B E).ι.mapIso (Φ.objObjPreimageIso F)⟩⟩ }, rfl⟩

end Structure

end SharedLemmasB
