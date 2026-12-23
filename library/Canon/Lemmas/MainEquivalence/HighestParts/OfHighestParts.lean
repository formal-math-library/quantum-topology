import Canon.Lemmas.MainEquivalence.HighestParts.Descent
import Canon.Lemmas.MainEquivalence.HighestParts.OneLabel

/-!
# One-label functors are known from highest parts

Let a commutative monoidal functor to the objects over one label depend on maps only through their
images under a full and essentially surjective functor `T` to the representations of a monoid, which
is the open part of a reductive group where a character is not zero. The functor comes from a fully
faithful one on the representations of the group as soon as the values with irreducible image do.

## Main results

* `SatakeTheory.MainEquivalence.exists_iso_of_simple_obj`
-/

open CategoryTheory Functor MonoidalCategory HopfAlgebra FDComod SatakeTheory.OneLabelFunctor
  InfinityCat LanglandsStatement FactorisationOperad Limits
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

universe w v v₂ u₁ u₂ u

namespace SatakeTheory.MainEquivalence

/-- A functor preserves finite coproducts if its composite with an essentially surjective additive
functor does. -/
theorem preservesFiniteCoproducts_of_comp {𝒞 𝒟 ℰ : Type*} [Category* 𝒞] [Category* 𝒟] [Category* ℰ]
    [Preadditive 𝒞] [Preadditive 𝒟] [HasFiniteBiproducts 𝒞] (T : 𝒞 ⥤ 𝒟) [T.Additive] [T.EssSurj]
    (G : 𝒟 ⥤ ℰ) [PreservesFiniteCoproducts (T ⋙ G)] : PreservesFiniteCoproducts G := by
  have := preservesFiniteBiproductsOfAdditive T
  refine ⟨fun n => ⟨fun {K} => ?_⟩⟩
  let K' : Discrete (Fin n) ⥤ 𝒞 := Discrete.functor fun j => T.objPreimage (K.obj ⟨j⟩)
  have : PreservesColimit (K' ⋙ T) G := preservesColimit_of_preserves_colimit_cocone
    (isColimitOfPreserves T (colimit.isColimit K'))
    (isColimitOfPreserves (T ⋙ G) (colimit.isColimit K'))
  exact preservesColimit_of_iso_diagram G
    (Discrete.natIso fun j => T.objObjPreimageIso (K.obj ⟨j.as⟩) : K' ⋙ T ≅ K)

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {A : Type u} [CommRing A] [Bialgebra k A] {i : A →ₐc[k] H} {g : A}
  {𝒳 : Type u₁} [Category.{v} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}}
  {F : OneLabelFunctor (FDComod k H) P} {𝒞 : Type u₂} [Category.{v₂} 𝒞] [Preadditive 𝒞]
  [Linear k 𝒞] [HasFiniteBiproducts 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞]
  {G : OneLabelFunctor 𝒞 P}

/-- **One-label functors are known from highest parts.** -/
theorem exists_iso_of_simple_obj (hH : IsReductive k H) (hi : Function.Injective i)
    (hg : IsGroupLikeElem k g) (hloc : ∀ h : H, ∃ (n : ℕ) (a : A), i a = h * i g ^ n)
    (T : 𝒞 ⥤ FDComod k A) [T.Braided] [T.Full] [T.EssSurj] [T.Additive] [T.Linear k]
    (hP : HasTuples P) (hF : F.IsFullyFaithful)
    (hFe : F.IsExchanged) (hGe : G.IsExchanged) (hG : G.IsRigid)
    [PreservesFiniteCoproducts F.toFiber] [PreservesFiniteCoproducts G.toFiber]
    (hk : ∀ (c : k) ⦃V : FDComod k H⦄ ⦃W : 𝒞⦄ (x : F.toFunctor.obj V ⟶ G.toFunctor.obj W)
      [P.IsHomLift (𝟙 (steps 1)) x],
      F.toFunctor.map (c • 𝟙 V) ≫ x = x ≫ G.toFunctor.map (c • 𝟙 W))
    (hT : ∀ ⦃V W : 𝒞⦄ (f g : V ⟶ W), T.map f = T.map g → G.toFunctor.map f = G.toFunctor.map g)
    (hs : ∀ V : 𝒞, Simple (T.obj V) →
      Nonempty (F.toFiber.obj ((corestrict i.toCoalgHom).obj (T.obj V)) ≅ G.toFiber.obj V)) :
    ∃ e : (T ⋙ corestrict i.toCoalgHom) ⋙ F.toFunctor ≅ G.toFunctor,
      (∀ V, P.IsHomLift (𝟙 (steps 1)) (e.hom.app V)) ∧
      IsTensorator e (Functor.Monoidal.μIso (T ⋙ corestrict i.toCoalgHom)) := by
  obtain ⟨G', θ, hθ, hm, hE, hR⟩ := exists_descended hP T G hT
  let θ' : T ⋙ G'.toFiber ≅ G.toFiber := NatIso.ofComponents
    (fun V => ⟨⟨θ.hom.app V, hθ V⟩,
      ⟨θ.inv.app V, have : P.IsHomLift (𝟙 (steps 1)) (θ.app V).hom := hθ V
        IsHomLift.lift_id_inv P (steps 1) (θ.app V)⟩,
      Subtype.ext (θ.hom_inv_id_app V), Subtype.ext (θ.inv_hom_id_app V)⟩)
    fun f => Subtype.ext (θ.hom.naturality f)
  have : PreservesFiniteCoproducts (T ⋙ G'.toFiber) :=
    ⟨fun n => preservesColimitsOfShape_of_natIso θ'.symm⟩
  have := preservesFiniteCoproducts_of_comp T G'.toFiber
  have hk' (c : k) ⦃V : FDComod k H⦄ ⦃W : FDComod k A⦄ (x : F.toFunctor.obj V ⟶ G'.toFunctor.obj W)
      [P.IsHomLift (𝟙 (steps 1)) x] :
      F.toFunctor.map (c • 𝟙 V) ≫ x = x ≫ G'.toFunctor.map (c • 𝟙 W) := by
    let w := T.objObjPreimageIso W
    refine (cancel_mono (G'.toFunctor.map w.inv ≫ θ.hom.app _)).1 ?_
    have h : T.map (c • 𝟙 (T.objPreimage W)) = c • 𝟙 _ := by rw [T.map_smul, T.map_id]
    have h' : w.inv ≫ T.map (c • 𝟙 (T.objPreimage W)) = (c • 𝟙 W) ≫ w.inv := by
      rw [h, Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
    rw [Category.assoc, hk c (x ≫ G'.toFunctor.map w.inv ≫ θ.hom.app _), Category.assoc,
      Category.assoc, Category.assoc, ← map_comp_app, ← G'.toFunctor.map_comp_assoc, h',
      G'.toFunctor.map_comp_assoc]
  have hs' (V : FDComod k A) (hV : Simple V) :
      Nonempty (F.toFiber.obj ((corestrict i.toCoalgHom).obj V) ≅ G'.toFiber.obj V) := by
    let w := T.objObjPreimageIso V
    obtain ⟨j⟩ := hs _ (Simple.of_iso w)
    exact ⟨(corestrict i.toCoalgHom ⋙ F.toFiber).mapIso w.symm ≪≫ j ≪≫ (θ'.app _).symm ≪≫
      G'.toFiber.mapIso w⟩
  obtain ⟨e, he, hem⟩ := exists_iso_of_simple hH hi hg hloc hP hF hFe (hE hGe) (hR hG) hk' hs'
  refine ⟨Functor.associator _ _ _ ≪≫ isoWhiskerLeft T e ≪≫ θ, fun V => ?_,
    fun V W h _ h₁ h₂ => ?_⟩
  · have : P.IsHomLift (𝟙 (steps 1)) (e.hom.app (T.obj V) ≫ θ.hom.app V) := inferInstance
    simpa using this
  · obtain ⟨x, _, x₁, x₂⟩ := F.exists_pairMap G' hP (e.hom.app (T.obj V)) (e.hom.app (T.obj W))
    obtain ⟨y, _, y₁, y₂⟩ := G'.exists_pairMap G hP (θ.hom.app V) (θ.hom.app W)
    obtain rfl : h = x ≫ y := pair_ext hP (by simp [h₁, y₁, reassoc_of% x₁])
      (by simp [h₂, y₂, reassoc_of% x₂])
    rw [Category.assoc, hm V W y y₁ y₂, reassoc_of% hem _ _ x x₁ x₂]
    have h₃ : F.toFunctor.map ((corestrict i.toCoalgHom).map (LaxMonoidal.μ T V W)) ≫ e.hom.app _ =
      e.hom.app _ ≫ G'.toFunctor.map _ := e.hom.naturality _
    simp [reassoc_of% h₃]

end SatakeTheory.MainEquivalence
