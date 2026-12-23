import Canon.Lemmas.MainEquivalence.HighestParts.FixedSimples
import Canon.Lemmas.SatakeTheory.Unique.OneLabelUnique

/-!
# One-label functors on the representations of a monoid

Let `A` be the functions on a monoid that is the open part of a reductive group where a character
is not zero. A commutative monoidal functor from the representations of the monoid to the objects
over one label is the restriction of a fully faithful one on the representations of the group as
soon as the values on irreducible representations agree.

## Main results

* `SatakeTheory.MainEquivalence.exists_iso_of_simple`
-/

open CategoryTheory Functor MonoidalCategory HopfAlgebra FDComod SatakeTheory.OneLabelFunctor
  InfinityCat LanglandsStatement FactorisationOperad Limits
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

universe w v u₁ u

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {A : Type u} [CommRing A] [Bialgebra k A] {i : A →ₐc[k] H} {g : A}
  {𝒳 : Type u₁} [Category.{v} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}}
  {F : OneLabelFunctor (FDComod k H) P} {G : OneLabelFunctor (FDComod k A) P}

/-- **One-label functors on the representations of the monoid are known from the irreducible
representations.** -/
theorem exists_iso_of_simple (hH : IsReductive k H) (hi : Function.Injective i)
    (hg : IsGroupLikeElem k g) (hloc : ∀ h : H, ∃ (n : ℕ) (a : A), i a = h * i g ^ n)
    (hP : HasTuples P) (hF : F.IsFullyFaithful)
    (hFe : F.IsExchanged) (hGe : G.IsExchanged) (hG : G.IsRigid)
    [PreservesFiniteCoproducts F.toFiber] [PreservesFiniteCoproducts G.toFiber]
    (hk : ∀ (c : k) ⦃V : FDComod k H⦄ ⦃W : FDComod k A⦄ (x : F.toFunctor.obj V ⟶ G.toFunctor.obj W)
      [P.IsHomLift (𝟙 (steps 1)) x],
      F.toFunctor.map (c • 𝟙 V) ≫ x = x ≫ G.toFunctor.map (c • 𝟙 W))
    (hs : ∀ V : FDComod k A, Simple V →
      Nonempty (F.toFiber.obj ((corestrict i.toCoalgHom).obj V) ≅ G.toFiber.obj V)) :
    ∃ e : corestrict i.toCoalgHom ⋙ F.toFunctor ≅ G.toFunctor,
      (∀ V, P.IsHomLift (𝟙 (steps 1)) (e.hom.app V)) ∧
      ∀ (V W : FDComod k A)
        (h : F.pair ((corestrict i.toCoalgHom).obj V) ((corestrict i.toCoalgHom).obj W) ⟶
          G.pair V W) [P.IsHomLift (𝟙 (steps 2)) h],
        h ≫ G.fst V W = F.fst _ _ ≫ e.hom.app V → h ≫ G.snd V W = F.snd _ _ ≫ e.hom.app W →
        h ≫ G.mul V W = F.mul _ _ ≫
          F.toFunctor.map (LaxMonoidal.μ (corestrict i.toCoalgHom) V W) ≫ e.hom.app (V ⊗ W) := by
  have := hF.full_toFiber
  have := hF.faithful_toFiber
  have := isSemisimple_comod hH hi
  have hall : ∀ V : FDComod k A,
      Nonempty (F.toFiber.obj ((corestrict i.toCoalgHom).obj V) ≅ G.toFiber.obj V) := fun V => by
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨j⟩⟩ := TensorCat.IsSemisimple.isSemisimpleObject V
    have : (corestrict i.toCoalgHom).Additive := ⟨hom_ext rfl⟩
    have := preservesFiniteBiproductsOfAdditive (corestrict i.toCoalgHom)
    exact ⟨(corestrict i.toCoalgHom ⋙ F.toFiber).mapIso j ≪≫
      (isColimitOfPreserves (corestrict i.toCoalgHom ⋙ F.toFiber)
        hb.isColimit).coconePointsIsoOfNatIso (isColimitOfPreserves G.toFiber hb.isColimit)
          (Discrete.natIso fun l => (hs (S l.as) (hS l.as)).some) ≪≫ (G.toFiber.mapIso j).symm⟩
  obtain ⟨T, θ, hθ⟩ := exists_factorisation (F := F) (G := G) hF fun V => by
    obtain ⟨j⟩ := hall V
    exact ⟨_, (Fiber.fiberInclusion (p := P) (S := steps 1)).mapIso j, j.hom.2⟩
  let θ' : T ⋙ F.toFiber ≅ G.toFiber := NatIso.ofComponents
    (fun V => ⟨⟨θ.hom.app V, hθ V⟩,
      ⟨θ.inv.app V, have : P.IsHomLift (𝟙 (steps 1)) (θ.app V).hom := hθ V
        IsHomLift.lift_id_inv P (steps 1) (θ.app V)⟩,
      Subtype.ext (θ.hom_inv_id_app V), Subtype.ext (θ.inv_hom_id_app V)⟩)
    fun f => Subtype.ext (θ.hom.naturality f)
  have hT : ∀ V, Nonempty (T.obj V ≅ (corestrict i.toCoalgHom).obj V) := fun V =>
    (hall V).map fun j => F.toFiber.preimageIso (θ'.app V ≪≫ j.symm)
  obtain ⟨m, hm⟩ := exists_isTensorator hP θ hF
  obtain ⟨hmon, rfl⟩ := exists_coreMonoidal T m (hm.natural hP hF) (hm.assoc hP hF)
    ((hT (𝟙_ _)).some ≪≫ (Monoidal.εIso (corestrict i.toCoalgHom)).symm).symm
  let _ := hmon.toMonoidal
  have : PreservesFiniteCoproducts T := ⟨fun n => by
    have := preservesColimitsOfShape_of_natIso (J := Discrete (Fin n)) θ'.symm
    exact preservesColimitsOfShape_of_reflects_of_preserves T F.toFiber⟩
  have : T.Additive :=
    have := preservesBinaryBiproducts_of_preservesBinaryCoproducts T
    T.additive_of_preservesBinaryBiproducts
  have : T.Linear k := ⟨fun {V W} f c => by
    refine hF.map_injective ((cancel_mono (θ.hom.app W)).1 ?_)
    have h := hk c (F.toFunctor.map (T.map f) ≫ θ.hom.app W)
    rw [map_comp_app, Category.assoc, ← G.toFunctor.map_comp, ← map_comp_app,
      ← F.toFunctor.map_comp_assoc] at h
    simpa [map_comp_app] using h.symm⟩
  obtain ⟨ι, hι⟩ := exists_monoidal_iso_corestrict hH hi hg hloc T (hm.braiding hP hF hFe hGe hG)
    fun V _ => hT V
  let e : corestrict i.toCoalgHom ⋙ F.toFunctor ≅ G.toFunctor := isoWhiskerRight ι F.toFunctor ≪≫ θ
  have he : ∀ V, e.hom.app V = F.toFunctor.map (ι.hom.app V) ≫ θ.hom.app V := fun V => rfl
  refine ⟨e, fun V => he V ▸ inferInstance, fun V W h _ h₁ h₂ => ?_⟩
  obtain ⟨x, _, x₁, x₂⟩ := F.exists_pairMap G hP (θ.hom.app V) (θ.hom.app W)
  obtain ⟨c, _, c₁, c₂⟩ := F.exists_pairMap F hP (F.toFunctor.map (ι.hom.app V))
    (F.toFunctor.map (ι.hom.app W))
  obtain rfl : h = c ≫ x := pair_ext hP
    (by rw [h₁, Category.assoc, x₁, reassoc_of% c₁, he])
    (by rw [h₂, Category.assoc, x₂, reassoc_of% c₂, he])
  have hμ : F.toFunctor.map (ι.hom.app V ⊗ₘ ι.hom.app W) ≫ F.toFunctor.map (hmon.μIso V W).hom =
      F.toFunctor.map (LaxMonoidal.μ (corestrict i.toCoalgHom) V W) ≫
        F.toFunctor.map (ι.hom.app (V ⊗ W)) := by
    rw [← F.toFunctor.map_comp, ← F.toFunctor.map_comp]
    exact congrArg F.toFunctor.map (NatTrans.IsMonoidal.tensor (τ := ι.hom) V W).symm
  rw [Category.assoc, hm V W x x₁ x₂, reassoc_of% F.mul_natural _ _ c c₁ c₂, he, reassoc_of% hμ]

end SatakeTheory.MainEquivalence
