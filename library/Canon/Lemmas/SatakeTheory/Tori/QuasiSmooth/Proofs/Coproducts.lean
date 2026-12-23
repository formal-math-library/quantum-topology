import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.FibreProductArtin
import Canon.Lemmas.DerivedGeometry.AffineDescent.CopowerModels
import Canon.DerivedGeometry.QuasiSmooth.Basic
import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Invariance.AnimatedIso
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothWeakPushout
import Canon.Lemmas.SatakeTheory.Tori.QuasiSmooth.ClosedCells

/-!
# Quasi-smooth coproducts of animated algebras

Coproducts of animated algebras are coproducts in their homotopy category.  Those of a
quasi-smooth algebra with a smooth one, or with a free algebra on closed cells of degree one, are
quasi-smooth.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, 2.1.

## Main definitions

* `SatakeTheory.Tori.IsQuasiSmoothClass a`: a quasi-smooth semifree algebra models `a`.
* `SatakeTheory.Tori.KeepsQuasiSmooth s`: coproducts with `s` keep quasi-smoothness.

## Main results

* `SatakeTheory.Tori.keepsQuasiSmooth_of_isSmooth`: smooth algebras do.
* `SatakeTheory.Tori.keepsQuasiSmooth_of_closed`: closed cells of degree one do.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat CommDGAlgCat

noncomputable section

namespace SatakeTheory.Tori

open DerivedGeometry DerivedGeometry.CellExtension

/-- **A strongly initial vertex of a fibre product gives a coproduct** in the homotopy category of
the base. -/
theorem exists_isColimit_of_isStronglyInitial {B X₁ X₂ : SSet.{u}} [Quasicategory B]
    {r₁ : X₁ ⟶ B} {r₂ : X₂ ⟶ B} (hr₁ : leftFibrations r₁) (hr₂ : leftFibrations r₂)
    {ι₁ : X₁ _⦋0⦌} {ι₂ : X₂ _⦋0⦌} (h₁ : IsStronglyInitial ι₁) (h₂ : IsStronglyInitial ι₂)
    {w : (pullback r₁ r₂ : SSet.{u}) _⦋0⦌} (hw : IsStronglyInitial w) :
    ∃ (i₁ : hoObj (r₁.app _ ι₁) ⟶ hoObj (r₁.app _ ((pullback.fst r₁ r₂).app _ w)))
      (i₂ : hoObj (r₂.app _ ι₂) ⟶ hoObj (r₁.app _ ((pullback.fst r₁ r₂).app _ w))),
      Nonempty (IsColimit (BinaryCofan.mk i₁ i₂)) := by
  have := quasicategory_of_leftFibrations hr₁
  have := quasicategory_of_leftFibrations hr₂
  obtain ⟨k₁⟩ := h₁.nonempty_edge ((pullback.fst r₁ r₂).app _ w)
  obtain ⟨k₂⟩ := h₂.nonempty_edge ((pullback.snd r₁ r₂).app _ w)
  have h := existsUnique_of_isStronglyInitial_pullback hr₁ hr₂ h₁ h₂ hw (edgeClass k₁)
    (edgeClass k₂)
  choose t ht hu using h
  exact ⟨_, _, ⟨BinaryCofan.IsColimit.mk _ (fun {T} f g => t T.as.as f g)
    (fun {T} f g => (ht T.as.as f g).1) (fun {T} f g => (ht T.as.as f g).2)
    fun {T} f g m h₁ h₂ => hu T.as.as f g m ⟨h₁, h₂⟩⟩⟩

variable {k : Type u} [CommRing k]

/-- The homotopy category of animated algebras has coproducts. -/
instance hasBinaryCoproducts_animatedAlgebras :
    HasBinaryCoproducts (hoFunctor.obj (animatedAlgebras k : SSet.{u + 1})) :=
  have := animatedAlgebras.quasicategory k
  @hasBinaryCoproducts_of_hasColimit_pair _ _ fun {a b} => by
    obtain ⟨w, hw⟩ := animatedAlgebras.exists_isStronglyInitial_slices a.as.as b.as.as
    obtain ⟨i₁, i₂, ⟨h⟩⟩ := exists_isColimit_of_isStronglyInitial
      (altSlice.leftFibrations_forget _) (altSlice.leftFibrations_forget _)
      (HomInitial.isStronglyInitial_identity _) (HomInitial.isStronglyInitial_identity _) hw
    have e : ∀ v : (animatedAlgebras k) _⦋0⦌, v = (altSlice.forget (SSet.const v)).app _
        (sliceIdentity v) := fun v => (SSet.yonedaEquiv_const v).symm
    exact @hasColimit_of_iso _ _ _ _ _ _ (HasColimit.mk ⟨_, h⟩) (mapPairIso (F := pair a b)
      (eqToIso (congrArg hoObj (e a.as.as))) (eqToIso (congrArg hoObj (e b.as.as))))

/-- An animated algebra is quasi-smooth if a quasi-smooth semifree algebra with `H₀` of finite type
models it. -/
def IsQuasiSmoothClass (a : hoFunctor.obj (animatedAlgebras k : SSet.{u + 1})) : Prop :=
  ∃ A : (semifreeAlgebras k).Obj, Nonempty (a ≅ modelled A) ∧
    Algebra.FiniteType k A.1.zeroHomology ∧ DG.IsQuasiSmoothAlgebra A

/-- An animated algebra whose coproducts with quasi-smooth algebras are quasi-smooth. -/
def KeepsQuasiSmooth (s : hoFunctor.obj (animatedAlgebras k : SSet.{u + 1})) : Prop :=
  ∀ a, IsQuasiSmoothClass a → IsQuasiSmoothClass (a ⨿ s)

variable {s t : hoFunctor.obj (animatedAlgebras k : SSet.{u + 1})}

/-- Quasi-smoothness passes along isomorphisms. -/
theorem IsQuasiSmoothClass.of_iso (h : IsQuasiSmoothClass s) (e : t ≅ s) : IsQuasiSmoothClass t :=
  let ⟨A, ⟨i⟩, hA⟩ := h
  ⟨A, ⟨e ≪≫ i⟩, hA⟩

/-- Keeping quasi-smoothness passes along isomorphisms. -/
theorem KeepsQuasiSmooth.of_iso (h : KeepsQuasiSmooth s) (e : t ≅ s) : KeepsQuasiSmooth t :=
  fun a ha => (h a ha).of_iso (coprod.mapIso (Iso.refl a) e)

/-- Coproducts of algebras that keep quasi-smoothness keep it. -/
theorem KeepsQuasiSmooth.coprod (hs : KeepsQuasiSmooth s) (ht : KeepsQuasiSmooth t) :
    KeepsQuasiSmooth (s ⨿ t) :=
  fun a ha => (ht _ (hs a ha)).of_iso (coprod.associator a s t).symm

/-- Keeping quasi-smoothness passes to a strongly initial vertex of a fibre product. -/
theorem keepsQuasiSmooth_of_isStronglyInitial {X₁ X₂ : SSet.{u + 1}} {r₁ : X₁ ⟶ animatedAlgebras k}
    {r₂ : X₂ ⟶ animatedAlgebras k} (hr₁ : leftFibrations r₁) (hr₂ : leftFibrations r₂)
    {ι₁ : X₁ _⦋0⦌} {ι₂ : X₂ _⦋0⦌} (h₁ : IsStronglyInitial ι₁) (h₂ : IsStronglyInitial ι₂)
    {w : (pullback r₁ r₂) _⦋0⦌} (hw : IsStronglyInitial w)
    (hk₁ : KeepsQuasiSmooth (hoObj (r₁.app _ ι₁))) (hk₂ : KeepsQuasiSmooth (hoObj (r₂.app _ ι₂))) :
    KeepsQuasiSmooth (hoObj (r₁.app _ ((pullback.fst r₁ r₂).app _ w))) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨i₁, i₂, ⟨h⟩⟩ := exists_isColimit_of_isStronglyInitial hr₁ hr₂ h₁ h₂ hw
  exact (hk₁.coprod hk₂).of_iso ((coprodIsCoprod _ _).coconePointUniqueUpToIso h).symm

variable [Algebra ℚ k]

/-- **A cobase change of a cell extension of the ground ring that keeps quasi-smoothness** makes
the algebra of the extension keep it. -/
theorem keepsQuasiSmooth_of_push [IsNoetherianRing k]
    (hT : InfinityCat.IsEquivalence (toAnimated k)) (E : CellExtension (groundSemifree k).1)
    (hE : ∀ F : CellExtension (groundSemifree k).1,
      Algebra.FiniteType k (semifreeTotal F).1.zeroHomology ∧
        DG.IsQuasiSmoothAlgebra (semifreeTotal F) →
      Algebra.FiniteType k (semifreePushout F E).1.zeroHomology ∧
        DG.IsQuasiSmoothAlgebra (semifreePushout F E)) :
    KeepsQuasiSmooth (modelled (semifreeTotal E)) := by
  rintro a ⟨A, ⟨i⟩, hA⟩
  have := animatedAlgebras.quasicategory k
  have hx := isStronglyInitial_toAnimated_ground k
  have e : ∀ v : (animatedAlgebras k) _⦋0⦌, (altSlice.forget (SSet.const v)).app _
      (sliceIdentity v) = v := fun v => SSet.yonedaEquiv_const v
  let b := (toAnimated k).app _ (CoherentNerve.vertexOf (semifreeTotal E))
  obtain ⟨β⟩ := hx.nonempty_edge ((altSlice.forget (SSet.const b)).app _ (sliceIdentity b))
  obtain ⟨F, ia, v, i₁, i₂, iv, -, hv, -⟩ := AffineDescent.exists_coproduct_push hT
    (L := animatedAlgebras k) (p := 𝟙 _) (MorphismProperty.id_mem leftHornInclusions.rlp _) hx
    (altSlice.leftFibrations_forget (SSet.const a.as.as)) (altSlice.leftFibrations_forget _)
    (HomInitial.isStronglyInitial_identity _) (HomInitial.isStronglyInitial_identity b)
    (R := groundSemifree k) (Iso.refl _) E (eqToIso (congrArg hoObj (e b))) (β := edgeClass β)
    (hx.hom_eq _ _)
  choose t ht using fun z => (hv z).2
  have h : IsColimit (BinaryCofan.mk i₁ i₂) := BinaryCofan.IsColimit.mk _
    (fun {T} f g => t T.as.as (f, g)) (fun {T} f g => congrArg Prod.fst (ht T.as.as (f, g)))
    (fun {T} f g => congrArg Prod.snd (ht T.as.as (f, g))) fun {T} f g m h₁ h₂ =>
      (hv T.as.as).1 ((Prod.ext h₁ h₂).trans (ht T.as.as (f, g)).symm)
  exact ⟨_, ⟨coprod.mapIso (eqToIso (congrArg hoObj (e a.as.as).symm))
      (eqToIso (congrArg hoObj (e b).symm)) ≪≫
      (coprodIsCoprod _ _).coconePointUniqueUpToIso h ≪≫ iv⟩,
    hE F (finiteType_isQuasiSmooth_of_iso hT
      (i.symm ≪≫ eqToIso (congrArg hoObj (e a.as.as).symm) ≪≫ ia) hA)⟩

/-- **Smooth algebras keep quasi-smoothness.** -/
theorem keepsQuasiSmooth_of_isSmooth [IsNoetherianRing k]
    (hT : InfinityCat.IsEquivalence (toAnimated k)) {o s : (animatedAlgebras k) _⦋0⦌}
    (ho : IsStronglyInitial o) (e : Edge o s) (he : animatedAlgebras.IsSmooth e.edge) :
    KeepsQuasiSmooth (hoObj s) := by
  have := animatedAlgebras.quasicategory k
  have hx := isStronglyInitial_toAnimated_ground k
  obtain ⟨i⟩ := hx.nonempty_edge o
  obtain ⟨α⟩ := hx.nonempty_edge s
  obtain ⟨E, y, -⟩ := exists_modelledMap_incl hT α (X := groundSemifree k) (Iso.refl _)
  obtain ⟨j, hj⟩ := TwoCells.exists_homMk_eq y.hom
  obtain ⟨hflat, hsm⟩ := (isSmooth_toAnimated_morphismEdge_iff
    (X := groundSemifree k) (Y := semifreeTotal E) E.incl).1
      (animatedAlgebras.IsSmooth.of_homMk_eq (e' := (CoherentNerve.morphismEdge (homOfMap
        (X := groundSemifree k) (Y := semifreeTotal E) E.incl)).map (toAnimated k))
        (hx.isInvertibleEdge ho i)
        ((isInvertibleEdge_iff_isIso_class j).2 (by rw [hj]; exact Iso.isIso_hom y))
        (hx.hom_eq _ _) he)
  refine (keepsQuasiSmooth_of_push hT E fun F hF => ?_).of_iso y
  obtain ⟨hf, hs⟩ := E.isFlatMap_and_smooth_push F.incl (groundSemifree k).2 (semifreeTotal F).2
    hflat hsm
  have := hF.1
  have hft : Algebra.FiniteType k (semifreePushout F E).1.zeroHomology := by
    refine RingHom.finiteType_algebraMap.1 ?_
    rw [← (mapZeroHomology (E.push F.incl).incl).comp_algebraMap]
    exact (RingHom.FiniteType.of_finitePresentation hs.finitePresentation).comp
      (RingHom.finiteType_algebraMap.2 hF.1)
  exact ⟨hft, isQuasiSmoothAlgebra_of_smooth hf hs (semifreeTotal F).2 (semifreePushout F E).2 hF.2⟩

/-- **A closed cell of degree one keeps quasi-smoothness.** -/
theorem keepsQuasiSmooth_of_closed [IsNoetherianRing k]
    (hT : InfinityCat.IsEquivalence (toAnimated k)) (E : CellExtension (groundSemifree k).1)
    [Finite E.Index] (hdeg : ∀ j, E.degree j = 1) (hd : ∀ j, E.total.obj.d (E.gen j) = 0) :
    KeepsQuasiSmooth (modelled (semifreeTotal E)) :=
  keepsQuasiSmooth_of_push hT E fun F hF =>
    have : Finite (E.push F.incl).Index := inferInstanceAs (Finite E.Index)
    (E.push F.incl).finiteType_isQuasiSmooth_total hdeg (fun j => by
      rw [← E.pushHom_gen F.incl, ← (E.pushHom F.incl).hom.map_d, hd, map_zero])
      (semifreeTotal F).2 hF

/-- The ground ring is quasi-smooth. -/
theorem isQuasiSmoothClass_ground [IsNoetherianRing k] :
    IsQuasiSmoothClass (modelled (groundSemifree k)) := by
  have hft : Algebra.FiniteType k (groundSemifree k).1.zeroHomology :=
    Algebra.FiniteType.of_surjective (Algebra.ofId k _) fun a => by
      obtain ⟨⟨(r : k), hr⟩, rfl⟩ := (Ideal.Quotient.mk_surjective :
        Function.Surjective (CommDGAlgCat.toZeroHomology (groundSemifree k).1)) a
      exact ⟨r, rfl⟩
  have : Algebra.FiniteType k (groundAlgebra k).zeroHomology := hft
  exact ⟨_, ⟨Iso.refl _⟩, hft, (isQuasiSmoothAlgebra_iff (groundGenerators k)).2
    ⟨Amplitude.isExactAfterTensor _ fun N _ _ d hd w hw hdw =>
        ⟨0, fun i => i.elim, Finsupp.ext fun i => i.elim⟩,
      0, fun i => i.elim0, fun i => i.elim0, fun w hw hdw =>
        ⟨fun i => i.elim0, 0, zero_mem _, Finsupp.ext fun i => i.elim⟩⟩⟩

/-- **An algebra that keeps quasi-smoothness is quasi-smooth.** -/
theorem KeepsQuasiSmooth.isQuasiSmoothClass [IsNoetherianRing k]
    (hs : KeepsQuasiSmooth s) : IsQuasiSmoothClass s := by
  have := animatedAlgebras.quasicategory k
  have hx := isStronglyInitial_toAnimated_ground k
  let g : hoFunctor.obj (animatedAlgebras k : SSet.{u + 1}) := modelled (groundSemifree k)
  have h : IsInitial g := IsInitial.ofUniqueHom
    (fun z => edgeClass (hx.nonempty_edge z.as.as).some) fun z _ => hx.hom_eq (y := z.as.as) _ _
  have := (BinaryCofan.isColimit_iff_isIso_inr h (BinaryCofan.mk coprod.inl coprod.inr)).1
    ⟨coprodIsCoprod g s⟩
  exact (hs g isQuasiSmoothClass_ground).of_iso (@asIso _ _ _ _ coprod.inr this)

end SatakeTheory.Tori

end
