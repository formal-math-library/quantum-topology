import Canon.Lemmas.FoundationalLemmas.SiftedComplete.Binary
import Canon.Lemmas.InfinityCat.Operators.TensorRight
import Canon.Lemmas.SatakeTheory.Existence.Haar.Proofs.ColourRetracts
import Canon.Lemmas.SatakeTheory.Existence.Proofs.Colimits.FibreTensor
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.SheafMaps
import Canon.Lemmas.SatakeTheory.HeckeAssembly.TensorPairs

/-!
# Tensoring with a fixed object over a tuple

The objects over a tuple of colours, in a family of sheaves on spaces over the operations, have
sheaves at the colours.  Tensoring with a fixed object is tensoring with its sheaves, and pullback
along maps of spaces is pullback of the sheaves.

## Main definitions and results

* `SatakeTheory.sheavesAt`: the sheaves at a colour, in the monoidal homotopy category.
* `SatakeTheory.nonempty_sheavesAt_pullback`: pullback.
* `SatakeTheory.nonempty_sheavesAt_tensor`: tensoring with a fixed object.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral LanglandsTheory
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open SatakeTheory.LocalHecke (colourIdentity)

noncomputable section

namespace SatakeTheory

section

variable {A A' B Q Q' : SSet.{u}} [Quasicategory A] [Quasicategory Q'] {𝒟 𝒟' : Type*}
  [Category* 𝒟] [Category* 𝒟'] {t : ((truncation 2).obj Q).HomotopyCategory ⥤ 𝒟}
  {t' : ((truncation 2).obj Q').HomotopyCategory ⥤ 𝒟'} {w : 𝒟 ⥤ 𝒟'}

/-- Functors on homotopy categories of equivalent composites. -/
theorem nonempty_mapHomotopyCategory_iso {F : A ⟶ A'} {c' : A' ⟶ Q'} {c : A ⟶ Q} {v : Q ⟶ Q'}
    (h : AreNaturallyEquivalent (F ≫ c') (c ≫ v))
    (e : mapHomotopyCategory ((truncation 2).map v) ⋙ t' ≅ t ⋙ w) :
    Nonempty (mapHomotopyCategory ((truncation 2).map F) ⋙
      mapHomotopyCategory ((truncation 2).map c') ⋙ t' ≅
        (mapHomotopyCategory ((truncation 2).map c) ⋙ t) ⋙ w) := by
  obtain ⟨j⟩ := h.nonempty_iso_hoFunctor
  have h₁ := congrArg Cat.Hom.toFunctor (hoFunctor.map_comp F c')
  have h₂ := congrArg Cat.Hom.toFunctor (hoFunctor.map_comp c v)
  exact ⟨Functor.isoWhiskerRight (eqToIso h₁.symm ≪≫ j ≪≫ eqToIso h₂) t' ≪≫
    Functor.isoWhiskerLeft (mapHomotopyCategory ((truncation 2).map c)) e⟩

/-- The same, when one of the maps is a composite. -/
theorem nonempty_mapHomotopyCategory_comp_iso {F : A ⟶ A'} {c' : A' ⟶ Q'} {s : A ⟶ B} {c : B ⟶ Q}
    {v : Q ⟶ Q'} (h : AreNaturallyEquivalent (F ≫ c') ((s ≫ c) ≫ v))
    (e : mapHomotopyCategory ((truncation 2).map v) ⋙ t' ≅ t ⋙ w) :
    Nonempty (mapHomotopyCategory ((truncation 2).map F) ⋙
      mapHomotopyCategory ((truncation 2).map c') ⋙ t' ≅
        mapHomotopyCategory ((truncation 2).map s) ⋙
          (mapHomotopyCategory ((truncation 2).map c) ⋙ t) ⋙ w) := by
  have h' := congrArg Cat.Hom.toFunctor (hoFunctor.map_comp s c)
  exact (nonempty_mapHomotopyCategory_iso h e).map (· ≪≫ eqToIso (congrArg (· ⋙ t ⋙ w) h'))

omit [Quasicategory A] in
/-- Equivalent maps, followed by the inverse of an equivalence. -/
theorem areNaturallyEquivalent_comp_inverse [Quasicategory B] {T : A ⟶ A'} {u : A ⟶ B} {r : B ⟶ A'}
    {f : A' ⟶ B} {p : B ⟶ Q'} (hu : AreNaturallyEquivalent T (u ≫ r))
    (h : AreNaturallyEquivalent (𝟙 _) (r ≫ f)) :
    AreNaturallyEquivalent (T ≫ f ≫ p) (u ≫ p) := by
  have h₁ := (h.symm.comp_left u).comp_right p
  rw [Category.comp_id] at h₁
  simpa only [Category.assoc] using (hu.comp_right (f ≫ p)).trans (by simpa using h₁)

end

variable {k : Type u} [Field k] [CharZero k] {V V' L : SSet.{u + 1}}
  {ω : V ⟶ nerve FactorisationOperation.{u + 1}} {a : V ⟶ animatedAlgebras k}
  {ω' : V' ⟶ nerve FactorisationOperation.{u + 1}} {a' : V' ⟶ animatedAlgebras k}
  [InnerFibration (sheafFamily.proj ω a)] [InnerFibration (sheafFamily.proj ω' a')]
  (hV : leftFibrations (lift ω a)) (hV' : leftFibrations (lift ω' a'))
  (Y : FactorisationOperad.{u + 1}) (i : Fin Y.index.card)

/-- **The sheaves at a colour** of the objects over a tuple, in the monoidal homotopy category. -/
def sheavesAt : ((truncation 2).obj (fibre (sheafFamily.proj ω a)
    (nerveEquiv.symm Y) : SSet.{u + 1})).HomotopyCategory ⥤ sheafColours (colourPrestack hV Y i) :=
  mapHomotopyCategory ((truncation 2).map (colourSheaf hV Y i)) ⋙ toSheafColours _

/-- Over a tuple with one colour this is an equivalence. -/
theorem isEquivalence_sheavesAt (hi : ∀ i', i' = i) : (sheavesAt hV Y i).IsEquivalence := by
  have h₁ : (mapHomotopyCategory ((truncation 2).map (colourSheaf hV Y i))).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_colourSheaf hV hi)
  have h₂ : (toSheafColours (colourPrestack hV Y i)).IsEquivalence :=
    isEquivalence_underlyingToColours (LanglandsSpectral.sheafTensor _)
  exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h₁ h₂

/-- **Pullback along maps of spaces** is pullback of the sheaves at the colours. -/
theorem nonempty_sheavesAt_pullback {g : V' ⟶ V} (hω : g ≫ ω = ω') (ha : g ≫ a = a') :
    Nonempty (mapHomotopyCategory ((truncation 2).map (fibreMap (sheafFamily.pullback g hω ha)
        (sheafFamily.pullback_proj g hω ha) (nerveEquiv.symm Y))) ⋙ sheavesAt hV' Y i ≅
      sheavesAt hV Y i ⋙
        colourPullback (operationPrestackMap hω ha hV hV' (colourIdentity Y i))) := by
  have := (isEquivalence_fromFibre (ω := ω) (a := a) Y).1
  have := (isStableCategory_qcoh (colourPrestack hV' Y i)).quasicategory
  exact nonempty_mapHomotopyCategory_iso
    (areNaturallyEquivalent_fibreMap_colourSheaf hV hV' hω ha Y i)
    (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback
      (operationPrestackMap hω ha hV hV' (colourIdentity Y i)))).symm

omit [InnerFibration (sheafFamily.proj ω' a')] in
/-- **Tensoring with a fixed object** over a tuple is tensoring with its sheaf at the colour. -/
theorem nonempty_sheavesAt_tensor (τ : PointwiseTensor (moduleFamilyProj k)) [Quasicategory L]
    {s T : L ⟶ (fibre (sheafFamily.proj ω a) (nerveEquiv.symm Y) : SSet.{u + 1})}
    {κ : (fibre (sheafFamily.proj ω a) (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌}
    (hT : T ≫ Subcomplex.ι _ = lift s (SSet.const κ) ≫ fibrePair _ _ _ ≫ sheafTensor ω a τ) :
    Nonempty (mapHomotopyCategory ((truncation 2).map T) ⋙ sheavesAt hV Y i ≅
      mapHomotopyCategory ((truncation 2).map s) ⋙ sheavesAt hV Y i ⋙
        tensorRight ((sheavesAt hV Y i).obj (HomotopyCategory.mk κ))) := by
  have := (isEquivalence_fromFibre (ω := ω) (a := a) Y).1
  have := (isEquivalence_fromFibre (ω := ω) (a := a) Y).2.1
  have := (isStableCategory_qcoh (colourPrestack hV Y i)).quasicategory
  have := isSymmetricMonoidal_qcoh (colourPrestack hV Y i)
  let C := LanglandsSpectral.sheafTensor (colourPrestack hV Y i)
  let c := colourSheaf hV Y i
  obtain ⟨u, hu, hr⟩ := exists_isPointwiseTensorOf_colourSheaf hV τ hT
  obtain ⟨x, pr, v, h⟩ := hr i
  obtain ⟨M, hM⟩ := FoundationalLemmas.exists_isTensorProduct C
  obtain ⟨x', pr', v', h'⟩ := exists_isPointwiseTensorOf_pair hM
    (areNaturallyEquivalent_refl (lift (s ≫ c) (SSet.const κ ≫ c) ≫ M))
  have e₁ : AreNaturallyEquivalent (T ≫ c) (u ≫ positionSheaf hV (.mk₀ Y) i) :=
    areNaturallyEquivalent_comp_inverse hu (toFibre_fromFibre (ω := ω) (a := a) Y)
  have e₂ := h.areNaturallyEquivalent h' fun j => by
    fin_cases j <;> exact areNaturallyEquivalent_refl _
  let N := lift (𝟙 _) (SSet.const (c.app _ κ)) ≫ M
  have e₃ : lift (s ≫ c) (SSet.const κ ≫ c) ≫ M = (s ≫ c) ≫ N := by
    rw [← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const, SSet.const_comp]
  obtain ⟨j⟩ := nonempty_tensorRight_iso (C := C) hM (c.app _ κ)
  exact nonempty_mapHomotopyCategory_comp_iso (e₃ ▸ e₁.trans e₂) j.symm

end SatakeTheory

end
