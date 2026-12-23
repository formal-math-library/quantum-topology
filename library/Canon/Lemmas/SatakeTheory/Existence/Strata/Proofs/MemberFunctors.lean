import Canon.Lemmas.InfinityCat.Generation.PreservesCoproducts
import Canon.Lemmas.SatakeTheory.Existence.Duals.AttachedColimits
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.UniversalValues
import Canon.Lemmas.SatakeTheory.Existence.Proofs.Colimits.TransportColimits
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.TransportFormula

/-!
# Transport of sheaves as a functor of one member

Transport of sheaves along an operator to one colour preserves small colimits in the sheaf at each
of its inputs.  So on homotopy categories it is exact and preserves sums in each member of a tuple,
as does joining a value after a sheaf.

## Main results

* `SatakeTheory.preservesSmallColimits_varyingSheaf`: colimits in one input.
* `SatakeTheory.exists_functor_colourSheaf`, `SatakeTheory.exists_functor_member`: the functors.
* `SatakeTheory.keepsColimits_sheafTransport`: joins of values.
-/

universe u

open CategoryTheory Limits Simplicial SSet CartesianMonoidalCategory DerivedGeometry InfinityCat
  LanglandsSpectral LanglandsTheory LanglandsStatement

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {V : SSet.{u + 1}}
  {ω : V ⟶ nerve FactorisationOperation.{u + 1}} {a : V ⟶ animatedAlgebras k}
  (hV : leftFibrations (lift ω a)) [InnerFibration (sheafFamily.proj ω a)]
  {Y Z : FactorisationOperad.{u + 1}}

/-- The sheaf at one colour of an object over a tuple may be varied. -/
theorem exists_varyingSheaf (i : Fin Y.index.card)
    (A : (fibre (sheafFamily.proj ω a) (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌) :
    ∃ Φ : (Prestack.QCoh (colourPrestack hV Y i) : SSet.{u + 1}) ⟶
        fibre (sheafFamily.proj ω a) (nerveEquiv.symm Y),
      AreNaturallyEquivalent (Φ ≫ colourSheaf hV Y i) (𝟙 _) ∧ ∀ j ≠ i,
        AreNaturallyEquivalent (Φ ≫ colourSheaf hV Y j)
          (SSet.const ((colourSheaf hV Y j).app _ A)) := by
  classical
  obtain ⟨b, hb⟩ := exists_hom_positionSheaf hV (σ₀ := ComposableArrows.mk₀ Y)
    (L := (Prestack.QCoh (colourPrestack hV Y i) : SSet.{u + 1}))
    (Function.update (fun j => SSet.const ((colourSheaf hV Y j).app _ A)) i (𝟙 _))
  have := fun X : Prestack k => Prestack.quasicategory_qcoh X
  have h (j : Fin Y.index.card) {g} (hg : b ≫ positionSheaf hV (.mk₀ Y) j = g) :
      AreNaturallyEquivalent
        ((b ≫ toFibre _ _ _ (ComposableArrows.mk₀ Y)) ≫ colourSheaf hV Y j) g := by
    subst hg
    have := (isEquivalence_fromFibre (ω := ω) (a := a) Y).2.1
    exact ((toFibre_fromFibre (ω := ω) (a := a) Y).symm.comp_left b).comp_right
      (positionSheaf hV (.mk₀ Y) j)
  exact ⟨b ≫ toFibre _ _ _ (ComposableArrows.mk₀ Y),
    h i ((hb i).trans (Function.update_self _ _ _)),
    fun j hj => h j ((hb j).trans (Function.update_of_ne hj _ _))⟩

variable {hV} (hq : IsCoCartesianFibration (sheafFamily.proj ω a)) {f : Y ⟶ Z}
  (M : ∀ c, OutputMaps (π := FactorisationOperad.toFinPtd.{u + 1}) hV f c)
  (hM : ∀ c, Prestack.IsUniversallyLeftAdjointable (M c).toOutput) {i : Fin Y.index.card}
  {c : Fin Z.index.card} (hc : ∀ c', c' = c) (hi : f.index i = some c)

include M hM hc hi

/-- **Transport to one colour preserves colimits in each input.** -/
theorem preservesSmallColimits_varyingSheaf
    {Φ : (Prestack.QCoh (colourPrestack hV Y i) : SSet.{u + 1}) ⟶
      fibre (sheafFamily.proj ω a) (nerveEquiv.symm Y)}
    (hΦ : AreNaturallyEquivalent (Φ ≫ colourSheaf hV Y i) (𝟙 _))
    {x : ∀ j, (Prestack.QCoh (colourPrestack hV Y j) : SSet.{u + 1}) _⦋0⦌}
    (hx : ∀ j ≠ i, AreNaturallyEquivalent (Φ ≫ colourSheaf hV Y j) (SSet.const (x j))) :
    SSet.PreservesSmallColimits.{u} (Φ ≫ (chosenTransport hq f).functor.hom) := by
  obtain ⟨_, pr, b, t, l, ht, hl, -, e⟩ := exists_transport_colourSheaf hV hq M hM c
  have := fun X : Prestack k => Prestack.quasicategory_qcoh X
  have hE := isEquivalence_colourSheaf hV hc
  have : Quasicategory (fibreQCat (sheafFamily.proj ω a) Z).obj := hE.1
  obtain ⟨i, rfl⟩ := ((M c).mem_range i).1 hi
  refine (preservesSmallColimits_iff _).2 fun K hK D d hD => ?_
  have hD' : ι₁ ≫ D ≫ Φ = SSet.const (Φ.app _ d) := ι₁_comp_comp_eq_const Φ hD.1
  refine (hE.isColimitCocone_comp_iff (ι₁_comp_comp_eq_const _ hD.1)).1 ?_
  have key := (IsColimitCocone.comp_iff_of_areNaturallyEquivalent e hD').2 <| hl.isColimitCocone <|
    isColimitCocone_tensorPullback ht hK hD' i ?_ fun j hj => ?_
  · exact key
  · refine (IsColimitCocone.comp_iff_of_areNaturallyEquivalent hΦ hD.1).2 ?_
    rwa [Category.comp_id]
  · have h : HasInvertibleLegs (D ≫ SSet.const (x ((M c).input j))) := by
      rw [SSet.comp_const]
      exact .const _
    rw [Category.assoc]
    exact h.comp_of_areEquivalentMaps
      (hx _ fun h => hj ((M c).strictMono.injective h)).symm.areEquivalentMaps

/-- **Transport to one colour is exact in each input** and preserves sums. -/
theorem exists_functor_colourSheaf (A : StableHomotopy (isStableCategory_fibreQCat ω a Y)) :
    ∃ G : StableHomotopy (Prestack.isStableCategory_qcoh (colourPrestack hV Y i)) ⥤
        StableHomotopy (isStableCategory_fibreQCat ω a Z),
      IsExactFunctor G ∧ (∀ J : Type u, PreservesColimitsOfShape (Discrete J) G) ∧
        ∀ B, (∀ j ≠ i, Nonempty ((colourSheafHo hV Y j).obj B ≅ (colourSheafHo hV Y j).obj A)) →
          Nonempty ((sheafTransport hq f).obj B ≅ G.obj ((colourSheafHo hV Y i).obj B)) := by
  obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective A
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_varyingSheaf hV i x
  have hG := preservesSmallColimits_varyingSheaf hq M hM hc hi hΦ hΦ'
  have hX := Prestack.isStableCategory_qcoh (colourPrestack hV Y i)
  have hZ := isStableCategory_fibreQCat ω a Z
  have := hX.quasicategory
  have := hZ.quasicategory
  refine ⟨StableHomotopy.map hX hZ _, StableHomotopy.isExactFunctor_map.{u, u + 1} hG,
    DiscreteDiagram.preservesCoproducts.{u, u + 1} _ (Prestack.isCocomplete_qcoh _) fun S hS =>
      (preservesSmallColimits_iff _).1 hG _ fun _ => hS, fun B hB => ?_⟩
  have := isEquivalence_pi'_colourSheaf hV Y
  obtain ⟨n, hn⟩ := Truncated.HomotopyCategory.mk_surjective ((colourSheafHo hV Y i).obj B)
  refine ⟨(sheafTransport hq f).mapIso ((Functor.pi' fun j =>
    (hoFunctor.map (colourSheaf hV Y j)).toFunctor).preimageIso (Pi.isoMk fun j => Nonempty.some ?_)
      : B ≅ (StableHomotopy.map hX (isStableCategory_fibreQCat ω a Y) Φ).obj _)⟩
  by_cases hj : j = i
  · subst hj
    obtain ⟨e⟩ := StableHomotopy.nonempty_iso (hC := hX) (hD := hX) hΦ
    exact ⟨eqToIso hn.symm ≪≫ (e.app (hoObj n)).symm ≪≫ eqToIso (congrArg _ hn)⟩
  · obtain ⟨e⟩ := StableHomotopy.nonempty_iso (hC := hX)
      (hD := Prestack.isStableCategory_qcoh _) (hΦ' j hj)
    have h₀ := const_app_zero (X := (Prestack.QCoh (colourPrestack hV Y i) : SSet.{u + 1}))
      ((colourSheaf hV Y j).app _ x) n
    exact ⟨(hB j hj).some ≪≫ eqToIso (congrArg hoObj h₀.symm) ≪≫ (e.app (hoObj n)).symm ≪≫
      eqToIso (congrArg _ hn)⟩

variable {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} (S : LabelledSpace X hV)

include S

/-- **Transport to one colour is exact in each member** of a tuple and preserves sums. -/
theorem exists_functor_member (A : StableHomotopy (isStableCategory_fibreQCat ω a Y)) :
    ∃ G : StableHomotopy (isStableCategory_fibreQCat ω a
        (FactorisationOperad.single (Y.colour i))) ⥤
          StableHomotopy (isStableCategory_fibreQCat ω a Z),
      IsExactFunctor G ∧ (∀ J : Type u, PreservesColimitsOfShape (Discrete J) G) ∧
        ∀ B, (∀ j ≠ i, Nonempty ((sheafTransport hq (positionMap Y j)).obj B ≅
            (sheafTransport hq (positionMap Y j)).obj A)) →
          Nonempty ((sheafTransport hq f).obj B ≅
            G.obj ((sheafTransport hq (positionMap Y i)).obj B)) := by
  obtain ⟨G, hG, hG', h⟩ := exists_functor_colourSheaf hq M hM hc hi A
  choose E hE hE' e using fun j => exists_functor_restrict S hq (restrictsTo_positionMap Y j)
  have hR := isEquivalence_locusRestriction S (Y := Y)
  let R := fun j => locusRestriction S j ⊥ (Y.colour j).cluster
  have hR' : IsExactFunctor (R i) := StableHomotopy.isExactFunctor_map.{u, u + 1}
    (Prestack.preservesSmallColimits_underlyingPullback_field _)
  have hI : IsExactFunctor (R i).inv := .of_comp (I := PUnit.{1}) (H := fun _ => R i)
    (fun _ => hR') (fun A B => ⟨fun φ ψ h => (R i).map_injective (congrFun h ⟨⟩), fun φ =>
      ⟨(R i).preimage (φ ⟨⟩), funext fun _ => (R i).map_preimage _⟩⟩) fun _ =>
        .of_iso (R i).asEquivalence.counitIso.symm fun T hT => ⟨T.mor₃, hT⟩
  have := hE i
  refine ⟨E i ⋙ (R i).inv ⋙ G, (hE' i).comp (hI.comp hG), fun J => ?_, fun B hB => ?_⟩
  · have := hG' J
    infer_instance
  · obtain ⟨g⟩ := h B fun j hj => by
      obtain ⟨b⟩ := hB j hj
      obtain ⟨e⟩ := e j
      exact ⟨(R j).preimageIso (e.symm.app B ≪≫ (E j).mapIso b ≪≫ e.app A)⟩
    obtain ⟨e⟩ := e i
    exact ⟨g ≪≫ G.mapIso ((R i).asEquivalence.unitIso.app _ ≪≫ (R i).inv.mapIso (e.symm.app B))⟩

omit hM hc hi S M in
/-- **Joining a value after a sheaf is exact** in the sheaf and preserves sums. -/
theorem keepsColimits_sheafTransport [AlgebraicGeometry.IsSmoothProjectiveCurve X.hom]
    (S : LabelledSpace X hV) (hU : ∀ (σ : ComposableArrows FactorisationOperad.{u + 1} 1) c,
      HasAdjointablePush hV ((SubOperation.toOperation σ).map (pushHom c)))
    {C : Type*} [Category* C] [MonoidalCategory C]
    {F : OneLabelFunctor C (indexFunctor (sheafFamily.proj ω a))} {hP : HasTuples _} :
    F.KeepsColimits.{u} hP (hasColourStrata_sheafTransport S hq).realisation :=
  OneLabelFunctor.keepsColimits_of_transport _ fun {Y Z f b c} hc hb A => by
    choose g L hω ha h₀ h₁ hg using hU (ComposableArrows.mk₁ f)
    choose M hM using fun c => exists_outputMaps hV f ⟨L c, hω c, ha c, h₀ c, h₁ c⟩
    exact exists_functor_member hq M (fun c => hM c ▸ hg c) hc hb S A

end SatakeTheory

end
