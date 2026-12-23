import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.BaseChange
import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ColourSquare
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.SheafWeights
import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.Proofs.PulledCounits

/-!
# Counits and inverse images

Counits along the inverse image of sheaves under an affine map stay counits after base change, and
those under any map after base change along an equivalence.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*,
Proposition 3.10.

## Main results

* `SatakeTheory.IsCounit.baseChange`: base change of affine maps.
* `SatakeTheory.IsCounit.pulledArrow`: base change along equivalences.
-/

universe u

open CategoryTheory Functor SSet InfinityCat InfinityCat.Operators DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral

noncomputable section

namespace SatakeTheory

section

variable {C C' D D' : Type*} [Category* C] [Category* C'] [Category* D] [Category* D'] {F : C ⥤ D}

/-- Counits are the arrows whose transposes are invertible. -/
theorem isCounit_iff_isIso_homEquiv {G : D ⥤ C} (adj : F ⊣ G) {a : C} {y : D} (c : F.obj a ⟶ y) :
    IsCounit F c ↔ IsIso (adj.homEquiv a y c) := by
  have h : ∀ b, (fun t : b ⟶ a => F.map t ≫ c) =
      (adj.homEquiv b y).symm ∘ fun t => t ≫ adj.homEquiv a y c := fun b => funext fun t =>
    (Equiv.eq_symm_apply _).2 (adj.homEquiv_naturality_left t c)
  refine ⟨fun hc => isIso_of_yoneda_map_bijective _ fun b => ?_, fun hc b => ?_⟩
  · have := hc b
    rw [h] at this
    exact (Function.Bijective.of_comp_iff' (adj.homEquiv b y).symm.bijective _).1 this
  · rw [h]
    exact (adj.homEquiv b y).symm.bijective.comp
      (asIso (adj.homEquiv a y c)).homToEquiv.bijective

/-- Counits along an equivalence are isomorphisms. -/
theorem IsCounit.isIso_of_isEquivalence [F.IsEquivalence] {x : C} {y : D} {θ : F.obj x ⟶ y}
    (hθ : IsCounit F θ) : IsIso θ := by
  have h := (isCounit_iff_isIso_homEquiv F.asEquivalence.toAdjunction θ).1 hθ
  have h' := F.asEquivalence.toAdjunction.homEquiv_unit (f := θ)
  have : IsIso (F.asEquivalence.inverse.map θ) :=
    (isIso_comp_left_iff (F.asEquivalence.toAdjunction.unit.app x) _).1 (h' ▸ h)
  exact isIso_of_reflects_iso θ F.asEquivalence.inverse

/-- Counits are kept by equivalences. -/
theorem IsCounit.of_isEquivalence {F' : C' ⥤ D'} {M : C ⥤ C'} [M.IsEquivalence] {N : D ⥤ D'}
    [N.IsEquivalence] (e : F ⋙ N ≅ M ⋙ F') {x : C} {y : D} {θ : F.obj x ⟶ y} (hθ : IsCounit F θ) :
    IsCounit F' (a := M.obj x) (e.inv.app x ≫ N.map θ) := by
  intro b
  let i := M.objObjPreimageIso b
  let m := ((FullyFaithful.ofFullyFaithful M).homEquiv (X := M.objPreimage b) (Y := x)).trans
    i.homFromEquiv
  refine (Function.Bijective.of_comp_iff _ m.bijective).1 ?_
  have h := ((F'.mapIso i.symm ≪≫ (e.app (M.objPreimage b)).symm).symm.homFromEquiv.bijective.comp
    (FullyFaithful.ofFullyFaithful N).homEquiv.bijective).comp (hθ (M.objPreimage b))
  convert h using 1
  funext t
  simpa [m, Iso.homFromEquiv] using
    congrArg (F'.map i.inv ≫ ·) (e.inv.naturality_assoc t (N.map θ))

/-- A counit along a composite with an equivalence comes from one along the first functor. -/
theorem IsCounit.exists_of_comp {F₁ : C ⥤ C'} {F₂ : C' ⥤ D} [F₂.IsEquivalence] (hF : F = F₁ ⋙ F₂)
    {x : C} {y : D} {θ : F.obj x ⟶ y} (hθ : IsCounit F θ) :
    ∃ (z : C') (d : F₁.obj x ⟶ z) (i : y ≅ F₂.obj z), IsCounit F₁ d ∧
      θ ≫ i.hom = eqToHom (congr_obj hF x) ≫ F₂.map d := by
  subst hF
  let i := (F₂.objObjPreimageIso y).symm
  refine ⟨_, F₂.preimage (θ ≫ i.hom), i, fun b => ?_, by simp⟩
  have h : (F₂.map ∘ fun t : b ⟶ x => F₁.map t ≫ F₂.preimage (θ ≫ i.hom)) =
      i.homToEquiv ∘ fun t => (F₁ ⋙ F₂).map t ≫ θ := by
    funext t
    simp [Iso.homToEquiv]
  have hb := i.homToEquiv.bijective.comp (hθ b)
  rw [← h] at hb
  exact (Function.Bijective.of_comp_iff'
    (FullyFaithful.ofFullyFaithful F₂).homEquiv.bijective _).1 hb

end

variable {k : Type u} [Field k] [CharZero k] {T U V Q V' : Prestack k}

/-- Inverse images along a composite. -/
theorem colourPullback_comp {t : T ⟶ U} {a : U ⟶ V} {s : T ⟶ V} (w : t ≫ a = s) :
    colourPullback s = colourPullback a ⋙ colourPullback t := by
  have h : ofSymMon (isSymmetricMonoidalFunctor_pullback s) =
      (ofSymMon (isSymmetricMonoidalFunctor_pullback a)).comp
        (ofSymMon (isSymmetricMonoidalFunctor_pullback t)) :=
    OperatorMap.ext' ((congrArg (fun f : _ ⟶ _ => (SSet.hoFunctor.map f).toFunctor)
      ((congrArg Prestack.pullback w.symm).trans (pullback_comp t a))).trans
        (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _)))
  exact congrArg (colourFunctor _ _) h

/-- Isomorphisms pull back to isomorphisms. -/
theorem isIso_pulledArrow {s : T ⟶ V} {v : V ⟶ V'} {t : T ⟶ U} {s' : U ⟶ V'} (w : t ≫ s' = s ≫ v)
    {x : sheafColours V'} {y : sheafColours U} {θ : (colourPullback s').obj x ⟶ y} (hθ : IsIso θ) :
    IsIso (pulledArrow w θ) := by
  unfold pulledArrow
  infer_instance

/-- **Counits along affine maps** are kept by base change. -/
theorem IsCounit.baseChange {g : Q ⟶ V'} (hg : leftFibrations (Hom.points g))
    (ha : IsAffineMorphism (Hom.points g)) {m : V ⟶ V'} {a : U ⟶ V} {b : U ⟶ Q} (w : b ≫ g = a ≫ m)
    (sq : IsPullback (Hom.points b) (Hom.points a) (Hom.points g) (Hom.points m))
    {x : sheafColours V'} {y : sheafColours Q} {θ : (colourPullback g).obj x ⟶ y}
    (hθ : IsCounit (colourPullback g) θ) : IsCounit (colourPullback a) (pulledArrow w θ) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have := pointSlice.quasicategory_base V'
  have hal : leftFibrations (Hom.points a) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.{u + 1}.rlp) sq hg
  have haa : IsAffineMorphism (Hom.points a) :=
    ha.of_isPullback_over hg V'.property (by rw [Hom.points_proj m]; exact V.property) sq
  obtain ⟨Γ, adj, -⟩ := exists_affineProjection hm g hg ha
  obtain ⟨Γ', adj', -⟩ := exists_affineProjection hm a hal haa
  obtain ⟨e, -, he, hE⟩ := RankOne.exists_baseChangeSquare hm g hg ha m w sq
  have := hE adj adj' y
  have := (isCounit_iff_isIso_homEquiv adj θ).1 hθ
  refine (isCounit_iff_isIso_homEquiv adj' _).2 ?_
  obtain ⟨h, hx⟩ := he x
  have key := RankOne.map_homEquiv_exchangeMap adj adj' e.hom θ
  rw [hx] at key
  exact key ▸ inferInstance

/-- **Counits pull back to counits** along equivalences. -/
theorem IsCounit.pulledArrow {s : T ⟶ V} {v : V ⟶ V'} {t : T ⟶ U} {s' : U ⟶ V'}
    (w : t ≫ s' = s ≫ v) (hv : IsPointwiseEquivalence v) (ht : IsPointwiseEquivalence t)
    {x : sheafColours V'} {y : sheafColours U} {θ : (colourPullback s').obj x ⟶ y}
    (hθ : IsCounit (colourPullback s') θ) :
    IsCounit (colourPullback s) (SatakeTheory.pulledArrow w θ) := by
  have := Tori.isEquivalence_colourPullback hv
  have := Tori.isEquivalence_colourPullback ht
  have h := hθ.of_isEquivalence
    (eqToIso ((colourPullback_comp w).symm.trans (colourPullback_comp rfl)))
  rw [eqToIso.inv, eqToHom_app] at h
  exact h

end SatakeTheory

end
