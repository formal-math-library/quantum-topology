import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.BaseChange
import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ColourSquare
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.ProductArrows
import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.Proofs.PulledCounits

/-!
# Counits and base change

An arrow out of the inverse image of a sheaf is a counit if maps to its source are the maps of the
inverse images to its target. Counits along affine maps stay counits after base change, and those
along any map after base change along equivalences.

## Main results

* `SatakeTheory.MainEquivalence.isCounit_baseChange`: affine maps.
* `SatakeTheory.MainEquivalence.isCounit_pulledArrow`: equivalences.
-/

noncomputable section

universe u

open CategoryTheory Functor SSet DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral

namespace SatakeTheory.MainEquivalence

section

variable {C C' D D' : Type*} [Category* C] [Category* C'] [Category* D] [Category* D'] {F : C ⥤ D}

/-- Counits are the arrows with invertible transpose. -/
theorem isCounit_iff_isIso_homEquiv {G : D ⥤ C} (adj : F ⊣ G) {a : C} {y : D} (c : F.obj a ⟶ y) :
    IsCounit F c ↔ IsIso (adj.homEquiv a y c) := by
  have h (b : C) : (adj.homEquiv b y) ∘ (fun t : b ⟶ a => F.map t ≫ c) =
      fun t => t ≫ adj.homEquiv a y c := funext fun t => adj.homEquiv_naturality_left t c
  rw [isIso_iff_yoneda_map_bijective]
  refine forall_congr' fun b => ?_
  rw [← h]
  exact ((adj.homEquiv b y).bijective.of_comp_iff' _).symm

/-- Counits along an equivalence are isomorphisms. -/
theorem isIso_of_isCounit [F.IsEquivalence] {x : C} {y : D} {θ : F.obj x ⟶ y}
    (hθ : IsCounit F θ) : IsIso θ :=
  let adj := F.asEquivalence.toAdjunction
  have h : IsIso (adj.unit.app x ≫ F.inv.map θ) :=
    adj.homEquiv_unit (f := θ) ▸ (isCounit_iff_isIso_homEquiv adj θ).1 hθ
  have : IsIso (F.inv.map θ) := (isIso_comp_left_iff (adj.unit.app x) _).1 h
  isIso_of_reflects_iso θ F.inv

/-- Counits are kept by equivalences. -/
theorem isCounit_of_isEquivalence {F' : C' ⥤ D'} {M : C ⥤ C'} [M.IsEquivalence] {N : D ⥤ D'}
    [N.IsEquivalence] (e : F ⋙ N ≅ M ⋙ F') {x : C} {y : D} {θ : F.obj x ⟶ y} (hθ : IsCounit F θ) :
    IsCounit F' (a := M.obj x) (e.inv.app x ≫ N.map θ) := fun b => by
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
theorem exists_isCounit_of_comp {F₁ : C ⥤ C'} {F₂ : C' ⥤ D} [F₂.IsEquivalence] (hF : F = F₁ ⋙ F₂)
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
  exact (Function.Bijective.of_comp_iff' (FullyFaithful.ofFullyFaithful F₂).homEquiv.bijective
    _).1 (h ▸ i.homToEquiv.bijective.comp (hθ b))

end

variable {k : Type u} [Field k] [CharZero k] {T U V Q V' : Prestack k}

/-- Inverse images along a map that is a composite. -/
theorem colourPullback_eq_comp {t : T ⟶ U} {a : U ⟶ V} {s : T ⟶ V} (w : t ≫ a = s) :
    colourPullback s = colourPullback a ⋙ colourPullback t :=
  w ▸ colourPullback_comp (rfl : t ≫ a = _)

/-- Isomorphisms pull back to isomorphisms. -/
theorem isIso_pulledArrow {s : T ⟶ V} {v : V ⟶ V'} {t : T ⟶ U} {s' : U ⟶ V'} (w : t ≫ s' = s ≫ v)
    {x : sheafColours V'} {y : sheafColours U} {θ : (colourPullback s').obj x ⟶ y} (hθ : IsIso θ) :
    IsIso (pulledArrow w θ) := by
  unfold pulledArrow
  infer_instance

/-- **Counits along affine maps** are kept by base change. -/
theorem isCounit_baseChange {g : Q ⟶ V'} (hg : leftFibrations (Hom.points g))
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
  obtain ⟨h, hx⟩ := he x
  have key := RankOne.map_homEquiv_exchangeMap adj adj' e.hom θ
  rw [hx] at key
  exact (isCounit_iff_isIso_homEquiv adj' _).2 (key ▸ inferInstance)

/-- **Counits pull back to counits** along equivalences. -/
theorem isCounit_pulledArrow {s : T ⟶ V} {v : V ⟶ V'} {t : T ⟶ U} {s' : U ⟶ V'}
    (w : t ≫ s' = s ≫ v) (hv : IsPointwiseEquivalence v) (ht : IsPointwiseEquivalence t)
    {x : sheafColours V'} {y : sheafColours U} {θ : (colourPullback s').obj x ⟶ y}
    (hθ : IsCounit (colourPullback s') θ) : IsCounit (colourPullback s) (pulledArrow w θ) := by
  have := Tori.isEquivalence_colourPullback hv
  have := Tori.isEquivalence_colourPullback ht
  have h := isCounit_of_isEquivalence
    (eqToIso ((colourPullback_eq_comp w).symm.trans (colourPullback_comp (rfl : s ≫ v = _)))) hθ
  rwa [eqToIso.inv, eqToHom_app] at h

end SatakeTheory.MainEquivalence

end
