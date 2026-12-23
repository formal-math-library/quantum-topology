import Canon.Lemmas.LanglandsTheory.Tori.PointId
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.FiniteSlice
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.InverseCoefficients
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.SliceCone

/-!
# Values of crystals at cones under slices

Let `G : Y ⟶ V` be fully faithful and reach all points smooth locally, and let `c` be a cone under
the points that `R : Y ⟶ W` gives on the slice of `G` at `v`.  If a crystal on `V` and one on `W`
have the same inverse image on `Y`, then their values at `v` and at `c` are the same.

## Main definitions

* `SatakeTheory.MainEquivalence.sliceVertex`: the slice of `v` as points over `c`.

## Main results

* `SatakeTheory.MainEquivalence.IsSliceCone.nonempty_hom`: cones are transformations.
* `SatakeTheory.MainEquivalence.IsSliceCone.nonempty_slice_iso`: inverse images on the slice.
* `SatakeTheory.MainEquivalence.IsSliceCone.nonempty_value_iso`: values at cones.
-/

noncomputable section

universe u

open CategoryTheory LanglandsSpectral DerivedGeometry Opposite
open DerivedGeometry.ClassicalPrestack (dmodPullback deRhamMap elementsProj)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor (hoPull)
open SatakeTheory.CoarseFunctor.Joint (chartComplex derivedPullback derivedPullbackComp
  isInverseImageAlong_derivedPullback nonempty_hoPull_chartComplex_iso)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {Y V W : ClassicalPrestack k}
  {G : Y.toBasedCategory ⥤ᵇ V.toBasedCategory} {R : Y.toBasedCategory ⥤ᵇ W.toBasedCategory}
  {v : V.obj} {c : W.obj} {e : V.p.obj v ⟶ W.p.obj c} [IsIso e]
  {m : ∀ a : (sliceTotal G v).obj, c ⟶ R.obj a.1} (h : IsSliceCone G R v c e m)

/-- The points of the slice as points over the vertex of a cone. -/
def sliceVertex (v : V.obj) (c : W.obj) (e : V.p.obj v ⟶ W.p.obj c) [IsIso e] :
    (sliceBase v).toBasedCategory ⥤ᵇ W.toBasedCategory :=
  (ClassicalPrestack.toFunctor (W := sliceBase v) (F := coyoneda.obj (op (W.p.obj c)))
    (fun s => inv e ≫ V.p.map s.2) fun {s _} φ => (Category.assoc _ _ _).trans
      (congrArg (inv e ≫ ·) ((V.p.map_comp s.2 φ.1).symm.trans (congrArg V.p.map φ.2)))).comp
        (pointsTo c)

include h

/-- A cone under the slice of a morphism gives a transformation. -/
theorem IsSliceCone.nonempty_hom :
    Nonempty ((sliceMap G v).comp (sliceVertex v c e) ⟶ (elementsProj Y _).comp R) := by
  let t (a : (sliceTotal G v).obj) : (coyoneda.obj (op (W.p.obj c))).Elements :=
    ⟨V.p.obj (G.obj a.1), inv e ≫ V.p.map a.2⟩
  let T := (sliceMap G v).comp (sliceVertex v c e)
  let R' := (elementsProj Y (G.toFunctor ⋙ coyoneda.obj (op v))).comp R
  have hf (a : (sliceTotal G v).obj) : ∃ χ : T.obj a ⟶ R'.obj a,
      W.p.map χ = eqToHom ((T.w_obj a).trans (R'.w_obj a).symm) ∧ pointLiftHom c (t a) ≫ χ = m a :=
    (ClassicalPrestack.existsUnique_factor W (pointLiftHom c (t a)) (m a) (eqToHom _) (by
      rw [map_pointLiftHom, ← cancel_epi e, h.map_eq]
      simp only [t, Category.assoc, IsIso.hom_inv_id_assoc]
      exact congrArg (_ ≫ ·) (eqToHom_trans _ _))).exists
  choose χ hχ hχ' using hf
  refine ⟨{ app := χ, naturality := fun a b f => W.hom_ext_of_factor (pointLiftHom c (t a)) ?_ ?_,
            isHomLift' := fun a => isHomLift_id_of_map_eq _ (T.w_obj a) (R'.w_obj a) (hχ a) }⟩
  · have h₁ := Functor.congr_hom T.w f
    have h₂ := Functor.congr_hom R'.w f
    simp only [Functor.comp_map] at h₁ h₂
    refine (W.p.map_comp (T.map f) (χ b)).trans (.trans ?_ (W.p.map_comp (χ a) (R'.map f)).symm)
    rw [hχ, hχ, h₁, h₂]
    simp
  · have h₁ : pointLiftHom c (t a) ≫ T.map f = pointLiftHom c (t b) :=
      (existsUnique_pointLiftMap c _).choose_spec.1.2
    exact (Category.assoc (pointLiftHom c (t a)) (T.map f) (χ b)).symm.trans
      ((congrArg (· ≫ χ b) h₁).trans ((hχ' b).trans ((h.naturality f).symm.trans
        ((congrArg (· ≫ R'.map f) (hχ' a)).symm.trans (Category.assoc _ _ _)))))

omit [IsIso e] h in
/-- Inverse images of crystals along isomorphic maps are isomorphic. -/
theorem nonempty_hoPull_iso [CharZero k] {F F' : V.toBasedCategory ⥤ᵇ W.toBasedCategory}
    (α : F ⟶ F') : Nonempty (hoPull (deRhamMap F) ≅ hoPull (deRhamMap F')) :=
  StableHomotopy.nonempty_iso (hC := isStableCategory_qcoh W.deRham)
    (hD := isStableCategory_qcoh V.deRham)
    (LanglandsTheory.areNaturallyEquivalent_underlyingPullback_deRhamMap α)

variable [CharZero k]
  (hff : ∀ z z' : Y.obj, Function.Bijective (G.map : (z ⟶ z') → (G.obj z ⟶ G.obj z')))
  (hG : ∀ x : V.obj, IsReduced (V.p.obj x) → ∀ p : PrimeSpectrum (V.p.obj x),
    ∃ (y : V.obj) (m : x ⟶ y), (∃ z, Nonempty (G.obj z ⟶ y)) ∧
      (V.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (V.p.map m).hom.toRingHom))

include hff hG

/-- Crystals on `V` and `W` with the same inverse image on `Y` have the same inverse image on the
slice under a cone. -/
theorem IsSliceCone.nonempty_slice_iso {𝒟 : Type*} [Category* 𝒟]
    {Θ : 𝒟 ⥤ StableHomotopy (isStableCategory_qcoh V.deRham)}
    {Ξ : 𝒟 ⥤ StableHomotopy (isStableCategory_qcoh W.deRham)}
    (i : Θ ⋙ StableHomotopy.map _ (isStableCategory_qcoh Y.deRham) (dmodPullback G) ≅
      Ξ ⋙ StableHomotopy.map _ (isStableCategory_qcoh Y.deRham) (dmodPullback R)) :
    Nonempty (Θ ⋙ hoPull (deRhamMap (elementsProj V (coyoneda.obj (op v)))) ≅
      Ξ ⋙ hoPull (deRhamMap (sliceVertex v c e))) := by
  let pull {A B : ClassicalPrestack k} (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory) :=
    hoPull (deRhamMap F)
  have comp {A B C : ClassicalPrestack k} (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory)
      (F' : B.toBasedCategory ⥤ᵇ C.toBasedCategory) :
      pull F' ⋙ pull F = pull (F.comp F') :=
    (StableHomotopy.map_comp (hC := isStableCategory_qcoh C.deRham)
      (hD := isStableCategory_qcoh B.deRham) (hE := isStableCategory_qcoh A.deRham) _ _).symm
  let T := sliceVertex v c e
  let s := elementsProj V (coyoneda.obj (op v))
  let q := elementsProj Y (G.toFunctor ⋙ coyoneda.obj (op v))
  let P := pull (sliceMap G v)
  have := Prestack.quasicategory_qcoh (sliceBase v).deRham
  have := Prestack.quasicategory_qcoh (sliceTotal G v).deRham
  have : P.IsEquivalence :=
    InfinityCat.isEquivalence_hoFunctor_map (isEquivalence_dmodPullback_sliceMap hff hG v)
  obtain ⟨a⟩ := nonempty_hoPull_iso h.nonempty_hom.some
  let j : (Θ ⋙ pull s) ⋙ P ≅ (Ξ ⋙ pull T) ⋙ P :=
    Functor.isoWhiskerLeft Θ (eqToIso ((comp (sliceMap G v) s).trans (comp q G).symm)) ≪≫
      Functor.isoWhiskerRight i (pull q) ≪≫
        Functor.isoWhiskerLeft Ξ
          (eqToIso (comp q R) ≪≫ a.symm ≪≫ eqToIso (comp (sliceMap G v) T).symm)
  exact ⟨Functor.fullyFaithfulCancelRight P j⟩

/-- **Values at cones**: crystals on `V` and `W` with the same inverse image on `Y` have the same
values at a point of `V` and at a cone under its slice. -/
theorem IsSliceCone.nonempty_value_iso
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] {𝒟 : Type*} [Category* 𝒟]
    {Θ : 𝒟 ⥤ StableHomotopy (isStableCategory_qcoh V.deRham)}
    {Ξ : 𝒟 ⥤ StableHomotopy (isStableCategory_qcoh W.deRham)}
    (i : Θ ⋙ StableHomotopy.map _ (isStableCategory_qcoh Y.deRham) (dmodPullback G) ≅
      Ξ ⋙ StableHomotopy.map _ (isStableCategory_qcoh Y.deRham) (dmodPullback R))
    [Algebra.Smooth k (V.p.obj v)] [Algebra.Smooth k (W.p.obj c)] :
    Nonempty (Θ ⋙ chartComplex v ⋙ derivedPullback e.hom ≅ Ξ ⋙ chartComplex c) := by
  obtain ⟨j⟩ := h.nonempty_slice_iso hff hG i
  let T := sliceVertex v c e
  let s := elementsProj V (coyoneda.obj (op v))
  let x : (sliceBase v).obj := (⟨v, 𝟙 v⟩ : (coyoneda.obj (op v)).Elements)
  have hx : Algebra.Smooth k ((sliceBase v).p.obj x) := ‹Algebra.Smooth k (V.p.obj v)›
  let f : W.p.obj c ⟶ V.p.obj v := inv e ≫ V.p.map (𝟙 v)
  have hf : e.hom.comp f.hom = AlgHom.id k _ :=
    congrArg CommAlgCat.Hom.hom (show f ≫ e = 𝟙 _ by simp [f])
  obtain ⟨r⟩ := nonempty_hoPull_chartComplex_iso s (x := x) (𝟙 v) (φ := 𝟙 (V.p.obj v))
    (hφ := IsHomLift.id rfl)
  obtain ⟨t⟩ := nonempty_hoPull_chartComplex_iso T (x := x) (pointLiftHom c ⟨_, f⟩) (φ := f)
    (hφ := (W.exists_lift c f).choose_spec.choose_spec)
  obtain ⟨d⟩ := (isInverseImageAlong_derivedPullback (AlgHom.id k (V.p.obj v))).nonempty_id_iso
  obtain ⟨d'⟩ := (isInverseImageAlong_derivedPullback (AlgHom.id k (W.p.obj c))).nonempty_id_iso
  let w : derivedPullback f.hom ⋙ derivedPullback e.hom ≅ 𝟭 _ :=
    derivedPullbackComp _ _ ≪≫ eqToIso (congrArg derivedPullback hf) ≪≫ d'
  exact ⟨Functor.isoWhiskerRight (Functor.isoWhiskerLeft (Θ ⋙ chartComplex v) d.symm ≪≫
      Functor.isoWhiskerLeft Θ r.symm ≪≫
      Functor.isoWhiskerRight j (chartComplex x) ≪≫
      Functor.isoWhiskerLeft Ξ t) (derivedPullback e.hom) ≪≫
    Functor.isoWhiskerLeft (Ξ ⋙ chartComplex c) w⟩

end SatakeTheory.MainEquivalence

end
