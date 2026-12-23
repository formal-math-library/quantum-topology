import Canon.Lemmas.RefinedNotions.StratifiedComplexes.Line
import Canon.Lemmas.RefinedNotions.StratifiedComplexes.Refinement

/-!
# Sections that vanish at a point of the affine line

The sections of a constant sheaf that vanish on `Z` form a sheaf that is zero on `Z` and constant
away from `Z`. On the affine line it is constructible for the origin and its complement if `Z` is
the origin, but not if `Z` is another rational point, and it is never locally constant.

## Main results

* `RefinedNotions.StratifiedComplexes.isConstructible_lineDatum_vanishing_iff`
* `RefinedNotions.StratifiedComplexes.exists_isConstructible_lineDatum`: more sheaves are constructible
  for the two strata than for the line as its only stratum.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Scheme ZeroObject

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace RefinedNotions.StratifiedComplexes

variable (k : Type u) [Field k] {X Z U : Scheme.{u}} (i : Z ⟶ X)

/-- The sections of the constant sheaf of a field that vanish on `Z`. -/
abbrev vanishing : Sheaf X.smallEtaleTopology (ModuleCat.{u} k) :=
  kernel ((pullPushAdj k i).unit.app (constField k X))

/-- The sheaf of the sections that vanish on `Z` is zero on `Z`. -/
theorem isZero_pull_vanishing : IsZero ((pull k i).obj (vanishing k i)) := by
  let η := (pullPushAdj k i).unit.app (constField k X)
  refine IsZero.of_mono_eq_zero ((pull k i).map (kernel.ι η)) ?_
  have h := (pullPushAdj k i).left_triangle_components (constField k X)
  have h' : (pull k i).map (kernel.ι η) ≫ (pull k i).map η = 0 := by
    rw [← Functor.map_comp, kernel.condition, Functor.map_zero]
  exact ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) h.symm)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h').trans zero_comp))

variable {k i} in
/-- Direct images vanish away from the image. -/
theorem isZero_pull_push {j : U ⟶ X} [hj : Etale j] (hd : Disjoint (Set.range j) (Set.range i))
    (G : Sheaf Z.smallEtaleTopology (ModuleCat.{u} k)) :
    IsZero ((pull k j).obj ((push k i).obj G)) := by
  have h : IsZero ((MorphismProperty.Over.map ⊤ hj : U.Etale ⥤ X.Etale).op ⋙
      ((push k i).obj G).obj) := Functor.isZero _ fun V => by
    refine @ComplementaryLemmas.AdicSheaves.isZero_sections_of_isEmpty _ _ _ G _ ⟨fun p =>
      Set.disjoint_left.1 hd ⟨V.unop.hom (pullback.fst (V.unop.hom ≫ j) i p), rfl⟩
        ⟨pullback.snd (V.unop.hom ≫ j) i p, ?_⟩⟩
    exact (congrArg (fun f => f p) (pullback.condition (f := V.unop.hom ≫ j) (g := i))).symm
  obtain ⟨η, hη⟩ := ComplementaryLemmas.AdicSheaves.exists_isEtaleInverseImage j hj (F := (push k i).obj G)
    (G := 0) (h.iso ((sheafToPresheaf _ _).map_isZero (isZero_zero _)))
  obtain ⟨e⟩ := nonempty_iso_of_isEtaleInverseImage hη (isEtaleInverseImage_pull k j _)
  exact (isZero_zero _).of_iso e.symm

/-- The sheaf of the sections that vanish on `Z` is constant away from `Z`. -/
theorem nonempty_pull_vanishing_iso {j : U ⟶ X} [Etale j]
    (hd : Disjoint (Set.range j) (Set.range i)) :
    Nonempty ((pull k j).obj (vanishing k i) ≅ constField k U) := by
  let η := (pullPushAdj k i).unit.app (constField k X)
  let S : ShortComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} k)) :=
    .mk (kernel.ι η) η (kernel.condition η)
  have hS : (S.map (pull k j)).Exact := (ShortComplex.exact_kernel η).map (pull k j)
  have : Epi ((pull k j).map (kernel.ι η)) :=
    ((S.map (pull k j)).exact_iff_epi ((isZero_pull_push hd _).eq_of_tgt _ _)).1 hS
  have : IsIso ((pull k j).map (kernel.ι η)) := isIso_of_mono_of_epi _
  exact ⟨asIso ((pull k j).map (kernel.ι η)) ≪≫ pullConstantIso k j (.of k k)⟩

variable {k} in
/-- A locally constant subsheaf of the constant sheaf of a field is zero everywhere or nowhere. -/
theorem not_isLocallyConstantFinite_of_mono [ConnectedSpace X]
    {F : Sheaf X.smallEtaleTopology (ModuleCat.{u} k)} (f : F ⟶ constField k X) [Mono f]
    (hF : ¬ IsZero F) (p : Z ⟶ X) [Nonempty Z] (hp : IsZero ((pull k p).obj F)) :
    ¬ F.IsLocallyConstantFinite := fun h => by
  let P : ObjectProperty (Sheaf X.smallEtaleTopology (ModuleCat.{u} k)) :=
    fun G => G.IsLocallyConstantFinite
  let g : (⟨F, h⟩ : P.FullSubcategory) ⟶ ⟨constField k X, isLocallyConstantFinite_constField⟩ :=
    ObjectProperty.homMk f
  have : Mono g := P.ι.mono_of_mono_map (inferInstanceAs (Mono f))
  have := simple_constField (k := k) (X := X)
  have : IsIso g := isIso_of_mono_of_nonzero fun h' =>
    hF (IsZero.of_mono_eq_zero f (congrArg (fun a => a.hom) h'))
  have : IsIso f := inferInstanceAs (IsIso (P.ι.map g))
  exact not_isZero_constField (k := k) (X := Z)
    (hp.of_iso ((pullConstantIso k p (.of k k)).symm ≪≫ (pull k p).mapIso (asIso f).symm))

variable {i} in
/-- The sheaf of the sections that vanish on `Z` is not zero away from `Z`. -/
theorem not_isZero_pull_vanishing {j : U ⟶ X} [Etale j] [Nonempty U]
    (hd : Disjoint (Set.range j) (Set.range i)) : ¬ IsZero ((pull k j).obj (vanishing k i)) :=
  fun h => let ⟨e⟩ := nonempty_pull_vanishing_iso k i hd
    not_isZero_constField (k := k) (X := U) (h.of_iso e.symm)

variable (κ : Type u) [Field κ]

/-- The rational points of the affine line. -/
abbrev point (a : κ) : Spec (.of κ) ⟶ line κ :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a))

/-- The open subscheme of the affine line where a polynomial does not vanish. -/
abbrev lineOpen (f : Polynomial κ) : (line κ).Opens := PrimeSpectrum.basicOpen f

variable {κ}

theorem point_mem_lineOpen {a : κ} {f : Polynomial κ} (y : Spec (.of κ)) :
    point κ a y ∈ lineOpen κ f ↔ f.eval a ≠ 0 := by
  have h : y.asIdeal = ⊥ := Ideal.eq_bot_of_prime _
  refine (PrimeSpectrum.mem_basicOpen _ _).trans (not_congr ?_)
  change f.eval a ∈ y.asIdeal ↔ _
  rw [h, Ideal.mem_bot]

theorem nonempty_lineOpen {f : Polynomial κ} (hf : f ≠ 0) : Nonempty (lineOpen κ f) :=
  ⟨⟨⟨⊥, Ideal.isPrime_bot⟩, (PrimeSpectrum.mem_basicOpen _ _).2 hf⟩⟩

theorem disjoint_range_point {a : κ} {f : Polynomial κ} (hf : f.eval a = 0) :
    Disjoint (Set.range (lineOpen κ f).ι) (Set.range (point κ a)) := by
  rw [Scheme.Opens.range_ι]
  refine Set.disjoint_right.2 ?_
  rintro _ ⟨y, rfl⟩ h
  exact (point_mem_lineOpen y).1 h hf

/-- The sections of the constant sheaf of the line that vanish at a point are not locally
constant. -/
theorem not_isLocallyConstantFinite_vanishing (a : κ) :
    ¬ (vanishing k (point κ a)).IsLocallyConstantFinite := by
  have := nonempty_lineOpen (Polynomial.X_sub_C_ne_zero a)
  exact not_isLocallyConstantFinite_of_mono (kernel.ι _) (fun h => not_isZero_pull_vanishing k
    (disjoint_range_point (f := .X - .C a) (by simp)) ((pull k _).map_isZero h)) (point κ a)
      (isZero_pull_vanishing k _)

/-- On the affine line with the origin and its complement as strata the sections of the constant
sheaf that vanish at a point are constructible exactly if the point is the origin. -/
theorem isConstructible_lineDatum_vanishing_iff (a : κ) :
    (lineDatum κ k).IsConstructible (vanishing k (point κ a)) ↔ a = 0 := by
  refine ⟨fun h => by_contra fun ha => ?_, ?_⟩
  · let j := (punctured κ).ι
    let p : Spec (.of κ) ⟶ punctured κ := IsOpenImmersion.lift j (point κ a) (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨y, rfl⟩
      exact (point_mem_lineOpen y).2 (by simpa using ha))
    have hp : p ≫ j = point κ a := IsOpenImmersion.lift_fac _ _ _
    let f : Polynomial κ := .X * (.X - .C a)
    have := nonempty_lineOpen (mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero a))
    let w : (lineOpen κ f).toScheme ⟶ punctured κ := (line κ).homOfLE (by
      exact PrimeSpectrum.basicOpen_mul_le_left _ _)
    have hw : w ≫ j = (lineOpen κ f).ι := Scheme.homOfLE_ι _ _
    refine not_isLocallyConstantFinite_of_mono ((pull k j).map (kernel.ι _) ≫
      (pullConstantIso k j (.of k k)).hom) (fun h0 => ?_) p ?_ ((isConstructible_iff k).1 h false).1
    · refine not_isZero_pull_vanishing k (disjoint_range_point (a := a) (f := f) (by simp [f])) ?_
      rw [← hw]
      exact ((pull k w).map_isZero h0).of_iso ((pullComp k w j).app _).symm
    · refine IsZero.of_iso ?_ ((pullComp k p j).app _)
      rw [hp]
      exact isZero_pull_vanishing k _
  · rintro rfl
    refine (isConstructible_iff k).2 fun
      | true => ?_
      | false => ?_
    · have h := isZero_pull_vanishing k (point κ 0)
      exact ⟨isLocallyConstantFinite_of_isZero h, .zero h⟩
    · obtain ⟨e⟩ := nonempty_pull_vanishing_iso k (point κ 0) (j := (punctured κ).ι)
        (disjoint_range_point (f := .X) (by simp))
      exact ⟨isLocallyConstantFinite_of_iso e isLocallyConstantFinite_constField,
        isIteratedExtension_of_iso e.symm (isIteratedExtension_constantSheaf _ (.of k k))⟩

/-- The affine line as its only stratum, with the constant sheaf of a field. -/
def lineDatumOne (κ k : Type u) [Field κ] [Field k] : EtaleConstructibilityPair k (lineTo κ) :=
  oneStratum (lineTo κ) (fun _ : Unit => constField k (line κ))
    (fun _ => isLocallyConstantFinite_constField) fun _ => simple_constField

/-- More sheaves are constructible for the two strata than for the line as its only stratum. -/
theorem exists_isConstructible_lineDatum :
    ∃ F : Sheaf (line κ).smallEtaleTopology (ModuleCat.{u} k),
      (lineDatum κ k).IsConstructible F ∧ ¬ (lineDatumOne κ k).IsConstructible F :=
  ⟨vanishing k (point κ 0), (isConstructible_lineDatum_vanishing_iff k 0).2 rfl, fun h =>
    not_isLocallyConstantFinite_vanishing k 0 (isConstructible_oneStratum_iff.1 h).1⟩

end RefinedNotions.StratifiedComplexes
