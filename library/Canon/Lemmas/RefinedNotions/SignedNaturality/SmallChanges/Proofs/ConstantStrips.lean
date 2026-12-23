/-
Two paths whose joining has only constant strips of index zero have one signed complex.
-/
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.Parity
import Canon.Lemmas.RefinedNotions.SignedNaturality.ChangedPaths.Proofs.ConstantSigns
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.LowStrips
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.TranslateInverses
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.StripChanges

/-!
# Constant strips

Suppose that all strips of index zero of a family of paths are constant, for the generators of a set
and the strips that avoid the basepoint.  Then each generator has exactly one of them, its sign is
one, and the map of the strips is the identity.  So the two ends of the family have one signed
complex, and the isomorphism of the two is the identity.

## Main definitions

* `RefinedNotions.SignedNaturality.HasConstantStrips`: the strips between two generators are constant.

## Main results

* `RefinedNotions.SignedNaturality.surfaceStrips_eq_id`: the strips make the identity.
* `RefinedNotions.SignedNaturality.surfaceComplex_eq_of_hasConstantStrips`: the two complexes.
* `RefinedNotions.SignedNaturality.exists_changeIso_eq_eqToIso`: the isomorphism.
-/

open CategoryTheory Set Filter Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open FarFloer.Signs (memberSign)
open FloerAnalysis.Continuation (IsPathJoining)
open FloerAnalysis.Degeneration (Gen Cls familyPoints)
open HeegaardFloer.WhitneyPath (classEquiv)
open scoped Manifold ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- The class of the constant discs has the sign one. -/
theorem ClassCharacter.disc_refl {S : Type*} [TopologicalSpace S] {d : ℕ}
    (χ : ClassCharacter S d) {a b : Fin d → Circle → S} (x : Gen a b) :
    χ.disc (x := x) (x' := x)
      ((classEquiv x.2 x.2).symm (Path.Homotopic.Quotient.refl _)) = 1 := by
  have h := χ.disc_juxtapose (x := x) (y := x) (z := x)
    ((classEquiv x.2 x.2).symm (Path.Homotopic.Quotient.refl _))
    ((classEquiv x.2 x.2).symm (Path.Homotopic.Quotient.refl _))
  rw [(juxtapose_refl x.2 x.2 _).1] at h
  exact (mul_eq_left.1 h.symm)

variable {D : PointedDiagram} {m : Fin D.k}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
  (χ : ClassCharacter D.Surface D.d)

/-- The family of paths `K` *has constant strips* from `x` to `y`: its strips of index zero that
avoid the basepoint are constant. -/
def HasConstantStrips (m : Fin D.k)
    (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (x y : D.Generator) : Prop :=
  ∀ φ : Cls D.lower D.upper x y, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0 →
    IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ 0 →
      ∀ u ∈ familyPoints K x y φ, ∀ z z', u z = u z'

/-- A constant strip. -/
theorem eq_const_of_mem_familyPoints {x y : D.Generator} {φ : Cls D.lower D.upper x y}
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ familyPoints K x y φ) (h : ∀ z z', u z = u z') :
    u = ContinuousMap.const _ x.1 ∧ x = y := by
  obtain ⟨-, hW, -⟩ := hu
  have h₀ : u ⟨-Complex.I, by simp⟩ = x.1 := hW.1 _ rfl
  have h₁ : u ⟨Complex.I, by simp⟩ = y.1 := hW.2.1 _ rfl
  exact ⟨ContinuousMap.ext fun z => (h z _).trans h₀,
    Subtype.ext (h₀.symm.trans ((h _ _).trans h₁))⟩

/-- Between two generators there are no constant strips. -/
theorem HasConstantStrips.strips_eq_zero {x y : D.Generator} (h : HasConstantStrips m K x y)
    (hxy : x ≠ y) : strips (a := D.lower) (b := D.upper) χ K (D.w m) x y = 0 := by
  by_contra hne
  obtain ⟨t, ht⟩ := exists_strip_of_strips_ne_zero hne
  exact hxy (eq_const_of_mem_familyPoints t.2.2 (h _ t.1.2 ht _ t.2.2)).2

/-- **The constant strip** of a generator has the number one. -/
theorem HasConstantStrips.strips_eq_one {x : D.Generator} (A : AnalyticData D)
    (hK : IsPathJoining K J₀ J₁ T) (hA : ∀ t, A.IsPath (K t)) (h : HasConstantStrips m K x x)
    (hc : IsSmoothFamily D.lower ∧ IsSmoothFamily D.upper ∧ Crosses D.lower D.upper) :
    strips (a := D.lower) (b := D.upper) χ K (D.w m) x x = 1 := by
  obtain ⟨ι, ⟨hm, hi⟩, hι, e⟩ := NICE.exists_constClass A hK x
  refine (dif_pos hc).trans ((finsum_eq_single _ (⟨⟨⟨ι, hi⟩, _, hι⟩, hm _ (A.w_mem m)⟩ :
    {t : Strip D.lower D.upper K x x // IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper)
      (D.w m) t.1.1 0}) fun t ht => (ht ?_).elim).trans ?_)
  · obtain ⟨⟨⟨φ, hφ⟩, u, hu⟩, hn⟩ := t
    obtain rfl := (eq_const_of_mem_familyPoints hu (h φ hφ hn u hu)).1
    obtain rfl : φ = ι := hu.2.choose_spec.1.symm.trans hι.2.choose_spec.1
    rfl
  · show (χ.disc ι : ℤ) * memberSign (a := x) (b := x) _ K ι _ = 1
    rw [memberSign_const A _ (isTamedPath_complexPath D) hK hA hι fun _ => rfl, mul_one, e,
      χ.disc_refl (a := D.lower) (b := D.upper) x, Units.val_one]

/-- Between complexes that are equal one map makes one morphism. -/
theorem ClassComplex.hom_eq_comp_eqToHom {C C' C'' : ClassComplex} (e : C' = C'')
    {f : (C.basis →₀ ℤ) →ₗ[ℤ] (C'.basis →₀ ℤ)} {f' : (C.basis →₀ ℤ) →ₗ[ℤ] (C''.basis →₀ ℤ)}
    (hf : HEq f f') (h : C.IsMap C' f) (h' : C.IsMap C'' f') :
    ClassComplex.hom f' h' = ClassComplex.hom f h ≫ eqToHom (congrArg ClassComplex.group e) := by
  subst e
  obtain rfl := eq_of_heq hf
  simp

section Surface

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {X : MarkedSurface D.Surface} {A : AnalyticData D}
  {S : Set D.Generator} {W : C(D.Surface, Circle)} {P Q : SurfacePath D X} {L : ℝ → SurfacePath D X}
  (hS : IsDiscSetting D .hat S)
  (hL : IsLowRegularJoining (markedData X A) 3 (markedGenerator D X '' S) L P Q T)
  (h : ∀ x ∈ markedGenerator D X '' S, ∀ y ∈ markedGenerator D X '' S,
    HasConstantStrips (D := markedDiagram D X) m L x y)
include hS hL h

open Classical in
/-- The numbers of constant strips. -/
theorem strips_eq_ite (χ : ClassCharacter X.Carrier D.d) {x : (markedDiagram D X).Generator}
    (hx : x ∈ markedGenerator D X '' S) (y : (markedDiagram D X).Generator) :
    strips (a := (markedDiagram D X).lower) (b := (markedDiagram D X).upper) χ L
      ((markedDiagram D X).w m) x y = if x = y then 1 else 0 := by
  have hy : HasConstantStrips (D := markedDiagram D X) m L x y := fun φ =>
    h x hx y (((isDiscSetting_marked X hS).closed x y ⟨φ⟩).1 hx) φ
  split_ifs with hxy
  · subst hxy
    exact hy.strips_eq_one (D := markedDiagram D X) χ (markedData X A) hL.joins hL.isPath
      (isSmoothFamily_and_crosses (markedMulti (twoFamilies D) X) (i := 0) (j := 1) (by decide))
  · exact hy.strips_eq_zero (D := markedDiagram D X) χ hxy

variable (W) in
/-- The strips make the identity. -/
theorem surfaceStrips_eq_id : surfaceStrips D W m S L = LinearMap.id := by
  classical
  have := D.finite_generator
  refine LinearMap.toAddMonoidHom_injective (Finsupp.addHom_ext fun x r => Finsupp.ext fun y => ?_)
  refine (matrixMap_single_apply _ _ _ _).trans ?_
  rw [strips_eq_ite hS hL h _ (mem_image_of_mem _ x.2)]
  simp [(markedGenerator D X).injective.eq_iff, Subtype.ext_iff, Finsupp.single_apply]

variable (H : HasTranslateIsos W m S) (hk : D.k = 1) (hP : IsSurfaceRegular A P)
  (hQ : IsSurfaceRegular A Q)
include H hk hP hQ

/-- **The complexes** of the two paths are equal. -/
theorem surfaceComplex_eq_of_hasConstantStrips :
    surfaceComplex D W m S P = surfaceComplex D W m S Q := by
  classical
  obtain ⟨U⟩ := nonempty_translate A hk
  obtain ⟨G, hGS, hG⟩ := exists_matching U hk hS.closed
  have HX := H.hasTranslateHoms U hGS (hG _ hS) X
  obtain ⟨G', v, v', V, θ, hθ, hGS'⟩ := exists_torsion_of_isTranslatePair
    (D := markedMulti U.multi X) (i := 0) (j := 2) (l := 1)
    (markedMultiData (M := U.multi) X U.data) m hk (by decide)
    ⟨_, _, _, isWaveTranslate_marked X U.isWaveTranslate, _,
      markedPoint_top X U.isWaveTranslate U.top_eq, matchesAlong_marked X hGS⟩
  have hU := fun {P : SurfacePath D X} (h : IsSurfaceRegular A P) =>
    IsSurfaceRegular.of_pair (M := U.multi) (i := 0) (j := 1) (hij := by decide) (A := A)
      U.metric_eq U.nearDiagonal_subset h
  have key := differential_stripMap_of_isLowRegularJoining (D := markedMulti U.multi X)
    (Δ := markedMultiData (M := U.multi) X U.data) (χ := sideTwist (M := U.multi) W {0} X) V hθ hGS'
    HX.corner (fun _ => HX.hasHatTop _) (hU hP) (hU hQ)
    ⟨hL.joins, fun t => U.isPath (hL.isPath t), hL.bot, hL.top, hL.members⟩
  have : Finite ((markedMulti U.multi X).Generator 0 1) := (markedDiagram D X).finite_generator
  have hid : stripMap (D := markedMulti U.multi X) (sideTwist (M := U.multi) W {0} X) m L
      (markedPoint U.multi X 0 1 '' S) = LinearMap.id := by
    refine LinearMap.toAddMonoidHom_injective (Finsupp.addHom_ext fun x r =>
      Finsupp.ext fun y => (matrixMap_single_apply _ _ _ _).trans ?_)
    refine (congrArg (r * ·) (strips_eq_ite hS hL h (sideTwist (M := U.multi) W {0} X) x.2
      y.1)).trans ?_
    obtain rfl | hxy := eq_or_ne x y
    · exact (congrArg (r * ·) (if_pos rfl)).trans ((mul_one r).trans Finsupp.single_eq_same.symm)
    · exact (congrArg (r * ·) (if_neg fun e => hxy (Subtype.ext e))).trans
        ((mul_zero r).trans (Finsupp.single_eq_of_ne' hxy).symm)
  refine surfaceComplex_eq (M := U.multi) (i := 0) (j := 1) (by decide) fun x hx y hy => ?_
  have e := DFunLike.congr_fun (key (Finsupp.single ⟨_, mem_image_of_mem _ hx⟩ 1))
    ⟨_, mem_image_of_mem _ hy⟩
  rw [hid] at e
  exact ((matrixMap_single_apply _ _ _ _).trans (one_mul _)).symm.trans
    (e.symm.trans ((matrixMap_single_apply _ _ _ _).trans (one_mul _)))

/-- **The isomorphism** of the two paths is the identity. -/
theorem exists_changeIso_eq_eqToIso :
    ∃ e, changeIso (W := W) (m := m) hk hS hP hQ = eqToIso e := by
  have e := surfaceComplex_eq_of_hasConstantStrips hS hL h H hk hP hQ
  refine ⟨congrArg ClassComplex.group e, Iso.ext ?_⟩
  have hl : (1 : Fin 3) ∉ ({0} : Set (Fin 3)) := by simp
  obtain ⟨U⟩ := nonempty_translate A hk
  obtain ⟨G, hGS, hG⟩ := exists_matching U hk hS.closed
  have HX := H.hasTranslateHoms U hGS (hG _ hS) X
  have hU := fun {P : SurfacePath D X} (h : IsSurfaceRegular A P) =>
    IsSurfaceRegular.of_pair (M := U.multi) (i := 0) (j := 1) (hij := by decide) (A := A)
      U.metric_eq U.nearDiagonal_subset h
  obtain ⟨R, hR⟩ := exists_regularPath (markedMultiData (M := U.multi) X U.data)
    (show (0 : Fin 3) ≠ 2 by decide)
  obtain ⟨V, hV⟩ := exists_regularPath (markedMultiData (M := U.multi) X U.data)
    (show (2 : Fin 3) ≠ 1 by decide)
  obtain ⟨θ, hθ⟩ := exists_isHatTop_surface (M := U.multi) (i := 2) (j := 1) (by decide)
    (HX.hasHatTop _ hV)
  obtain ⟨J, F, rfl, rfl, rfl, hF⟩ := exists_isRegularFamily_of_isPath
    (D := markedMulti U.multi X) (Δ := markedMultiData (M := U.multi) X U.data) (i := 0) (j := 2)
    (l := 1) (by decide) (by decide) (by decide) hR.path hV.path (hU hP).path
  obtain ⟨J', eR, eV, rfl⟩ := exists_trianglePaths_eq (D := markedMulti U.multi X) (i := 0) (j := 2)
    (l := 1) (by decide) (by decide) (J 0 2) (J 2 1) Q
  obtain ⟨F', hF', e'⟩ := exists_surfaceUpper_eq (M := U.multi) (i := 0) (j := 2) (l := 1) (W := W)
    (mem_singleton _) hl HX.corner hR hV ⟨hL.joins, fun t => U.isPath (hL.isPath t), hL.bot,
      hL.top, hL.members⟩ eR eV hF
  obtain ⟨h₁, hφ₁⟩ := isSurfaceUpperHom_hom (M := U.multi) (i := 0) (j := 2) (l := 1) (W := W)
    (by decide) (by decide) (by decide) (mem_singleton _) (by simp) hl HX.corner hR hV (hU hP) hF hθ
  have key := isSurfaceUpperHom_hom (M := U.multi) (i := 0) (j := 2) (l := 1) (W := W) (by decide)
    (by decide) (by decide) (mem_singleton _) (by simp) hl HX.corner (by rwa [eR]) (by rwa [eV])
    (hU hQ) hF' (by rwa [eV])
  rw [eR] at key
  obtain ⟨h₂, hφ₂⟩ := key
  have : IsIso (ClassComplex.hom _ h₁) := H.isIso hGS (hG _ hS) hR (hU hP) hφ₁
  have hid := (e' θ).trans ((congrArg (· ∘ₗ _) (surfaceStrips_eq_id W hS hL h)).trans
    (LinearMap.id_comp _))
  exact (cancel_epi (ClassComplex.hom _ h₁)).1 ((HX.comp_change U.metric_eq U.nearDiagonal_subset hR
    hφ₁ hφ₂ (isSurfaceChange_changeIso hk hS hP hQ)).trans
      (ClassComplex.hom_eq_comp_eqToHom e (heq_of_eq hid.symm) h₁ h₂))

end Surface

end RefinedNotions.SignedNaturality
