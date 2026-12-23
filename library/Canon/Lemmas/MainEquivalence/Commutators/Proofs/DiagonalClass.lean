import Canon.Lemmas.LanglandsSpectral.RK1.CurveClasses.PointBundle
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.DiagonalOfLine
import Canon.Lemmas.MainEquivalence.Lines.InvertibleLines
import Canon.Lemmas.MainEquivalence.Lines.Proofs.LineClassTensor
import Canon.Lemmas.MainEquivalence.Lines.Proofs.LineTransition
import Canon.Lemmas.SatakeTheory.Tori.Modification.DiagonalTorsor

/-!
# The class of the diagonal of a curve

The inverse of the ideal of the diagonal of a curve gives a line on the pairs of points of the
curve.  It is trivial on the pairs with disjoint graphs.  On the pairs with a given second point it
is the line of that point, and its class is not zero.  So the diagonal has a class.

See more: Hartshorne, *On the de Rham cohomology of algebraic varieties*, Chapter II.

## Main results

* `SatakeTheory.MainEquivalence.exists_isDiagonalClass`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DerivedGeometry
  LanglandsStatement ClassicalLanglands Opposite LanglandsSpectral LanglandsSpectral.RK1
  LanglandsSpectral.CurveClasses SSet InfinityCat DerivedGeometry.Prestack
open AlgebraicGeometry.Autoduality (graphIdealClass pointIdealClass)
open AlgebraicGeometry.Scheme.Modules (IsGenerator)
open DerivedGeometry.ClassicalPrestack (restrictPointsι)
open KaehlerDifferential (D)
open LanglandsTheory.Kashiwara (locusPoints locusPoints_of_hom)
open LanglandsTheory.RanTuples (Labels)
open LanglandsStatement.StackLine

namespace SatakeTheory.MainEquivalence

section Pairs

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- The points of a scheme, as maps from the spectra of their algebras. -/
abbrev curvePoint (a : (schemePrestack X).objᵒᵖ) : (spectra (schemePrestack X)).obj a ⟶ X :=
  a.unop.2

/-- The pairs of points of a scheme, as points of its square. -/
abbrev curvePair (a : (pointsStack X (Labels.{u} 1)).objᵒᵖ) :
    (spectra (pointsStack X (Labels.{u} 1))).obj a ⟶ X ⊗ X :=
  lift (a.unop.2 ⟨0⟩) (a.unop.2 ⟨1⟩)

variable {X}

theorem map_curvePoint {a b : (schemePrestack X).objᵒᵖ} (f : a ⟶ b) :
    (spectra (schemePrestack X)).map f ≫ curvePoint X b = curvePoint X a :=
  f.unop.2

theorem map_curvePair {a b : (pointsStack X (Labels.{u} 1)).objᵒᵖ} (f : a ⟶ b) :
    (spectra (pointsStack X (Labels.{u} 1))).map f ≫ curvePair X b = curvePair X a :=
  (comp_lift _ _ _).trans (congrArg₂ lift (congrFun f.unop.2 ⟨0⟩) (congrFun f.unop.2 ⟨1⟩))

/-- Pairs with disjoint graphs are points of the complement of the diagonal. -/
theorem top_le_curvePair_preimage [IsSeparated X.hom] {a : (pointsStack X (Labels.{u} 1)).obj}
    (ha : locusPoints (offDiagonal X) a) : ⊤ ≤ (curvePair X (op a)).left ⁻¹ᵁ
      (graphsComplementι fun _ : PUnit.{u + 1} => 𝟙 X).left.opensRange := by
  intro t _
  let f : a.1 ⟶ CommAlgCat.of k (a.1 ⧸ nilradical a.1) :=
    CommAlgCat.ofHom (Ideal.Quotient.mkₐ k (nilradical a.1))
  let c : (pointsStack X (Labels.{u} 1)).obj := ⟨_, fun i => (algSpec _).map f.op ≫ a.2 i⟩
  have hc : c ∈ offDiagonal X := ha c ⟨f, rfl⟩ ((Ideal.isRadical_iff_quotient_reduced _).1
    (Ideal.radical_isRadical _))
  obtain ⟨s, rfl⟩ : ∃ s, ((algSpec _).map f.op).left s = t :=
    (PrimeSpectrum.comap_quotientMk_bijective_of_le_nilradical le_rfl).2 t
  have hr := (liesOffGraphs_iff_range_subset X.hom (x := (c.2 ⟨0⟩).left) (y := (c.2 ⟨1⟩).left)
    ((Over.w _).trans (Over.w _).symm)).1 hc ⟨s, rfl⟩
  have h : (graphsComplementι fun _ : PUnit.{u + 1} => 𝟙 X).left.opensRange =
      graphsComplementOpens fun _ : PUnit.{u + 1} => 𝟙 X := Scheme.Opens.opensRange_ι _
  rw [h]
  refine (mem_graphsComplementOpens _ _).2 fun _ ⟨t, ht⟩ => hr ?_
  have e₁ : (Limits.pullback.lift (𝟙 X : X ⟶ X).left (𝟙 X.left) (by simp) :
      X.left ⟶ Limits.pullback X.hom X.hom) = Limits.pullback.diagonal X.hom :=
    Limits.pullback.hom_ext ((Limits.pullback.lift_fst _ _ _).trans
      (Limits.pullback.diagonal_fst _).symm) ((Limits.pullback.lift_snd _ _ _).trans
      (Limits.pullback.diagonal_snd _).symm)
  have e₂ : ((algSpec _).map f.op ≫ curvePair X (op a)).left =
      (Limits.pullback.lift (c.2 ⟨0⟩).left (c.2 ⟨1⟩).left ((Over.w _).trans (Over.w _).symm) :
        _ ⟶ Limits.pullback X.hom X.hom) :=
    (congrArg Over.Hom.left (comp_lift ((algSpec _).map f.op) (a.2 ⟨0⟩) (a.2 ⟨1⟩))).trans
      (Over.lift_left _ _)
  exact ⟨t, (congrArg (fun g : X.left ⟶ Limits.pullback X.hom X.hom => g t) e₁.symm).trans
    (ht.trans (congrArg (fun g : _ ⟶ Limits.pullback X.hom X.hom => g s) e₂))⟩

/-- The map from a scheme to its square given by a second point. -/
abbrev secondInclusion (z : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) : X ⟶ X ⊗ X :=
  lift (𝟙 X) (toUnit X ≫ z)

theorem curvePoint_comp_secondInclusion (z : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X)
    (a : (schemePrestack X).obj) : curvePoint X (op a) ≫ secondInclusion z =
      curvePair X (op ((withSecond z).obj a)) :=
  (comp_lift _ _ _).trans (congrArg₂ lift (Category.comp_id (curvePoint X (op a)))
    (comp_toUnit_assoc (curvePoint X (op a)) z))

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {N : (X ⊗ X).left.Modules}
  {hN : N.IsInvertible}

/-- The line of the diagonal is trivial on the pairs with disjoint graphs. -/
theorem nonempty_offDiagonal_iso_trivial
    (h : Scheme.LineClass.mk N hN = (graphIdealClass (𝟙 X))⁻¹) :
    Nonempty (((ofInvertible map_curvePair hN).pullback (restrictPointsι _
      (locusPoints (offDiagonal X)) locusPoints_of_hom)).Iso (StackLine.trivial _)) := by
  have h' : Scheme.LineClass.pullback (graphsComplementι fun _ : PUnit.{u + 1} => 𝟙 X).left
      (Scheme.LineClass.mk N hN) = 1 := by
    rw [h, map_inv, inv_eq_one]
    exact Tori.along_graphsComplementι_graphIdealClass (fun _ : PUnit.{u + 1} => 𝟙 X)
  obtain ⟨θ⟩ := Scheme.LineClass.mk_eq_one_iff.1 h'
  obtain ⟨s, hs⟩ := Scheme.Modules.exists_isGenerator_of_pullback_iso_unit _ θ
  exact nonempty_pullback_ofInvertible_iso_trivial map_curvePair hN hs _
    fun a => top_le_curvePair_preimage a.2

end Pairs

attribute [local instance] DivisionRing.toRatAlgebra preadditive_hoSheaves hasShift_hoSheaves
  sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})}
  {c : unitSheaf (linePrestack k).deRham ⟶ (hoPullback (toPoint (linePrestack k).deRham)).obj L}

/-- The class of the line of an invertible module on a curve is not zero, if the module has
generators on two affine opens, and the logarithmic differential of the transition between them is
no sum of forms of the two opens. -/
theorem lineClass_ofInvertible_ne_zero [IsIntegral X.left]
    (i : L ≅ (unitSheaf (point k))⟦(2 : ℤ)⟧) (hc : c ≠ 0) {U₁ U₂ : X.left.Opens} [Nonempty U₁]
    [Nonempty U₂] [Nonempty ↑(U₁ ⊓ U₂)] (hU₁ : IsAffineOpen U₁) (hU₂ : IsAffineOpen U₂)
    (hW : IsAffineOpen (U₁ ⊓ U₂)) (hcov : U₁ ⊔ U₂ = ⊤)
    (d₁ : CoordinateSystem k Γ(X.left, U₁) (Fin 1)) (d₂ : CoordinateSystem k Γ(X.left, U₂) (Fin 1))
    (d : CoordinateSystem k Γ(X.left, U₁ ⊓ U₂) (Fin 1)) {N : X.left.Modules} (hN : N.IsInvertible)
    {n₁ : Γ(N, U₁)} {n₂ : Γ(N, U₂)} (h₁ : IsGenerator N n₁) (h₂ : IsGenerator N n₂)
    (v : Γ(X.left, U₁ ⊓ U₂)ˣ)
    (hv : N.res inf_le_right n₂ = (v : Γ(X.left, U₁ ⊓ U₂)) • N.res inf_le_left n₁)
    (hne : (↑v⁻¹ : Γ(X.left, U₁ ⊓ U₂)) • D k Γ(X.left, U₁ ⊓ U₂) v ∉
      LinearMap.range (restrictDifferentials (inf_le_left : U₁ ⊓ U₂ ≤ U₁)) ⊔
        LinearMap.range (restrictDifferentials (inf_le_right : U₁ ⊓ U₂ ≤ U₂))) :
    (ofInvertible map_curvePoint hN).lineClass c ≠ 0 := by
  have k₁ := top_le_pointHom_chartPoint hU₁ le_rfl
  have k₂ := top_le_pointHom_chartPoint hU₂ le_rfl
  have l₁ := top_le_pointHom_chartPoint hW (inf_le_left : U₁ ⊓ U₂ ≤ U₁)
  have l₂ := top_le_pointHom_chartPoint hW (inf_le_right : U₁ ⊓ U₂ ≤ U₂)
  refine lineClass_ne_zero_of_transition c i hc _ hU₁ hU₂ hW hcov d₁ d₂ d
    (span_inverseSection map_curvePoint hN h₁ (a := chartPoint hU₁) k₁)
    (span_inverseSection map_curvePoint hN h₂ (a := chartPoint hU₂) k₂) v ?_ hne
  rw [map_inverseSection map_curvePoint hN n₁ (chartRestriction hU₁ hW inf_le_left) k₁ l₁,
    map_inverseSection map_curvePoint hN n₂ (chartRestriction hU₂ hW inf_le_right) k₂ l₂]
  have h := congrArg (Scheme.Modules.pullbackSectionHom (pointHom (chartPoint hW)) N
    (top_le_pointHom_chartPoint hW le_rfl)) hv
  rw [Scheme.Modules.pullbackSection_smul, Scheme.Modules.pullbackSection_res,
    Scheme.Modules.pullbackSection_res] at h
  exact h.trans (congrArg (fun r : Γ(Spec (CommRingCat.of (chartPoint hW).1), ⊤) => r •
    Scheme.Modules.pullbackSectionHom (pointHom (chartPoint hW)) N l₁ n₁)
      (ConcreteCategory.congr_hom (fromSpec_appLE hW (top_le_pointHom_chartPoint hW le_rfl)) _))

/-- On the pairs with a given second point, the line of the diagonal has the class of the line of
that point. -/
theorem lineClass_withSecond (z : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X)
    {N : (X ⊗ X).left.Modules} {hN : N.IsInvertible}
    (h : Scheme.LineClass.mk N hN = (graphIdealClass (𝟙 X))⁻¹) {N' : X.left.Modules}
    {hN' : N'.IsInvertible} (h' : Scheme.LineClass.mk N' hN' = (pointIdealClass z)⁻¹) :
    ((ofInvertible map_curvePair hN).pullback (withSecond z)).lineClass c =
      (ofInvertible map_curvePoint hN').lineClass c := by
  have h₁ : Scheme.LineClass.pullback (secondInclusion z).left (Scheme.LineClass.mk N hN) =
      Scheme.LineClass.mk N' hN' := by
    rw [h, h', map_inv, inv_inj, show secondInclusion z = lift (𝟙 X) (toUnit X) ≫ X ◁ z by
      rw [lift_whiskerLeft]]
    refine (Scheme.LineClass.along_along _ _ _).symm.trans ?_
    rw [Autoduality.along_graphIdealClass, Category.comp_id]
    rfl
  obtain ⟨θ⟩ := Scheme.LineClass.mk_eq_mk_iff.1 h₁
  have hq {a b : (schemePrestack X).objᵒᵖ} (f : a ⟶ b) : (spectra (schemePrestack X)).map f ≫
      curvePair X (op ((withSecond z).obj b.unop)) = curvePair X (op ((withSecond z).obj a.unop)) :=
    map_curvePair ((withSecond z).map f.unop).op
  obtain ⟨i⟩ := nonempty_pullback_ofInvertible_iso map_curvePair hN (withSecond z) hq HEq.rfl
  have := hN.isQuasicoherent
  have := hN'.isQuasicoherent
  exact (lineClass_eq_of_iso c i).trans (lineClass_eq_of_iso c
    (ofInvertibleIso hq hN map_curvePoint hN'
      (FurtherNotions.StackPullback.ofQuasicoherentCompIso (curvePoint X) map_curvePoint
        (secondInclusion z) _ hq (fun a => curvePoint_comp_secondInclusion z a.unop) N ≪≫
          ofQuasicoherentIso map_curvePoint θ)))

/-- **The diagonal of a curve has a class.** -/
theorem exists_isDiagonalClass {ℓ : sheafColours (point k)}
    (i : Nonempty (ℓ ≅ (toColours _).obj ((hoObj (structureSheaf (point k)) :
      StableHomotopy (isStableCategory_qcoh (point k)))⟦(2 : ℤ)⟧))) :
    ∃ (T : sheafColours (tuplesDeRham X (Labels.{u} 1))) (τ : 𝟙_ _ ⟶ T) (χ : _)
      (H : sheafColours (point k)) (h : _) (c : ℓ ⟶ H), IsDiagonalClass τ χ h c := by
  have : IsIntegral X.left := CurveBridge.isIntegral X.hom
  obtain ⟨z⟩ := Tori.nonempty_curvePoint X
  obtain ⟨c, hc, -⟩ := exists_lineClass (Iso.refl ((unitSheaf (point k))⟦(2 : ℤ)⟧))
  obtain ⟨N, hN, h⟩ := Scheme.LineClass.mk_surjective (graphIdealClass (𝟙 X))⁻¹
  obtain ⟨U₁, U₂, _, _, _, N', hN', n₁, n₂, v, hU₁, hU₂, hW, hcov, h', hn₁, hn₂, hv, hne, hd, -⟩ :=
    exists_pointBundle z
  obtain ⟨d₁⟩ := hd U₁ (by simp)
  obtain ⟨d₂⟩ := hd U₂ (by simp)
  obtain ⟨d⟩ := hd (U₁ ⊓ U₂) (by simp)
  refine exists_isDiagonalClass_of_line i (ofInvertible map_curvePair hN)
    (nonempty_offDiagonal_iso_trivial h) (Iso.refl _) (c := c) ⟨z, ?_⟩
  rw [lineClass_withSecond z h h']
  exact lineClass_ofInvertible_ne_zero (Iso.refl _) hc hU₁ hU₂ hW hcov d₁ d₂ d hN' hn₁ hn₂ v hv hne

end SatakeTheory.MainEquivalence

end
