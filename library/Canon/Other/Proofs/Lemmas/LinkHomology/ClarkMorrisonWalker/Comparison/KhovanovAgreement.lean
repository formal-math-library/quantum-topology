import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.ChangeRingDegree
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.GradedMovieMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.HomologyComposition
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.ColourParity
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.HomologyEquiv
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.EdgeDegrees
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.NormalisedLift

/-!
# Disoriented maps and Khovanov's maps

Let comparisons with the formal brackets make the disoriented map of every step the lift of a
normalised class, a formal map divided by a value that is a unit. Such values are a sign times the
quotient of phases of the ends, powers of `i`. So, with Khovanov chains read as disoriented chains
times the phase of the diagram, the disoriented map of a movie on homology is Khovanov's up to
sign, and so is that of every representation of an isotopic cobordism, formal maps being invariant
up to sign.

## Main results

* `LinkHomology.Movie.exists_gaussianClass_liftClass`;
* `ClarkMorrisonWalker.exists_equiv_khovanovHomology`.
-/

noncomputable section

open CategoryTheory

namespace Canon

open LinkHomology BarNatan LinkCobordism
open ClarkMorrisonWalker
open VirtualTangleDiagram (ofLinkDiagram gaussianBracket gaussianClass normalised changeRingHom)

attribute [local instance] Mat_.linear

variable {G : UndottedCob GaussianInt 0 ⥤ UndottedDisorientedCob GaussianInt gaussianUnitI}
  [G.Additive] (col : DrawnColouring)
  (κ : ∀ X : DrawnDiagram, FormalComparison G X.drawing.isPlanar_ofLinkDiagram)
  (hstep : ∀ (X Y : DrawnDiagram) (hX : IsSquareZero GaussianInt gaussianUnitI X.diagram)
    (hY : IsSquareZero GaussianInt gaussianUnitI Y.diagram)
    (step : MovieStep X.diagram Y.diagram), step.IsMovieStep →
      ∀ φ : disorientedComplex X.diagram hX ⟶ disorientedComplex Y.diagram hY,
        step.IsDisorientedStepMap φ → ∃ n, IsNormalisedStep col X Y step n ∧
          (HomotopyCategory.quotient _ _).map φ = (κ X).liftClass (κ Y) n)
  (hunit : ∀ (X Y : DrawnDiagram) (step : MovieStep X.diagram Y.diagram), step.IsMovieStep →
    ∀ ψ, step.IsFormalStepMap ℤ X.drawing.isPlanar_ofLinkDiagram
      Y.drawing.isPlanar_ofLinkDiagram ψ → IsUnit (colourPairing (col X) (col Y) ψ))

include hstep hunit in
/-- A disoriented movie map is the lift of a unit times the class of a formal map of the movie,
the unit of the phase of both ends. -/
theorem LinkHomology.Movie.exists_gaussianClass_liftClass {L₀ L₁ : Link}
    {T : LinkCobordism L₀ L₁} {D D' : LinkDiagram} {L L' : Link} {a b : ℝ} {V : D.Drawing L}
    {V' : D'.Drawing L'} (J : Movie T a V b V') (hsub : Set.Icc a b ⊆ Set.Icc 0 1)
    {h : IsSquareZero GaussianInt gaussianUnitI D} {h' : IsSquareZero GaussianInt gaussianUnitI D'}
    {φ : disorientedComplex D h ⟶ disorientedComplex D' h'}
    (hφ : J.IsDisorientedMovieMap GaussianInt gaussianUnitI h h' φ) :
    ∃ ψ c, J.IsFormalMovieMap ℤ V.isPlanar_ofLinkDiagram V'.isPlanar_ofLinkDiagram ψ ∧
      IsUnit c ∧ c ∈ phaseSpan ((col ⟨L, D, V⟩).weight + (col ⟨L', D', V'⟩).weight) ∧
      (HomotopyCategory.quotient _ _).map φ =
        (κ ⟨L, D, V⟩).liftClass (κ ⟨L', D', V'⟩) (c • gaussianClass ψ) := by
  induction J with
  | nil =>
    simp only [IsDisorientedMovieMap] at hφ
    subst hφ
    refine ⟨𝟙 _, 1, by simp only [IsFormalMovieMap], isUnit_one, one_mem_phaseSpan _, ?_⟩
    have e : gaussianClass (hD := V.isPlanar_ofLinkDiagram) (hD' := V.isPlanar_ofLinkDiagram)
        (𝟙 _) = 𝟙 _ := by
      rw [VirtualTangleDiagram.gaussianClass, VirtualTangleDiagram.changeRingHom_id]
      exact CategoryTheory.Functor.map_id _ _
    rw [one_smul, e]
    exact (CategoryTheory.Functor.map_id _ _).trans (FormalComparison.liftClass_id _).symm
  | @cons _ _ _ _ _ _ _ _ _ W W' init step lt hs hsw ih =>
    have hle := init.le
    simp only [IsDisorientedMovieMap] at hφ
    obtain ⟨hE, φ₁, χ, hφ₁, hχ, rfl⟩ := hφ
    obtain ⟨ψ, c, hψ, hc, hcw, hcψ⟩ := ih (fun t ht => hsub ⟨ht.1, ht.2.trans lt.le⟩) hφ₁
    have hms : MovieStep.IsMovieStep (X := ⟨_, _, W⟩) (Y := ⟨_, _, W'⟩) step :=
      ⟨_, _, T, _, _, lt, fun t ht => hsub ⟨hle.trans ht.1, ht.2⟩, hsw.isSliceAt_left, hs, hsw⟩
    obtain ⟨n, ⟨ρ, hρ, rfl⟩, hnχ⟩ := hstep ⟨_, _, W⟩ ⟨_, _, W'⟩ hE h' step hms χ hχ
    refine ⟨ψ ≫ ρ, c * Ring.inverse (colourPairing (col ⟨_, _, W⟩) (col ⟨_, _, W'⟩) ρ), ?_,
      hc.mul (hunit _ _ step hms ρ hρ).ringInverse,
      mul_mem_phaseSpan hcw (inverse_mem_phaseSpan (colourPairing_mem_phaseSpan _ _ _)), ?_⟩
    · simp only [IsFormalMovieMap]
      exact ⟨_, ψ, ρ, hψ, hρ, rfl⟩
    · rw [Functor.map_comp, hcψ, hnχ]
      refine (FormalComparison.liftClass_comp _ _ _ _ _).trans (congrArg _ ?_)
      rw [normalised, VirtualTangleDiagram.gaussianClass_comp, Linear.smul_comp, Linear.comp_smul,
        smul_smul]

namespace ClarkMorrisonWalker

omit κ hstep in
/-- **Disoriented homology is Khovanov's, the maps of isotopies agreeing up to sign**, where the
maps of steps are lifts of normalised classes of unit values and seamless discs are unambiguous. -/
theorem exists_equiv_khovanovHomology (hmap : FormalMapsExist) (hiso : FormalMapsInvariant)
    (hinj : ∀ (C : Type) [Fintype C] [DecidableEq C], Function.Injective
      (plainHom (S := DisorientedSmoothing.empty) (T := DisorientedSmoothing.ofCircles C)
        GaussianInt gaussianUnitI))
    (κ : ∀ X : DrawnDiagram,
      FormalComparison (plainFunctor GaussianInt gaussianUnitI) X.drawing.isPlanar_ofLinkDiagram)
    (hstep : ∀ (X Y : DrawnDiagram) (hX : IsSquareZero GaussianInt gaussianUnitI X.diagram)
      (hY : IsSquareZero GaussianInt gaussianUnitI Y.diagram)
      (step : MovieStep X.diagram Y.diagram), step.IsMovieStep →
        ∀ φ : disorientedComplex X.diagram hX ⟶ disorientedComplex Y.diagram hY,
          step.IsDisorientedStepMap φ → ∃ n, IsNormalisedStep col X Y step n ∧
            (HomotopyCategory.quotient _ _).map φ = (κ X).liftClass (κ Y) n)
    (hunit : ∀ (X Y : DrawnDiagram) (step : MovieStep X.diagram Y.diagram), step.IsMovieStep →
      ∀ ψ, step.IsFormalStepMap ℤ X.drawing.isPlanar_ofLinkDiagram
        Y.drawing.isPlanar_ofLinkDiagram ψ → IsUnit (colourPairing (col X) (col Y) ψ))
    (hsq : ∀ X : DrawnDiagram, IsSquareZero GaussianInt gaussianUnitI X.diagram) :
    ∃ e : ∀ (X : DrawnDiagram) r j,
        KhHomology GaussianInt gaussianUnitI X.diagram r j ≃ₗ[GaussianInt]
          khovanovHomology GaussianInt X.diagram r j,
      ∀ (X Y : DrawnDiagram) (S : LinkCobordism X.link Y.link), S.IsTrack →
        ∀ (J : S.Representation) θ', J.IsHomologyMap GaussianInt X.drawing Y.drawing θ' →
        ∀ T θ, S.IsIsotopicRelBoundary T →
          IsMovieHomologyMap (hsq X) (hsq Y) T (eulerCharacteristic S.carrier) θ →
            ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ r j x,
              θ' r j (e X r j x) =
                (ε : GaussianInt) • e Y r (j + eulerCharacteristic S.carrier) (θ r j _ x) := by
  let i : GaussianIntˣ := BarNatan.gaussianI
  let E := fun (X : DrawnDiagram) r j => (κ X).homologyEquiv hinj X.drawing.isPlanar r j
  refine ⟨fun X r j => (E X r j).symm.trans (LinearEquiv.smulOfUnit (i ^ (col X).weight)),
    fun X Y S _ J θ' hθ' T θ hST hθ => ?_⟩
  obtain ⟨K, φ, hφ, hθ⟩ := hθ
  let J₀ : S.Representation :=
    ⟨T, hST, X.diagram, Y.diagram, X.drawing, Y.drawing, K⟩
  have hd : K.degree = eulerCharacteristic S.carrier := J₀.degree_eq_eulerCharacteristic
  obtain ⟨ψ, c, hψ, hc, hcw, hcφ⟩ := K.exists_gaussianClass_liftClass col κ hstep hunit
    subset_rfl hφ
  obtain ⟨ψ₁, hψ₁, hdeg⟩ := K.exists_isFormalMovieMap_isHomogeneousMap
    (fun _ _ hD hD' s => s.exists_isFormalStepMap_isHomogeneousMap ℤ hD hD')
    X.drawing.isPlanar_ofLinkDiagram Y.drawing.isPlanar_ofLinkDiagram
  rw [hd] at hdeg
  obtain ⟨H₀⟩ := hψ.nonempty_homotopy hψ₁
  rw [VirtualTangleDiagram.gaussianClass_eq_of_homotopy H₀,
    VirtualTangleDiagram.gaussianClass, ← Functor.map_smul, FormalComparison.liftClass_quotient_map,
    FormalComparison.lift_smul] at hcφ
  have hlift : IsHomogeneous ((κ X).lift (κ Y) (h := hsq X) (h' := hsq Y)
      (changeRingHom (Int.castRingHom GaussianInt) ψ₁)) (eulerCharacteristic S.carrier) := by
    refine (κ X).isHomogeneous_lift_of_isHomogeneousMap (κ Y)
      (fun _ _ _ _ h => plainFunctor_map_mem_ofEulerChar h) fun r B B' => ?_
    exact Set.mem_of_eq_of_mem
      (VirtualTangleDiagram.changeRingHom_apply (Int.castRingHom GaussianInt) ψ₁ r B B')
      (UndottedCob.changeRing_map_mem_homDegree _ (hdeg r B B'))
  have hedge : HasHomogeneousEdges GaussianInt gaussianUnitI Y.diagram :=
    hasHomogeneousEdges_of_formalComparison (κ Y) fun _ _ _ _ h =>
      plainFunctor_map_mem_ofEulerChar h
  obtain ⟨θ₀, hθ₀⟩ := J₀.exists_isHomologyMap (R := GaussianInt)
    (V₀ := X.drawing) (V₁ := Y.drawing) hd
  obtain ⟨δ, hδ, hθδ⟩ := exists_sign_homologyMap hmap hiso X.drawing Y.drawing J₀ J hθ₀ hθ'
  obtain ⟨e₀, e₁, χ, he₀, he₁, hχ, hmk⟩ := hθ₀
  obtain ⟨σ, hσ, hψχ⟩ := Movie.exists_sign_formalMovieMap (R := GaussianInt) hψ₁ hχ
  obtain ⟨η, hη, hcη⟩ := exists_sign_of_mem_phaseSpan hcw hc
  refine ⟨δ * σ * η, by
    rcases hδ with rfl | rfl <;> rcases hσ with rfl | rfl <;> rcases hη with rfl | rfl <;> simp,
    fun r j x => ?_⟩
  obtain ⟨q, rfl⟩ := (E X r j).surjective x
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨w, hw, hwθ⟩ := (κ X).apply_homologyEquiv_of_homotopy (κ Y) hinj X.drawing.isPlanar
    Y.drawing.isPlanar hedge hlift (HomotopyCategory.homotopyOfEq _ _ hcφ) hθ v
  obtain ⟨w₀, hw₀, hw₀θ⟩ := hmk r j v
  rw [LinkDiagram.Drawing.relabelChains_eq_self he₀,
    LinkDiagram.Drawing.relabelChains_eq_self he₁] at hw₀
  have hww : (Submodule.Quotient.mk w : khovanovHomology GaussianInt Y.diagram r _) =
      (σ : GaussianInt) • Submodule.Quotient.mk w₀ := by
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
    refine mem_khovanovBoundaries_of_mem_range Y.drawing.isPlanar ?_
      (Submodule.sub_mem _ w.2 (Submodule.smul_mem _ _ w₀.2)).1
    show w.1 - (σ : GaussianInt) • w₀.1 ∈ _
    rw [hw, hw₀]
    exact hψχ v.1 (LinearMap.mem_ker.1 v.2.2)
  have hσσ : (σ : GaussianInt) * σ = 1 := by rcases hσ with rfl | rfl <;> simp
  have hηη : (η : GaussianInt) * η = 1 := by rcases hη with rfl | rfl <;> simp
  have hX : ∀ (Z : DrawnDiagram) r j y,
      ((E Z r j).symm.trans (LinearEquiv.smulOfUnit (i ^ (col Z).weight))) y =
        ((i : GaussianInt) ^ (col Z).weight) • (E Z r j).symm y := fun Z r j y => by
    rw [← Units.val_pow_eq_pow_val]
    rfl
  simp only [hX, LinearEquiv.symm_apply_apply, map_smul, hθδ, LinearMap.smul_apply]
  rw [hw₀θ, show θ r j (j + eulerCharacteristic S.carrier) (E X r j (Submodule.Quotient.mk v)) =
    c • E Y r _ (Submodule.Quotient.mk w) from hwθ, map_smul, LinearEquiv.symm_apply_apply, hww]
  simp only [smul_smul]
  congr 1
  push_cast
  calc _ = ((σ : GaussianInt) * σ) * ((η : GaussianInt) * η) *
        (δ * (i : GaussianInt) ^ (col X).weight) := by rw [hσσ, hηη]; ring
    _ = δ * σ * η * (σ * (η * (i : GaussianInt) ^ (col X).weight)) := by ring
    _ = _ := by rw [← hcη]; ring

end ClarkMorrisonWalker

end Canon

end
