import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.NonzeroSpectrum
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpectraLimits
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.StageConnected
import Canon.Lemmas.FoundationalLemmas.StableSpectra.Stable
import Canon.Lemmas.SatakeTheory.DerivedFoundations.Shifts

/-!
# Shifts of spectra

Spectra form a stable infinity-category, in which the `n`-th shift of a spectrum is its delay by
`n`: its term `k` is the term `k + n` of the spectrum.  So the Eilenberg–MacLane spectrum of a
group with two elements is a shift of itself only for `n = 0`.

See more: Lurie, *Higher algebra*, Sections 1.1.2 and 1.4.2.

## Main results

* `SatakeTheory.DerivedFoundations.nonempty_iso_term_of_isShift`
* `SatakeTheory.DerivedFoundations.exists_spectrum_isShift_self_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat
open InfinityFoundations (spectra staircase staircaseVertex staircaseSquare)

noncomputable section

namespace SatakeTheory.DerivedFoundations

variable {X : SSet.{u}}

/-- The term `k` of a spectrum object. -/
def term (X : SSet.{u}) (k : ℕ) : (spectra.objects X : SSet.{u}) ⟶ X :=
  (spectra.objects X).ι ≫ evalAt X (staircaseVertex k)

variable [Quasicategory X]

/-- Terms of spectrum objects respect pullback squares. -/
theorem isPullbackSquare_comp_term
    (hX : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ (c : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ X) (y : X _⦋0⦌),
      ι₁ ≫ c = p ∧ ι₀ ≫ c = const y ∧ IsFinalCone c y)
    (h₀ : ∃ z, IsZeroVertex X z) {z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (spectra.objects X : SSet.{u})}
    (hz : IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (k : ℕ) :
    IsPullbackSquare ((unitSquareTriangle 0 1).map (z ≫ term X k))
      ((unitSquareTriangle 1 0).map (z ≫ term X k)) := by
  revert z
  rw [term, spectra.objects.eq_pullbackDiagrams h₀]
  exact fun {z} hz =>
    (isPullbackSquare_pullbackDiagrams_iff hX (h₀.imp fun _ h => h.2) z).1 hz _

/-- Terms of the zero spectrum object are zero. -/
theorem isZeroVertex_term (h₀ : ∃ z, IsZeroVertex X z) {E : (spectra.objects X : SSet.{u}) _⦋0⦌}
    (hE : IsZeroVertex (spectra.objects X : SSet.{u}) E) (k : ℕ) :
    IsZeroVertex X ((term X k).app _ E) := by
  have : Quasicategory (spectra.objects X : SSet.{u}) :=
    InfinityCat.quasicategory_fullSubcomplex _
  obtain ⟨z, hz⟩ := h₀
  obtain ⟨O, hO, hO'⟩ : ∃ O, IsZeroVertex (spectra.objects X : SSet.{u}) O ∧
      (term X k).app _ O = z := by
    refine ⟨⟨_, InfinityFoundations.const_mem_spectrumObjects hz⟩,
      (SSet.isFullInclusion_infinityCat_fullSubcomplex _).isZeroVertex_of_app
        (isZeroVertex_of_evalAt fun l => ?_), ?_⟩
    · change IsZeroVertex _ ((evalAt _ l).app _ (diagramVertex (SSet.const z)))
      rwa [evalAt_app_diagramVertex, SSet.const_app_vertex]
    · exact (evalAt_app_diagramVertex (SSet.const z) (staircaseVertex k)).trans
        (SSet.const_app_vertex _ _)
  refine isZeroVertex_of_iso (x := (term X k).app _ O) ?_ (hO'.symm ▸ hz)
  exact (hoFunctor.map (term X k)).toFunctor.mapIso ((isZero_hoObj hO).iso (isZero_hoObj hE))

/-- Loop squares with the same last corner have isomorphic first corners. -/
theorem nonempty_iso_of_mem_loopDiagrams
    (hX : ∀ c : X _⦋0⦌, ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X,
      diagramVertex z ∈ (loopDiagrams X).obj (op ⦋0⦌) ∧ z.app _ (unitSquareVertex 1 1) = c)
    {z z' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X} (hz : diagramVertex z ∈ (loopDiagrams X).obj (op ⦋0⦌))
    (hz' : diagramVertex z' ∈ (loopDiagrams X).obj (op ⦋0⦌))
    (h : z.app _ (unitSquareVertex 1 1) = z'.app _ (unitSquareVertex 1 1)) :
    Nonempty (hoObj (z.app _ (unitSquareVertex 0 0)) ≅ hoObj (z'.app _ (unitSquareVertex 0 0))) := by
  have : Quasicategory (loopDiagrams X : SSet.{u}) := InfinityCat.quasicategory_fullSubcomplex
    {F | IsExactTriangle X F ∧ IsZeroVertex X (squareCorner X F 1 0)}
  have he := isEquivalence_of_trivialFibration _ (hasLiftingProperty_loopLastCorner hX)
  have := isEquivalence_hoFunctor_map he
  let Φ := fun v => (hoFunctor.map ((loopDiagrams X).ι ≫ evalAt X v)).toFunctor
  have e : ∀ (w : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) (hw : diagramVertex w ∈ (loopDiagrams X).obj (op ⦋0⦌))
      (v), (Φ v).obj (hoObj (X := (loopDiagrams X : SSet.{u})) ⟨_, hw⟩) = hoObj (w.app _ v) :=
    fun w _ v => congrArg hoObj (evalAt_app_diagramVertex w v)
  let i := (Φ (unitSquareVertex 1 1)).preimageIso
    (eqToIso ((e z hz _).trans ((congrArg hoObj h).trans (e z' hz' _).symm)))
  exact ⟨eqToIso (e z hz _).symm ≪≫ (Φ (unitSquareVertex 0 0)).mapIso i ≪≫ eqToIso (e z' hz' _)⟩

/-- **The suspension of a spectrum object is its delay.** -/
theorem nonempty_iso_term_succ
    (hX : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ (c : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ X) (y : X _⦋0⦌),
      ι₁ ≫ c = p ∧ ι₀ ≫ c = const y ∧ IsFinalCone c y)
    (h₀ : ∃ z, IsZeroVertex X z) (hS : IsStableCategory (spectra.objects X : SSet.{u}))
    {E F : (spectra.objects X : SSet.{u}) _⦋0⦌}
    (h : InfinityCat.IsSuspension (spectra.objects X : SSet.{u}) E F) (k : ℕ) :
    Nonempty (hoObj ((term X k).app _ F) ≅ hoObj ((term X (k + 1)).app _ E)) := by
  obtain ⟨G, hG, rfl, rfl⟩ := h
  rw [← loopDiagrams_eq_suspensionDiagrams hS, mem_loopDiagrams_iff] at hG
  let z := homOfVertex G ≫ term X (k + 1)
  have hz : diagramVertex z ∈ (loopDiagrams X).obj (op ⦋0⦌) := by
    rw [mem_loopDiagrams_iff, homOfVertex_diagramVertex_eq]
    exact ⟨⟨isZeroVertex_term h₀ hG.1.1 _, isPullbackSquare_comp_term hX h₀ hG.1.2 _⟩,
      isZeroVertex_term h₀ hG.2 _⟩
  have hF := (squareCorner (spectra.objects X : SSet.{u}) G 1 1).2
  rw [← diagramVertex_homOfVertex_eq (squareCorner (spectra.objects X : SSet.{u}) G 1 1).1,
    InfinityFoundations.diagramVertex_mem_spectrumObjects_iff] at hF
  have hc : ∀ (i : Fin 2) (E : (spectra.objects X : SSet.{u}) _⦋0⦌),
      (staircaseSquare k ≫ homOfVertex E.1).app _ (unitSquareVertex i i) =
          (term X (k + i)).app _ E := fun i E => by
    have hv : (staircaseSquare.{u} k).app _ (unitSquareVertex i i) = staircaseVertex (k + i) :=
      Subtype.ext (ComposableArrows.ext₀ rfl)
    exact (congrArg ((homOfVertex E.1).app _) hv).trans
      (evalAt_app_eq_homOfVertex_app E.1 (staircaseVertex (k + i))).symm
  obtain ⟨e⟩ := nonempty_iso_of_mem_loopDiagrams (InfinityFoundations.exists_loopSquare h₀ hX)
    (hF k) hz (hc 1 _)
  exact ⟨eqToIso (congrArg hoObj (hc 0 _)).symm ≪≫ e⟩

/-- **The shifts of a spectrum are its delays**: the term `k` of `E[n]` is the term `k + n` of
`E`. -/
theorem nonempty_iso_term_of_isShift (n : ℕ) {E F : spectra.{u} _⦋0⦌}
    (h : IsShift spectra.{u} n E F) (k : ℕ) :
    Nonempty (hoObj ((term (pointedObjectCategory infinityCategoryOfSpaces.{u}) k).app _ F) ≅
      hoObj ((term (pointedObjectCategory infinityCategoryOfSpaces.{u}) (k + n)).app _ E)) := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have : Quasicategory (pointedObjectCategory infinityCategoryOfSpaces.{u} : SSet.{u + 1}) :=
    fullSubcomplex_isQuasicategory _
  have hX := exists_isFinalCone_pointedObject
    FoundationalLemmas.SigmaInfinity.exists_isFinalCone_spaces_cospan.{u} ⟨_, isHomTerminal_pt⟩
  replace h : IsIteratedSuspension spectra.{u} n E F := h
  induction n generalizing E k with
  | zero =>
    obtain ⟨e⟩ := h
    exact ⟨(hoFunctor.map (term (pointedObjectCategory infinityCategoryOfSpaces.{u} : SSet.{u + 1})
      k)).toFunctor.mapIso e.symm⟩
  | succ n ih =>
    obtain ⟨G, hG, h⟩ := h
    obtain ⟨e⟩ := nonempty_iso_term_succ hX ⟨_, isZeroVertex_constPointedObject isHomTerminal_pt⟩
      FoundationalLemmas.StableSpectra.isStableCategory hG (k + n)
    exact (ih k h).map (· ≪≫ e)

/-- **The Eilenberg–MacLane spectrum of a group with two elements is not periodic**: it is its own
`n`-th shift only for `n = 0`. -/
theorem exists_spectrum_isShift_self_iff :
    ∃ E : spectra.{u} _⦋0⦌, ∀ n : ℤ, IsShift spectra.{u} n E E ↔ n = 0 := by
  obtain ⟨E, hE⟩ := FoundationalLemmas.SigmaInfinity.exists_eilenbergMacLane_spectrum.{u}
  obtain ⟨a, b, hab⟩ := FoundationalLemmas.SigmaInfinity.exists_two_classes_stage_zero.{u}
  have key : ∀ n : ℕ, 0 < n → ¬ IsShift spectra.{u} n E E := fun n hn h => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
    rw [zero_add] at h
    obtain ⟨e⟩ := nonempty_iso_term_of_isShift (m + 1) h 0
    rw [zero_add] at e
    have i : hoObj (CoherentNerve.vertexOf (EilenbergMacLaneSquares.stage (ULift.{u} (ZMod 2)) 0)) ≅
        hoObj (CoherentNerve.vertexOf
          (EilenbergMacLaneSquares.stage (ULift.{u} (ZMod 2)) (m + 1))) :=
      eqToIso (congrArg hoObj (hE 0)).symm ≪≫ (hoFunctor.map (pointedObjectCategory.forget
        infinityCategoryOfSpaces.{u})).toFunctor.mapIso e ≪≫ eqToIso (congrArg hoObj (hE (m + 1)))
    obtain ⟨a', ha'⟩ := TwoCells.exists_homMk_eq (E := kanComplexNerve.{u})
      (Truncated.HomotopyCategory.homMk a.toTruncated ≫ i.hom)
    obtain ⟨b', hb'⟩ := TwoCells.exists_homMk_eq (E := kanComplexNerve.{u})
      (Truncated.HomotopyCategory.homMk b.toTruncated ≫ i.hom)
    refine hab ((cancel_mono i.hom).1 (ha'.symm.trans (Eq.trans ?_ hb')))
    exact FoundationalLemmas.SigmaInfinity.homotopyHom_eq_of_stage_succ _ m a' b'
  refine ⟨E, fun n => ⟨fun h => ?_, ?_⟩⟩
  · by_contra hn
    have h' := IsShift.neg FoundationalLemmas.StableSpectra.isStableCategory h
    rcases Int.natAbs_eq n with e | e <;> rw [e] at h h'
    · exact key _ (Int.natAbs_pos.2 hn) h
    · exact key _ (Int.natAbs_pos.2 hn) (neg_neg (n.natAbs : ℤ) ▸ h')
  · rintro rfl
    exact ⟨Iso.refl _⟩

end SatakeTheory.DerivedFoundations
