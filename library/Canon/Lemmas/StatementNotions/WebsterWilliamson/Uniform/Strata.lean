import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.StratumStalks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.Systems

/-!
# Uniform systems on the strata

The restriction of a uniform system to a stratum, extended by zero, is uniform.
-/

open CategoryTheory Limits Opposite DerivedCategory

noncomputable section

namespace WebsterWilliamson

open QuotientStack Weil

section

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F]

/-- The points of a scheme in an open substack form an open subset. -/
theorem exists_isOpen_iff (U : OpenPart S) (p : LisseEtale S F) :
    ∃ W : Set (PrimeSpectrum p.ring), IsOpen W ∧ ∀ {P : GeometricPoint S F} (f : P.scheme ⟶ p),
      spectrumMap f P.prime ∈ W ↔ P.point ∈ U.1 F := by
  obtain ⟨I, hI⟩ := U.2 _ p.point
  refine ⟨_, (PrimeSpectrum.isClosed_zeroLocus I).isOpen_compl, fun {P} f ↦ ?_⟩
  rw [← mapPoint_mem_iff f, hI, ← not_iff_not, Set.notMem_compl_iff]
  refine (Ideal.map_eq_bot_iff_le_ker (P.value.comp f.algHom)).symm.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact h ▸ bot_ne_top
  · exact (Ideal.eq_bot_or_top _).resolve_right h

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {R : Type} [CommRing R] [IsNoetherianRing R]
  (U : OpenPart S) {V : WeilSystem S F R}

theorem uniformSystem_leftAdjoint (hV : uniformSystem S F R V) : uniformSystem S F R
    ((restriction F U R ⋙ (restriction F U R).leftAdjoint).obj V) := fun p Z hZ hZ' ↦ by
  obtain ⟨W, hW, hW'⟩ := exists_isOpen_iff U p
  obtain h | h := (Z ∩ W).eq_empty_or_nonempty
  · exact ⟨Set.univ, isOpen_univ, by simpa using hZ'.1, fun m ↦ isConstantOver_of_isZero
      fun P f hf ↦ isZero_sheafFiber_leftAdjoint
        (fun hP ↦ h.subset ⟨hf.1, (hW' f).2 hP⟩) _ m⟩
  · obtain ⟨W', hW₁, hW₂, h'⟩ := hV p Z hZ hZ'
    refine ⟨W' ∩ W, hW₁.inter hW, hZ'.2 _ _ hW₁ hW hW₂ h, fun m ↦ ?_⟩
    have e := (shortExact_counit (Adjunction.ofIsRightAdjoint (restriction F U R)) V).map_of_exact
      (member m)
    exact prop_of_mono e.exact e.mono_f ((h' m).mono fun P hP ↦ ⟨hP.1, hP.2.1⟩)
      (isConstantOver_of_isZero fun P f hf ↦ isZero_map_cokernel _ (memberStalk P.toPoint m)
        (isIso_memberStalk_counit ((hW' f).1 hf.2.2) V m))

theorem uniformSystem_cokernel (hV : uniformSystem S F R V) : uniformSystem S F R
    ((cokernel (Adjunction.ofIsRightAdjoint (restriction F U R)).counit).obj V) :=
  have h := shortExact_counit (Adjunction.ofIsRightAdjoint (restriction F U R)) V
  prop_of_epi h.exact h.epi_g (uniformSystem_leftAdjoint U hV) hV

/-- The restrictions of a complex with uniform cohomology to the strata have uniform cohomology. -/
theorem uniformSystem_stratumPart {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {K : Plus (WeilSystem (braidStack w k) F R)}
    (hK : cohomologyProperty (uniformSystem _ F R) K) (J : Finset (Fin w.length)) :
    cohomologyProperty (uniformSystem _ F R) (stratumPart J false K) := by
  unfold Weil.stratumPart
  induction (List.finRange w.length).filter (· ∉ J) with
  | cons a _ h =>
    exact fun j ↦ ObjectProperty.prop_of_iso _
      (homologyExtensionIso F R (braidStack.letter w k a).openPart _ j).symm
        (uniformSystem_leftAdjoint (braidStack.letter w k a).openPart (h j))
  | nil =>
    induction (List.finRange w.length).filter (· ∈ J) with
    | cons a _ h =>
      exact fun j ↦ ObjectProperty.prop_of_iso _
        (nonempty_homology_closedPart_iso (braidStack.letter w k a).openPart _ j).some.symm
          (uniformSystem_cokernel (braidStack.letter w k a).openPart (h j))
    | nil => exact hK

end WebsterWilliamson
