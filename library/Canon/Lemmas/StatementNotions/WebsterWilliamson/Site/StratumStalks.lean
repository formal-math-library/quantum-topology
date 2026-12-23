import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.MemberStalks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.StratumParts
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Strata

/-!
# The stalks of the restrictions of a complex to the strata
-/

open CategoryTheory Limits DerivedCategory StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open QuotientStack Weil

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {R : Type} [CommRing R] {P : GeometricPoint S F} {U : OpenPart S}

variable (U) in
/-- The cohomology of the restriction of a complex to a closed substack. -/
theorem nonempty_homology_closedPart_iso (K : Plus (WeilSystem S F R)) (j : ℤ) :
    Nonempty ((Plus.homologyFunctor _ j).obj
      ((Weil.closedPart F R U false ⋙ (closedImage F R _).mapDerivedPlus).obj K) ≅
        (cokernel (Adjunction.ofIsRightAdjoint (restriction F U R)).counit).obj
          ((Plus.homologyFunctor _ j).obj K)) := by
  let adj := Adjunction.ofIsRightAdjoint (restriction F U R)
  obtain ⟨_, _⟩ := exact_cokernel_counit adj
    (Adjunction.ofIsLeftAdjoint (restriction F U R))
  let : HasDerivedCategory (restriction F U R).kernel.FullSubcategory :=
    inferInstanceAs (HasDerivedCategory (ClosedSystem F R U))
  obtain ⟨e⟩ := nonempty_leftAdjoint_rightDerived_iso adj
  exact ⟨(Plus.homologyFunctor _ j).mapIso (e.app K) ≪≫
    (homologyRightDerivedIso (cokernel adj.counit) j).app K⟩

section

variable (K : Plus (WeilSystem S F R)) (j : ℤ) {n : ℕ}
  (f : frobeniusPoint^[n] P.toPoint ≅ P.toPoint)

/-- The extension by zero from an open substack does not change the stalks at its points. -/
theorem nonempty_systemStalk_extension_iso (hP : P.point ∈ U.1 F) :
    Nonempty ((systemStalk f).obj ((Plus.homologyFunctor _ j).obj
      (((restriction F U R).mapDerivedPlus ⋙ Weil.extension F R _ false).obj K)) ≅
        (systemStalk f).obj ((Plus.homologyFunctor _ j).obj K)) := by
  let adj := Adjunction.ofIsRightAdjoint (restriction F U R)
  let e := homologyExtensionIso F R U K j
  have := isIso_systemStalk_map f (adj.counit.app ((Plus.homologyFunctor _ j).obj K))
    (isIso_memberStalk_counit hP _)
  exact ⟨(systemStalk f).mapIso e ≪≫ @asIso _ _ _ _ _ this⟩

/-- The restriction to a closed substack does not change the stalks at its points. -/
theorem nonempty_systemStalk_closedPart_iso (hP : P.point ∉ U.1 F) :
    Nonempty ((systemStalk f).obj ((Plus.homologyFunctor _ j).obj
      ((Weil.closedPart F R U false ⋙ (closedImage F R _).mapDerivedPlus).obj K)) ≅
        (systemStalk f).obj ((Plus.homologyFunctor _ j).obj K)) := by
  obtain ⟨e⟩ := nonempty_homology_closedPart_iso U K j
  have := isIso_systemStalk_map f ((cokernel.π (Adjunction.ofIsRightAdjoint
    (restriction F U R)).counit).app ((Plus.homologyFunctor _ j).obj K))
      (isIso_memberStalk_cokernel_π hP _)
  exact ⟨(systemStalk f).mapIso e ≪≫ (@asIso _ _ _ _ _ this).symm⟩

variable {K j} {m : ℕᵒᵖ}

/-- The stalks at a point vanish outside the open substack, and where they vanished before. -/
theorem isZero_memberStalk_extension (h : P.point ∉ U.1 F ∨
      IsZero ((memberStalk P.toPoint m).obj ((Plus.homologyFunctor _ j).obj K))) :
    IsZero ((memberStalk P.toPoint m).obj ((Plus.homologyFunctor _ j).obj
      (((restriction F U R).mapDerivedPlus ⋙ Weil.extension F R _ false).obj K))) := by
  refine IsZero.of_iso ?_
    ((memberStalk P.toPoint m).mapIso (homologyExtensionIso F R U K j))
  obtain hP | h := h
  · exact isZero_sheafFiber_leftAdjoint hP _ m
  · exact h.of_mono ((memberStalk P.toPoint m).map
      ((Adjunction.ofIsRightAdjoint (restriction F U R)).counit.app _))

/-- The stalks at a point vanish outside the closed substack, and where they vanished before. -/
theorem isZero_memberStalk_closedPart (h : P.point ∈ U.1 F ∨
      IsZero ((memberStalk P.toPoint m).obj ((Plus.homologyFunctor _ j).obj K))) :
    IsZero ((memberStalk P.toPoint m).obj ((Plus.homologyFunctor _ j).obj
      ((Weil.closedPart F R U false ⋙ (closedImage F R _).mapDerivedPlus).obj K))) := by
  obtain ⟨e⟩ := nonempty_homology_closedPart_iso U K j
  refine IsZero.of_iso ?_ ((memberStalk P.toPoint m).mapIso e)
  obtain hP | h := h
  · exact isZero_memberStalk_closed hP _ m
  · let π := (cokernel.π (Adjunction.ofIsRightAdjoint (restriction F U R)).counit).app
      ((Plus.homologyFunctor _ j).obj K)
    have : Epi π := epi_of_isColimit_cofork (isColimitCokernelApp _ _)
    exact h.of_epi ((memberStalk P.toPoint m).map π)

end

section Strata

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {P : GeometricPoint (braidStack w k) F}
  (J : Finset (Fin w.length)) (K : Plus (WeilSystem (braidStack w k) F R)) (j : ℤ)

/-- The restriction of a complex to a stratum has the same stalks at the points of the stratum. -/
theorem nonempty_systemStalk_stratumPart_iso
    (hJ : ∀ a, P.semiValue (braidStack.letter w k a) = 0 ↔ a ∈ J) {r : ℕ}
    (f : frobeniusPoint^[r] P.toPoint ≅ P.toPoint) : Nonempty ((systemStalk f).obj
      ((Plus.homologyFunctor _ j).obj (Weil.stratumPart J false K)) ≅
        (systemStalk f).obj ((Plus.homologyFunctor _ j).obj K)) := by
  have h₁ : ∀ a ∈ (List.finRange w.length).filter (· ∉ J),
      P.semiValue (braidStack.letter w k a) ≠ 0 := fun a ha ↦ by simpa [hJ] using ha
  have h₂ : ∀ a ∈ (List.finRange w.length).filter (· ∈ J),
      P.semiValue (braidStack.letter w k a) = 0 := fun a ha ↦ by simpa [hJ] using ha
  unfold Weil.stratumPart
  generalize (List.finRange w.length).filter (· ∉ J) = L₁ at h₁ ⊢
  generalize (List.finRange w.length).filter (· ∈ J) = L₂ at h₂ ⊢
  induction L₁ with
  | cons a L h =>
    obtain ⟨e⟩ := h fun b hb ↦ h₁ b (List.mem_cons_of_mem _ hb)
    obtain ⟨e'⟩ := nonempty_systemStalk_extension_iso (R := R) _ j f
      (mem_openPart_iff.2 (h₁ a List.mem_cons_self))
    exact ⟨e' ≪≫ e⟩
  | nil =>
    induction L₂ with
    | cons a L h =>
      obtain ⟨e⟩ := h fun b hb ↦ h₂ b (List.mem_cons_of_mem _ hb)
      obtain ⟨e'⟩ := nonempty_systemStalk_closedPart_iso (R := R) _ j f
        (mem_openPart_iff.not_left.2 (h₂ a List.mem_cons_self))
      exact ⟨e' ≪≫ e⟩
    | nil => exact ⟨.refl _⟩

variable {J K j} in
/-- The stalks of the restriction of a complex to a stratum vanish outside the stratum. -/
theorem isZero_memberStalk_stratumPart
    (hJ : ¬ ∀ a, P.semiValue (braidStack.letter w k a) = 0 ↔ a ∈ J) (m : ℕᵒᵖ) :
    IsZero ((memberStalk P.toPoint m).obj
      ((Plus.homologyFunctor _ j).obj (Weil.stratumPart J false K))) := by
  have h : (∃ a ∈ (List.finRange w.length).filter (· ∉ J),
        P.semiValue (braidStack.letter w k a) = 0) ∨
      ∃ a ∈ (List.finRange w.length).filter (· ∈ J), P.semiValue (braidStack.letter w k a) ≠ 0 := by
    push Not at hJ
    obtain ⟨a, ⟨h, h'⟩ | ⟨h, h'⟩⟩ := hJ
    · exact .inl ⟨a, by simpa using h', h⟩
    · exact .inr ⟨a, by simpa using h', h⟩
  unfold Weil.stratumPart
  generalize (List.finRange w.length).filter (· ∉ J) = L₁ at h ⊢
  generalize (List.finRange w.length).filter (· ∈ J) = L₂ at h ⊢
  induction L₁ with
  | cons a L h' =>
    refine isZero_memberStalk_extension (U := (braidStack.letter w k a).openPart) ?_
    obtain ⟨b, hb, hb'⟩ | h := h
    · obtain rfl | hb := List.mem_cons.1 hb
      · exact .inl (mem_openPart_iff.not_left.2 hb')
      · exact .inr (h' (.inl ⟨b, hb, hb'⟩))
    · exact .inr (h' (.inr h))
  | nil =>
    obtain ⟨b, hb, -⟩ | h := h
    · exact absurd hb List.not_mem_nil
    induction L₂ with
    | cons a L h' =>
      refine isZero_memberStalk_closedPart (U := (braidStack.letter w k a).openPart) ?_
      obtain ⟨b, hb, hb'⟩ := h
      obtain rfl | hb := List.mem_cons.1 hb
      · exact .inl (mem_openPart_iff.2 hb')
      · exact .inr (h' ⟨b, hb, hb'⟩)
    | nil =>
      obtain ⟨b, hb, -⟩ := h
      exact absurd hb List.not_mem_nil

variable {J} in
/-- There are no eigenvalues on the stalks of the restriction of a complex to a stratum outside the
stratum. -/
theorem not_withEigenvalue_frobeniusStalk_stratumPart {A : Type} [Field A] [Algebra R A] {α : A}
    {r : ℕ} (f : frobeniusPoint^[r] P.toPoint ≅ P.toPoint)
    (hJ : ¬ ∀ a, P.semiValue (braidStack.letter w k a) = 0 ↔ a ∈ J) :
    ¬ withEigenvalue α ((frobeniusStalk f).obj
      ((Plus.homologyFunctor _ j).obj (Weil.stratumPart J false K))) := fun h ↦ by
  let V := (Plus.homologyFunctor _ j).obj (Weil.stratumPart J false K)
  have h₀ : IsZero ((frobeniusStalk f).obj V).a :=
    (lim : (ℕᵒᵖ ⥤ ModuleCat.{0} R) ⥤ _).map_isZero
      (Functor.isZero _ (isZero_memberStalk_stratumPart hJ))
  have := ModuleCat.subsingleton_of_isZero h₀
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  exact hv.2 (Subsingleton.elim _ _)

end Strata

end WebsterWilliamson
