/-
Equivariant homotopy equivalences induce weak equivalences of Thom spectra.
-/
import Canon.Lemmas.StableHomotopy.ThomSphere

/-!
# Thom spectra and equivariant homotopy equivalences

An equivariant map `f : P → P'` with an equivariant map `g` back, such that the two composites are
homotopic to the identities through equivariant maps, induces an isomorphism of the spectra of
Thom spaces in the homotopy category, so a weak equivalence.
-/

open Matrix CategoryTheory
open scoped unitInterval

namespace StiefelThom

variable {Γ : Type} [Group Γ] {n m : ℕ} {P P' : Type} [TopologicalSpace P] [TopologicalSpace P']
  [MulAction Γ P] [MulAction Γ P'] (ρ : Γ →* orthogonalGroup (Fin m) ℝ)

/-- A map of Thom spectra over an equivariant homotopy equivalence is a weak equivalence. -/
theorem weakEquivalences_spectrumMap_of_homotopyInverse {f : P → P'} {g : P' → P}
    (hf : ∀ γ p, f (γ • p) = (MonoidHom.id Γ) γ • f p) (hfc : Continuous f)
    (hg : ∀ (γ : Γ) p, g (γ • p) = γ • g p) (hgc : Continuous g) {h : P × I → P}
    (hh : ∀ (t : I) (γ : Γ) p, h (γ • p, t) = γ • h (p, t)) (hc : Continuous h)
    (h0 : ∀ p, h (p, 0) = p) (h1 : ∀ p, h (p, 1) = g (f p)) {h' : P' × I → P'}
    (hh' : ∀ (t : I) (γ : Γ) p, h' (γ • p, t) = γ • h' (p, t)) (hc' : Continuous h')
    (h0' : ∀ p, h' (p, 0) = p) (h1' : ∀ p, h' (p, 1) = f (g p)) (c : Bool) :
    SequentialSpectrum.weakEquivalences
      (spectrumMap (n := n) (φ := MonoidHom.id Γ) (ρ := ρ) (ρ' := ρ) (fun _ => rfl) hf hfc c) := by
  let F : spectrum ρ P c n ⟶ spectrum ρ P' c n :=
    spectrumMap (φ := MonoidHom.id Γ) (fun _ => rfl) hf hfc c
  let K : spectrum ρ P' c n ⟶ spectrum ρ P c n :=
    spectrumMap (φ := MonoidHom.id Γ) (fun _ => rfl) hg hgc c
  have hgf : ∀ (γ : Γ) p, g (f (γ • p)) = γ • g (f p) := fun γ p =>
    (congrArg g (hf γ p)).trans (hg γ (f p))
  have hfg : ∀ (γ : Γ) p, f (g (γ • p)) = γ • f (g p) := fun γ p =>
    (congrArg f (hg γ p)).trans (hf γ (g p))
  have eF : SequentialSpectrum.toHomotopyCategory.map (F ≫ K) =
      SequentialSpectrum.toHomotopyCategory.map (𝟙 _) := by
    have e0 : (spectrumMap (φ := MonoidHom.id Γ) (fun _ => rfl) (f := id) (fun _ _ => rfl)
        continuous_id c : spectrum ρ P c n ⟶ spectrum ρ P c n) = 𝟙 _ :=
      SequentialSpectrum.hom_ext fun q z => by
        induction z using Quotient.inductionOn with
        | _ a => rcases a with x | u <;> rfl
    have e1 : (spectrumMap (φ := MonoidHom.id Γ) (fun _ => rfl) (f := fun p => g (f p)) hgf
        (hgc.comp hfc) c : spectrum ρ P c n ⟶ spectrum ρ P c n) = F ≫ K :=
      SequentialSpectrum.hom_ext fun q z => by
        induction z using Quotient.inductionOn with
        | _ a => rcases a with x | u <;> rfl
    rw [← e0, ← e1]
    exact ((spectrumMapHomotopy (φ := MonoidHom.id Γ) (ρ := ρ) (ρ' := ρ) (fun _ => rfl) hh hc
      (fun _ _ => rfl) continuous_id hgf (hgc.comp hfc) h0 h1 c).eq_in_ho).symm
  have eK : SequentialSpectrum.toHomotopyCategory.map (K ≫ F) =
      SequentialSpectrum.toHomotopyCategory.map (𝟙 _) := by
    have e0 : (spectrumMap (φ := MonoidHom.id Γ) (fun _ => rfl) (f := id) (fun _ _ => rfl)
        continuous_id c : spectrum ρ P' c n ⟶ spectrum ρ P' c n) = 𝟙 _ :=
      SequentialSpectrum.hom_ext fun q z => by
        induction z using Quotient.inductionOn with
        | _ a => rcases a with x | u <;> rfl
    have e1 : (spectrumMap (φ := MonoidHom.id Γ) (fun _ => rfl) (f := fun p => f (g p)) hfg
        (hfc.comp hgc) c : spectrum ρ P' c n ⟶ spectrum ρ P' c n) = K ≫ F :=
      SequentialSpectrum.hom_ext fun q z => by
        induction z using Quotient.inductionOn with
        | _ a => rcases a with x | u <;> rfl
    rw [← e0, ← e1]
    exact ((spectrumMapHomotopy (φ := MonoidHom.id Γ) (ρ := ρ) (ρ' := ρ) (fun _ => rfl) hh' hc'
      (fun _ _ => rfl) continuous_id hfg (hfc.comp hgc) h0' h1' c).eq_in_ho).symm
  refine (SequentialSpectrum.weakEquivalences_iff_isIso _).2
    ⟨SequentialSpectrum.toHomotopyCategory.map K, ?_, ?_⟩
  · rw [← Functor.map_comp, eF, CategoryTheory.Functor.map_id]
  · rw [← Functor.map_comp, eK, CategoryTheory.Functor.map_id]

end StiefelThom
