import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.Assembly.Delooping
import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.Bridge
import Canon.CobordismProgram.NaturalWeakEquivalence
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.LoopingPath

/-!
# The loops of a connected shifted infinite loop space

A zigzag of weak equivalences to a Kan complex can be replaced by one weak equivalence.  The loops
of a connected infinite loop space of a shift at any point are weakly equivalent to the infinite
loop space of the spectrum itself.

## Main results

* `StableMappingClass.exists_isWeakEquivalence_of_areWeaklyEquivalent`
* `StableMappingClass.exists_isWeakEquivalence_loops_shift`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  CobordismProgram HigherCat
open CobordismProgram.stabilisation (castSpace castSpace_base structMap_castSpace)

noncomputable section

namespace StableMappingClass

/-- **A zigzag of weak equivalences to a Kan complex is one weak equivalence.** -/
theorem exists_isWeakEquivalence_of_areWeaklyEquivalent {X L : SSet.{0}} [SSet.KanComplex L]
    (h : AreWeaklyEquivalent ((Functor.const (Discrete PUnit.{1})).obj X)
      ((Functor.const (Discrete PUnit.{1})).obj L)) :
    ∃ j : X ⟶ L, IsWeakEquivalence j := by
  have key : ∀ F G : Discrete PUnit.{1} ⥤ SSet.{0}, AreWeaklyEquivalent F G →
      ((∃ a : F.obj ⟨PUnit.unit⟩ ⟶ L, IsWeakEquivalence a) ↔
        ∃ b : G.obj ⟨PUnit.unit⟩ ⟶ L, IsWeakEquivalence b) := fun F G hFG => by
    induction hFG with
    | rel F G hτ =>
      obtain ⟨τ, hτ⟩ := hτ
      refine ⟨fun ⟨a, ha⟩ => ?_, fun ⟨b, hb⟩ => ⟨_, (hτ _).comp hb⟩⟩
      obtain ⟨y, hy⟩ := (hτ ⟨PUnit.unit⟩ L).2 (HomotopyClass.mk a)
      obtain ⟨b, rfl⟩ := HomotopyClass.mk_surjective y
      exact ⟨b, (hτ _).of_comp_left (ha.of_homotopyClass_eq hy.symm)⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact (key _ _ h).2 ⟨𝟙 L, isWeakEquivalence_id L⟩

/-- The loops at the ends of an edge of a Kan complex are weakly equivalent. -/
theorem exists_isWeakEquivalence_loops_of_edge {L : SSet.{0}} [SSet.KanComplex L]
    (γ : Δ[0] ⟶ pathSpace L) {a b : Δ[0] ⟶ L} (ha : γ ≫ pathSpace.ev L 0 = a)
    (hb : γ ≫ pathSpace.ev L 1 = b) :
    ∃ φ : hoPullback a a ⟶ hoPullback b b, IsWeakEquivalence φ := by
  have := kanComplex_stdSimplex_zero.{0}
  have := kanComplex_pathSpace L
  have := kanComplex_hoPullback γ γ
  have := kanComplex_hoPullback a a
  have h₀ := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id Δ[0])
    (isWeakEquivalence_id Δ[0]) (isWeakEquivalence_pathSpace_ev L 0) (f := γ) (g := γ) (f' := a)
    (g' := a) (by rw [ha, Category.id_comp]) (by rw [ha, Category.id_comp])
  have h₁ := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id Δ[0])
    (isWeakEquivalence_id Δ[0]) (isWeakEquivalence_pathSpace_ev L 1) (f := γ) (g := γ) (f' := b)
    (g' := b) (by rw [hb, Category.id_comp]) (by rw [hb, Category.id_comp])
  obtain ⟨ν, hν₁, hν₂⟩ := h₀.exists_homotopyInverse
  exact ⟨_, (isWeakEquivalence_of_homotopyInverse _ _ hν₂ hν₁).comp h₁⟩

variable (E : SequentialSpectrum.{0})

/-- Transports of indices cancel. -/
theorem castSpace_cast {a b : ℕ} (h : a = b) (x : E.space a) :
    castSpace E h.symm (castSpace E h x) = x := by
  subst h
  rfl

/-- A spectrum is its shift by zero. -/
def shiftZeroIso : spectrumShift E 0 ≅ E where
  hom :=
    { app := fun q => castSpace E (Nat.zero_add q)
      app_base := fun _ => castSpace_base E _
      app_structMap := fun q t x => (structMap_castSpace E (Nat.zero_add q) _ t x).symm }
  inv :=
    { app := fun q => castSpace E (Nat.zero_add q).symm
      app_base := fun _ => castSpace_base E _
      app_structMap := fun q t x => (structMap_castSpace E (Nat.zero_add q).symm _ t x).symm }
  hom_inv_id := SequentialSpectrum.hom_ext fun _ x => castSpace_cast E _ x
  inv_hom_id := SequentialSpectrum.hom_ext fun q x => castSpace_cast E (Nat.zero_add q).symm x

/-- **The loops of the connected shifted infinite loop space are the infinite loop space.** -/
theorem exists_isWeakEquivalence_loops_shift
    [Subsingleton (SSet.π₀ (infiniteLoop.obj (spectrumShift E 1)))]
    (g : Δ[0] ⟶ infiniteLoop.obj (spectrumShift E 1)) :
    ∃ φ : hoPullback g g ⟶ infiniteLoop.obj E, IsWeakEquivalence φ := by
  have hK : ∀ n : ℕ, SSet.KanComplex (infiniteLoop.obj (spectrumShift E n)) :=
    stabilisation.kanComplex E
  let ℓ : 𝟙_ SSet.{0} ⟶ infiniteLoop.obj (spectrumShift E 1) := stabilisation.base E 1
  let b : Δ[0] ⟶ infiniteLoop.obj (spectrumShift E 1) := toUnit _ ≫ ℓ
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq (infiniteLoop.obj (spectrumShift E 1))
    (Subsingleton.elim (SSet.π₀.mk (SSet.yonedaEquiv g)) (SSet.π₀.mk (SSet.yonedaEquiv b)))
  obtain ⟨γ, h₀, h₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).2 ⟨e⟩
  have hv : ∀ z : Δ[0] ⟶ infiniteLoop.obj (spectrumShift E 1),
      (SSet.const (SSet.yonedaEquiv z) : Δ[0] ⟶ _) = z := fun z =>
    SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _)
  rw [hv] at h₀ h₁
  obtain ⟨φ, hφ⟩ := exists_isWeakEquivalence_loops_of_edge γ h₀ h₁
  have : IsIso (loopToHoPullback ℓ) := isIso_loopToHoPullback ℓ
  let ψ : hoPullback b b ⟶ infiniteLoop.obj (spectrumShift E 0) :=
    inv (loopToHoPullback ℓ) ≫
      @inv _ _ _ _ _ (isIso_adjointStructureMap_stabilisation E 0)
  have : IsIso ψ := @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance
    (@IsIso.inv_isIso _ _ _ _ _ (isIso_adjointStructureMap_stabilisation E 0))
  exact ⟨φ ≫ ψ ≫ infiniteLoop.map (shiftZeroIso E).hom,
    hφ.comp (IsWeakEquivalence.comp (isWeakEquivalence_of_isIso ψ)
      (isWeakEquivalence_of_isIso _))⟩

end StableMappingClass
