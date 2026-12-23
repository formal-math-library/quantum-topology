import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.InnerFactorisation
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.OperadicNerveMonoidal
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Transport

/-!
# Equivalences in a full subfamily

A homotopy of objects of a family lies in a full subfamily if its ends do.  So equivalences over the
base of objects of a full subfamily are those in the whole.

## Main results

* `SatakeTheory.areNaturallyEquivalentOver_fullSubfamily`: equivalences over the base.
* `SatakeTheory.IsTransportOf.start_comp_eq`: transported objects lie over the values of the source.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace SatakeTheory

variable {K A S : SSet.{u}} {q : A ⟶ S} {P : Set (A _⦋0⦌)}
  {s e : K ⟶ (InfinityCat.fullSubcomplex A P : SSet.{u})}

/-- A homotopy lies in a full simplicial subset if its ends do. -/
theorem exists_lift_fullSubcomplex {H : K ⊗ Δ[1] ⟶ A}
    (h₀ : ι₀ ≫ H = s ≫ (InfinityCat.fullSubcomplex A P).ι)
    (h₁ : ι₁ ≫ H = e ≫ (InfinityCat.fullSubcomplex A P).ι) :
    ∃ G : K ⊗ Δ[1] ⟶ (InfinityCat.fullSubcomplex A P : SSet.{u}),
      G ≫ (InfinityCat.fullSubcomplex A P).ι = H ∧ ι₀ ≫ G = s ∧ ι₁ ≫ G = e := by
  have key : ∀ (f : K ⟶ (InfinityCat.fullSubcomplex A P : SSet.{u})) k,
      (f ≫ (InfinityCat.fullSubcomplex A P).ι).app _ k ∈ P := fun f k =>
    (vertex_mem_fullSubcomplex_iff _).1 (f.app _ k).2
  have hH : ∀ z, H.app _ z ∈ P := by
    rintro ⟨k, t⟩
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · exact (congrArg (fun φ : K ⟶ A => φ.app (op ⦋0⦌) k) h₀).symm ▸ key s k
    · exact (congrArg (fun φ : K ⟶ A => φ.app (op ⦋0⦌) k) h₁).symm ▸ key e k
  have hG := Subcomplex.lift_ι H (range_le_fullSubcomplex H hH)
  refine ⟨_, hG, (cancel_mono (InfinityCat.fullSubcomplex A P).ι).1 ?_,
    (cancel_mono (InfinityCat.fullSubcomplex A P).ι).1 ?_⟩
  · rw [Category.assoc, hG, h₀]
  · rw [Category.assoc, hG, h₁]

/-- **Objects of a full subfamily are equivalent over the base** if they are in the whole. -/
theorem areNaturallyEquivalentOver_fullSubfamily [hi : InnerFibration q]
    (h : AreNaturallyEquivalentOver q (s ≫ (InfinityCat.fullSubcomplex A P).ι)
      (e ≫ (InfinityCat.fullSubcomplex A P).ι)) :
    AreNaturallyEquivalentOver ((InfinityCat.fullSubcomplex A P).ι ≫ q) s e := by
  have : InnerFibration ((InfinityCat.fullSubcomplex A P).ι ≫ q) :=
    ⟨innerFibrations.comp_mem _ _ (innerFibration_fullSubcomplex_ι P).mem hi.mem⟩
  obtain ⟨H, h₀, h₁, hq, hH⟩ := h.exists_invertibleTransformation
  obtain ⟨G, rfl, g₀, g₁⟩ := exists_lift_fullSubcomplex h₀ h₁
  refine areNaturallyEquivalentOver_of_transformation G g₀ g₁ ?_ fun k =>
    isInvertibleEdge_fullSubcomplex _ (hH k)
  rwa [Category.assoc, Category.assoc] at hq

variable {O D : Type u} [Category.{0} O] [Category.{0} D] {p : A ⟶ nerve O} {F G : D ⥤ O}
  {α : F ⟶ G} {t : K ⟶ nerve D}

/-- The objects that are transported lie over the values of the source. -/
theorem IsTransportOf.start_comp_eq {s e : K ⟶ A} (h : IsTransportOf p α t s e) :
    s ≫ p = t ≫ nerveMap F := by
  obtain ⟨H, hH, rfl, -, -⟩ := h
  rw [Category.assoc, hH, ι₀_comp_assoc, ι₀_nerveHomotopy]

end SatakeTheory
