import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterScheme
import Mathlib.RingTheory.Nullstellensatz

/-!
# The points of the coordinate ring of the character variety

For a finitely generated group every algebra map of the coordinate ring to `ℂ` is evaluation at a
character, so finitely many generators of the coordinate ring embed the characters as an algebraic
set.
-/

noncomputable section

open Set
open scoped MatrixGroups

namespace Canon.CharacterVariety

variable {G : Type*} [Group G]

/-- Two characters with the same values at generators of the coordinate ring are equal. -/
lemma eq_of_generators_eq {ι : Type*} {f : ι → coordinateRing G}
    (hf : Algebra.adjoin ℂ (range f) = ⊤) {χ χ' : characterVariety G}
    (h : ∀ i, (f i).1 χ = (f i).1 χ') : χ = χ' := by
  have key : (⊤ : Subalgebra ℂ (coordinateRing G)) ≤
      AlgHom.equalizer ((Pi.evalAlgHom ℂ (fun _ => ℂ) χ).comp (coordinateRing G).val)
        ((Pi.evalAlgHom ℂ (fun _ => ℂ) χ').comp (coordinateRing G).val) :=
    hf ▸ Algebra.adjoin_le (range_subset_iff.2 h)
  exact Subtype.ext (funext fun g => @key ⟨traceFunction G g, Algebra.subset_adjoin ⟨g,
      rfl⟩⟩ trivial)

/-- Every point of the coordinate ring of a finitely generated group is a character. -/
theorem exists_character_of_algHom [Group.FG G] (φ : coordinateRing G →ₐ[ℂ] ℂ) :
    ∃ χ : characterVariety G, ∀ x : coordinateRing G, φ x = x.1 χ := by
  obtain ⟨S, hS⟩ := Group.fg_iff.1 ‹Group.FG G›
  obtain ⟨n, a, rfl⟩ := Set.Finite.fin_embedding hS.2
  set T : Set (representationRing G) := range fun g => (universalMatrix G g).trace
  let ev : representationRing G →ₐ[ℂ] characterVariety G → ℂ :=
    AlgHom.pi fun χ => evalRepresentation χ.2.choose
  have hev : ∀ x ∈ Algebra.adjoin ℂ T, ev x ∈ coordinateRing G := fun x hx => by
    suffices h : (Algebra.adjoin ℂ T).map ev ≤ coordinateRing G from h ⟨x, hx, rfl⟩
    rw [AlgHom.map_adjoin]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    refine Algebra.subset_adjoin ⟨g, funext fun χ => ?_⟩
    exact (congrFun χ.2.choose_spec g).symm.trans (evalRepresentation_trace _ g).symm
  obtain ⟨ρ, hρ⟩ := exists_evalRepresentation_eq hS.1
    (Algebra.adjoin_le (range_subset_iff.2 (trace_universalMatrix_mem G)))
    (fun g => Algebra.subset_adjoin ⟨g, rfl⟩)
    (φ.comp ((ev.comp (Algebra.adjoin ℂ T).val).codRestrict _ fun x => hev x x.2))
  refine ⟨⟨character ρ, mem_range_self ρ⟩, fun x => ?_⟩
  suffices h : (⊤ : Subalgebra ℂ (coordinateRing G)) ≤ AlgHom.equalizer φ
      ((Pi.evalAlgHom ℂ (fun _ => ℂ) ⟨character ρ, mem_range_self ρ⟩).comp (coordinateRing G).val)
    from @h x trivial
  have hgen : Algebra.adjoin ℂ (range fun g : G => (⟨traceFunction G g,
      Algebra.subset_adjoin ⟨g, rfl⟩⟩ : coordinateRing G)) = ⊤ := by
    refine Subalgebra.map_injective (f := (coordinateRing G).val) Subtype.val_injective ?_
    rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val, ← range_comp]
    rfl
  rw [← hgen]
  refine Algebra.adjoin_le (range_subset_iff.2 fun g => ?_)
  show φ _ = character ρ g
  rw [character, ← evalRepresentation_trace ρ g,
    show evalRepresentation ρ (universalMatrix G g).trace = _ from
      hρ ⟨_, Algebra.subset_adjoin ⟨g, rfl⟩⟩]
  refine congrArg φ (Subtype.ext (funext fun χ => ?_))
  exact (congrFun χ.2.choose_spec g).symm.trans (evalRepresentation_trace _ g).symm

/-- Finitely many generators of the coordinate ring of a finitely generated group embed the
characters as the zero locus of their relations. -/
theorem zeroLocus_relations_eq_range [Group.FG G] {m : ℕ} {f : Fin m → coordinateRing G}
    (hf : Algebra.adjoin ℂ (range f) = ⊤) :
    MvPolynomial.zeroLocus ℂ (RingHom.ker (MvPolynomial.aeval (R := ℂ) f)) =
      range fun (χ : characterVariety G) i => (f i).1 χ := by
  ext v
  constructor
  · intro hv
    have hsurj : Function.Surjective (MvPolynomial.aeval (R := ℂ) f) := by
      rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval, hf]
    obtain ⟨χ, hχ⟩ := exists_character_of_algHom
      ((Ideal.Quotient.liftₐ _ (MvPolynomial.aeval v) fun p hp =>
        MvPolynomial.mem_zeroLocus_iff.1 hv p hp).comp
          (Ideal.quotientKerAlgEquivOfSurjective hsurj).symm.toAlgHom)
    refine ⟨χ, funext fun i => (hχ (f i)).symm.trans ?_⟩
    have e : (Ideal.quotientKerAlgEquivOfSurjective hsurj).symm (f i) =
        Ideal.Quotient.mk _ (MvPolynomial.X i) := by
      rw [AlgEquiv.symm_apply_eq]
      exact (MvPolynomial.aeval_X f i).symm
    rw [AlgHom.comp_apply, show (Ideal.quotientKerAlgEquivOfSurjective hsurj).symm.toAlgHom (f i) =
        _
      from e]
    exact MvPolynomial.aeval_X v i
  · rintro ⟨χ, rfl⟩
    refine MvPolynomial.mem_zeroLocus_iff.2 fun p hp => ?_
    have h : MvPolynomial.aeval (fun i => (f i).1 χ) =
        ((Pi.evalAlgHom ℂ (fun _ => ℂ) χ).comp (coordinateRing G).val).comp
          (MvPolynomial.aeval f) := MvPolynomial.algHom_ext fun i => by simp
    rw [h, AlgHom.comp_apply, show MvPolynomial.aeval f p = 0 from hp, map_zero]

end Canon.CharacterVariety
