import Canon.Other.Proofs.Lemmas.CharacterVariety.FreeGroupReduced
import Canon.Other.Proofs.Lemmas.CharacterVariety.SurfaceRelator.Irreducible
import Canon.Other.Proofs.Lemmas.CharacterVariety.SurfaceRelator.SmallGroups
import Mathlib.Algebra.FreeMonoid.UniqueProds
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.Integral

/-!
# Character rings of free and surface groups are domains

The representations of a free group with non-zero upper left entries at the generators are
parametrised by three free entries at each of them, and separate the representation algebra, which
is thus a subalgebra of a localised polynomial algebra. For a surface group of genus at least two
the representations form an irreducible variety, and for the sphere and the torus the group
algebra is a domain.

## Main results

* `isDomain_representationRing_of_isFreeGroup`: the representation algebra of a free group is a
  domain.
* `trdeg_representationRing_freeGroup`: it has three parameters at each generator.
* `isDomain_characterRing_of_free_or_orientableWord`: so is the character ring of every free or
  orientable surface group.
-/

noncomputable section

open Matrix MvPolynomial
open scoped MatrixGroups

namespace Canon.CharacterVariety

open Canon.SurfaceWord (orientableWord)

universe u

variable {ι : Type u}

/-- The products of the variables for the upper left entries at the generators. -/
private def cornerProducts (ι : Type u) : Submonoid (MvPolynomial (ι × Fin 3) ℂ) :=
  Submonoid.closure (Set.range fun i => X (i, 0))

/-- The polynomials in three entries at each generator, with the upper left ones inverted. -/
private abbrev ChartRing (ι : Type u) : Type u := Localization (cornerProducts ι)

/-- A free entry of the generic representation. -/
private def chartEntry (i : ι) (k : Fin 3) : ChartRing ι :=
  algebraMap (MvPolynomial (ι × Fin 3) ℂ) _ (X (i, k))

/-- The inverse of an upper left entry of the generic representation. -/
private def cornerInv (i : ι) : ChartRing ι :=
  IsLocalization.mk' (ChartRing ι) 1
    (⟨X (i, 0), Submonoid.subset_closure ⟨i, rfl⟩⟩ : cornerProducts ι)

private lemma chartEntry_mul_cornerInv (i : ι) : chartEntry i 0 * cornerInv i = 1 :=
  (IsLocalization.mk'_spec' (ChartRing ι) (1 : MvPolynomial (ι × Fin 3) ℂ)
    (⟨X (i, 0), Submonoid.subset_closure ⟨i, rfl⟩⟩ : cornerProducts ι)).trans (map_one _)

/-- The generic matrix at a generator. -/
private def chartMatrix (i : ι) : SL(2, ChartRing ι) :=
  ⟨!![chartEntry i 0, chartEntry i 1; chartEntry i 2,
      (1 + chartEntry i 1 * chartEntry i 2) * cornerInv i], by
    rw [Matrix.det_fin_two_of]
    linear_combination (1 + chartEntry i 1 * chartEntry i 2) * chartEntry_mul_cornerInv i⟩

private lemma cornerProducts_le :
    cornerProducts ι ≤ nonZeroDivisors (MvPolynomial (ι × Fin 3) ℂ) :=
  Submonoid.closure_le.2 <| by
    rintro _ ⟨i, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (X_ne_zero _)

private lemma isDomain_chartRing : IsDomain (ChartRing ι) :=
  IsLocalization.isDomain_localization cornerProducts_le

/-- The representation algebra of a free group embeds in the localised polynomial algebra. -/
private lemma injective_evalRepresentation_chartMatrix :
    Function.Injective (evalRepresentation (FreeGroup.lift (chartMatrix (ι := ι)))) := by
  set ev : representationRing (FreeGroup ι) →ₐ[ℂ] ChartRing ι :=
    evalRepresentation (FreeGroup.lift chartMatrix)
  refine (injective_iff_map_eq_zero ev).2 fun f hf => ?_
  refine eq_zero_of_forall_unitary_of_entry_ne_zero fun ρ _ hρ => ?_
  let e : ι → Fin 3 → ℂ := fun i =>
    ![(ρ (FreeGroup.of i)) 0 0, (ρ (FreeGroup.of i)) 0 1, (ρ (FreeGroup.of i)) 1 0]
  have hunit : ∀ y : cornerProducts ι, IsUnit (aeval (fun v => e v.1 v.2) y.1) := by
    rintro ⟨y, hy⟩
    induction hy using Submonoid.closure_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      rw [aeval_X]
      exact (hρ i).isUnit
    | one => simp
    | mul a b _ _ ha hb => rw [map_mul]; exact ha.mul hb
  let φ : ChartRing ι →ₐ[ℂ] ℂ :=
    IsLocalization.liftAlgHom (M := cornerProducts ι) (f := aeval fun v => e v.1 v.2) hunit
  have hφ : ∀ p, φ (algebraMap (MvPolynomial (ι × Fin 3) ℂ) _ p) = aeval (fun v => e v.1 v.2) p :=
    fun p => IsLocalization.lift_eq _ p
  have hentry : ∀ i k, φ (chartEntry i k) = e i k := fun i k => (hφ _).trans (aeval_X _ _)
  have hgen : ∀ i, Matrix.SpecialLinearGroup.map (φ : ChartRing ι →+* ℂ) (chartMatrix i) =
      ρ (FreeGroup.of i) := fun i => by
    have hd := (ρ (FreeGroup.of i)).2
    rw [Matrix.det_fin_two] at hd
    have hinv : φ (cornerInv i) * (ρ (FreeGroup.of i)) 0 0 = 1 := by
      have := congrArg φ (chartEntry_mul_cornerInv i)
      rwa [map_mul, map_one, hentry, mul_comm] at this
    apply Subtype.ext
    change Matrix.map _ φ = _
    ext k l
    fin_cases k <;> fin_cases l <;> simp [chartMatrix, hentry, e]
    linear_combination (ρ (FreeGroup.of i)) 1 1 * hinv - φ (cornerInv i) * hd
  have hcomp : φ.comp ev = evalRepresentation ρ := map_universalRepresentation_injective fun g => by
    rw [map_comp_apply, map_evalRepresentation, map_evalRepresentation]
    exact DFunLike.congr_fun (FreeGroup.ext_hom
      ((Matrix.SpecialLinearGroup.map (φ : ChartRing ι →+* ℂ)).comp (FreeGroup.lift chartMatrix)) ρ
      fun i => by simp [hgen]) g
  rw [← hcomp, AlgHom.comp_apply, hf, map_zero]

/-- The representation algebra of a free group on given generators is a domain. -/
theorem isDomain_representationRing_freeGroup (ι : Type u) :
    IsDomain (representationRing (FreeGroup ι)) :=
  have := isDomain_chartRing (ι := ι)
  Function.Injective.isDomain (evalRepresentation (FreeGroup.lift chartMatrix)).toRingHom
    injective_evalRepresentation_chartMatrix

/-- The representation algebra of a free group has three parameters at each generator. -/
theorem trdeg_representationRing_freeGroup (ι : Type u) :
    Algebra.trdeg ℂ (representationRing (FreeGroup ι)) = Cardinal.mk (ι × Fin 3) := by
  have := isDomain_chartRing (ι := ι)
  have := isDomain_representationRing_freeGroup ι
  refine le_antisymm
    ((trdeg_le_of_injective _ injective_evalRepresentation_chartMatrix).trans ?_) ?_
  · have := IsLocalization.isAlgebraic (ChartRing ι) (cornerProducts ι)
    have : FaithfulSMul (MvPolynomial (ι × Fin 3) ℂ) (ChartRing ι) :=
      (faithfulSMul_iff_algebraMap_injective _ _).2
        (IsLocalization.injective _ (cornerProducts_le (ι := ι)))
    rw [← trdeg_add_eq ℂ (MvPolynomial (ι × Fin 3) ℂ) (A := ChartRing ι),
      trdeg_eq_zero (R := MvPolynomial (ι × Fin 3) ℂ), add_zero, MvPolynomial.trdeg_of_isDomain,
      Cardinal.lift_id']
  · let x : ι × Fin 3 → representationRing (FreeGroup ι) := fun v =>
      ![universalMatrix _ (FreeGroup.of v.1) 0 0, universalMatrix _ (FreeGroup.of v.1) 0 1,
        universalMatrix _ (FreeGroup.of v.1) 1 0] v.2
    refine AlgebraicIndependent.cardinalMk_le_trdeg (x := x)
      (AlgebraicIndependent.of_ringHom_of_comp_eq (RingHom.id ℂ)
        (evalRepresentation (FreeGroup.lift chartMatrix)) ?_ Function.injective_id
        (RingHom.ext fun c => ((evalRepresentation (FreeGroup.lift chartMatrix)).commutes c).symm))
    have e : (evalRepresentation (FreeGroup.lift (chartMatrix (ι := ι)))) ∘ x =
        fun v => algebraMap (MvPolynomial (ι × Fin 3) ℂ) (ChartRing ι) (X v) := by
      funext ⟨i, k⟩
      fin_cases k <;> simp [x, chartMatrix, chartEntry]
    rw [e]
    exact (algebraicIndependent_X _ ℂ).map'
      (f := IsScalarTower.toAlgHom ℂ (MvPolynomial (ι × Fin 3) ℂ) (ChartRing ι))
      (IsLocalization.injective _ (cornerProducts_le (ι := ι)))

/-- The representation algebra of a free group is a domain. -/
theorem isDomain_representationRing_of_isFreeGroup {G : Type*} [Group G] [IsFreeGroup G] :
    IsDomain (representationRing G) :=
  have := isDomain_representationRing_freeGroup (IsFreeGroup.Generators G)
  (representationRingCongr (IsFreeGroup.mulEquiv G).symm).toMulEquiv.isDomain _

/-- The character ring of a group whose group algebra is a commutative domain is a domain. -/
theorem isDomain_characterRing_of_comm {A : Type*} [CommGroup A]
    [IsDomain (MonoidAlgebra ℂ A)] : IsDomain (characterRing A) :=
  Function.Injective.isDomain
    ((GroupSkein.toGroupAlgebra.comp (GroupSkein.equivCharacterRing A).symm.toAlgHom).toRingHom)
    (GroupSkein.toGroupAlgebra_injective.comp (GroupSkein.equivCharacterRing A).symm.injective)

/-- Whether the character ring is a domain does not depend on the presentation of the group. -/
theorem isDomain_characterRing_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    [IsDomain (characterRing G)] : IsDomain (characterRing H) := by
  obtain ⟨φ, hφ⟩ := exists_injective_characterRing_of_mulEquiv e
  exact Function.Injective.isDomain φ.toRingHom hφ

/-- The character ring of every closed orientable surface group is a domain. -/
theorem isDomain_characterRing_orientableWord :
    ∀ g : ℕ, IsDomain (characterRing (PresentedGroup {orientableWord g}))
  | 0 => by
    have := subsingleton_orientableWord_zero
    have : IsDomain (MonoidAlgebra ℂ (Multiplicative (Fin 0 → ℤ))) := NoZeroDivisors.to_isDomain _
    have := isDomain_characterRing_of_comm (A := Multiplicative (Fin 0 → ℤ))
    exact isDomain_characterRing_of_mulEquiv (G := Multiplicative (Fin 0 → ℤ))
      ⟨⟨fun _ => 1, fun _ => 1, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩,
        fun _ _ => Subsingleton.elim _ _⟩
  | 1 => by
    obtain ⟨e⟩ := nonempty_mulEquiv_orientableWord_one
    have : IsDomain (MonoidAlgebra ℂ (Multiplicative (ℤ × ℤ))) := NoZeroDivisors.to_isDomain _
    have := isDomain_characterRing_of_comm (A := Multiplicative (ℤ × ℤ))
    exact isDomain_characterRing_of_mulEquiv e.symm
  | g + 2 =>
    have : IsDomain (representationRing (PresentedGroup {orientableWord (g + 2)})) :=
      Relator.isDomain_representationRing_orientableWord (by omega)
    inferInstance

/-- The character ring of a free or orientable surface group is a domain. -/
theorem isDomain_characterRing_of_free_or_orientableWord {G : Type*} [Group G]
    (h : IsFreeGroup G ∨ ∃ g, Nonempty (G ≃* PresentedGroup {orientableWord g})) :
    IsDomain (characterRing G) := by
  rcases h with h | ⟨g, ⟨e⟩⟩
  · have := isDomain_representationRing_of_isFreeGroup (G := G)
    infer_instance
  · have := isDomain_characterRing_orientableWord g
    exact isDomain_characterRing_of_mulEquiv e.symm

end Canon.CharacterVariety

end
