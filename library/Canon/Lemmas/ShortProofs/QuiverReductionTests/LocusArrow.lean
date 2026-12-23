/-
The semi-invariants of the fibres of the moment map of an arrow between two lines.
-/
import Canon.Lemmas.ShortProofs.QuiverReductionTests.LocusStable
import Canon.Lemmas.ShortProofs.QuiverReductionTests.OppositeWeights

/-!
# An arrow between two lines

On the fibre of the moment map over `(g, g⁻¹)` the coordinates `x` and `y` of an arrow between two
lines satisfy `x y = g - 1`.  The semi-invariants of weight `(1, -1) ^ k` are the multiples of
`x ^ k`.

## Main results

* `ShortProofs.QuiverReductionTests.arrow_semiInvariants`: that statement.
-/

noncomputable section

open QuantumGroup SourceTargetQuiver ReductiveDatum

namespace ShortProofs.QuiverReductionTests

/-- The functions on the open locus of an arrow between two lines. -/
abbrev LocusArrow := FramedLocusRing ℂ oneArrow fun _ => 1

/-- The coordinate of the arrow. -/
abbrev arrowCoord : LocusArrow := FramedLocusRing.gen ℂ oneArrow (fun _ => 1) (.inl 0) 0 0

/-- The coordinate of the reverse arrow. -/
abbrev arrowReverse : LocusArrow := FramedLocusRing.gen ℂ oneArrow (fun _ => 1) (.inr 0) 0 0

variable (g : Fin 2 → ℂ)

/-- On the fibre over `g` the product of the coordinates is `g 0 - 1`. -/
theorem arrowCoord_mul_sub_mem : arrowCoord * arrowReverse - algebraMap ℂ LocusArrow (g 0 - 1) ∈
    FramedLocusRing.fibreIdeal ℂ oneArrow (fun _ => 1) g := by
  refine Ideal.subset_span ⟨(0 : Fin 2), (0 : Fin 1), (0 : Fin 1), ?_⟩
  have h : FramedLocusRing.momentMap ℂ oneArrow (fun _ => 1) 0 (0 : Fin 1) (0 : Fin 1) =
      1 + arrowCoord * arrowReverse := by
    simp [FramedLocusRing.momentMap, atVertexMatrix, momentFactor, Matrix.mul_apply]
  rw [Matrix.sub_apply, h]
  simp [Algebra.smul_def]
  ring

/-- The derivation of the change of basis of the first line. -/
def arrowEuler : Derivation ℂ LocusArrow LocusArrow :=
  vertexDerivation (FramedLocusRing.action oneArrow fun _ => 1) (0 : Fin 2)
    (lieAlgebra.h _ ℂ (Pi.evalAddMonoidHom (fun _ => ℤ) (0 : Fin 1)))

/-- It fixes the coordinate of the arrow and changes the sign of the other one. -/
theorem arrowEuler_coord :
    arrowEuler arrowCoord = arrowCoord ∧ arrowEuler arrowReverse = -arrowReverse := by
  have hσ : IsNaturalAction (FramedLocusRing.gen ℂ oneArrow fun _ => 1)
      (FramedLocusRing.action oneArrow fun _ => 1) := QuiverFrobenius.isNaturalAction_locusAction
  have h := fun a i j => hσ.act_h (0 : Fin 2) a i j (Pi.evalAddMonoidHom (fun _ => ℤ) (0 : Fin 1))
  exact ⟨(h (.inl 0) 0 0).trans (by simp [vertexWeight]),
    (h (.inr 0) 0 0).trans (by simp [vertexWeight, Algebra.smul_def])⟩

variable {g}

/-- The coordinate of the arrow has weight one: it is zero on the fibre if its class has another. -/
theorem arrowCoord_mem_of_class {θ : Fin 2 → ℤ} {m : ℕ} (hm : (m : ℂ) * θ 0 ≠ 1)
    (h : Ideal.Quotient.mk (FramedLocusRing.fibreIdeal ℂ oneArrow (fun _ => 1) g) arrowCoord ∈
      (FramedLocusRing.action oneArrow fun _ => 1).semiInvariantClasses
        (FramedLocusRing.fibreIdeal ℂ oneArrow (fun _ => 1) g) θ m) :
    arrowCoord ∈ FramedLocusRing.fibreIdeal ℂ oneArrow (fun _ => 1) g := by
  obtain ⟨w, hw, e⟩ := h
  have h0 := Ideal.Quotient.eq.1 e
  have h1 : arrowEuler w - ((m : ℂ) * θ 0) • w ∈ _ :=
    (hw (0 : Fin 2)).1 (Pi.evalAddMonoidHom (fun _ => ℤ) (0 : Fin 1))
  have h2 := act_mem_locusIdeal (Q := oneArrow) (d := fun _ => 1) g (0 : Fin 2)
    (lieAlgebra.h _ ℂ (Pi.evalAddMonoidHom (fun _ => ℤ) (0 : Fin 1))) h0
  replace h2 : arrowEuler (w - arrowCoord) ∈ _ := h2
  rw [map_sub, arrowEuler_coord.1] at h2
  have h3 := Submodule.smul_of_tower_mem _ (1 - (m : ℂ) * θ 0)⁻¹ (add_mem (sub_mem h1 h2)
    (Submodule.smul_of_tower_mem _ ((m : ℂ) * θ 0) h0))
  convert h3 using 1
  rw [eq_inv_smul_iff₀ (sub_ne_zero.2 hm.symm)]
  simp only [Algebra.smul_def, map_sub, map_one]
  ring

/-- Modulo the ideal of the fibre the two coordinates generate. -/
theorem exists_adjoin_sub_mem (hg : g 0 ≠ 0) (z : LocusArrow) :
    ∃ p ∈ Algebra.adjoin ℂ {arrowCoord, arrowReverse},
      z - p ∈ FramedLocusRing.fibreIdeal ℂ oneArrow (fun _ => 1) g := by
  let I := FramedLocusRing.fibreIdeal ℂ oneArrow (fun _ => 1) g
  let φ : MvPolynomial (oneArrow.Entry fun _ => 1) ℂ →ₐ[ℂ] LocusArrow := QuiverFrobenius.toLocus
  have hφ : ∀ f, φ f ∈ Algebra.adjoin ℂ {arrowCoord, arrowReverse} := fun f => by
    induction f using MvPolynomial.induction_on with
    | C c => exact (φ.commutes c).symm ▸ Subalgebra.algebraMap_mem _ c
    | add f f' hf hf' => exact map_add φ f f' ▸ add_mem hf hf'
    | mul_X f e hf =>
      refine map_mul φ f _ ▸ mul_mem hf (Algebra.subset_adjoin ?_)
      obtain ⟨a | a, i, j⟩ := e <;> obtain rfl : a = (0 : Fin 1) := Subsingleton.elim _ _ <;>
        obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _ <;>
        obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
      exacts [Or.inl rfl, Or.inr rfl]
  obtain ⟨⟨f, s, n, rfl⟩, h⟩ := IsLocalization.surj
    (M := Submonoid.powers (locusDeterminant ℂ oneArrow fun _ => 1))
    (S := Localization.Away (locusDeterminant ℂ oneArrow fun _ => 1)) z
  have hd : φ (locusDeterminant ℂ oneArrow fun _ => 1) =
      (1 + arrowCoord * arrowReverse) * (1 + arrowReverse * arrowCoord) := by
    simp [locusDeterminant, Matrix.mul_apply]
    rfl
  have hI : Ideal.Quotient.mk I (φ (locusDeterminant ℂ oneArrow fun _ => 1)) =
      algebraMap ℂ _ (g 0 * g 0) := by
    have h1 : Ideal.Quotient.mk I (1 + arrowCoord * arrowReverse) = algebraMap ℂ _ (g 0) := by
      refine (Ideal.Quotient.eq.2 ?_).trans (Ideal.Quotient.mk_algebraMap ℂ I (g 0))
      convert arrowCoord_mul_sub_mem g using 1
      rw [map_sub, map_one]
      ring
    rw [hd, map_mul, mul_comm arrowReverse, h1, map_mul]
  have hn : (g 0 * g 0) ^ n ≠ 0 := pow_ne_zero _ (mul_ne_zero hg hg)
  have h' : z * φ (locusDeterminant ℂ oneArrow fun _ => 1) ^ n = φ f :=
    (congrArg (z * ·) (map_pow φ _ n)).symm.trans h
  refine ⟨((g 0 * g 0) ^ n)⁻¹ • φ f, Subalgebra.smul_mem _ (hφ f) _, Ideal.Quotient.eq.1 ?_⟩
  have e := congrArg (Ideal.Quotient.mk I) h'
  rw [map_mul, map_pow, hI, ← map_pow] at e
  rw [Algebra.smul_def, map_mul, ← e, Ideal.Quotient.mk_algebraMap, mul_left_comm, ← map_mul,
    inv_mul_cancel₀ hn, map_one, mul_one]

/-- **The semi-invariants of an arrow between lines** of weight `(1, -1) ^ k` on the fibre over `g`
are the multiples of `x ^ k`. -/
theorem arrow_semiInvariants (hg : g 0 ≠ 0) (k : ℕ) {z : LocusArrow}
    (hz : z ∈ (FramedLocusRing.action oneArrow fun _ => 1).semiInvariants
      (FramedLocusRing.fibreIdeal ℂ oneArrow (fun _ => 1) g) (![1, -1] : Fin 2 → ℤ) k) :
    ∃ c : ℂ, z - c • arrowCoord ^ k ∈ FramedLocusRing.fibreIdeal ℂ oneArrow (fun _ => 1) g :=
  exists_sub_smul_pow_mem arrowEuler
    (fun _ => act_mem_locusIdeal (Q := oneArrow) (d := fun _ => 1) g (0 : Fin 2) _)
    arrowEuler_coord.1 arrowEuler_coord.2 (arrowCoord_mul_sub_mem g) (exists_adjoin_sub_mem hg) (by
      have h : arrowEuler z - ((k : ℂ) * ((1 : ℤ) : ℂ)) • z ∈ _ :=
        (hz (0 : Fin 2)).1 (Pi.evalAddMonoidHom (fun _ => ℤ) (0 : Fin 1))
      simpa using h)

end ShortProofs.QuiverReductionTests

end
