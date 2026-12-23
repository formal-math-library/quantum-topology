/-
Quantum Frobenius on the functions of the open locus of a quiver.
-/
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.FrobeniusInjective
import Canon.Lemmas.ShortProofs.QuiverMoment.MomentIdeal
import Canon.Lemmas.ShortProofs.QuiverReduction.ChartMoment
import Canon.Lemmas.ShortProofs.QuiverReduction.MomentSquare

/-!
# Quantum Frobenius on the open locus

The chart `momentChart` of `O(M_fr(Q, d)°)` followed by quantum Frobenius is the embedding in
`D_q(Mat(Q, d))°` which intertwines the moment maps.

## Main results

* `ShortProofs.QuiverReduction.frobeniusLocus`: quantum Frobenius on `O(M_fr(Q, d)°)`.
* `ShortProofs.QuiverReduction.intertwinesMomentMaps_frobeniusLocus`: it intertwines the moment
  maps.
-/

noncomputable section

open QuantumGroup SourceTargetQuiver QuiverFrobenius

namespace ShortProofs.QuiverReduction

variable {Q : SourceTargetQuiver.{0, 0}} {d : Q.I₀ → ℕ} [DecidableEq Q.I₀] [Fintype Q.I₁]
  [LinearOrder Q.I₁] {q : ℂˣ} {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
  (hq : IsPrimitiveRoot (q : ℂ) ℓ)

variable (Q d) in
/-- **Quantum Frobenius on `O(M_fr(Q, d)°)`.** -/
def frobeniusLocus : FramedLocusRing ℂ Q d →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d :=
  (frobeniusEmbedding Q d hℓ hℓ1 hq).comp (momentChart Q d)

/-- Its values are those of the embedding of the centre. -/
theorem frobeniusLocus_apply (z : FramedLocusRing ℂ Q d) :
    frobeniusLocus Q d hℓ hℓ1 hq z = frobeniusEmbedding Q d hℓ hℓ1 hq (momentChart Q d z) :=
  rfl

/-- It is central. -/
theorem frobeniusLocus_comm (z : FramedLocusRing ℂ Q d)
    (a : DetLocalizedQuantumQuiverAlgebra q Q d) :
    frobeniusLocus Q d hℓ hℓ1 hq z * a = a * frobeniusLocus Q d hℓ hℓ1 hq z :=
  (Subalgebra.mem_center_iff.1 (frobeniusEmbedding_mem_center Q d hℓ hℓ1 hq _) a).symm

/-- It is injective. -/
theorem frobeniusLocus_injective : Function.Injective (frobeniusLocus Q d hℓ hℓ1 hq) :=
  fun a b h => by
    rw [frobeniusLocus_apply, frobeniusLocus_apply] at h
    exact momentChart_injective
      (FurtherTheory.QuiverAzumaya.frobeniusEmbedding_injective hℓ hℓ1 hq h)

/-- At an arrow between different vertices it takes the coordinates to the `ℓ`-th powers of the
generators, up to a scalar. -/
theorem frobeniusLocus_arrow (e : Q.I₁) (he : Q.s e ≠ Q.t e) (i : Fin (d (Q.s e)))
    (j : Fin (d (Q.t e))) :
    frobeniusLocus Q d hℓ hℓ1 hq (FramedLocusRing.gen ℂ Q d (.inl e) i j) =
      ((q : ℂ) - ↑q⁻¹) ^ ℓ • DetLocalizedQuantumQuiverAlgebra.gen q Q d (.inl e) i j ^ ℓ := by
  have h₁ : locusTwist (FramedLocusRing.gen ℂ Q d (.inl e) i j) =
      FramedLocusRing.gen ℂ Q d (.inl e) i j :=
    congrFun (congrFun (map_locusTwist_gen (Q := Q) (d := d) (.inl e)) i) j
  have h₂ : locusChart (FramedLocusRing.gen ℂ Q d (.inl e) i j) =
      FramedCoordinateRing.gen ℂ Q d (.inl e) i j :=
    (congrFun (congrFun (map_locusChart_gen (Q := Q) (d := d) (.inl e)) i) j).trans
      (by simp only [chartFamily, dif_neg he])
  rw [frobeniusLocus_apply, momentChart, AlgHom.comp_apply, h₁, h₂]
  exact congrFun (congrFun
    ((ShortProofs.QuiverMoment.isPowerFamily_frobeniusEmbedding hℓ hℓ1 hq).edge e he).1 i) j

/-- **It intertwines the moment maps**: at every vertex the quantum moment map takes the matrix of
`ℓ`-th powers to the image of the classical moment map. -/
theorem intertwinesMomentMaps_frobeniusLocus :
    ∀ v, ∃ C : Matrix (Fin (d v)) (Fin (d v)) (ReflectionAlgebra q (d v)), IsPowerMatrix q ℓ C ∧
      ∃ μ : ReflectionAlgebra q (d v) →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d,
        (reflGen q (d v)).map μ = DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v ∧
          C.map μ = (FramedLocusRing.momentMap ℂ Q d v).map (frobeniusLocus Q d hℓ hℓ1 hq) :=
    fun v => by
  obtain ⟨f, hf, hC⟩ :=
    ShortProofs.QuiverMoment.exists_momentHom_frobeniusEmbedding (Q := Q) (d := d) hℓ hℓ1 hq v
  refine ⟨_, fun _ _ _ _ g hz hc j => row_mul_pow hq hℓ hℓ1 hz g hc j, f, hf, hC.trans ?_⟩
  rw [← map_momentMap, Matrix.map_map]
  rfl

/-- A map which intertwines the moment maps takes the ideal of the fibre over `ξ ^ ℓ` into the
quantum moment ideal at `ξ`. -/
theorem mem_momentIdeal_of_intertwinesMomentMaps {hℓ : Odd ℓ} {hℓ1 : 1 < ℓ}
    {hq : IsPrimitiveRoot (q : ℂ) ℓ}
    {φ : FramedLocusRing ℂ Q d →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d}
    {hφ : ∀ z a, φ z * a = a * φ z} {hi : Function.Injective φ}
    (h : IntertwinesMomentMaps hℓ hℓ1 hq hφ hi) (ξ : Q.I₀ → ℂˣ) {z : FramedLocusRing ℂ Q d}
    (hz : z ∈ FramedLocusRing.fibreIdeal ℂ Q d fun v => (ξ v : ℂ) ^ ℓ) :
    φ z ∈ DetLocalizedQuantumQuiverAlgebra.momentIdeal q Q d fun v => (ξ v : ℂ) := by
  induction hz using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r a _ ha => rw [smul_eq_mul, map_mul]; exact Submodule.smul_mem _ _ ha
  | mem a ha =>
    obtain ⟨v, i, j, rfl⟩ := ha
    obtain ⟨C, hC, f, hf, hCf⟩ := (intertwinesMomentMaps_iff.1 h).2 v
    convert ShortProofs.QuiverMoment.map_reflectionCoeff_sub_mem_momentIdeal hℓ hℓ1 hq ξ hf i j
      using 1
    rw [← hC.eq_reflectionCoeff hℓ1, hCf, Matrix.sub_apply, Matrix.sub_apply, map_sub,
      Matrix.map_apply]
    by_cases h : i = j <;> simp [h, Matrix.smul_apply]

end ShortProofs.QuiverReduction

end
