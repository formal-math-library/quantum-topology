/-
Central embeddings of the open locus through a chart and the square of the two moment maps.
-/
import Canon.Lemmas.ChainFactorization.Quiver.LocusPoints
import Canon.Lemmas.Supplements.QuantumQuiver.LocusValues

/-!
# The square of the moment maps, read in a chart

A homomorphism from `O(M_fr(Q, d)°)` to the functions on the classical varieties of the edge
algebras respects the classical moment maps if the square of the two moment maps commutes for it,
followed by the quantum Frobenius embedding.

* `Supplements.map_momentMap_of_intertwinesMomentMaps`: the square in a chart.
* `Supplements.exists_loopChart`: the charts of a loop, with the value of the moment map.
* `Supplements.loop_commutator`: the moment map of a loop on the classical varieties.
* `Supplements.exists_loopPoint`: the points of these.
-/

noncomputable section

universe u v

open QuantumGroup SourceTargetQuiver QuiverFrobenius

namespace Supplements

variable {Q : SourceTargetQuiver.{u, v}} {d : Q.I₀ → ℕ} [DecidableEq Q.I₀] [Fintype Q.I₁]
  [LinearOrder Q.I₁] {q : ℂˣ} {ℓ : ℕ} {hℓ : Odd ℓ} {hℓ1 : 1 < ℓ} {hq : IsPrimitiveRoot (q : ℂ) ℓ}

/-- **The square of the moment maps in a chart.** -/
theorem map_momentMap_of_intertwinesMomentMaps
    {φ : FramedLocusRing ℂ Q d →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d}
    {χ : FramedLocusRing ℂ Q d →ₐ[ℂ] FramedCoordinateRing ℂ Q d}
    (hφ : φ = (frobeniusEmbedding Q d hℓ hℓ1 hq).comp χ) {hc : ∀ z a, φ z * a = a * φ z}
    {hi : Function.Injective φ} (h : IntertwinesMomentMaps hℓ hℓ1 hq hc hi) (v : Q.I₀) :
    (FramedLocusRing.momentMap ℂ Q d v).map χ = FramedCoordinateRing.momentMap ℂ Q d v := by
  subst hφ
  obtain ⟨C, hC, f, hf, e⟩ := (intertwinesMomentMaps_iff.1 h).2 v
  obtain ⟨μ, h, hμ⟩ :=
    ShortProofs.QuiverMoment.exists_momentHom_frobeniusEmbedding (Q := Q) (d := d) hℓ hℓ1 hq v
  obtain rfl : f = μ := reflectionAlgHom_ext fun i j => congrFun (congrFun (hf.trans h.symm) i) j
  rw [hC.eq_reflectionCoeff hℓ1, hμ, map_algHom_comp] at e
  exact (Matrix.map_injective
    (FurtherTheory.QuiverAzumaya.frobeniusEmbedding_injective hℓ hℓ1 hq) e).symm

section Loop

variable {N : ℕ}

/-- An invertible matrix `X` and an invertible value `U` of `1 + X Y` give a homomorphism out of the
functions of a loop, with the value `X⁻¹ U⁻¹ X U` of the moment map. -/
theorem exists_loopChart {B : Type*} [CommRing B] [Algebra ℂ B] {X U : Matrix (Fin N) (Fin N) B}
    (hX : IsUnit X.det) (hU : IsUnit U.det) :
    ∃ χ : FramedLocusRing ℂ oneLoop (fun _ => N) →ₐ[ℂ] B,
      let X' : Matrix (Fin N) (Fin N) _ := FramedLocusRing.gen ℂ oneLoop (fun _ => N) (.inl 0)
      let Y' : Matrix (Fin N) (Fin N) _ := FramedLocusRing.gen ℂ oneLoop (fun _ => N) (.inr 0)
      X'.map χ = X ∧ (1 + X' * Y').map χ = U ∧
        (FramedLocusRing.momentMap ℂ oneLoop (fun _ => N) (0 : Fin 1)).map χ =
          X⁻¹ * U⁻¹ * X * U := by
  have e : 1 + X * (X⁻¹ * (U - 1)) = U := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hX, Matrix.one_mul, add_sub_cancel]
  let G : oneLoop.MatrixFamily (fun _ => N) B :=
    fun x => Sum.elim (fun _ => X) (fun _ => X⁻¹ * (U - 1)) x
  obtain ⟨χ, hχ⟩ := exists_locusPoint (k := ℂ) G fun _ =>
    (congrArg (fun M : Matrix (Fin N) (Fin N) B => IsUnit M.det) e).mpr hU
  refine ⟨χ, ?_⟩
  intro X' Y'
  have hX' : X'.map χ = X := Matrix.ext fun i j => hχ (.inl 0) i j
  have hY' : Y'.map χ = X⁻¹ * (U - 1) := Matrix.ext fun i j => hχ (.inr 0) i j
  have hU' : (1 + X' * Y').map χ = U := by
    rw [Matrix.map_add _ (map_add χ), Matrix.map_mul (f := χ),
      Matrix.map_one _ (map_zero χ) (map_one χ), hX', hY', e]
  refine ⟨hX', hU', ?_⟩
  have hu : IsUnit (1 + Y' * X').det := by
    rw [Matrix.det_one_add_mul_comm]
    exact isUnit_det_locus ℂ (Q := oneLoop) (fun _ => N) 0
  have hm : FramedLocusRing.momentMap ℂ oneLoop (fun _ => N) (0 : Fin 1) =
      (1 + Y' * X')⁻¹ * (1 + X' * Y') := by
    ext i j
    simp [FramedLocusRing.momentMap, atVertexMatrix, momentFactor, X', Y']
  have hV : 1 + X⁻¹ * (U - 1) * X = X⁻¹ * U * X := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.nonsing_inv_mul _ hX,
      add_sub_cancel]
  rw [hm, Matrix.map_mul (f := χ), hU']
  refine congrArg (· * U) ((map_nonsing_inv χ.toRingHom hu).trans ?_)
  refine (congrArg Inv.inv ((ShortProofs.QuiverReduction.map_one_add_mul χ.toRingHom Y' X').trans
    ((congrArg₂ (fun M M' => 1 + M * M') hY' hX').trans hV))).trans ?_
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hX, Matrix.mul_assoc]

/-- The moment map of a loop on the classical varieties is the commutator. -/
theorem loop_commutator :
    let A : Matrix (Fin N) (Fin N) _ := FramedCoordinateRing.gen ℂ oneLoop (fun _ => N) (.inl 0)
    let D : Matrix (Fin N) (Fin N) _ := FramedCoordinateRing.gen ℂ oneLoop (fun _ => N) (.inr 0)
    FramedCoordinateRing.momentMap ℂ oneLoop (fun _ => N) (0 : Fin 1) = D * A⁻¹ * D⁻¹ * A := by
  intro A D
  ext i j
  simp [FramedCoordinateRing.momentMap, momentProduct, arrowMoment, atVertexMatrix, targetFactor,
    sourceFactor, A, D]

/-- The matrices of coordinate functions of a loop are invertible. -/
theorem isUnit_det_loop :
    let A : Matrix (Fin N) (Fin N) _ := FramedCoordinateRing.gen ℂ oneLoop (fun _ => N) (.inl 0)
    let D : Matrix (Fin N) (Fin N) _ := FramedCoordinateRing.gen ℂ oneLoop (fun _ => N) (.inr 0)
    IsUnit A.det ∧ IsUnit D.det := by
  simpa [sourceFactor, targetFactor] using isUnit_det_factor_gen (Q := oneLoop) (d := fun _ => N) 0

/-- Two invertible matrices are a point of the classical variety of a loop. -/
theorem exists_loopPoint {a b : Matrix (Fin N) (Fin N) ℂ} (ha : IsUnit a.det) (hb : IsUnit b.det) :
    ∃ p : FramedCoordinateRing ℂ oneLoop (fun _ => N) →ₐ[ℂ] ℂ,
      let A : Matrix (Fin N) (Fin N) _ := FramedCoordinateRing.gen ℂ oneLoop (fun _ => N) (.inl 0)
      let D : Matrix (Fin N) (Fin N) _ := FramedCoordinateRing.gen ℂ oneLoop (fun _ => N) (.inr 0)
      A.map p = a ∧ A⁻¹.map p = a⁻¹ ∧ D.map p = b ∧ D⁻¹.map p = b⁻¹ := by
  let M : oneLoop.MatrixFamily (fun _ => N) ℂ := fun x => Sum.elim (fun _ => a) (fun _ => b) x
  have hs : ∀ e, IsUnit (sourceFactor (1 : ℂ) M e) := fun e => by
    simpa [sourceFactor, M] using (Matrix.isUnit_iff_isUnit_det _).2 ha
  have ht : ∀ e, IsUnit (targetFactor (1 : ℂ) M e) := fun e => by
    simpa [targetFactor, M] using (Matrix.isUnit_iff_isUnit_det _).2 hb
  let p := FurtherTheory.QuiverAzumaya.framedHom M hs ht
  refine ⟨p, ?_⟩
  intro A D
  have hp := FurtherTheory.QuiverAzumaya.framedHom_gen M hs ht
  have hA : A.map p = a := Matrix.ext (hp (.inl 0))
  have hD : D.map p = b := Matrix.ext (hp (.inr 0))
  exact ⟨hA, (map_nonsing_inv p.toRingHom isUnit_det_loop.1).trans (congrArg _ hA), hD,
    (map_nonsing_inv p.toRingHom isUnit_det_loop.2).trans (congrArg _ hD)⟩

end Loop

end Supplements

end
