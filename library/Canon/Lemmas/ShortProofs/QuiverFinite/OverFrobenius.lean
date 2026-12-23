/-
D_q(Mat(Q, d))° is finite over the image of the quantum Frobenius embedding.
-/
import Canon.QuantumGroup.QuantumQuiver.FrobeniusEmbedding
import Canon.Lemmas.ShortProofs.QuiverFinite.FrobeniusFinite
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Finiteness over `O(M_fr(Q, d)°)`

* `ShortProofs.QuiverFinite.exists_span_frobeniusEmbedding`: `D_q(Mat(Q, d))°` is spanned over
  `O(M_fr(Q, d)°)` by a family indexed by the exponents below `ℓ` of its generators.
* `ShortProofs.QuiverFinite.moduleFinite_frobeniusEmbedding`: so it is a finite module.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

open Matrix SourceTargetQuiver QuantumGroup QuantumGroup.QuiverFrobenius

namespace ShortProofs.QuiverFinite

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] {d : Q.I₀ → ℕ} [Fintype Q.I₁]

/-- The determinants of the moment factors of the coordinates are invertible. -/
theorem isUnit_framedFactors (e : Q.I₁) :
    IsUnit (sourceFactor (1 : ℂ) (FramedCoordinateRing.gen ℂ Q d) e) ∧
      IsUnit (targetFactor (1 : ℂ) (FramedCoordinateRing.gen ℂ Q d) e) := by
  let P := MvPolynomial (Q.Entry d) ℂ
  let G : Q.MatrixFamily d P := fun x => Matrix.of fun i j => MvPolynomial.X ⟨x, (i, j)⟩
  let ι : P →ₐ[ℂ] Localization.Away (framedDeterminant ℂ Q d) :=
    IsScalarTower.toAlgHom ℂ P (Localization.Away (framedDeterminant ℂ Q d))
  have hu : IsUnit (ι (framedDeterminant ℂ Q d)) :=
    IsLocalization.map_units (Localization.Away (framedDeterminant ℂ Q d))
      (⟨_, Submonoid.mem_powers _⟩ : Submonoid.powers (framedDeterminant ℂ Q d))
  have hdvd : (sourceFactor (1 : ℂ) G e).det * (targetFactor (1 : ℂ) G e).det ∣
      framedDeterminant ℂ Q d := Finset.dvd_prod_of_mem _ (Finset.mem_univ e)
  have := isUnit_of_dvd_unit (map_dvd ι hdvd) hu
  rw [map_mul, IsUnit.mul_iff, AlgHom.map_det, AlgHom.map_det, AlgHom.mapMatrix_apply,
    AlgHom.mapMatrix_apply, map_sourceFactor, map_targetFactor, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.isUnit_iff_isUnit_det] at this
  exact this

variable [LinearOrder Q.I₁] {q : ℂˣ} {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
  (hq : IsPrimitiveRoot (q : ℂ) ℓ)

/-- **`D_q(Mat(Q, d))°` is spanned over `O(M_fr(Q, d)°)`** through the Frobenius embedding by a
family indexed by the exponents below `ℓ` of its generators. -/
theorem exists_span_frobeniusEmbedding
    (hc : ∀ z a, frobeniusEmbedding Q d hℓ hℓ1 hq z * a = a * frobeniusEmbedding Q d hℓ hℓ1 hq z) :
    letI := (frobeniusEmbedding Q d hℓ hℓ1 hq).toRingHom.toAlgebra' hc
    ∃ v : (Q.Entry d → Fin ℓ) → DetLocalizedQuantumQuiverAlgebra q Q d,
      Submodule.span (FramedCoordinateRing ℂ Q d) (Set.range v) = ⊤ := by
  let := (frobeniusEmbedding Q d hℓ hℓ1 hq).toRingHom.toAlgebra' hc
  let L := DetLocalizedQuantumQuiverAlgebra.localizationEquiv q Q d
  let ψ := L.symm.toAlgHom.comp (frobeniusEmbedding Q d hℓ hℓ1 hq)
  have hψ : ∀ z a, ψ z * a = a * ψ z := fun z a => by
    obtain ⟨a, rfl⟩ := L.symm.surjective a
    simpa [ψ] using congrArg L.symm (hc z a)
  let : Algebra (FramedCoordinateRing ℂ Q d) (LocalizedQuantumQuiverAlgebra q Q d) :=
    ψ.toRingHom.toAlgebra' hψ
  have : IsScalarTower ℂ (FramedCoordinateRing ℂ Q d) (LocalizedQuantumQuiverAlgebra q Q d) :=
    IsScalarTower.of_algebraMap_eq fun r => (ψ.commutes r).symm
  obtain ⟨v, hv⟩ := exists_span_localized (G := FramedCoordinateRing.gen ℂ Q d) (k := ℂ)
    (fun x i j => by
      show L.symm (frobeniusEmbedding Q d hℓ hℓ1 hq _) = _
      rw [frobeniusEmbedding_gen]
      exact L.symm_apply_apply _)
    isUnit_framedFactors hℓ hℓ1 hq
  refine ⟨L ∘ v, eq_top_iff.2 fun b _ => ?_⟩
  obtain ⟨a, rfl⟩ := L.surjective b
  have ha : a ∈ Submodule.span (FramedCoordinateRing ℂ Q d) (Set.range v) := hv ▸ Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨m, rfl⟩ := ha
    exact Submodule.subset_span ⟨m, rfl⟩
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add]
    exact add_mem (ha Submodule.mem_top) (hb Submodule.mem_top)
  | smul z a _ ha =>
    have e : L (z • a) = z • L a := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]
      exact congrArg (· * L a) (L.apply_symm_apply _)
    rw [e]
    exact Submodule.smul_mem _ z (ha Submodule.mem_top)

/-- **`D_q(Mat(Q, d))°` is a finite module over `O(M_fr(Q, d)°)`** through the Frobenius
embedding. -/
theorem moduleFinite_frobeniusEmbedding
    (hc : ∀ z a, frobeniusEmbedding Q d hℓ hℓ1 hq z * a = a * frobeniusEmbedding Q d hℓ hℓ1 hq z) :
    letI := (frobeniusEmbedding Q d hℓ hℓ1 hq).toRingHom.toAlgebra' hc
    Module.Finite (FramedCoordinateRing ℂ Q d) (DetLocalizedQuantumQuiverAlgebra q Q d) := by
  let := (frobeniusEmbedding Q d hℓ hℓ1 hq).toRingHom.toAlgebra' hc
  classical
  obtain ⟨v, hv⟩ := exists_span_frobeniusEmbedding hℓ hℓ1 hq hc
  exact ⟨⟨Finset.univ.image v, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hv]⟩⟩

end ShortProofs.QuiverFinite

end
