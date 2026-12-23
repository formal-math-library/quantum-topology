/-
Specialisation of bases over a valuation ring to complex bases.
-/
import Canon.Lemmas.ShortProofs.QuiverStability.Destabilisation
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Specialisation

Representations over a valuation ring containing `ℂ` specialise to complex ones, keeping every
polynomial condition that holds modulo the maximal ideal.

## Main results

* `ShortProofs.QuiverStability.exists_specialisation`.
-/

noncomputable section

universe u v w

namespace ShortProofs.QuiverStability

open QuantumGroup SourceTargetQuiver Matrix MvPolynomial

/-- A finitely generated subalgebra of a valuation ring containing `ℂ` has a complex point that
kills what lies in the maximal ideal. -/
theorem exists_point_of_valuationSubring {F : Type w} [Field F] [Algebra ℂ F]
    (O : ValuationSubring F) (hO : ∀ c : ℂ, algebraMap ℂ F c ∈ O) (T : Set F) (hT : T.Finite)
    (hTO : T ⊆ (O : Set F)) :
    ∃ ε : Algebra.adjoin ℂ T →ₐ[ℂ] ℂ,
      ∀ a : Algebra.adjoin ℂ T, (a : F) ∈ O.nonunits → ε a = 0 := by
  let SO : Subalgebra ℂ F := { O.toSubring with algebraMap_mem' := hO }
  have hle : Algebra.adjoin ℂ T ≤ SO := Algebra.adjoin_le hTO
  let ι : Algebra.adjoin ℂ T →+* O :=
    { toFun := fun a => ⟨a, hle a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  obtain ⟨M, hM, hle'⟩ := Ideal.exists_le_maximal
    ((IsLocalRing.maximalIdeal O).comap ι) (Ideal.comap_ne_top ι Ideal.IsPrime.ne_top')
  have : Algebra.FiniteType ℂ (Algebra.adjoin ℂ T) :=
    (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_def.2 ⟨T, hT, rfl⟩)
  let := Ideal.Quotient.field M
  have : Module.Finite ℂ (Algebra.adjoin ℂ T ⧸ M) := finite_of_finite_type_of_isJacobsonRing _ _
  have : Algebra.IsIntegral ℂ (Algebra.adjoin ℂ T ⧸ M) := Algebra.IsIntegral.of_finite _ _
  let e := AlgEquiv.ofBijective (Algebra.ofId ℂ (Algebra.adjoin ℂ T ⧸ M))
    (IsAlgClosed.algebraMap_bijective_of_isIntegral)
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ M), fun a ha => ?_⟩
  have : a ∈ M := hle' (Ideal.mem_comap.2 ((ValuationSubring.coe_mem_nonunits_iff (a := ι a)).1 ha))
  simp [Ideal.Quotient.eq_zero_iff_mem.2 this]

variable {Q : SourceTargetQuiver.{u, v}} {d : Q.I₀ → ℕ} [Fintype Q.I₀] [Fintype Q.I₁]

/-- Bases over a valuation ring and matrices congruent to complex ones specialise to complex
bases, keeping every polynomial condition that holds modulo the maximal ideal. -/
theorem exists_specialisation {F : Type w} [Field F] [Algebra ℂ F] (O : ValuationSubring F)
    (hO : ∀ c : ℂ, algebraMap ℂ F c ∈ O) (k : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) O)ˣ)
    (z : Q.Entry d → F) (y : Q.Entry d → ℂ) (hz : ∀ e, z e - algebraMap ℂ F (y e) ∈ O.nonunits) :
    ∃ k₀ : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) ℂ)ˣ, ∀ P : MvPolynomial (Q.Entry d) ℂ,
      aeval (conjugate (fun v => (k v : Matrix _ _ O).map O.subtype)
        (fun v => (((k v)⁻¹ : (Matrix _ _ O)ˣ) : Matrix _ _ O).map O.subtype) z) P ∈ O.nonunits →
      eval (conjugate (fun v => (k₀ v : Matrix _ _ ℂ))
        (fun v => (((k₀ v)⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ)) y) P = 0 := by
  let T : Set F := Set.range z ∪
    Set.range (fun p : (v : Q.I₀) × Fin (d v) × Fin (d v) =>
      ((k p.1 : Matrix _ _ O) p.2.1 p.2.2 : F)) ∪
    Set.range (fun p : (v : Q.I₀) × Fin (d v) × Fin (d v) =>
      ((((k p.1)⁻¹ : (Matrix _ _ O)ˣ) : Matrix _ _ O) p.2.1 p.2.2 : F))
  have hzO : ∀ e, z e ∈ O := fun e => by
    simpa using add_mem (O.nonunits_subset (hz e)) (hO (y e))
  have hT : T.Finite := ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)
  obtain ⟨ε, hε⟩ := exists_point_of_valuationSubring O hO T hT (by
    rintro _ ((⟨e, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩)
    · exact hzO e
    · exact SetLike.coe_mem _
    · exact SetLike.coe_mem _)
  let zA : Q.Entry d → Algebra.adjoin ℂ T := fun e =>
    ⟨z e, Algebra.subset_adjoin (.inl (.inl ⟨e, rfl⟩))⟩
  let kA : VertexMatrices Q d (Algebra.adjoin ℂ T) := fun v => Matrix.of fun i j =>
    ⟨((k v : Matrix _ _ O) i j : F), Algebra.subset_adjoin (.inl (.inr ⟨⟨v, i, j⟩, rfl⟩))⟩
  let kA' : VertexMatrices Q d (Algebra.adjoin ℂ T) := fun v => Matrix.of fun i j =>
    ⟨((((k v)⁻¹ : (Matrix _ _ O)ˣ) : Matrix _ _ O) i j : F),
      Algebra.subset_adjoin (.inr ⟨⟨v, i, j⟩, rfl⟩)⟩
  let val : Algebra.adjoin ℂ T →+* F := (Algebra.adjoin ℂ T).val.toRingHom
  have hval : ∀ v, (kA v).map val = (k v : Matrix _ _ O).map O.subtype := fun v => rfl
  have hval' : ∀ v, (kA' v).map val =
      (((k v)⁻¹ : (Matrix _ _ O)ˣ) : Matrix _ _ O).map O.subtype := fun v => rfl
  have hinv : ∀ v, kA v * kA' v = 1 ∧ kA' v * kA v = 1 := fun v => by
    constructor <;> refine Matrix.map_injective Subtype.val_injective ?_ <;>
      change Matrix.map _ val = Matrix.map _ val <;>
      rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _), hval, hval', ← Matrix.map_mul]
    · rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
    · rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
  let k₀ : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) ℂ)ˣ := fun v =>
    Units.map (ε.toRingHom.mapMatrix : Matrix (Fin (d v)) (Fin (d v)) _ →+* _).toMonoidHom
      ⟨kA v, kA' v, (hinv v).1, (hinv v).2⟩
  refine ⟨k₀, fun P hP => ?_⟩
  have hy : ε ∘ zA = y := funext fun e => by
    have := hε (zA e - algebraMap ℂ _ (y e)) (by simpa [zA] using hz e)
    simpa [sub_eq_zero] using this
  let a : Algebra.adjoin ℂ T := aeval (conjugate kA kA' zA) P
  have ha : (a : F) ∈ O.nonunits := by
    have h : (Algebra.adjoin ℂ T).val ∘ conjugate kA kA' zA =
        conjugate (fun v => (k v : Matrix _ _ O).map O.subtype)
          (fun v => (((k v)⁻¹ : (Matrix _ _ O)ˣ) : Matrix _ _ O).map O.subtype) z :=
      funext fun e => map_conjugate val kA kA' zA e
    have h' : (a : F) = aeval ((Algebra.adjoin ℂ T).val ∘ conjugate kA kA' zA) P :=
      comp_aeval_apply (f := conjugate kA kA' zA) (Algebra.adjoin ℂ T).val P
    rwa [h', h]
  have h : ε a = eval (ε ∘ conjugate kA kA' zA) P := by
    rw [← coe_aeval_eq_eval]
    exact comp_aeval_apply (f := conjugate kA kA' zA) ε P
  rw [hε a ha] at h
  have h' : ε ∘ conjugate kA kA' zA = conjugate (fun v => (k₀ v : Matrix _ _ ℂ))
      (fun v => (((k₀ v)⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ)) y :=
    funext fun e => (map_conjugate ε.toRingHom kA kA' zA e).trans (by rw [← hy]; rfl)
  rw [h'] at h
  exact h.symm

end ShortProofs.QuiverStability
