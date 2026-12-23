import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.EvaluationBaseChange
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.EvaluationConnection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.UnitFrame
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Detection.FunctionalDet

/-!
# Frames dual to functionals

Functionals on the sections of a bundle on a divisor, with values in an algebra over the parameters,
extend to the base change of the bundle to the algebra.  If their determinant is a unit, they are
dual to exactly one frame of a twist of the base change, and derivations for which they are
horizontal kill this frame.

## Main results

* `SatakeTheory.CoarseFunctor.Detection.existsUnique_extendFunctional`: the extension.
* `SatakeTheory.CoarseFunctor.Detection.exists_dualFrame`: the dual frame.
* `SatakeTheory.CoarseFunctor.Detection.mapPair_eq_zero_of_dual`: it is horizontal.
-/

noncomputable section

universe u

open Matrix TensorProduct
open HopfAlgebra (AffineTorsor IsSelfPairing)
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

namespace SatakeTheory.CoarseFunctor.Detection

attribute [local instance] AffineTorsor.rowsModule

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k} {n : ℕ}
  {c : Fin n → Fin n → H} {σ : Equiv.Perm (Fin n)} {R B : Type u} [CommRing R] [Algebra k R]
  [CommRing B] [Algebra k B] {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C B} {a a' : ℕ}
  {m : ℤ} {j : ℕ} {I : Ideal C.A₀}

variable (T' I) in
/-- A functional on the sections on a divisor as one on all sections. -/
def functionalOnRows (ρ : EvalModule T'.P₀ c I →ₗ[B] B) : T'.P₀.rows c →ₗ[B] B :=
  have := T'.P₀.isScalarTower_rows (c := c)
  ρ ∘ₗ (EvalModule.mk T'.P₀ c I).restrictScalars B

section Dual

variable {ρ : Fin a → EvalModule T'.P₀ c I →ₗ[B] B} {w w' : Fin a → T'.P₀.rows c × T'.P₁.rows c}

/-- The coordinates of a section in a frame are the values of the dual functionals. -/
theorem sum_smul_eq_of_dual (hw : T'.IsFrame c m w)
    (h : ∀ l i, functionalOnRows T' I (ρ l) (w i).1 = if l = i then 1 else 0)
    {s : T'.P₀.rows c × T'.P₁.rows c} (hs : s ∈ T'.sections c m) :
    ∑ i, functionalOnRows T' I (ρ i) s.1 • w i = s := by
  obtain ⟨x, hx⟩ := (hw.existsUnique s hs).exists
  have hx₁ : ∑ i, x i • (w i).1 = s.1 := Prod.fst_sum.symm.trans (congrArg Prod.fst hx)
  refine Eq.trans (Finset.sum_congr rfl fun l _ ↦ congrArg (· • w l) ?_) hx
  rw [← hx₁, map_sum]
  simp [h]

/-- The dual frame is unique. -/
theorem eq_of_dual (hw : T'.IsFrame c m w)
    (h : ∀ l i, functionalOnRows T' I (ρ l) (w i).1 = if l = i then 1 else 0)
    (hw' : ∀ i, w' i ∈ T'.sections c m)
    (h' : ∀ l i, functionalOnRows T' I (ρ l) (w' i).1 = if l = i then 1 else 0) : w' = w :=
  funext fun i ↦ by
    rw [← sum_smul_eq_of_dual hw h (hw' i)]
    simp [h']

/-- **The dual frame is horizontal**: derivations for which the functionals are horizontal kill
it. -/
theorem mapPair_eq_zero_of_dual (hw : T'.IsFrame c m w)
    (h : ∀ l i, functionalOnRows T' I (ρ l) (w i).1 = if l = i then 1 else 0) {y : Atiyah T'}
    (hy : ∀ l e, ρ l ⁅y, e⁆ = y.base (ρ l e)) (i : Fin a) : y.mapPair (w i) = 0 := by
  rw [← sum_smul_eq_of_dual hw h (y.mapPair_mem_sections (hw.mem i))]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  have h₁ : functionalOnRows T' I (ρ l) (y.mapPair (w i)).1 =
      y.base (functionalOnRows T' I (ρ l) (w i).1) := hy l (EvalModule.mk T'.P₀ c I (w i).1)
  have h₂ : y.base (functionalOnRows T' I (ρ l) (w i).1) = 0 := by
    rw [h]
    split_ifs
    · simpa using y.leibniz 1 1
    · exact map_zero _
  rw [h₁, h₂, zero_smul]

end Dual

section Extension

variable [Algebra R B] [IsScalarTower k R B]
  {h : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k R B) T T'}

/-- **Functionals extend to the base change.** -/
theorem existsUnique_extendFunctional (hc : FDComod.IsComatrix (k := k) c)
    (h : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k R B) T T')
    (r : EvalModule T.P₀ c I →ₗ[R] B) :
    ∃! ρ : EvalModule T'.P₀ c I →ₗ[B] B, ∀ e, ρ (EvalModule.map h.hom₀ e) = r e := by
  obtain ⟨e, he⟩ := EvalModule.exists_baseChangeEquiv h.hom₀ hc I
  have he₁ (x : EvalModule T.P₀ c I) : e (1 ⊗ₜ x) = EvalModule.map h.hom₀ x := by
    rw [he, one_smul]
  refine ⟨r.liftBaseChange B ∘ₗ e.symm.toLinearMap, fun x ↦ ?_, fun ρ hρ ↦ ?_⟩
  · rw [← he₁ x]
    simp
  · refine LinearMap.ext fun y ↦ ?_
    obtain ⟨t, rfl⟩ := e.surjective y
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul b x =>
      rw [he, map_smul, hρ x, map_smul]
      refine congrArg (b • ·) ?_
      rw [← he₁ x]
      simp

/-- The extension of horizontal functionals is horizontal. -/
theorem extendFunctional_lie (hc : FDComod.IsComatrix (k := k) c)
    {r : EvalModule T.P₀ c I →ₗ[R] B} {ρ : EvalModule T'.P₀ c I →ₗ[B] B}
    (hρ : ∀ e, ρ (EvalModule.map h.hom₀ e) = r e) {x : Atiyah T} {y : Atiyah T'}
    (hxy : FamilyDerivation.ofSource h x = FamilyDerivation.ofTarget h y)
    (hr : ∀ e, r ⁅x, e⁆ = y.base (r e)) (e : EvalModule T'.P₀ c I) : ρ ⁅y, e⁆ = y.base (ρ e) := by
  obtain ⟨ψ, hψ⟩ := EvalModule.exists_baseChangeEquiv h.hom₀ hc I
  obtain ⟨t, rfl⟩ := ψ.surjective e
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, lie_add, hs, ht]
  | tmul b x' =>
    have h₁ : ⁅y, EvalModule.map h.hom₀ x'⁆ = EvalModule.map h.hom₀ ⁅x, x'⁆ :=
      (FamilyDerivation.ofTarget_eval₀ y x').symm.trans
        ((congrArg (fun z : FamilyDerivation h ↦ z.eval₀ x') hxy.symm).trans
          (FamilyDerivation.ofSource_eval₀ x x'))
    rw [hψ, ClassicalLanglands.IsFlatConnection.lie_smul, h₁, map_add, map_smul, map_smul, map_smul,
      hρ x', hρ ⁅x, x'⁆, hr]
    simp [Atiyah.lie_apply, y.leibniz, mul_comm, add_comm]

/-- **The dual frame.** If the determinant of the functionals is a unit, the twist of the base
change has no first cohomology and a frame dual to them. -/
theorem exists_dualFrame (hc : FDComod.IsComatrix (k := k) c) (hσ : IsSelfPairing c σ)
    {τ : C.A₁ →ₗ[k] k} (hτ : IsDualising (C.s ^ j) τ)
    (hT : Function.Surjective (T.cech c (m + j))) {v : Fin a' → T.P₀.rows c × T.P₁.rows c}
    (hv : T.IsFrame c (m + j) v)
    (ha : a' = a + n * Module.finrank k (C.A₁ ⧸ Ideal.span {C.s ^ j}))
    {r : Fin a → EvalModule T.P₀ c I →ₗ[R] B} (hu : IsUnit (functionalDet hσ τ v r))
    {ρ : Fin a → EvalModule T'.P₀ c I →ₗ[B] B}
    (hρ : ∀ l e, ρ l (EvalModule.map h.hom₀ e) = r l e) :
    Function.Surjective (T'.cech c m) ∧ ∃ w : Fin a → T'.P₀.rows c × T'.P₁.rows c,
      T'.IsFrame c m w ∧ ∀ l i, functionalOnRows T' I (ρ l) (w i).1 = if l = i then 1 else 0 := by
  refine exists_isFrame_of_isUnit_det_bordered hc hσ hτ (h.surjective_cech hc hT)
    (h.isFrame hc hT hv) ha ?_
  have h₁ : (Matrix.of fun l i ↦ functionalOnRows T' I (ρ l) ((h.mapPair ∘ v) i).1) =
      Matrix.of fun l i ↦ r l (EvalModule.mk T.P₀ c I (v i).1) :=
    Matrix.ext fun l i ↦ hρ l (EvalModule.mk T.P₀ c I (v i).1)
  rw [infinityGram_mapPair, h₁]
  exact hu

end Extension

end SatakeTheory.CoarseFunctor.Detection
