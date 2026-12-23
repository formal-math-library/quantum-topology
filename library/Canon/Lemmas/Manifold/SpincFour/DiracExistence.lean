/-
Existence and uniqueness of the Dirac operator of a spin-c structure in dimension four.
-/
import Canon.Lemmas.Manifold.SpincFour.SpinorBundle
import Canon.Manifold.SpincFour.Dirac

/-!
# The Dirac operator exists and is unique

The Dirac operator of the spinor bundle takes a positive spinor field to a negative one, and this
is the only operator that is the Dirac operator of the connection.

## Main definitions and results

* `Manifold.SpincStructureFour.DeterminantConnection.plusToSpinor`, `spinorToMinus`: the
  inclusion of positive spinors in, and the projection to negative spinors from, the bundle
  `S⁺ ⊕ S⁻`.
* `diracPlus`: the Dirac operator `Γ(S⁺) → Γ(S⁻)`.
* `isDiracOperator_diracPlus`, `existsUnique_isDiracOperator`.
-/

open Bundle Matrix Module Set Filter
open scoped Manifold ContDiff Matrix Topology

noncomputable section

namespace Manifold.SpincStructureFour.DeterminantConnection

/-- The model space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)
/-- The fibre of the spinors. -/
private abbrev Spin4 : Type := Fin 2 ⊕ Fin 2 → ℂ

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ E4 (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o} (A : DeterminantConnection S)

/-- The left half of a vector of `ℂ² ⊕ ℂ²`. -/
def leftHalf : Spin4 →L[ℝ] (Fin 2 → ℂ) :=
  ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (Sum.inl a)

/-- The right half of a vector of `ℂ² ⊕ ℂ²`. -/
def rightHalf : Spin4 →L[ℝ] (Fin 2 → ℂ) :=
  ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (Sum.inr a)

/-- A vector of `ℂ²` in the left half. -/
def leftInto : (Fin 2 → ℂ) →L[ℝ] Spin4 :=
  ContinuousLinearMap.pi fun s =>
    s.elim (fun a => ContinuousLinearMap.proj a) fun _ => 0

/-- The value of a vector in the left half. -/
theorem leftInto_apply (u : Fin 2 → ℂ) : leftInto u = Sum.elim u 0 := by
  funext s; cases s <;> rfl

/-- The inclusion of positive spinors in the spinors. -/
def plusToSpinor : S.plusSections →ₗ[ℂ] A.spinorBundle.sections where
  toFun ψ := ⟨fun x => Sum.elim (ψ.1 x) 0, fun i =>
    (leftInto.contMDiff.comp_contMDiffOn (ψ.2 i)).congr fun x _ => by
      show fromBlocks _ _ _ _ *ᵥ Sum.elim (ψ.1 x) 0 = leftInto (S.plusCoord i ψ.1 x)
      simp [fromBlocks_mulVec, leftInto_apply, plusCoord, Function.comp_def, ← Pi.zero_def]⟩
  map_add' ψ φ := Subtype.ext <| funext fun x => by
    funext s; cases s <;> simp
  map_smul' c ψ := Subtype.ext <| funext fun x => by
    funext s; cases s <;> simp

/-- The coordinates of an included positive spinor. -/
theorem coordIn_plusToSpinor (i : S.Index) (ψ : S.plusSections) :
    A.spinorBundle.coordIn i (A.plusToSpinor ψ).1 = leftInto ∘ S.plusCoord i ψ.1 := by
  funext x
  show fromBlocks _ _ _ _ *ᵥ Sum.elim (ψ.1 x) 0 = leftInto (S.plusCoord i ψ.1 x)
  simp [fromBlocks_mulVec, leftInto_apply, plusCoord, Function.comp_def, ← Pi.zero_def]

/-- The projection of spinors to negative spinors. -/
def spinorToMinus : A.spinorBundle.sections →ₗ[ℂ] S.minusSections where
  toFun φ := ⟨fun x => φ.1 x ∘ Sum.inr, fun i =>
    (rightHalf.contMDiff.comp_contMDiffOn (φ.2 i)).congr fun x _ => by
      funext a
      show (S.coordMinus i (S.indexAt x) x *ᵥ (φ.1 x ∘ Sum.inr)) a =
        (fromBlocks _ _ _ _ *ᵥ φ.1 x) (Sum.inr a)
      simp [fromBlocks_mulVec]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The Dirac operator from positive to negative spinors.** -/
def diracPlus : S.plusSections →ₗ[ℂ] S.minusSections :=
  A.spinorToMinus ∘ₗ A.spinorBundle.diracOperator ∘ₗ A.plusToSpinor

/-- The value of the Dirac operator in a frame and an orthonormal family. -/
theorem minusCoord_diracPlus (ψ : S.plusSections) {i : S.Index} {x : M} (hx : x ∈ S.baseSet i)
    {f : Fin 4 → TangentSpace (𝓡 4) x}
    (hf : ∀ k l, g.inner x (f k) (f l) = if k = l then 1 else 0) :
    S.minusCoord i (A.diracPlus ψ).1 x =
      ∑ k, S.clifford i x (f k) *ᵥ
        ((show Fin 2 → ℂ from mfderiv (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) (S.plusCoord i ψ.1) x (f k)) +
          A.spinPlus i x (f k) *ᵥ S.plusCoord i ψ.1 x) := by
  set φ := A.plusToSpinor ψ with hφ
  have h1 : S.minusCoord i (A.diracPlus ψ).1 x =
      A.spinorBundle.coordIn i (A.spinorBundle.dirac φ.1) x ∘ Sum.inr := by
    funext a
    show (S.coordMinus i (S.indexAt x) x *ᵥ (A.spinorBundle.dirac φ.1 x ∘ Sum.inr)) a =
      (fromBlocks _ _ _ _ *ᵥ A.spinorBundle.dirac φ.1 x) (Sum.inr a)
    simp [fromBlocks_mulVec]
  have hd : ∀ v : TangentSpace (𝓡 4) x,
      (show Spin4 from mfderiv (𝓡 4) 𝓘(ℝ, Spin4) (A.spinorBundle.coordIn i φ.1) x v) =
        leftInto (show Fin 2 → ℂ from
          mfderiv (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) (S.plusCoord i ψ.1) x v) := fun v => by
    rw [hφ, A.coordIn_plusToSpinor]
    exact congrArg (fun L : TangentSpace (𝓡 4) x →L[ℝ] Spin4 => L v)
      (leftInto.hasFDerivAt.hasMFDerivAt.comp x
        (((ψ.2 i).contMDiffAt ((S.isOpen_baseSet i).mem_nhds hx)).mdifferentiableAt
          (by simp)).hasMFDerivAt).mfderiv
  rw [h1, A.spinorBundle.coordIn_dirac hx φ.2, A.spinorBundle.diracAt_eq_sum i φ.1 hf]
  funext a
  simp only [Function.comp_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  set d : Fin 2 → ℂ := mfderiv (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) (S.plusCoord i ψ.1) x (f k) with hdd
  have hn : A.spinorBundle.nabla i φ.1 x (f k) =
      Sum.elim (d + A.spinPlus i x (f k) *ᵥ S.plusCoord i ψ.1 x) 0 := by
    refine (congrArg₂ (· + ·) ((hd (f k)).trans (leftInto_apply _)) (congrArg
      (A.spinorForm i x (f k) *ᵥ ·) ((congrFun (A.coordIn_plusToSpinor i ψ) x).trans
        (leftInto_apply _)))).trans ?_
    show Sum.elim d (0 : Fin 2 → ℂ) +
      A.spinorForm i x (f k) *ᵥ Sum.elim (S.plusCoord i ψ.1 x) 0 = _
    clear_value d
    funext s
    cases s <;> simp [spinorForm, fromBlocks_mulVec, Function.comp_def, ← Pi.zero_def]
  rw [hn]
  show (cliffordBlock (S.clifford i x (f k)) *ᵥ _) (Sum.inr a) = _
  simp [cliffordBlock, fromBlocks_mulVec]

/-- It is the Dirac operator of the connection. -/
theorem isDiracOperator_diracPlus : A.IsDiracOperator A.diracPlus := by
  intro ψ i x hx ωp ωm h b hb
  rw [(h.eq_spin hx).1]
  exact A.minusCoord_diracPlus ψ hx hb

variable {A}

/-- An operator which is the Dirac operator of the connection is this one. -/
theorem IsDiracOperator.eq_diracPlus {D : S.plusSections →ₗ[ℂ] S.minusSections}
    (h : A.IsDiracOperator D) : D = A.diracPlus := by
  refine LinearMap.ext fun ψ => Subtype.ext (funext fun x => ?_)
  have hx := S.mem_baseSet_at x
  obtain ⟨f, hf⟩ := Riemannian.exists_orthonormal_family g x
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 4) x) := ⟨g.toRiemannianMetric⟩
  have : FiniteDimensional ℝ (TangentSpace (𝓡 4) x) := inferInstanceAs (FiniteDimensional ℝ E4)
  have hn : finrank ℝ (TangentSpace (𝓡 4) x) = 4 := finrank_euclideanSpace_fin
  have horth : Orthonormal ℝ f := orthonormal_iff_ite.2 hf
  let b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) x) :=
    Basis.mk horth.linearIndependent
      (le_of_eq (horth.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [hn])).symm)
  have hb : ⇑b = f := Basis.coe_mk _ _
  have h1 := h ψ (S.indexAt x) x hx _ _ (A.isSpinConnectionAt_spin hx) b (by rw [hb]; exact hf)
  have h2 := A.isDiracOperator_diracPlus ψ (S.indexAt x) x hx _ _ (A.isSpinConnectionAt_spin hx) b
    (by rw [hb]; exact hf)
  have hself : S.coordMinus (S.indexAt x) (S.indexAt x) x = 1 := by
    have hu : (S.coordMinus (S.indexAt x) (S.indexAt x) x)ᴴ *
        S.coordMinus (S.indexAt x) (S.indexAt x) x = 1 :=
      Unitary.star_mul_self_of_mem (S.coordMinus_mem_unitaryGroup _ _ x ⟨hx, hx⟩)
    calc S.coordMinus (S.indexAt x) (S.indexAt x) x
        = (S.coordMinus (S.indexAt x) (S.indexAt x) x)ᴴ *
            (S.coordMinus (S.indexAt x) (S.indexAt x) x *
              S.coordMinus (S.indexAt x) (S.indexAt x) x) := by
          rw [← Matrix.mul_assoc, hu, Matrix.one_mul]
      _ = 1 := by rw [S.coordMinus_mul _ _ _ x ⟨⟨hx, hx⟩, hx⟩, hu]
  have h3 := h1.trans h2.symm
  simpa [minusCoord, hself] using h3

/-- **The connection has exactly one Dirac operator.** -/
theorem existsUnique_isDiracOperator (A : DeterminantConnection S) :
    ∃! D, A.IsDiracOperator D :=
  ⟨A.diracPlus, A.isDiracOperator_diracPlus, fun _ h => h.eq_diracPlus⟩

end Manifold.SpincStructureFour.DeterminantConnection
