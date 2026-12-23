/-
Flat numbers that tell the sheets of a flow category apart.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.Graph.Base
import Canon.Lemmas.StatementNotions.KhovanovFlow.Graph.Factors

/-!
# Flat numbers that tell the sheets of a flow category apart

The sheets of one step of the flow category of a diagram on the cube give one number each for every
morphism. Together with the Jacobi matrices they make an embedding.

## Main definitions

* `StatementNotions.KhovanovFlow.edgeNumber F N b`: the numbers.

## Main results

* `StatementNotions.KhovanovFlow.isFlat_edgeNumber`: they are flat.
* `StatementNotions.KhovanovFlow.eq_of_edgeNumber_eq`: they determine the sheet of a morphism.
-/

universe u

open CategoryTheory Burnside

namespace StatementNotions.KhovanovFlow

variable {n N b i : ℕ} {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}}
  {x x' y y' z : FlowCategory F}

/-- The sheets of one step that end at the level `i`. -/
def Edge (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}) (b i : ℕ) :
    Type u :=
  {e : Σ a c : FlowCategory F, a.Sheet c //
    e.2.1.vertex.weight + 1 = e.1.vertex.weight ∧ b + e.2.1.vertex.weight = i}

instance : Finite (Edge F b i) :=
  Subtype.finite

/-- The number of the sheets of one step that end at the level `i`. -/
noncomputable def edgeCount (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u})
    (N b : ℕ) (i : Fin N) : ℕ :=
  Nat.card (Edge F b i)

/-- The sheet of one step that belongs to a coordinate. -/
noncomputable def edge (k : Σ i : Fin N, Fin (edgeCount F N b i)) : Edge F b k.1 :=
  (Finite.equivFin (Edge F b k.1)).symm k.2

/-- The number of a morphism that belongs to a sheet of one step. -/
noncomputable def edgeNumber (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n))
    FiniteSet.{u}) (N b : ℕ) ⦃x y : FlowCategory F⦄ (γ : x.Sheet y) (p : Fin n → ℝ)
    (k : Σ i : Fin N, Fin (edgeCount F N b i)) : ℝ :=
  factorWeight (eigenvalue n) (edge k).1.2.2 γ p

theorem strictMono_eigenvalue (n : ℕ) : StrictMono (eigenvalue n) :=
  fun _ _ h => Nat.cast_lt.mpr h

/-- The squares of the entries of the rows are flat in the directions orthogonal to the faces. -/
theorem row_mul_fderiv_row_eq_zero_of_single (hN : b + n ≤ N) (f : x ⟶ y) {i : Fin N}
    {τ : Fin n → ℝ} (h0 : sheetPoint F N b f.1 f.2 (.inl i) = 0)
    (hτ : τ ∈ tangent (dropped x.vertex y.vertex))
    (h : fderiv ℝ (sheetPoint F N b f.1) f.2 τ = EuclideanSpace.single (.inl i) 1) {l : ℕ}
    (hl : l < (dropped x.vertex y.vertex).card) {c : Fin n} (hc : c ∈ dropped x.vertex y.vertex) :
    row (unitCoord (eigenvalue n) (dropped x.vertex y.vertex) f.2) (dropped x.vertex y.vertex) l c *
      fderiv ℝ (fun p => row (unitCoord (eigenvalue n) (dropped x.vertex y.vertex) p)
        (dropped x.vertex y.vertex) l c) f.2 τ = 0 := by
  have hp : IsPermutohedral (f.2 : Fin n → ℝ) (dropped x.vertex y.vertex) :=
    (mem_permutohedron_iff.mp f.2.2).2
  have h₁ := level_add_card b f
  have h₂ := x.vertex.weight_le
  have hi : b + y.vertex.weight < i ∧ (i : ℕ) < b + x.vertex.weight := by
    by_contra hi
    have h₃ := (isImmersed_sheetPoint (F := F) hN).fderiv_inl_eq_zero f hτ hi
    rw [h, PiLp.single_apply, if_pos rfl] at h₃
    exact one_ne_zero h₃
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hi.1
  have h₃ : (EuclideanSpace.single (.inl i) 1 : FlowSpace fun _ : Fin N => 1) =
      bandPoint N (b + y.vertex.weight) (dropped x.vertex y.vertex).card 0
        fun l => if l = m then 1 else 0 := by
    ext κ
    rcases κ with j | k
    · rw [bandPoint_inl, PiLp.single_apply, ← ite_and]
      refine if_congr ?_ rfl rfl
      rw [Sum.inl.injEq, Fin.ext_iff]
      omega
    · rw [bandPoint_inr, PiLp.single_apply, if_neg Sum.inr_ne_inl]
      exact (ite_self _).symm
  have h₄ := (fderiv_cubePoint hp τ).symm.trans (h.trans h₃)
  rw [bandPoint_eq_iff (by omega)] at h₄
  refine row_mul_fderiv_row_eq_zero (strictMonoOn_eigenvalue _) hp hτ.2 (m := m)
    (by omega) ?_ h₄.1 (fun l hl hlm => (h₄.2 l hl).trans (if_neg hlm)) hl hc
  rw [sheetPoint, cubePoint, bandPoint_inl, if_pos (by omega)] at h0
  rwa [show i - (b + y.vertex.weight) - 1 = m by omega] at h0

/-- The numbers are flat. -/
theorem isFlat_edgeNumber (hN : b + n ≤ N) :
    IsFlat b (sheetPoint F N b) (edgeNumber F N b) where
  eventually_contDiffAt x y f := (mem_permutohedron_iff.mp f.2.2).2.eventually_contDiffAt
    (strictMonoOn_eigenvalue _) (contDiffOn_pi.2 fun _ => contDiffOn_factorWeight _ _)
  comp x y z f h := by
    funext k
    simp only [edgeNumber, Pi.add_apply]
    obtain ⟨⟨a, c, e⟩, h₁, h₂⟩ := edge k
    simp only at h₁ ⊢
    rcases le_or_gt a.vertex.weight z.vertex.weight with ha | ha
    · rw [factorWeight_comp_right (strictMono_eigenvalue n) e f h ha,
        factorWeight_eq_zero_of_weight e f.1 _ (by omega), zero_add]
    · rw [factorWeight_comp_left (strictMono_eigenvalue n) e f h (by omega),
        factorWeight_eq_zero_of_weight e h.1 _ (by omega), add_zero]
  eq_zero x y γ p k hk := by
    have h₁ := (edge k).2
    exact factorWeight_eq_zero_of_weight _ γ p (by omega)
  fderiv_eq_zero x y f i τ h0 hτ h := by
    have hd (k : Σ i : Fin N, Fin (edgeCount F N b i)) :=
      (((contDiffOn_factorWeight (edge k).1.2.2 f.1).contDiffAt
        ((mem_permutohedron_iff.mp f.2.2).2.smoothDomain_mem_nhds
          (strictMonoOn_eigenvalue _))).differentiableAt (by simp)).hasFDerivAt
    have h₁ : HasFDerivAt (edgeNumber F N b f.1) _ (f.2 : Fin n → ℝ) := hasFDerivAt_pi.2 hd
    rw [h₁.fderiv]
    exact funext fun k => fderiv_factorWeight_eq_zero (strictMono_eigenvalue n) (edge k).1.2.2 f.1
      f.2.2 fun l hl c hc => row_mul_fderiv_row_eq_zero_of_single hN f h0 hτ h hl hc

/-- **The numbers determine the sheet** of a morphism between two given levels. -/
theorem eq_of_edgeNumber_eq (hN : b + n ≤ N) (f : x ⟶ y) (f' : x' ⟶ y')
    (hx : x.vertex.weight = x'.vertex.weight) (hy : y.vertex.weight = y'.vertex.weight)
    (hxy : y.vertex.weight < x.vertex.weight)
    (h : edgeNumber F N b f.1 f.2 = edgeNumber F N b f'.1 f'.2) :
    (⟨x, y, f.1⟩ : Σ x y : FlowCategory F, x.Sheet y) = ⟨x', y', f'.1⟩ := by
  refine eq_of_factorWeight (strictMono_eigenvalue n) f f' hx hy hxy fun a c e he => ?_
  have h₁ := a.vertex.weight_le
  let s : Edge F b (b + c.vertex.weight) := ⟨⟨a, c, e⟩, he, rfl⟩
  have h₂ := congrFun h ⟨⟨b + c.vertex.weight, by omega⟩, Finite.equivFin _ s⟩
  simp only [edgeNumber, edge] at h₂
  rwa [Equiv.symm_apply_apply] at h₂

end StatementNotions.KhovanovFlow
