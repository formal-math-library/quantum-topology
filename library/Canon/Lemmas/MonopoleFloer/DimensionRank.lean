/-
The dimension of a moduli space of monopole trajectories as the rank of a vector space.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.SmoothLimits
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The dimension of a moduli space as a rank

The dimension of a moduli space at a trajectory is the rank of the space of decaying solutions of
the linearised equation modulo the infinitesimal gauge transformations.

## Main definitions

* `MonopoleFloer.gaugePaths he u γ`: the infinitesimal gauge transformations along `γ`.
* `MonopoleFloer.solutionSpace he u q T γ`: the space spanned by the decaying solutions in `T`,
  modulo gauge.

## Main result

* `MonopoleFloer.hasDimensionWithin_iff`: the dimension is the rank of this space.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory Module FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

section Algebra

variable {V Q : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup Q] [Module ℝ Q]

/-- A set of vectors has a basis for its images under a linear map exactly if these span a space of
that rank. -/
private theorem exists_family_iff (f : V →ₗ[ℝ] Q) (S : Set V) (n : ℕ) :
    (∃ v : Fin n → V, (∀ i, v i ∈ S) ∧ ∀ w ∈ S, ∃! x : Fin n → ℝ, f w = ∑ i, x i • f (v i)) ↔
      Module.Finite ℝ (Submodule.span ℝ (f '' S)) ∧ finrank ℝ (Submodule.span ℝ (f '' S)) = n := by
  constructor
  · rintro ⟨v, hv, h⟩
    have h1 : LinearIndependent ℝ fun i => f (v i) := by
      refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
      obtain ⟨x, hx, hu⟩ := h (v i) (hv i)
      have h2 := hu (x + c) (by simp [add_smul, Finset.sum_add_distrib, hc, ← hx])
      exact congrFun (add_eq_left.1 h2) i
    have h2 : Submodule.span ℝ (f '' S) = Submodule.span ℝ (range fun i => f (v i)) := by
      refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
      · rintro _ ⟨w, hw, rfl⟩
        obtain ⟨x, hx, -⟩ := h w hw
        exact (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨x, hx.symm⟩
      · rintro _ ⟨i, rfl⟩
        exact mem_image_of_mem f (hv i)
    rw [h2]
    exact ⟨Module.Finite.span_of_finite ℝ (finite_range _), by
      simpa using finrank_span_eq_card h1⟩
  · rintro ⟨hfin, rfl⟩
    obtain ⟨b, hb, hs, hi⟩ := exists_linearIndependent ℝ (f '' S)
    have hr : range ((↑) : b → Q) = b := Subtype.range_coe
    have hB : Module.Finite ℝ (Submodule.span ℝ (range ((↑) : b → Q))) := by rwa [hr, hs]
    have := Module.Finite.finite_basis (Basis.span hi)
    have := Fintype.ofFinite b
    have hc : finrank ℝ (Submodule.span ℝ (f '' S)) = Fintype.card b := by
      rw [← hs]
      exact (congrArg (fun s => finrank ℝ (Submodule.span ℝ s)) hr.symm).trans
        (finrank_span_eq_card hi)
    rw [hc]
    choose v hv hfv using fun i => hb ((Fintype.equivFin b).symm i).2
    refine ⟨v, hv, fun w hw => ?_⟩
    have h1 : range (fun i => f (v i)) = b := by
      simp only [hfv]
      exact ((Fintype.equivFin b).symm.surjective.range_comp ((↑) : b → Q)).trans hr
    have h2 : LinearIndependent ℝ fun i => f (v i) := by
      simp only [hfv]
      exact hi.comp _ (Fintype.equivFin b).symm.injective
    have h3 : f w ∈ Submodule.span ℝ (range fun i => f (v i)) := by
      rw [h1, hs]
      exact Submodule.subset_span (mem_image_of_mem f hw)
    obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h3
    refine ⟨x, hx.symm, fun y hy => sub_eq_zero.1 (funext fun i => ?_)⟩
    refine Fintype.linearIndependent_iff.1 h2 (y - x) ?_ i
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, ← hy, hx, sub_self]

/-- The rank of a space grows by one with a vector outside of it. -/
theorem finite_and_finrank_sup_span_singleton {A : Submodule ℝ Q} {x : Q} (hx : x ∉ A) {n : ℕ} :
    (Module.Finite ℝ (A ⊔ Submodule.span ℝ {x} : Submodule ℝ Q) ∧
      finrank ℝ (A ⊔ Submodule.span ℝ {x} : Submodule ℝ Q) = n + 1) ↔
        Module.Finite ℝ A ∧ finrank ℝ A = n := by
  have h0 : x ≠ 0 := fun h => hx (h ▸ A.zero_mem)
  have h1 : A ⊓ Submodule.span ℝ {x} = ⊥ := (Submodule.disjoint_span_singleton_of_notMem hx).eq_bot
  have h2 (h : Module.Finite ℝ A) : finrank ℝ (A ⊔ Submodule.span ℝ {x} : Submodule ℝ Q) =
      finrank ℝ A + 1 := by
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq A (Submodule.span ℝ {x})
    rwa [h1, finrank_bot, add_zero, finrank_span_singleton h0] at h3
  constructor
  · rintro ⟨h3, h4⟩
    have h5 : Module.Finite ℝ A :=
      Submodule.finiteDimensional_of_le (le_sup_left (b := Submodule.span ℝ {x}))
    exact ⟨h5, Nat.succ_injective ((h2 h5).symm.trans h4)⟩
  · rintro ⟨h3, rfl⟩
    exact ⟨inferInstance, h2 h3⟩

end Algebra

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x)

/-- The infinitesimal gauge transformations constant in time, as variations of the path `γ`. -/
def gaugePaths (γ : ℝ → BlownUp Y) : Submodule ℝ (ℝ → Tangent Y) where
  carrier := {v | ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
    ∀ t, v t = gaugeDirection (e := e) he u (γ t) f}
  zero_mem' := ⟨fun _ => 0, contMDiff_const, fun t => by
    refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext rfl (funext fun y => ?_)) <;>
      simp [gaugeDirection, frameDeriv_fun_const]⟩
  add_mem' := by
    rintro v w ⟨f, hf, hv⟩ ⟨g, hg, hw⟩
    refine ⟨fun y => f y + g y, hf.add hg, fun t => ?_⟩
    rw [Pi.add_apply, hv, hw]
    refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext (add_zero _)
      (funext fun y => ?_))
    · simp [gaugeDirection, frameDeriv_fun_add e k (hf.mdifferentiableAt (by simp))
        (hg.mdifferentiableAt (by simp)), mul_add]
      ring
    · simp [gaugeDirection, add_smul]
  smul_mem' := by
    rintro c v ⟨f, hf, hv⟩
    refine ⟨fun y => c * f y, contMDiff_const.mul hf, fun t => ?_⟩
    rw [Pi.smul_apply, hv]
    refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext (mul_zero c)
      (funext fun y => ?_))
    · have h := frameDeriv_clm_apply e k (c • ContinuousLinearMap.id ℝ ℝ)
        (hf.mdifferentiableAt (x := y) (by simp))
      simp only [_root_.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at h
      simp [gaugeDirection, h]
      ring
    · simp [gaugeDirection, mul_smul]

variable [MeasurableSpace Y] [BorelSpace Y] (q : Field Y → Field Y)

/-- The decaying solutions in `T` of the linearised equation along `γ`. -/
def decayingSolutions (T : Set (ℝ → Tangent Y)) (γ : ℝ → BlownUp Y) : Set (ℝ → Tangent Y) :=
  {v | v ∈ T ∧ IsDecaying he u γ v ∧ linearisedFlow he u q γ v = 0}

/-- The space spanned by the decaying solutions in `T` modulo the infinitesimal gauge
transformations. -/
def solutionSpace (T : Set (ℝ → Tangent Y)) (γ : ℝ → BlownUp Y) :
    Submodule ℝ ((ℝ → Tangent Y) ⧸ gaugePaths he u γ) :=
  Submodule.span ℝ ((gaugePaths he u γ).mkQ '' decayingSolutions he u q T γ)

variable {he u q}

/-- **The dimension is the rank** of the space of decaying solutions modulo gauge. -/
theorem hasDimensionWithin_iff {T : Set (ℝ → Tangent Y)} {γ : ℝ → BlownUp Y} {n : ℕ} :
    HasDimensionWithin he u q T γ n ↔ Module.Finite ℝ (solutionSpace he u q T γ) ∧
      finrank ℝ (solutionSpace he u q T γ) = n := by
  rw [solutionSpace, ← exists_family_iff]
  refine exists_congr fun v => and_congr_right fun hv => ?_
  have h1 (w : ℝ → Tangent Y) (x : Fin n → ℝ) : (∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
      ∀ t, w t = ∑ i, x i • v i t + gaugeDirection he u (γ t) f) ↔
        (gaugePaths he u γ).mkQ w = ∑ i, x i • (gaugePaths he u γ).mkQ (v i) := by
    simp_rw [← map_smul, ← map_sum, ← sub_eq_zero (b := (gaugePaths he u γ).mkQ _), ← map_sub,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine exists_congr fun f => and_congr_right fun _ => forall_congr' fun t => ?_
    rw [Pi.sub_apply, sub_eq_iff_eq_add', Finset.sum_apply]
    rfl
  simp_rw [h1]
  exact ⟨fun h w hw => h w hw.1 hw.2.1 hw.2.2, fun h w h2 h3 h4 => h w ⟨h2, h3, h4⟩⟩

end MonopoleFloer
