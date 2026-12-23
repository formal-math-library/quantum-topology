/-
The orbits of the circle action of Seifert blocks are central off a core.
-/
import Canon.Lemmas.FundamentalGroup.Commute
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.Manifold3.SeifertBlocks.Fibration

/-!
# Orbit loops of Seifert blocks

The circle action of Seifert blocks is continuous and keeps each core, so off a core a loop that
runs backwards along an orbit is central in the fundamental group.

## Main results

* `Manifold3.SeifertBlocks.continuous_circleAction`
* `Manifold3.SeifertBlocks.circleClass_mem_center`: orbit loops are central.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology FundamentalGroup
open scoped Manifold ContDiff Real unitInterval

noncomputable section

namespace Manifold3.SeifertBlocks

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b)

/-- The action is jointly continuous. -/
theorem continuous_circleAction : Continuous fun p : ℝ × M => B.circleAction p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨s₀, x₀⟩ => ?_
  rcases B.cover x₀ with ⟨φ, z, hz, rfl⟩ | ⟨i, t, rfl⟩
  · obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 isOpen_domain z hz
    have he := B.isOpenEmbedding_openPants hρ hball
    have hx : B.openPants z ρ (0, Circle.exp φ) = B.pants (φ, z) := by
      rw [openPants, discMap_zero]
      refine (B.pants_eq_iff _ _ _ _ hz hz).2 ⟨rfl, ?_⟩
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp φ))
      exact ⟨m, by linarith⟩
    have hcomp : (fun p : ℝ × M => B.circleAction p.1 p.2) ∘ Prod.map id (B.openPants z ρ) =
        fun p => B.openPants z ρ (p.2.1, Circle.exp p.1 * p.2.2) := by
      funext ⟨s, ζ, v⟩
      have hm := hball (discMap_mem_ball z hρ ζ)
      show B.circleAction s (B.openPants z ρ (ζ, v)) = B.openPants z ρ (ζ, Circle.exp s * v)
      rw [openPants, openPants, B.circleAction_pants _ _ hm]
      obtain ⟨m, hk⟩ := Circle.exp_eq_exp.1
        (show Circle.exp (Complex.arg (v : ℂ) + s) =
            Circle.exp (Complex.arg ((Circle.exp s * v : Circle) : ℂ)) by
          rw [Circle.exp_add, Circle.exp_arg, Circle.exp_arg, mul_comm])
      exact (B.pants_eq_iff _ _ _ _ hm hm).2 ⟨rfl, m, by linarith⟩
    have hc : Continuous fun p : ℝ × ℂ × Circle =>
        B.openPants z ρ (p.2.1, Circle.exp p.1 * p.2.2) := he.continuous.comp (by fun_prop)
    have := ((IsOpenEmbedding.id.prodMap he).continuousAt_iff
      (g := fun p : ℝ × M => B.circleAction p.1 p.2) (x := (s₀, ((0 : ℂ), Circle.exp φ)))).1
      (hcomp ▸ hc.continuousAt)
    simpa [hx] using this
  · have he := B.isOpenEmbedding_openTorus i
    have hcomp : (fun p : ℝ × M => B.circleAction p.1 p.2) ∘ Prod.map id (B.openTorus i) =
        fun p => B.openTorus i (Complex.exp (((b i : ℝ) * p.1 : ℝ) * Complex.I) * p.2.1,
          Circle.exp (-((β i : ℝ) * p.1)) * p.2.2) := by
      funext ⟨s, w, v⟩
      obtain ⟨τ, rfl⟩ := Circle.exp_surjective v
      show B.circleAction s (B.openTorus i (w, Circle.exp τ)) = _
      rw [openTorus_exp, B.circleAction_torus, ← Circle.exp_add, openTorus_exp, torusShift]
      congr 2
      ring
    have hc : Continuous fun p : ℝ × ℂ × Circle => B.openTorus i
        (Complex.exp (((b i : ℝ) * p.1 : ℝ) * Complex.I) * p.2.1,
          Circle.exp (-((β i : ℝ) * p.1)) * p.2.2) := he.continuous.comp (by fun_prop)
    have := ((IsOpenEmbedding.id.prodMap he).continuousAt_iff
      (g := fun p : ℝ × M => B.circleAction p.1 p.2) (x := (s₀, ((0 : ℂ), Circle.exp t)))).1
      (hcomp ▸ hc.continuousAt)
    simpa [openTorus_exp] using this

/-- The cores are kept. -/
theorem circleAction_mem_compl {i : Fin 3} (s : ℝ) {x : M}
    (hx : x ∈ (range fun t => B.torus i (t, 0))ᶜ) :
    B.circleAction s x ∈ (range fun t => B.torus i (t, 0))ᶜ := by
  rcases B.cover x with ⟨φ, z, hz, rfl⟩ | ⟨l, t, rfl⟩
  · rintro ⟨t, ht⟩
    exact B.torus_zero_ne i t _ z hz (ht.trans (B.circleAction_pants s φ hz))
  · rintro ⟨t', ht⟩
    refine hx ⟨t' + β l * s, ?_⟩
    obtain ⟨rfl, -, k, hk⟩ := (B.torus_eq_iff _ _ _ _ _ _).1 (ht.trans (B.circleAction_torus s l _))
    exact (B.torus_eq_iff _ _ _ _ _ _).2 ⟨rfl, rfl, k, by linarith⟩

/-- A backwards turn acts trivially. -/
theorem circleAction_neg_two_pi (x : M) : B.circleAction (-(2 * π)) x = x := by
  rcases B.cover x with ⟨φ, z, hz, rfl⟩ | ⟨l, t, rfl⟩
  · rw [B.circleAction_pants _ _ hz]
    exact (B.pants_eq_iff _ _ _ _ hz hz).2 ⟨rfl, -1, by push_cast; ring⟩
  · rw [B.circleAction_torus]
    exact (B.torus_eq_iff _ _ _ _ _ _).2 ⟨rfl, by simp, β l, by simp⟩

/-- **Orbit loops are central.** A loop off the `i`-th core which runs backwards along an orbit
once commutes with every loop at its base point. -/
theorem circleClass_mem_center {i : Fin 3} (γ : C(Circle, ↥(range fun t => B.torus i (t, 0))ᶜ))
    (hγ : ∀ θ : ℝ, (γ (Circle.exp θ) : M) = B.circleAction (-θ) (γ 1)) :
    circleClass γ ∈ Subgroup.center _ := by
  refine Subgroup.mem_center_iff.2 fun g => ?_
  induction g using Quotient.inductionOn with | _ l =>
  change Path (γ 1) (γ 1) at l
  let F : C(I × I, ↥(range fun t => B.torus i (t, 0))ᶜ) :=
    ⟨fun st => ⟨B.circleAction (-(2 * π * (st.1 : ℝ))) (l st.2),
      B.circleAction_mem_compl _ (l st.2).2⟩,
      Continuous.subtype_mk (B.continuous_circleAction.comp
        ((by fun_prop : Continuous fun st : I × I => -(2 * π * (st.1 : ℝ))).prodMk
          (continuous_subtype_val.comp (l.continuous.comp continuous_snd)))) _⟩
  have := Path.simplyConnectedSpace_unitSquare
  let p₁ : Path ((0 : I), (0 : I)) (1, 1) :=
    (Path.unitPath.prod (Path.refl 0)).trans ((Path.refl 1).prod Path.unitPath)
  let p₂ : Path ((0 : I), (0 : I)) (1, 1) :=
    ((Path.refl 0).prod Path.unitPath).trans (Path.unitPath.prod (Path.refl 1))
  have e₀ : γ 1 = F (0, 0) := Subtype.ext (by simp [F, B.circleAction_zero])
  have e₁ : γ 1 = F (1, 1) := Subtype.ext (by simp [F, circleAction_neg_two_pi])
  have hedge : ∀ t : I, F (t, 0) = circleLoop γ t ∧ F (t, 1) = circleLoop γ t ∧
      F (0, t) = l t ∧ F (1, t) = l t := fun t => by
    refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩
    · simp [F, circleLoop, hγ]
    · simp [F, circleLoop, hγ]
    · show B.circleAction (-(2 * π * ((0 : I) : ℝ))) (l t) = l t
      rw [Icc.coe_zero, mul_zero, neg_zero, B.circleAction_zero]
    · show B.circleAction (-(2 * π * ((1 : I) : ℝ))) (l t) = l t
      rw [Icc.coe_one, mul_one, circleAction_neg_two_pi]
  have h' := ((SimplyConnectedSpace.paths_homotopic p₁ p₂).map F).pathCast e₀ e₁
  have h₁ : (circleLoop γ).trans l = (p₁.map F.continuous).cast e₀ e₁ := by
    ext t
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, p₁, Path.trans_apply]
    split_ifs
    · exact congrArg Subtype.val (hedge _).1.symm
    · exact congrArg Subtype.val (hedge _).2.2.2.symm
  have h₂ : l.trans (circleLoop γ) = (p₂.map F.continuous).cast e₀ e₁ := by
    ext t
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, p₂, Path.trans_apply]
    split_ifs
    · exact congrArg Subtype.val (hedge _).2.2.1.symm
    · exact congrArg Subtype.val (hedge _).2.1.symm
  rw [← h₁, ← h₂] at h'
  show fromPath (Path.Homotopic.Quotient.mk l) * circleClass γ =
    circleClass γ * fromPath (Path.Homotopic.Quotient.mk l)
  rw [circleClass, FundamentalGroup.mul_def, FundamentalGroup.mul_def,
    ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
  exact Path.Homotopic.Quotient.eq.2 h'

end Manifold3.SeifertBlocks

end
