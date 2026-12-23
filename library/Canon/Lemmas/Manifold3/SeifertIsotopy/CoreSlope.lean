/-
The fibre slope on the tori of two tubes about one fibre.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.TubeExtension
import Canon.Lemmas.Manifold3.SeifertFibred.Tubes
import Canon.Lemmas.Manifold3.SeifertIsotopy.CommonCore
import Canon.Lemmas.Topology.CircleDegree
import Canon.Lemmas.Topology.TorusLoop
import Canon.Lemmas.Torus.CircleCurve

/-!
# The fibre slope on two tori

A change between the tori of two fibred solid tori about one fibre, read off a small torus of
the second, takes the slope of the fibres of the second to a multiple of the slope of the fibres
of the first, as it takes fibres to loops that stay in one fibre.

## Main results

* `Manifold3.SeifertFibration.IsTube.exists_loopClass_comp_fibre`
-/

noncomputable section

open Set Function Topology

namespace Manifold3.SeifertFibration.IsTube

open SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M} {p p' : ℤ} {n n' : ℕ}
  {φ φ' : ℂ × Circle → M}

/-- **Fibres go to fibres.** If `F` is read off the torus of radius `s` of the second tube at the
radial projection of the first, it takes the slope of the second type to a multiple of that of
the first. -/
theorem exists_loopClass_comp_fibre (h : S.IsTube p n φ) (h' : S.IsTube p' n' φ') {r s : ℝ}
    (hr : r ≠ 0) (F : C(Circle × Circle, Circle × Circle))
    (hF : ∀ y : Circle × Circle, ∃ a : puncturedTorus,
      φ ((r : ℂ) * a.1.1, a.1.2) = φ' ((s : ℂ) * y.1, y.2) ∧ F y = toTorus a) :
    ∃ d : ℤ, Torus.loopClass (F.comp
      ⟨fun z : Circle => (z ^ p', z ^ (n' : ℤ)), Torus.continuous_slopeMap p' n'⟩) =
        d • ![p, (n : ℤ)] := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
  choose a hae haF using hF
  let y : Circle → Circle × Circle := fun z => (z ^ p', z ^ (n' : ℤ))
  set a₀ := a (y 1) with ha₀
  let o : Circle → ℂ × Circle := fun θ => tubeAct p n θ ((r : ℂ) * a₀.1.1, a₀.1.2)
  have hoc : Continuous o :=
    ((continuous_subtype_val.comp (continuous_zpow p : Continuous fun θ : Circle => θ ^ p)).mul
      continuous_const).prodMk
      ((continuous_pow n).mul continuous_const)
  have hoi : Injective o := tubeAct_injective h.isCoprime (mul_ne_zero hr0 a₀.2)
  have hon : ∀ z, ∃ θ, φ (o θ) = φ ((r : ℂ) * (a (y z)).1.1, (a (y z)).1.2) := fun z => by
    have hrel : S.fibres.r (φ' ((s : ℂ) * (y 1).1, (y 1).2)) (φ' ((s : ℂ) * (y z).1, (y z).2)) := by
      refine (h'.rel_iff _ _).2 ⟨z, congrArg φ' (Prod.ext ?_ ?_)⟩
      · simp [y, tubeAct]
        ring
      · simp [y, tubeAct]
    rw [← hae, ← hae] at hrel
    obtain ⟨θ, hθ⟩ := (h.rel_iff _ _).1 hrel
    exact ⟨θ, hθ.symm⟩
  choose τ hτ using hon
  have hye : Continuous fun z : Circle => φ ((r : ℂ) * (a (y z)).1.1, (a (y z)).1.2) :=
    (h'.isOpenEmbedding.continuous.comp (by fun_prop :
      Continuous fun z : Circle => ((s : ℂ) * (y z).1, (y z).2))).congr fun z => (hae _).symm
  have hτc : Continuous τ := (hoc.isClosedEmbedding hoi).isEmbedding.continuous_iff.2
    (h.isOpenEmbedding.isEmbedding.continuous_iff.2 (hye.congr fun z => (hτ z).symm))
  set u : Circle := Circle.unitVector a₀.1.1 a₀.2
  have hval : ∀ z, F (y z) = (τ z ^ p * u ^ (1 : ℤ), τ z ^ (n : ℤ) * a₀.1.2 ^ (1 : ℤ)) := fun z => by
    have h1 := h.isOpenEmbedding.injective (hτ z)
    have h2 : (a (y z)).1.1 = ((τ z ^ p : Circle) : ℂ) * a₀.1.1 := by
      have := congrArg Prod.fst h1
      refine mul_left_cancel₀ hr0 (this.symm.trans ?_)
      simp [o, tubeAct]
      ring
    have h3 : (a (y z)).1.2 = τ z ^ n * a₀.1.2 := (congrArg Prod.snd h1).symm
    rw [haF, zpow_one, zpow_one, zpow_natCast]
    refine Prod.ext ?_ h3
    obtain ⟨_, h4⟩ := Circle.eq_unitVector (u := τ z ^ p * u) (v := (a (y z)).1.1)
      (c := ‖a₀.1.1‖) (norm_pos_iff.2 a₀.2) (by
        rw [h2]
        conv_lhs => rw [Circle.norm_mul_unitVector a₀.1.1 a₀.2]
        push_cast
        ring)
    exact h4.symm
  let T : C(Circle, Circle) := ⟨τ, hτc⟩
  refine ⟨Circle.degree T, ?_⟩
  ext i
  fin_cases i
  · show Circle.degree _ = Circle.degree T * p
    rw [show ContinuousMap.fst.comp (F.comp (⟨y, Torus.continuous_slopeMap p' n'⟩ :
        C(Circle, Circle × Circle))) = ⟨fun z => T z ^ p * (ContinuousMap.const Circle u) z ^
          (1 : ℤ), by fun_prop⟩ from ContinuousMap.ext fun z => congrArg Prod.fst (hval z),
      Circle.degree_zpow_mul_zpow, Circle.degree_const]
    ring
  · show Circle.degree _ = Circle.degree T * n
    rw [show ContinuousMap.snd.comp (F.comp (⟨y, Torus.continuous_slopeMap p' n'⟩ :
        C(Circle, Circle × Circle))) = ⟨fun z => T z ^ (n : ℤ) *
          (ContinuousMap.const Circle a₀.1.2) z ^ (1 : ℤ), by fun_prop⟩ from
          ContinuousMap.ext fun z => congrArg Prod.snd (hval z),
      Circle.degree_zpow_mul_zpow, Circle.degree_const]
    ring

end Manifold3.SeifertFibration.IsTube

end
