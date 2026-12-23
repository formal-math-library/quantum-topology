/-
The braid relation of neighbouring half twists of the standard marked spheres.
-/
import Canon.Lemmas.Braid.DiscMotion.BraidRelation
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.PlanarWords
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SphereRelations

/-!
# The braid relation of neighbouring half twists

Away from the first point both sides are the ends of three half twist motions in turn, which
turn no upward ray at the end and have homotopic tracks by the braid relation of rotation paths;
the rigid rotation carries the relation to every pair of neighbours.

## Main definitions and results

* `BordismB.MarkedSurface.IsTurnless F a π`: a motion which permutes the marks by `π` with
  similarities as differentials and without turning at the end.
* `BordismB.MarkedSurface.halfTurn_braid`: the braid relation up to isotopy.
-/

open scoped Manifold ContDiff Topology
open Set Filter Braid
open FarTopology.ConformalBlocks.PlanarMotion

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

noncomputable section

namespace BordismB

namespace MarkedSurface

variable {m : ℕ}

/-- A motion which permutes the marks by `π` at the end, its differentials at the marks being
similarities by the angles `a`, all of them zero at the end. -/
structure IsTurnless (F : ℝ → ℂ → ℂ) (a : Fin m → ℝ → ℝ) (π : Equiv.Perm (Fin m)) : Prop extends
    IsMotion (markPoint m) F a where
  similar : ∀ τ l, ∃ c : ℝ, 0 < c ∧ HasFDerivAt (F τ) (c • ContinuousLinearMap.mul ℝ ℂ
    (Complex.exp ((a l τ : ℂ) * Complex.I))) (markPoint m l)
  finish : ∀ l, F 1 (markPoint m l) = markPoint m (π l)
  angle_one : ∀ l, a l 1 = 0

/-- Two such motions in turn are one again. -/
theorem IsTurnless.exists_inTurn {F G : ℝ → ℂ → ℂ} {a b : Fin m → ℝ → ℝ}
    {π ρ : Equiv.Perm (Fin m)} (hF : IsTurnless F a π) (hG : IsTurnless G b ρ) :
    ∃ c, IsTurnless (fun τ z => G (Real.smoothTransition (2 * τ - 1))
      (F (Real.smoothTransition (2 * τ)) z)) c (ρ * π) := by
  set σ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hfst : ContDiff ℝ ∞ fun τ : ℝ => σ (2 * τ) :=
    hσ.comp (contDiff_const.mul contDiff_id)
  have hsnd : ContDiff ℝ ∞ fun τ : ℝ => σ (2 * τ - 1) :=
    hσ.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hsim : ∀ τ l, ∃ c : ℝ, 0 < c ∧
      HasFDerivAt (fun z => G (σ (2 * τ - 1)) (F (σ (2 * τ)) z))
        (c • ContinuousLinearMap.mul ℝ ℂ (Complex.exp
          (((a l (σ (2 * τ)) + b (π l) (σ (2 * τ - 1)) : ℝ) : ℂ) * Complex.I)))
        (markPoint m l) := fun τ l => by
    obtain ⟨c, hc, hcF⟩ := hF.similar (σ (2 * τ)) l
    by_cases ht : 2 * τ - 1 ≤ 0
    · refine ⟨c, hc, ?_⟩
      rw [show σ (2 * τ - 1) = 0 from Real.smoothTransition.zero_of_nonpos ht, hG.angle_zero,
        add_zero]
      simpa [hG.apply_zero] using hcF
    · have h1 : σ (2 * τ) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      obtain ⟨d, hd, hdG⟩ := hG.similar (σ (2 * τ - 1)) (π l)
      rw [h1] at hcF ⊢
      rw [← hF.finish l] at hdG
      refine ⟨d * c, mul_pos hd hc, (hdG.comp (markPoint m l) hcF).congr_fderiv ?_⟩
      ext w
      simp [add_mul, Complex.exp_add]
      ring
  refine ⟨fun l τ => a l (σ (2 * τ)) + b (π l) (σ (2 * τ - 1)), ⟨⟨?_, fun z => ?_, fun l => ?_,
    fun l => ?_, fun τ l => ⟨rfl, ?_⟩⟩, hsim, fun l => ?_, fun l => ?_⟩⟩
  · exact (hF.reparam hfst).comp (hG.reparam hsnd)
  · simp [σ, Real.smoothTransition.zero_of_nonpos (show (-1 : ℝ) ≤ 0 by norm_num), hF.apply_zero,
      hG.apply_zero]
  · exact ((hF.contDiff_angle l).comp hfst).add ((hG.contDiff_angle _).comp hsnd)
  · simp [σ, Real.smoothTransition.zero_of_nonpos (show (-1 : ℝ) ≤ 0 by norm_num), hF.angle_zero,
      hG.angle_zero]
  · obtain ⟨c, hc, h⟩ := hsim τ l
    exact ⟨c, hc, by rw [h.fderiv]; simp⟩
  · simp [σ, Real.smoothTransition.one_of_one_le (one_le_two (α := ℝ)), hF.finish, hG.finish,
      show (2 : ℝ) - 1 = 1 by norm_num]
  · simp [σ, Real.smoothTransition.one_of_one_le (one_le_two (α := ℝ)), hF.angle_one, hG.angle_one,
      show (2 : ℝ) - 1 = 1 by norm_num]

/-- The motion of a half twist turns no upward ray at the end; its track is a rotation path. -/
theorem exists_isTurnless_halfTurn (i : Fin (m - 1)) (hn : 2 ≤ m + 1) :
    ∃ F a, IsTurnless F a (BraidGroup.adjSwap m i) ∧
      Extends (halfTurn (m + 1) hn (leftMark i).succ) (F 1) ∧
      ∀ α, ∃ γ, IsTrack F α (BraidGroup.adjSwap m i * α) γ ∧
        γ.Homotopic (rotPath m i true α) := by
  obtain ⟨F, a, hF, hsim, ha, hP, hφ⟩ := exists_halfTurn_motion i hn
  exact ⟨F, a, ⟨hF, hsim, fun l => hP.finish l, ha⟩, hφ,
    exists_isTrack_rotPath hF.toIsPlaneFamily hF.apply_zero hP⟩

/-- The composite extends the end of two families in turn. -/
theorem Extends.inTurn {F G : ℝ → ℂ → ℂ}
    {φ ψ : Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1))}
    (hφ : Extends φ (F 1)) (hψ : Extends ψ (G 1)) :
    Extends (φ.trans ψ) ((fun τ z => G (Real.smoothTransition (2 * τ - 1))
      (F (Real.smoothTransition (2 * τ)) z)) 1) := by
  refine ⟨(congrArg ψ.1 hφ.1).trans hψ.1, fun z => ?_⟩
  simp only [mul_one, show (2 : ℝ) - 1 = 1 by norm_num,
    Real.smoothTransition.one_of_one_le (one_le_two (α := ℝ)), Real.smoothTransition.one]
  exact (congrArg ψ.1 (hφ.2 z)).trans (hψ.2 _)

/-- Three half twist motions in turn, with their track. -/
theorem exists_isTurnless_halfTurn_three (i j : Fin (m - 1)) (hn : 2 ≤ m + 1) :
    ∃ F, ∃ a : Fin m → ℝ → ℝ, ∃ π, IsTurnless F a π ∧
      Extends (((halfTurn (m + 1) hn (leftMark i).succ).trans
        (halfTurn (m + 1) hn (leftMark j).succ)).trans (halfTurn (m + 1) hn (leftMark i).succ))
        (F 1) ∧
      ∀ α, ∃ η, IsTrack F α (BraidGroup.adjSwap m i * (BraidGroup.adjSwap m j *
          (BraidGroup.adjSwap m i * α))) η ∧
        η.Homotopic ((rotPath m i true α).trans
          ((rotPath m j true (BraidGroup.adjSwap m i * α)).trans
            (rotPath m i true (BraidGroup.adjSwap m j * (BraidGroup.adjSwap m i * α))))) := by
  obtain ⟨F, a, hF, hφ, htF⟩ := exists_isTurnless_halfTurn i hn
  obtain ⟨G, b, hG, hψ, htG⟩ := exists_isTurnless_halfTurn j hn
  obtain ⟨c, hc⟩ := hF.exists_inTurn hG
  obtain ⟨d, hd⟩ := hc.exists_inTurn hF
  have hext := Extends.inTurn (F := fun τ z => G (Real.smoothTransition (2 * τ - 1))
    (F (Real.smoothTransition (2 * τ)) z)) (Extends.inTurn hφ hψ) hφ
  refine ⟨_, d, _, hd, hext, fun α => ?_⟩
  obtain ⟨γ₁, h₁, e₁⟩ := htF α
  obtain ⟨γ₂, h₂, e₂⟩ := htG (BraidGroup.adjSwap m i * α)
  obtain ⟨γ₃, h₃, e₃⟩ := htF (BraidGroup.adjSwap m j * (BraidGroup.adjSwap m i * α))
  obtain ⟨δ, hδ, eδ⟩ := exists_isTrack_inTurn hG.apply_zero h₁ h₂
  obtain ⟨η, hη, eη⟩ := exists_isTrack_inTurn hF.apply_zero hδ h₃
  have e₄ : (δ.trans γ₃).Homotopic (((rotPath m i true α).trans (rotPath m j true
      (BraidGroup.adjSwap m i * α))).trans (rotPath m i true
        (BraidGroup.adjSwap m j * (BraidGroup.adjSwap m i * α)))) :=
    Path.Homotopic.hcomp (eδ.trans (e₁.hcomp e₂)) e₃
  exact ⟨η, hη, eη.trans (e₄.trans ⟨Path.Homotopy.transAssoc _ _ _⟩)⟩

/-- **The braid relation away from the first point.** -/
theorem halfTurn_braid_succ (i j : Fin (m - 1)) (hij : (i : ℕ) + 1 = j) (hn : 2 ≤ m + 1) :
    Morphism.Isotopic
      (((halfTurn (m + 1) hn (leftMark i).succ).trans
        (halfTurn (m + 1) hn (leftMark j).succ)).trans (halfTurn (m + 1) hn (leftMark i).succ))
      (((halfTurn (m + 1) hn (leftMark j).succ).trans
        (halfTurn (m + 1) hn (leftMark i).succ)).trans
        (halfTurn (m + 1) hn (leftMark j).succ)) := by
  obtain ⟨F, a, π, hF, hφ, htF⟩ := exists_isTurnless_halfTurn_three i j hn
  obtain ⟨G, b, ρ, hG, hψ, htG⟩ := exists_isTurnless_halfTurn_three j i hn
  obtain ⟨γ, hγ, eγ⟩ := htF 1
  obtain ⟨δ, hδ, eδ⟩ := htG 1
  have h := stdConf_adjSwap_braid m i j hij 1
  have hhom : γ.Homotopic (δ.cast rfl h) :=
    (eγ.trans (rotPath_braid_homotopic m i j hij true 1 h)).trans
      (homotopic_cast_right eδ h).symm
  exact isotopic_of_track hF.toIsMotion hG.toIsMotion hγ (γ' := δ.cast rfl h)
    (fun t k => hδ t k) hhom (fun k => by simp [hF.angle_one])
    (fun k => by rw [hF.angle_one, hG.angle_one]) hφ hψ

open Fin.NatCast in
/-- **The braid relation of neighbouring half twists**, for any neighbours of at least four
points. -/
theorem halfTurn_braid {n : ℕ} [NeZero n] (hn : 2 ≤ n) (h₄ : 4 ≤ n) (j : Fin n) :
    Morphism.Isotopic
      (((halfTurn n hn j).trans (halfTurn n hn (j + 1))).trans (halfTurn n hn j))
      (((halfTurn n hn (j + 1)).trans (halfTurn n hn j)).trans (halfTurn n hn (j + 1))) := by
  set P : Fin n → Prop := fun j => Morphism.Isotopic
    (((halfTurn n hn j).trans (halfTurn n hn (j + 1))).trans (halfTurn n hn j))
    (((halfTurn n hn (j + 1)).trans (halfTurn n hn j)).trans (halfTurn n hn (j + 1)))
  have hassoc : ∀ f g k : Morphism.MarkedDiffeo (standardSphere n) (standardSphere n),
      (f.trans g).trans k = f.trans (g.trans k) := fun f g k =>
    Morphism.MarkedDiffeo.ext_apply fun _ => rfl
  have hcancel : ∀ f φ : Morphism.MarkedDiffeo (standardSphere n) (standardSphere n),
      Morphism.MarkedDiffeo.trans ⟨f.1.symm, f.2.symm⟩ (f.trans φ) = φ := fun f φ =>
    Morphism.MarkedDiffeo.ext_apply fun p => congrArg φ.1 (Diffeomorph.apply_symm_apply f.1 p)
  have hs : ∀ c (X : Morphism.MarkedDiffeo (standardSphere n) (standardSphere n)),
      (halfTurn n hn c).trans ((rigidStep n).trans X) =
        (rigidStep n).trans ((halfTurn n hn (c + 1)).trans X) := fun c X => by
    rw [← hassoc, halfTurn_trans_rigidStep, hassoc]
  have hstep : ∀ j, P j → P (j + 1) := fun j h => by
    have e : ∀ a b : Fin n, (((halfTurn n hn a).trans (halfTurn n hn b)).trans
        (halfTurn n hn a)).trans (rigidStep n) = (rigidStep n).trans
          (((halfTurn n hn (a + 1)).trans (halfTurn n hn (b + 1))).trans
            (halfTurn n hn (a + 1))) := fun a b => by
      simp only [hassoc, halfTurn_trans_rigidStep, hs]
    have h' := h.trans_right (rigidStep n)
    rw [e, e] at h'
    have h'' := h'.trans_left ⟨(rigidStep n).1.symm, (rigidStep n).2.symm⟩
    rwa [hcancel, hcancel] at h''
  suffices h : ∀ k : ℕ, P (1 + (k : Fin n)) by
    simpa [P] using h ((j - 1 : Fin n) : ℕ)
  intro k
  induction k with
  | zero =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have e₁ : (leftMark (⟨0, by omega⟩ : Fin (m - 1))).succ = (1 + ((0 : ℕ) : Fin (m + 1))) := by
      ext
      simp [leftMark, Nat.mod_eq_of_lt (show 1 < m + 1 by omega)]
    have e₂ : (leftMark (⟨1, by omega⟩ : Fin (m - 1))).succ =
        (1 + ((0 : ℕ) : Fin (m + 1))) + 1 := by
      ext
      simp [leftMark, Fin.val_add, Nat.mod_eq_of_lt (show 2 < m + 1 by omega),
        Nat.mod_eq_of_lt (show 1 < m + 1 by omega)]
    have h := halfTurn_braid_succ (m := m) ⟨0, by omega⟩ ⟨1, by omega⟩ rfl hn
    rwa [e₁, e₂] at h
  | succ k ih =>
    have := hstep _ ih
    rwa [add_assoc, ← Nat.cast_succ] at this

end MarkedSurface

end BordismB
