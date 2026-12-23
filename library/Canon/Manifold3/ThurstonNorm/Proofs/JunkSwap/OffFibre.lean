/-
A part of complexity zero of a double sum leaves the fibre.
-/
import Canon.Lemmas.CircleFibration.StepMap
import Canon.Manifold3.ThurstonNorm.Proofs.FibreEuler
import Canon.Manifold3.ThurstonNorm.Proofs.JunkSwap.Labels
import Canon.Surface.Basic.Witnesses.TypeUnique

/-!
# Parts of complexity zero leave the fibre

Near the crossing a part of the double sum turns from the fibre of one map to that of the other.
So a part inside one fibre misses the crossing and is a piece of that fibre, and its complexity is
that of the pieces of the fibre.

## Main results

* `Manifold3.doubleSum_eq_stepMap`
* `Manifold3.exists_ne_one_of_part`
-/

open scoped Manifold ContDiff Real Topology
open Set Function Topology

noncomputable section
namespace Manifold3

/-- The sum map is the product of the steps, and minus one is the exponential of `π`. -/
theorem doubleSum_eq_stepMap {N : Type} [TopologicalSpace N] (f g : C(N, Circle)) {w : ℝ}
    (hw : 0 < w) (hw' : w < 1 / 2) :
    (∀ x, JunkSwap.sumMap w f g x = Circle.stepMap hw hw' (f x) * Circle.stepMap hw hw' (g x)) ∧
    JunkSwap.doubleSum w f g =
      {x | Circle.stepMap hw hw' (f x) * Circle.stepMap hw hw' (g x) = -1} := by
  have h : ∀ x,
      JunkSwap.sumMap w f g x = Circle.stepMap hw hw' (f x) * Circle.stepMap hw hw' (g x) :=
    fun x => by
    conv_rhs => rw [← Circle.exp_phase f x, ← Circle.exp_phase g x, Circle.stepMap_exp,
      Circle.stepMap_exp, ← Circle.exp_add]
    rw [JunkSwap.sumMap, mul_add]
  refine ⟨h, Set.ext fun x => ?_⟩
  show JunkSwap.sumMap w f g x = Circle.exp π ↔ _ = -1
  rw [h x, show Circle.exp π = -1 from Circle.ext (by
    rw [Circle.coe_exp, Circle.coe_neg, Circle.coe_one]; exact Complex.exp_pi_mul_I)]

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] {x₀ : N}

/-- **A part of complexity zero leaves the fibre.**  If the norm of the class of a forward map is
not zero, a piece of complexity zero of a double sum of small width has a point off its fibre. -/
theorem exists_ne_one_of_part (o : Manifold.Orientation (𝓡∂ 3) N) {f g : C(N, Circle)}
    (hfg : Circle.IsTransversePair f g) {v : (x : N) → TangentSpace (𝓡∂ 3) x}
    (hv : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ 3) N)))
    (htan : ∀ x, (𝓡∂ 3).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin 3)) (v x) 0 = 0)
    (hpos : ∀ x, 0 < Circle.angularSpeed (𝓡∂ 3) f x (v x))
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    (hφ : ∀ γ, Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ)
    (hne : thurstonNormOfHom φ ≠ 0) :
    ∃ ε > (0 : ℝ), ∀ (w : ℝ) (hw : 0 < w) (hw' : w < 1 / 2), w < ε →
      ∀ {T : Set N} {g₁ n₁ : ℕ}, Surface.IsOfType ↥T g₁ n₁ 0 →
        Surface.chiMinusOfType g₁ n₁ = 0 →
        (∃ W, IsOpen W ∧
          T = {x | Circle.stepMap hw hw' (f x) * Circle.stepMap hw hw' (g x) = -1} ∩ W) →
        ∃ x ∈ T, f x ≠ 1 := by
  obtain ⟨d, G, n, C₀, hCo, -, hCu, hCt, -, hnorm⟩ :=
    exists_fibre_pieces o hfg.contMDiff_left hv htan hpos hφ
  obtain ⟨j⟩ := Circle.nonempty_homeomorph_fibre_of_angularSpeed_pos hfg.contMDiff_left hv htan
    hpos (f x₀) 1
  obtain ⟨r, ⟨D⟩⟩ := hfg.exists_crossingFlows
  refine ⟨r / 4, by linarith [D.pos], fun w hw hw' hwr T g₁ n₁ hT h0 ⟨W, hW, hTW⟩ => ?_⟩
  by_contra! hf1
  obtain ⟨-, hd⟩ := doubleSum_eq_stepMap f g hw hw'
  rw [← hd] at hTW
  have := hT.connectedSpace
  have hTc : IsCompact T := isCompact_iff_compactSpace.2 hT.compactSpace
  have hclopen : IsClopen (Subtype.val ⁻¹' T : Set (JunkSwap.doubleSum w f g)) :=
    ⟨hTc.isClosed.preimage continuous_subtype_val, isOpen_induced_iff.2 ⟨W, hW, by
      ext x
      rw [hTW]
      exact ⟨fun hx => ⟨x.2, hx⟩, fun hx => hx.2⟩⟩⟩
  -- it misses the window of the second map
  have hoff : ∀ x ∈ T, r ≤ |Circle.phase g x| := fun x hx => by
    by_contra! hlt
    have hu : Circle.phase f x = 0 := Circle.phase_eq_zero_iff.2 (hf1 x hx)
    have hbox : x ∈ Circle.crossingBox f g r := ⟨by rw [hu, abs_zero]; exact D.pos, hlt⟩
    obtain ⟨k, hk⟩ := (JunkSwap.mem_doubleSum_iff hw (D.abs_lt_half hbox.1)
      (D.abs_lt_half hbox.2)).1 (hTW.le hx).1
    have hend := (JunkSwap.mem_iff_arcLabel (D := D) hclopen hw hwr hbox hk).1 hx
    simp only [JunkSwap.arcLabel, decide_eq_true_eq] at hend
    have hlt' : |JunkSwap.arcEnd r k| < r := by
      rw [JunkSwap.abs_arcEnd D]; linarith [D.pos]
    have := (D.phase_place (D.foot_mem hbox) (q := (JunkSwap.arcEnd r k, 0)) hlt'
      (by simpa using D.pos)).1
    rw [Circle.phase_eq_zero_iff.2 (hf1 _ hend)] at this
    have h2 := congrArg abs this
    rw [abs_zero, JunkSwap.abs_arcEnd D] at h2
    linarith [D.pos]
  -- so it is a piece of the fibre
  let T' : Set ↥(f ⁻¹' {1}) := Subtype.val ⁻¹' T
  have hT' : IsClopen T' := ⟨hTc.isClosed.preimage continuous_subtype_val, isOpen_induced_iff.2
    ⟨W ∩ {x | w < |Circle.phase g x|}, hW.inter
      (isOpen_lt continuous_const (Circle.continuous_abs_phase g.continuous)), by
      ext ⟨x, hx⟩
      exact ⟨fun h => hTW.ge ⟨(JunkSwap.mem_doubleSum_iff_of_snd_off hw hw' h.2.le).2 hx, h.1⟩,
        fun h => ⟨(hTW.le h).2, by
          show w < |Circle.phase g x|
          linarith [hoff x h, D.pos]⟩⟩⟩⟩
  let e : ↥T' ≃ₜ ↥T :=
    { toFun := fun y => ⟨y.1.1, y.2⟩
      invFun := fun y => ⟨⟨y.1, hf1 y y.2⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hT'c : IsPreconnected T' := (isConnected_iff_connectedSpace.2
    (e.symm.surjective.connectedSpace e.symm.continuous)).isPreconnected
  obtain ⟨y⟩ : Nonempty ↥T' := e.toEquiv.nonempty
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hCu.ge (mem_univ (j.symm y.1)))
  have hC := (hCt i).of_homeomorph (j.image (C₀ i))
  have hC' : IsClopen (j '' C₀ i) := by
    have := (hCt i).compactSpace
    have := (hCt i).t2Space
    exact ⟨(isCompact_iff_compactSpace.2 hC.compactSpace).isClosed, j.isOpenMap _ (hCo i)⟩
  have hyC : y.1 ∈ j '' C₀ i := ⟨_, hi, j.apply_symm_apply _⟩
  have heq : T' = j '' C₀ i :=
    (hT'c.subset_isClopen hC' ⟨y.1, y.2, hyC⟩).antisymm
      ((isConnected_iff_connectedSpace.2 hC.connectedSpace).isPreconnected.subset_isClopen hT'
        ⟨y.1, hyC, y.2⟩)
  obtain ⟨rfl, rfl, -⟩ :=
    (hT.of_homeomorph (e.symm.trans (Homeomorph.setCongr heq)).symm.symm).type_unique hC
  exact hne (by rw [hnorm, h0]; simp)

end Manifold3

end
