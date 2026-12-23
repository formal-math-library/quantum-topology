/-
The spaces at the ends of an isotopy are homotopy equivalent.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.Gluing.Isotopy
import Canon.Lemmas.StatementNotions.KhovanovFlow.Neat
import Canon.Lemmas.StatementNotions.KhovanovFlow.Thickening.Chain

/-!
# The spaces at the ends of an isotopy

An isotopy of framed neat embeddings of the flow category of a diagram on the cube does not change
the homotopy type of the space of Cohen, Jones and Segal.

## Main results

* `StatementNotions.FlowCategory.IsIsotopy.nonempty_basedHomotopyEquiv`: the spaces at the ends of an
  isotopy are homotopy equivalent.
-/

universe u

open CategoryTheory Filter ContinuousMap
open scoped ContDiff Topology

namespace StatementNotions

variable {n N b : ℕ} {d : Fin N → ℕ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{u}}

namespace KhovanovFlow

/-- The sizes of the cells do not change the homotopy type: the spaces of two thickenings of one
framing are homotopy equivalent, if the second one has a smaller number `ε` and a larger number
`R`. -/
theorem nonempty_basedHomotopyEquiv_of_le {g : FlowCategory F → ℕ}
    {J : FlowFraming (FlowCategory F) g d}
    (hg : ∀ x y : FlowCategory F, (x ⟶ y) → g x = g y + (dropped x.vertex y.vertex).card)
    (T T' : J.Thickening) (h : T'.radius ≤ T.radius) (h' : T.bound ≤ T'.bound) :
    Nonempty (BasedHomotopyEquiv T.realization.pt T'.realization.pt) := by
  have hD : ∀ t : unitInterval, ∃ D : J.Thickening,
      D.radius = (1 - (t : ℝ)) * T.radius + t * T'.radius ∧
        D.bound = (1 - (t : ℝ)) * T.bound + t * T'.bound := by
    intro t
    have ht0 := t.2.1
    have ht1 := t.2.2
    refine exists_thickening_of_le hg T ?_ ?_ ?_
    · nlinarith [T'.radius_pos, T.radius_pos]
    · nlinarith
    · nlinarith
  choose D hDr hDb using hD
  have h1 := IsContinuousFamily.nonempty_basedHomotopyEquiv (T := D)
    ⟨fun x y => (J.continuous_immersion x y).comp continuous_snd,
      fun x y k => (J.continuous_frame x y k).comp continuous_snd,
      by simp only [hDr]; fun_prop, by simp only [hDb]; fun_prop⟩
  rwa [thickening_ext (T := D 0) (T' := T) (by simp [hDr]) (by simp [hDb]),
    thickening_ext (T := D 1) (T' := T') (by simp [hDr]) (by simp [hDb])] at h1

end KhovanovFlow

open KhovanovFlow

namespace FlowCategory

variable {ι : unitInterval → PointMap F d} {φ : unitInterval → FrameMap F d}

/-- The members of a smooth family of framed neat immersions are framed neat immersions. -/
theorem IsFramedFamily.const (h : IsFramedFamily b ι φ) (t : unitInterval) :
    IsFramedFamily b (fun _ => ι t) fun _ => φ t := by
  refine ⟨fun _ => h.1 t, fun x y s => ?_⟩
  obtain ⟨U, v, w, hU, hv, hw, hp⟩ := h.2 s
  have hc : ContDiff ℝ ∞ fun z : ℝ × (Fin n → ℝ) => ((t : ℝ), z.2) :=
    contDiff_const.prodMk contDiff_snd
  exact ⟨_, _, fun k => _, hU.preimage hc.continuous, hv.comp hc.contDiffOn fun _ h => h,
    fun k => (hw k).comp hc.contDiffOn fun _ h => h, fun _ p => hp t p⟩

/-- **The spaces at the ends of an isotopy are homotopy equivalent** as pointed spaces, for all
sizes of the cells. -/
theorem IsIsotopy.nonempty_basedHomotopyEquiv (h : IsIsotopy b ι φ) (hN : b + n ≤ N)
    {ε R ε' R' : ℝ} (h₀ : IsThickening b (ι 0) (φ 0) ε R) (h₁ : IsThickening b (ι 1) (φ 1) ε' R') :
    Nonempty (BasedHomotopyEquiv (flowRealization (level b) (ι 0) (φ 0) ε R).pt
      (flowRealization (level b) (ι 1) (φ 1) ε' R').pt) := by
  obtain ⟨T₀, rfl, rfl⟩ := (h.isThickening_iff hN 0).1 h₀
  obtain ⟨T₁, rfl, rfl⟩ := (h.isThickening_iff hN 1).1 h₁
  have hI := (h.1.isTransverseFamily hN).isTubular fun _ _ f => level_eq_add_card f
  have hT := hI.eventually_exists_thickening (fun _ _ f => level_eq_add_card f)
    fun t _ _ _ _ f f' => h.2 t f f'
  obtain ⟨r, hT, hr⟩ := (hT.and (Ioc_mem_nhdsGT (lt_min T₀.radius_pos T₁.radius_pos))).exists
  obtain ⟨s, hT, hs⟩ := (hT.and (eventually_ge_atTop (max T₀.bound T₁.bound))).exists
  choose T hTr hTs using hT
  have h₂ := IsContinuousFamily.nonempty_basedHomotopyEquiv (T := T) ⟨hI.continuous_immersion,
    hI.continuous_frame, by simp only [hTr]; fun_prop, by simp only [hTs]; fun_prop⟩
  refine nonempty_basedHomotopyEquiv_trans (nonempty_basedHomotopyEquiv_of_le
    (fun _ _ f => level_eq_add_card f) T₀ (T 0) ?_ ?_) (nonempty_basedHomotopyEquiv_trans h₂
      (nonempty_basedHomotopyEquiv_symm (nonempty_basedHomotopyEquiv_of_le
        (fun _ _ f => level_eq_add_card f) T₁ (T 1) ?_ ?_)))
  · exact (hTr 0).trans_le (hr.2.trans (min_le_left _ _))
  · exact (le_max_left _ _).trans (hs.trans_eq (hTs 0).symm)
  · exact (hTr 1).trans_le (hr.2.trans (min_le_right _ _))
  · exact (le_max_right _ _).trans (hs.trans_eq (hTs 1).symm)

end FlowCategory

end StatementNotions
