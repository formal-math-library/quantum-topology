/-
The node forms on the solid tori of a tube.
-/
import Canon.Lemmas.Manifold.CircleLattice.Angle
import Canon.Lemmas.Manifold3.KKT.Universality.Node.NodePeriods
import Canon.Lemmas.Manifold3.KKT.Universality.Node.NodeTriple
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.ExactOffCores
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.MemberTubes
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.TubePeriods

/-!
# The node forms on the solid tori

The form of a slot of a node is smooth and closed off the core of that slot.  On a tube of a link
which agrees on the closed unit discs with the solid tori of the places, its period is one on the
small meridians of that core and zero on the other meridians, and `±1` on the parallels of the
partner and zero on the others.

## Main results

* `Manifold.isSmoothFormOn_closed_angularForm`: angular forms are smooth and closed.
* `Manifold3.KKT.Node.loopIntegral_meridian_tube`, `.loopIntegral_parallel_tube`: the periods.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Clasper
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **The angular form of a function of modulus one is smooth and closed where the function is
smooth.** -/
theorem isSmoothFormOn_closed_angularForm {F : M → ℂ} (h1 : ∀ x, ‖F x‖ = 1) {U : Set M}
    (hU : IsOpen U) (hF : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ F x) :
    IsSmoothFormOn I U (angularForm I F) ∧ ∀ x ∈ U, extDeriv I (angularForm I F) x = 0 := by
  have hloc : ∀ x₀ ∈ U, ∃ (V : Set M) (g : M → ℝ), IsOpen V ∧ x₀ ∈ V ∧
      (∀ y ∈ V, ContMDiffAt I 𝓘(ℝ) ∞ g y) ∧
      ∀ y ∈ V, angularForm I F y = extDeriv I (zeroForm I g) y := by
    intro x₀ hx₀
    obtain ⟨t, ht⟩ := CircleLattice.exists_eq_turn (h1 x₀)
    set G : M → ℂ := fun y => F y * CircleLattice.turn (-t) with hG
    have hGs : ∀ y ∈ U, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ G y := fun y hy =>
      ((ContinuousLinearMap.mul ℝ ℂ).flip
        (CircleLattice.turn (-t))).contDiff.comp_contMDiffAt (hF y hy)
    set g : M → ℝ := fun y => t + (2 * Real.pi)⁻¹ * (Complex.log (G y)).im with hg
    have hexp : ∀ y, F y = CircleLattice.turn (g y) := by
      intro y
      have h2 : CircleLattice.turn ((2 * Real.pi)⁻¹ * (Complex.log (G y)).im) = G y := by
        have h := Complex.norm_mul_exp_arg_mul_I (G y)
        rw [show ‖G y‖ = 1 by simp [hG, h1, CircleLattice.norm_turn], Complex.ofReal_one,
          one_mul] at h
        refine Eq.trans ?_ h
        rw [CircleLattice.turn, Complex.log_im]
        congr 2
        push_cast
        field_simp
      rw [hg, CircleLattice.turn_add, h2, hG, mul_left_comm, ← CircleLattice.turn_add,
        add_neg_cancel, show CircleLattice.turn 0 = 1 by simp [CircleLattice.turn], mul_one]
    set V := U ∩ G ⁻¹' Complex.slitPlane
    have hV : IsOpen V := ContinuousOn.isOpen_inter_preimage
      (fun y hy => (hGs y hy).continuousAt.continuousWithinAt) hU Complex.isOpen_slitPlane
    have hgs : ∀ y ∈ V, ContMDiffAt I 𝓘(ℝ) ∞ g y := fun y hy =>
      (contDiff_const.add (contDiff_const.mul Complex.imCLM.contDiff)).comp_contMDiffAt
        (((Complex.contDiffAt_log hy.2).restrict_scalars ℝ).comp_contMDiffAt (f := G) (x := y)
          (hGs y hy.1))
    refine ⟨V, g, hV, ⟨hx₀, ?_⟩, hgs, fun y hy => ?_⟩
    · show F x₀ * CircleLattice.turn (-t) ∈ Complex.slitPlane
      rw [ht, ← CircleLattice.turn_add, add_neg_cancel,
        show CircleLattice.turn 0 = 1 by simp [CircleLattice.turn]]
      exact Complex.one_mem_slitPlane
    · refine ContinuousAlternatingMap.ext fun v => ?_
      rw [show v = ![v 0] from funext fun i => by fin_cases i; rfl,
        extDeriv_zeroForm_apply (hgs y hy), funext hexp]
      exact angularForm_exp_apply I ((hgs y hy).mdifferentiableAt (by simp)) _
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨V, g, hV, hxV, hg, he⟩ := hloc x hx
    exact ((isSmoothFormOn_zeroForm hg).extDeriv hV).congr hV he x hxV
  · obtain ⟨V, g, hV, hxV, hg, he⟩ := hloc x hx
    rw [extDeriv_congr_of_eqOn hV he hxV]
    exact extDeriv_extDeriv_apply hV (isSmoothFormOn_zeroForm hg) hxV

end Manifold

namespace Manifold3.KKT.Node

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {nl nd nn ne : ℕ} {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M}
  {node : Fin nn → Set M} {edge : Fin ne → Set M}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M} {γ : Set M} {o : Manifold.Orientation (𝓡 3) M}
  (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
include h

/-- **The node form is smooth and closed off the core of its slot.** -/
theorem isSmoothFormOn_closed_nodeForm (v : Fin nn) (k : Fin 3) :
    Manifold.IsSmoothFormOn (𝓡 3) (nodeCore χ v k)ᶜ
        (Manifold.angularForm (𝓡 3) (nodeWinding χ v k)) ∧
      ∀ x ∈ (nodeCore χ v k)ᶜ,
        Manifold.extDeriv (𝓡 3) (Manifold.angularForm (𝓡 3) (nodeWinding χ v k)) x = 0 :=
  Manifold.isSmoothFormOn_closed_angularForm (norm_nodeWinding v k)
    (isClosed_nodeCore h v k).isOpen_compl fun _ hx => contMDiffAt_nodeWinding h v k hx

variable {n : ℕ} {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L}
  {c : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 → Fin n}
  (hT : ∀ x t w, ‖w‖ ≤ 1 →
    T (c x) (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))))

omit h [T2Space M] [IsManifold (𝓡 3) ∞ M] in
include hT in
/-- The core of a slot is that of its component. -/
theorem nodeCore_eq_range (v : Fin nn) (k : Fin 3) :
    nodeCore χ v k = range (L (c (Sum.inr (Sum.inr (v, k))))) := by
  refine congrArg range (funext fun t => ?_)
  rw [← T.core, hT _ t 0 (by simp)]
  rfl

omit h [IsManifold (𝓡 3) ∞ M] in
include hT in
/-- Off the cores the solid tori avoid the core of a slot. -/
theorem tube_notMem_nodeCore_of_ne_zero (v : Fin nn) (k : Fin 3) (j : Fin n) (t : ℝ) {w : ℂ}
    (hw : w ≠ 0) : T j (t, w) ∈ (nodeCore χ v k)ᶜ := by
  rw [nodeCore_eq_range hT]
  rintro ⟨t', ht'⟩
  exact (L.mem_complement _).1 (T.mem_complement j t hw) _ t' ht'

include hT

/-- **The periods on the small meridians.** -/
theorem loopIntegral_meridian_tube (v : Fin nn) (k : Fin 3)
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (t : ℝ) {ρ : ℝ} (h0 : 0 < ρ) :
    Manifold.loopIntegral (fun s : ℝ => T (c x) (t, ρ * Complex.exp (s * Complex.I)))
        (Manifold.angularForm (𝓡 3) (nodeWinding χ v k)) =
      if x = Sum.inr (Sum.inr (v, k)) then 1 else 0 := by
  obtain ⟨hs, hd⟩ := isSmoothFormOn_closed_nodeForm h v k
  set F : ℝ × ℂ → M := fun p => T (c x) (p.1, Complex.exp p.2) with hF
  have hline : ∀ t σ : ℝ,
      ContDiff ℝ 1 fun s : ℝ => ((t, (σ : ℂ) + s * Complex.I) : ℝ × ℂ) := fun t σ =>
    contDiff_const.prodMk (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const))
  have e1 : (fun s : ℝ => T (c x) (t, ρ * Complex.exp (s * Complex.I))) =
      fun s : ℝ => F (t, (Real.log ρ : ℂ) + s * Complex.I) := funext fun s => by
    simp only [F, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log h0]
  have e2 : (fun s : ℝ => χ (endConstituent x)
      (slotRot (endSlot x) (stdTube (0, Complex.exp ((s : ℂ) * Complex.I))))) =
      fun s : ℝ => F (0, ((0 : ℝ) : ℂ) + s * Complex.I) := funext fun s => by
    simp only [F, Complex.ofReal_zero, zero_add]
    rw [hT x 0 _ (Complex.norm_exp_ofReal_mul_I s).le]
  have key := loopIntegral_meridian h v k x
  rw [e2] at key
  rw [e1, Manifold.loopIntegral_eq_of_convex (I := 𝓡 3) isOpen_univ convex_univ
    (fun p _ => (T.contMDiff_logTube (c x)).1 p)
    (fun p _ => tube_notMem_nodeCore_of_ne_zero hT v k _ _ (Complex.exp_ne_zero _)) hs hd
    (v := (0, 2 * Real.pi * Complex.I)) (fun p _ => mem_univ _)
    (fun p _ => by simp [Complex.exp_add, Complex.exp_two_pi_mul_I])
    (hline t (Real.log ρ)) (fun s => mem_univ _) (by simp) (hline 0 0) (fun s => mem_univ _)
    (by simp), key]

/-- **The periods on the parallels.** -/
theorem loopIntegral_parallel_tube (v : Fin nn) (k : Fin 3)
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) {w : ℂ} (hw : w ≠ 0) :
    Manifold.loopIntegral (fun s : ℝ => T (c x) (s, w))
        (Manifold.angularForm (𝓡 3) (nodeWinding χ v k)) =
      if x ≠ Sum.inr (Sum.inr (v, k)) ∧ (ends x).1 = (ends (Sum.inr (Sum.inr (v, k)))).1 then
        (if twist (ends x).1 then 1 else -1) else 0 := by
  obtain ⟨hs, hd⟩ := isSmoothFormOn_closed_nodeForm h v k
  set F : ℝ × ℂ → M := fun p => T (c x) (p.1, Complex.exp p.2) with hF
  have e1 : (fun s : ℝ => T (c x) (s, w)) = fun s : ℝ => F (s, Complex.log w) :=
    funext fun s => T.logTube_eq _ s hw
  have e2 : (fun s : ℝ => χ (endConstituent x) (slotRot (endSlot x) (stdTube (s, 1)))) =
      fun s : ℝ => F (s, 0) := funext fun s => by
    simp only [F, Complex.exp_zero]
    rw [hT x s 1 (by simp)]
  have key := loopIntegral_parallel h v k x
  rw [e2] at key
  rw [e1]
  exact (Manifold.loopIntegral_eq_of_convex (I := 𝓡 3) (F := F) isOpen_univ convex_univ
    (fun p _ => (T.contMDiff_logTube (c x)).1 p)
    (fun p _ => tube_notMem_nodeCore_of_ne_zero hT v k _ _ (Complex.exp_ne_zero _)) hs hd
    (v := (2 * Real.pi, 0)) (fun p _ => mem_univ _)
    (fun p _ => by simp [F, T.periodic])
    (a := fun s : ℝ => (s, Complex.log w)) (b := fun s : ℝ => (s, (0 : ℂ)))
    (contDiff_id.prodMk contDiff_const) (fun s => mem_univ _) (by simp)
    (contDiff_id.prodMk contDiff_const) (fun s => mem_univ _) (by simp)).trans key

variable [PathConnectedSpace M] [LocallyPathConnectedSpace M]
  [Finite (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M))]

end Manifold3.KKT.Node

end
