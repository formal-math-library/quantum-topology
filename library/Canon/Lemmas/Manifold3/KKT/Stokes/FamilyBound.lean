/-
The forms of a family in the coordinates of a piece are bounded on trees.
-/
import Canon.Lemmas.Jacobi.PointClusters.Integrable
import Canon.Lemmas.Manifold3.KKT.FamilyExtension
import Canon.Lemmas.Manifold3.KKT.Stokes.TreeBound
import Canon.Lemmas.Manifold3.KKT.Transfer.Piece

/-!
# A family of propagators on the trees of a piece

In the coordinates about the places of a configuration the pull-backs of a family of propagators
by the edges of a graph without loops are bounded on the parameters of every tree whose trees are
the clusters, uniformly for the parameter of the family in a compact set.

## Main definitions

* `Manifold3.KKT.pieceForms`: the forms of a family in the coordinates of a piece.

## Main results

* `Manifold3.KKT.isTreeBounded_pieceForms`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Manifold Jacobi Jacobi.PointClusters
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3.KKT

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- An alternating map of two vectors as a bilinear map. -/
def twoFormBilin (α : X [⋀^Fin 2]→L[ℝ] ℝ) : X →L[ℝ] X →L[ℝ] ℝ :=
  (continuousMultilinearCurryFin1 ℝ X ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    α.toContinuousMultilinearMap.curryLeft

theorem twoFormBilin_apply (α : X [⋀^Fin 2]→L[ℝ] ℝ) (u v : X) :
    twoFormBilin α u v = α ![u, v] := by
  simp only [twoFormBilin, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, continuousMultilinearCurryFin1_apply,
    ContinuousMultilinearMap.curryLeft_apply]
  exact congrArg α (funext fun i => by fin_cases i <;> rfl)

theorem abs_twoFormBilin_le (α : X [⋀^Fin 2]→L[ℝ] ℝ) (u v : X) :
    |twoFormBilin α u v| ≤ ‖α‖ * ‖u‖ * ‖v‖ := by
  rw [twoFormBilin_apply, ← Real.norm_eq_abs, mul_assoc]
  exact (α.le_opNorm ![u, v]).trans_eq (by simp [Fin.prod_univ_two])

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : E3 → M} {r ε : ℝ}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {B : (q : ℝ × (M × EuclideanSpace ℝ (Fin 3))) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ}
  {Ω : (q : ℝ × (M × M)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ}
  {z : Fin m → M}

/-- The form of the edge at the slot `h` in the coordinates of the piece of `z`. -/
def pieceForms (Ω : (q : ℝ × (M × M)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ)
    (e : E3 → M) (z : Fin m → M) (D : Diagram (Fin m) Empty) (h : Fin m × Fin 3)
    (w : ℝ × (Fin m → E3)) : (ℝ × (Fin m → E3)) →L[ℝ] (ℝ × (Fin m → E3)) →L[ℝ] ℝ :=
  twoFormBilin (familyPull Ω (fun x => pieceMap e z x h.1)
    (fun x => pieceMap e z x (D.slotPair h).1) w)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The pull-back of a family by composites. -/
theorem familyPull_comp {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] {X Y : W → M} {g : W' → W} {t : ℝ} {q : W'}
    (hX : MDifferentiableAt 𝓘(ℝ, W) (𝓡 3) X (g q)) (hY : MDifferentiableAt 𝓘(ℝ, W) (𝓡 3) Y (g q))
    (hg : DifferentiableAt ℝ g q) :
    familyPull Ω (X ∘ g) (Y ∘ g) (t, q) = (familyPull Ω X Y (t, g q)).compContinuousLinearMap
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ g q)) := by
  unfold familyPull Manifold.pullback
  rw [mfderiv_parameterPair (hX.comp q hg.mdifferentiableAt) (hY.comp q hg.mdifferentiableAt),
    mfderiv_parameterPair hX hY, mfderiv_comp q hX hg.mdifferentiableAt,
    mfderiv_comp q hY hg.mdifferentiableAt, mfderiv_eq_fderiv]
  rfl

variable [T2Space M] (hΩ : IsFamily o e r τ B Ω) (hε : IsRadius e r z ε) {ι : Type*}
  {cl : Option (Fin m) → ι}
  (hcl : ∀ a b, cl a = cl b ↔ place e z a = place e z b)
include hΩ hε hcl

/-- **The forms of a family are bounded on the trees of a piece.** -/
theorem isTreeBounded_pieceForms {D : Diagram (Fin m) Empty} (hD : D.HasNoLoop) {I : Set ℝ}
    (hI : IsCompact I) {K : Set (Fin m → E3)}
    (hK : ∀ x ∈ K, ∀ v, x v ∈ Metric.closedBall (placeCentre e (z v)) ε) :
    IsTreeBounded cl D.tailSlots (pieceForms Ω e z D) I K := by
  intro S hS
  obtain ⟨he, -, hr, -⟩ := hΩ.frame
  have hiff : ∀ a b, S.root a = S.root b ↔ place e z a = place e z b := fun a b =>
    (hS.2 a b).trans (hcl a b)
  let G : Fin m × Fin 3 → ℝ × (Fin m → E3) → (ℝ × (Fin m → E3)) [⋀^Fin 2]→L[ℝ] ℝ := fun h =>
    familyPull Ω (placedPoint S e z (some h.1)) (placedPoint S e z (some (D.slotPair h).1))
  have hbound : ∃ C : ℝ, ∀ t ∈ I, ∀ q ∈ closedParameters S e z ε, S.Pos q →
      ∀ h ∈ D.tailSlots, ‖G h (t, q)‖ ≤ C := by
    refine (isCompact_closedParameters S e z ε).induction_on
      (p := fun s => ∃ C : ℝ, ∀ t ∈ I, ∀ q ∈ s, S.Pos q → ∀ h ∈ D.tailSlots, ‖G h (t, q)‖ ≤ C)
      ⟨0, fun t _ q hq => absurd hq (notMem_empty q)⟩
      (fun s s' hss ⟨C, hC⟩ => ⟨C, fun t ht q hq => hC t ht q (hss hq)⟩)
      (fun s s' ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨max C C', fun t ht q hq hpos h hh =>
        hq.elim (fun h1 => (hC t ht q h1 hpos h hh).trans (le_max_left _ _))
          fun h1 => (hC' t ht q h1 hpos h hh).trans (le_max_right _ _)⟩) fun p₀ hp₀ => ?_
    choose N hN F hF hEq using fun h : Fin m × Fin 3 =>
      exists_familyExtension (p₀ := p₀) hΩ hε hS.1 hiff (slot_ends_ne hD h) hp₀
    obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (iInter_mem.2 fun h : Fin m × Fin 3 => hN h)
    have hc : IsCompact (I ×ˢ (Metric.closedBall p₀ δ ∩ closedParameters S e z ε)) :=
      hI.prod ((isCompact_closedBall p₀ δ).inter_right isClosed_closure)
    choose C hC using fun h : Fin m × Fin 3 => hc.exists_bound_of_continuousOn
      ((hF h).mono fun w hw => ⟨mem_univ _, mem_iInter.1 (hsub hw.2.1) h, hw.2.2⟩)
    refine ⟨Metric.closedBall p₀ δ ∩ closedParameters S e z ε,
      inter_mem (nhdsWithin_le_nhds (Metric.closedBall_mem_nhds p₀ hδ)) self_mem_nhdsWithin,
      ∑ h, |C h|, fun t ht q hq hpos h _ => ?_⟩
    rw [show G h (t, q) = F h (t, q) from
      hEq h ⟨mem_univ _, ⟨mem_iInter.1 (hsub hq.1) h, hq.2⟩, hpos⟩]
    exact ((hC h (t, q) ⟨ht, hq⟩).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun h => |C h|) (fun h _ => abs_nonneg _) (Finset.mem_univ h))
  obtain ⟨C, hC⟩ := hbound
  refine ⟨C, fun t ht q hq h hh u v => ?_⟩
  have hball : ∀ a : Fin m, S.point q (some a) ∈ Metric.closedBall (placeCentre e (z a)) ε :=
    fun a => hK _ hq.2 a
  have hmem : q ∈ closedParameters S e z ε := by
    refine subset_closure ⟨hq.1, ?_⟩
    rintro (_ | a)
    · rw [S.point_none, show place e z none = e 0 from rfl, placeCentre_infinity]
      exact Metric.mem_closedBall_self hε.pos.le
    · exact hball a
  have hd : ∀ a : Fin m, MDifferentiableAt 𝓘(ℝ, Fin m → E3) (𝓡 3)
      (fun x : Fin m → E3 => pieceMap e z x a) (treePoints S q) := fun a =>
    ((contMDiffAt_placeMap he hr hε (a := some a) (hball a)).comp (treePoints S q)
      (contDiff_apply ℝ E3 a).contMDiff.contMDiffAt).mdifferentiableAt (by simp)
  have hcomp := familyPull_comp (Ω := Ω) (t := t) (hd h.1) (hd (D.slotPair h).1)
    ((contDiff_treePoints hS.1).differentiable (by simp) q)
  have heq : treeForms S (pieceForms Ω e z D) h (t, q) u v = G h (t, q) ![u, v] := by
    simp only [treeForms, pullForms, pieceForms, ContinuousLinearMap.bilinearComp_apply,
      twoFormBilin_apply]
    refine Eq.trans ?_ (DFunLike.congr_fun hcomp ![u, v]).symm
    exact congrArg _ (funext fun i => by fin_cases i <;> rfl)
  rw [heq, ← twoFormBilin_apply]
  exact (abs_twoFormBilin_le _ u v).trans (by gcongr; exact hC t ht q hmem hq.1.1 h hh)

end Manifold3.KKT

end
